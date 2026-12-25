/-
  Wrela.Isa.Spiking: Exact integer/fixed-point event-driven spiking neural
  network (LIF neuromorphic & physical reservoir) model.
  Proves strict spike causality, refractory-bounded firing rate (energy &
  anti-runaway stability), an exact 2-input coincidence detector iff theorem
  for arbitrary window `Δ`, and an adversarial zero-refractory runaway counterexample.

  Zero `Float`, zero `sorry`, zero custom axioms.
-/

import Wrela.Semantics

namespace Wrela.Isa.Spiking

/-! ## Core Neuromorphic & Reservoir Types (100% Float-Free Exact Integers) -/

/-- Exact integer Leaky Integrate-and-Fire (LIF) neuron state and parameters.
    Membrane leak scales exact integer membrane potential by `leakNum / leakDen`
    per elapsed time tick (truncating toward zero, zero floats). -/
structure LifNeuron where
  membrane   : Int
  threshold  : Int
  leakNum    : Nat
  leakDen    : Nat
  refractory : Nat
  lastUpdate : Nat := 0
  lastSpike  : Option Nat := none
  resetVal   : Int := 0
  deriving DecidableEq, BEq, Repr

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
    delivers `ev` to target neuron `ev.dst`, applies exact integer leak over
    `dt = ev.time - n.lastUpdate`, respects refractory period `n.refractory`,
    and emits causal downstream spikes if the updated membrane crosses `n.threshold`. -/
def processSpike (net : SpikingNet) (ev : SpikeEvent) : StepResult :=
  let n := net.neurons ev.dst
  if n.isRefractory ev.time then
    let n' := { n with lastUpdate := ev.time }
    { net     := { net with neurons := fun i => if i == ev.dst then n' else net.neurons i }
      fired   := false
      emitted := [] }
  else
    let dt := ev.time - n.lastUpdate
    let decayed := applyLeak n.membrane n.leakNum n.leakDen dt
    let v' := decayed + ev.weight
    if v' ≥ n.threshold then
      let n' := { n with
        membrane   := n.resetVal
        lastUpdate := ev.time
        lastSpike  := some ev.time }
      { net     := { net with neurons := fun i => if i == ev.dst then n' else net.neurons i }
        fired   := true
        emitted := emitSpikesFrom net ev.dst ev.time }
    else
      let n' := { n with
        membrane   := v'
        lastUpdate := ev.time }
      { net     := { net with neurons := fun i => if i == ev.dst then n' else net.neurons i }
        fired   := false
        emitted := [] }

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
    every spike emitted by `processSpike net evIn` satisfies
    `evOut.time ≥ evIn.time + delay` and strictly `evIn.time < evOut.time`
    (zero instantaneous or backwards-in-time events). -/
theorem spiking_causality (net : SpikingNet) (evIn : SpikeEvent) (delay : Nat)
    (hpos : 0 < delay)
    (hdelay : ∀ i j, delay ≤ net.delays i j) :
    ∀ evOut ∈ (processSpike net evIn).emitted,
      evIn.time + delay ≤ evOut.time ∧ evIn.time < evOut.time := by
  intro evOut hmem
  unfold processSpike at hmem
  dsimp only at hmem
  split at hmem
  · simp at hmem
  · split at hmem
    · dsimp only at hmem
      rcases mem_emitSpikesFrom hmem with ⟨dst, _, _, rfl⟩
      have hd := hdelay evIn.dst dst
      dsimp only
      omega
    · simp at hmem

/-! ## Event-Driven Priority Queue Step & Trace Execution -/

/-- Insert a `SpikeEvent` into a timestamp-sorted event queue. -/
def insertEvent (ev : SpikeEvent) : List SpikeEvent → List SpikeEvent
  | [] => [ev]
  | e :: rest =>
    if ev.time ≤ e.time then ev :: e :: rest
    else e :: insertEvent ev rest

/-- Insert a list of emitted spikes into a timestamp-sorted event queue. -/
def enqueueEvents (emitted queue : List SpikeEvent) : List SpikeEvent :=
  emitted.foldl (fun q e => insertEvent e q) queue

/-- Pop the earliest event from the queue, process it, and enqueue any emitted spikes. -/
def stepQueue (net : SpikingNet) (queue : List SpikeEvent) :
    SpikingNet × List SpikeEvent × Option (Nat × Nat) :=
  match queue with
  | [] => (net, [], none)
  | ev :: rest =>
    let res := processSpike net ev
    let q' := enqueueEvents res.emitted rest
    (res.net, q', if res.fired then some (ev.dst, ev.time) else none)

/-- Trace state tracking the evolving spiking network together with each neuron's
    reverse-chronological firing timestamp log (`fireLog i`). -/
structure TraceState where
  net     : SpikingNet
  fireLog : Nat → List Nat

/-- Execute a single `processSpike` step and append any firing timestamp to `fireLog`. -/
def TraceState.step (st : TraceState) (ev : SpikeEvent) : TraceState :=
  let res := processSpike st.net ev
  { net     := res.net
    fireLog := fun i =>
      if res.fired && (i == ev.dst) then ev.time :: st.fireLog i
      else st.fireLog i }

/-- Execute an entire list of spike events starting from `st`. -/
def TraceState.run (st : TraceState) (evs : List SpikeEvent) : TraceState :=
  evs.foldl TraceState.step st

/-- Count spikes emitted by neuron `i` within closed time window `[t0, t0 + T]`. -/
def spikesInWindow (log : List Nat) (t0 T : Nat) : Nat :=
  (log.filter (fun t => decide (t0 ≤ t) && decide (t ≤ t0 + T))).length

/-! ## Theorem 2: Refractory-Bounded Firing Rate (`spiking_bounded_firing_rate`) -/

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

/-- Invariant linking a neuron's live `LifNeuron` refractory state to its recorded `fireLog`. -/
def TraceInvariant (st : TraceState) (i R : Nat) : Prop :=
  (st.net.neurons i).refractory = R ∧
  RevRefractorySpaced R (st.fireLog i) ∧
  match st.fireLog i with
  | []     => (st.net.neurons i).lastSpike = none
  | t :: _ => (st.net.neurons i).lastSpike = some t

private theorem traceState_step_preserves_inv (st : TraceState) (ev : SpikeEvent) (i R : Nat)
    (hinv : TraceInvariant st i R) :
    TraceInvariant (st.step ev) i R := by
  rcases hinv with ⟨href, hsp, hlast⟩
  unfold TraceInvariant TraceState.step processSpike
  dsimp only
  by_cases hid : i = ev.dst
  · subst hid
    simp only [beq_self_eq_true]
    split
    · -- Refractory: does not fire, refractory & lastSpike unchanged
      next _ =>
      simp only [beq_self_eq_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact ⟨href, hsp, hlast⟩
    · next hnotRef =>
      split
      · -- Fires at ev.time!
        simp only [beq_self_eq_true, Bool.true_and, ↓reduceIte]
        refine ⟨href, ?_, trivial⟩
        cases hlog : st.fireLog ev.dst with
        | nil => exact ⟨(fun _ hs => by cases hs), trivial⟩
        | cons tPrev rest =>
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
      · -- Sub-threshold: does not fire, refractory & lastSpike unchanged
        simp only [beq_self_eq_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact ⟨href, hsp, hlast⟩
  · -- Different neuron `i ≠ ev.dst`: state and fireLog completely untouched
    have hbeq : (i == ev.dst) = false := beq_false_of_ne hid
    simp only [hbeq, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    split
    · simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      exact ⟨href, hsp, hlast⟩
    · split
      · simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        exact ⟨href, hsp, hlast⟩
      · simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        exact ⟨href, hsp, hlast⟩

private theorem traceState_run_preserves_inv (evs : List SpikeEvent) (i R : Nat) :
    ∀ st : TraceState, TraceInvariant st i R → TraceInvariant (st.run evs) i R := by
  induction evs with
  | nil => intro st h; exact h
  | cons ev rest ih =>
    intro st h
    exact ih (st.step ev) (traceState_step_preserves_inv st ev i R h)

/-- Bounded Firing Rate & Anti-Runaway Stability Theorem (`spiking_bounded_firing_rate`):
    For ANY spiking network, ANY neuron `i` with refractory period `R ≥ 1` starting
    from rest (`lastSpike = none`), ANY arbitrary sequence of incoming `SpikeEvent`s,
    and ANY time window `[t0, t0 + T]` of width `T`, neuron `i` emits at most
    `T / R + 1` spikes during `[t0, t0 + T]`. -/
theorem spiking_bounded_firing_rate (net : SpikingNet) (evs : List SpikeEvent)
    (i R t0 T : Nat)
    (hR : 1 ≤ R)
    (href : (net.neurons i).refractory = R)
    (hinit : (net.neurons i).lastSpike = none) :
    let st₀ : TraceState := { net := net, fireLog := fun _ => [] }
    spikesInWindow ((st₀.run evs).fireLog i) t0 T ≤ T / R + 1 := by
  intro st₀
  have hinv0 : TraceInvariant st₀ i R := ⟨href, trivial, hinit⟩
  have hinvN := traceState_run_preserves_inv evs i R st₀ hinv0
  exact revRefractorySpaced_window_bound hR _ hinvN.2.1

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

/-- Synaptic weight for the 2-input coincidence detector with window `Δ`: `W = 2^(Δ + 1)`. -/
def coincidenceWeight (Δ : Nat) : Int :=
  ((2 ^ (Δ + 1) : Nat) : Int)

/-- Concrete 2-input spiking coincidence-detector reservoir network for window `Δ`:
    - Neurons `0` and `1`: two sensory input channels;
    - Neuron `2`: LIF coincidence detector (`leak = 1/2`, `threshold = 2^(Δ+1) + 2`,
      `refractory = 1`, `membrane = 0`);
    - Neuron `3`: readout output neuron receiving weight `1` with causal delay `1`. -/
def coincidenceNet (Δ : Nat) : SpikingNet where
  numNeurons := 4
  neurons := fun _ =>
    { membrane   := 0
      threshold  := ((2 ^ (Δ + 1) + 2 : Nat) : Int)
      leakNum    := 1
      leakDen    := 2
      refractory := 1
      lastUpdate := 0
      lastSpike  := none
      resetVal   := 0 }
  weights := fun src dst =>
    if src == 2 && dst == 3 then 1 else 0
  delays := fun _ _ => 1

/-- Construct the chronologically ordered pair of input spikes arriving at times `t1` and `t2`. -/
def coincidenceInputEvents (Δ t1 t2 : Nat) : SpikeEvent × SpikeEvent :=
  let evA : SpikeEvent := { time := t1, src := 0, dst := 2, weight := coincidenceWeight Δ }
  let evB : SpikeEvent := { time := t2, src := 1, dst := 2, weight := coincidenceWeight Δ }
  if t1 ≤ t2 then (evA, evB) else (evB, evA)

/-- Exact 2-Input Coincidence Detection Theorem (`spiking_reservoir_coincidence_detector`):
    For ANY coincidence window `Δ : Nat` and ANY arrival timestamps `t1, t2 : Nat`
    of the two input spikes (in either order):
    1. The first spike alone NEVER triggers the coincidence detector (`r1.fired = false`),
    2. The second spike triggers the coincidence detector (`r2.fired = true`)
       IF AND ONLY IF both inputs arrive within window `Δ` (`t1 ≤ t2 + Δ ∧ t2 ≤ t1 + Δ`), and
    3. Whenever it fires, it emits the exact causal output spike to readout neuron `3`
       at timestamp `max t1 t2 + 1`. -/
theorem spiking_reservoir_coincidence_detector (Δ t1 t2 : Nat) :
    let (ev1, ev2) := coincidenceInputEvents Δ t1 t2
    let r1 := processSpike (coincidenceNet Δ) ev1
    let r2 := processSpike r1.net ev2
    r1.fired = false ∧
    (r2.fired = true ↔ (t1 ≤ t2 + Δ ∧ t2 ≤ t1 + Δ)) ∧
    (r2.fired = true →
      r2.emitted = [{ time := max t1 t2 + 1, src := 2, dst := 3, weight := 1 }]) := by
  -- Factor out the common proof for ordered timestamps `a ≤ b`
  have hordered : ∀ (a b s1 s2 : Nat), a ≤ b →
      let ev1 : SpikeEvent := { time := a, src := s1, dst := 2, weight := coincidenceWeight Δ }
      let ev2 : SpikeEvent := { time := b, src := s2, dst := 2, weight := coincidenceWeight Δ }
      let r1 := processSpike (coincidenceNet Δ) ev1
      let r2 := processSpike r1.net ev2
      r1.fired = false ∧
      (r2.fired = true ↔ b - a ≤ Δ) ∧
      (r2.fired = true → r2.emitted = [{ time := b + 1, src := 2, dst := 3, weight := 1 }]) := by
    intro a b s1 s2 hab
    dsimp only
    have hleak0 : applyLeak (0 : Int) 1 2 (a - 0) = 0 := by
      have h := applyLeak_half_nat 0 (a - 0)
      simpa using h
    have hsub1 : ¬ (0 + coincidenceWeight Δ ≥ ((2 ^ (Δ + 1) + 2 : Nat) : Int)) := by
      unfold coincidenceWeight
      omega
    have hr1_eq : processSpike (coincidenceNet Δ)
        { time := a, src := s1, dst := 2, weight := coincidenceWeight Δ } =
        { net :=
            { (coincidenceNet Δ) with
              neurons := fun i =>
                if i == 2 then
                  { (coincidenceNet Δ).neurons 2 with
                    membrane   := 0 + coincidenceWeight Δ
                    lastUpdate := a }
                else (coincidenceNet Δ).neurons i }
          fired := false
          emitted := [] } := by
      unfold processSpike
      dsimp only [coincidenceNet, LifNeuron.isRefractory]
      rw [hleak0]
      simp only [hsub1, Bool.false_eq_true, ↓reduceIte]
    rw [hr1_eq]
    dsimp only
    have hzero_add : 0 + coincidenceWeight Δ = ((2 ^ (Δ + 1) : Nat) : Int) := by
      unfold coincidenceWeight; omega
    have hleak2 : applyLeak (0 + coincidenceWeight Δ) 1 2 (b - a) =
        ((2 ^ (Δ + 1) / 2 ^ (b - a) : Nat) : Int) := by
      rw [hzero_add]
      exact applyLeak_half_nat (2 ^ (Δ + 1)) (b - a)
    have hcond_iff :
        ((2 ^ (Δ + 1) / 2 ^ (b - a) : Nat) : Int) + coincidenceWeight Δ ≥
          ((2 ^ (Δ + 1) + 2 : Nat) : Int) ↔ b - a ≤ Δ := by
      unfold coincidenceWeight
      rw [← pow2_decay_ge_two_iff Δ (b - a)]
      omega
    have hemit : emitSpikesFrom
        { (coincidenceNet Δ) with
          neurons := fun i =>
            if i == 2 then
              { (coincidenceNet Δ).neurons 2 with
                membrane   := 0 + coincidenceWeight Δ
                lastUpdate := a }
            else (coincidenceNet Δ).neurons i } 2 b =
        [{ time := b + 1, src := 2, dst := 3, weight := 1 }] := by
      unfold emitSpikesFrom coincidenceNet
      rfl
    refine ⟨rfl, ?_, ?_⟩
    · unfold processSpike
      simp only [coincidenceNet, LifNeuron.isRefractory, beq_self_eq_true, ↓reduceIte,
        Bool.false_eq_true]
      rw [hleak2]
      split
      · next hge =>
        simp only [true_iff]
        exact hcond_iff.mp hge
      · next hlt =>
        simp only [Bool.false_eq_true, false_iff]
        intro hle
        exact hlt (hcond_iff.mpr hle)
    · intro hfired
      unfold processSpike at hfired ⊢
      simp only [coincidenceNet, LifNeuron.isRefractory, beq_self_eq_true, ↓reduceIte,
        Bool.false_eq_true] at hfired ⊢
      rw [hleak2] at hfired ⊢
      split at hfired
      · next hge =>
        simp only [hge, ↓reduceIte]
        exact hemit
      · simp at hfired
  by_cases hle : t1 ≤ t2
  · simp only [coincidenceInputEvents, hle, ↓reduceIte]
    have h := hordered t1 t2 0 1 hle
    refine ⟨h.1, ?_, ?_⟩
    · rw [h.2.1]; omega
    · intro hf
      have he := h.2.2 hf
      have hmax : max t1 t2 = t2 := Nat.max_eq_right hle
      rw [hmax]
      exact he
  · simp only [coincidenceInputEvents, hle, ↓reduceIte]
    have hle' : t2 ≤ t1 := by omega
    have h := hordered t2 t1 1 0 hle'
    refine ⟨h.1, ?_, ?_⟩
    · rw [h.2.1]; omega
    · intro hf
      have he := h.2.2 hf
      have hmax : max t1 t2 = t1 := Nat.max_eq_left hle'
      rw [hmax]
      exact he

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

/-- Adversarial counterexample: with `refractory = 0`, delivering `k` spikes at the
    exact same timestamp `t = 5` causes `k` firings inside a `T = 0` window! -/
theorem zero_refractory_unbounded_burst (k : Nat) :
    let ev : SpikeEvent := { time := 5, src := 0, dst := 0, weight := 1 }
    let st₀ : TraceState := { net := zeroRefractoryNet, fireLog := fun _ => [] }
    spikesInWindow ((st₀.run (List.replicate k ev)).fireLog 0) 5 0 = k := by
  intro ev st₀
  suffices ∀ (m : Nat) (st : TraceState),
      (st.net.neurons 0).refractory = 0 →
      (st.net.neurons 0).threshold = 1 →
      (st.net.neurons 0).membrane = 0 →
      (st.net.neurons 0).resetVal = 0 →
      (st.net.neurons 0).leakNum = 1 →
      (st.net.neurons 0).leakDen = 1 →
      (st.net.neurons 0).lastUpdate ≤ 5 →
      (match (st.net.neurons 0).lastSpike with | none => True | some ts => ts ≤ 5) →
      spikesInWindow ((st.run (List.replicate m ev)).fireLog 0) 5 0 =
        spikesInWindow (st.fireLog 0) 5 0 + m by
    have h := this k st₀ rfl rfl rfl rfl rfl rfl (by change 0 ≤ 5; omega) trivial
    simpa [st₀, spikesInWindow] using h
  intro m
  induction m with
  | zero =>
    intro st _ _ _ _ _ _ _ _
    simp [TraceState.run]
  | succ j ih =>
    intro st href hthr hmem hres hln hld hlu hls
    simp only [List.replicate_succ, TraceState.run, List.foldl_cons]
    have hleak0 : applyLeak 0 1 1 (5 - (st.net.neurons 0).lastUpdate) = 0 := by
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
    have hge1 : (0 : Int) + 1 ≥ 1 := by omega
    have hstep_fired : (processSpike st.net ev).fired = true := by
      unfold processSpike
      dsimp only [ev]
      rw [hnotRef]
      simp only [Bool.false_eq_true, ↓reduceIte, hmem, hln, hld, hleak0, hthr, hge1]
    have hstep_n : ((st.step ev).net.neurons 0) =
        { st.net.neurons 0 with membrane := 0, lastUpdate := 5, lastSpike := some 5 } := by
      unfold TraceState.step processSpike
      dsimp only [ev]
      rw [hnotRef]
      simp only [Bool.false_eq_true, ↓reduceIte, hmem, hln, hld, hleak0, hthr, hres, hge1,
        beq_self_eq_true]
    have hstep_log : (st.step ev).fireLog 0 = 5 :: st.fireLog 0 := by
      unfold TraceState.step
      dsimp only [ev]
      rw [hstep_fired]
      rfl
    have hrec := ih (st.step ev)
      (by rw [hstep_n]; exact href)
      (by rw [hstep_n]; exact hthr)
      (by rw [hstep_n])
      (by rw [hstep_n]; exact hres)
      (by rw [hstep_n]; exact hln)
      (by rw [hstep_n]; exact hld)
      (by rw [hstep_n]; dsimp only; omega)
      (by rw [hstep_n]; dsimp only; omega)
    change spikesInWindow (((st.step ev).run (List.replicate j ev)).fireLog 0) 5 0 =
      spikesInWindow (st.fireLog 0) 5 0 + (j + 1)
    rw [hrec, hstep_log]
    unfold spikesInWindow
    simp only [List.filter_cons, Nat.add_zero, Nat.le_refl, decide_true, Bool.and_self, ↓reduceIte,
      List.length_cons]
    omega

/-! ## Bridge to `Wrela.Semantics.BudgetExpr` -/

/-- Exact Wrela step/energy budget upper-bounding `T / R + 1` spikes over window `T`
    for a refractory period `R ≥ 1`: `ceilDiv T R + 1`. -/
def spikingRateBudget (R : Nat) : Wrela.Semantics.BudgetExpr :=
  { linNum := 1, linDen := R, logMul := 0, quadMul := 0, constVal := 1 }

theorem spikingRateBudget_bounds_firing_rate (R T : Nat) (hR : 1 ≤ R) :
    T / R + 1 ≤ (spikingRateBudget R).eval T := by
  unfold spikingRateBudget Wrela.Semantics.BudgetExpr.eval Wrela.Semantics.ceilDiv
  have hne : (R == 0) = false := beq_false_of_ne (by omega)
  simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  have hdiv : T / R ≤ (T + R - 1) / R := Nat.div_le_div_right (by omega)
  omega

end Wrela.Isa.Spiking
