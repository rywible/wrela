/-
  SpikingCoincidenceProof.lean:
  v5+ AC 4 — Event-driven float-free integer LIF spiking coincidence detector,
  strict spike causality, and refractory-bounded firing-rate stability proof
  matching `specs/v5/spiking_coincidence.wrela` and `WrelaTargets.Isa.Spiking`.

  Zero `sorry`, zero custom axioms, zero `native_decide` / `bv_decide`, zero floats.
-/
import WrelaTargets.Isa.Spiking

namespace WrelaDomainTargets.SpikingCoincidence

open WrelaTargets.Isa.Spiking

/-- Strict spike causality (`evOut.time ≥ evIn.time + 1 > evIn.time`) for `coincidenceNet Δ`. -/
theorem spiking_causality_verified (Δ : Nat) (evIn : SpikeEvent) (res : StepResult)
    (hstep : processSpike (coincidenceNet Δ) evIn = some res) :
    ∀ evOut ∈ res.emitted,
      evIn.time + 1 ≤ evOut.time ∧ evIn.time < evOut.time :=
  spiking_causality (coincidenceNet Δ) evIn res 1 hstep (by decide) (fun _ _ => by simp [coincidenceNet])

/-- General exact 2-input LIF coincidence detector theorem for ANY coincidence window `Δ`:
    - both chronological `processSpike` steps succeed without causal fault,
    - isolated first spike NEVER fires,
    - second spike fires IFF `|t1 - t2| ≤ Δ`,
    - firing emits the exact causal spike at `max t1 t2 + 1`. -/
theorem spiking_coincidence_iff_verified (Δ t1 t2 : Nat) :
    let (ev1, ev2) := coincidenceInputEvents Δ t1 t2
    ∃ r1 r2 : StepResult,
      processSpike (coincidenceNet Δ) ev1 = some r1 ∧
      processSpike r1.net ev2 = some r2 ∧
      r1.fired = false ∧
      (r2.fired = true ↔ (t1 ≤ t2 + Δ ∧ t2 ≤ t1 + Δ)) ∧
      (r2.fired = true →
        r2.emitted = [{ time := max t1 t2 + 1, src := 2, dst := 3, weight := 1 }]) :=
  spiking_reservoir_coincidence_detector Δ t1 t2

/-- Concrete `Δ = 1` coincidence window instantiation matching `specs/v5/spiking_coincidence.wrela`:
    coincident spikes at `t1 = 10, t2 = 11` fire and emit at `t = 12`, while non-coincident
    spikes at `t1 = 10, t2 = 13` stay strictly sub-threshold. -/
theorem spiking_coincidence_window1_examples :
    let (ev1a, ev2a) := coincidenceInputEvents 1 10 11
    let (ev1b, ev2b) := coincidenceInputEvents 1 10 13
    ∃ r1a r2a r1b r2b : StepResult,
      processSpike (coincidenceNet 1) ev1a = some r1a ∧
      processSpike r1a.net ev2a = some r2a ∧
      processSpike (coincidenceNet 1) ev1b = some r1b ∧
      processSpike r1b.net ev2b = some r2b ∧
      r1a.fired = false ∧ r2a.fired = true ∧
      r2a.emitted = [{ time := 12, src := 2, dst := 3, weight := 1 }] ∧
      r1b.fired = false ∧ r2b.fired = false := by
  rcases spiking_reservoir_coincidence_detector 1 10 11 with ⟨r1a, r2a, ha1, ha2, haf1, haiff, haemit⟩
  rcases spiking_reservoir_coincidence_detector 1 10 13 with ⟨r1b, r2b, hb1, hb2, hbf1, hbiff, _⟩
  have haFire : r2a.fired = true := haiff.mpr ⟨by decide, by decide⟩
  have hbNoFire : r2b.fired = false := by
    cases hf : r2b.fired with
    | false => rfl
    | true =>
      have hbad := hbiff.mp hf
      omega
  exact ⟨r1a, r2a, r1b, r2b, ha1, ha2, hb1, hb2, haf1, haFire, haemit haFire, hbf1, hbNoFire⟩

/-- Closed-loop refractory-bounded firing-rate stability & Wrela budget theorem:
    over the recurrent priority-queue simulator `QueueState.run`, for ANY neuron with
    refractory period `R ≥ 1` (e.g. `R = 10` ticks over `T = 99` ticks → ≤ 10 spikes)
    and strictly positive axonal delays, arbitrary closed-loop execution produces a sorted
    queue and at most `T / R + 1 ≤ (spikingRateBudget R).eval T` spikes! -/
theorem spiking_bounded_firing_rate_verified (net : SpikingNet) (q0 : List SpikeEvent)
    (steps i R t0 T : Nat) (hR : 1 ≤ R)
    (hsorted : QueueSorted q0)
    (hdelay : ∀ a b, 1 ≤ net.delays a b)
    (horder : ∀ e ∈ q0, ∀ j, (net.neurons j).lastUpdate ≤ e.time)
    (href : (net.neurons i).refractory = R)
    (hinit : (net.neurons i).lastSpike = none) :
    let st0 : QueueState := { net := net, queue := q0, fireLog := fun _ => [] }
    ∃ stN : QueueState,
      st0.run steps = some stN ∧
      QueueSorted stN.queue ∧
      spikesInWindow (stN.fireLog i) t0 T ≤ T / R + 1 ∧
      spikesInWindow (stN.fireLog i) t0 T ≤ (spikingRateBudget R).eval T := by
  intro st0
  rcases spiking_bounded_firing_rate net q0 steps i R t0 T hR hsorted hdelay horder href hinit with
    ⟨stN, hrun, hq, hbound⟩
  exact ⟨stN, hrun, hq, hbound, Nat.le_trans hbound (spikingRateBudget_bounds_firing_rate R T hR)⟩

/-- Concrete `REFRACTORY_TICKS = 10`, 100-tick closed (`[t0, t0 + 99]`) window bound (`≤ 10` spikes). -/
theorem spiking_spec_window_cap_10 (net : SpikingNet) (q0 : List SpikeEvent)
    (steps i t0 : Nat)
    (hsorted : QueueSorted q0)
    (hdelay : ∀ a b, 1 ≤ net.delays a b)
    (horder : ∀ e ∈ q0, ∀ j, (net.neurons j).lastUpdate ≤ e.time)
    (href : (net.neurons i).refractory = 10)
    (hinit : (net.neurons i).lastSpike = none) :
    let st0 : QueueState := { net := net, queue := q0, fireLog := fun _ => [] }
    ∃ stN : QueueState,
      st0.run steps = some stN ∧
      QueueSorted stN.queue ∧
      spikesInWindow (stN.fireLog i) t0 99 ≤ 10 := by
  intro st0
  rcases spiking_bounded_firing_rate net q0 steps i 10 t0 99 (by decide) hsorted hdelay horder href hinit with
    ⟨stN, hrun, hq, hbound⟩
  exact ⟨stN, hrun, hq, by simpa using hbound⟩

/-- Adversarial zero-refractory runaway instability witness: `refractory = 0` allows
    arbitrary `k`-spike bursts in a zero-width window! -/
theorem spiking_zero_refractory_runaway_witness (k : Nat) :
    let ev : SpikeEvent := { time := 5, src := 0, dst := 0, weight := 1 }
    let st0 : QueueState := { net := zeroRefractoryNet, queue := List.replicate k ev, fireLog := fun _ => [] }
    ∃ stN : QueueState,
      st0.run k = some stN ∧
      spikesInWindow (stN.fireLog 0) 5 0 = k :=
  zero_refractory_unbounded_burst k

end WrelaDomainTargets.SpikingCoincidence
