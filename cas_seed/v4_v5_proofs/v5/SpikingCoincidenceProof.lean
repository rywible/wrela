/-
  SpikingCoincidenceProof.lean:
  v5+ AC 4 — Event-driven float-free integer LIF spiking coincidence detector,
  strict spike causality, and refractory-bounded firing-rate stability proof
  matching `specs/v5/spiking_coincidence.wrela` and `Wrela.Isa.Spiking`.

  Zero `sorry`, zero custom axioms, zero `native_decide` / `bv_decide`, zero floats.
-/
import Wrela.Isa.Spiking

namespace WrelaV4V5.SpikingCoincidence

open Wrela.Isa.Spiking

/-- Strict spike causality (`evOut.time ≥ evIn.time + 1 > evIn.time`) for `coincidenceNet Δ`. -/
theorem spiking_causality_verified (Δ : Nat) (evIn : SpikeEvent) :
    ∀ evOut ∈ (processSpike (coincidenceNet Δ) evIn).emitted,
      evIn.time + 1 ≤ evOut.time ∧ evIn.time < evOut.time :=
  spiking_causality (coincidenceNet Δ) evIn 1 (by decide) (fun _ _ => by simp [coincidenceNet])

/-- General exact 2-input LIF coincidence detector theorem for ANY coincidence window `Δ`:
    - isolated first spike NEVER fires,
    - second spike fires IFF `|t1 - t2| ≤ Δ`,
    - firing emits the exact causal spike at `max t1 t2 + 1`. -/
theorem spiking_coincidence_iff_verified (Δ t1 t2 : Nat) :
    let (ev1, ev2) := coincidenceInputEvents Δ t1 t2
    let r1 := processSpike (coincidenceNet Δ) ev1
    let r2 := processSpike r1.net ev2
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
    let r1a := processSpike (coincidenceNet 1) ev1a
    let r2a := processSpike r1a.net ev2a
    let (ev1b, ev2b) := coincidenceInputEvents 1 10 13
    let r1b := processSpike (coincidenceNet 1) ev1b
    let r2b := processSpike r1b.net ev2b
    r1a.fired = false ∧ r2a.fired = true ∧
    r2a.emitted = [{ time := 12, src := 2, dst := 3, weight := 1 }] ∧
    r1b.fired = false ∧ r2b.fired = false := by
  have ha := spiking_reservoir_coincidence_detector 1 10 11
  have hb := spiking_reservoir_coincidence_detector 1 10 13
  have haFire : (processSpike (processSpike (coincidenceNet 1) (coincidenceInputEvents 1 10 11).1).net
                  (coincidenceInputEvents 1 10 11).2).fired = true :=
    ha.2.1.mpr ⟨by decide, by decide⟩
  have haEmit := ha.2.2 haFire
  have hbNoFire : (processSpike (processSpike (coincidenceNet 1) (coincidenceInputEvents 1 10 13).1).net
                    (coincidenceInputEvents 1 10 13).2).fired = false := by
    cases hf : (processSpike (processSpike (coincidenceNet 1) (coincidenceInputEvents 1 10 13).1).net
                  (coincidenceInputEvents 1 10 13).2).fired with
    | false => rfl
    | true =>
      have hbad := hb.2.1.mp hf
      omega
  exact ⟨ha.1, haFire, haEmit, hb.1, hbNoFire⟩

/-- Refractory-bounded firing-rate stability & Wrela budget theorem:
    for ANY neuron with refractory period `R ≥ 1` (e.g. `R = 10` ticks over `T = 99` ticks → ≤ 10 spikes),
    arbitrary event streams produce at most `T / R + 1 ≤ (spikingRateBudget R).eval T` spikes! -/
theorem spiking_bounded_firing_rate_verified (net : SpikingNet) (evs : List SpikeEvent)
    (i R t0 T : Nat) (hR : 1 ≤ R)
    (href : (net.neurons i).refractory = R)
    (hinit : (net.neurons i).lastSpike = none) :
    let st0 : TraceState := { net := net, fireLog := fun _ => [] }
    spikesInWindow ((st0.run evs).fireLog i) t0 T ≤ T / R + 1 ∧
    spikesInWindow ((st0.run evs).fireLog i) t0 T ≤ (spikingRateBudget R).eval T := by
  have h1 := spiking_bounded_firing_rate net evs i R t0 T hR href hinit
  have h2 := spikingRateBudget_bounds_firing_rate R T hR
  exact ⟨h1, Nat.le_trans h1 h2⟩

/-- Concrete `REFRACTORY_TICKS = 10`, 100-tick half-open (`[t0, t0 + 99]`) window bound (`≤ 10` spikes). -/
theorem spiking_spec_window_cap_10 (net : SpikingNet) (evs : List SpikeEvent) (i t0 : Nat)
    (href : (net.neurons i).refractory = 10) (hinit : (net.neurons i).lastSpike = none) :
    let st0 : TraceState := { net := net, fireLog := fun _ => [] }
    spikesInWindow ((st0.run evs).fireLog i) t0 99 ≤ 10 := by
  have h := spiking_bounded_firing_rate net evs i 10 t0 99 (by decide) href hinit
  simpa using h

/-- Adversarial zero-refractory runaway instability witness: `refractory = 0` allows
    arbitrary `k`-spike bursts in a zero-width window! -/
theorem spiking_zero_refractory_runaway_witness (k : Nat) :
    let ev : SpikeEvent := { time := 5, src := 0, dst := 0, weight := 1 }
    let st0 : TraceState := { net := zeroRefractoryNet, fireLog := fun _ => [] }
    spikesInWindow ((st0.run (List.replicate k ev)).fireLog 0) 5 0 = k :=
  zero_refractory_unbounded_burst k

end WrelaV4V5.SpikingCoincidence
