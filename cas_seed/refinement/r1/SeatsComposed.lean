/-
  AU-R1 Three-Step Composed Proof #1: Seats (`Representation → Algorithm → Contract`).

  Composes two verified `TotalRefinementJudgment` steps:
    Step 1 (`seats_step1_rep_to_alg`):  64-bit Bitmask Rep ──[seatsRel12, πSeats1]──► Sorted-Set Alg
    Step 2 (`seats_step2_alg_to_spec`): Sorted-Set Alg     ──[seatsRel23, πSeats2]──► Seat Predicate Contract
  into the end-to-end 3-step theorem:
    `seats_three_step_composed` via `TotalRefinementJudgment.compSameProfile`!

  100% target-neutral: imports ONLY `SeatsShared` and `WrelaCore.Refinement.Composition`
  (ZERO import path to `WrelaCore.Isa.Rv64`, `WrelaTargets`, or `WrelaCI`).
-/
import SeatsShared
import WrelaCore.Refinement.Composition

namespace AuR1.Seats.Composed

open WrelaCore.Core.RelationalContract
open WrelaCore.Refinement
open AuR1.Seats

/-- Step 1 cost bridge: Bitmask rep (`64`) ≤ Sorted-Set alg (`16`) + overhead `48` in `seat_ops`. -/
def seatsBridge12 : CostBridge seatsRepLayer.costAlg seatsAlgLayer.costAlg :=
  CostBridge.ofSameAlg (CostAlgebra.nat seatCostUnit) 48

/-- Step 2 cost bridge: Sorted-Set alg (`16`) ≤ Contract (`0`) + overhead `16` in `seat_ops`. -/
def seatsBridge23 : CostBridge seatsAlgLayer.costAlg seatsSpecLayer.costAlg :=
  CostBridge.ofSameAlg (CostAlgebra.nat seatCostUnit) 16

/-- Step 1 (`Representation → Algorithm`): concrete 64-bit bitmask refines strictly-sorted
    finite-set algorithm under `seatsProfile` (framing, WFStutter, cost bound, durability). -/
theorem seats_step1_rep_to_alg :
    TotalRefinementJudgment seatsProfile seatsRel12 piSeats1
      (EnvAssumption.trivial () ())
      seatsRepLayer seatsAlgLayer seatsBridge12 := by
  refine ⟨seatsRep_wellFormed, ?_⟩
  refine
    { init_sim := ?_
      dom_preserve := fun _ _ _ _ _ _ _ _ _ _ _ => trivial
      accept_preserve := ?_
      step_sim := ?_
      env_discipline := fun _ _ _ _ => trivial
      frame_law := ?_
      stutter_law := ?_
      stutter_discipline := fun h => by cases h
      cost_law := ?_
      recovery_law := ?_ }
  · intro _ sc ⟨hmask, hepoch, _, _⟩
    refine ⟨{ takenList := [], epoch := 0 }, ⟨rfl, rfl⟩, hepoch, ?_⟩
    intro k
    rw [hmask]; simp
  · intro _ _ _ sc sm _ _ ⟨_, hbits⟩ _ _ _
    constructor
    · rintro ⟨k, hk⟩
      have hdec := (hbits k).symm.trans hk
      exact ⟨k, of_decide_eq_false hdec⟩
    · rintro ⟨k, hk⟩
      refine ⟨k, (hbits k).trans ?_⟩
      exact decide_eq_false hk
  · intro _ _ _ _ sc sm _ sc' outC effsC _ ⟨hepoch, hbits⟩ _ _ _ hstep
    have hlfEq : leastFree (seatRepLookup sc) = leastFree (seatAlgLookup sm) := by
      apply leastFree_congr
      intro k hk
      simp only [seatRepLookup, seatAlgLookup, hk, ↓reduceDIte]
      exact hbits ⟨k, hk⟩
    dsimp only [seatsRepLayer, seatRepContract] at hstep
    cases hl : leastFree (seatRepLookup sc) with
    | some k =>
      rw [hl] at hstep
      obtain ⟨rfl, rfl, rfl⟩ := hstep
      refine ⟨{ takenList := insertSorted k sm.takenList, epoch := sm.epoch }, ?_, hepoch, ?_⟩
      · dsimp only [seatsAlgLayer, seatAlgContract]
        rw [← hlfEq, hl]
        exact ⟨rfl, rfl, rfl⟩
      · intro j
        rw [getLsbD_setSeatBit, decide_mem_insertSorted]
        by_cases hjk : j = k
        · simp [hjk]
        · simp only [hjk, ↓reduceIte]; exact hbits j
    | none =>
      rw [hl] at hstep
      obtain ⟨rfl, rfl, rfl⟩ := hstep
      refine ⟨sm, ?_, hepoch, hbits⟩
      dsimp only [seatsAlgLayer, seatAlgContract]
      rw [← hlfEq, hl]
      exact ⟨rfl, rfl, rfl⟩
  · intro _
    refine ⟨fun sc sm _ ⟨hepoch, _⟩ _ _ => hepoch, ?_⟩
    intro _ _ sc sm _ sc' outC effsC _ _ _ _ _ hstep
    dsimp only [seatsRepLayer, seatRepContract] at hstep ⊢
    cases hl : leastFree (seatRepLookup sc) with
    | some k => rw [hl] at hstep; rw [hstep.1]
    | none => rw [hl] at hstep; rw [hstep.1]
  · intro _
    refine WFStutter.ofRankFn (· < ·) (fun sc => sc.dirtyScrub) Nat.lt_wfRel.wf ?_
    intro sc sm sc' ⟨hepoch, hbits⟩ _ _ ⟨hpos, hsc'⟩
    subst hsc'
    exact Or.inl ⟨⟨hepoch, hbits⟩, by dsimp only; omega⟩
  · intro _ _ _ _ _ _ _ _ _ _ _
    show 64 ≤ 16 + 48
    omega
  · intro _
    refine
      { durable_agree := fun sc sm ⟨hepoch, _⟩ _ _ => ⟨hepoch, rfl⟩
        clean_cut_admissible_c := fun _ _ => rfl
        clean_cut_admissible_a := fun _ _ => rfl
        crash_cut_valid := fun _ _ _ _ => trivial
        recover_sim := ?_ }
    intro sc sm dC ⟨hepoch, hbits⟩ _ hmInv hcutC
    subst hcutC
    exact ⟨sm, rfl, trivial, hmInv, ⟨hepoch, hbits⟩, rfl, rfl, rfl, rfl⟩

/-- Step 2 (`Algorithm → Contract`): strictly-sorted finite-set algorithm refines the
    declarative mathematical seats predicate contract under `seatsProfile`. -/
theorem seats_step2_alg_to_spec :
    TotalRefinementJudgment seatsProfile seatsRel23 piSeats2
      (EnvAssumption.trivial () ())
      seatsAlgLayer seatsSpecLayer seatsBridge23 := by
  refine ⟨seatsAlg_wellFormed, ?_⟩
  refine
    { init_sim := ?_
      dom_preserve := fun _ _ _ _ _ _ _ _ _ _ _ => trivial
      accept_preserve := ?_
      step_sim := ?_
      env_discipline := fun _ _ _ _ => trivial
      frame_law := ?_
      stutter_law := ?_
      stutter_discipline := fun h => by cases h
      cost_law := ?_
      recovery_law := ?_ }
  · intro _ sm ⟨hl, hepoch⟩
    refine ⟨{ taken := fun _ => false, epoch := 0 }, ⟨fun _ => rfl, rfl⟩, hepoch, ?_⟩
    intro k
    rw [hl]; simp
  · intro _ _ _ sm sa _ _ ⟨_, hmem⟩ _ _ _
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k, (hmem k).symm.trans (decide_eq_false hk)⟩
    · rintro ⟨k, hk⟩
      exact ⟨k, of_decide_eq_false ((hmem k).trans hk)⟩
  · intro _ _ _ _ sm sa _ sm' outM effsM _ ⟨hepoch, hmem⟩ _ _ _ hstep
    have hlfEq : leastFree (seatAlgLookup sm) = leastFree (seatSpecLookup sa) := by
      apply leastFree_congr
      intro k hk
      simp only [seatAlgLookup, seatSpecLookup, hk, ↓reduceDIte]
      exact hmem ⟨k, hk⟩
    dsimp only [seatsAlgLayer, seatAlgContract] at hstep
    cases hl : leastFree (seatAlgLookup sm) with
    | some k =>
      rw [hl] at hstep
      obtain ⟨rfl, rfl, rfl⟩ := hstep
      refine ⟨{ taken := fun j => if j = k then true else sa.taken j, epoch := sa.epoch }, ?_, hepoch, ?_⟩
      · dsimp only [seatsSpecLayer, seatSpecContract]
        rw [← hlfEq, hl]
        exact ⟨rfl, rfl, rfl⟩
      · intro j
        rw [decide_mem_insertSorted]
        by_cases hjk : j = k
        · simp [hjk]
        · simp only [hjk, ↓reduceIte]; exact hmem j
    | none =>
      rw [hl] at hstep
      obtain ⟨rfl, rfl, rfl⟩ := hstep
      refine ⟨sa, ?_, hepoch, hmem⟩
      dsimp only [seatsSpecLayer, seatSpecContract]
      rw [← hlfEq, hl]
      exact ⟨rfl, rfl, rfl⟩
  · intro _
    refine ⟨fun sm sa _ ⟨hepoch, _⟩ _ _ => hepoch, ?_⟩
    intro _ _ sm sa _ sm' outM effsM _ _ _ _ _ hstep
    dsimp only [seatsAlgLayer, seatAlgContract] at hstep ⊢
    cases hl : leastFree (seatAlgLookup sm) with
    | some k => rw [hl] at hstep; rw [hstep.1]
    | none => rw [hl] at hstep; rw [hstep.1]
  · intro _
    exact WFStutter.ofNoSilent (fun _ _ h => h)
  · intro _ _ _ _ _ _ _ _ _ _ _
    show 16 ≤ 0 + 16
    omega
  · intro _
    refine
      { durable_agree := fun sm sa ⟨hepoch, _⟩ _ _ => ⟨hepoch, rfl⟩
        clean_cut_admissible_c := fun _ _ => rfl
        clean_cut_admissible_a := fun _ _ => rfl
        crash_cut_valid := fun _ d hmInv hcut => by subst hcut; exact hmInv
        recover_sim := ?_ }
    intro sm sa dM ⟨hepoch, hmem⟩ hmInv _ hcutM
    subst hcutM
    exact ⟨sa, rfl, hmInv, trivial, ⟨hepoch, hmem⟩, rfl, rfl, rfl, rfl⟩

/-- Flagship 3-step composed Seats proof (`Bitmask Rep → Sorted-Set Alg → Contract`)
    derived directly via `TotalRefinementJudgment.compSameProfile`! -/
theorem seats_three_step_composed :
    TotalRefinementJudgment seatsProfile
      (relCompInv seatsAlgLayer.contract.inv seatsRel12 seatsRel23)
      (piSeats1.comp piSeats2)
      (EnvAssumption.trivial () ())
      seatsRepLayer seatsSpecLayer
      (seatsBridge12.comp seatsBridge23) :=
  TotalRefinementJudgment.compSameProfile
    (fun _ _ _ _ => trivial)
    seats_step1_rep_to_alg
    seats_step2_alg_to_spec

/-- Composed cost bridge carries the exact additive overhead `16 + 48 = 64` in unit `seat_ops`. -/
theorem seats_composed_overhead_eq :
    (seatsBridge12.comp seatsBridge23).overhead = 64 := rfl

/-- Composed observation map projects `[.scanStep, .repProbe, .bitSet k]` directly to `[.reserved k]`. -/
theorem seats_composed_obs_projects (k : Fin 64) :
    (piSeats1.comp piSeats2).projectEffs [.scanStep, .repProbe, .bitSet k] = [.reserved k] := rfl

/-- Composed judgment guarantees finite hidden-work termination to a quiescent state (`dirtyScrub = 0`). -/
theorem seats_composed_reaches_quiescent (sc : SeatRepState) (sa : SeatSpecState)
    (hR : relCompInv seatsAlgLayer.contract.inv seatsRel12 seatsRel23 sc sa) :
    ∃ sc', WFStutter.SilentStar seatsRepLayer sc sc' ∧
      relCompInv seatsAlgLayer.contract.inv seatsRel12 seatsRel23 sc' sa ∧
      ∀ sc'', ¬ seatsRepLayer.silent sc' sc'' := by
  obtain ⟨sc', hstar, _, hR', hq⟩ :=
    (seats_three_step_composed.2.stutter_law rfl).reaches_quiescent (fun _ _ h => h) hR trivial trivial
  exact ⟨sc', hstar, hR', hq⟩

end AuR1.Seats.Composed
