/-
  AU-R1 Three-Step Composed Proof #2: Keyed Running Sum (`Representation → Algorithm → Contract`).

  Composes two verified `TotalRefinementJudgment` steps under `runningSumProfile`
  (ALL FIVE extended laws: framing on untouched keys, WFStutter, additive unit-compatible
  cost bounds, environment assumption discharge, and crash/recovery):
    Step 1 (`runningSum_step1_rep_to_alg`):  Bounded 8-Slot Array ──[sumRel12, πSum1, A1]──► Keyed Accumulator Alg
    Step 2 (`runningSum_step2_alg_to_spec`): Keyed Accumulator    ──[sumRel23, πSum2, A2]──► Keyed Running-Sum Contract
  into the end-to-end 3-step theorem:
    `runningSum_three_step_composed` via `TotalRefinementJudgment.compSameProfile`!

  Also derives concrete framing on untouched keys and exact conservation-with-delta
  directly by transferring the contract's laws across `runningSum_three_step_composed`!

  100% target-neutral: imports ONLY `RunningSumShared` and `WrelaCore.Refinement.Composition`
  (ZERO import path to `WrelaCore.Isa.Rv64`, `WrelaTargets`, or `WrelaCI`).
-/
import RunningSumShared
import WrelaCore.Refinement.Composition

namespace AuR1.RunningSum.Composed

open WrelaCore.Core.RelationalContract
open WrelaCore.Refinement
open AuR1.RunningSum

/-- Step 1 cost bridge: bounded array (`10`) ≤ keyed accumulator (`2`) + overhead `8` in `sum_ops`. -/
def sumBridge12 : CostBridge runningSumRepLayer.costAlg runningSumAlgLayer.costAlg :=
  CostBridge.ofSameAlg (CostAlgebra.nat sumCostUnit) 8

/-- Step 2 cost bridge: keyed accumulator (`2`) ≤ contract (`0`) + overhead `2` in `sum_ops`. -/
def sumBridge23 : CostBridge runningSumAlgLayer.costAlg runningSumSpecLayer.costAlg :=
  CostBridge.ofSameAlg (CostAlgebra.nat sumCostUnit) 2

/-- Step 1 (`Representation → Algorithm`): concrete 8-slot flat list refines the
    conservation-tracking keyed accumulator under `runningSumProfile`. -/
theorem runningSum_step1_rep_to_alg :
    TotalRefinementJudgment runningSumProfile sumRel12 piSum1 sumEnvRep
      runningSumRepLayer runningSumAlgLayer sumBridge12 := by
  refine ⟨sumRep_wellFormed, ?_⟩
  refine
    { init_sim := ?_
      dom_preserve := fun _ _ _ _ _ _ _ _ _ _ hd => hd
      accept_preserve := fun _ _ _ _ _ _ _ _ _ _ _ => Iff.rfl
      step_sim := ?_
      env_discipline := fun h => by cases h
      frame_law := ?_
      stutter_law := ?_
      stutter_discipline := fun h => by cases h
      cost_law := ?_
      recovery_law := ?_ }
  · intro _ sc ⟨hsl, _⟩
    refine ⟨{ acc := fun _ => 0, grandTotal := 0 }, ⟨fun _ => rfl, rfl⟩, ?_⟩
    intro k
    unfold sumRepLookup
    rw [hsl]
    exact initSlots8_getD k
  · intro _ _ _ _ sc sm req sc' outC effsC _ hrel hcInv _ _ hstep
    dsimp only [runningSumRepLayer, sumRepContract] at hstep
    by_cases hzero : req.delta = 0
    · simp only [hzero, ↓reduceIte] at hstep
      obtain ⟨rfl, rfl, rfl⟩ := hstep
      refine ⟨sm, ?_, hrel⟩
      dsimp only [runningSumAlgLayer, sumAlgContract]
      simp [hzero, ObsMap.mapOutcome, ObsMap.projectEffs, EventProj.projectTrace, piSum1]
    · simp only [hzero, ↓reduceIte] at hstep
      obtain ⟨rfl, rfl, rfl⟩ := hstep
      have hkeyEq : sc.slots.getD req.key.val 0 = sm.acc req.key := hrel req.key
      let newVal := sm.acc req.key + req.delta
      refine ⟨{ acc := updateFin8 sm.acc req.key newVal, grandTotal := sm.grandTotal + req.delta }, ?_, ?_⟩
      · dsimp only [runningSumAlgLayer, sumAlgContract]
        simp only [hzero, ↓reduceIte, ObsMap.mapOutcome, ObsMap.projectEffs, EventProj.projectTrace,
          piSum1, id, List.filterMap_cons, List.filterMap_nil, req.key.isLt, ↓reduceDIte]
        rw [hkeyEq]
        simp [newVal]
      · intro j
        unfold sumRepLookup updateFin8
        have hlt : req.key.val < sc.slots.length := by rw [hcInv]; exact req.key.isLt
        rw [getD_listSetAt sc.slots req.key.val j.val _ hlt]
        by_cases hjk : j = req.key
        · subst hjk
          simp only [↓reduceIte, hkeyEq, newVal]
        · have hne : j.val ≠ req.key.val := fun hv => hjk (Fin.ext hv)
          simp only [hne, hjk, ↓reduceIte]
          exact hrel j
  · intro _
    constructor
    · intro sc sm req hrel _ _
      funext j
      unfold runningSumRepLayer runningSumAlgLayer sumRepUntouchedFrame sumAlgUntouchedFrame
      dsimp only
      by_cases hjk : j = req.key
      · simp [hjk]
      · simp [hjk, hrel j]
    · intro _ _ sc sm req sc' outC effsC _ _ hcInv _ _ hstep
      dsimp only [runningSumRepLayer, sumRepContract] at hstep
      funext j
      unfold runningSumRepLayer sumRepUntouchedFrame
      dsimp only
      by_cases hzero : req.delta = 0
      · simp only [hzero, ↓reduceIte] at hstep
        rw [hstep.1]
      · simp only [hzero, ↓reduceIte] at hstep
        rw [hstep.1]
        by_cases hjk : j = req.key
        · simp [hjk]
        · have hlt : req.key.val < sc.slots.length := by rw [hcInv]; exact req.key.isLt
          have hne : j.val ≠ req.key.val := fun hv => hjk (Fin.ext hv)
          simp only [hjk, ↓reduceIte, sumRepLookup]
          rw [getD_listSetAt sc.slots req.key.val j.val _ hlt]
          simp only [hne, ↓reduceIte]
  · intro _
    refine WFStutter.ofRankFn (· < ·) (fun sc => sc.pendingFlush) Nat.lt_wfRel.wf ?_
    intro sc sm sc' hrel _ _ ⟨hpos, hsc'⟩
    subst hsc'
    exact Or.inl ⟨hrel, by dsimp only; omega⟩
  · intro _ _ _ _ _ _ _ _ _ _ _
    show 10 ≤ 2 + 8
    omega
  · intro _
    refine
      { durable_agree := ?_
        clean_cut_admissible_c := fun _ _ => rfl
        clean_cut_admissible_a := fun _ _ => rfl
        crash_cut_valid := fun _ d hlen hcut => by subst hcut; exact hlen
        recover_sim := ?_ }
    · intro sc sm hrel _ hmInv
      refine ⟨?_, rfl⟩
      dsimp only [runningSumRepLayer, runningSumAlgLayer]
      rw [hmInv]
      exact sumFin8_congr hrel
    · intro sc sm dC hrel hcInv hmInv hcutC
      subst hcutC
      exact ⟨sm, rfl, hcInv, hmInv, hrel, rfl, rfl, rfl, rfl⟩

/-- Step 2 (`Algorithm → Contract`): keyed accumulator with cached conservation total
    refines the declarative keyed running-sum contract under `runningSumProfile`. -/
theorem runningSum_step2_alg_to_spec :
    TotalRefinementJudgment runningSumProfile sumRel23 piSum2 sumEnvAlg
      runningSumAlgLayer runningSumSpecLayer sumBridge23 := by
  refine ⟨sumAlg_wellFormed, ?_⟩
  refine
    { init_sim := ?_
      dom_preserve := fun _ _ _ _ _ _ _ _ _ _ hd => hd
      accept_preserve := fun _ _ _ _ _ _ _ _ _ _ _ => Iff.rfl
      step_sim := ?_
      env_discipline := fun h => by cases h
      frame_law := ?_
      stutter_law := ?_
      stutter_discipline := fun h => by cases h
      cost_law := ?_
      recovery_law := ?_ }
  · intro _ sm ⟨hacc, _⟩
    exact ⟨{ totals := fun _ => 0 }, fun _ => rfl, hacc⟩
  · intro _ _ _ _ sm sa req sm' outM effsM _ hrel _ _ _ hstep
    dsimp only [runningSumAlgLayer, sumAlgContract] at hstep
    by_cases hzero : req.delta = 0
    · simp only [hzero, ↓reduceIte] at hstep
      obtain ⟨rfl, rfl, rfl⟩ := hstep
      refine ⟨sa, ?_, hrel⟩
      dsimp only [runningSumSpecLayer, sumSpecContract]
      simp [hzero, ObsMap.mapOutcome, ObsMap.projectEffs, EventProj.projectTrace, piSum2]
    · simp only [hzero, ↓reduceIte] at hstep
      obtain ⟨rfl, rfl, rfl⟩ := hstep
      have hkeyEq : sm.acc req.key = sa.totals req.key := hrel req.key
      let newVal := sa.totals req.key + req.delta
      refine ⟨{ totals := updateFin8 sa.totals req.key newVal }, ?_, ?_⟩
      · dsimp only [runningSumSpecLayer, sumSpecContract]
        simp only [hzero, ↓reduceIte, ObsMap.mapOutcome, ObsMap.projectEffs, EventProj.projectTrace,
          piSum2, id, List.filterMap_cons, List.filterMap_nil]
        rw [hkeyEq]
        simp [newVal]
      · intro j
        unfold updateFin8
        by_cases hjk : j = req.key
        · simp [hjk, hkeyEq, newVal]
        · simp [hjk, hrel j]
  · intro _
    constructor
    · intro sm sa req hrel _ _
      funext j
      unfold runningSumAlgLayer runningSumSpecLayer sumAlgUntouchedFrame sumSpecUntouchedFrame
      dsimp only
      by_cases hjk : j = req.key
      · simp [hjk]
      · simp [hjk, hrel j]
    · intro _ _ sm sa req sm' outM effsM _ _ _ _ _ hstep
      dsimp only [runningSumAlgLayer, sumAlgContract] at hstep
      funext j
      unfold runningSumAlgLayer sumAlgUntouchedFrame
      dsimp only
      by_cases hzero : req.delta = 0
      · simp only [hzero, ↓reduceIte] at hstep
        rw [hstep.1]
      · simp only [hzero, ↓reduceIte] at hstep
        rw [hstep.1]
        by_cases hjk : j = req.key
        · simp [hjk]
        · simp [hjk, updateFin8]
  · intro _
    exact WFStutter.ofNoSilent (fun _ _ h => h)
  · intro _ _ _ _ _ _ _ _ _ _ _
    show 2 ≤ 0 + 2
    omega
  · intro _
    refine
      { durable_agree := ?_
        clean_cut_admissible_c := fun _ _ => rfl
        clean_cut_admissible_a := fun _ _ => rfl
        crash_cut_valid := fun _ d hmInv hcut => by subst hcut; exact hmInv
        recover_sim := ?_ }
    · intro sm sa hrel hmInv _
      refine ⟨?_, rfl⟩
      dsimp only [runningSumAlgLayer, runningSumSpecLayer]
      rw [hmInv]
      exact sumFin8_congr hrel
    · intro sm sa dM hrel hmInv _ hcutM
      subst hcutM
      exact ⟨sa, rfl, hmInv, trivial, hrel, rfl, rfl, rfl, rfl⟩

/-- Flagship 3-step composed Keyed Running-Sum proof
    (`Bounded Array Rep → Keyed Accumulator Alg → Keyed Running-Sum Contract`)
    derived directly via `TotalRefinementJudgment.compSameProfile`! -/
theorem runningSum_three_step_composed :
    TotalRefinementJudgment runningSumProfile
      (relCompInv runningSumAlgLayer.contract.inv sumRel12 sumRel23)
      (piSum1.comp piSum2)
      sumEnvRep
      runningSumRepLayer runningSumSpecLayer
      (sumBridge12.comp sumBridge23) :=
  TotalRefinementJudgment.compSameProfile
    (fun _ _ _ h => h)
    runningSum_step1_rep_to_alg
    runningSum_step2_alg_to_spec

/-- Composed cost bridge carries the exact additive overhead `2 + 8 = 10` in unit `sum_ops`. -/
theorem runningSum_composed_overhead_eq :
    (sumBridge12.comp sumBridge23).overhead = 10 := rfl

/-- Composed observation map projects concrete array trace directly to contract event `[.updated k val]`. -/
theorem runningSum_composed_obs_projects (k : Fin 8) (v : Int) :
    (piSum1.comp piSum2).projectEffs [.slotRead k.val, .repAudit, .slotWrite k.val v] =
      [.updated k v] := by
  simp [ObsMap.projectEffs, ObsMap.comp, EventProj.projectTrace, EventProj.comp, piSum1, piSum2, k.isLt]

/-- Framing on untouched keys transferred directly to the concrete bounded array via
    `RefinementJudgment.preserves_compatible_frame`! -/
theorem runningSum_composed_untouched_keys_framed
    {sc sc' : SumRepState} {sa : SumSpecState} {req : SumReq}
    {outC : Outcome Int SumErr} {effsC : List SumRepEvent}
    (hR : relCompInv runningSumAlgLayer.contract.inv sumRel12 sumRel23 sc sa)
    (hcInv : runningSumRepLayer.contract.inv sc)
    (hdom : runningSumSpecLayer.contract.dom sa req)
    (hstep : runningSumRepLayer.contract.step sc req sc' outC effsC) :
    sumRepUntouchedFrame req sc' = sumRepUntouchedFrame req sc := by
  refine runningSum_three_step_composed.2.preserves_compatible_frame
    (env := ()) (hist := [])
    sumSpec_inputFrameClosed ?_ hdom hR hcInv trivial hdom hstep
  intro s1 s2 r ⟨sm, _, h12, h23⟩
  funext j
  unfold sumRepUntouchedFrame sumSpecUntouchedFrame
  by_cases hjk : j = r.key
  · simp [hjk]
  · simp [hjk, h12 j, h23 j]

/-- Exact mathematical conservation-with-delta transferred directly to the concrete
    bounded array via `RefinementJudgment.preserves_conservesWithDelta`! -/
theorem runningSum_composed_conservation
    {sc sc' : SumRepState} {sa : SumSpecState} {req : SumReq}
    {outC : Outcome Int SumErr} {effsC : List SumRepEvent}
    (hR : relCompInv runningSumAlgLayer.contract.inv sumRel12 sumRel23 sc sa)
    (hcInv : runningSumRepLayer.contract.inv sc)
    (hdom : runningSumSpecLayer.contract.dom sa req)
    (hstep : runningSumRepLayer.contract.step sc req sc' outC effsC) :
    sumFin8 (sumRepLookup sc') =
      sumFin8 (sumRepLookup sc) + (if outC.isOk then req.delta else 0) := by
  refine runningSum_three_step_composed.2.preserves_conservesWithDelta
    (concMeas := fun s => sumFin8 (sumRepLookup s))
    (concDelta := fun _ r out => if out.isOk then r.delta else 0)
    (env := ()) (hist := [])
    sumSpec_conservesWithDelta ?_ ?_ hdom hR hcInv trivial hdom hstep
  · intro s1 s2 ⟨sm, _, h12, h23⟩
    exact sumFin8_congr (fun k => (h12 k).trans (h23 k))
  · intro _ _ _ out _
    simp [ObsMap.mapOutcome_isOk]

end AuR1.RunningSum.Composed
