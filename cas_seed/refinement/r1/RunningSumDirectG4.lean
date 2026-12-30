/-
  AU-R1 Direct Single-Step G4 Comparison Proof #2: Keyed Running Sum (`Array → Contract`).

  Proves the exact same end-to-end Keyed Running-Sum obligations (`TotalRefines`,
  `StutterRefinesNat`, `CrashRecoveryRefines`, `InputFrameClosed`, and `ConservesWithDelta`)
  directly in one step using legacy `WrelaCore.Core.Refinement` for side-by-side
  elaboration-time and `.olean` / proof-term size measurement against `RunningSumComposed.lean`.
-/
import RunningSumShared
import WrelaCore.Core.Refinement

namespace AuR1.RunningSum.DirectG4

open WrelaCore.Core.RelationalContract
open WrelaCore.Core.Refinement
open AuR1.RunningSum

def sumRepStutterSys : StutterSystem SumRepState SumReq Int SumErr SumVisEvent where
  contract   := sumRepDirectVisContract
  silent     := sumRepSilent
  silent_inv := fun _ _ hlen ⟨_, hs'⟩ => by subst hs'; exact hlen

def sumRepDurSys : DurableSystem SumRepState (List Int) Int Unit where
  durableOf := fun s => s.slots
  ackOf     := fun s => sumFin8 (sumRepLookup s)
  outboxOf  := fun _ => ()
  crashCut  := fun s d => d = s.slots
  recover   := fun d => { slots := d, pendingFlush := 0 }

def sumSpecDurSys : DurableSystem SumSpecState SumSpecState Int Unit where
  durableOf := id
  ackOf     := fun s => sumFin8 s.totals
  outboxOf  := fun _ => ()
  crashCut  := fun s d => d = s
  recover   := id

/-- Direct single-step G4 functional simulation (`Refines`). -/
theorem runningSum_direct_g4_refines :
    Refines sumRelDirect sumRepDirectVisContract sumSpecContract where
  init_sim := by
    intro sc ⟨hsl, _⟩
    refine ⟨{ totals := fun _ => 0 }, fun _ => rfl, ?_⟩
    intro k
    unfold sumRepLookup
    rw [hsl]
    exact initSlots8_getD k
  dom_preserve := fun _ _ _ _ _ _ hd => hd
  accept_preserve := fun _ _ _ _ _ _ _ => Iff.rfl
  step_sim := by
    intro sc sa req sc' out effs hrel hcInv _ _ hstep
    dsimp only [sumRepDirectVisContract] at hstep
    by_cases hzero : req.delta = 0
    · simp only [hzero, ↓reduceIte] at hstep
      obtain ⟨rfl, rfl, rfl⟩ := hstep
      exact ⟨sa, by simp [sumSpecContract, hzero], hrel⟩
    · simp only [hzero, ↓reduceIte] at hstep
      obtain ⟨rfl, rfl, rfl⟩ := hstep
      have hkeyEq : sc.slots.getD req.key.val 0 = sa.totals req.key := hrel req.key
      let newVal := sa.totals req.key + req.delta
      refine ⟨{ totals := updateFin8 sa.totals req.key newVal }, ?_, ?_⟩
      · dsimp only [sumSpecContract]
        simp only [hzero, ↓reduceIte]
        rw [hkeyEq]
        simp [newVal]
      · intro j
        unfold sumRepLookup updateFin8
        have hlt : req.key.val < sc.slots.length := by rw [hcInv]; exact req.key.isLt
        rw [getD_listSetAt sc.slots req.key.val j.val _ hlt]
        by_cases hjk : j = req.key
        · subst hjk; simp only [↓reduceIte, hkeyEq, newVal]
        · have hne : j.val ≠ req.key.val := fun hv => hjk (Fin.ext hv)
          simp only [hne, hjk, ↓reduceIte]
          exact hrel j

/-- Direct single-step G4 total refinement (`TotalRefines`). -/
theorem runningSum_direct_g4_totalRefines :
    TotalRefines sumRelDirect sumRepDirectVisContract sumSpecContract :=
  ⟨sumRepDirectVis_wellFormed, runningSum_direct_g4_refines⟩

/-- Direct single-step G4 well-founded stuttering refinement (`StutterRefinesNat`). -/
theorem runningSum_direct_g4_stutterRefines :
    StutterRefinesNat sumRelDirect (fun s => s.pendingFlush) sumRepStutterSys sumSpecContract where
  wf              := Nat.lt_wfRel.wf
  init_sim        := runningSum_direct_g4_refines.init_sim
  dom_preserve    := runningSum_direct_g4_refines.dom_preserve
  accept_preserve := runningSum_direct_g4_refines.accept_preserve
  silent_sim      := by
    intro sc sa sc' hrel _ _ ⟨hpos, hsc'⟩
    subst hsc'
    exact ⟨hrel, by dsimp only; omega⟩
  visible_sim     := runningSum_direct_g4_refines.step_sim

/-- Direct single-step G4 crash & recovery refinement (`CrashRecoveryRefines`). -/
theorem runningSum_direct_g4_crashRecovery :
    CrashRecoveryRefines sumRelDirect sumRepDirectVisContract sumSpecContract
      sumRepDurSys sumSpecDurSys where
  refines                := runningSum_direct_g4_refines
  durable_agree          := fun sc sa hrel _ _ => ⟨sumFin8_congr hrel, rfl⟩
  clean_cut_admissible_c := fun _ _ => rfl
  clean_cut_admissible_a := fun _ _ => rfl
  crash_cut_valid        := fun _ d hlen hcut => by subst hcut; exact hlen
  recover_sim := by
    intro sc sa dC hrel hcInv _ hcutC
    subst hcutC
    exact ⟨sa, rfl, hcInv, trivial, hrel, rfl, rfl, rfl, rfl⟩

/-- Direct single-step G4 input-parameterized closed-frame theorem (`InputFrameClosed`). -/
theorem runningSum_direct_g4_inputFrameClosed :
    InputFrameClosed sumRepDirectVisContract sumRepUntouchedFrame := by
  intro sc req sc' out effs hlen _ hstep
  dsimp only [sumRepDirectVisContract] at hstep
  funext j
  unfold sumRepUntouchedFrame
  by_cases hzero : req.delta = 0
  · simp only [hzero, ↓reduceIte] at hstep; rw [hstep.1]
  · simp only [hzero, ↓reduceIte] at hstep; rw [hstep.1]
    by_cases hjk : j = req.key
    · simp [hjk]
    · have hlt : req.key.val < sc.slots.length := by rw [hlen]; exact req.key.isLt
      have hne : j.val ≠ req.key.val := fun hv => hjk (Fin.ext hv)
      simp only [hjk, ↓reduceIte, sumRepLookup]
      rw [getD_listSetAt sc.slots req.key.val j.val _ hlt]
      simp only [hne, ↓reduceIte]

/-- Direct single-step G4 conservation-with-delta theorem (`ConservesWithDelta`). -/
theorem runningSum_direct_g4_conservesWithDelta :
    ConservesWithDelta (fun s => sumFin8 (sumRepLookup s))
      (fun _ req out => if out.isOk then req.delta else 0)
      sumRepDirectVisContract := by
  intro sc req sc' out effs hlen _ hstep
  dsimp only [sumRepDirectVisContract] at hstep
  by_cases hzero : req.delta = 0
  · simp only [hzero, ↓reduceIte] at hstep
    obtain ⟨rfl, rfl, _⟩ := hstep
    simp
  · simp only [hzero, ↓reduceIte] at hstep
    obtain ⟨rfl, rfl, _⟩ := hstep
    simp only [Outcome.isOk_ok, ↓reduceIte]
    have hlt : req.key.val < sc.slots.length := by rw [hlen]; exact req.key.isLt
    have hpt : ∀ j : Fin 8,
        sumRepLookup { slots := listSetAt sc.slots req.key.val (sc.slots.getD req.key.val 0 + req.delta), pendingFlush := 1 } j =
        updateFin8 (sumRepLookup sc) req.key (sumRepLookup sc req.key + req.delta) j := by
      intro j
      unfold sumRepLookup updateFin8
      rw [getD_listSetAt sc.slots req.key.val j.val _ hlt]
      by_cases hjk : j = req.key
      · subst hjk; simp
      · have hne : j.val ≠ req.key.val := fun hv => hjk (Fin.ext hv)
        simp [hjk, hne]
    rw [sumFin8_congr hpt]
    exact sumFin8_update (sumRepLookup sc) req.key req.delta

/-- Bundled direct G4 theorem covering the equivalent suite of Keyed Running-Sum obligations. -/
theorem runningSum_direct_g4_bundle :
    TotalRefines sumRelDirect sumRepDirectVisContract sumSpecContract ∧
    StutterRefinesNat sumRelDirect (fun s => s.pendingFlush) sumRepStutterSys sumSpecContract ∧
    CrashRecoveryRefines sumRelDirect sumRepDirectVisContract sumSpecContract
      sumRepDurSys sumSpecDurSys ∧
    InputFrameClosed sumRepDirectVisContract sumRepUntouchedFrame ∧
    ConservesWithDelta (fun s => sumFin8 (sumRepLookup s))
      (fun _ req out => if out.isOk then req.delta else 0)
      sumRepDirectVisContract :=
  ⟨runningSum_direct_g4_totalRefines, runningSum_direct_g4_stutterRefines,
   runningSum_direct_g4_crashRecovery, runningSum_direct_g4_inputFrameClosed,
   runningSum_direct_g4_conservesWithDelta⟩

end AuR1.RunningSum.DirectG4
