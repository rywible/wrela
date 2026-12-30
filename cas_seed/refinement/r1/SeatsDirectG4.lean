/-
  AU-R1 Direct Single-Step G4 Comparison Proof #1: Seats (`Bitmask → Contract`).

  Proves the exact same end-to-end Seats obligations (functional `TotalRefines`,
  well-founded `StutterRefinesNat`, `CrashRecoveryRefines`, and `FrameClosed`)
  directly in one step using legacy `WrelaCore.Core.Refinement` for side-by-side
  elaboration-time and `.olean` / proof-term size measurement against `SeatsComposed.lean`.
-/
import SeatsShared
import WrelaCore.Core.Refinement

namespace AuR1.Seats.DirectG4

open WrelaCore.Core.RelationalContract
open WrelaCore.Core.Refinement
open AuR1.Seats

def seatRepStutterSys : StutterSystem SeatRepState Unit (Fin 64) SeatErr SeatVisEvent where
  contract   := seatRepDirectVisContract
  silent     := seatRepSilent
  silent_inv := fun _ _ _ _ => trivial

def seatRepDurSys : DurableSystem SeatRepState (BitVec 64 × Nat) Nat Unit where
  durableOf := fun s => (s.mask, s.epoch)
  ackOf     := fun s => s.epoch
  outboxOf  := fun _ => ()
  crashCut  := fun s d => d = (s.mask, s.epoch)
  recover   := fun d => { mask := d.1, epoch := d.2, dirtyScrub := 0, scanHint := 0 }

def seatSpecDurSys : DurableSystem SeatSpecState SeatSpecState Nat Unit where
  durableOf := id
  ackOf     := fun s => s.epoch
  outboxOf  := fun _ => ()
  crashCut  := fun s d => d = s
  recover   := id

/-- Direct single-step G4 functional simulation (`Refines`). -/
theorem seats_direct_g4_refines :
    Refines seatsRelDirect seatRepDirectVisContract seatSpecContract where
  init_sim := by
    intro sc ⟨hmask, hepoch, _, _⟩
    refine ⟨{ taken := fun _ => false, epoch := 0 }, ⟨fun _ => rfl, rfl⟩, hepoch, ?_⟩
    intro k; rw [hmask]; simp
  dom_preserve := fun _ _ _ _ _ _ _ => trivial
  accept_preserve := by
    intro sc sa _ ⟨_, hbits⟩ _ _ _
    constructor
    · rintro ⟨k, hk⟩; exact ⟨k, (hbits k).symm.trans hk⟩
    · rintro ⟨k, hk⟩; exact ⟨k, (hbits k).trans hk⟩
  step_sim := by
    intro sc sa _ sc' out effs ⟨hepoch, hbits⟩ _ _ _ hstep
    have hlfEq : leastFree (seatRepLookup sc) = leastFree (seatSpecLookup sa) := by
      apply leastFree_congr
      intro k hk
      simp only [seatRepLookup, seatSpecLookup, hk, ↓reduceDIte]
      exact hbits ⟨k, hk⟩
    dsimp only [seatRepDirectVisContract] at hstep
    cases hl : leastFree (seatRepLookup sc) with
    | some k =>
      rw [hl] at hstep
      obtain ⟨rfl, rfl, rfl⟩ := hstep
      refine ⟨{ taken := fun j => if j = k then true else sa.taken j, epoch := sa.epoch }, ?_, hepoch, ?_⟩
      · dsimp only [seatSpecContract]
        rw [← hlfEq, hl]
        exact ⟨rfl, rfl, rfl⟩
      · intro j
        rw [getLsbD_setSeatBit]
        by_cases hjk : j = k
        · simp [hjk]
        · simp only [hjk, ↓reduceIte]; exact hbits j
    | none =>
      rw [hl] at hstep
      obtain ⟨rfl, rfl, rfl⟩ := hstep
      refine ⟨sa, ?_, hepoch, hbits⟩
      dsimp only [seatSpecContract]
      rw [← hlfEq, hl]
      exact ⟨rfl, rfl, rfl⟩

/-- Direct single-step G4 total refinement (`TotalRefines`). -/
theorem seats_direct_g4_totalRefines :
    TotalRefines seatsRelDirect seatRepDirectVisContract seatSpecContract :=
  ⟨seatsRepDirectVis_wellFormed, seats_direct_g4_refines⟩

/-- Direct single-step G4 well-founded stuttering refinement (`StutterRefinesNat`). -/
theorem seats_direct_g4_stutterRefines :
    StutterRefinesNat seatsRelDirect (fun s => s.dirtyScrub) seatRepStutterSys seatSpecContract where
  wf              := Nat.lt_wfRel.wf
  init_sim        := seats_direct_g4_refines.init_sim
  dom_preserve    := seats_direct_g4_refines.dom_preserve
  accept_preserve := seats_direct_g4_refines.accept_preserve
  silent_sim      := by
    intro sc sa sc' ⟨hepoch, hbits⟩ _ _ ⟨hpos, hsc'⟩
    subst hsc'
    exact ⟨⟨hepoch, hbits⟩, by dsimp only; omega⟩
  visible_sim     := seats_direct_g4_refines.step_sim

/-- Direct single-step G4 crash & recovery refinement (`CrashRecoveryRefines`). -/
theorem seats_direct_g4_crashRecovery :
    CrashRecoveryRefines seatsRelDirect seatRepDirectVisContract seatSpecContract
      seatRepDurSys seatSpecDurSys where
  refines                := seats_direct_g4_refines
  durable_agree          := fun _ _ ⟨hepoch, _⟩ _ _ => ⟨hepoch, rfl⟩
  clean_cut_admissible_c := fun _ _ => rfl
  clean_cut_admissible_a := fun _ _ => rfl
  crash_cut_valid        := fun _ _ _ _ => trivial
  recover_sim := by
    intro sc sa dC ⟨hepoch, hbits⟩ _ _ hcutC
    subst hcutC
    exact ⟨sa, rfl, trivial, trivial, ⟨hepoch, hbits⟩, rfl, rfl, rfl, rfl⟩

/-- Direct single-step G4 closed-frame proof (`FrameClosed`). -/
theorem seats_direct_g4_frameClosed :
    FrameClosed seatRepDirectVisContract (fun s => s.epoch) := by
  intro sc _ sc' out effs _ _ hstep
  dsimp only [seatRepDirectVisContract] at hstep
  cases hl : leastFree (seatRepLookup sc) with
  | some k => rw [hl] at hstep; rw [hstep.1]
  | none => rw [hl] at hstep; rw [hstep.1]

/-- Bundled direct G4 theorem covering the equivalent suite of Seats obligations. -/
theorem seats_direct_g4_bundle :
    TotalRefines seatsRelDirect seatRepDirectVisContract seatSpecContract ∧
    StutterRefinesNat seatsRelDirect (fun s => s.dirtyScrub) seatRepStutterSys seatSpecContract ∧
    CrashRecoveryRefines seatsRelDirect seatRepDirectVisContract seatSpecContract
      seatRepDurSys seatSpecDurSys ∧
    FrameClosed seatRepDirectVisContract (fun s => s.epoch) :=
  ⟨seats_direct_g4_totalRefines, seats_direct_g4_stutterRefines,
   seats_direct_g4_crashRecovery, seats_direct_g4_frameClosed⟩

end AuR1.Seats.DirectG4
