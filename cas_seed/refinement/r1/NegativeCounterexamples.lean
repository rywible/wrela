/-
  AU-R1 Machine-Checked Negative Counterexamples (Tier 3 / cas_seed/refinement/r1).

  Proves 4 mandatory concrete refutation theorems (`¬ RefinementJudgment ...`) plus
  2 contract-derived law & cost-unit enforcement counterexamples:
    1. `neg_narrowed_domain`       — narrowing `dom` violates `dom_preserve`.
    2. `neg_invented_rejection`    — over-rejecting an accepted input violates two-sided `accept_preserve`.
    3. `neg_lost_visible_event`    — dropping a visible event violates observation projection `π` in `step_sim`.
    4. `neg_hidden_nontermination` — infinite internal stutter / self-loop violates `WFStutter`.
    5. `neg_cross_isa_cost_unit`   — raw cross-ISA cost addition (`rv64_4axis` vs `wasm_5axis`) is impossible.
    6. `neg_producer_cannot_weaken_lawset` & `neg_smuggled_env_assumption` —
       a producer cannot weaken `deriveLawSet profile` or smuggle unapproved environment premises.

  100% target-neutral: imports ONLY `SeatsShared`, `RunningSumShared`, and
  `WrelaCore.Refinement.Composition` (ZERO import path to `WrelaCore.Isa.Rv64`).
-/
import SeatsShared
import RunningSumShared
import WrelaCore.Refinement.Composition

namespace AuR1.Negatives

open WrelaCore.Core.RelationalContract
open WrelaCore.Refinement
open AuR1.Seats
open AuR1.RunningSum

/-! ============================================================================
    NEGATIVE #1: Narrowed Domain (`¬ RefinementJudgment ...`)
    ============================================================================ -/

/-- Adversarial bounded-array implementation that silently narrows the legal input
    domain from `-1000 ≤ delta ≤ 1000` down to `0 ≤ delta ∧ delta ≤ 100`! -/
def narrowedDomainSumLayer :
    LayerSystem sumCostUnit Nat SumRepState SumReq Int SumErr SumRepEvent
      (Fin 8 → Int) (List Int) Int Unit :=
  { runningSumRepLayer with
    contract := { sumRepContract with dom := fun _ req => 0 ≤ req.delta ∧ req.delta ≤ 100 } }

/-- Negative Counterexample #1: narrowing the legal input domain (`req.delta = 500`
    admitted by `runningSumSpecLayer.contract.dom` but excluded by `narrowedDomainSumLayer`)
    strictly refutes `RefinementJudgment`! -/
theorem neg_narrowed_domain :
    ¬ RefinementJudgment runningSumProfile sumRelDirect (piSum1.comp piSum2) sumEnvRep
        narrowedDomainSumLayer runningSumSpecLayer
        (CostBridge.ofSameAlg (CostAlgebra.nat sumCostUnit) 10) := by
  let sc0 : SumRepState := { slots := initSlots8, pendingFlush := 0 }
  let sa0 : SumSpecState := { totals := fun _ => 0 }
  let req : SumReq := ⟨0, 500⟩
  have hA : sumEnvRep.pred () [] req := ⟨by decide, by decide⟩
  have hR : sumRelDirect sc0 sa0 := fun k => initSlots8_getD k
  have hcInv : narrowedDomainSumLayer.contract.inv sc0 := rfl
  have hsDom : runningSumSpecLayer.contract.dom sa0 req := ⟨by decide, by decide⟩
  have hnotDom : ¬ narrowedDomainSumLayer.contract.dom sc0 req := by
    intro ⟨_, hle⟩
    dsimp only [req] at hle
    omega
  exact RefinementJudgment.refute_narrowed_domain hA hR hcInv trivial hsDom hnotDom

/-! ============================================================================
    NEGATIVE #2: Invented Rejection (Violating Two-Sided Acceptance)
    ============================================================================ -/

/-- Adversarial seats implementation that invents a `.full` rejection whenever `mask = 0`
    even though seat `0` is completely free (`spec.accept = True`)! -/
def inventedRejectSeatsLayer :
    LayerSystem seatCostUnit Nat SeatRepState Unit (Fin 64) SeatErr SeatRepEvent
      Nat (BitVec 64 × Nat) Nat Unit :=
  { seatsRepLayer with
    contract :=
      { seatRepContract with
        accept := fun _ _ => False
        step   := fun s _ s' out effs => s' = s ∧ out = .reject .full ∧ effs = [] } }

/-- Negative Counterexample #2: inventing a rejection when the contract mandates acceptance
    strictly refutes `RefinementJudgment` (violating two-sided `accept_preserve`)! -/
theorem neg_invented_rejection :
    ¬ RefinementJudgment seatsProfile seatsRelDirect (piSeats1.comp piSeats2)
        (EnvAssumption.trivial () ())
        inventedRejectSeatsLayer seatsSpecLayer
        (CostBridge.ofSameAlg (CostAlgebra.nat seatCostUnit) 64) := by
  let sc0 : SeatRepState := { mask := 0#64, epoch := 0, dirtyScrub := 0, scanHint := 0 }
  let sa0 : SeatSpecState := { taken := fun _ => false, epoch := 0 }
  have hR : seatsRelDirect sc0 sa0 := ⟨rfl, fun k => by simp [sc0, sa0]⟩
  have hsAcc : seatsSpecLayer.contract.accept sa0 () := ⟨⟨0, by decide⟩, rfl⟩
  have hnotAcc : ¬ inventedRejectSeatsLayer.contract.accept sc0 () := fun h => h
  exact RefinementJudgment.refute_invented_rejection (env := ()) (hist := []) True.intro hR trivial trivial trivial hsAcc hnotAcc

/-! ============================================================================
    NEGATIVE #3: Lost Visible Event (Violating Observation Projection `π`)
    ============================================================================ -/

/-- Adversarial seats implementation that updates the bitmask and returns `.ok k`
    correctly, but silently drops the visible `.bitSet k` event (emits only `[.scanStep]`)! -/
def lostEventSeatsLayer :
    LayerSystem seatCostUnit Nat SeatRepState Unit (Fin 64) SeatErr SeatRepEvent
      Nat (BitVec 64 × Nat) Nat Unit :=
  { seatsRepLayer with
    contract :=
      { seatRepContract with
        step := fun s _ s' out effs =>
          match leastFree (seatRepLookup s) with
          | some k =>
            s' = { mask := setSeatBit s.mask k, epoch := s.epoch, dirtyScrub := 0, scanHint := k.val } ∧
            out = .ok k ∧ effs = [.scanStep]
          | none =>
            s' = s ∧ out = .reject .full ∧ effs = [] } }

/-- Negative Counterexample #3: dropping a required visible event (`(π1.comp π2).projectEffs [.scanStep] = []`
    whereas `seatsSpecLayer` requires `[.reserved 0]`) strictly refutes `RefinementJudgment`! -/
theorem neg_lost_visible_event :
    ¬ RefinementJudgment seatsProfile seatsRelDirect (piSeats1.comp piSeats2)
        (EnvAssumption.trivial () ())
        lostEventSeatsLayer seatsSpecLayer
        (CostBridge.ofSameAlg (CostAlgebra.nat seatCostUnit) 64) := by
  let sc0 : SeatRepState := { mask := 0#64, epoch := 0, dirtyScrub := 0, scanHint := 0 }
  let sa0 : SeatSpecState := { taken := fun _ => false, epoch := 0 }
  let k0 : Fin 64 := ⟨0, by decide⟩
  let sc1 : SeatRepState := { mask := setSeatBit 0#64 k0, epoch := 0, dirtyScrub := 0, scanHint := 0 }
  have hR : seatsRelDirect sc0 sa0 := ⟨rfl, fun k => by simp [sc0, sa0]⟩
  have hlfC : leastFree (seatRepLookup sc0) = some k0 := by decide
  have hlfA : leastFree (seatSpecLookup sa0) = some k0 := rfl
  have hstep : lostEventSeatsLayer.contract.step sc0 () sc1 (.ok k0) [.scanStep] := by
    dsimp only [lostEventSeatsLayer, seatsRepLayer, seatRepContract]
    rw [hlfC]
    exact ⟨rfl, rfl, rfl⟩
  have hnoMatch : ∀ sa', ¬ seatsSpecLayer.contract.step sa0 () sa'
      ((piSeats1.comp piSeats2).mapOutcome (.ok k0))
      ((piSeats1.comp piSeats2).projectEffs [.scanStep]) := by
    intro sa' hspec
    dsimp only [seatsSpecLayer, seatSpecContract] at hspec
    rw [hlfA] at hspec
    have heff := hspec.2.2
    simp [ObsMap.projectEffs, ObsMap.comp, EventProj.projectTrace, EventProj.comp, piSeats1, piSeats2] at heff
  exact RefinementJudgment.refute_lost_visible_event (env := ()) (hist := []) True.intro hR trivial trivial trivial hstep hnoMatch

/-! ============================================================================
    NEGATIVE #4: Hidden Nontermination / Infinite Internal Stutter
    ============================================================================ -/

/-- Adversarial seats implementation with a non-terminating internal silent loop
    (`dirtyScrub` oscillates / self-loops indefinitely: `silent sc sc`!). -/
def nonTerminatingStutterSeatsLayer :
    LayerSystem seatCostUnit Nat SeatRepState Unit (Fin 64) SeatErr SeatRepEvent
      Nat (BitVec 64 × Nat) Nat Unit :=
  { seatsRepLayer with
    silent     := fun sc sc' => sc' = sc
    silent_inv := fun _ _ _ _ => trivial }

/-- Negative Counterexample #4: hidden nontermination / infinite internal stutter
    strictly refutes `RefinementJudgment` under `seatsProfile` (`hasHiddenWork = true`)! -/
theorem neg_hidden_nontermination :
    ¬ RefinementJudgment seatsProfile seatsRelDirect (piSeats1.comp piSeats2)
        (EnvAssumption.trivial () ())
        nonTerminatingStutterSeatsLayer seatsSpecLayer
        (CostBridge.ofSameAlg (CostAlgebra.nat seatCostUnit) 64) := by
  let sc0 : SeatRepState := { mask := 0#64, epoch := 0, dirtyScrub := 0, scanHint := 0 }
  let sa0 : SeatSpecState := { taken := fun _ => false, epoch := 0 }
  have hR : seatsRelDirect sc0 sa0 := ⟨rfl, fun k => by simp [sc0, sa0]⟩
  exact RefinementJudgment.refute_hidden_nontermination
    rfl (fun _ _ h => h) trivial (fun _ => sc0) hR trivial (fun _ => rfl)

/-! ============================================================================
    NEGATIVE #5 & #6: Cross-ISA Raw Cost Addition & Anti-Weakening of `LawSet`
    ============================================================================ -/

/-- Negative Counterexample #5: raw cross-ISA cost addition / bridging between distinct
    nominal units (`"rv64_4axis"` vs `"wasm_5axis"`) is mathematically uninhabited. -/
theorem neg_cross_isa_cost_unit :
    ¬ Nonempty (CostBridge (CostAlgebra.nat ⟨"rv64_4axis"⟩) (CostAlgebra.nat ⟨"wasm_5axis"⟩)) := by
  rintro ⟨b⟩
  exact CostBridge.cross_unit_impossible (by decide) b

/-- Negative Counterexample #6a: a producer cannot weaken `deriveLawSet seatsProfile`
    by dropping any mandatory core law OR any profile-required law (framing, WFStutter,
    cost bound, or crash recovery). -/
theorem neg_producer_cannot_weaken_lawset :
    (¬ LawSet.le (deriveLawSet seatsProfile) { deriveLawSet seatsProfile with requireTwoSidedAcc := false }) ∧
    (¬ LawSet.le (deriveLawSet seatsProfile) { deriveLawSet seatsProfile with requireObsProjection := false }) ∧
    (¬ LawSet.le (deriveLawSet seatsProfile) { deriveLawSet seatsProfile with requireFraming := false }) ∧
    (¬ LawSet.le (deriveLawSet seatsProfile) { deriveLawSet seatsProfile with requireWFStutter := false }) ∧
    (¬ LawSet.le (deriveLawSet seatsProfile) { deriveLawSet seatsProfile with requireCostBound := false }) ∧
    (¬ LawSet.le (deriveLawSet seatsProfile) { deriveLawSet seatsProfile with requireCrashRecovery := false }) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact deriveLawSet_cannot_weaken_core seatsProfile _ (Or.inr (Or.inr (Or.inl rfl)))
  · exact deriveLawSet_cannot_weaken_core seatsProfile _ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  · exact deriveLawSet_cannot_weaken_profile seatsProfile _ (Or.inl ⟨rfl, rfl⟩)
  · exact deriveLawSet_cannot_weaken_profile seatsProfile _ (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · exact deriveLawSet_cannot_weaken_profile seatsProfile _ (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  · exact deriveLawSet_cannot_weaken_profile seatsProfile _ (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))

/-- Negative Counterexample #6b: when `profile.hasEnvAssumption = false` (such as
    `seatsProfile`), a producer CANNOT smuggle an unauthorized environment assumption
    `A` that excludes reachable histories (`hist ≠ []`)! -/
theorem neg_smuggled_env_assumption :
    let badEnv : EnvAssumption Unit SeatRepEvent Unit :=
      { name := "smuggled_empty_hist_only", pred := fun _ h _ => h = [], admissible := ⟨(), (), rfl⟩ }
    ¬ RefinementJudgment seatsProfile seatsRelDirect (piSeats1.comp piSeats2) badEnv
        seatsRepLayer seatsSpecLayer
        (CostBridge.ofSameAlg (CostAlgebra.nat seatCostUnit) 64) := by
  intro badEnv
  exact RefinementJudgment.refute_smuggled_assumption
    (env := ()) (hist := [SeatRepEvent.scanStep]) (i := ())
    rfl (by decide)

end AuR1.Negatives
