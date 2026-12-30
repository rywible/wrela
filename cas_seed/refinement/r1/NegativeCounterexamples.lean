/-
  AU-R1 Machine-Checked Negative Counterexamples (Tier 3 / cas_seed/refinement/r1).

  Proves 4 mandatory concrete refutation theorems quantified universally over state
  relations `∀ R` (and `∀ profile` for hidden nontermination, plus `TotalRefinementJudgment`),
  together with `CostBridge` order-reflection cheats, cross-ISA cost-unit impossibility,
  and contract-derived law-set anti-weakening:
    1. `neg_narrowed_domain`              — narrowing `dom` fails `RefinementJudgment` for EVERY `R`, `b`.
    2. `neg_invented_rejection`           — over-rejecting fails `RefinementJudgment` for EVERY `R`, `b`.
    3. `neg_lost_visible_event`           — dropping a visible event fails `RefinementJudgment` for EVERY `R`, `b`.
    4. `neg_hidden_nontermination` / `_total` — infinite silent loop fails `RefinementJudgment` and
       `TotalRefinementJudgment` for EVERY `ContractProfile` (`hasHiddenWork = true` AND `false`), `R`, `π`, `A`, `b`.
    5. `neg_cross_isa_cost_unit`          — raw cross-ISA cost addition (`rv64_4axis` vs `wasm_5axis`) is impossible.
    6. `neg_cost_bridge_zero_collapse` & `neg_cost_bridge_axis_drop` —
       `CostBridge.trans_reflect` rejects zero-collapse (`fun _ => 0`) and multi-axis dropping (`Prod.fst`).
    7. `neg_producer_cannot_weaken_lawset` & `neg_smuggled_env_assumption` —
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
    NEGATIVE #1: Narrowed Domain (`∀ R b, ¬ RefinementJudgment ...`)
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
    strictly refutes `RefinementJudgment` for EVERY state relation `R` and cost bridge `b`! -/
theorem neg_narrowed_domain
    (R : SumRepState → SumSpecState → Prop)
    (b : CostBridge narrowedDomainSumLayer.costAlg runningSumSpecLayer.costAlg) :
    ¬ RefinementJudgment runningSumProfile R (piSum1.comp piSum2) sumEnvRep
        narrowedDomainSumLayer runningSumSpecLayer b := by
  intro hj
  let sc0 : SumRepState := { slots := initSlots8, pendingFlush := 0 }
  obtain ⟨sa0, _, hR⟩ := hj.init_sim rfl sc0 ⟨rfl, rfl⟩
  let req : SumReq := ⟨0, 500⟩
  have hA : sumEnvRep.pred () [] req := ⟨by decide, by decide⟩
  have hcInv : narrowedDomainSumLayer.contract.inv sc0 := rfl
  have hsDom : runningSumSpecLayer.contract.dom sa0 req := ⟨by decide, by decide⟩
  have hnotDom : ¬ narrowedDomainSumLayer.contract.dom sc0 req := by
    intro ⟨_, hle⟩
    dsimp only [req] at hle
    omega
  exact RefinementJudgment.refute_narrowed_domain hA hR hcInv trivial hsDom hnotDom hj

/-! ============================================================================
    NEGATIVE #2: Invented Rejection (`∀ R b, ¬ RefinementJudgment ...`)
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
    strictly refutes `RefinementJudgment` for EVERY state relation `R` and cost bridge `b`! -/
theorem neg_invented_rejection
    (R : SeatRepState → SeatSpecState → Prop)
    (b : CostBridge inventedRejectSeatsLayer.costAlg seatsSpecLayer.costAlg) :
    ¬ RefinementJudgment seatsProfile R (piSeats1.comp piSeats2)
        (EnvAssumption.trivial () ())
        inventedRejectSeatsLayer seatsSpecLayer b := by
  intro hj
  let sc0 : SeatRepState := { mask := 0#64, epoch := 0, dirtyScrub := 0, scanHint := 0 }
  obtain ⟨sa0, hinitA, hR⟩ := hj.init_sim rfl sc0 ⟨rfl, rfl, rfl, rfl⟩
  have hsAcc : seatsSpecLayer.contract.accept sa0 () := ⟨⟨0, by decide⟩, hinitA.1 ⟨0, by decide⟩⟩
  have hnotAcc : ¬ inventedRejectSeatsLayer.contract.accept sc0 () := fun h => h
  exact RefinementJudgment.refute_invented_rejection (env := ()) (hist := [])
    True.intro hR trivial trivial trivial hsAcc hnotAcc hj

/-! ============================================================================
    NEGATIVE #3: Lost Visible Event (`∀ R b, ¬ RefinementJudgment ...`)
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
    whereas `seatsSpecLayer` requires `[.reserved 0]`) strictly refutes `RefinementJudgment`
    for EVERY state relation `R` and cost bridge `b`! -/
theorem neg_lost_visible_event
    (R : SeatRepState → SeatSpecState → Prop)
    (b : CostBridge lostEventSeatsLayer.costAlg seatsSpecLayer.costAlg) :
    ¬ RefinementJudgment seatsProfile R (piSeats1.comp piSeats2)
        (EnvAssumption.trivial () ())
        lostEventSeatsLayer seatsSpecLayer b := by
  intro hj
  let sc0 : SeatRepState := { mask := 0#64, epoch := 0, dirtyScrub := 0, scanHint := 0 }
  obtain ⟨sa0, hinitA, hR⟩ := hj.init_sim rfl sc0 ⟨rfl, rfl, rfl, rfl⟩
  let k0 : Fin 64 := ⟨0, by decide⟩
  let sc1 : SeatRepState := { mask := setSeatBit 0#64 k0, epoch := 0, dirtyScrub := 0, scanHint := 0 }
  have hlfC : leastFree (seatRepLookup sc0) = some k0 := by decide
  have hlfA : leastFree (seatSpecLookup sa0) = some k0 := by
    have hcongr : leastFree (seatSpecLookup sa0) = leastFree (fun _ => false) :=
      leastFree_congr (fun k hk => by
        simp only [seatSpecLookup, hk, ↓reduceDIte]
        exact hinitA.1 ⟨k, hk⟩)
    rw [hcongr]
    rfl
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
  exact RefinementJudgment.refute_lost_visible_event (env := ()) (hist := [])
    True.intro hR trivial trivial trivial hstep hnoMatch hj

/-! ============================================================================
    NEGATIVE #4: Hidden Nontermination (`∀ profile R π A b, ¬ RefinementJudgment ...`)
    ============================================================================ -/

/-- Adversarial seats implementation with a non-terminating internal silent loop
    (`dirtyScrub` oscillates / self-loops indefinitely: `silent sc sc`!). -/
def nonTerminatingStutterSeatsLayer :
    LayerSystem seatCostUnit Nat SeatRepState Unit (Fin 64) SeatErr SeatRepEvent
      Nat (BitVec 64 × Nat) Nat Unit :=
  { seatsRepLayer with
    silent     := fun sc sc' => sc' = sc
    silent_inv := fun _ _ _ _ => trivial }

/-- Negative Counterexample #4a: hidden nontermination / infinite internal stutter
    strictly refutes `RefinementJudgment` for EVERY `ContractProfile` (both
    `hasHiddenWork = true` via `WFStutter` AND `hasHiddenWork = false` via
    `stutter_discipline`), EVERY `R`, `π`, `A`, and `b`! -/
theorem neg_hidden_nontermination
    (profile : ContractProfile)
    (R : SeatRepState → SeatSpecState → Prop)
    (π : ObsMap (Fin 64) SeatErr SeatRepEvent (Fin 64) SeatErr SeatVisEvent)
    (A : EnvAssumption Unit SeatRepEvent Unit)
    (b : CostBridge nonTerminatingStutterSeatsLayer.costAlg seatsSpecLayer.costAlg) :
    ¬ RefinementJudgment profile R π A nonTerminatingStutterSeatsLayer seatsSpecLayer b := by
  intro hj
  let sc0 : SeatRepState := { mask := 0#64, epoch := 0, dirtyScrub := 0, scanHint := 0 }
  obtain ⟨sa0, _, hR⟩ := hj.init_sim rfl sc0 ⟨rfl, rfl, rfl, rfl⟩
  exact RefinementJudgment.refute_hidden_nontermination
    (fun _ _ h => h) trivial (fun _ => sc0) hR trivial (fun _ => rfl) hj

/-- Negative Counterexample #4b: `TotalRefinementJudgment` counterpart quantified over
    EVERY `ContractProfile`, `R`, `π`, `A`, and `b`! -/
theorem neg_hidden_nontermination_total
    (profile : ContractProfile)
    (R : SeatRepState → SeatSpecState → Prop)
    (π : ObsMap (Fin 64) SeatErr SeatRepEvent (Fin 64) SeatErr SeatVisEvent)
    (A : EnvAssumption Unit SeatRepEvent Unit)
    (b : CostBridge nonTerminatingStutterSeatsLayer.costAlg seatsSpecLayer.costAlg) :
    ¬ TotalRefinementJudgment profile R π A nonTerminatingStutterSeatsLayer seatsSpecLayer b :=
  fun h => neg_hidden_nontermination profile R π A b h.2

/-! ============================================================================
    NEGATIVE #5 & #6: Cross-ISA Cost Units & `CostBridge.trans_reflect` Cheats
    ============================================================================ -/

/-- Negative Counterexample #5: raw cross-ISA cost addition / bridging between distinct
    nominal units (`"rv64_4axis"` vs `"wasm_5axis"`) is mathematically uninhabited. -/
theorem neg_cross_isa_cost_unit :
    ¬ Nonempty (CostBridge (CostAlgebra.nat ⟨"rv64_4axis"⟩) (CostAlgebra.nat ⟨"wasm_5axis"⟩)) := by
  rintro ⟨b⟩
  exact CostBridge.cross_unit_impossible (by decide) b

/-- Negative Counterexample #6a: zero-collapse cheat (`translate := fun _ => 0`) CANNOT
    instantiate `CostBridge` on `CostAlgebra.nat u` because `trans_reflect` forbids
    collapsing positive cost `1` onto `0`! -/
theorem neg_cost_bridge_zero_collapse (u : CostUnit) :
    ¬ ∃ b : CostBridge (CostAlgebra.nat u) (CostAlgebra.nat u), b.translate = fun _ => 0 := by
  rintro ⟨b, htr⟩
  have hle : (CostAlgebra.nat u).le (b.translate 1) (b.translate 0) := by
    rw [htr]
    exact Nat.le_refl 0
  have hbad : (1 : Nat) ≤ 0 := b.trans_reflect 1 0 hle
  omega

/-- 2-axis `(axis0, axis1)` additive cost algebra over `Nat × Nat` with componentwise order. -/
def costAlg2Axis (u : CostUnit) : CostAlgebra u (Nat × Nat) where
  zero         := (0, 0)
  add          := fun a b => (a.1 + b.1, a.2 + b.2)
  le           := fun a b => a.1 ≤ b.1 ∧ a.2 ≤ b.2
  le_refl      := fun a => ⟨Nat.le_refl a.1, Nat.le_refl a.2⟩
  le_trans     := fun _ _ _ h1 h2 => ⟨Nat.le_trans h1.1 h2.1, Nat.le_trans h1.2 h2.2⟩
  zero_add     := fun ⟨_, _⟩ => by simp
  add_zero     := fun ⟨_, _⟩ => by simp
  add_assoc    := fun ⟨_, _⟩ ⟨_, _⟩ ⟨_, _⟩ => by simp [Nat.add_assoc]
  add_mono     := fun _ _ _ _ h1 h2 => ⟨Nat.add_le_add h1.1 h2.1, Nat.add_le_add h1.2 h2.2⟩
  le_add_right := fun a b => ⟨Nat.le_add_right a.1 b.1, Nat.le_add_right a.2 b.2⟩

/-- Negative Counterexample #6b: multi-axis dropping (`translate := Prod.fst` from a
    2-axis `Nat × Nat` cost algebra to `Nat`) CANNOT instantiate `CostBridge` because
    `trans_reflect` rejects dropping the 2nd cost axis! -/
theorem neg_cost_bridge_axis_drop (u : CostUnit) :
    ¬ ∃ b : CostBridge (costAlg2Axis u) (CostAlgebra.nat u), b.translate = Prod.fst := by
  rintro ⟨b, htr⟩
  have hle : (CostAlgebra.nat u).le (b.translate (0, 1)) (b.translate (0, 0)) := by
    rw [htr]
    exact Nat.le_refl 0
  have hbad : (1 : Nat) ≤ 0 := (b.trans_reflect (0, 1) (0, 0) hle).2
  omega

/-! ============================================================================
    NEGATIVE #7: Anti-Weakening of `LawSet` & Smuggled Environment Assumptions
    ============================================================================ -/

/-- Negative Counterexample #7a: a producer cannot weaken `deriveLawSet seatsProfile`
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

/-- Negative Counterexample #7b: when `profile.hasEnvAssumption = false` (such as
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
