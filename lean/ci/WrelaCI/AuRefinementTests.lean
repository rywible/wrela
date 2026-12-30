/-
  WrelaCI.AuRefinementTests: Live machine-checked CI verification suite for AU-R1
  (`WrelaCore.Refinement.Basic` and `WrelaCore.Refinement.Composition`).

  Verifies:
  1. Exact bidirectional non-vacuous correspondence between `RefinementJudgment` /
     `TotalRefinementJudgment` and legacy G4 `WrelaCore.Core.Refinement`
     (`Refines`, `TotalRefines`, `StutterRefines`, `StutterRefinesRel`,
     `CrashRecoveryRefines`) without weakening any obligation.
  2. Identity (`refl`), general composition (`comp` with partial discharge + explicit
     external residual preservation), discharged composition (`compDischarged`,
     `compSameProfile`), observation-map arrow-order composition, and compatible
     framing / conservation / acceptance / rejection / recovery transfer.
  3. Two genuine three-step `Representation → Algorithm → Contract` composed proofs:
     (a) Seats (`BitVec 64` bitmask → strictly-sorted `List (Fin 64)` → `Fin 64 → Bool`
         predicate contract with smallest-free tie-breaking, `.full` rejection, `epoch`
         frame, `WFStutter` scrub countdown, `seat_ops` additive cost bound, and durability).
     (b) Keyed running sum (bounded 8-slot `List Int` → keyed accumulator with cached
         `grandTotal` conservation invariant → declarative `Fin 8 → Int` running-sum
         contract with untouched-key framing, exact `Int` conservation-with-delta,
         environment assumption discharge, `WFStutter` flush countdown, `sum_ops` cost
         bound, and durability).
  4. All 4 mandatory concrete machine-checked negative counterexamples (`¬ RefinementJudgment ...`):
     (1) narrowed domain (`neg_narrowed_domain`)
     (2) invented rejection (`neg_invented_rejection`)
     (3) lost visible event (`neg_lost_visible_event`)
     (4) hidden nontermination / infinite internal stutter (`neg_hidden_nontermination`)
     plus cross-ISA cost-unit impossibility (`neg_cross_isa_cost_unit`), contract-derived
     law-set anti-weakening (`neg_producer_cannot_weaken_lawset`), and smuggled
     environment assumption rejection (`neg_smuggled_env_assumption`).

  Soundness discipline:
  - Strictly `{propext, Quot.sound, Classical.choice}`; zero `sorry`, custom axioms,
    `native_decide`, `bv_decide`, `unsafe`, `partial`, `implemented_by`, or floats.
-/
import WrelaCore.Refinement.Basic
import WrelaCore.Refinement.Composition
import WrelaCore.Core.Refinement

namespace WrelaCI.AuRefinementTests

open WrelaCore.Core.RelationalContract
open WrelaCore.Refinement
open WrelaCore.Core.Refinement

/-! ============================================================================
    SECTION 1: Exact Bidirectional G4 Correspondence Theorems
    ============================================================================ -/

/-- Lift a G4 `StutterSystem` into a `LayerSystem` preserving exact contract & silent steps. -/
def layerOfStutter {S I O E Eff : Type} (sys : StutterSystem S I O E Eff) :
    LayerSystem ⟨"unit_trivial"⟩ Unit S I O E Eff Unit S Unit Unit where
  contract   := sys.contract
  silent     := sys.silent
  silent_inv := sys.silent_inv
  frameOf    := fun _ _ => ()
  costAlg    := CostAlgebra.unitTrivial
  costOf     := fun _ _ => ()
  durable    := DurableInterface.trivial S

/-- Lift a G4 `TransitionContract` + `DurableSystem` into a `LayerSystem`. -/
def layerOfDurable {S I O E Eff D Ack Out : Type}
    (c : TransitionContract S I O E Eff)
    (dur : DurableSystem S D Ack Out) :
    LayerSystem ⟨"unit_trivial"⟩ Unit S I O E Eff Unit D Ack Out where
  contract   := c
  silent     := fun _ _ => False
  silent_inv := fun _ _ _ h => False.elim h
  frameOf    := fun _ _ => ()
  costAlg    := CostAlgebra.unitTrivial
  costOf     := fun _ _ => ()
  durable    :=
    { durableOf := dur.durableOf
      ackOf     := dur.ackOf
      outboxOf  := dur.outboxOf
      crashCut  := dur.crashCut
      recover   := dur.recover }

/-- Exact bidirectional correspondence #1:
    Functional `RefinementJudgment` (empty profile, identity `ObsMap`, unconditional `A`)
    is logically equivalent (`↔`) to G4 `WrelaCore.Core.Refinement.Refines`! -/
theorem g4_refines_iff_refinementJudgment
    {Sc Sa I O E Eff : Type} (i0 : I)
    (R : Sc → Sa → Prop)
    (impl : TransitionContract Sc I O E Eff)
    (spec : TransitionContract Sa I O E Eff) :
    RefinementJudgment {} R (ObsMap.id O E Eff) (EnvAssumption.trivial () i0)
      (LayerSystem.ofContract impl) (LayerSystem.ofContract spec)
      (CostBridge.id CostAlgebra.unitTrivial) ↔
    Refines R impl spec := by
  constructor
  · intro hj
    refine
      { init_sim        := hj.init_sim rfl
        dom_preserve    := fun sc sa i hr hcInv hsInv hsDom =>
          hj.dom_preserve rfl () [] sc sa i True.intro hr hcInv hsInv hsDom
        accept_preserve := fun sc sa i hr hcInv hsInv hsDom =>
          hj.accept_preserve rfl () [] sc sa i True.intro hr hcInv hsInv hsDom
        step_sim        := fun sc sa i sc' out effs hr hcInv hsInv hsDom hstep => ?_ }
    obtain ⟨sa', hstepA, hr'⟩ :=
      hj.step_sim rfl rfl () [] sc sa i sc' out effs True.intro hr hcInv hsInv hsDom hstep
    rw [ObsMap.id_mapOutcome, ObsMap.id_projectEffs] at hstepA
    exact ⟨sa', hstepA, hr'⟩
  · intro href
    refine
      { init_sim        := fun _ => href.init_sim
        dom_preserve    := fun _ _ _ sc sa i _ => href.dom_preserve sc sa i
        accept_preserve := fun _ _ _ sc sa i _ => href.accept_preserve sc sa i
        step_sim        := fun _ _ _ _ sc sa i sc' out effs _ hr hcInv hsInv hsDom hstep => ?_
        env_discipline  := fun _ _ _ _ => True.intro
        frame_law       := fun h => by cases h
        stutter_law     := fun h => by cases h
        stutter_discipline := fun _ _ _ _ h => h
        cost_law        := fun h => by cases h
        recovery_law    := fun h => by cases h }
    rw [ObsMap.id_mapOutcome, ObsMap.id_projectEffs]
    exact href.step_sim sc sa i sc' out effs hr hcInv hsInv hsDom hstep

/-- Exact bidirectional correspondence #2:
    Functional `TotalRefinementJudgment` is logically equivalent (`↔`) to G4 `TotalRefines`! -/
theorem g4_totalRefines_iff_totalRefinementJudgment
    {Sc Sa I O E Eff : Type} (i0 : I)
    (R : Sc → Sa → Prop)
    (impl : TransitionContract Sc I O E Eff)
    (spec : TransitionContract Sa I O E Eff) :
    TotalRefinementJudgment {} R (ObsMap.id O E Eff) (EnvAssumption.trivial () i0)
      (LayerSystem.ofContract impl) (LayerSystem.ofContract spec)
      (CostBridge.id CostAlgebra.unitTrivial) ↔
    TotalRefines R impl spec := by
  unfold TotalRefinementJudgment TotalRefines
  exact and_congr Iff.rfl (g4_refines_iff_refinementJudgment i0 R impl spec)

/-- Exact correspondence #3a (forward):
    Every G4 `StutterRefines R lt rank impl spec` lifts cleanly with zero loss of
    obligation into `RefinementJudgment { hasHiddenWork := true }`! -/
theorem g4_stutterRefines_to_refinementJudgment
    {Sc Sa I O E Eff α : Type} (i0 : I)
    {R : Sc → Sa → Prop} {lt : α → α → Prop} {rank : Sc → α}
    {impl : StutterSystem Sc I O E Eff}
    {spec : TransitionContract Sa I O E Eff}
    (hs : StutterRefines R lt rank impl spec) :
    RefinementJudgment { hasHiddenWork := true } R (ObsMap.id O E Eff)
      (EnvAssumption.trivial () i0)
      (layerOfStutter impl) (LayerSystem.ofContract spec)
      (CostBridge.id CostAlgebra.unitTrivial) where
  init_sim        := fun _ => hs.init_sim
  dom_preserve    := fun _ _ _ sc sa i _ => hs.dom_preserve sc sa i
  accept_preserve := fun _ _ _ sc sa i _ => hs.accept_preserve sc sa i
  step_sim        := fun _ _ _ _ sc sa i sc' out effs _ hr hcInv hsInv hsDom hstep => by
    rw [ObsMap.id_mapOutcome, ObsMap.id_projectEffs]
    exact hs.visible_sim sc sa i sc' out effs hr hcInv hsInv hsDom hstep
  env_discipline  := fun _ _ _ _ => True.intro
  frame_law       := fun h => by cases h
  stutter_law     := fun _ =>
    WFStutter.ofRankFn lt rank hs.wf
      (fun sc sa sc' hr hcInv hsInv hsil => Or.inl (hs.silent_sim sc sa sc' hr hcInv hsInv hsil))
  stutter_discipline := fun h => by cases h
  cost_law        := fun h => by cases h
  recovery_law    := fun h => by cases h

/-- Exact correspondence #3b (backward):
    Every `RefinementJudgment { hasHiddenWork := true }` from `layerOfStutter impl`
    to `LayerSystem.ofContract spec` yields a full G4 `StutterRefinesRel` witness (and
    therefore `Refines` plus impossibility of infinite silent stuttering)! -/
theorem refinementJudgment_to_g4_stutterRefinesRel
    {Sc Sa I O E Eff : Type} {i0 : I}
    {R : Sc → Sa → Prop}
    {impl : StutterSystem Sc I O E Eff}
    {spec : TransitionContract Sa I O E Eff}
    (hj : RefinementJudgment { hasHiddenWork := true } R (ObsMap.id O E Eff)
      (EnvAssumption.trivial () i0)
      (layerOfStutter impl) (LayerSystem.ofContract spec)
      (CostBridge.id CostAlgebra.unitTrivial)) :
    ∃ (α : Type) (lt : α → α → Prop) (Rrank : α → Sc → Sa → Prop),
      (∀ sc sa, R sc sa ↔ ∃ r, Rrank r sc sa) ∧
      StutterRefinesRel Rrank lt impl spec := by
  obtain ⟨α, lt, Rrank, wf, hiff, hsil⟩ := (hj.stutter_law rfl).exists_rank
  refine ⟨α, lt, Rrank, hiff, ?_⟩
  refine
    { wf := wf
      init_sim := by
        intro sc hi
        obtain ⟨sa, hsi, hr⟩ := hj.init_sim rfl sc hi
        obtain ⟨r, hrr⟩ := (hiff sc sa).mp hr
        exact ⟨r, sa, hsi, hrr⟩
      dom_preserve := fun r sc sa i hrr hcInv hsInv hsDom =>
        hj.dom_preserve rfl () [] sc sa i True.intro ((hiff sc sa).mpr ⟨r, hrr⟩) hcInv hsInv hsDom
      accept_preserve := fun r sc sa i hrr hcInv hsInv hsDom =>
        hj.accept_preserve rfl () [] sc sa i True.intro ((hiff sc sa).mpr ⟨r, hrr⟩) hcInv hsInv hsDom
      silent_sim := by
        intro r sc sa sc' hrr hcInv hsInv hstep
        rcases hsil r sc sa sc' hrr hcInv hsInv hstep with ⟨r', hlt, hrr'⟩ | ⟨_, _, hfalse, _⟩
        · exact ⟨r', hlt, hrr'⟩
        · exact False.elim hfalse
      visible_sim := by
        intro r sc sa i sc' out effs hrr hcInv hsInv hsDom hstep
        obtain ⟨sa', hstepA, hr'⟩ :=
          hj.step_sim rfl rfl () [] sc sa i sc' out effs True.intro
            ((hiff sc sa).mpr ⟨r, hrr⟩) hcInv hsInv hsDom hstep
        rw [ObsMap.id_mapOutcome, ObsMap.id_projectEffs] at hstepA
        obtain ⟨r', hrr'⟩ := (hiff sc' sa').mp hr'
        exact ⟨r', sa', hstepA, hrr'⟩ }

/-- Exact bidirectional correspondence #4:
    Durable `RefinementJudgment { hasDurability := true }` is logically equivalent (`↔`)
    to G4 `WrelaCore.Core.Refinement.CrashRecoveryRefines`! -/
theorem g4_crashRecoveryRefines_iff_refinementJudgment
    {Sc Sa I O E Eff DC DA Ack Out : Type} (i0 : I)
    (R : Sc → Sa → Prop)
    (impl : TransitionContract Sc I O E Eff)
    (spec : TransitionContract Sa I O E Eff)
    (durC : DurableSystem Sc DC Ack Out)
    (durA : DurableSystem Sa DA Ack Out) :
    RefinementJudgment { hasDurability := true } R (ObsMap.id O E Eff)
      (EnvAssumption.trivial () i0)
      (layerOfDurable impl durC) (layerOfDurable spec durA)
      (CostBridge.id CostAlgebra.unitTrivial) ↔
    CrashRecoveryRefines R impl spec durC durA := by
  constructor
  · intro hj
    have hrec := hj.recovery_law rfl
    refine
      { refines :=
          { init_sim        := hj.init_sim rfl
            dom_preserve    := fun sc sa i hr hcInv hsInv hsDom =>
              hj.dom_preserve rfl () [] sc sa i True.intro hr hcInv hsInv hsDom
            accept_preserve := fun sc sa i hr hcInv hsInv hsDom =>
              hj.accept_preserve rfl () [] sc sa i True.intro hr hcInv hsInv hsDom
            step_sim        := fun sc sa i sc' out effs hr hcInv hsInv hsDom hstep => by
              obtain ⟨sa', hstepA, hr'⟩ :=
                hj.step_sim rfl rfl () [] sc sa i sc' out effs True.intro hr hcInv hsInv hsDom hstep
              rw [ObsMap.id_mapOutcome, ObsMap.id_projectEffs] at hstepA
              exact ⟨sa', hstepA, hr'⟩ }
        durable_agree          := hrec.durable_agree
        clean_cut_admissible_c := hrec.clean_cut_admissible_c
        clean_cut_admissible_a := hrec.clean_cut_admissible_a
        crash_cut_valid        := hrec.crash_cut_valid
        recover_sim            := hrec.recover_sim }
  · intro hcr
    refine
      { init_sim        := fun _ => hcr.refines.init_sim
        dom_preserve    := fun _ _ _ sc sa i _ => hcr.refines.dom_preserve sc sa i
        accept_preserve := fun _ _ _ sc sa i _ => hcr.refines.accept_preserve sc sa i
        step_sim        := fun _ _ _ _ sc sa i sc' out effs _ hr hcInv hsInv hsDom hstep => by
          rw [ObsMap.id_mapOutcome, ObsMap.id_projectEffs]
          exact hcr.refines.step_sim sc sa i sc' out effs hr hcInv hsInv hsDom hstep
        env_discipline  := fun _ _ _ _ => True.intro
        frame_law       := fun h => by cases h
        stutter_law     := fun h => by cases h
        stutter_discipline := fun _ _ _ _ h => h
        cost_law        := fun h => by cases h
        recovery_law    := fun _ =>
          { durable_agree          := hcr.durable_agree
            clean_cut_admissible_c := hcr.clean_cut_admissible_c
            clean_cut_admissible_a := hcr.clean_cut_admissible_a
            crash_cut_valid        := hcr.crash_cut_valid
            recover_sim            := hcr.recover_sim } }

/-! ============================================================================
    SECTION 2: Three-Step Composed Proof #1 — Seats (`Bitmask → SortedSet → Contract`)
    ============================================================================ -/

inductive SeatErr where | full deriving DecidableEq, BEq, Repr
inductive SeatVisEvent where | reserved (seat : Fin 64) deriving DecidableEq, BEq, Repr
inductive SeatAlgEvent where | algProbe | algReserved (seat : Fin 64) deriving DecidableEq, BEq, Repr
inductive SeatRepEvent where | scanStep | repProbe | bitSet (seat : Fin 64) deriving DecidableEq, BEq, Repr

def seatCostUnit : CostUnit := ⟨"seat_ops"⟩

def seatsProfile : ContractProfile where
  hasFraming       := true
  hasHiddenWork    := true
  hasCostBound     := true
  hasEnvAssumption := false
  hasDurability    := true

def leastFreeAux (taken : Nat → Bool) (start : Nat) : Nat → Option (Fin 64)
  | 0 => none
  | rem + 1 =>
    if hlt : start < 64 then
      if taken start = false then some ⟨start, hlt⟩
      else leastFreeAux taken (start + 1) rem
    else none

def leastFree (taken : Nat → Bool) : Option (Fin 64) := leastFreeAux taken 0 64

private theorem leastFreeAux_congr {f1 f2 : Nat → Bool}
    (h : ∀ k, k < 64 → f1 k = f2 k) (start rem : Nat) :
    leastFreeAux f1 start rem = leastFreeAux f2 start rem := by
  induction rem generalizing start with
  | zero => rfl
  | succ r ih =>
    unfold leastFreeAux
    by_cases hlt : start < 64
    · simp only [hlt, ↓reduceDIte, h start hlt]
      cases f2 start with | false => rfl | true => exact ih (start + 1)
    · simp [hlt]

theorem leastFree_congr {f1 f2 : Nat → Bool} (h : ∀ k, k < 64 → f1 k = f2 k) :
    leastFree f1 = leastFree f2 := leastFreeAux_congr h 0 64

private theorem leastFreeAux_some_spec (f : Nat → Bool) (start rem : Nat) (k : Fin 64)
    (hsome : leastFreeAux f start rem = some k) :
    start ≤ k.val ∧ f k.val = false ∧ ∀ j, start ≤ j → j < k.val → f j = true := by
  induction rem generalizing start with
  | zero => cases hsome
  | succ r ih =>
    unfold leastFreeAux at hsome
    by_cases hlt : start < 64
    · simp only [hlt, ↓reduceDIte] at hsome
      cases hf : f start with
      | false =>
        simp only [hf, ↓reduceIte, Option.some.injEq] at hsome
        subst hsome
        exact ⟨Nat.le_refl _, hf, fun j h1 h2 => by dsimp only at h2; omega⟩
      | true =>
        simp only [hf, Bool.true_eq_false, ↓reduceIte] at hsome
        obtain ⟨hle, hfk, hall⟩ := ih (start + 1) hsome
        refine ⟨by omega, hfk, fun j h1 h2 => ?_⟩
        by_cases hjeq : j = start
        · subst hjeq; exact hf
        · exact hall j (by omega) h2
    · simp [hlt] at hsome

theorem leastFree_some_minimal (f : Nat → Bool) (k : Fin 64) (h : leastFree f = some k) :
    f k.val = false ∧ ∀ j : Fin 64, j.val < k.val → f j.val = true := by
  obtain ⟨_, hfk, hall⟩ := leastFreeAux_some_spec f 0 64 k h
  exact ⟨hfk, fun j hj => hall j.val (Nat.zero_le _) hj⟩

private theorem leastFreeAux_none_iff (f : Nat → Bool) (start rem : Nat) (hcov : start + rem = 64) :
    leastFreeAux f start rem = none ↔ ∀ j, start ≤ j → j < 64 → f j = true := by
  induction rem generalizing start with
  | zero => exact ⟨fun _ j h1 h2 => by omega, fun _ => rfl⟩
  | succ r ih =>
    unfold leastFreeAux
    have hlt : start < 64 := by omega
    simp only [hlt, ↓reduceDIte]
    cases hf : f start with
    | false =>
      simp only [↓reduceIte, reduceCtorEq, false_iff]
      intro hall; have := hall start (Nat.le_refl _) hlt; rw [hf] at this; cases this
    | true =>
      simp only [Bool.true_eq_false, ↓reduceIte]
      rw [ih (start + 1) (by omega)]
      constructor
      · intro hall j h1 h2
        by_cases hjeq : j = start
        · subst hjeq; exact hf
        · exact hall j (by omega) h2
      · intro hall j h1 h2; exact hall j (by omega) h2

theorem leastFree_none_iff (f : Nat → Bool) :
    leastFree f = none ↔ ∀ j : Fin 64, f j.val = true := by
  rw [leastFree, leastFreeAux_none_iff f 0 64 (by decide)]
  exact ⟨fun h j => h j.val (Nat.zero_le _) j.isLt, fun h j _ hj => h ⟨j, hj⟩⟩

def setSeatBit (m : BitVec 64) (k : Fin 64) : BitVec 64 := m ||| (1#64 <<< k.val)

theorem getLsbD_setSeatBit (m : BitVec 64) (k j : Fin 64) :
    (setSeatBit m k).getLsbD j.val = if j = k then true else m.getLsbD j.val := by
  unfold setSeatBit
  rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  have hjLt : j.val < 64 := j.isLt
  simp only [hjLt, decide_true, Bool.true_and]
  by_cases hjk : j = k
  · subst hjk; have hsub : j.val - j.val = 0 := Nat.sub_self _; simp [hsub]
  · have hne : j.val ≠ k.val := fun hv => hjk (Fin.ext hv)
    by_cases hle : k.val ≤ j.val
    · have hpos : j.val - k.val ≠ 0 := by omega
      have hbit : (1#64).getLsbD (j.val - k.val) = false := by
        rw [BitVec.getLsbD_ofNat]
        have hpow : (1 : Nat) / 2 ^ (j.val - k.val) = 0 := by
          cases hm : j.val - k.val with
          | zero => exact absurd hm hpos
          | succ t =>
            exact Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (by decide : 1 < 2)
              (Nat.le_self_pow (Nat.succ_ne_zero t) 2))
        simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hpow]
      simp [hjk, hbit]
    · simp [hjk, hle]

def insertSorted (k : Fin 64) : List (Fin 64) → List (Fin 64)
  | [] => [k]
  | x :: xs =>
    if k.val < x.val then k :: x :: xs
    else if k = x then x :: xs
    else x :: insertSorted k xs

theorem mem_insertSorted (k j : Fin 64) (xs : List (Fin 64)) :
    j ∈ insertSorted k xs ↔ j = k ∨ j ∈ xs := by
  induction xs with
  | nil => simp [insertSorted]
  | cons x rest ih =>
    unfold insertSorted
    by_cases hlt : k.val < x.val
    · simp [hlt]
    · simp only [hlt, ↓reduceIte]
      by_cases heq : k = x
      · subst heq; simp only [↓reduceIte, List.mem_cons]
        exact ⟨fun h => by rcases h with rfl | hr; exact Or.inl rfl; exact Or.inr (Or.inr hr),
               fun h => by rcases h with rfl | rfl | hr; exact Or.inl rfl; exact Or.inl rfl; exact Or.inr hr⟩
      · simp only [heq, ↓reduceIte, List.mem_cons, ih]
        exact ⟨fun h => by rcases h with rfl | rfl | hr; exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr hr),
               fun h => by rcases h with rfl | rfl | hr; exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr hr)⟩

theorem pairwise_insertSorted (k : Fin 64) (xs : List (Fin 64))
    (hp : xs.Pairwise (fun a b => a.val < b.val)) :
    (insertSorted k xs).Pairwise (fun a b => a.val < b.val) := by
  induction xs with
  | nil => simp [insertSorted]
  | cons x rest ih =>
    rw [List.pairwise_cons] at hp
    unfold insertSorted
    by_cases hlt : k.val < x.val
    · simp only [hlt, ↓reduceIte, List.pairwise_cons]
      refine ⟨fun y hy => ?_, hp.1, hp.2⟩
      rcases List.mem_cons.mp hy with rfl | hm
      · exact hlt
      · exact Nat.lt_trans hlt (hp.1 y hm)
    · simp only [hlt, ↓reduceIte]
      by_cases heq : k = x
      · simp only [heq, ↓reduceIte, List.pairwise_cons]; exact hp
      · simp only [heq, ↓reduceIte, List.pairwise_cons]
        refine ⟨fun y hy => ?_, ih hp.2⟩
        rcases (mem_insertSorted k y rest).mp hy with heqy | hm
        · rw [heqy]
          have hne : k.val ≠ x.val := fun hv => heq (Fin.ext hv)
          omega
        · exact hp.1 y hm

theorem decide_mem_insertSorted (k j : Fin 64) (xs : List (Fin 64)) :
    decide (j ∈ insertSorted k xs) = if j = k then true else decide (j ∈ xs) := by
  by_cases hjk : j = k
  · subst hjk; simp [mem_insertSorted]
  · simp only [hjk, ↓reduceIte]
    by_cases hm : j ∈ xs
    · simp [hm, (mem_insertSorted k j xs).mpr (Or.inr hm)]
    · have hni : j ∉ insertSorted k xs := fun h => by
        rcases (mem_insertSorted k j xs).mp h with rfl | h2
        · exact hjk rfl
        · exact hm h2
      simp [hm, hni]

structure SeatSpecState where
  taken : Fin 64 → Bool
  epoch : Nat

structure SeatAlgState where
  takenList : List (Fin 64)
  epoch     : Nat
  deriving DecidableEq, Repr

structure SeatRepState where
  mask       : BitVec 64
  epoch      : Nat
  dirtyScrub : Nat
  scanHint   : Nat
  deriving DecidableEq, Repr

def seatSpecLookup (s : SeatSpecState) (k : Nat) : Bool := if h : k < 64 then s.taken ⟨k, h⟩ else true
def seatAlgLookup (s : SeatAlgState) (k : Nat) : Bool := if h : k < 64 then decide (⟨k, h⟩ ∈ s.takenList) else true
def seatRepLookup (s : SeatRepState) (k : Nat) : Bool := s.mask.getLsbD k

def seatsSpecLayer :
    LayerSystem seatCostUnit Nat SeatSpecState Unit (Fin 64) SeatErr SeatVisEvent Nat SeatSpecState Nat Unit where
  contract :=
    { init   := fun s => (∀ k : Fin 64, s.taken k = false) ∧ s.epoch = 0
      dom    := fun _ _ => True
      accept := fun s _ => ∃ k : Fin 64, s.taken k = false
      step   := fun s _ s' out effs =>
        match leastFree (seatSpecLookup s) with
        | some k => s' = { taken := fun j => if j = k then true else s.taken j, epoch := s.epoch } ∧ out = .ok k ∧ effs = [.reserved k]
        | none   => s' = s ∧ out = .reject .full ∧ effs = []
      inv    := fun _ => True }
  silent     := fun _ _ => False
  silent_inv := fun _ _ _ h => False.elim h
  frameOf    := fun _ s => s.epoch
  costAlg    := CostAlgebra.nat seatCostUnit
  costOf     := fun _ _ => 0
  durable    := { durableOf := id, ackOf := fun s => s.epoch, outboxOf := fun _ => (), crashCut := fun s d => d = s, recover := id }

def seatsAlgLayer :
    LayerSystem seatCostUnit Nat SeatAlgState Unit (Fin 64) SeatErr SeatAlgEvent Nat SeatAlgState Nat Unit where
  contract :=
    { init   := fun s => s.takenList = [] ∧ s.epoch = 0
      dom    := fun _ _ => True
      accept := fun s _ => ∃ k : Fin 64, k ∉ s.takenList
      step   := fun s _ s' out effs =>
        match leastFree (seatAlgLookup s) with
        | some k => s' = { takenList := insertSorted k s.takenList, epoch := s.epoch } ∧ out = .ok k ∧ effs = [.algProbe, .algReserved k]
        | none   => s' = s ∧ out = .reject .full ∧ effs = []
      inv    := fun s => s.takenList.Pairwise (fun a b => a.val < b.val) }
  silent     := fun _ _ => False
  silent_inv := fun _ _ _ h => False.elim h
  frameOf    := fun _ s => s.epoch
  costAlg    := CostAlgebra.nat seatCostUnit
  costOf     := fun _ _ => 16
  durable    := { durableOf := id, ackOf := fun s => s.epoch, outboxOf := fun _ => (), crashCut := fun s d => d = s, recover := id }

def seatsRepLayer :
    LayerSystem seatCostUnit Nat SeatRepState Unit (Fin 64) SeatErr SeatRepEvent Nat (BitVec 64 × Nat) Nat Unit where
  contract :=
    { init   := fun s => s.mask = 0#64 ∧ s.epoch = 0 ∧ s.dirtyScrub = 0 ∧ s.scanHint = 0
      dom    := fun _ _ => True
      accept := fun s _ => ∃ k : Fin 64, s.mask.getLsbD k.val = false
      step   := fun s _ s' out effs =>
        match leastFree (seatRepLookup s) with
        | some k => s' = { mask := setSeatBit s.mask k, epoch := s.epoch, dirtyScrub := 2, scanHint := k.val } ∧
                    out = .ok k ∧ effs = [.scanStep, .repProbe, .bitSet k]
        | none   => s' = s ∧ out = .reject .full ∧ effs = []
      inv    := fun _ => True }
  silent     := fun s s' => 0 < s.dirtyScrub ∧ s' = { s with dirtyScrub := s.dirtyScrub - 1 }
  silent_inv := fun _ _ _ _ => trivial
  frameOf    := fun _ s => s.epoch
  costAlg    := CostAlgebra.nat seatCostUnit
  costOf     := fun _ _ => 64
  durable    :=
    { durableOf := fun s => (s.mask, s.epoch)
      ackOf     := fun s => s.epoch
      outboxOf  := fun _ => ()
      crashCut  := fun s d => d = (s.mask, s.epoch)
      recover   := fun d => { mask := d.1, epoch := d.2, dirtyScrub := 0, scanHint := 0 } }

def seatsRel12 (sc : SeatRepState) (sm : SeatAlgState) : Prop :=
  sc.epoch = sm.epoch ∧ ∀ k : Fin 64, sc.mask.getLsbD k.val = decide (k ∈ sm.takenList)

def seatsRel23 (sm : SeatAlgState) (sa : SeatSpecState) : Prop :=
  sm.epoch = sa.epoch ∧ ∀ k : Fin 64, decide (k ∈ sm.takenList) = sa.taken k

def seatsRelDirect (sc : SeatRepState) (sa : SeatSpecState) : Prop :=
  sc.epoch = sa.epoch ∧ ∀ k : Fin 64, sc.mask.getLsbD k.val = sa.taken k

def piSeats1 : ObsMap (Fin 64) SeatErr SeatRepEvent (Fin 64) SeatErr SeatAlgEvent where
  mapOk   := id
  mapErr  := id
  effProj := ⟨fun | .scanStep => none | .repProbe => some .algProbe | .bitSet k => some (.algReserved k)⟩

def piSeats2 : ObsMap (Fin 64) SeatErr SeatAlgEvent (Fin 64) SeatErr SeatVisEvent where
  mapOk   := id
  mapErr  := id
  effProj := ⟨fun | .algProbe => none | .algReserved k => some (.reserved k)⟩

def seatsBridge12 : CostBridge seatsRepLayer.costAlg seatsAlgLayer.costAlg :=
  CostBridge.ofSameAlg (CostAlgebra.nat seatCostUnit) 48

def seatsBridge23 : CostBridge seatsAlgLayer.costAlg seatsSpecLayer.costAlg :=
  CostBridge.ofSameAlg (CostAlgebra.nat seatCostUnit) 16

theorem seatsAlg_wf : WellFormedContract seatsAlgLayer.contract := by
  have hinv : InvPreserved seatsAlgLayer.contract := by
    constructor
    · intro s ⟨hl, _⟩; dsimp only [seatsAlgLayer]; rw [hl]; exact List.Pairwise.nil
    · intro s _ s' out effs hi _ hs
      dsimp only [seatsAlgLayer] at hs hi ⊢
      cases hl : leastFree (seatAlgLookup s) with
      | some k => rw [hl] at hs; rw [hs.1]; exact pairwise_insertSorted k s.takenList hi
      | none => rw [hl] at hs; rw [hs.1]; exact hi
  have hacc : AcceptIffLaw seatsAlgLayer.contract := by
    intro s _ s' out effs _ _ hs
    dsimp only [seatsAlgLayer] at hs
    cases hl : leastFree (seatAlgLookup s) with
    | some k =>
      rw [hl] at hs; obtain ⟨_, rfl, _⟩ := hs
      have hf := (leastFree_some_minimal (seatAlgLookup s) k hl).1
      simp only [seatAlgLookup, k.isLt, ↓reduceDIte, decide_eq_false_iff_not] at hf
      exact ⟨fun _ => ⟨k, hf⟩, fun _ => rfl⟩
    | none =>
      rw [hl] at hs; obtain ⟨_, rfl, _⟩ := hs
      have hall := (leastFree_none_iff (seatAlgLookup s)).mp hl
      exact ⟨fun h => (by cases h), fun ⟨k, hk⟩ => by
        have ht := hall k; simp only [seatAlgLookup, k.isLt, ↓reduceDIte, decide_eq_true_eq] at ht; exact False.elim (hk ht)⟩
  have htot : TotalOnDomain seatsAlgLayer.contract := by
    intro s _ _ _
    cases hl : leastFree (seatAlgLookup s) with
    | some k => exact ⟨{ takenList := insertSorted k s.takenList, epoch := s.epoch }, .ok k, [.algProbe, .algReserved k], by simp [seatsAlgLayer, hl]⟩
    | none => exact ⟨s, .reject .full, [], by simp [seatsAlgLayer, hl]⟩
  have hrej : RejectPreservesLaw seatsAlgLayer.contract := by
    intro s _ s' e effs _ _ hs
    dsimp only [seatsAlgLayer] at hs
    cases hl : leastFree (seatAlgLookup s) with
    | some k => rw [hl] at hs; cases hs.2.1
    | none => rw [hl] at hs; exact ⟨hs.1, hs.2.2⟩
  exact ⟨hinv, hacc, htot, hrej, nonVacuous_of_laws hinv htot hacc
    ⟨{ takenList := [], epoch := 0 }, rfl, rfl⟩
    ⟨{ takenList := [], epoch := 0 }, (), ⟨_, ⟨rfl, rfl⟩, ReachableFrom.refl _⟩, trivial, ⟨⟨0, by decide⟩, by simp⟩⟩⟩

theorem seatsRep_wf : WellFormedContract seatsRepLayer.contract := by
  have hinv : InvPreserved seatsRepLayer.contract := ⟨fun _ _ => trivial, fun _ _ _ _ _ _ _ _ => trivial⟩
  have hacc : AcceptIffLaw seatsRepLayer.contract := by
    intro s _ s' out effs _ _ hs
    dsimp only [seatsRepLayer] at hs
    cases hl : leastFree (seatRepLookup s) with
    | some k =>
      rw [hl] at hs; obtain ⟨_, rfl, _⟩ := hs
      exact ⟨fun _ => ⟨k, (leastFree_some_minimal (seatRepLookup s) k hl).1⟩, fun _ => rfl⟩
    | none =>
      rw [hl] at hs; obtain ⟨_, rfl, _⟩ := hs
      have hall := (leastFree_none_iff (seatRepLookup s)).mp hl
      exact ⟨fun h => (by cases h), fun ⟨k, hk⟩ => by have ht := hall k; dsimp only [seatRepLookup] at ht; rw [hk] at ht; cases ht⟩
  have htot : TotalOnDomain seatsRepLayer.contract := by
    intro s _ _ _
    cases hl : leastFree (seatRepLookup s) with
    | some k => exact ⟨{ mask := setSeatBit s.mask k, epoch := s.epoch, dirtyScrub := 2, scanHint := k.val }, .ok k, [.scanStep, .repProbe, .bitSet k], by simp [seatsRepLayer, hl]⟩
    | none => exact ⟨s, .reject .full, [], by simp [seatsRepLayer, hl]⟩
  have hrej : RejectPreservesLaw seatsRepLayer.contract := by
    intro s _ s' e effs _ _ hs
    dsimp only [seatsRepLayer] at hs
    cases hl : leastFree (seatRepLookup s) with
    | some k => rw [hl] at hs; cases hs.2.1
    | none => rw [hl] at hs; exact ⟨hs.1, hs.2.2⟩
  exact ⟨hinv, hacc, htot, hrej, nonVacuous_of_laws hinv htot hacc
    ⟨{ mask := 0#64, epoch := 0, dirtyScrub := 0, scanHint := 0 }, rfl, rfl, rfl, rfl⟩
    ⟨{ mask := 0#64, epoch := 0, dirtyScrub := 0, scanHint := 0 }, (), ⟨_, ⟨rfl, rfl, rfl, rfl⟩, ReachableFrom.refl _⟩, trivial, ⟨⟨0, by decide⟩, by decide⟩⟩⟩

theorem pos_seats_step1_rep_to_alg :
    TotalRefinementJudgment seatsProfile seatsRel12 piSeats1
      (EnvAssumption.trivial () ()) seatsRepLayer seatsAlgLayer seatsBridge12 := by
  refine ⟨seatsRep_wf, ?_⟩
  refine
    { init_sim := fun _ sc ⟨hm, he, _, _⟩ => ⟨{ takenList := [], epoch := 0 }, ⟨rfl, rfl⟩, he, fun k => by rw [hm]; simp⟩
      dom_preserve := fun _ _ _ _ _ _ _ _ _ _ _ => trivial
      accept_preserve := fun _ _ _ sc sm _ _ ⟨_, hb⟩ _ _ _ =>
        ⟨fun ⟨k, hk⟩ => ⟨k, of_decide_eq_false ((hb k).symm.trans hk)⟩,
         fun ⟨k, hk⟩ => ⟨k, (hb k).trans (decide_eq_false hk)⟩⟩
      step_sim := ?_
      env_discipline := fun _ _ _ _ => trivial
      frame_law := ?_
      stutter_law := fun _ => WFStutter.ofRankFn (· < ·) (fun s => s.dirtyScrub) Nat.lt_wfRel.wf
        (fun sc sm sc' hr _ _ ⟨hpos, hs'⟩ => by subst hs'; exact Or.inl ⟨hr, by dsimp only; omega⟩)
      stutter_discipline := fun h => by cases h
      cost_law := fun _ _ _ _ _ _ _ _ _ _ _ => by show 64 ≤ 16 + 48; omega
      recovery_law := fun _ =>
        { durable_agree := fun _ _ ⟨he, _⟩ _ _ => ⟨he, rfl⟩
          clean_cut_admissible_c := fun _ _ => rfl
          clean_cut_admissible_a := fun _ _ => rfl
          crash_cut_valid := fun _ _ _ _ => trivial
          recover_sim := fun sc sm dC hr _ hmInv hc => by subst hc; exact ⟨sm, rfl, trivial, hmInv, hr, rfl, rfl, rfl, rfl⟩ } }
  · intro _ _ _ _ sc sm _ sc' outC effsC _ ⟨he, hb⟩ _ _ _ hs
    have hlf : leastFree (seatRepLookup sc) = leastFree (seatAlgLookup sm) :=
      leastFree_congr (fun k hk => by simp only [seatRepLookup, seatAlgLookup, hk, ↓reduceDIte]; exact hb ⟨k, hk⟩)
    dsimp only [seatsRepLayer] at hs
    cases hl : leastFree (seatRepLookup sc) with
    | some k =>
      rw [hl] at hs; obtain ⟨rfl, rfl, rfl⟩ := hs
      refine ⟨{ takenList := insertSorted k sm.takenList, epoch := sm.epoch }, ?_, he, fun j => ?_⟩
      · dsimp only [seatsAlgLayer]; rw [← hlf, hl]; exact ⟨rfl, rfl, rfl⟩
      · rw [getLsbD_setSeatBit, decide_mem_insertSorted]
        by_cases hjk : j = k
        · simp [hjk]
        · simp only [hjk, ↓reduceIte]; exact hb j
    | none =>
      rw [hl] at hs; obtain ⟨rfl, rfl, rfl⟩ := hs
      exact ⟨sm, by dsimp only [seatsAlgLayer]; rw [← hlf, hl]; exact ⟨rfl, rfl, rfl⟩, he, hb⟩
  · intro _
    refine ⟨fun _ _ _ ⟨he, _⟩ _ _ => he, fun _ _ sc _ _ sc' _ _ _ _ _ _ _ hs => ?_⟩
    dsimp only [seatsRepLayer] at hs ⊢
    cases hl : leastFree (seatRepLookup sc) with
    | some k => rw [hl] at hs; rw [hs.1]
    | none => rw [hl] at hs; rw [hs.1]

theorem pos_seats_step2_alg_to_spec :
    TotalRefinementJudgment seatsProfile seatsRel23 piSeats2
      (EnvAssumption.trivial () ()) seatsAlgLayer seatsSpecLayer seatsBridge23 := by
  refine ⟨seatsAlg_wf, ?_⟩
  refine
    { init_sim := fun _ sm ⟨hl, he⟩ => ⟨{ taken := fun _ => false, epoch := 0 }, ⟨fun _ => rfl, rfl⟩, he, fun k => by rw [hl]; simp⟩
      dom_preserve := fun _ _ _ _ _ _ _ _ _ _ _ => trivial
      accept_preserve := fun _ _ _ sm sa _ _ ⟨_, hm⟩ _ _ _ =>
        ⟨fun ⟨k, hk⟩ => ⟨k, (hm k).symm.trans (decide_eq_false hk)⟩,
         fun ⟨k, hk⟩ => ⟨k, of_decide_eq_false ((hm k).trans hk)⟩⟩
      step_sim := ?_
      env_discipline := fun _ _ _ _ => trivial
      frame_law := ?_
      stutter_law := fun _ => WFStutter.ofNoSilent (fun _ _ h => h)
      stutter_discipline := fun h => by cases h
      cost_law := fun _ _ _ _ _ _ _ _ _ _ _ => by show 16 ≤ 0 + 16; omega
      recovery_law := fun _ =>
        { durable_agree := fun _ _ ⟨he, _⟩ _ _ => ⟨he, rfl⟩
          clean_cut_admissible_c := fun _ _ => rfl
          clean_cut_admissible_a := fun _ _ => rfl
          crash_cut_valid := fun _ d hi hc => by subst hc; exact hi
          recover_sim := fun sm sa dM hr hmInv _ hc => by subst hc; exact ⟨sa, rfl, hmInv, trivial, hr, rfl, rfl, rfl, rfl⟩ } }
  · intro _ _ _ _ sm sa _ sm' outM effsM _ ⟨he, hm⟩ _ _ _ hs
    have hlf : leastFree (seatAlgLookup sm) = leastFree (seatSpecLookup sa) :=
      leastFree_congr (fun k hk => by simp only [seatAlgLookup, seatSpecLookup, hk, ↓reduceDIte]; exact hm ⟨k, hk⟩)
    dsimp only [seatsAlgLayer] at hs
    cases hl : leastFree (seatAlgLookup sm) with
    | some k =>
      rw [hl] at hs; obtain ⟨rfl, rfl, rfl⟩ := hs
      refine ⟨{ taken := fun j => if j = k then true else sa.taken j, epoch := sa.epoch }, ?_, he, fun j => ?_⟩
      · dsimp only [seatsSpecLayer]; rw [← hlf, hl]; exact ⟨rfl, rfl, rfl⟩
      · rw [decide_mem_insertSorted]; by_cases hjk : j = k <;> simp [hjk, hm j]
    | none =>
      rw [hl] at hs; obtain ⟨rfl, rfl, rfl⟩ := hs
      exact ⟨sa, by dsimp only [seatsSpecLayer]; rw [← hlf, hl]; exact ⟨rfl, rfl, rfl⟩, he, hm⟩
  · intro _
    refine ⟨fun _ _ _ ⟨he, _⟩ _ _ => he, fun _ _ sm _ _ sm' _ _ _ _ _ _ _ hs => ?_⟩
    dsimp only [seatsAlgLayer] at hs ⊢
    cases hl : leastFree (seatAlgLookup sm) with
    | some k => rw [hl] at hs; rw [hs.1]
    | none => rw [hl] at hs; rw [hs.1]

/-- Flagship 3-step composed Seats proof via `TotalRefinementJudgment.compSameProfile`. -/
theorem pos_seats_three_step_composed :
    TotalRefinementJudgment seatsProfile
      (WrelaCore.Refinement.relCompInv seatsAlgLayer.contract.inv seatsRel12 seatsRel23)
      (piSeats1.comp piSeats2)
      (EnvAssumption.trivial () ())
      seatsRepLayer seatsSpecLayer
      (seatsBridge12.comp seatsBridge23) :=
  TotalRefinementJudgment.compSameProfile
    (fun _ _ _ _ => trivial)
    pos_seats_step1_rep_to_alg
    pos_seats_step2_alg_to_spec

/-! ============================================================================
    SECTION 3: Three-Step Composed Proof #2 — Keyed Running Sum (`Array → Acc → Contract`)
    ============================================================================ -/

structure SumReq where
  key   : Fin 8
  delta : Int
  deriving DecidableEq, Repr
inductive SumErr where | zeroDelta deriving DecidableEq, BEq, Repr
inductive SumVisEvent where | updated (key : Fin 8) (newTotal : Int) deriving DecidableEq, BEq, Repr
inductive SumAlgEvent where | accAudit | accUpdated (key : Fin 8) (newTotal : Int) deriving DecidableEq, BEq, Repr
inductive SumRepEvent where | slotRead (idx : Nat) | repAudit | slotWrite (idx : Nat) (newTotal : Int) deriving DecidableEq, BEq, Repr

def sumCostUnit : CostUnit := ⟨"sum_ops"⟩

def runningSumProfile : ContractProfile where
  hasFraming       := true
  hasHiddenWork    := true
  hasCostBound     := true
  hasEnvAssumption := true
  hasDurability    := true

def sumFin8 (f : Fin 8 → Int) : Int := f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7
def updateFin8 (f : Fin 8 → Int) (k : Fin 8) (v : Int) (j : Fin 8) : Int := if j = k then v else f j

private theorem fin8_elim {P : Fin 8 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) :
    ∀ k : Fin 8, P k := by
  intro ⟨v, hv⟩
  match v with
  | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3
  | 4 => exact h4 | 5 => exact h5 | 6 => exact h6 | 7 => exact h7
  | _ + 8 => omega

theorem sumFin8_update (f : Fin 8 → Int) (k : Fin 8) (d : Int) :
    sumFin8 (updateFin8 f k (f k + d)) = sumFin8 f + d := by
  revert k; refine fin8_elim ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (simp [sumFin8, updateFin8]; omega)

theorem sumFin8_congr {f1 f2 : Fin 8 → Int} (h : ∀ k : Fin 8, f1 k = f2 k) : sumFin8 f1 = sumFin8 f2 := by
  unfold sumFin8; rw [h 0, h 1, h 2, h 3, h 4, h 5, h 6, h 7]

def listSetAt : List Int → Nat → Int → List Int
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, n + 1, v => x :: listSetAt xs n v

theorem length_listSetAt (xs : List Int) (idx : Nat) (v : Int) : (listSetAt xs idx v).length = xs.length := by
  induction xs generalizing idx with
  | nil => rfl
  | cons _ _ ih => cases idx with | zero => rfl | succ n => simp [listSetAt, ih]

theorem getD_listSetAt (xs : List Int) (idx j : Nat) (v : Int) (hlt : idx < xs.length) :
    (listSetAt xs idx v).getD j 0 = if j = idx then v else xs.getD j 0 := by
  induction xs generalizing idx j with
  | nil => simp at hlt
  | cons _ rest ih =>
    cases idx with
    | zero => cases j <;> rfl
    | succ n =>
      cases j with
      | zero => rfl
      | succ m =>
        have hlt' : n < rest.length := by simp at hlt; omega
        simp only [listSetAt, List.getD_cons_succ, ih n m hlt']
        by_cases hmn : m = n
        · subst hmn; simp
        · simp [hmn]

def initSlots8 : List Int := [0, 0, 0, 0, 0, 0, 0, 0]
theorem initSlots8_getD (k : Fin 8) : initSlots8.getD k.val 0 = 0 := by
  revert k; refine fin8_elim rfl rfl rfl rfl rfl rfl rfl rfl

def boundedDeltaPred (req : SumReq) : Prop := (-1000 : Int) ≤ req.delta ∧ req.delta ≤ 1000

def sumEnvRep : EnvAssumption Unit SumRepEvent SumReq where
  name       := "bounded_delta_rep"
  pred       := fun _ _ req => boundedDeltaPred req
  admissible := ⟨(), ⟨0, 1⟩, by decide, by decide⟩

def sumEnvAlg : EnvAssumption Unit SumAlgEvent SumReq where
  name       := "bounded_delta_alg"
  pred       := fun _ _ req => boundedDeltaPred req
  admissible := ⟨(), ⟨0, 1⟩, by decide, by decide⟩

structure SumSpecState where
  totals : Fin 8 → Int

structure SumAlgState where
  acc        : Fin 8 → Int
  grandTotal : Int

structure SumRepState where
  slots        : List Int
  pendingFlush : Nat
  deriving DecidableEq, Repr

def sumRepLookup (s : SumRepState) (k : Fin 8) : Int := s.slots.getD k.val 0
def sumSpecFrame (req : SumReq) (s : SumSpecState) (j : Fin 8) : Int := if j = req.key then 0 else s.totals j
def sumAlgFrame (req : SumReq) (s : SumAlgState) (j : Fin 8) : Int := if j = req.key then 0 else s.acc j
def sumRepFrame (req : SumReq) (s : SumRepState) (j : Fin 8) : Int := if j = req.key then 0 else sumRepLookup s j

def runningSumSpecLayer :
    LayerSystem sumCostUnit Nat SumSpecState SumReq Int SumErr SumVisEvent (Fin 8 → Int) SumSpecState Int Unit where
  contract :=
    { init   := fun s => ∀ k : Fin 8, s.totals k = 0
      dom    := fun _ req => boundedDeltaPred req
      accept := fun _ req => req.delta ≠ 0
      step   := fun s req s' out effs =>
        if req.delta = 0 then s' = s ∧ out = .reject .zeroDelta ∧ effs = []
        else let nv := s.totals req.key + req.delta
             s' = { totals := updateFin8 s.totals req.key nv } ∧ out = .ok nv ∧ effs = [.updated req.key nv]
      inv    := fun _ => True }
  silent     := fun _ _ => False
  silent_inv := fun _ _ _ h => False.elim h
  frameOf    := sumSpecFrame
  costAlg    := CostAlgebra.nat sumCostUnit
  costOf     := fun _ _ => 0
  durable    := { durableOf := id, ackOf := fun s => sumFin8 s.totals, outboxOf := fun _ => (), crashCut := fun s d => d = s, recover := id }

def runningSumAlgLayer :
    LayerSystem sumCostUnit Nat SumAlgState SumReq Int SumErr SumAlgEvent (Fin 8 → Int) SumAlgState Int Unit where
  contract :=
    { init   := fun s => (∀ k : Fin 8, s.acc k = 0) ∧ s.grandTotal = 0
      dom    := fun _ req => boundedDeltaPred req
      accept := fun _ req => req.delta ≠ 0
      step   := fun s req s' out effs =>
        if req.delta = 0 then s' = s ∧ out = .reject .zeroDelta ∧ effs = []
        else let nv := s.acc req.key + req.delta
             s' = { acc := updateFin8 s.acc req.key nv, grandTotal := s.grandTotal + req.delta } ∧
             out = .ok nv ∧ effs = [.accAudit, .accUpdated req.key nv]
      inv    := fun s => s.grandTotal = sumFin8 s.acc }
  silent     := fun _ _ => False
  silent_inv := fun _ _ _ h => False.elim h
  frameOf    := sumAlgFrame
  costAlg    := CostAlgebra.nat sumCostUnit
  costOf     := fun _ _ => 2
  durable    := { durableOf := id, ackOf := fun s => s.grandTotal, outboxOf := fun _ => (), crashCut := fun s d => d = s, recover := id }

def runningSumRepLayer :
    LayerSystem sumCostUnit Nat SumRepState SumReq Int SumErr SumRepEvent (Fin 8 → Int) (List Int) Int Unit where
  contract :=
    { init   := fun s => s.slots = initSlots8 ∧ s.pendingFlush = 0
      dom    := fun _ req => boundedDeltaPred req
      accept := fun _ req => req.delta ≠ 0
      step   := fun s req s' out effs =>
        if req.delta = 0 then s' = s ∧ out = .reject .zeroDelta ∧ effs = []
        else let nv := s.slots.getD req.key.val 0 + req.delta
             s' = { slots := listSetAt s.slots req.key.val nv, pendingFlush := 1 } ∧
             out = .ok nv ∧ effs = [.slotRead req.key.val, .repAudit, .slotWrite req.key.val nv]
      inv    := fun s => s.slots.length = 8 }
  silent     := fun s s' => 0 < s.pendingFlush ∧ s' = { s with pendingFlush := s.pendingFlush - 1 }
  silent_inv := fun _ _ hl ⟨_, hs'⟩ => by subst hs'; exact hl
  frameOf    := sumRepFrame
  costAlg    := CostAlgebra.nat sumCostUnit
  costOf     := fun _ _ => 10
  durable    :=
    { durableOf := fun s => s.slots
      ackOf     := fun s => sumFin8 (sumRepLookup s)
      outboxOf  := fun _ => ()
      crashCut  := fun s d => d = s.slots
      recover   := fun d => { slots := d, pendingFlush := 0 } }

def sumRel12 (sc : SumRepState) (sm : SumAlgState) : Prop := ∀ k : Fin 8, sumRepLookup sc k = sm.acc k
def sumRel23 (sm : SumAlgState) (sa : SumSpecState) : Prop := ∀ k : Fin 8, sm.acc k = sa.totals k
def sumRelDirect (sc : SumRepState) (sa : SumSpecState) : Prop := ∀ k : Fin 8, sumRepLookup sc k = sa.totals k

def piSum1 : ObsMap Int SumErr SumRepEvent Int SumErr SumAlgEvent where
  mapOk   := id
  mapErr  := id
  effProj := ⟨fun | .slotRead _ => none | .repAudit => some .accAudit
                  | .slotWrite idx v => if h : idx < 8 then some (.accUpdated ⟨idx, h⟩ v) else none⟩

def piSum2 : ObsMap Int SumErr SumAlgEvent Int SumErr SumVisEvent where
  mapOk   := id
  mapErr  := id
  effProj := ⟨fun | .accAudit => none | .accUpdated k v => some (.updated k v)⟩

def sumBridge12 : CostBridge runningSumRepLayer.costAlg runningSumAlgLayer.costAlg :=
  CostBridge.ofSameAlg (CostAlgebra.nat sumCostUnit) 8

def sumBridge23 : CostBridge runningSumAlgLayer.costAlg runningSumSpecLayer.costAlg :=
  CostBridge.ofSameAlg (CostAlgebra.nat sumCostUnit) 2

theorem sumAlg_wf : WellFormedContract runningSumAlgLayer.contract := by
  have hinv : InvPreserved runningSumAlgLayer.contract := by
    constructor
    · intro s ⟨ha, hg⟩; dsimp only [runningSumAlgLayer]; rw [hg, sumFin8_congr ha]; rfl
    · intro s req s' out effs hi _ hs
      dsimp only [runningSumAlgLayer] at hs hi ⊢
      by_cases hz : req.delta = 0
      · simp only [hz, ↓reduceIte] at hs; rw [hs.1]; exact hi
      · simp only [hz, ↓reduceIte] at hs; obtain ⟨rfl, _, _⟩ := hs; rw [hi, sumFin8_update]
  have hacc : AcceptIffLaw runningSumAlgLayer.contract := by
    intro s req s' out effs _ _ hs; dsimp only [runningSumAlgLayer] at hs
    by_cases hz : req.delta = 0
    · simp only [hz, ↓reduceIte] at hs; rw [hs.2.1]; exact ⟨fun h => (by cases h), fun hn => absurd hz hn⟩
    · simp only [hz, ↓reduceIte] at hs; rw [hs.2.1]; exact ⟨fun _ => hz, fun _ => rfl⟩
  have htot : TotalOnDomain runningSumAlgLayer.contract := by
    intro s req _ _
    by_cases hz : req.delta = 0
    · exact ⟨s, .reject .zeroDelta, [], by simp [runningSumAlgLayer, hz]⟩
    · exact ⟨{ acc := updateFin8 s.acc req.key (s.acc req.key + req.delta), grandTotal := s.grandTotal + req.delta },
             .ok (s.acc req.key + req.delta), [.accAudit, .accUpdated req.key (s.acc req.key + req.delta)],
             by simp [runningSumAlgLayer, hz]⟩
  have hrej : RejectPreservesLaw runningSumAlgLayer.contract := by
    intro s req s' e effs _ _ hs; dsimp only [runningSumAlgLayer] at hs
    by_cases hz : req.delta = 0
    · simp only [hz, ↓reduceIte] at hs; exact ⟨hs.1, hs.2.2⟩
    · simp only [hz, ↓reduceIte] at hs; cases hs.2.1
  exact ⟨hinv, hacc, htot, hrej, nonVacuous_of_laws hinv htot hacc
    ⟨{ acc := fun _ => 0, grandTotal := 0 }, fun _ => rfl, rfl⟩
    ⟨{ acc := fun _ => 0, grandTotal := 0 }, ⟨0, 1⟩, ⟨_, ⟨fun _ => rfl, rfl⟩, ReachableFrom.refl _⟩, ⟨by decide, by decide⟩, show (1 : Int) ≠ 0 by decide⟩⟩

theorem sumRep_wf : WellFormedContract runningSumRepLayer.contract := by
  have hinv : InvPreserved runningSumRepLayer.contract := by
    constructor
    · intro s ⟨hs, _⟩; dsimp only [runningSumRepLayer]; rw [hs]; rfl
    · intro s req s' out effs hi _ hs; dsimp only [runningSumRepLayer] at hs hi ⊢
      by_cases hz : req.delta = 0
      · simp only [hz, ↓reduceIte] at hs; rw [hs.1]; exact hi
      · simp only [hz, ↓reduceIte] at hs; rw [hs.1]; exact (length_listSetAt s.slots req.key.val _).trans hi
  have hacc : AcceptIffLaw runningSumRepLayer.contract := by
    intro s req s' out effs _ _ hs; dsimp only [runningSumRepLayer] at hs
    by_cases hz : req.delta = 0
    · simp only [hz, ↓reduceIte] at hs; rw [hs.2.1]; exact ⟨fun h => (by cases h), fun hn => absurd hz hn⟩
    · simp only [hz, ↓reduceIte] at hs; rw [hs.2.1]; exact ⟨fun _ => hz, fun _ => rfl⟩
  have htot : TotalOnDomain runningSumRepLayer.contract := by
    intro s req _ _
    by_cases hz : req.delta = 0
    · exact ⟨s, .reject .zeroDelta, [], by simp [runningSumRepLayer, hz]⟩
    · exact ⟨{ slots := listSetAt s.slots req.key.val (s.slots.getD req.key.val 0 + req.delta), pendingFlush := 1 },
             .ok (s.slots.getD req.key.val 0 + req.delta),
             [.slotRead req.key.val, .repAudit, .slotWrite req.key.val (s.slots.getD req.key.val 0 + req.delta)],
             by simp [runningSumRepLayer, hz]⟩
  have hrej : RejectPreservesLaw runningSumRepLayer.contract := by
    intro s req s' e effs _ _ hs; dsimp only [runningSumRepLayer] at hs
    by_cases hz : req.delta = 0
    · simp only [hz, ↓reduceIte] at hs; exact ⟨hs.1, hs.2.2⟩
    · simp only [hz, ↓reduceIte] at hs; cases hs.2.1
  exact ⟨hinv, hacc, htot, hrej, nonVacuous_of_laws hinv htot hacc
    ⟨{ slots := initSlots8, pendingFlush := 0 }, rfl, rfl⟩
    ⟨{ slots := initSlots8, pendingFlush := 0 }, ⟨0, 1⟩, ⟨_, ⟨rfl, rfl⟩, ReachableFrom.refl _⟩, ⟨by decide, by decide⟩, show (1 : Int) ≠ 0 by decide⟩⟩

theorem pos_runningSum_step1_rep_to_alg :
    TotalRefinementJudgment runningSumProfile sumRel12 piSum1 sumEnvRep
      runningSumRepLayer runningSumAlgLayer sumBridge12 := by
  refine ⟨sumRep_wf, ?_⟩
  refine
    { init_sim := fun _ sc ⟨hsl, _⟩ => ⟨{ acc := fun _ => 0, grandTotal := 0 }, ⟨fun _ => rfl, rfl⟩, fun k => by unfold sumRepLookup; rw [hsl]; exact initSlots8_getD k⟩
      dom_preserve := fun _ _ _ _ _ _ _ _ _ _ hd => hd
      accept_preserve := fun _ _ _ _ _ _ _ _ _ _ _ => Iff.rfl
      step_sim := ?_
      env_discipline := fun h => by cases h
      frame_law := ?_
      stutter_law := fun _ => WFStutter.ofRankFn (· < ·) (fun s => s.pendingFlush) Nat.lt_wfRel.wf
        (fun sc sm sc' hr _ _ ⟨hpos, hs'⟩ => by subst hs'; exact Or.inl ⟨hr, by dsimp only; omega⟩)
      stutter_discipline := fun h => by cases h
      cost_law := fun _ _ _ _ _ _ _ _ _ _ _ => by show 10 ≤ 2 + 8; omega
      recovery_law := fun _ =>
        { durable_agree := fun sc sm hr _ hmInv => ⟨by dsimp only [runningSumRepLayer, runningSumAlgLayer]; rw [hmInv]; exact sumFin8_congr hr, rfl⟩
          clean_cut_admissible_c := fun _ _ => rfl
          clean_cut_admissible_a := fun _ _ => rfl
          crash_cut_valid := fun _ d hi hc => by subst hc; exact hi
          recover_sim := fun sc sm dC hr hcInv hmInv hc => by subst hc; exact ⟨sm, rfl, hcInv, hmInv, hr, rfl, rfl, rfl, rfl⟩ } }
  · intro _ _ _ _ sc sm req sc' outC effsC _ hr hcInv _ _ hs
    dsimp only [runningSumRepLayer] at hs
    by_cases hz : req.delta = 0
    · simp only [hz, ↓reduceIte] at hs; obtain ⟨rfl, rfl, rfl⟩ := hs
      refine ⟨sm, ?_, hr⟩
      dsimp only [runningSumAlgLayer]; simp [hz, ObsMap.mapOutcome, ObsMap.projectEffs, EventProj.projectTrace, piSum1]
    · simp only [hz, ↓reduceIte] at hs; obtain ⟨rfl, rfl, rfl⟩ := hs
      have hk : sc.slots.getD req.key.val 0 = sm.acc req.key := hr req.key
      refine ⟨{ acc := updateFin8 sm.acc req.key (sm.acc req.key + req.delta), grandTotal := sm.grandTotal + req.delta }, ?_, fun j => ?_⟩
      · dsimp only [runningSumAlgLayer]
        simp only [hz, ↓reduceIte, ObsMap.mapOutcome, ObsMap.projectEffs, EventProj.projectTrace,
          piSum1, id, List.filterMap_cons, List.filterMap_nil, req.key.isLt, ↓reduceDIte]
        rw [hk]
        simp
      · unfold sumRepLookup updateFin8
        have hlt : req.key.val < sc.slots.length := by rw [hcInv]; exact req.key.isLt
        rw [getD_listSetAt sc.slots req.key.val j.val _ hlt]
        by_cases hjk : j = req.key
        · subst hjk; simp only [↓reduceIte, hk]
        · have hne : j.val ≠ req.key.val := fun hv => hjk (Fin.ext hv)
          simp only [hjk, hne, ↓reduceIte]; exact hr j
  · intro _
    refine ⟨fun sc sm req hr _ _ => funext fun j => by unfold runningSumRepLayer runningSumAlgLayer sumRepFrame sumAlgFrame; dsimp only; by_cases hjk : j = req.key <;> simp [hjk, hr j], ?_⟩
    intro _ _ sc _ req sc' _ _ _ _ hcInv _ _ hs
    dsimp only [runningSumRepLayer] at hs
    funext j; unfold runningSumRepLayer sumRepFrame; dsimp only
    by_cases hz : req.delta = 0
    · simp only [hz, ↓reduceIte] at hs; rw [hs.1]
    · simp only [hz, ↓reduceIte] at hs; rw [hs.1]
      by_cases hjk : j = req.key
      · simp [hjk]
      · have hlt : req.key.val < sc.slots.length := by rw [hcInv]; exact req.key.isLt
        have hne : j.val ≠ req.key.val := fun hv => hjk (Fin.ext hv)
        simp only [hjk, ↓reduceIte, sumRepLookup]
        rw [getD_listSetAt sc.slots req.key.val j.val _ hlt]
        simp only [hne, ↓reduceIte]

theorem pos_runningSum_step2_alg_to_spec :
    TotalRefinementJudgment runningSumProfile sumRel23 piSum2 sumEnvAlg
      runningSumAlgLayer runningSumSpecLayer sumBridge23 := by
  refine ⟨sumAlg_wf, ?_⟩
  refine
    { init_sim := fun _ sm ⟨ha, _⟩ => ⟨{ totals := fun _ => 0 }, fun _ => rfl, ha⟩
      dom_preserve := fun _ _ _ _ _ _ _ _ _ _ hd => hd
      accept_preserve := fun _ _ _ _ _ _ _ _ _ _ _ => Iff.rfl
      step_sim := ?_
      env_discipline := fun h => by cases h
      frame_law := ?_
      stutter_law := fun _ => WFStutter.ofNoSilent (fun _ _ h => h)
      stutter_discipline := fun h => by cases h
      cost_law := fun _ _ _ _ _ _ _ _ _ _ _ => by show 2 ≤ 0 + 2; omega
      recovery_law := fun _ =>
        { durable_agree := fun sm sa hr hmInv _ => ⟨by dsimp only [runningSumAlgLayer, runningSumSpecLayer]; rw [hmInv]; exact sumFin8_congr hr, rfl⟩
          clean_cut_admissible_c := fun _ _ => rfl
          clean_cut_admissible_a := fun _ _ => rfl
          crash_cut_valid := fun _ d hi hc => by subst hc; exact hi
          recover_sim := fun sm sa dM hr hmInv _ hc => by subst hc; exact ⟨sa, rfl, hmInv, trivial, hr, rfl, rfl, rfl, rfl⟩ } }
  · intro _ _ _ _ sm sa req sm' outM effsM _ hr _ _ _ hs
    dsimp only [runningSumAlgLayer] at hs
    by_cases hz : req.delta = 0
    · simp only [hz, ↓reduceIte] at hs; obtain ⟨rfl, rfl, rfl⟩ := hs
      refine ⟨sa, ?_, hr⟩
      dsimp only [runningSumSpecLayer]; simp [hz, ObsMap.mapOutcome, ObsMap.projectEffs, EventProj.projectTrace, piSum2]
    · simp only [hz, ↓reduceIte] at hs; obtain ⟨rfl, rfl, rfl⟩ := hs
      have hk := hr req.key
      refine ⟨{ totals := updateFin8 sa.totals req.key (sa.totals req.key + req.delta) }, ?_, fun j => ?_⟩
      · dsimp only [runningSumSpecLayer]
        simp only [hz, ↓reduceIte, ObsMap.mapOutcome, ObsMap.projectEffs, EventProj.projectTrace,
          piSum2, id, List.filterMap_cons, List.filterMap_nil]
        rw [hk]
        simp
      · unfold updateFin8; by_cases hjk : j = req.key
        · subst hjk; simp only [↓reduceIte, hk]
        · simp only [hjk, ↓reduceIte]; exact hr j
  · intro _
    refine ⟨fun sm sa req hr _ _ => funext fun j => by unfold runningSumAlgLayer runningSumSpecLayer sumAlgFrame sumSpecFrame; dsimp only; by_cases hjk : j = req.key <;> simp [hjk, hr j], ?_⟩
    intro _ _ sm _ req sm' _ _ _ _ _ _ _ hs
    dsimp only [runningSumAlgLayer] at hs
    funext j; unfold runningSumAlgLayer sumAlgFrame; dsimp only
    by_cases hz : req.delta = 0
    · simp only [hz, ↓reduceIte] at hs; rw [hs.1]
    · simp only [hz, ↓reduceIte] at hs; rw [hs.1]
      by_cases hjk : j = req.key
      · simp [hjk]
      · simp [hjk, updateFin8]

/-- Flagship 3-step composed Keyed Running-Sum proof via `TotalRefinementJudgment.compSameProfile`. -/
theorem pos_runningSum_three_step_composed :
    TotalRefinementJudgment runningSumProfile
      (WrelaCore.Refinement.relCompInv runningSumAlgLayer.contract.inv sumRel12 sumRel23)
      (piSum1.comp piSum2)
      sumEnvRep
      runningSumRepLayer runningSumSpecLayer
      (sumBridge12.comp sumBridge23) :=
  TotalRefinementJudgment.compSameProfile
    (fun _ _ _ h => h)
    pos_runningSum_step1_rep_to_alg
    pos_runningSum_step2_alg_to_spec

/-- Partial-discharge residual preservation test: step 1 assumes `(-1000 : Int) ≤ delta`
    and leaves `delta ≤ 1000` as an explicit external residual `A_rem`, proving `comp`
    discharges step 2's full `boundedDeltaPred` while explicitly preserving `A_rem`! -/
def sumEnvLower : EnvAssumption Unit SumRepEvent SumReq where
  name       := "delta_ge_neg1000"
  pred       := fun _ _ req => (-1000 : Int) ≤ req.delta
  admissible := ⟨(), ⟨0, 1⟩, by decide⟩

def sumEnvUpperRem : EnvAssumption Unit SumAlgEvent SumReq where
  name       := "delta_le_pos1000"
  pred       := fun _ _ req => req.delta ≤ 1000
  admissible := ⟨(), ⟨0, 1⟩, by decide⟩

theorem pos_partial_discharge_residual_preserved :
    let hadm : ∃ env req, sumEnvLower.pred env [] req ∧ sumEnvUpperRem.pred env [] req :=
      ⟨(), ⟨0, 1⟩, show (-1000 : Int) ≤ 1 by decide, show (1 : Int) ≤ 1000 by decide⟩
    TotalRefinementJudgment
      (ContractProfile.compose runningSumProfile runningSumProfile false)
      (WrelaCore.Refinement.relCompInv runningSumAlgLayer.contract.inv sumRel12 sumRel23)
      (piSum1.comp piSum2)
      (EnvAssumption.compose sumEnvLower piSum1.effProj sumEnvUpperRem hadm)
      runningSumRepLayer runningSumSpecLayer
      (sumBridge12.comp sumBridge23) := by
  intro hadm
  have hstep1Lower : TotalRefinementJudgment runningSumProfile sumRel12 piSum1 sumEnvLower
      runningSumRepLayer runningSumAlgLayer sumBridge12 := by
    refine ⟨sumRep_wf, ?_⟩
    have hj := pos_runningSum_step1_rep_to_alg.2
    exact
      { init_sim        := hj.init_sim
        dom_preserve    := fun _ _ _ _ _ _ _ _ _ _ hd => hd
        accept_preserve := fun _ _ _ _ _ _ _ _ _ _ _ => Iff.rfl
        step_sim        := fun h1 h2 env hist sc sm req sc' out effs _ hR hcInv hmInv hmDom hstep =>
          hj.step_sim h1 h2 env hist sc sm req sc' out effs hmDom hR hcInv hmInv hmDom hstep
        env_discipline  := fun h => by cases h
        frame_law       := fun hfr =>
          ⟨(hj.frame_law hfr).1,
           fun env hist sc sm req sc' out effs _ hR hcInv hmInv hmDom hstep =>
             (hj.frame_law hfr).2 env hist sc sm req sc' out effs hmDom hR hcInv hmInv hmDom hstep⟩
        stutter_law     := hj.stutter_law
        stutter_discipline := hj.stutter_discipline
        cost_law        := fun hco env hist sc sm req _ hR hcInv hmInv hmDom =>
          hj.cost_law hco env hist sc sm req hmDom hR hcInv hmInv hmDom
        recovery_law    := hj.recovery_law }
  have hdisch : EnvDischarges sumEnvLower piSum1.effProj sumEnvUpperRem sumEnvAlg :=
    fun _ _ _ hlo hhi => ⟨hlo, hhi⟩
  exact TotalRefinementJudgment.comp false (fun h => by cases h) hadm
    hdisch hstep1Lower pos_runningSum_step2_alg_to_spec

/-- Positive test where `EnvDischarges` genuinely depends on projected history
    `piSum1.projectEffs hist` (both history length bound and projected `.accUpdated`
    value invariants derived from concrete `.slotWrite` history plus projected residual). -/
def sumEnvHistRep : EnvAssumption Unit SumRepEvent SumReq where
  name       := "rep_hist_len_and_nonneg_writes"
  pred       := fun _ hist req =>
    (-1000 : Int) ≤ req.delta ∧
    hist.length ≤ 10 ∧
    ∀ idx v, SumRepEvent.slotWrite idx v ∈ hist → 0 ≤ v
  admissible := ⟨(), ⟨0, 1⟩, by decide, by decide, fun _ _ h => by cases h⟩

def sumEnvHistRem : EnvAssumption Unit SumAlgEvent SumReq where
  name       := "alg_hist_upper_bound_residual"
  pred       := fun _ histM req =>
    req.delta ≤ 1000 ∧
    ∀ k v, SumAlgEvent.accUpdated k v ∈ histM → v ≤ 10000
  admissible := ⟨(), ⟨0, 1⟩, by decide, fun _ _ h => by cases h⟩

def sumEnvHistAlg : EnvAssumption Unit SumAlgEvent SumReq where
  name       := "alg_projected_hist_contract"
  pred       := fun _ histM req =>
    boundedDeltaPred req ∧
    histM.length ≤ 10 ∧
    ∀ k v, SumAlgEvent.accUpdated k v ∈ histM → 0 ≤ v ∧ v ≤ 10000
  admissible := ⟨(), ⟨0, 1⟩, ⟨by decide, by decide⟩, by decide, fun _ _ h => by cases h⟩

private theorem piSum1_proj_len_le (hist : List SumRepEvent) :
    (piSum1.effProj.projectTrace hist).length ≤ hist.length := by
  induction hist with
  | nil => exact Nat.le_refl 0
  | cons e rest ih =>
    dsimp only [EventProj.projectTrace, List.filterMap_cons]
    cases piSum1.effProj.project e with
    | none => exact Nat.le_trans ih (Nat.le_succ _)
    | some _ => exact Nat.succ_le_succ ih

private theorem piSum1_proj_accUpdated_mem {hist : List SumRepEvent} {k : Fin 8} {v : Int}
    (hmem : SumAlgEvent.accUpdated k v ∈ piSum1.effProj.projectTrace hist) :
    SumRepEvent.slotWrite k.val v ∈ hist := by
  induction hist with
  | nil => cases hmem
  | cons e rest ih =>
    dsimp only [EventProj.projectTrace, List.filterMap_cons] at hmem
    cases e with
    | slotRead _ => exact List.mem_cons_of_mem _ (ih hmem)
    | repAudit =>
      rcases List.mem_cons.mp hmem with h | h
      · cases h
      · exact List.mem_cons_of_mem _ (ih h)
    | slotWrite idx val =>
      by_cases hlt : idx < 8
      · simp only [piSum1, hlt, ↓reduceDIte, List.mem_cons] at hmem
        rcases hmem with h | h
        · cases h; exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (ih h)
      · simp only [piSum1, hlt, ↓reduceDIte] at hmem
        exact List.mem_cons_of_mem _ (ih hmem)

theorem pos_history_dependent_env_discharge :
    let hadm : ∃ env req, sumEnvHistRep.pred env [] req ∧ sumEnvHistRem.pred env [] req :=
      ⟨(), ⟨0, 1⟩, ⟨by decide, by decide, fun _ _ h => by cases h⟩, ⟨by decide, fun _ _ h => by cases h⟩⟩
    EnvDischarges sumEnvHistRep piSum1.effProj sumEnvHistRem sumEnvHistAlg ∧
    TotalRefinementJudgment
      (ContractProfile.compose runningSumProfile runningSumProfile false)
      (WrelaCore.Refinement.relCompInv runningSumAlgLayer.contract.inv sumRel12 sumRel23)
      (piSum1.comp piSum2)
      (EnvAssumption.compose sumEnvHistRep piSum1.effProj sumEnvHistRem hadm)
      runningSumRepLayer runningSumSpecLayer
      (sumBridge12.comp sumBridge23) := by
  intro hadm
  have hdisch : EnvDischarges sumEnvHistRep piSum1.effProj sumEnvHistRem sumEnvHistAlg := by
    intro _ hist req ⟨hlo, hlen, hnonneg⟩ ⟨hhi, hupper⟩
    refine ⟨⟨hlo, hhi⟩, Nat.le_trans (piSum1_proj_len_le hist) hlen, ?_⟩
    intro k v hmem
    exact ⟨hnonneg k.val v (piSum1_proj_accUpdated_mem hmem), hupper k v hmem⟩
  have hstep1 : TotalRefinementJudgment runningSumProfile sumRel12 piSum1 sumEnvHistRep
      runningSumRepLayer runningSumAlgLayer sumBridge12 := by
    refine ⟨sumRep_wf, ?_⟩
    have hj := pos_runningSum_step1_rep_to_alg.2
    exact
      { init_sim           := hj.init_sim
        dom_preserve       := fun _ _ _ _ _ _ _ _ _ _ hd => hd
        accept_preserve    := fun _ _ _ _ _ _ _ _ _ _ _ => Iff.rfl
        step_sim           := fun h1 h2 env hist sc sm req sc' out effs _ hR hcInv hmInv hmDom hstep =>
          hj.step_sim h1 h2 env hist sc sm req sc' out effs hmDom hR hcInv hmInv hmDom hstep
        env_discipline     := fun h => by cases h
        frame_law          := fun hfr =>
          ⟨(hj.frame_law hfr).1,
           fun env hist sc sm req sc' out effs _ hR hcInv hmInv hmDom hstep =>
             (hj.frame_law hfr).2 env hist sc sm req sc' out effs hmDom hR hcInv hmInv hmDom hstep⟩
        stutter_law        := hj.stutter_law
        stutter_discipline := hj.stutter_discipline
        cost_law           := fun hco env hist sc sm req _ hR hcInv hmInv hmDom =>
          hj.cost_law hco env hist sc sm req hmDom hR hcInv hmInv hmDom
        recovery_law       := hj.recovery_law }
  have hstep2 : TotalRefinementJudgment runningSumProfile sumRel23 piSum2 sumEnvHistAlg
      runningSumAlgLayer runningSumSpecLayer sumBridge23 := by
    refine ⟨sumAlg_wf, ?_⟩
    have hj := pos_runningSum_step2_alg_to_spec.2
    exact
      { init_sim           := hj.init_sim
        dom_preserve       := fun _ _ _ _ _ _ _ _ _ _ hd => hd
        accept_preserve    := fun _ _ _ _ _ _ _ _ _ _ _ => Iff.rfl
        step_sim           := fun h1 h2 env hist sm sa req sm' out effs hA hR hmInv hsInv hsDom hstep =>
          hj.step_sim h1 h2 env hist sm sa req sm' out effs hA.1 hR hmInv hsInv hsDom hstep
        env_discipline     := fun h => by cases h
        frame_law          := fun hfr =>
          ⟨(hj.frame_law hfr).1,
           fun env hist sm sa req sm' out effs hA hR hmInv hsInv hsDom hstep =>
             (hj.frame_law hfr).2 env hist sm sa req sm' out effs hA.1 hR hmInv hsInv hsDom hstep⟩
        stutter_law        := hj.stutter_law
        stutter_discipline := hj.stutter_discipline
        cost_law           := fun hco env hist sm sa req hA hR hmInv hsInv hsDom =>
          hj.cost_law hco env hist sm sa req hA.1 hR hmInv hsInv hsDom
        recovery_law       := hj.recovery_law }
  exact ⟨hdisch, TotalRefinementJudgment.comp false (fun h => by cases h) hadm hdisch hstep1 hstep2⟩

/-- Mixed hidden-work profile composition (`p1.hasHiddenWork = true`, `p2.hasHiddenWork = false`):
    verifies `ContractProfile.compose` preserves `hasHiddenWork = true` and uses
    `h2.stutter_discipline` to compose `WFStutter` across the 3-step Seats chain! -/
theorem pos_mixed_hidden_work_composition :
    let p2NoHidden : ContractProfile := { seatsProfile with hasHiddenWork := false }
    ContractProfile.compose seatsProfile p2NoHidden true = seatsProfile ∧
    TotalRefinementJudgment seatsProfile
      (WrelaCore.Refinement.relCompInv seatsAlgLayer.contract.inv seatsRel12 seatsRel23)
      (piSeats1.comp piSeats2)
      (EnvAssumption.trivial () ())
      seatsRepLayer seatsSpecLayer
      (seatsBridge12.comp seatsBridge23) := by
  intro p2NoHidden
  have hprof : ContractProfile.compose seatsProfile p2NoHidden true = seatsProfile := rfl
  have hstep2NoHidden : TotalRefinementJudgment p2NoHidden seatsRel23 piSeats2
      (EnvAssumption.trivial () ()) seatsAlgLayer seatsSpecLayer seatsBridge23 := by
    refine ⟨seatsAlg_wf, ?_⟩
    have hj := pos_seats_step2_alg_to_spec.2
    exact
      { init_sim           := hj.init_sim
        dom_preserve       := hj.dom_preserve
        accept_preserve    := hj.accept_preserve
        step_sim           := hj.step_sim
        env_discipline     := hj.env_discipline
        frame_law          := hj.frame_law
        stutter_law        := fun h => by cases h
        stutter_discipline := fun _ _ _ _ h => h
        cost_law           := hj.cost_law
        recovery_law       := hj.recovery_law }
  refine ⟨hprof, ?_⟩
  rw [← hprof]
  exact TotalRefinementJudgment.compDischarged (fun _ _ _ _ => trivial)
    pos_seats_step1_rep_to_alg hstep2NoHidden

/-! ============================================================================
    SECTION 4: Concrete Machine-Checked Negative Counterexamples (`¬ RefinementJudgment ...`)
    ============================================================================ -/

def narrowedDomainSumLayer :
    LayerSystem sumCostUnit Nat SumRepState SumReq Int SumErr SumRepEvent (Fin 8 → Int) (List Int) Int Unit :=
  { runningSumRepLayer with contract := { runningSumRepLayer.contract with dom := fun _ req => 0 ≤ req.delta ∧ req.delta ≤ 100 } }

/-- Negative #1: narrowed domain (`delta = 500` excluded) strictly refutes `RefinementJudgment` for EVERY `R`, `b`. -/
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
  have hnotDom : ¬ narrowedDomainSumLayer.contract.dom sc0 req :=
    fun ⟨_, hle⟩ => by dsimp only [req] at hle; omega
  exact RefinementJudgment.refute_narrowed_domain hA hR hcInv trivial hsDom hnotDom hj

def inventedRejectSeatsLayer :
    LayerSystem seatCostUnit Nat SeatRepState Unit (Fin 64) SeatErr SeatRepEvent Nat (BitVec 64 × Nat) Nat Unit :=
  { seatsRepLayer with
    contract := { seatsRepLayer.contract with accept := fun _ _ => False, step := fun s _ s' out effs => s' = s ∧ out = .reject .full ∧ effs = [] } }

/-- Negative #2: invented rejection (violating two-sided acceptance) strictly refutes `RefinementJudgment` for EVERY `R`, `b`. -/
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
  exact RefinementJudgment.refute_invented_rejection
    (env := ()) (hist := []) True.intro hR trivial trivial trivial hsAcc hnotAcc hj

def lostEventSeatsLayer :
    LayerSystem seatCostUnit Nat SeatRepState Unit (Fin 64) SeatErr SeatRepEvent Nat (BitVec 64 × Nat) Nat Unit :=
  { seatsRepLayer with
    contract :=
      { seatsRepLayer.contract with
        step := fun s _ s' out effs =>
          match leastFree (seatRepLookup s) with
          | some k => s' = { mask := setSeatBit s.mask k, epoch := s.epoch, dirtyScrub := 0, scanHint := k.val } ∧ out = .ok k ∧ effs = [.scanStep]
          | none   => s' = s ∧ out = .reject .full ∧ effs = [] } }

/-- Negative #3: lost visible event (dropping `.bitSet k` / `.reserved k`) strictly refutes `RefinementJudgment` for EVERY `R`, `b`. -/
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
      leastFree_congr (fun k hk => by simp only [seatSpecLookup, hk, ↓reduceDIte]; exact hinitA.1 ⟨k, hk⟩)
    rw [hcongr]
    rfl
  have hstep : lostEventSeatsLayer.contract.step sc0 () sc1 (.ok k0) [.scanStep] := by
    dsimp only [lostEventSeatsLayer, seatsRepLayer]; rw [hlfC]; exact ⟨rfl, rfl, rfl⟩
  have hnoMatch : ∀ sa', ¬ seatsSpecLayer.contract.step sa0 () sa'
      ((piSeats1.comp piSeats2).mapOutcome (.ok k0))
      ((piSeats1.comp piSeats2).projectEffs [.scanStep]) := by
    intro sa' hspec
    dsimp only [seatsSpecLayer] at hspec; rw [hlfA] at hspec
    have heff := hspec.2.2
    simp [ObsMap.projectEffs, ObsMap.comp, EventProj.projectTrace, EventProj.comp, piSeats1, piSeats2] at heff
  exact RefinementJudgment.refute_lost_visible_event
    (env := ()) (hist := [])
    True.intro hR trivial trivial trivial hstep hnoMatch hj

def nonTerminatingStutterSeatsLayer :
    LayerSystem seatCostUnit Nat SeatRepState Unit (Fin 64) SeatErr SeatRepEvent Nat (BitVec 64 × Nat) Nat Unit :=
  { seatsRepLayer with silent := fun sc sc' => sc' = sc, silent_inv := fun _ _ _ _ => trivial }

/-- Negative #4: hidden nontermination / infinite internal stutter strictly refutes `RefinementJudgment`
    for EVERY `ContractProfile` (`hasHiddenWork = true` AND `false`), `R`, `π`, `A`, and `b`. -/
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

/-- Negative #5: raw cross-ISA cost bridging (`rv64_4axis` vs `wasm_5axis`) is uninhabited. -/
theorem neg_cross_isa_cost_unit :
    ¬ Nonempty (CostBridge (CostAlgebra.nat ⟨"rv64_4axis"⟩) (CostAlgebra.nat ⟨"wasm_5axis"⟩)) := by
  rintro ⟨b⟩; exact CostBridge.cross_unit_impossible (by decide) b

/-- Negative #5b: zero-collapse cheat (`translate := fun _ => 0`) cannot instantiate `CostBridge`. -/
theorem neg_cost_bridge_zero_collapse (u : CostUnit) :
    ¬ ∃ b : CostBridge (CostAlgebra.nat u) (CostAlgebra.nat u), b.translate = fun _ => 0 := by
  rintro ⟨b, htr⟩
  have hle : (CostAlgebra.nat u).le (b.translate 1) (b.translate 0) := by rw [htr]; exact Nat.le_refl 0
  have hbad : (1 : Nat) ≤ 0 := b.trans_reflect 1 0 hle
  omega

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

/-- Negative #5c: multi-axis dropping (`translate := Prod.fst` on `Nat × Nat`) cannot instantiate `CostBridge`. -/
theorem neg_cost_bridge_axis_drop (u : CostUnit) :
    ¬ ∃ b : CostBridge (costAlg2Axis u) (CostAlgebra.nat u), b.translate = Prod.fst := by
  rintro ⟨b, htr⟩
  have hle : (CostAlgebra.nat u).le (b.translate (0, 1)) (b.translate (0, 0)) := by rw [htr]; exact Nat.le_refl 0
  have hbad : (1 : Nat) ≤ 0 := (b.trans_reflect (0, 1) (0, 0) hle).2
  omega

/-- Negative #6: contract-derived `deriveLawSet` cannot be weakened by dropping core or
    profile-mandated laws, nor can an unauthorized environment assumption be smuggled. -/
theorem neg_producer_cannot_weaken_lawset :
    (¬ LawSet.le (deriveLawSet seatsProfile) { deriveLawSet seatsProfile with requireTwoSidedAcc := false }) ∧
    (¬ LawSet.le (deriveLawSet seatsProfile) { deriveLawSet seatsProfile with requireFraming := false }) ∧
    (¬ LawSet.le (deriveLawSet seatsProfile) { deriveLawSet seatsProfile with requireWFStutter := false }) ∧
    (¬ LawSet.le (deriveLawSet seatsProfile) { deriveLawSet seatsProfile with requireCostBound := false }) ∧
    (¬ LawSet.le (deriveLawSet seatsProfile) { deriveLawSet seatsProfile with requireCrashRecovery := false }) :=
  ⟨deriveLawSet_cannot_weaken_core seatsProfile _ (Or.inr (Or.inr (Or.inl rfl))),
   deriveLawSet_cannot_weaken_profile seatsProfile _ (Or.inl ⟨rfl, rfl⟩),
   deriveLawSet_cannot_weaken_profile seatsProfile _ (Or.inr (Or.inl ⟨rfl, rfl⟩)),
   deriveLawSet_cannot_weaken_profile seatsProfile _ (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))),
   deriveLawSet_cannot_weaken_profile seatsProfile _ (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))⟩

theorem neg_smuggled_env_assumption :
    let badEnv : EnvAssumption Unit SeatRepEvent Unit :=
      { name := "smuggled_empty_hist_only", pred := fun _ h _ => h = [], admissible := ⟨(), (), rfl⟩ }
    ¬ RefinementJudgment seatsProfile seatsRelDirect (piSeats1.comp piSeats2) badEnv
        seatsRepLayer seatsSpecLayer
        (CostBridge.ofSameAlg (CostAlgebra.nat seatCostUnit) 64) := by
  intro badEnv
  exact RefinementJudgment.refute_smuggled_assumption
    (env := ()) (hist := [SeatRepEvent.scanStep]) (i := ()) rfl (by decide)

/-! ============================================================================
    SECTION 5: Aggregate Sanity Check for Single-Query Axiom Closure
    ============================================================================ -/

theorem au_r1_sanity_check :
    -- 1. Functional identity law
    RefinementJudgment {} Eq (ObsMap.id (Fin 64) SeatErr SeatVisEvent)
      (EnvAssumption.trivial () ())
      (LayerSystem.ofContract seatsSpecLayer.contract)
      (LayerSystem.ofContract seatsSpecLayer.contract)
      (CostBridge.id CostAlgebra.unitTrivial) ∧
    -- 2. G4 correspondence on live Seats contract (`Refines`, `TotalRefines`, `CrashRecoveryRefines`)
    (RefinementJudgment {} Eq (ObsMap.id (Fin 64) SeatErr SeatVisEvent)
      (EnvAssumption.trivial () ())
      (LayerSystem.ofContract seatsSpecLayer.contract)
      (LayerSystem.ofContract seatsSpecLayer.contract)
      (CostBridge.id CostAlgebra.unitTrivial) ↔
     Refines Eq seatsSpecLayer.contract seatsSpecLayer.contract) ∧
    (TotalRefinementJudgment {} Eq (ObsMap.id (Fin 64) SeatErr SeatVisEvent)
      (EnvAssumption.trivial () ())
      (LayerSystem.ofContract seatsSpecLayer.contract)
      (LayerSystem.ofContract seatsSpecLayer.contract)
      (CostBridge.id CostAlgebra.unitTrivial) ↔
     TotalRefines Eq seatsSpecLayer.contract seatsSpecLayer.contract) ∧
    (RefinementJudgment { hasDurability := true } Eq (ObsMap.id (Fin 64) SeatErr SeatVisEvent)
      (EnvAssumption.trivial () ())
      (layerOfDurable seatsSpecLayer.contract
        { durableOf := id, ackOf := fun s => s.epoch, outboxOf := fun _ => (),
          crashCut := fun s d => d = s, recover := id })
      (layerOfDurable seatsSpecLayer.contract
        { durableOf := id, ackOf := fun s => s.epoch, outboxOf := fun _ => (),
          crashCut := fun s d => d = s, recover := id })
      (CostBridge.id CostAlgebra.unitTrivial) ↔
     CrashRecoveryRefines Eq seatsSpecLayer.contract seatsSpecLayer.contract
        { durableOf := id, ackOf := fun s => s.epoch, outboxOf := fun _ => (),
          crashCut := fun s d => d = s, recover := id }
        { durableOf := id, ackOf := fun s => s.epoch, outboxOf := fun _ => (),
          crashCut := fun s d => d = s, recover := id }) ∧
    -- 3. Three-step composed Seats proof
    TotalRefinementJudgment seatsProfile
      (WrelaCore.Refinement.relCompInv seatsAlgLayer.contract.inv seatsRel12 seatsRel23)
      (piSeats1.comp piSeats2)
      (EnvAssumption.trivial () ())
      seatsRepLayer seatsSpecLayer
      (seatsBridge12.comp seatsBridge23) ∧
    -- 4. Three-step composed Keyed Running-Sum proof (full discharge & partial-discharge residual)
    TotalRefinementJudgment runningSumProfile
      (WrelaCore.Refinement.relCompInv runningSumAlgLayer.contract.inv sumRel12 sumRel23)
      (piSum1.comp piSum2)
      sumEnvRep
      runningSumRepLayer runningSumSpecLayer
      (sumBridge12.comp sumBridge23) ∧
    (let hadm : ∃ env req, sumEnvLower.pred env [] req ∧ sumEnvUpperRem.pred env [] req :=
       ⟨(), ⟨0, 1⟩, show (-1000 : Int) ≤ 1 by decide, show (1 : Int) ≤ 1000 by decide⟩
     TotalRefinementJudgment
       (ContractProfile.compose runningSumProfile runningSumProfile false)
       (WrelaCore.Refinement.relCompInv runningSumAlgLayer.contract.inv sumRel12 sumRel23)
       (piSum1.comp piSum2)
       (EnvAssumption.compose sumEnvLower piSum1.effProj sumEnvUpperRem hadm)
       runningSumRepLayer runningSumSpecLayer
       (sumBridge12.comp sumBridge23)) ∧
    -- 4b. History-dependent `EnvDischarges` & mixed `hasHiddenWork` composition
    (let hadm : ∃ env req, sumEnvHistRep.pred env [] req ∧ sumEnvHistRem.pred env [] req :=
       ⟨(), ⟨0, 1⟩, ⟨by decide, by decide, fun _ _ h => by cases h⟩, ⟨by decide, fun _ _ h => by cases h⟩⟩
     EnvDischarges sumEnvHistRep piSum1.effProj sumEnvHistRem sumEnvHistAlg ∧
     TotalRefinementJudgment
       (ContractProfile.compose runningSumProfile runningSumProfile false)
       (WrelaCore.Refinement.relCompInv runningSumAlgLayer.contract.inv sumRel12 sumRel23)
       (piSum1.comp piSum2)
       (EnvAssumption.compose sumEnvHistRep piSum1.effProj sumEnvHistRem hadm)
       runningSumRepLayer runningSumSpecLayer
       (sumBridge12.comp sumBridge23)) ∧
    (let p2NoHidden : ContractProfile := { seatsProfile with hasHiddenWork := false }
     ContractProfile.compose seatsProfile p2NoHidden true = seatsProfile ∧
     TotalRefinementJudgment seatsProfile
       (WrelaCore.Refinement.relCompInv seatsAlgLayer.contract.inv seatsRel12 seatsRel23)
       (piSeats1.comp piSeats2)
       (EnvAssumption.trivial () ())
       seatsRepLayer seatsSpecLayer
       (seatsBridge12.comp seatsBridge23)) ∧
    -- 5. All 4 mandatory (quantified `∀ R` / `∀ profile`) + cost-bridge & lawset counterexamples
    (∀ R b, ¬ RefinementJudgment runningSumProfile R (piSum1.comp piSum2) sumEnvRep
        narrowedDomainSumLayer runningSumSpecLayer b) ∧
    (∀ R b, ¬ RefinementJudgment seatsProfile R (piSeats1.comp piSeats2)
        (EnvAssumption.trivial () ())
        inventedRejectSeatsLayer seatsSpecLayer b) ∧
    (∀ R b, ¬ RefinementJudgment seatsProfile R (piSeats1.comp piSeats2)
        (EnvAssumption.trivial () ())
        lostEventSeatsLayer seatsSpecLayer b) ∧
    (∀ profile R π (A : EnvAssumption Unit SeatRepEvent Unit) b, ¬ RefinementJudgment profile R π A
        nonTerminatingStutterSeatsLayer seatsSpecLayer b) ∧
    (¬ Nonempty (CostBridge (CostAlgebra.nat ⟨"rv64_4axis"⟩) (CostAlgebra.nat ⟨"wasm_5axis"⟩))) ∧
    (¬ ∃ b : CostBridge (CostAlgebra.nat seatCostUnit) (CostAlgebra.nat seatCostUnit), b.translate = fun _ => 0) ∧
    (¬ ∃ b : CostBridge (costAlg2Axis seatCostUnit) (CostAlgebra.nat seatCostUnit), b.translate = Prod.fst) ∧
    ((¬ LawSet.le (deriveLawSet seatsProfile) { deriveLawSet seatsProfile with requireTwoSidedAcc := false }) ∧
     (¬ LawSet.le (deriveLawSet seatsProfile) { deriveLawSet seatsProfile with requireFraming := false }) ∧
     (¬ LawSet.le (deriveLawSet seatsProfile) { deriveLawSet seatsProfile with requireWFStutter := false }) ∧
     (¬ LawSet.le (deriveLawSet seatsProfile) { deriveLawSet seatsProfile with requireCostBound := false }) ∧
     (¬ LawSet.le (deriveLawSet seatsProfile) { deriveLawSet seatsProfile with requireCrashRecovery := false })) ∧
    (let badEnv : EnvAssumption Unit SeatRepEvent Unit :=
       { name := "smuggled_empty_hist_only", pred := fun _ h _ => h = [], admissible := ⟨(), (), rfl⟩ }
     ¬ RefinementJudgment seatsProfile seatsRelDirect (piSeats1.comp piSeats2) badEnv
        seatsRepLayer seatsSpecLayer
        (CostBridge.ofSameAlg (CostAlgebra.nat seatCostUnit) 64)) :=
  ⟨ RefinementJudgment.refl_functional () () seatsSpecLayer.contract
  , g4_refines_iff_refinementJudgment () Eq seatsSpecLayer.contract seatsSpecLayer.contract
  , g4_totalRefines_iff_totalRefinementJudgment () Eq seatsSpecLayer.contract seatsSpecLayer.contract
  , g4_crashRecoveryRefines_iff_refinementJudgment () Eq seatsSpecLayer.contract seatsSpecLayer.contract
      { durableOf := id, ackOf := fun s => s.epoch, outboxOf := fun _ => (),
        crashCut := fun s d => d = s, recover := id }
      { durableOf := id, ackOf := fun s => s.epoch, outboxOf := fun _ => (),
        crashCut := fun s d => d = s, recover := id }
  , pos_seats_three_step_composed
  , pos_runningSum_three_step_composed
  , pos_partial_discharge_residual_preserved
  , pos_history_dependent_env_discharge
  , pos_mixed_hidden_work_composition
  , neg_narrowed_domain
  , neg_invented_rejection
  , neg_lost_visible_event
  , neg_hidden_nontermination
  , neg_cross_isa_cost_unit
  , neg_cost_bridge_zero_collapse seatCostUnit
  , neg_cost_bridge_axis_drop seatCostUnit
  , neg_producer_cannot_weaken_lawset
  , neg_smuggled_env_assumption
  ⟩

end WrelaCI.AuRefinementTests
