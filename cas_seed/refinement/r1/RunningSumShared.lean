/-
  AU-R1 Shared Keyed Running-Sum Specification & Layers (Tier 3 / cas_seed/refinement/r1).

  Defines the exact three layers of the Keyed Running-Sum refinement chain:
    Layer 1 (Representation): Bounded 8-slot flat `List Int` (`slots.length = 8`) with
                              internal slot-read/write events and bounded hidden flush
                              work (`pendingFlush : Nat`, `WFStutter`).
    Layer 2 (Algorithm):      Keyed accumulator (`acc : Fin 8 → Int`) maintaining a
                              cached conservation total (`grandTotal = sumFin8 acc`)
                              and internal audit event.
    Layer 3 (Contract):       Declarative keyed running-sum contract (`totals : Fin 8 → Int`)
                              with environment-assumed bounded deltas (`-1000 ≤ delta ≤ 1000`),
                              two-sided acceptance (`delta ≠ 0`), input-parameterized
                              closed framing on all untouched keys `j ≠ req.key`, exact
                              conservation-with-delta (`sumFin8 s' = sumFin8 s + delta` on
                              `.ok`, unchanged on `.reject`), and visible `.updated k val`.

  Imports ONLY `WrelaCore.Refinement.Basic` (100% target-neutral, zero RV64 path).
-/
import WrelaCore.Refinement.Basic

namespace AuR1.RunningSum

open WrelaCore.Core.RelationalContract
open WrelaCore.Refinement

/-! ============================================================================
    1. Shared Keyed Running-Sum Types, Bounded Array & `Fin 8` Helpers
    ============================================================================ -/

structure SumReq where
  key   : Fin 8
  delta : Int
  deriving DecidableEq, Repr

inductive SumErr where
  | zeroDelta
  deriving DecidableEq, BEq, Repr

/-- Visible contract-level event emitted on every accepted keyed sum update. -/
inductive SumVisEvent where
  | updated (key : Fin 8) (newTotal : Int)
  deriving DecidableEq, BEq, Repr

/-- Algorithm-level events (includes hidden audit event projected away by `π2`). -/
inductive SumAlgEvent where
  | accAudit
  | accUpdated (key : Fin 8) (newTotal : Int)
  deriving DecidableEq, BEq, Repr

/-- Representation-level events (includes hidden slot-read event projected away by `π1`). -/
inductive SumRepEvent where
  | slotRead (idx : Nat)
  | repAudit
  | slotWrite (idx : Nat) (newTotal : Int)
  deriving DecidableEq, BEq, Repr

/-- Nominal cost unit shared by all three layers of the Keyed Running-Sum chain. -/
def sumCostUnit : CostUnit := ⟨"sum_ops"⟩

/-- Complete contract profile for Keyed Running-Sum: ALL FIVE extended laws enabled! -/
def runningSumProfile : ContractProfile where
  hasFraming       := true
  hasHiddenWork    := true
  hasCostBound     := true
  hasEnvAssumption := true
  hasDurability    := true

/-- Exact mathematical sum across all 8 keys (never modular wraparound). -/
def sumFin8 (f : Fin 8 → Int) : Int :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7

/-- Pointwise key update for `Fin 8 → Int`. -/
def updateFin8 (f : Fin 8 → Int) (k : Fin 8) (v : Int) (j : Fin 8) : Int :=
  if j = k then v else f j

private theorem fin8_elim {P : Fin 8 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) :
    ∀ k : Fin 8, P k := by
  intro ⟨v, hv⟩
  match v with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3
  | 4 => exact h4
  | 5 => exact h5
  | 6 => exact h6
  | 7 => exact h7
  | _ + 8 => omega

theorem sumFin8_update (f : Fin 8 → Int) (k : Fin 8) (d : Int) :
    sumFin8 (updateFin8 f k (f k + d)) = sumFin8 f + d := by
  revert k
  refine fin8_elim ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (simp [sumFin8, updateFin8]; omega)

theorem sumFin8_congr {f1 f2 : Fin 8 → Int} (h : ∀ k : Fin 8, f1 k = f2 k) :
    sumFin8 f1 = sumFin8 f2 := by
  unfold sumFin8
  rw [h 0, h 1, h 2, h 3, h 4, h 5, h 6, h 7]

/-- Functional update on a flat `List Int` at index `idx`. -/
def listSetAt : List Int → Nat → Int → List Int
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, n + 1, v => x :: listSetAt xs n v

theorem length_listSetAt (xs : List Int) (idx : Nat) (v : Int) :
    (listSetAt xs idx v).length = xs.length := by
  induction xs generalizing idx with
  | nil => rfl
  | cons x rest ih =>
    cases idx with
    | zero => rfl
    | succ n => simp [listSetAt, ih]

theorem getD_listSetAt (xs : List Int) (idx j : Nat) (v : Int) (hlt : idx < xs.length) :
    (listSetAt xs idx v).getD j 0 = if j = idx then v else xs.getD j 0 := by
  induction xs generalizing idx j with
  | nil => simp at hlt
  | cons x rest ih =>
    cases idx with
    | zero =>
      cases j with
      | zero => rfl
      | succ m => rfl
    | succ n =>
      cases j with
      | zero => rfl
      | succ m =>
        have hlt' : n < rest.length := by simp at hlt; omega
        have hrec := ih n m hlt'
        simp only [listSetAt, List.getD_cons_succ, hrec]
        by_cases hmn : m = n
        · subst hmn; simp
        · simp [hmn]

def initSlots8 : List Int := [0, 0, 0, 0, 0, 0, 0, 0]

theorem initSlots8_getD (k : Fin 8) : initSlots8.getD k.val 0 = 0 := by
  revert k
  refine fin8_elim rfl rfl rfl rfl rfl rfl rfl rfl

/-- Bounded-delta environment assumption (shared semantic predicate across all layers). -/
def boundedDeltaPred (req : SumReq) : Prop :=
  (-1000 : Int) ≤ req.delta ∧ req.delta ≤ 1000

def sumEnvRep : EnvAssumption Unit SumRepEvent SumReq where
  name       := "bounded_delta_rep"
  pred       := fun _ _ req => boundedDeltaPred req
  admissible := ⟨(), ⟨0, 1⟩, by decide, by decide⟩

def sumEnvAlg : EnvAssumption Unit SumAlgEvent SumReq where
  name       := "bounded_delta_alg"
  pred       := fun _ _ req => boundedDeltaPred req
  admissible := ⟨(), ⟨0, 1⟩, by decide, by decide⟩

/-! ============================================================================
    2. Layer 3 (Contract): Declarative Keyed Running-Sum Contract
    ============================================================================ -/

structure SumSpecState where
  totals : Fin 8 → Int

/-- Input-parameterized closed frame projection: all untouched keys `j ≠ req.key`. -/
def sumSpecUntouchedFrame (req : SumReq) (s : SumSpecState) (j : Fin 8) : Int :=
  if j = req.key then 0 else s.totals j

def sumSpecContract : TransitionContract SumSpecState SumReq Int SumErr SumVisEvent where
  init   := fun s => ∀ k : Fin 8, s.totals k = 0
  dom    := fun _ req => boundedDeltaPred req
  accept := fun _ req => req.delta ≠ 0
  step   := fun s req s' out effs =>
    if req.delta = 0 then
      s' = s ∧ out = .reject .zeroDelta ∧ effs = []
    else
      let newVal := s.totals req.key + req.delta
      s' = { totals := updateFin8 s.totals req.key newVal } ∧
      out = .ok newVal ∧
      effs = [.updated req.key newVal]
  inv    := fun _ => True

def runningSumSpecLayer :
    LayerSystem sumCostUnit Nat SumSpecState SumReq Int SumErr SumVisEvent
      (Fin 8 → Int) SumSpecState Int Unit where
  contract   := sumSpecContract
  silent     := fun _ _ => False
  silent_inv := fun _ _ _ h => False.elim h
  frameOf    := sumSpecUntouchedFrame
  costAlg    := CostAlgebra.nat sumCostUnit
  costOf     := fun _ _ => 0
  durable    :=
    { durableOf := fun s => s
      ackOf     := fun s => sumFin8 s.totals
      outboxOf  := fun _ => ()
      crashCut  := fun s d => d = s
      recover   := fun d => d }

theorem sumSpec_inputFrameClosed : InputFrameClosed sumSpecContract sumSpecUntouchedFrame := by
  intro s req s' out effs _ _ hstep
  dsimp only [sumSpecContract] at hstep
  funext j
  unfold sumSpecUntouchedFrame
  by_cases hzero : req.delta = 0
  · simp only [hzero, ↓reduceIte] at hstep
    rw [hstep.1]
  · simp only [hzero, ↓reduceIte] at hstep
    rw [hstep.1]
    by_cases hjk : j = req.key
    · simp [hjk]
    · simp [hjk, updateFin8]

theorem sumSpec_conservesWithDelta :
    ConservesWithDelta (fun s => sumFin8 s.totals)
      (fun _ req out => if out.isOk then req.delta else 0)
      sumSpecContract := by
  intro s req s' out effs _ _ hstep
  dsimp only [sumSpecContract] at hstep
  by_cases hzero : req.delta = 0
  · simp only [hzero, ↓reduceIte] at hstep
    obtain ⟨rfl, rfl, _⟩ := hstep
    simp
  · simp only [hzero, ↓reduceIte] at hstep
    obtain ⟨rfl, rfl, _⟩ := hstep
    simp only [Outcome.isOk_ok, ↓reduceIte]
    exact sumFin8_update s.totals req.key req.delta

/-! ============================================================================
    3. Layer 2 (Algorithm): Keyed Accumulator with Cached Conservation Total
    ============================================================================ -/

structure SumAlgState where
  acc        : Fin 8 → Int
  grandTotal : Int

def sumAlgUntouchedFrame (req : SumReq) (s : SumAlgState) (j : Fin 8) : Int :=
  if j = req.key then 0 else s.acc j

def sumAlgContract : TransitionContract SumAlgState SumReq Int SumErr SumAlgEvent where
  init   := fun s => (∀ k : Fin 8, s.acc k = 0) ∧ s.grandTotal = 0
  dom    := fun _ req => boundedDeltaPred req
  accept := fun _ req => req.delta ≠ 0
  step   := fun s req s' out effs =>
    if req.delta = 0 then
      s' = s ∧ out = .reject .zeroDelta ∧ effs = []
    else
      let newVal := s.acc req.key + req.delta
      s' = { acc := updateFin8 s.acc req.key newVal, grandTotal := s.grandTotal + req.delta } ∧
      out = .ok newVal ∧
      effs = [.accAudit, .accUpdated req.key newVal]
  inv    := fun s => s.grandTotal = sumFin8 s.acc

def runningSumAlgLayer :
    LayerSystem sumCostUnit Nat SumAlgState SumReq Int SumErr SumAlgEvent
      (Fin 8 → Int) SumAlgState Int Unit where
  contract   := sumAlgContract
  silent     := fun _ _ => False
  silent_inv := fun _ _ _ h => False.elim h
  frameOf    := sumAlgUntouchedFrame
  costAlg    := CostAlgebra.nat sumCostUnit
  costOf     := fun _ _ => 2
  durable    :=
    { durableOf := fun s => s
      ackOf     := fun s => s.grandTotal
      outboxOf  := fun _ => ()
      crashCut  := fun s d => d = s
      recover   := fun d => d }

/-! ============================================================================
    4. Layer 1 (Representation): Bounded 8-Slot Flat List with Hidden Flush Work
    ============================================================================ -/

structure SumRepState where
  slots        : List Int
  pendingFlush : Nat
  deriving DecidableEq, Repr

def sumRepLookup (s : SumRepState) (k : Fin 8) : Int :=
  s.slots.getD k.val 0

def sumRepUntouchedFrame (req : SumReq) (s : SumRepState) (j : Fin 8) : Int :=
  if j = req.key then 0 else sumRepLookup s j

def sumRepContract : TransitionContract SumRepState SumReq Int SumErr SumRepEvent where
  init   := fun s => s.slots = initSlots8 ∧ s.pendingFlush = 0
  dom    := fun _ req => boundedDeltaPred req
  accept := fun _ req => req.delta ≠ 0
  step   := fun s req s' out effs =>
    if req.delta = 0 then
      s' = s ∧ out = .reject .zeroDelta ∧ effs = []
    else
      let newVal := s.slots.getD req.key.val 0 + req.delta
      s' = { slots := listSetAt s.slots req.key.val newVal, pendingFlush := 1 } ∧
      out = .ok newVal ∧
      effs = [.slotRead req.key.val, .repAudit, .slotWrite req.key.val newVal]
  inv    := fun s => s.slots.length = 8

/-- Hidden flush step: decrements `pendingFlush` toward 0 while leaving `slots` intact. -/
def sumRepSilent (s s' : SumRepState) : Prop :=
  0 < s.pendingFlush ∧ s' = { s with pendingFlush := s.pendingFlush - 1 }

def runningSumRepLayer :
    LayerSystem sumCostUnit Nat SumRepState SumReq Int SumErr SumRepEvent
      (Fin 8 → Int) (List Int) Int Unit where
  contract   := sumRepContract
  silent     := sumRepSilent
  silent_inv := fun s s' hlen ⟨_, hs'⟩ => by subst hs'; exact hlen
  frameOf    := sumRepUntouchedFrame
  costAlg    := CostAlgebra.nat sumCostUnit
  costOf     := fun _ _ => 10
  durable    :=
    { durableOf := fun s => s.slots
      ackOf     := fun s => sumFin8 (sumRepLookup s)
      outboxOf  := fun _ => ()
      crashCut  := fun s d => d = s.slots
      recover   := fun d => { slots := d, pendingFlush := 0 } }

/-- Direct visible-event variant of the bounded array representation for apples-to-apples
    comparison against legacy G4 single-step `Refines`/`StutterRefines`/`CrashRecoveryRefines`. -/
def sumRepDirectVisContract : TransitionContract SumRepState SumReq Int SumErr SumVisEvent where
  init   := sumRepContract.init
  dom    := sumRepContract.dom
  accept := sumRepContract.accept
  step   := fun s req s' out effs =>
    if req.delta = 0 then
      s' = s ∧ out = .reject .zeroDelta ∧ effs = []
    else
      let newVal := s.slots.getD req.key.val 0 + req.delta
      s' = { slots := listSetAt s.slots req.key.val newVal, pendingFlush := 1 } ∧
      out = .ok newVal ∧
      effs = [.updated req.key newVal]
  inv    := fun s => s.slots.length = 8

/-! ============================================================================
    5. Abstraction Relations, Observation Projections `π`, & Well-Formedness
    ============================================================================ -/

def sumRel12 (sc : SumRepState) (sm : SumAlgState) : Prop :=
  ∀ k : Fin 8, sumRepLookup sc k = sm.acc k

def sumRel23 (sm : SumAlgState) (sa : SumSpecState) : Prop :=
  ∀ k : Fin 8, sm.acc k = sa.totals k

def sumRelDirect (sc : SumRepState) (sa : SumSpecState) : Prop :=
  ∀ k : Fin 8, sumRepLookup sc k = sa.totals k

/-- Step 1 observation map `π1`: hides `slotRead`, maps `repAudit ↦ accAudit` and
    valid in-range `slotWrite idx val ↦ accUpdated ⟨idx, h⟩ val`. -/
def piSum1 : ObsMap Int SumErr SumRepEvent Int SumErr SumAlgEvent where
  mapOk   := id
  mapErr  := id
  effProj := ⟨fun
    | .slotRead _ => none
    | .repAudit => some .accAudit
    | .slotWrite idx val => if h : idx < 8 then some (.accUpdated ⟨idx, h⟩ val) else none⟩

/-- Step 2 observation map `π2`: hides `accAudit`, maps `accUpdated k val ↦ updated k val`. -/
def piSum2 : ObsMap Int SumErr SumAlgEvent Int SumErr SumVisEvent where
  mapOk   := id
  mapErr  := id
  effProj := ⟨fun
    | .accAudit => none
    | .accUpdated k val => some (.updated k val)⟩

theorem sumAlg_invPreserved : InvPreserved sumAlgContract := by
  constructor
  · intro s ⟨hacc, hgt⟩
    dsimp only [sumAlgContract]
    rw [hgt, sumFin8_congr hacc]
    rfl
  · intro s req s' out effs hinv _ hstep
    dsimp only [sumAlgContract] at hstep hinv ⊢
    by_cases hzero : req.delta = 0
    · simp only [hzero, ↓reduceIte] at hstep
      rw [hstep.1]; exact hinv
    · simp only [hzero, ↓reduceIte] at hstep
      obtain ⟨rfl, _, _⟩ := hstep
      rw [hinv, sumFin8_update]

theorem sumAlg_wellFormed : WellFormedContract sumAlgContract := by
  have hinv := sumAlg_invPreserved
  have hacc : AcceptIffLaw sumAlgContract := by
    intro s req s' out effs _ _ hstep
    dsimp only [sumAlgContract] at hstep
    by_cases hzero : req.delta = 0
    · simp only [hzero, ↓reduceIte] at hstep
      rw [hstep.2.1]
      exact ⟨fun h => (by cases h), fun hne => absurd hzero hne⟩
    · simp only [hzero, ↓reduceIte] at hstep
      rw [hstep.2.1]
      exact ⟨fun _ => hzero, fun _ => rfl⟩
  have htot : TotalOnDomain sumAlgContract := by
    intro s req _ _
    by_cases hzero : req.delta = 0
    · exact ⟨s, .reject .zeroDelta, [], by simp [sumAlgContract, hzero]⟩
    · exact ⟨{ acc := updateFin8 s.acc req.key (s.acc req.key + req.delta)
             , grandTotal := s.grandTotal + req.delta },
             .ok (s.acc req.key + req.delta),
             [.accAudit, .accUpdated req.key (s.acc req.key + req.delta)],
             by simp [sumAlgContract, hzero]⟩
  have hrej : RejectPreservesLaw sumAlgContract := by
    intro s req s' e effs _ _ hstep
    dsimp only [sumAlgContract] at hstep
    by_cases hzero : req.delta = 0
    · simp only [hzero, ↓reduceIte] at hstep
      exact ⟨hstep.1, hstep.2.2⟩
    · simp only [hzero, ↓reduceIte] at hstep
      cases hstep.2.1
  have hinit : ∃ s0, sumAlgContract.init s0 :=
    ⟨{ acc := fun _ => 0, grandTotal := 0 }, fun _ => rfl, rfl⟩
  have hok : ∃ s req, Reachable sumAlgContract s ∧ sumAlgContract.dom s req ∧ sumAlgContract.accept s req :=
    ⟨{ acc := fun _ => 0, grandTotal := 0 }, ⟨0, 1⟩,
      ⟨{ acc := fun _ => 0, grandTotal := 0 }, ⟨fun _ => rfl, rfl⟩, ReachableFrom.refl _⟩,
      ⟨by decide, by decide⟩, show (1 : Int) ≠ 0 by decide⟩
  exact ⟨hinv, hacc, htot, hrej, nonVacuous_of_laws hinv htot hacc hinit hok⟩

theorem sumRep_invPreserved : InvPreserved sumRepContract := by
  constructor
  · intro s ⟨hsl, _⟩
    dsimp only [sumRepContract]
    rw [hsl]; rfl
  · intro s req s' out effs hlen _ hstep
    dsimp only [sumRepContract] at hstep hlen ⊢
    by_cases hzero : req.delta = 0
    · simp only [hzero, ↓reduceIte] at hstep
      rw [hstep.1]; exact hlen
    · simp only [hzero, ↓reduceIte] at hstep
      rw [hstep.1]
      exact (length_listSetAt s.slots req.key.val _).trans hlen

theorem sumRep_wellFormed : WellFormedContract sumRepContract := by
  have hinv := sumRep_invPreserved
  have hacc : AcceptIffLaw sumRepContract := by
    intro s req s' out effs _ _ hstep
    dsimp only [sumRepContract] at hstep
    by_cases hzero : req.delta = 0
    · simp only [hzero, ↓reduceIte] at hstep
      rw [hstep.2.1]
      exact ⟨fun h => (by cases h), fun hne => absurd hzero hne⟩
    · simp only [hzero, ↓reduceIte] at hstep
      rw [hstep.2.1]
      exact ⟨fun _ => hzero, fun _ => rfl⟩
  have htot : TotalOnDomain sumRepContract := by
    intro s req _ _
    by_cases hzero : req.delta = 0
    · exact ⟨s, .reject .zeroDelta, [], by simp [sumRepContract, hzero]⟩
    · exact ⟨{ slots := listSetAt s.slots req.key.val (s.slots.getD req.key.val 0 + req.delta)
             , pendingFlush := 1 },
             .ok (s.slots.getD req.key.val 0 + req.delta),
             [.slotRead req.key.val, .repAudit, .slotWrite req.key.val (s.slots.getD req.key.val 0 + req.delta)],
             by simp [sumRepContract, hzero]⟩
  have hrej : RejectPreservesLaw sumRepContract := by
    intro s req s' e effs _ _ hstep
    dsimp only [sumRepContract] at hstep
    by_cases hzero : req.delta = 0
    · simp only [hzero, ↓reduceIte] at hstep
      exact ⟨hstep.1, hstep.2.2⟩
    · simp only [hzero, ↓reduceIte] at hstep
      cases hstep.2.1
  have hinit : ∃ s0, sumRepContract.init s0 :=
    ⟨{ slots := initSlots8, pendingFlush := 0 }, rfl, rfl⟩
  have hok : ∃ s req, Reachable sumRepContract s ∧ sumRepContract.dom s req ∧ sumRepContract.accept s req :=
    ⟨{ slots := initSlots8, pendingFlush := 0 }, ⟨0, 1⟩,
      ⟨{ slots := initSlots8, pendingFlush := 0 }, ⟨rfl, rfl⟩, ReachableFrom.refl _⟩,
      ⟨by decide, by decide⟩, show (1 : Int) ≠ 0 by decide⟩
  exact ⟨hinv, hacc, htot, hrej, nonVacuous_of_laws hinv htot hacc hinit hok⟩

theorem sumRepDirectVis_wellFormed : WellFormedContract sumRepDirectVisContract := by
  have hinv : InvPreserved sumRepDirectVisContract := by
    constructor
    · intro s ⟨hsl, _⟩
      dsimp only [sumRepDirectVisContract]
      rw [hsl]; rfl
    · intro s req s' out effs hlen _ hstep
      dsimp only [sumRepDirectVisContract] at hstep hlen ⊢
      by_cases hzero : req.delta = 0
      · simp only [hzero, ↓reduceIte] at hstep; rw [hstep.1]; exact hlen
      · simp only [hzero, ↓reduceIte] at hstep; rw [hstep.1]
        exact (length_listSetAt s.slots req.key.val _).trans hlen
  have hacc : AcceptIffLaw sumRepDirectVisContract := by
    intro s req s' out effs _ _ hstep
    dsimp only [sumRepDirectVisContract] at hstep
    by_cases hzero : req.delta = 0
    · simp only [hzero, ↓reduceIte] at hstep; rw [hstep.2.1]
      exact ⟨fun h => (by cases h), fun hne => absurd hzero hne⟩
    · simp only [hzero, ↓reduceIte] at hstep; rw [hstep.2.1]
      exact ⟨fun _ => hzero, fun _ => rfl⟩
  have htot : TotalOnDomain sumRepDirectVisContract := by
    intro s req _ _
    by_cases hzero : req.delta = 0
    · exact ⟨s, .reject .zeroDelta, [], by simp [sumRepDirectVisContract, hzero]⟩
    · exact ⟨{ slots := listSetAt s.slots req.key.val (s.slots.getD req.key.val 0 + req.delta)
             , pendingFlush := 1 },
             .ok (s.slots.getD req.key.val 0 + req.delta),
             [.updated req.key (s.slots.getD req.key.val 0 + req.delta)],
             by simp [sumRepDirectVisContract, hzero]⟩
  have hrej : RejectPreservesLaw sumRepDirectVisContract := by
    intro s req s' e effs _ _ hstep
    dsimp only [sumRepDirectVisContract] at hstep
    by_cases hzero : req.delta = 0
    · simp only [hzero, ↓reduceIte] at hstep; exact ⟨hstep.1, hstep.2.2⟩
    · simp only [hzero, ↓reduceIte] at hstep; cases hstep.2.1
  have hinit : ∃ s0, sumRepDirectVisContract.init s0 :=
    ⟨{ slots := initSlots8, pendingFlush := 0 }, rfl, rfl⟩
  have hok : ∃ s req, Reachable sumRepDirectVisContract s ∧
      sumRepDirectVisContract.dom s req ∧ sumRepDirectVisContract.accept s req :=
    ⟨{ slots := initSlots8, pendingFlush := 0 }, ⟨0, 1⟩,
      ⟨{ slots := initSlots8, pendingFlush := 0 }, ⟨rfl, rfl⟩, ReachableFrom.refl _⟩,
      ⟨by decide, by decide⟩, show (1 : Int) ≠ 0 by decide⟩
  exact ⟨hinv, hacc, htot, hrej, nonVacuous_of_laws hinv htot hacc hinit hok⟩

end AuR1.RunningSum
