/-
  AU-R1 Shared Seats Specification & Layers (Tier 3 / cas_seed/refinement/r1).

  Defines the exact three layers of the Seats refinement chain:
    Layer 1 (Representation): 64-bit `BitVec 64` bitmask with internal bit-scan events,
                              ephemeral scan hint, and bounded hidden scrub work (`WFStutter`).
    Layer 2 (Algorithm):      Strictly-sorted duplicate-free `List (Fin 64)` finite set
                              with linear smallest-free search, sorted insertion, and
                              internal probe event.
    Layer 3 (Contract):       Declarative `Fin 64 → Bool` predicate with smallest-free
                              tie-breaking, `.full` capacity rejection, closed `epoch`
                              frame, and visible `.reserved k` event.

  Imports ONLY `WrelaCore.Refinement.Basic` (100% target-neutral, zero RV64 path).
-/
import WrelaCore.Refinement.Basic

namespace AuR1.Seats

open WrelaCore.Core.RelationalContract
open WrelaCore.Refinement

/-! ============================================================================
    1. Shared Seat Types, Smallest-Free Search & Sorted-List Helpers
    ============================================================================ -/

inductive SeatErr where
  | full
  deriving DecidableEq, BEq, Repr

/-- Visible contract-level event emitted on every accepted reservation. -/
inductive SeatVisEvent where
  | reserved (seat : Fin 64)
  deriving DecidableEq, BEq, Repr

/-- Algorithm-level events (includes hidden internal probe step projected away by `π2`). -/
inductive SeatAlgEvent where
  | algProbe
  | algReserved (seat : Fin 64)
  deriving DecidableEq, BEq, Repr

/-- Representation-level events (includes hidden bit-scan trace projected away by `π1`). -/
inductive SeatRepEvent where
  | scanStep
  | repProbe
  | bitSet (seat : Fin 64)
  deriving DecidableEq, BEq, Repr

/-- Nominal cost unit shared by all three layers of the Seats refinement chain. -/
def seatCostUnit : CostUnit := ⟨"seat_ops"⟩

/-- Full contract profile for Seats: framing + hidden work + cost bound + durability. -/
def seatsProfile : ContractProfile where
  hasFraming       := true
  hasHiddenWork    := true
  hasCostBound     := true
  hasEnvAssumption := false
  hasDurability    := true

/-- Scan `start, start + 1, ...` for at most `rem` steps to find the least seat `< 64`
    where `taken k = false`. -/
def leastFreeAux (taken : Nat → Bool) (start : Nat) : Nat → Option (Fin 64)
  | 0 => none
  | rem + 1 =>
    if hlt : start < 64 then
      if taken start = false then some ⟨start, hlt⟩
      else leastFreeAux taken (start + 1) rem
    else none

/-- Least free seat `< 64`, or `none` if all 64 seats are taken. -/
def leastFree (taken : Nat → Bool) : Option (Fin 64) :=
  leastFreeAux taken 0 64

private theorem leastFreeAux_congr {f1 f2 : Nat → Bool}
    (h : ∀ k, k < 64 → f1 k = f2 k) (start rem : Nat) :
    leastFreeAux f1 start rem = leastFreeAux f2 start rem := by
  induction rem generalizing start with
  | zero => rfl
  | succ r ih =>
    unfold leastFreeAux
    by_cases hlt : start < 64
    · simp only [hlt, ↓reduceDIte, h start hlt]
      cases f2 start with
      | false => rfl
      | true => exact ih (start + 1)
    · simp [hlt]

theorem leastFree_congr {f1 f2 : Nat → Bool} (h : ∀ k, k < 64 → f1 k = f2 k) :
    leastFree f1 = leastFree f2 :=
  leastFreeAux_congr h 0 64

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

private theorem leastFreeAux_none_iff (f : Nat → Bool) (start rem : Nat)
    (hcov : start + rem = 64) :
    leastFreeAux f start rem = none ↔ ∀ j, start ≤ j → j < 64 → f j = true := by
  induction rem generalizing start with
  | zero =>
    constructor
    · intro _ j h1 h2; omega
    · intro _; rfl
  | succ r ih =>
    unfold leastFreeAux
    have hlt : start < 64 := by omega
    simp only [hlt, ↓reduceDIte]
    cases hf : f start with
    | false =>
      simp only [↓reduceIte, reduceCtorEq, false_iff]
      intro hall
      have := hall start (Nat.le_refl _) hlt
      rw [hf] at this
      cases this
    | true =>
      simp only [Bool.true_eq_false, ↓reduceIte]
      rw [ih (start + 1) (by omega)]
      constructor
      · intro hall j h1 h2
        by_cases hjeq : j = start
        · subst hjeq; exact hf
        · exact hall j (by omega) h2
      · intro hall j h1 h2
        exact hall j (by omega) h2

theorem leastFree_none_iff (f : Nat → Bool) :
    leastFree f = none ↔ ∀ j : Fin 64, f j.val = true := by
  rw [leastFree, leastFreeAux_none_iff f 0 64 (by decide)]
  exact ⟨fun h j => h j.val (Nat.zero_le _) j.isLt, fun h j _ hj => h ⟨j, hj⟩⟩

/-- Bitmask helper setting bit `k : Fin 64`. -/
def setSeatBit (m : BitVec 64) (k : Fin 64) : BitVec 64 :=
  m ||| (1#64 <<< k.val)

theorem getLsbD_setSeatBit (m : BitVec 64) (k j : Fin 64) :
    (setSeatBit m k).getLsbD j.val = if j = k then true else m.getLsbD j.val := by
  unfold setSeatBit
  rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  have hjLt : j.val < 64 := j.isLt
  simp only [hjLt, decide_true, Bool.true_and]
  by_cases hjk : j = k
  · subst hjk
    have hsub : j.val - j.val = 0 := Nat.sub_self _
    simp [hsub]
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

/-- Sorted-set insertion maintaining strict ascending order without duplicates. -/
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
      · subst heq
        simp only [↓reduceIte, List.mem_cons]
        constructor
        · intro h; rcases h with rfl | hrest
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hrest)
        · intro h; rcases h with rfl | rfl | hrest
          · exact Or.inl rfl
          · exact Or.inl rfl
          · exact Or.inr hrest
      · simp only [heq, ↓reduceIte, List.mem_cons, ih]
        constructor
        · rintro (rfl | rfl | hrest)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hrest)
        · rintro (rfl | rfl | hrest)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hrest)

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
      refine ⟨?_, hp.1, hp.2⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hmem
      · exact hlt
      · exact Nat.lt_trans hlt (hp.1 y hmem)
    · simp only [hlt, ↓reduceIte]
      by_cases heq : k = x
      · simp only [heq, ↓reduceIte, List.pairwise_cons]
        exact hp
      · simp only [heq, ↓reduceIte, List.pairwise_cons]
        refine ⟨?_, ih hp.2⟩
        intro y hy
        rcases (mem_insertSorted k y rest).mp hy with heqy | hmem
        · rw [heqy]
          have hne : k.val ≠ x.val := fun hv => heq (Fin.ext hv)
          omega
        · exact hp.1 y hmem

theorem decide_mem_insertSorted (k j : Fin 64) (xs : List (Fin 64)) :
    decide (j ∈ insertSorted k xs) = if j = k then true else decide (j ∈ xs) := by
  by_cases hjk : j = k
  · subst hjk
    simp [mem_insertSorted]
  · simp only [hjk, ↓reduceIte]
    by_cases hmem : j ∈ xs
    · have h1 : j ∈ insertSorted k xs := (mem_insertSorted k j xs).mpr (Or.inr hmem)
      simp [hmem, h1]
    · have h1 : j ∉ insertSorted k xs := by
        intro hin
        rcases (mem_insertSorted k j xs).mp hin with rfl | h2
        · exact hjk rfl
        · exact hmem h2
      simp [hmem, h1]

/-! ============================================================================
    2. Layer 3 (Contract): Declarative `Fin 64 → Bool` Seats Contract
    ============================================================================ -/

structure SeatSpecState where
  taken : Fin 64 → Bool
  epoch : Nat

def seatSpecLookup (s : SeatSpecState) (k : Nat) : Bool :=
  if h : k < 64 then s.taken ⟨k, h⟩ else true

def seatSpecContract : TransitionContract SeatSpecState Unit (Fin 64) SeatErr SeatVisEvent where
  init   := fun s => (∀ k : Fin 64, s.taken k = false) ∧ s.epoch = 0
  dom    := fun _ _ => True
  accept := fun s _ => ∃ k : Fin 64, s.taken k = false
  step   := fun s _ s' out effs =>
    match leastFree (seatSpecLookup s) with
    | some k =>
      s' = { taken := fun j => if j = k then true else s.taken j, epoch := s.epoch } ∧
      out = .ok k ∧ effs = [.reserved k]
    | none =>
      s' = s ∧ out = .reject .full ∧ effs = []
  inv    := fun _ => True

def seatsSpecLayer :
    LayerSystem seatCostUnit Nat SeatSpecState Unit (Fin 64) SeatErr SeatVisEvent
      Nat SeatSpecState Nat Unit where
  contract   := seatSpecContract
  silent     := fun _ _ => False
  silent_inv := fun _ _ _ h => False.elim h
  frameOf    := fun _ s => s.epoch
  costAlg    := CostAlgebra.nat seatCostUnit
  costOf     := fun _ _ => 0
  durable    :=
    { durableOf := fun s => s
      ackOf     := fun s => s.epoch
      outboxOf  := fun _ => ()
      crashCut  := fun s d => d = s
      recover   := fun d => d }

/-! ============================================================================
    3. Layer 2 (Algorithm): Strictly-Sorted Finite-Set Algorithm
    ============================================================================ -/

structure SeatAlgState where
  takenList : List (Fin 64)
  epoch     : Nat
  deriving DecidableEq, Repr

def seatAlgLookup (s : SeatAlgState) (k : Nat) : Bool :=
  if h : k < 64 then decide (⟨k, h⟩ ∈ s.takenList) else true

def seatAlgContract : TransitionContract SeatAlgState Unit (Fin 64) SeatErr SeatAlgEvent where
  init   := fun s => s.takenList = [] ∧ s.epoch = 0
  dom    := fun _ _ => True
  accept := fun s _ => ∃ k : Fin 64, k ∉ s.takenList
  step   := fun s _ s' out effs =>
    match leastFree (seatAlgLookup s) with
    | some k =>
      s' = { takenList := insertSorted k s.takenList, epoch := s.epoch } ∧
      out = .ok k ∧ effs = [.algProbe, .algReserved k]
    | none =>
      s' = s ∧ out = .reject .full ∧ effs = []
  inv    := fun s => s.takenList.Pairwise (fun a b => a.val < b.val)

def seatsAlgLayer :
    LayerSystem seatCostUnit Nat SeatAlgState Unit (Fin 64) SeatErr SeatAlgEvent
      Nat SeatAlgState Nat Unit where
  contract   := seatAlgContract
  silent     := fun _ _ => False
  silent_inv := fun _ _ _ h => False.elim h
  frameOf    := fun _ s => s.epoch
  costAlg    := CostAlgebra.nat seatCostUnit
  costOf     := fun _ _ => 16
  durable    :=
    { durableOf := fun s => s
      ackOf     := fun s => s.epoch
      outboxOf  := fun _ => ()
      crashCut  := fun s d => d = s
      recover   := fun d => d }

/-! ============================================================================
    4. Layer 1 (Representation): Concrete 64-Bit Bitmask with Hidden Scrub Work
    ============================================================================ -/

structure SeatRepState where
  mask       : BitVec 64
  epoch      : Nat
  dirtyScrub : Nat
  scanHint   : Nat
  deriving DecidableEq, BEq, Repr

def seatRepLookup (s : SeatRepState) (k : Nat) : Bool :=
  s.mask.getLsbD k

def seatRepContract : TransitionContract SeatRepState Unit (Fin 64) SeatErr SeatRepEvent where
  init   := fun s => s.mask = 0#64 ∧ s.epoch = 0 ∧ s.dirtyScrub = 0 ∧ s.scanHint = 0
  dom    := fun _ _ => True
  accept := fun s _ => ∃ k : Fin 64, s.mask.getLsbD k.val = false
  step   := fun s _ s' out effs =>
    match leastFree (seatRepLookup s) with
    | some k =>
      s' = { mask := setSeatBit s.mask k, epoch := s.epoch, dirtyScrub := 2, scanHint := k.val } ∧
      out = .ok k ∧ effs = [.scanStep, .repProbe, .bitSet k]
    | none =>
      s' = s ∧ out = .reject .full ∧ effs = []
  inv    := fun _ => True

/-- Concrete hidden scrub step: decrements `dirtyScrub` strictly toward 0 while leaving
    the logical bitmask and epoch unchanged. -/
def seatRepSilent (s s' : SeatRepState) : Prop :=
  0 < s.dirtyScrub ∧ s' = { s with dirtyScrub := s.dirtyScrub - 1 }

def seatsRepLayer :
    LayerSystem seatCostUnit Nat SeatRepState Unit (Fin 64) SeatErr SeatRepEvent
      Nat (BitVec 64 × Nat) Nat Unit where
  contract   := seatRepContract
  silent     := seatRepSilent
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

/-- Projected representation contract emitting `SeatVisEvent` directly for apples-to-apples
    comparison against legacy G4 single-step `Refines` / `StutterRefines` / `CrashRecoveryRefines`. -/
def seatRepDirectVisContract : TransitionContract SeatRepState Unit (Fin 64) SeatErr SeatVisEvent where
  init   := seatRepContract.init
  dom    := seatRepContract.dom
  accept := seatRepContract.accept
  step   := fun s _ s' out effs =>
    match leastFree (seatRepLookup s) with
    | some k =>
      s' = { mask := setSeatBit s.mask k, epoch := s.epoch, dirtyScrub := 2, scanHint := k.val } ∧
      out = .ok k ∧ effs = [.reserved k]
    | none =>
      s' = s ∧ out = .reject .full ∧ effs = []
  inv    := fun _ => True

/-! ============================================================================
    5. Abstraction Relations, Observation Projections `π`, & Well-Formedness
    ============================================================================ -/

/-- Step 1 abstraction relation: bitmask representation ↔ sorted finite set algorithm. -/
def seatsRel12 (sc : SeatRepState) (sm : SeatAlgState) : Prop :=
  sc.epoch = sm.epoch ∧ ∀ k : Fin 64, sc.mask.getLsbD k.val = decide (k ∈ sm.takenList)

/-- Step 2 abstraction relation: sorted finite set algorithm ↔ declarative predicate contract. -/
def seatsRel23 (sm : SeatAlgState) (sa : SeatSpecState) : Prop :=
  sm.epoch = sa.epoch ∧ ∀ k : Fin 64, decide (k ∈ sm.takenList) = sa.taken k

/-- Direct single-step relation: bitmask representation ↔ declarative predicate contract. -/
def seatsRelDirect (sc : SeatRepState) (sa : SeatSpecState) : Prop :=
  sc.epoch = sa.epoch ∧ ∀ k : Fin 64, sc.mask.getLsbD k.val = sa.taken k

/-- Step 1 observation map `π1`: hides `scanStep`, maps `repProbe ↦ algProbe` and `bitSet k ↦ algReserved k`. -/
def piSeats1 : ObsMap (Fin 64) SeatErr SeatRepEvent (Fin 64) SeatErr SeatAlgEvent where
  mapOk   := id
  mapErr  := id
  effProj := ⟨fun | .scanStep => none | .repProbe => some .algProbe | .bitSet k => some (.algReserved k)⟩

/-- Step 2 observation map `π2`: hides `algProbe`, maps `algReserved k ↦ reserved k`. -/
def piSeats2 : ObsMap (Fin 64) SeatErr SeatAlgEvent (Fin 64) SeatErr SeatVisEvent where
  mapOk   := id
  mapErr  := id
  effProj := ⟨fun | .algProbe => none | .algReserved k => some (.reserved k)⟩

theorem seatsSpec_wellFormed : WellFormedContract seatSpecContract := by
  have hinv : InvPreserved seatSpecContract := ⟨fun _ _ => trivial, fun _ _ _ _ _ _ _ _ => trivial⟩
  have hacc : AcceptIffLaw seatSpecContract := by
    intro s _ s' out effs _ _ hbody
    dsimp only [seatSpecContract] at hbody
    cases hl : leastFree (seatSpecLookup s) with
    | some k =>
      rw [hl] at hbody
      obtain ⟨_, rfl, _⟩ := hbody
      have hfree := (leastFree_some_minimal (seatSpecLookup s) k hl).1
      simp only [seatSpecLookup, k.isLt, ↓reduceDIte] at hfree
      exact ⟨fun _ => ⟨k, hfree⟩, fun _ => rfl⟩
    | none =>
      rw [hl] at hbody
      obtain ⟨_, rfl, _⟩ := hbody
      have hall := (leastFree_none_iff (seatSpecLookup s)).mp hl
      constructor
      · intro h; cases h
      · rintro ⟨k, hk⟩
        have ht := hall k
        simp only [seatSpecLookup, k.isLt, ↓reduceDIte] at ht
        rw [hk] at ht; cases ht
  have htot : TotalOnDomain seatSpecContract := by
    intro s _ _ _
    cases hl : leastFree (seatSpecLookup s) with
    | some k =>
      exact ⟨{ taken := fun j => if j = k then true else s.taken j, epoch := s.epoch },
             .ok k, [.reserved k], by simp [seatSpecContract, hl]⟩
    | none =>
      exact ⟨s, .reject .full, [], by simp [seatSpecContract, hl]⟩
  have hrej : RejectPreservesLaw seatSpecContract := by
    intro s _ s' e effs _ _ hbody
    dsimp only [seatSpecContract] at hbody
    cases hl : leastFree (seatSpecLookup s) with
    | some k => rw [hl] at hbody; cases hbody.2.1
    | none => rw [hl] at hbody; exact ⟨hbody.1, hbody.2.2⟩
  have hinit : ∃ s0, seatSpecContract.init s0 :=
    ⟨{ taken := fun _ => false, epoch := 0 }, fun _ => rfl, rfl⟩
  have hok : ∃ s i, Reachable seatSpecContract s ∧ seatSpecContract.dom s i ∧ seatSpecContract.accept s i :=
    ⟨{ taken := fun _ => false, epoch := 0 }, (),
      ⟨{ taken := fun _ => false, epoch := 0 }, ⟨fun _ => rfl, rfl⟩, ReachableFrom.refl _⟩,
      trivial, ⟨⟨0, by decide⟩, rfl⟩⟩
  exact ⟨hinv, hacc, htot, hrej, nonVacuous_of_laws hinv htot hacc hinit hok⟩

theorem seatsAlg_invPreserved : InvPreserved seatAlgContract := by
  constructor
  · intro s ⟨hl, _⟩
    dsimp only [seatAlgContract]
    rw [hl]; exact List.Pairwise.nil
  · intro s _ s' out effs hinv _ hbody
    dsimp only [seatAlgContract] at hbody hinv ⊢
    cases hl : leastFree (seatAlgLookup s) with
    | some k =>
      rw [hl] at hbody
      obtain ⟨rfl, _, _⟩ := hbody
      exact pairwise_insertSorted k s.takenList hinv
    | none =>
      rw [hl] at hbody
      rw [hbody.1]
      exact hinv

theorem seatsAlg_wellFormed : WellFormedContract seatAlgContract := by
  have hinv := seatsAlg_invPreserved
  have hacc : AcceptIffLaw seatAlgContract := by
    intro s _ s' out effs _ _ hbody
    dsimp only [seatAlgContract] at hbody
    cases hl : leastFree (seatAlgLookup s) with
    | some k =>
      rw [hl] at hbody
      obtain ⟨_, rfl, _⟩ := hbody
      have hfree := (leastFree_some_minimal (seatAlgLookup s) k hl).1
      simp only [seatAlgLookup, k.isLt, ↓reduceDIte, decide_eq_false_iff_not] at hfree
      exact ⟨fun _ => ⟨k, hfree⟩, fun _ => rfl⟩
    | none =>
      rw [hl] at hbody
      obtain ⟨_, rfl, _⟩ := hbody
      have hall := (leastFree_none_iff (seatAlgLookup s)).mp hl
      constructor
      · intro h; cases h
      · rintro ⟨k, hk⟩
        have ht := hall k
        simp only [seatAlgLookup, k.isLt, ↓reduceDIte, decide_eq_true_eq] at ht
        exact False.elim (hk ht)
  have htot : TotalOnDomain seatAlgContract := by
    intro s _ _ _
    cases hl : leastFree (seatAlgLookup s) with
    | some k =>
      exact ⟨{ takenList := insertSorted k s.takenList, epoch := s.epoch },
             .ok k, [.algProbe, .algReserved k], by simp [seatAlgContract, hl]⟩
    | none =>
      exact ⟨s, .reject .full, [], by simp [seatAlgContract, hl]⟩
  have hrej : RejectPreservesLaw seatAlgContract := by
    intro s _ s' e effs _ _ hbody
    dsimp only [seatAlgContract] at hbody
    cases hl : leastFree (seatAlgLookup s) with
    | some k => rw [hl] at hbody; cases hbody.2.1
    | none => rw [hl] at hbody; exact ⟨hbody.1, hbody.2.2⟩
  have hinit : ∃ s0, seatAlgContract.init s0 := ⟨{ takenList := [], epoch := 0 }, rfl, rfl⟩
  have hok : ∃ s i, Reachable seatAlgContract s ∧ seatAlgContract.dom s i ∧ seatAlgContract.accept s i :=
    ⟨{ takenList := [], epoch := 0 }, (),
      ⟨{ takenList := [], epoch := 0 }, ⟨rfl, rfl⟩, ReachableFrom.refl _⟩,
      trivial, ⟨⟨0, by decide⟩, by simp⟩⟩
  exact ⟨hinv, hacc, htot, hrej, nonVacuous_of_laws hinv htot hacc hinit hok⟩

theorem seatsRep_wellFormed : WellFormedContract seatRepContract := by
  have hinv : InvPreserved seatRepContract := ⟨fun _ _ => trivial, fun _ _ _ _ _ _ _ _ => trivial⟩
  have hacc : AcceptIffLaw seatRepContract := by
    intro s _ s' out effs _ _ hbody
    dsimp only [seatRepContract] at hbody
    cases hl : leastFree (seatRepLookup s) with
    | some k =>
      rw [hl] at hbody
      obtain ⟨_, rfl, _⟩ := hbody
      have hfree := (leastFree_some_minimal (seatRepLookup s) k hl).1
      exact ⟨fun _ => ⟨k, hfree⟩, fun _ => rfl⟩
    | none =>
      rw [hl] at hbody
      obtain ⟨_, rfl, _⟩ := hbody
      have hall := (leastFree_none_iff (seatRepLookup s)).mp hl
      constructor
      · intro h; cases h
      · rintro ⟨k, hk⟩
        have ht := hall k
        dsimp only [seatRepLookup] at ht
        rw [hk] at ht; cases ht
  have htot : TotalOnDomain seatRepContract := by
    intro s _ _ _
    cases hl : leastFree (seatRepLookup s) with
    | some k =>
      exact ⟨{ mask := setSeatBit s.mask k, epoch := s.epoch, dirtyScrub := 2, scanHint := k.val },
             .ok k, [.scanStep, .repProbe, .bitSet k], by simp [seatRepContract, hl]⟩
    | none =>
      exact ⟨s, .reject .full, [], by simp [seatRepContract, hl]⟩
  have hrej : RejectPreservesLaw seatRepContract := by
    intro s _ s' e effs _ _ hbody
    dsimp only [seatRepContract] at hbody
    cases hl : leastFree (seatRepLookup s) with
    | some k => rw [hl] at hbody; cases hbody.2.1
    | none => rw [hl] at hbody; exact ⟨hbody.1, hbody.2.2⟩
  have hinit : ∃ s0, seatRepContract.init s0 :=
    ⟨{ mask := 0#64, epoch := 0, dirtyScrub := 0, scanHint := 0 }, rfl, rfl, rfl, rfl⟩
  have hok : ∃ s i, Reachable seatRepContract s ∧ seatRepContract.dom s i ∧ seatRepContract.accept s i :=
    ⟨{ mask := 0#64, epoch := 0, dirtyScrub := 0, scanHint := 0 }, (),
      ⟨{ mask := 0#64, epoch := 0, dirtyScrub := 0, scanHint := 0 },
       ⟨rfl, rfl, rfl, rfl⟩, ReachableFrom.refl _⟩,
      trivial, ⟨⟨0, by decide⟩, by decide⟩⟩
  exact ⟨hinv, hacc, htot, hrej, nonVacuous_of_laws hinv htot hacc hinit hok⟩

theorem seatsRepDirectVis_wellFormed : WellFormedContract seatRepDirectVisContract := by
  have hinv : InvPreserved seatRepDirectVisContract := ⟨fun _ _ => trivial, fun _ _ _ _ _ _ _ _ => trivial⟩
  have hacc : AcceptIffLaw seatRepDirectVisContract := by
    intro s _ s' out effs _ _ hbody
    dsimp only [seatRepDirectVisContract] at hbody
    cases hl : leastFree (seatRepLookup s) with
    | some k =>
      rw [hl] at hbody
      obtain ⟨_, rfl, _⟩ := hbody
      have hfree := (leastFree_some_minimal (seatRepLookup s) k hl).1
      exact ⟨fun _ => ⟨k, hfree⟩, fun _ => rfl⟩
    | none =>
      rw [hl] at hbody
      obtain ⟨_, rfl, _⟩ := hbody
      have hall := (leastFree_none_iff (seatRepLookup s)).mp hl
      constructor
      · intro h; cases h
      · rintro ⟨k, hk⟩
        have ht := hall k
        dsimp only [seatRepLookup] at ht
        rw [hk] at ht; cases ht
  have htot : TotalOnDomain seatRepDirectVisContract := by
    intro s _ _ _
    cases hl : leastFree (seatRepLookup s) with
    | some k =>
      exact ⟨{ mask := setSeatBit s.mask k, epoch := s.epoch, dirtyScrub := 2, scanHint := k.val },
             .ok k, [.reserved k], by simp [seatRepDirectVisContract, hl]⟩
    | none =>
      exact ⟨s, .reject .full, [], by simp [seatRepDirectVisContract, hl]⟩
  have hrej : RejectPreservesLaw seatRepDirectVisContract := by
    intro s _ s' e effs _ _ hbody
    dsimp only [seatRepDirectVisContract] at hbody
    cases hl : leastFree (seatRepLookup s) with
    | some k => rw [hl] at hbody; cases hbody.2.1
    | none => rw [hl] at hbody; exact ⟨hbody.1, hbody.2.2⟩
  have hinit : ∃ s0, seatRepDirectVisContract.init s0 :=
    ⟨{ mask := 0#64, epoch := 0, dirtyScrub := 0, scanHint := 0 }, rfl, rfl, rfl, rfl⟩
  have hok : ∃ s i, Reachable seatRepDirectVisContract s ∧ seatRepDirectVisContract.dom s i ∧
      seatRepDirectVisContract.accept s i :=
    ⟨{ mask := 0#64, epoch := 0, dirtyScrub := 0, scanHint := 0 }, (),
      ⟨{ mask := 0#64, epoch := 0, dirtyScrub := 0, scanHint := 0 },
       ⟨rfl, rfl, rfl, rfl⟩, ReachableFrom.refl _⟩,
      trivial, ⟨⟨0, by decide⟩, by decide⟩⟩
  exact ⟨hinv, hacc, htot, hrej, nonVacuous_of_laws hinv htot hacc hinit hok⟩

end AuR1.Seats
