/-
  WrelaCI.RelationalTests: Live machine-checked positive & negative test suite for
  Wave 1 (PX-11) relational contract and refinement calculus (`WrelaCore.Core.RelationalContract`
  and `WrelaCore.Core.Refinement`).

  Positive checked theorems:
  1. `seats`: abstract `Set<Seat>` (`Seat < 64`, `min(free)`, `Full` reject) + concrete `U64`
     bitmask realization proved via `Refines`, `TotalRefines`, `WellFormedContract`, and `FrameClosed`.
  2. Funded `ledger` transfer: `src ≠ dst`, sufficient balance, exact mathematical `Int`
     `Conserves`, `InputFrameClosed` on untouched accounts `k ≠ src, dst`, reachable funded witness.
  3. Keyed `running_sum` summary: `ViewSummaryRefines` against mathematical history view
     (reusing `WrelaCore.Core.DataAndStreams.dbspGroupInt` / `dbsp_group_incremental_eq`) +
     restart recovery theorem with repeated keys in one chunk.
  4. `birel` canonical round-trip (`byteCodeBiRel`, `rleBiRelContract`) + 2-component
     assume-guarantee `AGDischarges` + atomic-rollback `ComposeContract` witness.
  5. Non-reflexive `HyperRefines` (`pos_concreteAuction_hyperRefines`, `ObsC = Nat ≠ Unit = ObsA`)
     transferring `DeclassifyingNI` to concrete auction implementation.
  6. `CrashRecoveryRefines` (`pos_crash_recovery_refines`) & `ContractResourceSafe` via
     `ResourceExtractor` (`pos_contractResourceSafe`).

  Negative checked refutation theorems (`¬ ...`):
  1. `neg_seats_over_reject`           — over-rejection violates `AcceptIffLaw` & `Refines`.
  2. `neg_ledger_out_of_frame`         — mutating untouched account violates `InputFrameClosed`.
  3. `neg_reordered_effects`           — swapped effect order violates `Refines`.
  4. `neg_resource_dup` / `neg_resource_mint` / `neg_resource_loss` — violate `ResourceBalance`.
  5. `neg_auction_early_release`, `neg_auction_reject_release`, `neg_auction_secret_accept_reject`
     — violate `DeclassifyingNI` (including secret accept/reject oracle outside `EffectiveEq`).
  6. `neg_nonproductive_stutter`       — silent self-loop violates well-founded `StutterRefines`.
  7. `neg_circular_ag`, `neg_vacuous_supplier_ag`, `neg_incompatible_ag` — violate `AGDischarges`.
  8. `neg_support_not_measure`         — identical support with different rational weights violates `DistRefines`.
  9. `neg_garden_of_eden`              — unreachable Garden-of-Eden state violates `NonVacuousContract`.
  10. `neg_crash_wipe_recovery`        — empty crash cut and state-wiping recovery violate `CrashRecoveryRefines`.
  11. `neg_contractResourceSafe_leak`  — handle leak/duplication violates `ContractResourceSafe`.

  Zero `sorry`, zero custom axioms (strictly `{propext, Quot.sound, Classical.choice}`),
  zero `native_decide` / `bv_decide`.
-/
import WrelaCore.Core.RelationalContract
import WrelaCore.Core.Refinement

namespace WrelaCI.RelationalTests

open WrelaCore.Core.DataAndStreams
open WrelaCore.Core.RelationsAndOwnership
open WrelaCore.Core.HyperProbReflect
open WrelaCore.Core.RelationalContract
open WrelaCore.Core.Refinement

/-! ============================================================================
    POSITIVE #1: `seats` — Abstract `Set<Seat>` vs Concrete `U64` Bitmask
    ============================================================================ -/

inductive SeatErr where
  | full
  deriving DecidableEq, BEq, Repr

/-- Scan `start, start + 1, ...` for at most `rem` steps to find the least index `< 64`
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

/-- Exact minimality of `leastFree`: if `leastFree f = some k`, then seat `k` is free
    and every strictly smaller seat `j < k` is taken. -/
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

/-- Abstract `seats` state: mathematical predicate `taken : Fin 64 → Bool` plus an untouched
    metadata field `epoch : Nat` (witnessing `FrameClosed`). -/
structure SeatAbsState where
  taken : Fin 64 → Bool
  epoch : Nat

def seatAbsLookup (sa : SeatAbsState) (k : Nat) : Bool :=
  if h : k < 64 then sa.taken ⟨k, h⟩ else true

/-- Abstract `seats` contract: reserves `min(free)`, rejects `Full` iff no seat is free,
    and leaves `epoch` untouched. -/
def seatsAbsContract : TransitionContract SeatAbsState Unit (Fin 64) SeatErr Empty where
  init   := fun s => (∀ k : Fin 64, s.taken k = false) ∧ s.epoch = 0
  dom    := fun _ _ => True
  accept := fun s _ => ∃ k : Fin 64, s.taken k = false
  step   := fun s _ s' out effs =>
    effs = [] ∧
    match leastFree (seatAbsLookup s) with
    | some k =>
      s' = { taken := fun j => if j = k then true else s.taken j, epoch := s.epoch } ∧
      out = .ok k
    | none =>
      s' = s ∧ out = .reject .full
  inv    := fun _ => True

theorem seatsAbsContract_wellFormed : WellFormedContract seatsAbsContract := by
  have hinv : InvPreserved seatsAbsContract :=
    ⟨fun _ _ => trivial, fun _ _ _ _ _ _ _ _ => trivial⟩
  have hacc : AcceptIffLaw seatsAbsContract := by
    intro s _ s' out effs _ _ ⟨_, hbody⟩
    cases hl : leastFree (seatAbsLookup s) with
    | some k =>
      rw [hl] at hbody
      obtain ⟨_, rfl⟩ := hbody
      have hfree := (leastFree_some_minimal (seatAbsLookup s) k hl).1
      simp only [seatAbsLookup, k.isLt, ↓reduceDIte] at hfree
      exact ⟨fun _ => ⟨k, hfree⟩, fun _ => rfl⟩
    | none =>
      rw [hl] at hbody
      obtain ⟨_, rfl⟩ := hbody
      have hall := (leastFree_none_iff (seatAbsLookup s)).mp hl
      constructor
      · intro h; cases h
      · rintro ⟨k, hk⟩
        have ht := hall k
        simp only [seatAbsLookup, k.isLt, ↓reduceDIte] at ht
        rw [hk] at ht
        cases ht
  have htot : TotalOnDomain seatsAbsContract := by
    intro s _ _ _
    cases hl : leastFree (seatAbsLookup s) with
    | some k =>
      exact ⟨{ taken := fun j => if j = k then true else s.taken j, epoch := s.epoch },
             .ok k, [], rfl, by simp [hl]⟩
    | none =>
      exact ⟨s, .reject .full, [], rfl, by simp [hl]⟩
  have hrej : RejectPreservesLaw seatsAbsContract := by
    intro s _ s' e effs _ _ ⟨heffs, hbody⟩
    cases hl : leastFree (seatAbsLookup s) with
    | some k =>
      rw [hl] at hbody
      cases hbody.2
    | none =>
      rw [hl] at hbody
      exact ⟨hbody.1, heffs⟩
  have hinit : ∃ s0, seatsAbsContract.init s0 :=
    ⟨{ taken := fun _ => false, epoch := 0 }, fun _ => rfl, rfl⟩
  have hok : ∃ s i, Reachable seatsAbsContract s ∧ seatsAbsContract.dom s i ∧ seatsAbsContract.accept s i :=
    ⟨{ taken := fun _ => false, epoch := 0 }, (),
      ⟨{ taken := fun _ => false, epoch := 0 }, ⟨fun _ => rfl, rfl⟩, ReachableFrom.refl _⟩,
      trivial, ⟨⟨0, by decide⟩, rfl⟩⟩
  exact ⟨hinv, hacc, htot, hrej, nonVacuous_of_laws hinv htot hacc hinit hok⟩

theorem seatsAbsContract_frameClosed :
    FrameClosed seatsAbsContract (fun s => s.epoch) := by
  intro s _ s' out effs _ _ ⟨_, hbody⟩
  cases hl : leastFree (seatAbsLookup s) with
  | some k =>
    rw [hl] at hbody
    rw [hbody.1]
  | none =>
    rw [hl] at hbody
    rw [hbody.1]

/-- Concrete `U64` bitmask realization of `seats`. -/
structure SeatMaskState where
  mask  : BitVec 64
  epoch : Nat
  deriving DecidableEq, BEq, Repr

def seatMaskLookup (sc : SeatMaskState) (k : Nat) : Bool :=
  sc.mask.getLsbD k

def setSeatBit (m : BitVec 64) (k : Fin 64) : BitVec 64 :=
  m ||| (1#64 <<< k.val)

private theorem getLsbD_setSeatBit (m : BitVec 64) (k j : Fin 64) :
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

/-- Concrete bitmask `seats` contract: scans bitmask `0..63`, sets bit `k` via bitwise OR,
    and rejects `Full` iff all 64 bits are set (`0xFFFF_FFFF_FFFF_FFFF#64`). -/
def seatsMaskContract : TransitionContract SeatMaskState Unit (Fin 64) SeatErr Empty where
  init   := fun s => s.mask = 0#64 ∧ s.epoch = 0
  dom    := fun _ _ => True
  accept := fun s _ => ∃ k : Fin 64, s.mask.getLsbD k.val = false
  step   := fun s _ s' out effs =>
    effs = [] ∧
    match leastFree (seatMaskLookup s) with
    | some k =>
      s' = { mask := setSeatBit s.mask k, epoch := s.epoch } ∧
      out = .ok k
    | none =>
      s' = s ∧ out = .reject .full
  inv    := fun _ => True

/-- Abstraction relation linking concrete `U64` bitmask to abstract `Set<Seat>`. -/
def seatsRel (sc : SeatMaskState) (sa : SeatAbsState) : Prop :=
  sc.epoch = sa.epoch ∧ ∀ k : Fin 64, sc.mask.getLsbD k.val = sa.taken k

/-- Flagship positive refinement theorem: concrete `U64` bitmask refines abstract `Set<Seat>`! -/
theorem seatsMask_refines_seatsAbs :
    Refines seatsRel seatsMaskContract seatsAbsContract where
  init_sim := by
    intro sc ⟨hmask, hepoch⟩
    refine ⟨{ taken := fun _ => false, epoch := 0 }, ⟨fun _ => rfl, rfl⟩, hepoch, ?_⟩
    intro k
    rw [hmask]
    simp
  dom_preserve := fun _ _ _ _ _ _ _ => trivial
  accept_preserve := by
    intro sc sa _ ⟨_, hbits⟩ _ _ _
    constructor
    · rintro ⟨k, hk⟩; exact ⟨k, (hbits k).symm.trans hk⟩
    · rintro ⟨k, hk⟩; exact ⟨k, (hbits k).trans hk⟩
  step_sim := by
    intro sc sa _ sc' out effs ⟨hepoch, hbits⟩ _ _ _ ⟨heffs, hbody⟩
    have hlfEq : leastFree (seatMaskLookup sc) = leastFree (seatAbsLookup sa) := by
      apply leastFree_congr
      intro k hk
      simp only [seatMaskLookup, seatAbsLookup, hk, ↓reduceDIte]
      exact hbits ⟨k, hk⟩
    cases hl : leastFree (seatMaskLookup sc) with
    | some k =>
      rw [hl] at hbody
      obtain ⟨rfl, rfl⟩ := hbody
      refine ⟨{ taken := fun j => if j = k then true else sa.taken j, epoch := sa.epoch },
              ⟨heffs, by rw [← hlfEq, hl]; exact ⟨rfl, rfl⟩⟩, hepoch, ?_⟩
      intro j
      rw [getLsbD_setSeatBit]
      by_cases hjk : j = k
      · simp [hjk]
      · simp only [hjk, ↓reduceIte]; exact hbits j
    | none =>
      rw [hl] at hbody
      obtain ⟨rfl, rfl⟩ := hbody
      exact ⟨sa, ⟨heffs, by rw [← hlfEq, hl]; exact ⟨rfl, rfl⟩⟩, hepoch, hbits⟩

/-- Concrete bitmask rejects cleanly with `Full`, unchanged state, and `[]` effects when
    `mask = 0xFFFF_FFFF_FFFF_FFFF#64`. -/
theorem seatsMask_rejects_allOnes (ep : Nat) :
    seatsMaskContract.step
      { mask := 0xFFFFFFFFFFFFFFFF#64, epoch := ep } ()
      { mask := 0xFFFFFFFFFFFFFFFF#64, epoch := ep } (.reject .full) [] := by
  have hnone : leastFree (seatMaskLookup { mask := 0xFFFFFFFFFFFFFFFF#64, epoch := ep }) = none := by
    have h : leastFree (fun k => (0xFFFFFFFFFFFFFFFF#64 : BitVec 64).getLsbD k) = none := by decide
    exact h
  exact ⟨rfl, by rw [hnone]; exact ⟨rfl, rfl⟩⟩

theorem seatsMask_frameClosed :
    FrameClosed seatsMaskContract (fun s => s.epoch) := by
  intro sc _ sc' out effs _ _ ⟨_, hbody⟩
  cases hl : leastFree (seatMaskLookup sc) with
  | some k => rw [hl] at hbody; rw [hbody.1]
  | none => rw [hl] at hbody; rw [hbody.1]

theorem seatsMask_wellFormed : WellFormedContract seatsMaskContract := by
  have hinv : InvPreserved seatsMaskContract :=
    ⟨fun _ _ => trivial, fun _ _ _ _ _ _ _ _ => trivial⟩
  have hacc : AcceptIffLaw seatsMaskContract := by
    intro sc _ sc' out effs _ _ hstep
    let sa : SeatAbsState := { taken := fun k => sc.mask.getLsbD k.val, epoch := sc.epoch }
    exact seatsMask_refines_seatsAbs.preserves_acceptIff seatsAbsContract_wellFormed.2.1
      (sa := sa) ⟨rfl, fun _ => rfl⟩ trivial trivial trivial hstep
  have htot : TotalOnDomain seatsMaskContract := by
    intro sc _ _ _
    cases hl : leastFree (seatMaskLookup sc) with
    | some k =>
      exact ⟨{ mask := setSeatBit sc.mask k, epoch := sc.epoch }, .ok k, [], rfl, by simp [hl]⟩
    | none =>
      exact ⟨sc, .reject .full, [], rfl, by simp [hl]⟩
  have hrej : RejectPreservesLaw seatsMaskContract := by
    intro sc _ sc' e effs _ _ ⟨heffs, hbody⟩
    cases hl : leastFree (seatMaskLookup sc) with
    | some k => rw [hl] at hbody; cases hbody.2
    | none => rw [hl] at hbody; exact ⟨hbody.1, heffs⟩
  have hinit : ∃ s0, seatsMaskContract.init s0 := ⟨{ mask := 0#64, epoch := 0 }, rfl, rfl⟩
  have hok : ∃ s i, Reachable seatsMaskContract s ∧ seatsMaskContract.dom s i ∧ seatsMaskContract.accept s i :=
    ⟨{ mask := 0#64, epoch := 0 }, (),
      ⟨{ mask := 0#64, epoch := 0 }, ⟨rfl, rfl⟩, ReachableFrom.refl _⟩,
      trivial, ⟨⟨0, by decide⟩, by decide⟩⟩
  exact ⟨hinv, hacc, htot, hrej, nonVacuous_of_laws hinv htot hacc hinit hok⟩

/-- Positive `TotalRefines` witness: `seatsMaskContract` is well-formed AND refines `seatsAbsContract`. -/
theorem seatsMask_totalRefines_seatsAbs :
    TotalRefines seatsRel seatsMaskContract seatsAbsContract :=
  ⟨seatsMask_wellFormed, seatsMask_refines_seatsAbs⟩

/-! ============================================================================
    POSITIVE #2: Funded `ledger` Transfer (`Conserves` + Closed Frame + Witness)
    ============================================================================ -/

structure LedgerState where
  bal : Fin 4 → Int

structure TransferReq where
  src : Fin 4
  dst : Fin 4
  amt : Int
  deriving DecidableEq, Repr

inductive LedgerErr where
  | sameAccount
  | insufficientFunds
  deriving DecidableEq, BEq, Repr

def ledgerTotal (s : LedgerState) : Int :=
  s.bal 0 + s.bal 1 + s.bal 2 + s.bal 3

def ledgerInitBal (a : Fin 4) : Int :=
  if a = 0 then 100 else if a = 1 then 50 else 0

def applyTransferBal (bal : Fin 4 → Int) (req : TransferReq) (a : Fin 4) : Int :=
  if a = req.src then bal req.src - req.amt
  else if a = req.dst then bal req.dst + req.amt
  else bal a

/-- Funded 4-account ledger contract with exact mathematical `Int` balances, two-sided
    acceptance (`src ≠ dst ∧ amt ≤ bal src`), closed frame on untouched accounts, and
    exact supply conservation. -/
def ledgerContract : TransitionContract LedgerState TransferReq Unit LedgerErr Empty where
  init   := fun s => s.bal = ledgerInitBal
  dom    := fun _ req => 0 < req.amt
  accept := fun s req => req.src ≠ req.dst ∧ req.amt ≤ s.bal req.src
  step   := fun s req s' out effs =>
    effs = [] ∧
    if req.src = req.dst then
      s' = s ∧ out = .reject .sameAccount
    else if req.amt ≤ s.bal req.src then
      s' = { bal := applyTransferBal s.bal req } ∧ out = .ok ()
    else
      s' = s ∧ out = .reject .insufficientFunds
  inv    := fun s => ∀ a : Fin 4, 0 ≤ s.bal a

private theorem fin4_elim {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ a : Fin 4, P a := by
  intro ⟨v, hv⟩
  match v with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3
  | _ + 4 => omega

private theorem ledgerTotal_applyTransfer (bal : Fin 4 → Int) (req : TransferReq)
    (hne : req.src ≠ req.dst) :
    ledgerTotal { bal := applyTransferBal bal req } = ledgerTotal { bal := bal } := by
  rcases req with ⟨src, dst, amt⟩
  dsimp only at hne
  revert hne
  revert dst
  revert src
  refine fin4_elim ?_ ?_ ?_ ?_ <;>
    refine fin4_elim ?_ ?_ ?_ ?_ <;>
    intro hne <;>
    simp [ledgerTotal, applyTransferBal] at hne ⊢ <;>
    omega

/-- Exact mathematical `Int` conservation theorem for `ledgerContract` (never modular wrap!). -/
theorem ledgerContract_conserves : Conserves ledgerTotal ledgerContract := by
  intro s req s' out effs _ _ ⟨_, hbody⟩
  by_cases hsame : req.src = req.dst
  · simp only [hsame, ↓reduceIte] at hbody
    rw [hbody.1]
  · simp only [hsame, ↓reduceIte] at hbody
    by_cases hle : req.amt ≤ s.bal req.src
    · simp only [hle, ↓reduceIte] at hbody
      rw [hbody.1]
      exact ledgerTotal_applyTransfer s.bal req hsame
    · simp only [hle, ↓reduceIte] at hbody
      rw [hbody.1]

/-- Closed frame projection returning the balance of every untouched account `k ≠ src, dst`. -/
def ledgerUntouchedFrame (req : TransferReq) (s : LedgerState) (k : Fin 4) : Int :=
  if k = req.src ∨ k = req.dst then 0 else s.bal k

/-- Closed frame theorem for `ledgerContract`: every untouched account `k ≠ src, dst` is
    strictly unchanged across every transfer step. -/
theorem ledgerContract_inputFrameClosed :
    InputFrameClosed ledgerContract ledgerUntouchedFrame := by
  intro s req s' out effs _ _ ⟨_, hbody⟩
  funext k
  unfold ledgerUntouchedFrame
  by_cases hsame : req.src = req.dst
  · simp only [hsame, ↓reduceIte] at hbody
    rw [hbody.1]
  · simp only [hsame, ↓reduceIte] at hbody
    by_cases hle : req.amt ≤ s.bal req.src
    · simp only [hle, ↓reduceIte] at hbody
      rw [hbody.1]
      by_cases htouch : k = req.src ∨ k = req.dst
      · simp [htouch]
      · have h1 : k ≠ req.src := fun h => htouch (Or.inl h)
        have h2 : k ≠ req.dst := fun h => htouch (Or.inr h)
        simp [applyTransferBal, h1, h2]
    · simp only [hle, ↓reduceIte] at hbody
      rw [hbody.1]

theorem ledgerContract_wellFormed : WellFormedContract ledgerContract := by
  have hinv : InvPreserved ledgerContract := by
    constructor
    · intro s hs a
      rw [hs]; unfold ledgerInitBal
      revert a
      refine fin4_elim (by decide) (by decide) (by decide) (by decide)
    · intro s req s' out effs hinvS hdom ⟨_, hbody⟩ a
      by_cases hsame : req.src = req.dst
      · simp only [hsame, ↓reduceIte] at hbody; rw [hbody.1]; exact hinvS a
      · simp only [hsame, ↓reduceIte] at hbody
        by_cases hle : req.amt ≤ s.bal req.src
        · simp only [hle, ↓reduceIte] at hbody
          rw [hbody.1]; unfold applyTransferBal
          by_cases ha1 : a = req.src
          · simp only [ha1, ↓reduceIte]; omega
          · simp only [ha1, ↓reduceIte]
            by_cases ha2 : a = req.dst
            · simp only [ha2, ↓reduceIte]
              have hdst := hinvS req.dst
              change 0 < req.amt at hdom
              omega
            · simp only [ha2, ↓reduceIte]; exact hinvS a
        · simp only [hle, ↓reduceIte] at hbody; rw [hbody.1]; exact hinvS a
  have hacc : AcceptIffLaw ledgerContract := by
    intro s req s' out effs _ _ ⟨_, hbody⟩
    by_cases hsame : req.src = req.dst
    · simp only [hsame, ↓reduceIte] at hbody
      rw [hbody.2]
      exact ⟨fun h => (by cases h), fun ⟨hne, _⟩ => absurd hsame hne⟩
    · simp only [hsame, ↓reduceIte] at hbody
      by_cases hle : req.amt ≤ s.bal req.src
      · simp only [hle, ↓reduceIte] at hbody
        rw [hbody.2]
        exact ⟨fun _ => ⟨hsame, hle⟩, fun _ => rfl⟩
      · simp only [hle, ↓reduceIte] at hbody
        rw [hbody.2]
        exact ⟨fun h => (by cases h), fun ⟨_, h⟩ => absurd h hle⟩
  have htot : TotalOnDomain ledgerContract := by
    intro s req _ _
    by_cases hsame : req.src = req.dst
    · exact ⟨s, .reject .sameAccount, [], rfl, by simp [hsame]⟩
    · by_cases hle : req.amt ≤ s.bal req.src
      · exact ⟨{ bal := applyTransferBal s.bal req }, .ok (), [], rfl, by simp [hsame, hle]⟩
      · exact ⟨s, .reject .insufficientFunds, [], rfl, by simp [hsame, hle]⟩
  have hrej : RejectPreservesLaw ledgerContract := by
    intro s req s' e effs _ _ ⟨heffs, hbody⟩
    by_cases hsame : req.src = req.dst
    · simp only [hsame, ↓reduceIte] at hbody; exact ⟨hbody.1, heffs⟩
    · simp only [hsame, ↓reduceIte] at hbody
      by_cases hle : req.amt ≤ s.bal req.src
      · simp only [hle, ↓reduceIte] at hbody; cases hbody.2
      · simp only [hle, ↓reduceIte] at hbody; exact ⟨hbody.1, heffs⟩
  have hinit : ∃ s0, ledgerContract.init s0 := ⟨{ bal := ledgerInitBal }, rfl⟩
  have hok : ∃ s req, Reachable ledgerContract s ∧ ledgerContract.dom s req ∧ ledgerContract.accept s req :=
    ⟨{ bal := ledgerInitBal }, ⟨0, 1, 30⟩,
      ⟨{ bal := ledgerInitBal }, rfl, ReachableFrom.refl _⟩,
      show (0 : Int) < 30 by decide,
      ⟨show (0 : Fin 4) ≠ 1 by decide, show (30 : Int) ≤ ledgerInitBal 0 by decide⟩⟩
  exact ⟨hinv, hacc, htot, hrej, nonVacuous_of_laws hinv htot hacc hinit hok⟩

/-- Reachable funded ledger witness: transfers `30` from account `0` (`100`) to account `1` (`50`),
    producing `(70, 80, 0, 0)` with conserved supply `150 = 150`. -/
theorem ledgerContract_funded_witness :
    let s0 : LedgerState := { bal := ledgerInitBal }
    let req : TransferReq := ⟨0, 1, 30⟩
    let s1 : LedgerState := { bal := applyTransferBal ledgerInitBal req }
    ledgerContract.init s0 ∧
    ledgerContract.dom s0 req ∧
    ledgerContract.step s0 req s1 (.ok ()) [] ∧
    s1.bal 0 = 70 ∧ s1.bal 1 = 80 ∧ ledgerTotal s1 = ledgerTotal s0 := by
  refine ⟨rfl, show (0 : Int) < 30 by decide, ⟨rfl, ?_⟩, by decide, by decide, by decide⟩
  have h1 : (0 : Fin 4) ≠ 1 := by decide
  have h2 : (30 : Int) ≤ ledgerInitBal 0 := by decide
  simp [h1, h2]

/-! ============================================================================
    POSITIVE #3: Keyed `running_sum` Summary (`ViewSummaryRefines` + Restart)
    ============================================================================ -/

/-- Concrete resident summary for keyed running sums: holds both durable keyed sums and
    an ephemeral runtime chunk counter `chunksProcessed` dropped on crash/restart. -/
structure RunningSumSummary where
  totals          : KeyedState Int
  chunksProcessed : Nat

def runningSumSummaryState :
    SummaryState (KeyedDelta Int) (KeyedState Int) RunningSumSummary (KeyedState Int) where
  denotes        := fun s => s.totals
  initSummary    := { totals := KeyedState.empty dbspGroupInt, chunksProcessed := 0 }
  applyDelta     := fun s d =>
    { totals := dbspKeyedApplyDelta dbspGroupInt s.totals d
      chunksProcessed := s.chunksProcessed + 1 }
  durableOf      := fun s => s.totals
  recoverSummary := fun d => { totals := d, chunksProcessed := 0 }

/-- Keyed running-sum summary refines the mathematical accepted-history batch view
    (reusing `dbspKeyed_viewSummaryRefines` / `dbsp_group_incremental_eq` from `DataAndStreams`). -/
theorem runningSum_viewSummaryRefines :
    ViewSummaryRefines (dbspKeyedDerivedView dbspGroupInt) runningSumSummaryState where
  init_eq := (dbspKeyed_viewSummaryRefines dbspGroupInt).init_eq
  delta_eq := fun hist sum d hden =>
    (dbspKeyed_viewSummaryRefines dbspGroupInt).delta_eq hist sum.totals d hden
  recover_eq := fun _ => rfl

/-- Restart recovery witness with repeated keys in one chunk (`key 1` updated twice in chunk 0
    and once in chunk 1): crash recovery restores the exact mathematical history view! -/
theorem runningSum_restart_recovery :
    let history : List (KeyedDelta Int) :=
      [ [(1#64, 10), (1#64, 5), (2#64, -3)]
      , [(1#64, 7)] ]
    let resident := history.foldl runningSumSummaryState.applyDelta runningSumSummaryState.initSummary
    let recovered := runningSumSummaryState.recoverSummary (runningSumSummaryState.durableOf resident)
    runningSumSummaryState.denotes recovered = (dbspKeyedDerivedView dbspGroupInt).eval history ∧
    runningSumSummaryState.denotes recovered 1#64 = 22 ∧
    runningSumSummaryState.denotes recovered 2#64 = -3 ∧
    runningSumSummaryState.denotes recovered 99#64 = 0 := by
  refine ⟨runningSum_viewSummaryRefines.recover_after_fold _, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide

/-! ============================================================================
    POSITIVE #4: `birel` Canonical Round-Trip & 2-Component `AGDischarges`
    ============================================================================ -/

/-- Bounded canonical `Nat ↔ UInt8` bidirectional contract (`domFwd := fun n => n < 256`,
    clean bounded rejection outside `domFwd`). -/
def byteCodeBiRel : BiRelContract Nat UInt8 Unit Unit where
  rel    := fun n b => n < 256 ∧ b.toNat = n
  domFwd := fun n => n < 256
  domInv := fun _ => True
  canonA := fun n => n < 256
  canonB := fun _ => True
  encode := fun n => if n < 256 then .ok (UInt8.ofNat n) else .reject ()
  decode := fun b => .ok b.toNat

theorem byteCodeBiRel_sound : byteCodeBiRel.Sound where
  nonEmpty := ⟨0, 0, show 0 < 256 by decide, show 0 < 256 by decide, trivial, trivial,
    ⟨show 0 < 256 by decide, rfl⟩⟩
  fwd_ok := by
    intro n hn
    change n < 256 at hn
    refine ⟨UInt8.ofNat n, by simp [byteCodeBiRel, hn], ⟨hn, ?_⟩, trivial, trivial⟩
    rw [UInt8.toNat_ofNat']
    exact Nat.mod_eq_of_lt hn
  fwd_reject := by
    intro n hnot
    change ¬ (n < 256) at hnot
    exact ⟨(), by simp [byteCodeBiRel, hnot]⟩
  inv_ok := by
    intro b _
    exact ⟨b.toNat, rfl, ⟨b.toNat_lt, rfl⟩, b.toNat_lt, b.toNat_lt⟩
  inv_reject := fun _ h => absurd trivial h
  roundTripFwd := by
    intro n b hn _ henc
    change n < 256 at hn
    simp only [byteCodeBiRel, hn, ↓reduceIte, Outcome.ok.injEq] at henc
    subst henc
    simp only [byteCodeBiRel, Outcome.ok.injEq]
    rw [UInt8.toNat_ofNat']
    exact Nat.mod_eq_of_lt hn
  roundTripInv := by
    intro b n _ _ hdec
    simp only [byteCodeBiRel, Outcome.ok.injEq] at hdec
    subst hdec
    have hlt := b.toNat_lt
    simp only [byteCodeBiRel, hlt, ↓reduceIte, Outcome.ok.injEq]
    apply UInt8.eq_of_toBitVec_eq
    apply BitVec.eq_of_toNat_eq
    simp

/-- Canonical RLE `BiRelContract` wrapping `WrelaCore.Core.RelationsAndOwnership.rleEncode`/`rleDecode`. -/
def rleBiRelContract : BiRelContract (List UInt8) (List (Nat × UInt8)) Unit Unit where
  rel    := fun bs runs => canonicalRLE runs = true ∧ rleExpand runs = bs
  domFwd := fun _ => True
  domInv := fun runs => canonicalRLE runs = true
  canonA := fun _ => True
  canonB := fun runs => canonicalRLE runs = true
  encode := fun bs => .ok (rleEncode bs)
  decode := fun runs =>
    match rleDecode runs with
    | some bs => .ok bs
    | none    => .reject ()

theorem rleBiRelContract_sound : rleBiRelContract.Sound where
  nonEmpty := ⟨[], [], trivial, trivial, rfl, rfl, rfl, rfl⟩
  fwd_ok := fun bs _ =>
    ⟨rleEncode bs, rfl, ⟨canonicalRLE_rleEncode bs, rleExpand_rleEncode bs⟩,
      canonicalRLE_rleEncode bs, canonicalRLE_rleEncode bs⟩
  fwd_reject := fun _ h => absurd trivial h
  inv_ok := by
    intro runs hcan
    change canonicalRLE runs = true at hcan
    refine ⟨rleExpand runs, ?_, ⟨hcan, rfl⟩, trivial, trivial⟩
    simp [rleBiRelContract, rleDecode, hcan]
  inv_reject := by
    intro runs hncan
    change ¬ (canonicalRLE runs = true) at hncan
    have hfalse : canonicalRLE runs = false := Bool.eq_false_iff.mpr hncan
    exact ⟨(), by simp [rleBiRelContract, rleDecode, hfalse]⟩
  roundTripFwd := by
    intro bs runs _ _ henc
    simp only [rleBiRelContract, Outcome.ok.injEq] at henc
    subst henc
    simp [rleBiRelContract, rleDecode, canonicalRLE_rleEncode bs, rleExpand_rleEncode bs]
  roundTripInv := by
    intro runs bs hcan _ hdec
    change canonicalRLE runs = true at hcan
    simp only [rleBiRelContract, rleDecode, hcan, ↓reduceIte, Outcome.ok.injEq] at hdec
    subst hdec
    simp [rleBiRelContract, rleEncode_rleExpand runs hcan]

/-- 2-component Assume-Guarantee example:
    Supplier (`pgSupplierPort`, port-bound rank 0) guarantees that a `Committed` reply for `tx`
    occurs ONLY if a prior commit request `⟨tx, .inl ()⟩` appeared in `hist`.
    Consumer (`workerConsumerPort`, port-bound rank 1) assumes that exact causal reply discipline. -/
def pgSupplierPort : ExternPortContract Nat Unit Bool where
  rank                := 0
  envAssume           := fun _ _ => True
  machGuar            := fun hist ev =>
    match ev.payload with
    | .inl ()    => True
    | .inr true  => ⟨ev.corrKey, .inl ()⟩ ∈ hist
    | .inr false => True
  assume_replies_only := fun _ _ _ => trivial

def workerConsumerPort : ExternPortContract Nat Unit Bool where
  rank                := 1
  envAssume           := fun hist ev =>
    match ev.payload with
    | .inl ()    => True
    | .inr true  => ⟨ev.corrKey, .inl ()⟩ ∈ hist
    | .inr false => True
  machGuar            := fun _ _ => True
  assume_replies_only := fun _ _ _ => trivial

def workerPgConn : AGConnection Nat Unit Bool where
  supplier := pgSupplierPort
  consumer := workerConsumerPort

/-- Positive 2-component Assume-Guarantee discharge theorem! -/
theorem workerPg_agDischarges : AGDischarges workerPgConn := by
  refine ⟨by decide, ?_, ?_, ?_, ?_⟩
  · exact ⟨⟨⟨0, .inl ()⟩, trivial⟩, fun _ _ _ _ => ⟨false, trivial⟩⟩
  · exact ⟨⟨⟨0, .inl ()⟩, trivial⟩, fun hist k _ _ =>
      ⟨true, List.mem_append_right hist (List.mem_singleton_self _)⟩⟩
  · exact fun hist k _ _ =>
      ⟨true, List.mem_append_right hist (List.mem_singleton_self _)⟩
  · intro hist tx rep hguar
    cases rep <;> exact hguar

/-- Positive synchronous `ComposeContract` atomic-rollback witness:
    upstream `c1` increments counter `s1 + 1` and routes to downstream `c2` which rejects
    when `s2 = 0`; the composed contract atomically rolls back `(s1, s2)` and emits `[]`. -/
def incContract : TransitionContract Nat Unit Unit Unit Nat where
  init   := fun s => s = 0
  dom    := fun _ _ => True
  accept := fun _ _ => True
  step   := fun s _ s' out effs => s' = s + 1 ∧ out = .ok () ∧ effs = [1]
  inv    := fun _ => True

def guardNonZeroContract : TransitionContract Nat Unit Unit Unit Nat where
  init   := fun s => s = 0
  dom    := fun _ _ => True
  accept := fun s _ => 0 < s
  step   := fun s _ s' out effs =>
    if 0 < s then s' = s - 1 ∧ out = .ok () ∧ effs = [2]
    else s' = s ∧ out = .reject () ∧ effs = []
  inv    := fun _ => True

def composedIncGuard : TransitionContract (Nat × Nat) Unit Unit Unit Nat :=
  ComposeContract incContract guardNonZeroContract (fun _ => some ()) (fun _ _ => ()) id id

theorem composedIncGuard_atomic_rollback :
    composedIncGuard.step (5, 0) () (5, 0) (.reject ()) [] ∧
    RejectPreservesLaw composedIncGuard := by
  refine ⟨Or.inr (Or.inr (Or.inr ⟨6, (), [1], (), (), ⟨rfl, rfl, rfl⟩, rfl, by simp [guardNonZeroContract], rfl, rfl, rfl⟩)),
          ComposeContract.rejectPreserves _ _ _ _ _ _⟩

/-! ============================================================================
    NEGATIVE #1: Over-Rejection (`neg_seats_over_reject`)
    ============================================================================ -/

/-- Broken `seats` implementation that ALWAYS rejects `Full` even when seat 0 is free. -/
def seatsOverRejectContract : TransitionContract SeatMaskState Unit (Fin 64) SeatErr Empty where
  init   := fun s => s.mask = 0#64 ∧ s.epoch = 0
  dom    := fun _ _ => True
  accept := fun s _ => ∃ k : Fin 64, s.mask.getLsbD k.val = false
  step   := fun s _ s' out effs => s' = s ∧ out = .reject .full ∧ effs = []
  inv    := fun _ => True

/-- Over-rejecting when a free seat exists strictly violates BOTH `AcceptIffLaw` AND `Refines`! -/
theorem neg_seats_over_reject :
    ¬ AcceptIffLaw seatsOverRejectContract ∧
    ¬ Refines seatsRel seatsOverRejectContract seatsAbsContract := by
  constructor
  · intro hacc
    let s0 : SeatMaskState := { mask := 0#64, epoch := 0 }
    have hfree : seatsOverRejectContract.accept s0 () := ⟨⟨0, by decide⟩, by decide⟩
    have hcontra := (hacc s0 () s0 (.reject .full) [] trivial trivial ⟨rfl, rfl, rfl⟩).mpr hfree
    cases hcontra
  · intro href
    let sc0 : SeatMaskState := { mask := 0#64, epoch := 0 }
    let sa0 : SeatAbsState := { taken := fun _ => false, epoch := 0 }
    have hr : seatsRel sc0 sa0 := ⟨rfl, fun _ => by simp [sc0, sa0]⟩
    obtain ⟨sa', ⟨_, hbody⟩, _⟩ :=
      href.step_sim sc0 sa0 () sc0 (.reject .full) [] hr trivial trivial trivial ⟨rfl, rfl, rfl⟩
    have hlf : leastFree (seatAbsLookup sa0) = some ⟨0, by decide⟩ := rfl
    rw [hlf] at hbody
    cases hbody.2

/-! ============================================================================
    NEGATIVE #2: Out-of-Frame Mutation (`neg_ledger_out_of_frame`)
    ============================================================================ -/

/-- Broken ledger transfer that ALSO skims `1` from untouched account `2` on transfers `0 → 1`. -/
def ledgerOutOfFrameContract : TransitionContract LedgerState TransferReq Unit LedgerErr Empty where
  init   := ledgerContract.init
  dom    := ledgerContract.dom
  accept := ledgerContract.accept
  step   := fun s req s' out effs =>
    effs = [] ∧
    if req.src ≠ req.dst ∧ req.amt ≤ s.bal req.src then
      s' = { bal := fun a =>
        if a = req.src then s.bal req.src - req.amt
        else if a = req.dst then s.bal req.dst + req.amt
        else if a = 2 then s.bal 2 + 1
        else s.bal a } ∧ out = .ok ()
    else
      s' = s ∧ out = .reject .insufficientFunds
  inv    := ledgerContract.inv

/-- Mutating a third untouched account (`2 ∉ {0, 1}`) strictly violates `InputFrameClosed`! -/
theorem neg_ledger_out_of_frame :
    ¬ InputFrameClosed ledgerOutOfFrameContract ledgerUntouchedFrame := by
  intro hf
  let s0 : LedgerState := { bal := ledgerInitBal }
  let req : TransferReq := ⟨0, 1, 10⟩
  let s' : LedgerState :=
    { bal := fun a =>
        if a = req.src then s0.bal req.src - req.amt
        else if a = req.dst then s0.bal req.dst + req.amt
        else if a = 2 then s0.bal 2 + 1
        else s0.bal a }
  have hinv0 : ledgerOutOfFrameContract.inv s0 := by
    intro a; unfold s0 ledgerInitBal
    revert a
    refine fin4_elim (by decide) (by decide) (by decide) (by decide)
  have hstep : ledgerOutOfFrameContract.step s0 req s' (.ok ()) [] := by
    refine ⟨rfl, ?_⟩
    have hcond : req.src ≠ req.dst ∧ req.amt ≤ s0.bal req.src := by decide
    simp [hcond, s']
  have hfeq := hf s0 req s' (.ok ()) [] hinv0 (show (0 : Int) < 10 by decide) hstep
  have h2 := congrFun hfeq (2 : Fin 4)
  have hne : ledgerUntouchedFrame req s' 2 ≠ ledgerUntouchedFrame req s0 2 := by decide
  exact hne h2

/-! ============================================================================
    NEGATIVE #3: Reordered Effects (`neg_reordered_effects`)
    ============================================================================ -/

def orderedEffSpec : TransitionContract Unit Unit Unit Unit Nat where
  init   := fun _ => True
  dom    := fun _ _ => True
  accept := fun _ _ => True
  step   := fun _ _ s' out effs => s' = () ∧ out = .ok () ∧ effs = [1, 2]
  inv    := fun _ => True

def reorderedEffImpl : TransitionContract Unit Unit Unit Unit Nat where
  init   := fun _ => True
  dom    := fun _ _ => True
  accept := fun _ _ => True
  step   := fun _ _ s' out effs => s' = () ∧ out = .ok () ∧ effs = [2, 1]
  inv    := fun _ => True

/-- Swapping emitted effect order `[2, 1]` vs `[1, 2]` strictly violates `Refines`! -/
theorem neg_reordered_effects : ¬ Refines Eq reorderedEffImpl orderedEffSpec := by
  intro href
  obtain ⟨_, ⟨_, _, heffs⟩, _⟩ :=
    href.step_sim () () () () (.ok ()) [2, 1] rfl trivial trivial trivial ⟨rfl, rfl, rfl⟩
  cases heffs

/-! ============================================================================
    NEGATIVE #4: Resource Duplication, Unauthorized Minting & Loss
    ============================================================================ -/

def dupResourceFlow : ResourceFlow where
  ownedBefore   := [7]
  linearArgs    := []
  authCreated   := []
  ownedAfter    := [7]
  linearReturns := [7]
  transfers     := []
  authDestroyed := []

def mintResourceFlow : ResourceFlow where
  ownedBefore   := [7]
  linearArgs    := []
  authCreated   := []
  ownedAfter    := [7, 99]
  linearReturns := []
  transfers     := []
  authDestroyed := []

def lossResourceFlow : ResourceFlow where
  ownedBefore   := [7]
  linearArgs    := [8]
  authCreated   := []
  ownedAfter    := [7]
  linearReturns := []
  transfers     := []
  authDestroyed := []

theorem neg_resource_dup : ¬ ResourceBalance dupResourceFlow :=
  resourceBalance_forbids_dup (r := 7) (by decide)

theorem neg_resource_mint : ¬ ResourceBalance mintResourceFlow :=
  resourceBalance_forbids_unauth_mint (r := 99) (by decide) (by decide) (by decide) (by decide)

theorem neg_resource_loss : ¬ ResourceBalance lossResourceFlow :=
  resourceBalance_forbids_loss (r := 8) (Or.inr (by decide)) (by decide)

/-! ============================================================================
    NEGATIVE #5: Auction Early Release & Reject Release (`DeclassifyingNI`)
    ============================================================================ -/

structure AuctionState where
  closed    : Bool
  owner     : Nat
  topBid    : Nat   -- secret!
  topBidder : Nat   -- secret until authorized close()!
  deriving DecidableEq, Repr

inductive AuctionIn where
  | bid (bidder : Nat) (amount : Nat)
  | close (caller : Nat)
  deriving DecidableEq, Repr

/-- Public projection hides `topBid` and `topBidder` in state, and hides bid `amount` in input. -/
def auctionView :
    PublicView AuctionState AuctionIn Nat Nat Empty (Bool × Nat) (Bool × Nat) (Outcome Nat Nat) Empty where
  pubState := fun s => (s.closed, s.owner)
  pubIn    := fun i =>
    match i with
    | .bid bidder _ => (false, bidder)
    | .close caller => (true, caller)
  pubOut   := id
  pubEff   := id

/-- Authorized release policy: ONLY `topBidder` on an accepted `close(owner)` may be released.
    Neither `bid(...)` nor rejected `close(...)` is authorized! -/
def auctionReleasePolicy : ReleasePolicy AuctionState AuctionIn Nat Nat Nat where
  name             := "winner_only_on_close"
  authorized       := fun s i out =>
    s.closed = false ∧ i = .close s.owner ∧ out.isOk = true
  release          := fun s _ _ => some s.topBidder
  auth_requires_ok := fun _ _ _ h => h.2.2

def auctionContract : TransitionContract AuctionState AuctionIn Nat Nat Empty where
  init   := fun s => s.closed = false ∧ s.topBid = 0 ∧ s.topBidder = 0
  dom    := fun _ _ => True
  accept := fun s i =>
    match i with
    | .bid _ _      => s.closed = false
    | .close caller => s.closed = false ∧ caller = s.owner
  step   := fun s i s' out effs =>
    effs = [] ∧
    match i with
    | .bid bidder amt =>
      if s.closed = false then
        s' = (if s.topBid < amt then { s with topBid := amt, topBidder := bidder } else s) ∧
        out = .ok 0
      else s' = s ∧ out = .reject 1
    | .close caller =>
      if s.closed = false ∧ caller = s.owner then
        s' = { s with closed := true } ∧ out = .ok s.topBidder
      else s' = s ∧ out = .reject 2
  inv    := fun _ => True

/-- Honest auction observed runner: constant observation `()` and releases `topBidder` ONLY
    on accepted `close(owner)`. -/
def honestAuctionRun : ObservedRun AuctionState AuctionIn Nat Nat Empty Unit :=
  fun s i =>
    match i with
    | .bid bidder amt =>
      if s.closed = false then
        let s' := if s.topBid < amt then { s with topBid := amt, topBidder := bidder } else s
        some (s', .ok 0, [], ())
      else some (s, .reject 1, [], ())
    | .close caller =>
      if s.closed = false ∧ caller = s.owner then
        some ({ s with closed := true }, .ok s.topBidder, [], ())
      else some (s, .reject 2, [], ())

/-- Positive non-vacuity sanity check: the honest auction DOES satisfy `DeclassifyingNI`! -/
theorem pos_auction_declassifyingNI :
    DeclassifyingNI auctionContract honestAuctionRun auctionView auctionReleasePolicy := by
  intro s1 s2 i1 i2 _ _ _ _ hps hpi
  simp only [auctionView, Prod.mk.injEq] at hps
  obtain ⟨hclosed, howner⟩ := hps
  cases i1 with
  | bid b1 a1 =>
    cases i2 with
    | close _ => simp [auctionView] at hpi
    | bid b2 a2 =>
      constructor
      · simp [honestAuctionRun]; cases s1.closed <;> cases s2.closed <;> simp
      · intro s1' o1 eff1 obs1 s2' o2 eff2 obs2 hr1 hr2
        unfold honestAuctionRun at hr1 hr2
        rw [hclosed] at hr1
        cases hc : s2.closed <;> simp [hc] at hr1 hr2
        · obtain ⟨rfl, rfl, rfl, _⟩ := hr1
          obtain ⟨rfl, rfl, rfl, _⟩ := hr2
          cases obs1; cases obs2
          refine ⟨rfl, ?_, fun _ => ?_⟩
          · constructor <;> (intro h; have hc2 := h.2.1; cases hc2)
          · refine ⟨?_, rfl, rfl, rfl⟩
            split <;> split <;> simp [auctionView, hclosed, howner, hc]
        · obtain ⟨rfl, rfl, rfl, _⟩ := hr1
          obtain ⟨rfl, rfl, rfl, _⟩ := hr2
          cases obs1; cases obs2
          refine ⟨rfl, ?_, fun _ => ⟨by simp [auctionView, hclosed, howner], rfl, rfl, rfl⟩⟩
          constructor <;> (intro h; have hc2 := h.2.1; cases hc2)
  | close c1 =>
    cases i2 with
    | bid _ _ => simp [auctionView] at hpi
    | close c2 =>
      simp only [auctionView, Prod.mk.injEq] at hpi
      obtain ⟨_, rfl⟩ := hpi
      constructor
      · unfold honestAuctionRun
        by_cases hok : s1.closed = false ∧ c1 = s1.owner
        · have hok2 : s2.closed = false ∧ c1 = s2.owner := ⟨hclosed ▸ hok.1, howner ▸ hok.2⟩
          simp [hok, hok2, howner]
        · have hok2 : ¬ (s2.closed = false ∧ c1 = s2.owner) :=
            fun ⟨hc2, ho2⟩ => hok ⟨hclosed.symm ▸ hc2, howner.symm ▸ ho2⟩
          simp [hok, hok2]
      · intro s1' o1 eff1 obs1 s2' o2 eff2 obs2 hr1 hr2
        cases obs1; cases obs2
        unfold honestAuctionRun at hr1 hr2
        dsimp only at hr1 hr2
        by_cases hok : s1.closed = false ∧ c1 = s1.owner
        · have hok2 : s2.closed = false ∧ c1 = s2.owner := ⟨hclosed ▸ hok.1, howner ▸ hok.2⟩
          simp [hok] at hr1
          simp [hok2] at hr2
          obtain ⟨rfl, rfl, rfl⟩ := hr1
          obtain ⟨rfl, rfl, rfl⟩ := hr2
          have hauth1 : auctionReleasePolicy.authorized s1 (.close c1) (.ok s1.topBidder) :=
            ⟨hok.1, congrArg AuctionIn.close hok.2, rfl⟩
          have hauth2 : auctionReleasePolicy.authorized s2 (.close c1) (.ok s2.topBidder) :=
            ⟨hok2.1, congrArg AuctionIn.close hok2.2, rfl⟩
          refine ⟨rfl, ⟨fun _ => hauth2, fun _ => hauth1⟩, fun hrel => ?_⟩
          obtain ⟨r, hp1, hp2⟩ := hrel
          have hr1Eq : r = some s1.topBidder := by
            rcases hp1 with ⟨_, h⟩ | ⟨hna, _⟩
            · exact h
            · exact absurd hauth1 hna
          have hr2Eq : r = some s2.topBidder := by
            rcases hp2 with ⟨_, h⟩ | ⟨hna, _⟩
            · exact h
            · exact absurd hauth2 hna
          have hwin : s1.topBidder = s2.topBidder := Option.some.inj (hr1Eq.symm.trans hr2Eq)
          exact ⟨by simp [auctionView, howner], by simp [auctionView, hwin], rfl, rfl⟩
        · have hok2 : ¬ (s2.closed = false ∧ c1 = s2.owner) :=
            fun ⟨hc2, ho2⟩ => hok ⟨hclosed.symm ▸ hc2, howner.symm ▸ ho2⟩
          simp only [hok, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hr1
          simp only [hok2, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hr2
          obtain ⟨rfl, rfl, rfl, _⟩ := hr1
          obtain ⟨rfl, rfl, rfl, _⟩ := hr2
          refine ⟨rfl, ?_, fun _ => ⟨by simp [auctionView, hclosed, howner], rfl, rfl, rfl⟩⟩
          constructor <;> (intro h; have hokB := h.2.2; cases hokB)

/-- Concrete auction state carrying an extra internal audit counter `opsCount` (not in `AuctionState`)
    and observed with a concrete cycle-count `ObsC = Nat` (distinct from abstract `ObsA = Unit`!):
    `.bid` takes 5 cycles and `.close` takes 12 cycles (depending ONLY on public input kind!). -/
structure ConcreteAuctionState where
  abs      : AuctionState
  opsCount : Nat
  deriving DecidableEq, Repr

def concreteAuctionRel (sc : ConcreteAuctionState) (sa : AuctionState) : Prop :=
  sc.abs = sa

def concreteAuctionContract : TransitionContract ConcreteAuctionState AuctionIn Nat Nat Empty where
  init   := fun sc => auctionContract.init sc.abs ∧ sc.opsCount = 0
  dom    := fun _ _ => True
  accept := fun sc i => auctionContract.accept sc.abs i
  step   := fun sc i sc' out effs =>
    auctionContract.step sc.abs i sc'.abs out effs ∧ sc'.opsCount = sc.opsCount + 1
  inv    := fun _ => True

def concreteAuctionView :
    PublicView ConcreteAuctionState AuctionIn Nat Nat Empty (Bool × Nat) (Bool × Nat) (Outcome Nat Nat) Empty where
  pubState := fun sc => auctionView.pubState sc.abs
  pubIn    := auctionView.pubIn
  pubOut   := auctionView.pubOut
  pubEff   := auctionView.pubEff

def concreteAuctionPolicy : ReleasePolicy ConcreteAuctionState AuctionIn Nat Nat Nat where
  name             := auctionReleasePolicy.name
  authorized       := fun sc i out => auctionReleasePolicy.authorized sc.abs i out
  release          := fun sc i out => auctionReleasePolicy.release sc.abs i out
  auth_requires_ok := fun sc i out h => auctionReleasePolicy.auth_requires_ok sc.abs i out h

/-- Concrete observed runner with non-trivial `ObsC = Nat` cycle counts (`bid` = 5, `close` = 12). -/
def concreteAuctionRun : ObservedRun ConcreteAuctionState AuctionIn Nat Nat Empty Nat :=
  fun sc i =>
    match honestAuctionRun sc.abs i with
    | none => none
    | some (sa', out, effs, ()) =>
      let cycles := match i with | .bid _ _ => 5 | .close _ => 12
      some ({ abs := sa', opsCount := sc.opsCount + 1 }, out, effs, cycles)

/-- Non-reflexive `HyperRefines` positive test: `Sc ≠ Sa` and `ObsC = Nat ≠ Unit = ObsA`,
    with distinct cycle counts on distinct public inputs (`bid` = 5 vs `close` = 12),
    cleanly lifting `pos_auction_declassifyingNI` to the concrete implementation! -/
theorem pos_concreteAuction_hyperRefines :
    HyperRefines concreteAuctionRel concreteAuctionContract auctionContract
      concreteAuctionRun honestAuctionRun
      concreteAuctionView auctionView
      concreteAuctionPolicy auctionReleasePolicy where
  refines :=
    { init_sim        := fun sc ⟨hinit, _⟩ => ⟨sc.abs, hinit, rfl⟩
      dom_preserve    := fun _ _ _ _ _ _ _ => trivial
      accept_preserve := fun _ _ _ hr _ _ _ => by subst hr; exact Iff.rfl
      step_sim        := fun _ _ _ sc' _ _ hr _ _ _ ⟨hstep, _⟩ => by
        subst hr; exact ⟨sc'.abs, hstep, rfl⟩ }
  inv_cover      := fun sc _ => ⟨sc.abs, trivial, rfl⟩
  dom_reflect    := fun _ _ _ _ _ _ _ => trivial
  pub_state_fwd  := fun _ _ _ _ h1 h2 hp => by subst h1; subst h2; exact hp
  pub_in_fwd     := fun _ _ hp => hp
  pub_state_back := fun _ _ _ _ h1 h2 hp => by subst h1; subst h2; exact hp
  pub_out_back   := fun _ _ hp => hp
  pub_eff_back   := fun _ _ hp => hp
  auth_iff       := fun _ _ _ _ hr => by subst hr; exact Iff.rfl
  release_fwd    := fun _ _ _ _ _ _ _ _ h1 h2 hrel => by subst h1; subst h2; exact hrel
  run_sim        := by
    intro sc sa i hr _ _ _
    subst hr
    unfold concreteAuctionRun
    cases hrun : honestAuctionRun sc.abs i with
    | none =>
      exact ⟨by simp, fun _ _ _ _ h => by cases h⟩
    | some res =>
      rcases res with ⟨sa', out, effs, obsA⟩
      cases obsA
      refine ⟨by simp, ?_⟩
      intro sc' out' effs' obsC h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, _⟩ := h
      exact ⟨sa', (), rfl, rfl⟩
  paired_obs_sim := by
    intro sc1 sa1 sc2 sa2 i1 i2 sc1' sc2' sa1' sa2' o1 o2 eff1 eff2 obsC1 obsC2 obsA1 obsA2
      h1 h2 _ _ _ _ _ _ _ hpubI _ hrunC1 hrunC2 hrunA1 hrunA2 _
    subst h1; subst h2
    unfold concreteAuctionRun at hrunC1 hrunC2
    rw [hrunA1] at hrunC1
    rw [hrunA2] at hrunC2
    cases obsA1; cases obsA2
    simp only [Option.some.injEq, Prod.mk.injEq] at hrunC1 hrunC2
    cases i1 <;> cases i2
    · exact hrunC1.2.2.2.symm.trans hrunC2.2.2.2
    · simp [concreteAuctionView, auctionView] at hpubI
    · simp [concreteAuctionView, auctionView] at hpubI
    · exact hrunC1.2.2.2.symm.trans hrunC2.2.2.2

/-- Derived concrete `DeclassifyingNI` via `HyperRefines.preserves_declassifyingNI`. -/
theorem pos_concreteAuction_declassifyingNI :
    DeclassifyingNI concreteAuctionContract concreteAuctionRun concreteAuctionView concreteAuctionPolicy :=
  pos_concreteAuction_hyperRefines.preserves_declassifyingNI pos_auction_declassifyingNI

/-- Leaky auction #1: reveals secret `topBid` early in the reply to `bid()`. -/
def earlyReleaseAuctionRun : ObservedRun AuctionState AuctionIn Nat Nat Empty Unit :=
  fun s i =>
    match i with
    | .bid bidder amt =>
      if s.closed = false then
        let s' := if s.topBid < amt then { s with topBid := amt, topBidder := bidder } else s
        some (s', .ok s'.topBid, [], ())
      else some (s, .reject 1, [], ())
    | .close caller => honestAuctionRun s (.close caller)

/-- Releasing secret bid on `bid()` strictly violates `DeclassifyingNI`! -/
theorem neg_auction_early_release :
    ¬ DeclassifyingNI auctionContract earlyReleaseAuctionRun auctionView auctionReleasePolicy := by
  intro hni
  let s1 : AuctionState := { closed := false, owner := 1, topBid := 10, topBidder := 2 }
  let s2 : AuctionState := { closed := false, owner := 1, topBid := 20, topBidder := 3 }
  let inp : AuctionIn := .bid 4 5
  have hrel : auctionReleasePolicy.EffectiveEq s1 inp (.ok 10) s2 inp (.ok 20) :=
    ReleasePolicy.effectiveEq_of_unauth auctionReleasePolicy
      (fun h => by have hc := h.2.1; simp [inp] at hc)
      (fun h => by have hc := h.2.1; simp [inp] at hc)
  have hpair := ((hni s1 s2 inp inp trivial trivial trivial trivial rfl rfl).2
    s1 (.ok 10) [] () s2 (.ok 20) [] () rfl rfl).2.2 hrel
  have hout := hpair.2.1
  simp [auctionView] at hout

/-- Leaky auction #2: reveals secret `topBid` inside the rejection error payload when an
    unauthorized caller attempts `close()`. -/
def rejectReleaseAuctionRun : ObservedRun AuctionState AuctionIn Nat Nat Empty Unit :=
  fun s i =>
    match i with
    | .bid bidder amt => honestAuctionRun s (.bid bidder amt)
    | .close caller =>
      if s.closed = false ∧ caller = s.owner then
        some ({ s with closed := true }, .ok s.topBidder, [], ())
      else
        some (s, .reject s.topBid, [], ())

/-- Releasing secret bid on rejected `close()` strictly violates `DeclassifyingNI`! -/
theorem neg_auction_reject_release :
    ¬ DeclassifyingNI auctionContract rejectReleaseAuctionRun auctionView auctionReleasePolicy := by
  intro hni
  let s1 : AuctionState := { closed := false, owner := 1, topBid := 10, topBidder := 2 }
  let s2 : AuctionState := { closed := false, owner := 1, topBid := 20, topBidder := 3 }
  let inp : AuctionIn := .close 99 -- unauthorized caller!
  have hrel : auctionReleasePolicy.EffectiveEq s1 inp (.reject 10) s2 inp (.reject 20) :=
    ReleasePolicy.effectiveEq_of_reject auctionReleasePolicy s1 s2 inp inp 10 20
  have hpair := ((hni s1 s2 inp inp trivial trivial trivial trivial rfl rfl).2
    s1 (.reject 10) [] () s2 (.reject 20) [] () rfl rfl).2.2 hrel
  have hout := hpair.2.1
  simp [auctionView] at hout

/-- Leaky auction #3: secret-dependent accept/reject oracle on `close(owner)`: accepts with
    `.ok s.topBidder` (authorized, releasing `some topBidder`) iff secret `15 ≤ s.topBid`,
    otherwise rejects with `.reject 2` (unauthorized, releasing `none`). -/
def secretAcceptRejectAuctionRun : ObservedRun AuctionState AuctionIn Nat Nat Empty Unit :=
  fun s i =>
    match i with
    | .bid bidder amt => honestAuctionRun s (.bid bidder amt)
    | .close caller =>
      if s.closed = false ∧ caller = s.owner ∧ 15 ≤ s.topBid then
        some ({ s with closed := true }, .ok s.topBidder, [], ())
      else
        some (s, .reject 2, [], ())

/-- Secret-dependent accept/reject oracle strictly violates `DeclassifyingNI` EVEN THOUGH
    `EffectiveEq` does NOT hold between `.ok 2` (`some 2`) and `.reject 2` (`none`)! -/
theorem neg_auction_secret_accept_reject :
    ¬ DeclassifyingNI auctionContract secretAcceptRejectAuctionRun auctionView auctionReleasePolicy := by
  intro hni
  let s1 : AuctionState := { closed := false, owner := 1, topBid := 20, topBidder := 2 }
  let s2 : AuctionState := { closed := false, owner := 1, topBid := 10, topBidder := 3 }
  let inp : AuctionIn := .close 1
  have hpair := (hni s1 s2 inp inp trivial trivial trivial trivial rfl rfl).2
    { s1 with closed := true } (.ok 2) [] () s2 (.reject 2) [] () rfl rfl
  have hokEq : (Outcome.ok 2 : Outcome Nat Nat).isOk = (Outcome.reject 2 : Outcome Nat Nat).isOk :=
    hpair.1
  cases hokEq

/-! ============================================================================
    NEGATIVE #6: Nonproductive Silent Stutter (`neg_nonproductive_stutter`)
    ============================================================================ -/

def trivialUnitContract : TransitionContract Unit Unit Unit Unit Empty where
  init   := fun _ => True
  dom    := fun _ _ => True
  accept := fun _ _ => True
  step   := fun _ _ s' out effs => s' = () ∧ out = .ok () ∧ effs = []
  inv    := fun _ => True

def selfLoopStutterSys : StutterSystem Nat Unit Unit Unit Empty where
  contract :=
    { init   := fun n => n = 0
      dom    := fun _ _ => True
      accept := fun _ _ => True
      step   := fun n _ n' out effs => n' = n ∧ out = .ok () ∧ effs = []
      inv    := fun _ => True }
  silent     := fun n n' => n' = n
  silent_inv := fun _ _ _ _ => trivial

/-- A silent self-loop violates well-founded `StutterRefines` for ANY relation relating `0` to `()`,
    ANY rank type `α`, ANY order `lt`, and ANY rank function `rank`! -/
theorem neg_nonproductive_stutter {α : Type} (R : Nat → Unit → Prop) (hR0 : R 0 ())
    (lt : α → α → Prop) (rank : Nat → α) :
    ¬ StutterRefines R lt rank selfLoopStutterSys trivialUnitContract :=
  StutterRefines.no_silent_self_loop hR0 trivial trivial rfl

/-! ============================================================================
    NEGATIVE #7: Incompatible, Circular, Vacuous-Supplier & Self-Licensing AG
    ============================================================================ -/

/-- Broken supplier that permits spurious `Committed` replies without prior commit request. -/
def brokenPgSupplierPort : ExternPortContract Nat Unit Bool where
  rank                := 0
  envAssume           := fun _ _ => True
  machGuar            := fun _ _ => True
  assume_replies_only := fun _ _ _ => trivial

/-- Inadmissible port whose environment assumption rejects EVERY inbound reply. -/
def emptyReplyPort : ExternPortContract Nat Unit Bool where
  rank      := 2
  envAssume := fun _ ev =>
    match ev.payload with
    | .inl () => True
    | .inr _  => False
  machGuar            := fun _ _ => True
  assume_replies_only := fun _ _ _ => trivial

/-- Vacuous supplier port whose guarantee is `False` (could previously vacuously discharge
    even an inadmissible consumer!). -/
def vacuousSupplierPort : ExternPortContract Nat Unit Bool where
  rank                := 0
  envAssume           := fun _ _ => True
  machGuar            := fun _ _ => False
  assume_replies_only := fun _ _ _ => trivial

/-- Port-bound causal ranks make circular mutual AG discharge impossible for ANY two ports! -/
theorem neg_circular_ag {K Req Rep : Type} (p1 p2 : ExternPortContract K Req Rep) :
    ¬ (AGDischarges ⟨p1, p2⟩ ∧ AGDischarges ⟨p2, p1⟩) :=
  fun ⟨h12, h21⟩ => ag_acyclic p1 p2 h12 h21

/-- A vacuous supplier (`machGuar := False`) strictly violates `AGDischarges` against BOTH
    an admissible consumer (`workerConsumerPort`) AND an inadmissible consumer (`emptyReplyPort`)! -/
theorem neg_vacuous_supplier_ag :
    ¬ AGDischarges ⟨vacuousSupplierPort, workerConsumerPort⟩ ∧
    ¬ AGDischarges ⟨vacuousSupplierPort, emptyReplyPort⟩ := by
  constructor
  · rintro ⟨_, _, _, hsup, _⟩
    obtain ⟨_, hfalse⟩ := hsup [] 0 () ValidEnvPrefix.nil
    exact hfalse
  · rintro ⟨_, _, _, hsup, _⟩
    obtain ⟨_, hfalse⟩ := hsup [] 0 () ValidEnvPrefix.nil
    exact hfalse

/-- Incompatible supplier guarantee, circular mutual discharge, and inadmissible environments
    ALL strictly violate `AGDischarges`! -/
theorem neg_incompatible_ag :
    ¬ AGDischarges ⟨brokenPgSupplierPort, workerConsumerPort⟩ ∧
    ¬ (AGDischarges ⟨pgSupplierPort, workerConsumerPort⟩ ∧
       AGDischarges ⟨workerConsumerPort, pgSupplierPort⟩) ∧
    ¬ AGDischarges ⟨pgSupplierPort, emptyReplyPort⟩ := by
  refine ⟨?_, neg_circular_ag pgSupplierPort workerConsumerPort, ?_⟩
  · rintro ⟨_, _, _, _, hdis⟩
    have hmem : (⟨42, .inl ()⟩ : PortEvent Nat Unit Bool) ∈ ([] : List (PortEvent Nat Unit Bool)) :=
      hdis [] 42 true trivial
    cases hmem
  · rintro ⟨_, _, ⟨_, hcont⟩, _, _⟩
    obtain ⟨_, hfalse⟩ := hcont [] 0 () ValidEnvPrefix.nil
    exact hfalse

/-! ============================================================================
    NEGATIVE #8: Identical Support ≠ Distribution Refinement (`neg_support_not_measure`)
    ============================================================================ -/

/-- Identical support `{true, false}` with different rational weights `(1/4, 3/4)` vs `(1/2, 1/2)`
    strictly violates `DistRefines`! -/
theorem neg_support_not_measure :
    (∀ b : Bool, 0 < (massAt DistRefines.biasedCoin b).num ↔ 0 < (massAt DistRefines.fairCoin b).num) ∧
    ¬ DistRefines id DistRefines.biasedCoin DistRefines.fairCoin :=
  DistRefines.same_support_not_distRefines

/-! ============================================================================
    NEGATIVE #9: Garden-of-Eden Unreachable Acceptance (`neg_garden_of_eden`)
    ============================================================================ -/

/-- Adversarial Garden-of-Eden contract: `init := (s = 0)`, `inv := True`, `accept := (s = 1)`.
    State `1` satisfies `inv` and `accept`, yet is UNREACHABLE from `init` because every step
    from `0` rejects and stays at `0`! -/
def gardenOfEdenContract : TransitionContract Nat Unit Unit Unit Empty where
  init   := fun s => s = 0
  dom    := fun _ _ => True
  accept := fun s _ => s = 1
  step   := fun s _ s' out effs =>
    effs = [] ∧
    if s = 1 then s' = 1 ∧ out = .ok ()
    else s' = s ∧ out = .reject ()
  inv    := fun _ => True

private theorem gardenOfEden_reachable_zero {s : Nat} (hr : Reachable gardenOfEdenContract s) :
    s = 0 := by
  obtain ⟨s0, rfl, hfrom⟩ := hr
  induction hfrom with
  | refl => rfl
  | step _ _ hstep ih =>
    subst ih
    obtain ⟨_, hbody⟩ := hstep
    simp only [Nat.zero_ne_one, ↓reduceIte] at hbody
    exact hbody.1

/-- Unreachable Garden-of-Eden acceptance strictly violates `NonVacuousContract` and
    `WellFormedContract`! -/
theorem neg_garden_of_eden :
    ¬ NonVacuousContract gardenOfEdenContract ∧
    ¬ WellFormedContract gardenOfEdenContract := by
  have hnv : ¬ NonVacuousContract gardenOfEdenContract := by
    rintro ⟨_, ⟨s, _, _, _, _, hreach, _, hacc, _⟩, _⟩
    have h0 : s = 0 := gardenOfEden_reachable_zero hreach
    have h1 : s = 1 := hacc
    omega
  exact ⟨hnv, fun hwf => hnv hwf.2.2.2.2⟩

/-! ============================================================================
    POSITIVE #5 & NEGATIVE #10: Crash & Recovery Refinement (`CrashRecoveryRefines`)
    ============================================================================ -/

structure CrashAbsState where
  bal    : Nat
  outbox : List Nat
  deriving DecidableEq, Repr

structure CrashConcState where
  durableBal     : Nat
  pendingOut     : List Nat
  ephemeralCache : Nat
  deriving DecidableEq, Repr

def crashRel (sc : CrashConcState) (sa : CrashAbsState) : Prop :=
  sc.durableBal = sa.bal ∧ sc.pendingOut = sa.outbox

def crashAbsContract : TransitionContract CrashAbsState Nat Unit Unit Nat where
  init   := fun s => s.bal = 0 ∧ s.outbox = []
  dom    := fun _ _ => True
  accept := fun _ _ => True
  step   := fun s amt s' out effs =>
    s' = { bal := s.bal + amt, outbox := s.outbox ++ [amt] } ∧
    out = .ok () ∧ effs = [amt]
  inv    := fun _ => True

def crashConcContract : TransitionContract CrashConcState Nat Unit Unit Nat where
  init   := fun s => s.durableBal = 0 ∧ s.pendingOut = [] ∧ s.ephemeralCache = 0
  dom    := fun _ _ => True
  accept := fun _ _ => True
  step   := fun s amt s' out effs =>
    s' = { durableBal := s.durableBal + amt
         , pendingOut := s.pendingOut ++ [amt]
         , ephemeralCache := s.ephemeralCache + 1 } ∧
    out = .ok () ∧ effs = [amt]
  inv    := fun _ => True

def crashAbsDur : DurableSystem CrashAbsState CrashAbsState Nat (List Nat) where
  durableOf := id
  ackOf     := fun s => s.bal
  outboxOf  := fun s => s.outbox
  crashCut  := fun s d => d = s
  recover   := id

def crashConcDur : DurableSystem CrashConcState (Nat × List Nat) Nat (List Nat) where
  durableOf := fun s => (s.durableBal, s.pendingOut)
  ackOf     := fun s => s.durableBal
  outboxOf  := fun s => s.pendingOut
  crashCut  := fun s d => d = (s.durableBal, s.pendingOut)
  recover   := fun d => { durableBal := d.1, pendingOut := d.2, ephemeralCache := 0 }

/-- Positive `CrashRecoveryRefines` test: concrete system persists `(durableBal, pendingOut)`,
    drops `ephemeralCache` on crash, and simulates abstract crash cut & recovery! -/
theorem pos_crash_recovery_refines :
    CrashRecoveryRefines crashRel crashConcContract crashAbsContract crashConcDur crashAbsDur where
  refines :=
    { init_sim := fun sc ⟨hb, ho, _⟩ => ⟨{ bal := 0, outbox := [] }, ⟨rfl, rfl⟩, hb, ho⟩
      dom_preserve := fun _ _ _ _ _ _ _ => trivial
      accept_preserve := fun _ _ _ _ _ _ _ => Iff.rfl
      step_sim := fun sc sa amt sc' out effs ⟨hb, ho⟩ _ _ _ ⟨hs', hout, heff⟩ => by
        subst hs'
        exact ⟨{ bal := sa.bal + amt, outbox := sa.outbox ++ [amt] },
          ⟨rfl, hout, heff⟩, by simp [hb], by simp [ho]⟩ }
  durable_agree          := fun _ _ ⟨hb, ho⟩ _ _ => ⟨hb, ho⟩
  clean_cut_admissible_c := fun _ _ => rfl
  clean_cut_admissible_a := fun _ _ => rfl
  crash_cut_valid        := fun _ _ _ _ => trivial
  recover_sim := by
    intro sc sa dC ⟨hb, ho⟩ _ _ hcutC
    subst hcutC
    exact ⟨sa, rfl, trivial, trivial, ⟨hb, ho⟩, rfl, rfl, rfl, rfl⟩

/-- Adversarial empty-cut durable system (`crashCut := False`). -/
def emptyCutCrashDur : DurableSystem CrashConcState (Nat × List Nat) Nat (List Nat) where
  durableOf := crashConcDur.durableOf
  ackOf     := crashConcDur.ackOf
  outboxOf  := crashConcDur.outboxOf
  crashCut  := fun _ _ => False
  recover   := crashConcDur.recover

/-- Adversarial state-wiping durable system: wipes `durableBal` and `pendingOut` on crash! -/
def wipeCrashDur : DurableSystem CrashConcState (Nat × List Nat) Nat (List Nat) where
  durableOf := crashConcDur.durableOf
  ackOf     := crashConcDur.ackOf
  outboxOf  := crashConcDur.outboxOf
  crashCut  := crashConcDur.crashCut
  recover   := fun _ => { durableBal := 0, pendingOut := [], ephemeralCache := 0 }

/-- Both empty-cut (`crashCut := False`) AND state-wiping recovery strictly violate
    `CrashRecoveryRefines`! -/
theorem neg_crash_wipe_recovery :
    ¬ CrashRecoveryRefines crashRel crashConcContract crashAbsContract emptyCutCrashDur crashAbsDur ∧
    ¬ CrashRecoveryRefines crashRel crashConcContract crashAbsContract wipeCrashDur crashAbsDur := by
  constructor
  · intro hcr
    exact hcr.clean_cut_admissible_c { durableBal := 0, pendingOut := [], ephemeralCache := 0 } trivial
  · intro hcr
    let sc : CrashConcState := { durableBal := 42, pendingOut := [7], ephemeralCache := 3 }
    let sa : CrashAbsState := { bal := 42, outbox := [7] }
    have hcut : wipeCrashDur.crashCut sc (wipeCrashDur.durableOf sc) :=
      hcr.clean_cut_admissible_c sc trivial
    obtain ⟨_, _, _, _, _, hackEq, _, _, _⟩ :=
      hcr.recover_sim sc sa (wipeCrashDur.durableOf sc) ⟨rfl, rfl⟩ trivial trivial hcut
    simp [wipeCrashDur, crashConcDur, sc] at hackEq

/-! ============================================================================
    POSITIVE #6 & NEGATIVE #11: `ContractResourceSafe` via `ResourceExtractor`
    ============================================================================ -/

/-- Simple linear handle vault holding a single handle `h : ResId`:
    swapping with a fresh input handle `newH ≠ oldH` stores `newH` and returns `oldH`;
    providing a colliding handle `newH = oldH` rejects and returns `newH` intact. -/
def vaultExtractor : ResourceExtractor ResId ResId ResId ResId Empty where
  ownedOf     := fun s => [s]
  argsOf      := fun i => [i]
  returnsOf   := fun out => match out with | .ok h => [h] | .reject h => [h]
  transfersOf := fun _ => []
  createdOf   := fun _ _ _ _ _ => []
  destroyedOf := fun _ _ _ _ _ => []

def vaultSwapContract : TransitionContract ResId ResId ResId ResId Empty where
  init   := fun s => s = 1
  dom    := fun s i => s ≠ i
  accept := fun _ _ => True
  step   := fun s i s' out effs =>
    s' = i ∧ out = .ok s ∧ effs = []
  inv    := fun _ => True

/-- Positive `ContractResourceSafe` test via concrete `ResourceExtractor` tying `ownedOf s`
    and `ownedOf s'` across every swap step! -/
theorem pos_contractResourceSafe :
    ContractResourceSafe vaultSwapContract vaultExtractor := by
  constructor
  · intro s i s' out effs _ hdom ⟨hs', hout, heffs⟩
    have hne : s ≠ i := hdom
    subst hs'; subst hout; subst heffs
    have hneSym : s' ≠ s := fun h => hne h.symm
    refine ⟨?_, ?_, ?_⟩
    · simp [ResourceExtractor.flowOf, ResourceFlow.inBag, vaultExtractor, hne]
    · simp [ResourceExtractor.flowOf, ResourceFlow.outBag, vaultExtractor, hneSym]
    · intro r
      simp only [ResourceExtractor.flowOf, vaultExtractor, List.count_nil, Nat.add_zero]
      omega
  · intro _ _ _ _ _ _ _ ⟨_, hcontra, _⟩
    cases hcontra

/-- Broken vault that leaks the previously owned handle `s` (returns `i` instead of `s` while
    also storing `i`, duplicating `i` and dropping `s`)! -/
def leakyVaultContract : TransitionContract ResId ResId ResId ResId Empty where
  init   := fun s => s = 1
  dom    := fun s i => s ≠ i
  accept := fun _ _ => True
  step   := fun _ i s' out effs =>
    s' = i ∧ out = .ok i ∧ effs = []
  inv    := fun _ => True

/-- Negative `ContractResourceSafe` test: dropping an owned handle & duplicating `i` strictly
    violates `ContractResourceSafe` under `vaultExtractor`! -/
theorem neg_contractResourceSafe_leak :
    ¬ ContractResourceSafe leakyVaultContract vaultExtractor := by
  intro hsafe
  have hbal := hsafe.1 1 2 2 (.ok 2) [] trivial (show (1 : ResId) ≠ 2 by decide) ⟨rfl, rfl, rfl⟩
  have hcnt := hbal.2.2 1
  simp [ResourceExtractor.flowOf, vaultExtractor] at hcnt

/-! ============================================================================
    Aggregate Sanity Theorem for `WrelaCI.All` Axiom Closure
    ============================================================================ -/

/-- Proposition bundling every positive and negative PX-11 theorem so a single `#print axioms`
    query over `WrelaCI.All.wrela_all_sanity_check` audits all transitive axioms. -/
def PX11RelationalSanityProp : Prop :=
    -- Positive checks
    WellFormedContract seatsAbsContract ∧
    FrameClosed seatsAbsContract (fun s => s.epoch) ∧
    Refines seatsRel seatsMaskContract seatsAbsContract ∧
    TotalRefines seatsRel seatsMaskContract seatsAbsContract ∧
    FrameClosed seatsMaskContract (fun s => s.epoch) ∧
    WellFormedContract ledgerContract ∧
    Conserves ledgerTotal ledgerContract ∧
    InputFrameClosed ledgerContract ledgerUntouchedFrame ∧
    ViewSummaryRefines (dbspKeyedDerivedView dbspGroupInt) runningSumSummaryState ∧
    byteCodeBiRel.Sound ∧
    rleBiRelContract.Sound ∧
    AGDischarges workerPgConn ∧
    DeclassifyingNI auctionContract honestAuctionRun auctionView auctionReleasePolicy ∧
    HyperRefines concreteAuctionRel concreteAuctionContract auctionContract
      concreteAuctionRun honestAuctionRun
      concreteAuctionView auctionView
      concreteAuctionPolicy auctionReleasePolicy ∧
    DeclassifyingNI concreteAuctionContract concreteAuctionRun concreteAuctionView concreteAuctionPolicy ∧
    CrashRecoveryRefines crashRel crashConcContract crashAbsContract crashConcDur crashAbsDur ∧
    ContractResourceSafe vaultSwapContract vaultExtractor ∧
    -- Negative refutation checks
    ((∀ s : Int, id s = id s) ∧ ¬ Conserves id mintingContract) ∧
    (¬ AcceptIffLaw seatsOverRejectContract ∧
     ¬ Refines seatsRel seatsOverRejectContract seatsAbsContract) ∧
    ¬ InputFrameClosed ledgerOutOfFrameContract ledgerUntouchedFrame ∧
    ¬ Refines Eq reorderedEffImpl orderedEffSpec ∧
    ¬ ResourceBalance dupResourceFlow ∧
    ¬ ResourceBalance mintResourceFlow ∧
    ¬ ResourceBalance lossResourceFlow ∧
    ¬ DeclassifyingNI auctionContract earlyReleaseAuctionRun auctionView auctionReleasePolicy ∧
    ¬ DeclassifyingNI auctionContract rejectReleaseAuctionRun auctionView auctionReleasePolicy ∧
    ¬ DeclassifyingNI auctionContract secretAcceptRejectAuctionRun auctionView auctionReleasePolicy ∧
    ¬ StutterRefines (fun _ _ => True) (· < ·) (fun n => n) selfLoopStutterSys trivialUnitContract ∧
    ¬ (AGDischarges ⟨pgSupplierPort, workerConsumerPort⟩ ∧
       AGDischarges ⟨workerConsumerPort, pgSupplierPort⟩) ∧
    (¬ AGDischarges ⟨vacuousSupplierPort, workerConsumerPort⟩ ∧
     ¬ AGDischarges ⟨vacuousSupplierPort, emptyReplyPort⟩) ∧
    (¬ AGDischarges ⟨brokenPgSupplierPort, workerConsumerPort⟩ ∧
     ¬ (AGDischarges ⟨pgSupplierPort, workerConsumerPort⟩ ∧
        AGDischarges ⟨workerConsumerPort, pgSupplierPort⟩) ∧
     ¬ AGDischarges ⟨pgSupplierPort, emptyReplyPort⟩) ∧
    ¬ DistRefines id DistRefines.biasedCoin DistRefines.fairCoin ∧
    (¬ NonVacuousContract gardenOfEdenContract ∧ ¬ WellFormedContract gardenOfEdenContract) ∧
    (¬ CrashRecoveryRefines crashRel crashConcContract crashAbsContract emptyCutCrashDur crashAbsDur ∧
     ¬ CrashRecoveryRefines crashRel crashConcContract crashAbsContract wipeCrashDur crashAbsDur) ∧
    ¬ ContractResourceSafe leakyVaultContract vaultExtractor

/-- Bundles every positive and negative PX-11 theorem so a single `#print axioms` query
    over `WrelaCI.All.wrela_all_sanity_check` audits all transitive axioms. -/
theorem px11_relational_sanity_check : PX11RelationalSanityProp :=
  ⟨ seatsAbsContract_wellFormed
  , seatsAbsContract_frameClosed
  , seatsMask_refines_seatsAbs
  , seatsMask_totalRefines_seatsAbs
  , seatsMask_frameClosed
  , ledgerContract_wellFormed
  , ledgerContract_conserves
  , ledgerContract_inputFrameClosed
  , runningSum_viewSummaryRefines
  , byteCodeBiRel_sound
  , rleBiRelContract_sound
  , workerPg_agDischarges
  , pos_auction_declassifyingNI
  , pos_concreteAuction_hyperRefines
  , pos_concreteAuction_declassifyingNI
  , pos_crash_recovery_refines
  , pos_contractResourceSafe
  , conserves_strictly_stronger_than_tautology
  , neg_seats_over_reject
  , neg_ledger_out_of_frame
  , neg_reordered_effects
  , neg_resource_dup
  , neg_resource_mint
  , neg_resource_loss
  , neg_auction_early_release
  , neg_auction_reject_release
  , neg_auction_secret_accept_reject
  , neg_nonproductive_stutter (fun _ _ => True) trivial (· < ·) (fun n => n)
  , neg_circular_ag pgSupplierPort workerConsumerPort
  , neg_vacuous_supplier_ag
  , neg_incompatible_ag
  , neg_support_not_measure.2
  , neg_garden_of_eden
  , neg_crash_wipe_recovery
  , neg_contractResourceSafe_leak
  ⟩

end WrelaCI.RelationalTests
