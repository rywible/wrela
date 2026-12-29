/-
  WrelaIRSpecLib: Untrusted Tier 3 target-independent algorithm library and dual-representation
  refinement proofs over `WrelaIR`.

  Design invariants:
  - ZERO target ISA imports (must NOT import `WrelaCore.Isa.Rv64` or `WrelaTargets.Isa.Wasm`).
  - Imports ONLY `WrelaCore.Semantics`, `WrelaCore.Core.RelationalContract`,
    `WrelaCore.Core.Refinement`, `WrelaCore.Core.BoundedValues`, and `WrelaIR`.
  - Byte-for-byte unchanged across RV64 and Wasm lowerings!
  - Contains:
    1. Generic IR-to-`TransitionContract` bridge (`irMachineContract`, `irPureContract`).
    2. ONE identical representation-neutral `seatsAbstractContract` (`Seat < 64`,
       `reserve()` picks `min(free)`, rejects `Full`, `release(s)` frees seat `s`,
       closed frame) AND TWO radically different concrete `WrelaIR` implementations proved
       via `TotalRefines` against that EXACT SAME contract:
       - `seatsBitsetIR` (single-word 64-bit bitmask)
       - `seatsSortedSetIR` (65-word strictly sorted array `[len, s_0, ..., s_{len-1}]`)
       plus cross-representation observational equivalence corollary.
    3. `searchArgminIR`: branchless-`select` minimum-index search (`tie = smallest`),
       proved `searchArgminIR_correct` and `searchArgminIR_refines_argminAbs`.
    4. `fundedLedgerIR`: funded conserving `transfer(src, dst, amt)` over 8 accounts with
       distinct-account/bounds/funds/overflow checks, exact `Int` conservation (`Conserves`),
       closed frame on `k ≠ src, dst`, and audit effect emission on accept (`[]` on reject),
       proved `fundedLedgerIR_refines_ledgerAbs`.
  - Zero `sorry`, zero custom axioms, zero `native_decide` / `bv_decide` / `unsafe` /
    `partial` / `implemented_by` / `Float`.
-/
import WrelaCore.Semantics
import WrelaCore.Core.RelationalContract
import WrelaCore.Core.Refinement
import WrelaCore.Core.BoundedValues
import WrelaIR

set_option genCtorIdx false

namespace WrelaIRSpecLib

open WrelaCore.Semantics
open WrelaCore.Core.RelationalContract
open WrelaCore.Core.Refinement
open WrelaCore.Core.BoundedValues
open WrelaIR

/-! ============================================================================
    1. Generic Evaluation Helpers for `WrelaIR`
    ============================================================================ -/

/-- Convenience simplification lemmas for `evalIRStmt`. -/
@[simp] theorem evalIRStmt_nop (m : IRMode) (st : IRState) :
    evalIRStmt m .nop st = .cont st := rfl

@[simp] theorem evalIRStmt_seq (m : IRMode) (s1 s2 : IRStmt) (st : IRState) :
    evalIRStmt m (.seq s1 s2) st =
      match evalIRStmt m s1 st with
      | .cont st1 => evalIRStmt m s2 st1
      | .halted r => .halted r
      | .fault    => .fault := rfl

@[simp] theorem evalIRStmt_assignConst (m : IRMode) (dst : Slot) (v : U64) (st : IRState) :
    evalIRStmt m (.assignConst dst v) st = .cont (st.setSlot dst v) := rfl

@[simp] theorem evalIRStmt_assignMov (m : IRMode) (dst src : Slot) (st : IRState) :
    evalIRStmt m (.assignMov dst src) st = .cont (st.setSlot dst (st.slots src)) := rfl

@[simp] theorem evalIRStmt_select (m : IRMode) (dst cond tSrc fSrc : Slot) (st : IRState) :
    evalIRStmt m (.select dst cond tSrc fSrc) st =
      .cont (st.setSlot dst (if st.slots cond != 0#64 then st.slots tSrc else st.slots fSrc)) := rfl

@[simp] theorem evalIRStmt_returnOk_pure (v : Slot) (st : IRState) :
    evalIRStmt .pure (.returnOk v) st =
      .halted { status := 1#64, reply := st.slots v, state := st } := rfl

@[simp] theorem evalIRStmt_returnOk_machine (v : Slot) (st : IRState) :
    evalIRStmt .machine (.returnOk v) st =
      .halted { status := 1#64, reply := st.slots v, state := st } := rfl

@[simp] theorem evalIRStmt_returnReject_machine (e : Slot) (st : IRState) :
    evalIRStmt .machine (.returnReject e) st =
      .halted { status := 0#64, reply := st.slots e, state := st } := rfl

theorem evalIRStmt_loadWord_ok (m : IRMode) (dst : Slot) (buf : IRMemBuf) (idx : Slot)
    (st : IRState) (hk : (st.slots idx).toNat < MAX_ARRAY_LEN) :
    evalIRStmt m (.loadWord dst buf idx) st =
      .cont (st.setSlot dst (st.readBuf buf (st.slots idx).toNat)) := by
  unfold evalIRStmt
  simp [hk]

theorem evalIRStmt_storeWord_ok (m : IRMode) (buf : IRWriteBuf) (idx val : Slot)
    (st : IRState) (hk : (st.slots idx).toNat < MAX_ARRAY_LEN) :
    evalIRStmt m (.storeWord buf idx val) st =
      .cont (st.writeBuf buf (st.slots idx).toNat (st.slots val)) := by
  unfold evalIRStmt
  simp [hk]

theorem evalIRStmt_emitEffect_ok (m : IRMode) (tag a0 a1 a2 : Slot) (st : IRState)
    (he : st.effects.length < MAX_EFFECTS) :
    evalIRStmt m (.emitEffect tag a0 a1 a2) st =
      .cont (st.pushEffect
        { tag := st.slots tag, arg0 := st.slots a0, arg1 := st.slots a1, arg2 := st.slots a2 }) := by
  unfold evalIRStmt
  simp [he]

theorem evalIRStmt_assignBinOp_some (m : IRMode) (dst : Slot) (op : IRBinOp) (lhs rhs : Slot)
    (st : IRState) {v : U64} (hv : evalIRBinOp op (st.slots lhs) (st.slots rhs) = some v) :
    evalIRStmt m (.assignBinOp dst op lhs rhs) st = .cont (st.setSlot dst v) := by
  unfold evalIRStmt
  simp [hv]

theorem evalIRStmt_ifThenElse_true (m : IRMode) (cond : Slot) (t e : IRStmt) (st : IRState)
    (hc : (st.slots cond != 0#64) = true) :
    evalIRStmt m (.ifThenElse cond t e) st = evalIRStmt m t st := by
  simp only [evalIRStmt, hc, ↓reduceIte]

theorem evalIRStmt_ifThenElse_false (m : IRMode) (cond : Slot) (t e : IRStmt) (st : IRState)
    (hc : (st.slots cond != 0#64) = false) :
    evalIRStmt m (.ifThenElse cond t e) st = evalIRStmt m e st := by
  simp only [evalIRStmt, hc, Bool.false_eq_true, ↓reduceIte]

@[simp] theorem evalIRStmt_whileLoop (m : IRMode) (bound : Nat) (cond : Slot) (body : IRStmt)
    (st : IRState) :
    evalIRStmt m (.whileLoop bound cond body) st = evalIRStmt.evalWhile m bound cond body st := rfl

theorem evalWhile_false (m : IRMode) (fuel : Nat) (cond : Slot) (body : IRStmt) (st : IRState)
    (hc : (st.slots cond != 0#64) = false) :
    evalIRStmt.evalWhile m fuel cond body st = .cont st := by
  cases fuel <;> simp only [evalIRStmt.evalWhile, evalWhileFuel, hc, Bool.false_eq_true, ↓reduceIte]

theorem evalWhile_true_succ (m : IRMode) (fuel : Nat) (cond : Slot) (body : IRStmt) (st : IRState)
    (hc : (st.slots cond != 0#64) = true) :
    evalIRStmt.evalWhile m (fuel + 1) cond body st =
      match evalIRStmt m body st with
      | .cont st1 => evalIRStmt.evalWhile m fuel cond body st1
      | .halted r => .halted r
      | .fault    => .fault := by
  simp only [evalIRStmt.evalWhile, evalWhileFuel, hc, ↓reduceIte]
  rfl

@[simp] theorem IRState.slots_writeBuf (st : IRState) (b : IRWriteBuf) (k : Nat) (v : U64) :
    (st.writeBuf b k v).slots = st.slots := by cases b <;> rfl
@[simp] theorem IRState.inMem_writeBuf (st : IRState) (b : IRWriteBuf) (k : Nat) (v : U64) :
    (st.writeBuf b k v).inMem = st.inMem := by cases b <;> rfl
@[simp] theorem IRState.effects_writeBuf (st : IRState) (b : IRWriteBuf) (k : Nat) (v : U64) :
    (st.writeBuf b k v).effects = st.effects := by cases b <;> rfl
@[simp] theorem IRState.outMem_setSlot (st : IRState) (s : Slot) (v : U64) :
    (st.setSlot s v).outMem = st.outMem := rfl
@[simp] theorem IRState.inMem_setSlot (st : IRState) (s : Slot) (v : U64) :
    (st.setSlot s v).inMem = st.inMem := rfl
@[simp] theorem IRState.effects_setSlot (st : IRState) (s : Slot) (v : U64) :
    (st.setSlot s v).effects = st.effects := rfl
@[simp] theorem IRState.slots_pushEffect (st : IRState) (eff : EffectRecord) :
    (st.pushEffect eff).slots = st.slots := rfl
@[simp] theorem IRState.outMem_pushEffect (st : IRState) (eff : EffectRecord) :
    (st.pushEffect eff).outMem = st.outMem := rfl

/-- List helper: `xs.getD k d = xs[k]` when `k < xs.length`. -/
theorem list_getD_eq_getElem {α : Type} (xs : List α) (d : α) {k : Nat} (hk : k < xs.length) :
    xs.getD k d = xs[k]'hk := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl

/-- List helper: `xs.getD k d = d` when `xs.length ≤ k`. -/
theorem list_getD_eq_default {α : Type} (xs : List α) (d : α) {k : Nat} (hk : xs.length ≤ k) :
    xs.getD k d = d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hk]; rfl

/-- BitVec helper: `BitVec.ofNat 64 k` round-trips for `k < 2^64`. -/
theorem bv64_toNat_ofNat_lt {k : Nat} (hk : k < 2 ^ 64) : (BitVec.ofNat 64 k).toNat = k := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]

/-- BitVec helper: `BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b)`. -/
theorem bv64_ofNat_add (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod]

/-- BitVec helper: `BitVec.ult (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)` for small naturals. -/
theorem bv64_ult_ofNat (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ult (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  unfold BitVec.ult
  rw [bv64_toNat_ofNat_lt ha, bv64_toNat_ofNat_lt hb]

/-- BitVec helper: `readIROutWords` has length `count`. -/
@[simp] theorem readIROutWords_length (st : IRState) (count : Nat) :
    (readIROutWords st count).length = count := by
  simp [readIROutWords]

/-- BitVec helper: element `k` of `readIROutWords st count`. -/
theorem readIROutWords_getElem (st : IRState) (count k : Nat) (hk : k < count) :
    (readIROutWords st count)[k]'(by simp [hk]) = st.outMem k := by
  simp [readIROutWords]

theorem readIROutWords_getD (st : IRState) (count k : Nat) (hk : k < count) :
    (readIROutWords st count).getD k 0#64 = st.outMem k := by
  have hlen : k < (readIROutWords st count).length := by simp [hk]
  rw [list_getD_eq_getElem _ _ hlen]
  exact readIROutWords_getElem st count k hk

/-! ============================================================================
    2. Representation-Neutral Abstract `seats` Contract (`seatsAbstractContract`)
    ============================================================================ -/

/-- Seat identifier `< 64`. -/
abbrev Seat := Fin 64

/-- Representation-neutral mathematical set of taken seats (`Fin 64 → Bool`). -/
abbrev SeatSet := Seat → Bool

namespace SeatSet

def empty : SeatSet := fun _ => false

def hasFree (s : SeatSet) : Prop := ∃ k : Seat, s k = false

def isMinFree (s : SeatSet) (r : Seat) : Prop :=
  s r = false ∧ ∀ j : Seat, j.val < r.val → s j = true

def insert (s : SeatSet) (r : Seat) : SeatSet :=
  fun k => if k = r then true else s k

def erase (s : SeatSet) (r : Seat) : SeatSet :=
  fun k => if k = r then false else s k

theorem isMinFree_unique {s : SeatSet} {r1 r2 : Seat}
    (h1 : s.isMinFree r1) (h2 : s.isMinFree r2) : r1 = r2 := by
  apply Fin.ext
  by_cases hlt : r1.val < r2.val
  · have ht := h2.2 r1 hlt
    rw [h1.1] at ht; cases ht
  · by_cases hgt : r2.val < r1.val
    · have ht := h1.2 r2 hgt
      rw [h2.1] at ht; cases ht
    · omega

/-- Every non-full `SeatSet` has an exact minimum free seat (constructive scan). -/
noncomputable def findMinFreeAux (s : SeatSet) : (rem k : Nat) → k + rem = 64 → Option Seat
  | 0, _, _ => none
  | rem + 1, k, hsum =>
      let idx : Seat := ⟨k, by omega⟩
      if s idx = false then some idx
      else findMinFreeAux s rem (k + 1) (by omega)

theorem findMinFreeAux_spec (s : SeatSet) :
    ∀ (rem k : Nat) (hsum : k + rem = 64),
      (∀ j : Seat, j.val < k → s j = true) →
      (match findMinFreeAux s rem k hsum with
       | some r => s.isMinFree r
       | none   => ∀ j : Seat, s j = true)
  | 0, k, hsum, hprev => by
      simp only [findMinFreeAux]
      intro j; exact hprev j (by have := j.isLt; omega)
  | rem + 1, k, hsum, hprev => by
      simp only [findMinFreeAux]
      by_cases hfree : s ⟨k, by omega⟩ = false
      · simp only [hfree, ↓reduceIte]
        exact ⟨hfree, hprev⟩
      · simp only [hfree]
        have htrue : s ⟨k, by omega⟩ = true := by
          cases hv : s ⟨k, by omega⟩ with
          | true => rfl
          | false => exact absurd hv hfree
        apply findMinFreeAux_spec s rem (k + 1) (by omega)
        intro j hj
        by_cases hjk : j.val < k
        · exact hprev j hjk
        · have hjeq : j = ⟨k, by omega⟩ := Fin.ext (show j.val = k by omega)
          rw [hjeq]; exact htrue

theorem exists_minFree_of_hasFree {s : SeatSet} (hf : s.hasFree) :
    ∃ r : Seat, s.isMinFree r := by
  have hspec := findMinFreeAux_spec s 64 0 rfl (fun j hj => by omega)
  cases h : findMinFreeAux s 64 0 rfl with
  | some r => rw [h] at hspec; exact ⟨r, hspec⟩
  | none =>
      rw [h] at hspec
      obtain ⟨k, hk⟩ := hf
      rw [hspec k] at hk; cases hk

theorem insert_frame (s : SeatSet) (r k : Seat) (hne : k ≠ r) :
    s.insert r k = s k := by
  simp [SeatSet.insert, hne]

theorem erase_frame (s : SeatSet) (r k : Seat) (hne : k ≠ r) :
    s.erase r k = s k := by
  simp [SeatSet.erase, hne]

end SeatSet

/-- Commands accepted by the abstract `seats` machine. -/
inductive SeatsInput where
  | reserve
  | release (seat : Seat)

def SeatsInput.ctorIdx : SeatsInput → Nat
  | .reserve   => 0
  | .release _ => 1

deriving instance DecidableEq, BEq, Repr for SeatsInput

/-- Rejection error domain of the abstract `seats` machine. -/
inductive SeatsErr where
  | full

def SeatsErr.ctorIdx : SeatsErr → Nat
  | .full => 0

deriving instance DecidableEq, BEq, Repr for SeatsErr

/-- Canonical ABI encoding of a `SeatsInput` into `(cmd, a0, a1, a2)`. -/
def SeatsInput.toCmdArgs : SeatsInput → U64 × U64 × U64 × U64
  | .reserve   => (0#64, 0#64, 0#64, 0#64)
  | .release s => (1#64, BitVec.ofNat 64 s.val, 0#64, 0#64)

/-- Decode raw IR machine `(status, reply)` into `Outcome U64 SeatsErr`. -/
def decodeSeatsOutcome (status reply : U64) : Outcome U64 SeatsErr :=
  if status == 1#64 then .ok reply else .reject .full

/-- ONE identical representation-neutral abstract contract for `seats`:
    - `init`: empty `SeatSet`
    - `reserve()`: accepts iff a free seat exists; picks exact `min(free)`, inserts it,
      leaves all other seats untouched, emits `[]`; rejects `Full` preserving state and `[]`.
    - `release(s)`: always accepts, removes `s`, leaves all other seats untouched, returns `0#64`,
      emits `[]`. -/
def seatsAbstractContract : TransitionContract SeatSet SeatsInput U64 SeatsErr EffectRecord where
  init   := fun s => s = SeatSet.empty
  inv    := fun _ => True
  dom    := fun _ _ => True
  accept := fun s i =>
    match i with
    | .reserve   => s.hasFree
    | .release _ => True
  step := fun s i s' out effs =>
    match i with
    | .reserve =>
        (∃ r : Seat, s.isMinFree r ∧ s' = s.insert r ∧
          out = .ok (BitVec.ofNat 64 r.val) ∧ effs = []) ∨
        (¬ s.hasFree ∧ s' = s ∧ out = .reject .full ∧ effs = [])
    | .release k =>
        s' = s.erase k ∧ out = .ok 0#64 ∧ effs = []

/-- Closed-frame theorem for `seatsAbstractContract`:
    - `reserve` modifies ONLY the returned minimum free seat (or nothing on `Full`).
    - `release k` modifies ONLY seat `k`. -/
theorem seatsAbstractContract_closedFrame :
    ∀ s i s' out effs,
      seatsAbstractContract.step s i s' out effs →
      match i with
      | .reserve =>
          (∃ r : Seat, out = .ok (BitVec.ofNat 64 r.val) ∧
            ∀ k : Seat, k ≠ r → s' k = s k) ∨
          (out = .reject .full ∧ s' = s)
      | .release r =>
          ∀ k : Seat, k ≠ r → s' k = s k := by
  intro s i s' out effs hstep
  cases i with
  | reserve =>
      rcases hstep with ⟨r, _, rfl, rfl, _⟩ | ⟨_, rfl, rfl, _⟩
      · left; exact ⟨r, rfl, fun k hne => SeatSet.insert_frame s r k hne⟩
      · right; exact ⟨rfl, rfl⟩
  | release r =>
      obtain ⟨rfl, _, _⟩ := hstep
      exact fun k hne => SeatSet.erase_frame s r k hne

theorem seatsAbstractContract_wellFormed : WellFormedContract seatsAbstractContract := by
  have hinv : InvPreserved seatsAbstractContract :=
    ⟨fun _ _ => trivial, fun _ _ _ _ _ _ _ _ => trivial⟩
  have hacc : AcceptIffLaw seatsAbstractContract := by
    intro s i s' out effs _ _ hstep
    cases i with
    | reserve =>
        rcases hstep with ⟨r, hmin, _, rfl, _⟩ | ⟨hnf, _, rfl, _⟩
        · exact ⟨fun _ => ⟨r, hmin.1⟩, fun _ => rfl⟩
        · exact ⟨fun h => (by cases h), fun hf => absurd hf hnf⟩
    | release k =>
        obtain ⟨_, rfl, _⟩ := hstep
        exact ⟨fun _ => trivial, fun _ => rfl⟩
  have htot : TotalOnDomain seatsAbstractContract := by
    intro s i _ _
    cases i with
    | reserve =>
        by_cases hf : s.hasFree
        · obtain ⟨r, hmin⟩ := SeatSet.exists_minFree_of_hasFree hf
          exact ⟨s.insert r, .ok (BitVec.ofNat 64 r.val), [], Or.inl ⟨r, hmin, rfl, rfl, rfl⟩⟩
        · exact ⟨s, .reject .full, [], Or.inr ⟨hf, rfl, rfl, rfl⟩⟩
    | release k =>
        exact ⟨s.erase k, .ok 0#64, [], rfl, rfl, rfl⟩
  have hrej : RejectPreservesLaw seatsAbstractContract := by
    intro s i s' e effs _ _ hstep
    cases i with
    | reserve =>
        rcases hstep with ⟨_, _, _, h, _⟩ | ⟨_, hs', _, heffs⟩
        · cases h
        · exact ⟨hs', heffs⟩
    | release k =>
        obtain ⟨_, h, _⟩ := hstep; cases h
  have hnv : NonVacuousContract seatsAbstractContract :=
    nonVacuous_of_laws hinv htot hacc
      ⟨SeatSet.empty, rfl⟩
      ⟨SeatSet.empty, .reserve, ⟨SeatSet.empty, rfl, ReachableFrom.refl _⟩, trivial,
        ⟨⟨0, by decide⟩, rfl⟩⟩
  exact ⟨hinv, hacc, htot, hrej, hnv⟩

theorem seatsAbstractContract_deterministic : DeterministicContract seatsAbstractContract := by
  intro s i s1 o1 e1 s2 o2 e2 _ _ h1 h2
  cases i with
  | reserve =>
      rcases h1 with ⟨r1, hm1, rfl, rfl, rfl⟩ | ⟨hn1, rfl, rfl, rfl⟩
      · rcases h2 with ⟨r2, hm2, rfl, rfl, rfl⟩ | ⟨hn2, _, _, _⟩
        · have heq := SeatSet.isMinFree_unique hm1 hm2
          subst heq; exact ⟨rfl, rfl, rfl⟩
        · exact absurd ⟨r1, hm1.1⟩ hn2
      · rcases h2 with ⟨r2, hm2, _, _, _⟩ | ⟨_, rfl, rfl, rfl⟩
        · exact absurd ⟨r2, hm2.1⟩ hn1
        · exact ⟨rfl, rfl, rfl⟩
  | release k =>
      obtain ⟨rfl, rfl, rfl⟩ := h1
      obtain ⟨rfl, rfl, rfl⟩ := h2
      exact ⟨rfl, rfl, rfl⟩

/-! ============================================================================
    3. Concrete IR Implementation #1: `seatsBitsetIR` (Single-Word U64 Bitmask)
    ============================================================================ -/

/-- `WrelaIR` program implementing `seats` with a single 64-bit bitmask (`outWords = 1`).
    - `cmd = 0`: scan bits `0..63` for the lowest 0 bit, set it, return `k`; if full, reject `1`.
    - `cmd = 1`: clear bit `a0`, return `0`. -/
noncomputable def seatsBitsetIR : IRProg where
  name       := "seats_bitset"
  mode       := .machine
  outWords   := 1
  maxEffects := 0
  body := .seqList
    [ .assignConst 5 0#64
    , .assignConst 6 1#64
    , .loadWord 7 .inBuf 5
    , .assignBinOp 8 .eq 1 5
    , .ifThenElse 8
        -- reserve()
        (.seqList
          [ .assignConst 9 0#64
          , .assignConst 10 64#64
          , .assignBinOp 11 .ult 9 10
          , .whileLoop 64 11
              (.seqList
                [ .assignBinOp 12 .shr 7 9
                , .assignBinOp 12 .bitAnd 12 6
                , .assignBinOp 13 .eq 12 5
                , .ifThenElse 13
                    (.seqList
                      [ .assignBinOp 12 .shl 6 9
                      , .assignBinOp 7 .bitOr 7 12
                      , .storeWord .outBuf 5 7
                      , .returnOk 9
                      ])
                    .nop
                , .assignBinOp 9 .add 9 6
                , .assignBinOp 11 .ult 9 10
                ])
          , .storeWord .outBuf 5 7
          , .returnReject 6
          ])
        -- release(a0)
        (.seqList
          [ .assignConst 14 0xffffffffffffffff#64
          , .assignBinOp 12 .shl 6 2
          , .assignBinOp 12 .bitXor 12 14
          , .assignBinOp 7 .bitAnd 7 12
          , .storeWord .outBuf 5 7
          , .returnOk 5
          ])
    ]

theorem seatsBitsetIR_wf : seatsBitsetIR.wf :=
  ⟨IRStmt.wfSlots_of_bool (by decide), by decide, by decide⟩

/-- Helper: bit test `((mask >>> k) &&& 1#64) == 0#64` iff `mask.getLsbD k = false`. -/
private theorem bitTest_eq_zero_iff (mask : U64) (k : Nat) (hk : k < 64) :
    (((mask >>> (k % 64)) &&& 1#64) == 0#64) = !(mask.getLsbD k) := by
  have hmod : k % 64 = k := Nat.mod_eq_of_lt hk
  rw [hmod]
  have hlsb : ((mask >>> k) &&& 1#64).toNat = if mask.getLsbD k then 1 else 0 := by
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight]
    have h1 : (1#64 : U64).toNat = 1 := rfl
    rw [h1, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
    have hget : mask.getLsbD k = ((mask.toNat / 2 ^ k) % 2 == 1) := by
      change Nat.testBit mask.toNat k = _
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
    rw [hget]
    cases hbit : (mask.toNat / 2 ^ k) % 2 with
    | zero => simp
    | succ n =>
        have hlt : (mask.toNat / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
        have hn : n = 0 := by omega
        subst hn; simp
  cases h : mask.getLsbD k with
  | false =>
      simp only [h, Bool.false_eq_true, ↓reduceIte] at hlsb
      have heq : ((mask >>> k) &&& 1#64) = 0#64 := BitVec.eq_of_toNat_eq hlsb
      rw [heq]; rfl
  | true =>
      simp only [h, ↓reduceIte] at hlsb
      have hne : ((mask >>> k) &&& 1#64) ≠ 0#64 := by
        intro heq; rw [heq] at hlsb; cases hlsb
      rw [beq_false_of_ne hne]; rfl

/-- Helper: setting bit `k` (`mask ||| (1#64 <<< k)`). -/
private theorem getLsbD_setBit_u64 (mask : U64) (k j : Nat) (hk : k < 64) (hj : j < 64) :
    (mask ||| (1#64 <<< (k % 64))).getLsbD j = if j = k then true else mask.getLsbD j := by
  have hmod : k % 64 = k := Nat.mod_eq_of_lt hk
  rw [hmod, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  by_cases hjk : j = k
  · subst hjk; simp [hj]
  · simp only [hjk, ↓reduceIte]
    by_cases hle : k ≤ j
    · have hpos : j - k ≠ 0 := by omega
      have h1 : (1#64 : U64).getLsbD (j - k) = false := by
        change Nat.testBit 1 (j - k) = false
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hpow : 2 ^ (j - k) ≥ 2 := Nat.le_self_pow hpos 2
        have hdiv : 1 / 2 ^ (j - k) = 0 := Nat.div_eq_of_lt (by omega)
        rw [hdiv]; rfl
      simp [hj, h1]
    · simp [hj, show ¬ (k ≤ j) by omega]

/-- Helper: clearing bit `k` (`mask &&& ((1#64 <<< k) ^^^ 0xffff_ffff_ffff_ffff#64)`). -/
private theorem getLsbD_clearBit_u64 (mask : U64) (k j : Nat) (hk : k < 64) (hj : j < 64) :
    (mask &&& ((1#64 <<< (k % 64)) ^^^ 0xffffffffffffffff#64)).getLsbD j =
      if j = k then false else mask.getLsbD j := by
  have hmod : k % 64 = k := Nat.mod_eq_of_lt hk
  rw [hmod, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft]
  have hall : (0xffffffffffffffff#64 : U64).getLsbD j = true := by
    have heq : (0xffffffffffffffff#64 : U64) = BitVec.allOnes 64 := rfl
    rw [heq, BitVec.getLsbD_allOnes]; exact decide_eq_true hj
  rw [hall]
  by_cases hjk : j = k
  · subst hjk; simp [hj]
  · simp only [hjk, ↓reduceIte]
    by_cases hle : k ≤ j
    · have hpos : j - k ≠ 0 := by omega
      have h1 : (1#64 : U64).getLsbD (j - k) = false := by
        change Nat.testBit 1 (j - k) = false
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hpow : 2 ^ (j - k) ≥ 2 := Nat.le_self_pow hpos 2
        have hdiv : 1 / 2 ^ (j - k) = 0 := Nat.div_eq_of_lt (by omega)
        rw [hdiv]; rfl
      simp [hj, h1]
    · have hlt : j < k := by omega
      simp [hj, hlt]

/-- Denotation of a 1-word bitset state into `SeatSet`. -/
def bitsetDenotes (mask : U64) : SeatSet :=
  fun k => mask.getLsbD k.val

/-- Abstraction relation linking concrete 1-word bitset states (`List U64`) to `SeatSet`. -/
def R_bitset (sc : List U64) (sa : SeatSet) : Prop :=
  ∃ mask : U64, sc = [mask] ∧ sa = bitsetDenotes mask

/-- Core inductive loop proof for `seatsBitsetIR`'s bit-scan `whileLoop`. -/
private theorem seatsBitset_scan_spec (mask : U64) :
    ∀ (rem k : Nat) (st : IRState),
      k + rem = 64 →
      st.slots 5 = 0#64 →
      st.slots 6 = 1#64 →
      st.slots 7 = mask →
      st.slots 9 = BitVec.ofNat 64 k →
      st.slots 10 = 64#64 →
      st.slots 11 = (if k < 64 then 1#64 else 0#64) →
      st.effects = [] →
      (∀ j : Seat, j.val < k → mask.getLsbD j.val = true) →
      (∃ r : Seat, (bitsetDenotes mask).isMinFree r ∧
        ∃ st',
          evalIRStmt.evalWhile .machine rem 11
            (.seqList
              [ .assignBinOp 12 .shr 7 9
              , .assignBinOp 12 .bitAnd 12 6
              , .assignBinOp 13 .eq 12 5
              , .ifThenElse 13
                  (.seqList
                    [ .assignBinOp 12 .shl 6 9
                    , .assignBinOp 7 .bitOr 7 12
                    , .storeWord .outBuf 5 7
                    , .returnOk 9
                    ])
                  .nop
              , .assignBinOp 9 .add 9 6
              , .assignBinOp 11 .ult 9 10
              ]) st =
            .halted { status := 1#64, reply := BitVec.ofNat 64 r.val, state := st' } ∧
          st'.outMem 0 = (mask ||| (1#64 <<< r.val)) ∧
          st'.effects = []) ∨
      ((∀ j : Seat, mask.getLsbD j.val = true) ∧
        ∃ st',
          evalIRStmt.evalWhile .machine rem 11
            (.seqList
              [ .assignBinOp 12 .shr 7 9
              , .assignBinOp 12 .bitAnd 12 6
              , .assignBinOp 13 .eq 12 5
              , .ifThenElse 13
                  (.seqList
                    [ .assignBinOp 12 .shl 6 9
                    , .assignBinOp 7 .bitOr 7 12
                    , .storeWord .outBuf 5 7
                    , .returnOk 9
                    ])
                  .nop
              , .assignBinOp 9 .add 9 6
              , .assignBinOp 11 .ult 9 10
              ]) st = .cont st' ∧
          st'.slots 5 = 0#64 ∧
          st'.slots 6 = 1#64 ∧
          st'.slots 7 = mask ∧
          st'.effects = [])
  | 0, k, st, hsum, hs5, hs6, hs7, _, _, hs11, heff, hprev => by
      have hk64 : k = 64 := by omega
      subst hk64
      right
      refine ⟨fun j => hprev j j.isLt, st, ?_, hs5, hs6, hs7, heff⟩
      have hcond : (st.slots 11 != 0#64) = false := by simp [hs11]
      exact evalWhile_false .machine 0 11 _ st hcond
  | rem + 1, k, st, hsum, hs5, hs6, hs7, hs9, hs10, hs11, heff, hprev => by
      have hklt : k < 64 := by omega
      have hcond : (st.slots 11 != 0#64) = true := by simp [hs11, hklt]
      rw [evalWhile_true_succ _ rem _ _ st hcond]
      have hk_nat : (BitVec.ofNat 64 k).toNat = k := bv64_toNat_ofNat_lt (by omega)
      have htest := bitTest_eq_zero_iff mask k hklt
      cases hbit : mask.getLsbD k with
      | false =>
          left
          refine ⟨⟨k, hklt⟩, ⟨hbit, hprev⟩, ?_⟩
          have htestT : (((mask >>> (k % 64)) &&& 1#64) == 0#64) = true := by
            rw [htest, hbit]; rfl
          have hmodk : k % 64 = k := Nat.mod_eq_of_lt hklt
          let stOut := (((((st.setSlot 12 (mask >>> (k % 64))).setSlot 12
            ((mask >>> (k % 64)) &&& 1#64)).setSlot 13 1#64).setSlot 12
            (1#64 <<< (k % 64))).setSlot 7 (mask ||| (1#64 <<< (k % 64)))).writeBuf
            .outBuf 0 (mask ||| (1#64 <<< (k % 64)))
          refine ⟨stOut, ?_, ?_, by simp [stOut, heff]⟩
          · simp only [IRStmt.seqList, evalIRStmt_seq]
            rw [evalIRStmt_assignBinOp_some _ _ _ _ _ _
              (show evalIRBinOp .shr (st.slots 7) (st.slots 9) = some (mask >>> (k % 64)) by
                simp [evalIRBinOp, hs7, hs9, hk_nat])]
            dsimp only
            rw [evalIRStmt_assignBinOp_some _ _ _ _ _ _
              (show evalIRBinOp .bitAnd _ _ = some ((mask >>> (k % 64)) &&& 1#64) by
                simp [evalIRBinOp, hs6])]
            dsimp only
            rw [evalIRStmt_assignBinOp_some _ _ _ _ _ _
              (show evalIRBinOp .eq _ _ = some 1#64 by
                simp only [evalIRBinOp, IRState.setSlot_same, IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 12), hs5, htestT, ↓reduceIte])]
            dsimp only
            rw [evalIRStmt_ifThenElse_true _ _ _ _ _ (by simp)]
            simp only [evalIRStmt_seq]
            rw [evalIRStmt_assignBinOp_some _ _ _ _ _ _
              (show evalIRBinOp .shl _ _ = some (1#64 <<< (k % 64)) by
                simp [evalIRBinOp, hs6, hs9, hk_nat])]
            dsimp only
            rw [evalIRStmt_assignBinOp_some _ _ _ _ _ _
              (show evalIRBinOp .bitOr _ _ = some (mask ||| (1#64 <<< (k % 64))) by
                simp [evalIRBinOp, hs7])]
            dsimp only
            rw [evalIRStmt_storeWord_ok _ _ _ _ _ (by simp [hs5]; decide)]
            dsimp only
            simp [evalIRStmt_returnOk_machine, hs9, hs5, stOut]
          · simp [stOut, IRState.writeBuf, hmodk]
      | true =>
          have htestF : (((mask >>> (k % 64)) &&& 1#64) == 0#64) = false := by
            rw [htest, hbit]; rfl
          have hultNext : BitVec.ult (BitVec.ofNat 64 (k + 1)) 64#64 = decide (k + 1 < 64) :=
            bv64_ult_ofNat (k + 1) 64 (by omega) (by decide)
          have hstepBody :
              evalIRStmt .machine
                (.seqList
                  [ .assignBinOp 12 .shr 7 9
                  , .assignBinOp 12 .bitAnd 12 6
                  , .assignBinOp 13 .eq 12 5
                  , .ifThenElse 13
                      (.seqList
                        [ .assignBinOp 12 .shl 6 9
                        , .assignBinOp 7 .bitOr 7 12
                        , .storeWord .outBuf 5 7
                        , .returnOk 9
                        ])
                      .nop
                  , .assignBinOp 9 .add 9 6
                  , .assignBinOp 11 .ult 9 10
                  ]) st =
              .cont (((((st.setSlot 12 (mask >>> (k % 64))).setSlot 12
                        ((mask >>> (k % 64)) &&& 1#64)).setSlot 13 0#64).setSlot 9
                        (BitVec.ofNat 64 (k + 1))).setSlot 11 (if k + 1 < 64 then 1#64 else 0#64)) := by
            simp only [IRStmt.seqList, evalIRStmt_seq]
            rw [evalIRStmt_assignBinOp_some _ _ _ _ _ _
              (show evalIRBinOp .shr (st.slots 7) (st.slots 9) = some (mask >>> (k % 64)) by
                simp [evalIRBinOp, hs7, hs9, hk_nat])]
            dsimp only
            rw [evalIRStmt_assignBinOp_some _ _ _ _ _ _
              (show evalIRBinOp .bitAnd _ _ = some ((mask >>> (k % 64)) &&& 1#64) by
                simp [evalIRBinOp, hs6])]
            dsimp only
            rw [evalIRStmt_assignBinOp_some _ _ _ _ _ _
              (show evalIRBinOp .eq _ _ = some 0#64 by
                simp only [evalIRBinOp, IRState.setSlot_same, IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 12), hs5, htestF, Bool.false_eq_true, ↓reduceIte])]
            dsimp only
            rw [evalIRStmt_ifThenElse_false _ _ _ _ _ (by simp)]
            simp only [evalIRStmt_nop]
            rw [evalIRStmt_assignBinOp_some _ _ _ _ _ _
              (show evalIRBinOp .add _ _ = some (BitVec.ofNat 64 (k + 1)) by
                simp [evalIRBinOp, hs9, hs6, bv64_ofNat_add])]
            dsimp only
            rw [evalIRStmt_assignBinOp_some _ _ _ _ _ _
              (show evalIRBinOp .ult _ _ = some (if k + 1 < 64 then 1#64 else 0#64) by
                simp only [evalIRBinOp, IRState.setSlot_same, IRState.setSlot_ne _ _ _ _ (by decide : (10 : Slot) ≠ 9),
                  IRState.setSlot_ne _ _ _ _ (by decide : (10 : Slot) ≠ 13), IRState.setSlot_ne _ _ _ _ (by decide : (10 : Slot) ≠ 12),
                  hs10, hultNext, decide_eq_true_eq])]
          rw [hstepBody]
          dsimp only
          apply seatsBitset_scan_spec mask rem (k + 1) _ (by omega)
            (by simp [hs5]) (by simp [hs6]) (by simp [hs7]) (by simp) (by simp [hs10]) (by simp)
            (by simpa using heff)
          intro j hj
          by_cases hjk : j.val < k
          · exact hprev j hjk
          · have heq : j.val = k := by omega
            rw [heq]; exact hbit

/-- Exact execution theorem for `seatsBitsetIR` on every concrete state `[mask]` and `SeatsInput`. -/
theorem seatsBitsetIR_eval_spec (mask : U64) (inp : SeatsInput) :
    let (cmd, a0, a1, a2) := inp.toCmdArgs
    ∃ res : IRResult,
      evalIRProg seatsBitsetIR (IRInput.ofMachine [mask] cmd a0 a1 a2) = some res ∧
      seatsAbstractContract.step (bitsetDenotes mask) inp
        (bitsetDenotes (res.outWords.getD 0 0#64))
        (decodeSeatsOutcome res.status res.reply)
        res.effects ∧
      res.outWords.length = 1 := by
  cases inp with
  | reserve =>
      dsimp only [SeatsInput.toCmdArgs]
      unfold evalIRProg
      simp only [seatsBitsetIR, IRStmt.seqList, evalIRStmt_seq, evalIRStmt_assignConst]
      rw [evalIRStmt_loadWord_ok _ _ _ _ _ (by simp; decide)]
      dsimp only
      rw [evalIRStmt_assignBinOp_some _ _ _ _ _ _
        (show evalIRBinOp .eq _ _ = some 1#64 by simp [evalIRBinOp, initIRState, IRInput.ofMachine])]
      dsimp only
      rw [evalIRStmt_ifThenElse_true _ _ _ _ _ (by simp)]
      simp only [evalIRStmt_seq, evalIRStmt_assignConst]
      rw [evalIRStmt_assignBinOp_some _ _ _ _ _ _
        (show evalIRBinOp .ult _ _ = some 1#64 by simp [evalIRBinOp])]
      dsimp only
      let irScan : IRState :=
        (((((((initIRState (IRInput.ofMachine [mask] 0#64 0#64 0#64 0#64)).setSlot 5 0#64).setSlot 6 1#64).setSlot 7 mask).setSlot 8 1#64).setSlot 9 0#64).setSlot 10 64#64).setSlot 11 1#64
      have hscan := seatsBitset_scan_spec mask 64 0 irScan
        rfl (by simp [irScan]) (by simp [irScan]) (by simp [irScan]) (by simp [irScan])
        (by simp [irScan]) (by simp [irScan]) (by simp [irScan, initIRState])
        (fun j hj => by omega)
      simp only [evalIRStmt_whileLoop]
      have hirEq : (((((((initIRState (IRInput.ofMachine [mask] 0#64 0#64 0#64 0#64)).setSlot 5 0#64).setSlot 6 1#64).setSlot 7
          ((((initIRState (IRInput.ofMachine [mask] 0#64 0#64 0#64 0#64)).setSlot 5 0#64).setSlot 6 1#64).readBuf .inBuf
            ((((initIRState (IRInput.ofMachine [mask] 0#64 0#64 0#64 0#64)).setSlot 5 0#64).setSlot 6 1#64).slots 5).toNat)).setSlot 8 1#64).setSlot 9 0#64).setSlot 10 64#64).setSlot 11 1#64 = irScan := by
        simp [irScan, IRState.readBuf, initIRState, IRInput.ofMachine]
      rw [hirEq]
      rcases hscan with ⟨r, hmin, st', hwhile, hout, heff⟩ | ⟨hall, st', hwhile, hs5, hs6, hs7, heff⟩
      · simp only [IRStmt.seqList] at hwhile
        rw [hwhile]
        dsimp only
        refine ⟨_, rfl, Or.inl ⟨r, hmin, ?_, rfl, heff⟩, by simp⟩
        funext k
        simp only [bitsetDenotes, SeatSet.insert]
        rw [readIROutWords_getD st' 1 0 (by decide), hout]
        have hbit := getLsbD_setBit_u64 mask r.val k.val r.isLt k.isLt
        rw [Nat.mod_eq_of_lt r.isLt] at hbit
        rw [hbit]
        by_cases hkr : k = r
        · subst hkr; simp
        · have hne : k.val ≠ r.val := fun h => hkr (Fin.ext h)
          simp [hkr, hne]
      · simp only [IRStmt.seqList] at hwhile
        rw [hwhile]
        dsimp only
        rw [evalIRStmt_storeWord_ok _ _ _ _ _ (by simp [hs5]; decide)]
        dsimp only
        rw [evalIRStmt_returnReject_machine]
        dsimp only
        refine ⟨_, rfl, Or.inr ⟨?_, ?_, rfl, heff⟩, by simp⟩
        · rintro ⟨k, hk⟩; rw [bitsetDenotes] at hk; rw [hall k] at hk; cases hk
        · funext k
          simp only [bitsetDenotes]
          rw [readIROutWords_getD _ 1 0 (by decide)]
          simp [IRState.writeBuf, hs5, hs7]
  | release seat =>
      dsimp only [SeatsInput.toCmdArgs]
      unfold evalIRProg
      simp only [seatsBitsetIR, IRStmt.seqList, evalIRStmt_seq, evalIRStmt_assignConst]
      rw [evalIRStmt_loadWord_ok _ _ _ _ _ (by simp; decide)]
      dsimp only
      rw [evalIRStmt_assignBinOp_some _ _ _ _ _ _
        (show evalIRBinOp .eq _ _ = some 0#64 by simp [evalIRBinOp, initIRState, IRInput.ofMachine])]
      dsimp only
      rw [evalIRStmt_ifThenElse_false _ _ _ _ _ (by simp)]
      simp only [evalIRStmt_seq, evalIRStmt_assignConst]
      have hs_nat : (BitVec.ofNat 64 seat.val).toNat = seat.val := bv64_toNat_ofNat_lt (by have := seat.isLt; omega)
      rw [evalIRStmt_assignBinOp_some _ _ _ _ _ _
        (show evalIRBinOp .shl _ _ = some (1#64 <<< (seat.val % 64)) by
          simp [evalIRBinOp, initIRState, IRInput.ofMachine, hs_nat])]
      dsimp only
      rw [evalIRStmt_assignBinOp_some _ _ _ _ _ _
        (show evalIRBinOp .bitXor _ _ = some ((1#64 <<< (seat.val % 64)) ^^^ 0xffffffffffffffff#64) by
          simp [evalIRBinOp])]
      dsimp only
      rw [evalIRStmt_assignBinOp_some _ _ _ _ _ _
        (show evalIRBinOp .bitAnd _ _ = some (mask &&& ((1#64 <<< (seat.val % 64)) ^^^ 0xffffffffffffffff#64)) by
          simp [evalIRBinOp, IRState.readBuf, initIRState, IRInput.ofMachine])]
      dsimp only
      rw [evalIRStmt_storeWord_ok _ _ _ _ _ (by simp; decide)]
      dsimp only
      rw [evalIRStmt_returnOk_machine]
      dsimp only
      refine ⟨_, rfl, ⟨?_, rfl, rfl⟩, by simp⟩
      funext k
      simp only [bitsetDenotes, SeatSet.erase]
      rw [readIROutWords_getD _ 1 0 (by decide)]
      have hclr := getLsbD_clearBit_u64 mask seat.val k.val seat.isLt k.isLt
      change (mask &&& ((1#64 <<< (seat.val % 64)) ^^^ 0xffffffffffffffff#64)).getLsbD k.val = _
      rw [hclr]
      by_cases hks : k = seat
      · subst hks; simp
      · have hne : k.val ≠ seat.val := fun h => hks (Fin.ext h)
        simp [hks, hne]

/-- Concrete `TransitionContract` induced by executing `seatsBitsetIR`. -/
def seatsBitsetContract : TransitionContract (List U64) SeatsInput U64 SeatsErr EffectRecord where
  init   := fun st => st = [0#64]
  inv    := fun st => st.length = 1
  dom    := fun _ _ => True
  accept := fun st inp =>
    match inp with
    | .reserve   => (bitsetDenotes (st.getD 0 0#64)).hasFree
    | .release _ => True
  step := fun st inp st' out effs =>
    let (cmd, a0, a1, a2) := inp.toCmdArgs
    ∃ res, evalIRProg seatsBitsetIR (IRInput.ofMachine st cmd a0 a1 a2) = some res ∧
      st' = res.outWords ∧ out = decodeSeatsOutcome res.status res.reply ∧ effs = res.effects

/-- Flagship target-independent refinement proof #1:
    `seatsBitsetIR` totally refines `seatsAbstractContract`! -/
theorem seatsBitsetIR_refines_seatsAbs :
    TotalRefines R_bitset seatsBitsetContract seatsAbstractContract := by
  have href : Refines R_bitset seatsBitsetContract seatsAbstractContract :=
    { init_sim := fun sc hi => by
        subst hi
        refine ⟨SeatSet.empty, rfl, 0#64, rfl, ?_⟩
        funext k; simp [SeatSet.empty, bitsetDenotes]
      dom_preserve := fun _ _ _ _ _ _ _ => trivial
      accept_preserve := fun sc sa i ⟨mask, hsc, hsa⟩ _ _ _ => by
        subst hsc; subst hsa
        cases i <;> simp [seatsBitsetContract, seatsAbstractContract]
      step_sim := fun sc sa i sc' out effs ⟨mask, hsc, hsa⟩ _ _ _ hstep => by
        subst hsc; subst hsa
        obtain ⟨res, heval, hsc', hout, heff⟩ := hstep
        subst hsc'; subst hout; subst heff
        obtain ⟨res0, heval0, hstepA, hlen⟩ := seatsBitsetIR_eval_spec mask i
        have hEq : res = res0 := Option.some.inj (heval.symm.trans heval0)
        subst hEq
        cases hwords : res.outWords with
        | nil => rw [hwords] at hlen; cases hlen
        | cons w rest =>
            cases rest with
            | cons _ _ => rw [hwords] at hlen; cases hlen
            | nil =>
                rw [hwords] at hstepA
                exact ⟨bitsetDenotes w, hstepA, w, rfl, rfl⟩ }
  have hinv : InvPreserved seatsBitsetContract := by
    refine ⟨fun s hi => by subst hi; rfl, ?_⟩
    intro s i s' out effs hsInv _ hstep
    cases s with
    | nil => cases hsInv
    | cons mask rest =>
        cases rest with
        | cons _ _ => cases hsInv
        | nil =>
            obtain ⟨res, heval, hsc', hout, heff⟩ := hstep
            subst hsc'; subst hout; subst heff
            obtain ⟨res0, heval0, _, hlen⟩ := seatsBitsetIR_eval_spec mask i
            have hEq : res = res0 := Option.some.inj (heval.symm.trans heval0)
            subst hEq; exact hlen
  have htot : TotalOnDomain seatsBitsetContract := by
    intro s i hsInv _
    cases s with
    | nil => cases hsInv
    | cons mask rest =>
        cases rest with
        | cons _ _ => cases hsInv
        | nil =>
            obtain ⟨res, heval, _, _⟩ := seatsBitsetIR_eval_spec mask i
            exact ⟨res.outWords, decodeSeatsOutcome res.status res.reply, res.effects,
              res, heval, rfl, rfl, rfl⟩
  have hacc : AcceptIffLaw seatsBitsetContract := by
    intro s i s' out effs hsInv _ hstep
    cases s with
    | nil => cases hsInv
    | cons mask rest =>
        cases rest with
        | cons _ _ => cases hsInv
        | nil =>
            exact href.preserves_acceptIff seatsAbstractContract_wellFormed.2.1
              ⟨mask, rfl, rfl⟩ hsInv trivial trivial hstep
  have hrej : RejectPreservesLaw seatsBitsetContract := by
    intro s i s' e effs hsInv _ hstep
    cases s with
    | nil => cases hsInv
    | cons mask rest =>
        cases rest with
        | cons _ _ => cases hsInv
        | nil =>
            obtain ⟨⟨mask', hs', hden⟩, heff⟩ :=
              href.preserves_reject seatsAbstractContract_wellFormed.2.2.2.1
                ⟨mask, rfl, rfl⟩ hsInv trivial trivial hstep
            refine ⟨?_, heff⟩
            rw [hs']
            congr 1
            apply BitVec.eq_of_getLsbD_eq
            intro j hj
            have hbit := congrFun hden ⟨j, hj⟩
            simpa [bitsetDenotes] using hbit.symm
  have hnv : NonVacuousContract seatsBitsetContract :=
    nonVacuous_of_laws hinv htot hacc
      ⟨[0#64], rfl⟩
      ⟨[0#64], .reserve, ⟨[0#64], rfl, ReachableFrom.refl _⟩, trivial,
        ⟨⟨0, by decide⟩, by simp [bitsetDenotes]⟩⟩
  exact ⟨⟨hinv, hacc, htot, hrej, hnv⟩, href⟩

/-! ============================================================================
    4. Concrete IR Implementation #2: `seatsSortedSetIR` (65-Word Sorted Array)
    ============================================================================ -/

/-- `WrelaIR` program implementing the EXACT SAME `seats` contract with a radically
    different representation: a 65-word strictly sorted array `[len, s_0, ..., s_{len-1}, 0, ...]`. -/
noncomputable def seatsSortedSetIR : IRProg where
  name       := "seats_sorted_set"
  mode       := .machine
  outWords   := 65
  maxEffects := 0
  body := .seqList
    [ .assignConst 5 0#64
    , .assignConst 6 1#64
    , .assignConst 8 64#64
    , .loadWord 7 .inBuf 5
    , .assignBinOp 15 .eq 1 5
    , .ifThenElse 15
        -- reserve()
        (.seqList
          [ .assignBinOp 15 .eq 7 8
          , .ifThenElse 15
              -- Full (len == 64): copy 65 words unchanged, reject 1
              (.seqList
                [ .assignConst 9 0#64
                , .assignConst 14 65#64
                , .assignBinOp 10 .ult 9 14
                , .whileLoop 65 10
                    (.seqList
                      [ .loadWord 12 .inBuf 9
                      , .storeWord .outBuf 9 12
                      , .assignBinOp 9 .add 9 6
                      , .assignBinOp 10 .ult 9 14
                      ])
                , .returnReject 6
                ])
              -- Not full (len < 64): find first gap `pos`, insert `pos`, shift tail right
              (.seqList
                [ .assignConst 9 0#64
                , .assignBinOp 10 .ult 9 7
                , .ifThenElse 10
                    (.seqList
                      [ .assignBinOp 11 .add 9 6
                      , .loadWord 12 .inBuf 11
                      , .assignBinOp 10 .eq 12 9
                      ])
                    .nop
                , .whileLoop 64 10
                    (.seqList
                      [ .assignBinOp 11 .add 9 6
                      , .storeWord .outBuf 11 9
                      , .assignBinOp 9 .add 9 6
                      , .assignBinOp 10 .ult 9 7
                      , .ifThenElse 10
                          (.seqList
                            [ .assignBinOp 11 .add 9 6
                            , .loadWord 12 .inBuf 11
                            , .assignBinOp 10 .eq 12 9
                            ])
                          .nop
                      ])
                , .assignBinOp 11 .add 9 6
                , .storeWord .outBuf 11 9
                , .assignMov 13 9
                , .assignBinOp 10 .ult 13 7
                , .whileLoop 64 10
                    (.seqList
                      [ .assignBinOp 11 .add 13 6
                      , .loadWord 12 .inBuf 11
                      , .assignBinOp 14 .add 11 6
                      , .storeWord .outBuf 14 12
                      , .assignBinOp 13 .add 13 6
                      , .assignBinOp 10 .ult 13 7
                      ])
                , .assignBinOp 14 .add 7 6
                , .storeWord .outBuf 5 14
                , .returnOk 9
                ])
          ])
        -- release(a0)
        (.seqList
          [ .assignConst 9 0#64
          , .assignConst 13 0#64
          , .assignBinOp 10 .ult 9 7
          , .whileLoop 64 10
              (.seqList
                [ .assignBinOp 11 .add 9 6
                , .loadWord 12 .inBuf 11
                , .assignBinOp 14 .ne 12 2
                , .ifThenElse 14
                    (.seqList
                      [ .assignBinOp 11 .add 13 6
                      , .storeWord .outBuf 11 12
                      , .assignBinOp 13 .add 13 6
                      ])
                    .nop
                , .assignBinOp 9 .add 9 6
                , .assignBinOp 10 .ult 9 7
                ])
          , .storeWord .outBuf 5 13
          , .returnOk 5
          ])
    ]

theorem seatsSortedSetIR_wf : seatsSortedSetIR.wf :=
  ⟨IRStmt.wfSlots_of_bool (by decide), by decide, by decide⟩

/-- Structural invariant of a 65-word canonical strictly sorted seat array `[len, s_0, ..., s_{63}]`. -/
structure SortedSetInv (st : List U64) : Prop where
  len65    : st.length = 65
  countLe  : (st.getD 0 0#64).toNat ≤ 64
  elemLt   : ∀ i, i < (st.getD 0 0#64).toNat → (st.getD (i + 1) 0#64).toNat < 64
  strict   : ∀ i j, i < j → j < (st.getD 0 0#64).toNat →
               (st.getD (i + 1) 0#64).toNat < (st.getD (j + 1) 0#64).toNat
  tailZero : ∀ i, (st.getD 0 0#64).toNat ≤ i → i < 64 → st.getD (i + 1) 0#64 = 0#64

/-- Initial empty sorted-set state (`65` zeros). -/
def sortedSetInit : List U64 := List.replicate 65 0#64

theorem sortedSetInit_inv : SortedSetInv sortedSetInit where
  len65    := by decide
  countLe  := by decide
  elemLt   := fun i hi => by simp [sortedSetInit] at hi
  strict   := fun i j _ hj => by simp [sortedSetInit] at hj
  tailZero := fun i _ hi => by
    rw [list_getD_eq_getElem sortedSetInit 0#64 (by simp [sortedSetInit]; omega)]
    dsimp only [sortedSetInit]
    exact List.getElem_replicate _

/-- Denotation of a sorted-set array into `SeatSet`. -/
def sortedSetDenotes (st : List U64) : SeatSet :=
  fun k => (List.range (st.getD 0 0#64).toNat).any (fun i => st.getD (i + 1) 0#64 == BitVec.ofNat 64 k.val)

theorem sortedSetDenotes_eq_true_iff (st : List U64) (k : Seat) :
    sortedSetDenotes st k = true ↔
      ∃ i, i < (st.getD 0 0#64).toNat ∧ (st.getD (i + 1) 0#64).toNat = k.val := by
  unfold sortedSetDenotes
  simp only [List.any_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨i, hi, heq⟩
    refine ⟨i, hi, ?_⟩
    rw [heq, bv64_toNat_ofNat_lt (by have := k.isLt; omega)]
  · rintro ⟨i, hi, hnat⟩
    refine ⟨i, hi, BitVec.eq_of_toNat_eq ?_⟩
    rw [hnat, bv64_toNat_ofNat_lt (by have := k.isLt; omega)]

/-- Key mathematical lemma for strictly increasing sequences of naturals: `i ≤ s_i`. -/
private theorem sorted_ge_index {st : List U64} (hinv : SortedSetInv st) :
    ∀ i, i < (st.getD 0 0#64).toNat → i ≤ (st.getD (i + 1) 0#64).toNat := by
  intro i
  induction i with
  | zero => intro _; omega
  | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have h2 := hinv.strict i (i + 1) (by omega) hi
      omega

/-- Key mathematical lemma: if `st` is strictly sorted with length `64` and elements `< 64`,
    then `st[i + 1] = i` for every `i < 64` (so every seat is taken!). -/
private theorem sorted_full_eq_id {st : List U64} (hinv : SortedSetInv st)
    (hfull : (st.getD 0 0#64).toNat = 64) :
    ∀ i, i < 64 → (st.getD (i + 1) 0#64).toNat = i := by
  suffices ∀ (d i : Nat), i + d = 64 → i < 64 → (st.getD (i + 1) 0#64).toNat = i by
    intro i hi; exact this (64 - i) i (by omega) hi
  intro d
  induction d with
  | zero => intro i h1 h2; omega
  | succ d ih =>
      intro i hsum hi
      have hge := sorted_ge_index hinv i (by omega)
      cases d with
      | zero =>
          have hi63 : i = 63 := by omega
          have hlt := hinv.elemLt i (by omega)
          omega
      | succ d' =>
          have hnext := ih (i + 1) (by omega) (by omega)
          have hlt := hinv.strict i (i + 1) (by omega) (by omega)
          omega

/-- Helper: copy loop for full sorted-set rejection (`i = 0..64`). -/
private theorem sortedSet_copy65_loop (st0 : List U64) :
    ∀ (rem i : Nat) (ir : IRState),
      i + rem = 65 →
      ir.inMem = (fun k => st0.getD k 0#64) →
      ir.slots 6 = 1#64 →
      ir.slots 9 = BitVec.ofNat 64 i →
      ir.slots 14 = 65#64 →
      ir.slots 10 = (if i < 65 then 1#64 else 0#64) →
      (∀ k, k < i → ir.outMem k = st0.getD k 0#64) →
      ir.effects = [] →
      ∃ ir',
        evalIRStmt.evalWhile .machine rem 10
          (.seqList
            [ .loadWord 12 .inBuf 9
            , .storeWord .outBuf 9 12
            , .assignBinOp 9 .add 9 6
            , .assignBinOp 10 .ult 9 14
            ]) ir = .cont ir' ∧
        ir'.slots 6 = 1#64 ∧
        (∀ k, k < 65 → ir'.outMem k = st0.getD k 0#64) ∧
        ir'.effects = []
  | 0, i, ir, hsum, _, hs6, _, _, hs10, hout, heff => by
      have hi : i = 65 := by omega
      subst hi
      refine ⟨ir, evalWhile_false _ 0 _ _ ir (by simp [hs10]), hs6, hout, heff⟩
  | rem + 1, i, ir, hsum, hin, hs6, hs9, hs14, hs10, hout, heff => by
      have hilt : i < 65 := by omega
      have hcond : (ir.slots 10 != 0#64) = true := by simp [hs10, hilt]
      rw [evalWhile_true_succ _ rem _ _ ir hcond]
      have hi_nat : (BitVec.ofNat 64 i).toNat = i := bv64_toNat_ofNat_lt (by omega)
      have hbody :
          evalIRStmt .machine
            (.seqList
              [ .loadWord 12 .inBuf 9
              , .storeWord .outBuf 9 12
              , .assignBinOp 9 .add 9 6
              , .assignBinOp 10 .ult 9 14
              ]) ir =
          .cont ((((ir.setSlot 12 (st0.getD i 0#64)).writeBuf .outBuf i (st0.getD i 0#64)).setSlot 9
            (BitVec.ofNat 64 (i + 1))).setSlot 10 (if i + 1 < 65 then 1#64 else 0#64)) := by
        simp only [IRStmt.seqList, evalIRStmt_seq]
        rw [evalIRStmt_loadWord_ok _ _ _ _ _ (by rw [hs9, hi_nat]; unfold MAX_ARRAY_LEN; omega)]
        dsimp only
        rw [evalIRStmt_storeWord_ok _ _ _ _ _ (by simp [hs9, hi_nat]; unfold MAX_ARRAY_LEN; omega)]
        dsimp only
        rw [evalIRStmt_assignBinOp_some _ _ _ _ _ _
          (show evalIRBinOp .add _ _ = some (BitVec.ofNat 64 (i + 1)) by
            simp [evalIRBinOp, hs9, hs6, bv64_ofNat_add])]
        dsimp only
        rw [evalIRStmt_assignBinOp_some _ _ _ _ _ _
          (show evalIRBinOp .ult _ _ = some (if i + 1 < 65 then 1#64 else 0#64) by
            simp [evalIRBinOp, hs14, bv64_ult_ofNat (i + 1) 65 (by omega) (by decide)])]
        simp [IRState.readBuf, hin, hs9, hi_nat, IRState.setSlot, IRState.writeBuf]
      rw [hbody]; dsimp only
      apply sortedSet_copy65_loop st0 rem (i + 1) _ (by omega)
        (by simp [IRState.setSlot, IRState.writeBuf, hin])
        (by simp [IRState.setSlot, IRState.writeBuf, hs6])
        (by simp) (by simp [IRState.setSlot, IRState.writeBuf, hs14]) (by simp)
        (fun k hk => by
          by_cases hki : k = i
          · subst hki; simp [IRState.setSlot, IRState.writeBuf]
          · simp [IRState.setSlot, IRState.writeBuf, hki, hout k (by omega)])
        (by simp [IRState.setSlot, IRState.writeBuf, heff])

/-- Helper: Step 1 gap-scan loop for `seatsSortedSetIR` (`reserve`). -/
private theorem sortedSet_gap_loop (st0 : List U64) (len : Nat) (hlen : len < 64) :
    ∀ (rem pos : Nat) (ir : IRState),
      pos + rem = 64 →
      pos ≤ len →
      ir.inMem = (fun k => st0.getD k 0#64) →
      ir.slots 5 = 0#64 →
      ir.slots 6 = 1#64 →
      ir.slots 7 = BitVec.ofNat 64 len →
      ir.slots 9 = BitVec.ofNat 64 pos →
      ir.slots 10 = (if pos < len ∧ st0.getD (pos + 1) 0#64 = BitVec.ofNat 64 pos then 1#64 else 0#64) →
      (∀ k, k < pos → ir.outMem (k + 1) = BitVec.ofNat 64 k) →
      (∀ k, pos < k → ir.outMem k = 0#64) →
      (∀ k, k < pos → st0.getD (k + 1) 0#64 = BitVec.ofNat 64 k) →
      ir.effects = [] →
      ∃ (pos' : Nat) (ir' : IRState),
        evalIRStmt.evalWhile .machine rem 10
          (.seqList
            [ .assignBinOp 11 .add 9 6
            , .storeWord .outBuf 11 9
            , .assignBinOp 9 .add 9 6
            , .assignBinOp 10 .ult 9 7
            , .ifThenElse 10
                (.seqList
                  [ .assignBinOp 11 .add 9 6
                  , .loadWord 12 .inBuf 11
                  , .assignBinOp 10 .eq 12 9
                  ])
                .nop
            ]) ir = .cont ir' ∧
        pos' ≤ len ∧
        (pos' < len → st0.getD (pos' + 1) 0#64 ≠ BitVec.ofNat 64 pos') ∧
        (∀ k, k < pos' → st0.getD (k + 1) 0#64 = BitVec.ofNat 64 k) ∧
        ir'.inMem = (fun k => st0.getD k 0#64) ∧
        ir'.slots 5 = 0#64 ∧
        ir'.slots 6 = 1#64 ∧
        ir'.slots 7 = BitVec.ofNat 64 len ∧
        ir'.slots 9 = BitVec.ofNat 64 pos' ∧
        (∀ k, k < pos' → ir'.outMem (k + 1) = BitVec.ofNat 64 k) ∧
        (∀ k, pos' < k → ir'.outMem k = 0#64) ∧
        ir'.effects = []
  | 0, pos, ir, hsum, hple, _, _, _, _, _, _, _, _, _, _ => by omega
  | rem + 1, pos, ir, hsum, hple, hin, hs5, hs6, hs7, hs9, hs10, houtPre, houtZero, hpreEq, heff => by
      by_cases hgo : pos < len ∧ st0.getD (pos + 1) 0#64 = BitVec.ofNat 64 pos
      · have hcond : (ir.slots 10 != 0#64) = true := by simp [-List.getD_eq_getElem?_getD, hs10, hgo]
        rw [evalWhile_true_succ _ rem _ _ ir hcond]
        have hp1_nat : (BitVec.ofNat 64 (pos + 1)).toNat = pos + 1 := bv64_toNat_ofNat_lt (by omega)
        have hstep1 :
            evalIRStmt .machine
              (.seqList
                [ .assignBinOp 11 .add 9 6
                , .storeWord .outBuf 11 9
                , .assignBinOp 9 .add 9 6
                , .assignBinOp 10 .ult 9 7
                , .ifThenElse 10
                    (.seqList
                      [ .assignBinOp 11 .add 9 6
                      , .loadWord 12 .inBuf 11
                      , .assignBinOp 10 .eq 12 9
                      ])
                    .nop
                ]) ir =
            .cont (
              let ir1 := (((ir.setSlot 11 (BitVec.ofNat 64 (pos + 1))).writeBuf .outBuf (pos + 1)
                (BitVec.ofNat 64 pos)).setSlot 9 (BitVec.ofNat 64 (pos + 1))).setSlot 10
                (if pos + 1 < len then 1#64 else 0#64)
              if pos + 1 < len then
                ((ir1.setSlot 11 (BitVec.ofNat 64 (pos + 2))).setSlot 12
                  (st0.getD (pos + 2) 0#64)).setSlot 10
                  (if st0.getD (pos + 2) 0#64 == BitVec.ofNat 64 (pos + 1) then 1#64 else 0#64)
              else ir1) := by
          simp only [IRStmt.seqList, evalIRStmt_seq]
          rw [evalIRStmt_assignBinOp_some _ _ _ _ _ _
            (show evalIRBinOp .add _ _ = some (BitVec.ofNat 64 (pos + 1)) by
              simp [evalIRBinOp, hs9, hs6, bv64_ofNat_add])]
          dsimp only
          rw [evalIRStmt_storeWord_ok _ _ _ _ _ (by simp [hp1_nat]; unfold MAX_ARRAY_LEN; omega)]
          dsimp only
          rw [evalIRStmt_assignBinOp_some _ _ _ _ _ _
            (show evalIRBinOp .add _ _ = some (BitVec.ofNat 64 (pos + 1)) by
              simp [evalIRBinOp, hs9, hs6, bv64_ofNat_add, IRState.writeBuf, IRState.setSlot])]
          dsimp only
          rw [evalIRStmt_assignBinOp_some _ _ _ _ _ _
            (show evalIRBinOp .ult _ _ = some (if pos + 1 < len then 1#64 else 0#64) by
              simp [evalIRBinOp, hs7, bv64_ult_ofNat (pos + 1) len (by omega) (by omega)])]
          dsimp only
          by_cases hlt2 : pos + 1 < len
          · simp only [hlt2, ↓reduceIte]
            rw [evalIRStmt_ifThenElse_true _ _ _ _ _ (by simp)]
            simp only [evalIRStmt_seq]
            rw [evalIRStmt_assignBinOp_some _ _ _ _ _ _
              (show evalIRBinOp .add _ _ = some (BitVec.ofNat 64 (pos + 2)) by
                simp [evalIRBinOp, hs6, bv64_ofNat_add, IRState.writeBuf, IRState.setSlot])]
            dsimp only
            have hp2_nat : (BitVec.ofNat 64 (pos + 2)).toNat = pos + 2 := bv64_toNat_ofNat_lt (by omega)
            rw [evalIRStmt_loadWord_ok _ _ _ _ _ (by simp [hp2_nat]; unfold MAX_ARRAY_LEN; omega)]
            dsimp only
            rw [evalIRStmt_assignBinOp_some _ _ _ _ _ _
              (show evalIRBinOp .eq _ _ = some (if st0.getD (pos + 2) 0#64 == BitVec.ofNat 64 (pos + 1) then 1#64 else 0#64) by
                simp [evalIRBinOp, IRState.readBuf, hin, hp2_nat, IRState.writeBuf, IRState.setSlot])]
            simp [IRState.readBuf, hin, hp1_nat, hp2_nat, hs9, IRState.writeBuf, IRState.setSlot]
          · simp only [hlt2, ↓reduceIte]
            rw [evalIRStmt_ifThenElse_false _ _ _ _ _ (by simp)]
            simp [evalIRStmt_nop, hp1_nat, hs9, IRState.writeBuf, IRState.setSlot]
        rw [hstep1]; dsimp only
        let irNext : IRState :=
          let ir1 := (((ir.setSlot 11 (BitVec.ofNat 64 (pos + 1))).writeBuf .outBuf (pos + 1)
              (BitVec.ofNat 64 pos)).setSlot 9 (BitVec.ofNat 64 (pos + 1))).setSlot 10
              (if pos + 1 < len then 1#64 else 0#64)
          if pos + 1 < len then
            ((ir1.setSlot 11 (BitVec.ofNat 64 (pos + 2))).setSlot 12
              (st0.getD (pos + 2) 0#64)).setSlot 10
              (if st0.getD (pos + 2) 0#64 == BitVec.ofNat 64 (pos + 1) then 1#64 else 0#64)
          else ir1
        have hcondNext :
            irNext.slots 10 =
            (if pos + 1 < len ∧ st0.getD (pos + 2) 0#64 = BitVec.ofNat 64 (pos + 1) then 1#64 else 0#64) := by
          dsimp only [irNext]
          by_cases hlt2 : pos + 1 < len
          · by_cases heq2 : st0.getD (pos + 2) 0#64 = BitVec.ofNat 64 (pos + 1)
            · simp [-List.getD_eq_getElem?_getD, hlt2, heq2]
            · simp [-List.getD_eq_getElem?_getD, hlt2, heq2, beq_false_of_ne heq2]
          · simp [hlt2]
        exact sortedSet_gap_loop st0 len hlen rem (pos + 1) irNext (by omega) (by omega)
          (by dsimp only [irNext]; split <;> simp [IRState.setSlot, IRState.writeBuf, hin])
          (by dsimp only [irNext]; split <;> simp [IRState.setSlot, IRState.writeBuf, hs5])
          (by dsimp only [irNext]; split <;> simp [IRState.setSlot, IRState.writeBuf, hs6])
          (by dsimp only [irNext]; split <;> simp [IRState.setSlot, IRState.writeBuf, hs7])
          (by dsimp only [irNext]; split <;> simp [IRState.setSlot, IRState.writeBuf])
          hcondNext
          (fun k hk => by
            dsimp only [irNext]
            split <;> (
              simp only [IRState.setSlot, IRState.writeBuf]
              by_cases hkp : k = pos
              · subst hkp; simp only [↓reduceIte]
              · have hne : k + 1 ≠ pos + 1 := by omega
                rw [ite_eq_right_iff.mpr (fun h => absurd h hne)]
                exact houtPre k (by omega)))
          (fun k hk => by
            dsimp only [irNext]
            split <;> (
              simp only [IRState.setSlot, IRState.writeBuf]
              have hne : k ≠ pos + 1 := by omega
              rw [ite_eq_right_iff.mpr (fun h => absurd h hne)]
              exact houtZero k (by omega)))
          (fun k hk => by
            by_cases hkp : k = pos
            · subst hkp; exact hgo.2
            · exact hpreEq k (by omega))
          (by dsimp only [irNext]; split <;> simp [IRState.setSlot, IRState.writeBuf, heff])
      · have hcond : (ir.slots 10 != 0#64) = false := by simp [-List.getD_eq_getElem?_getD, hs10, hgo]
        refine ⟨pos, ir, evalWhile_false _ (rem + 1) _ _ ir hcond, hple,
          fun hlt heq => hgo ⟨hlt, heq⟩, hpreEq, hin, hs5, hs6, hs7, hs9, houtPre, houtZero, heff⟩

/-- Helper: Step 2 right-shift tail-copy loop for `seatsSortedSetIR` (`reserve`). -/
private theorem sortedSet_shift_loop (st0 : List U64) (len pos : Nat) (hlen : len < 64) :
    ∀ (rem j : Nat) (ir : IRState),
      len - j ≤ rem →
      pos ≤ j →
      j ≤ len →
      ir.inMem = (fun k => st0.getD k 0#64) →
      ir.slots 5 = 0#64 →
      ir.slots 6 = 1#64 →
      ir.slots 7 = BitVec.ofNat 64 len →
      ir.slots 9 = BitVec.ofNat 64 pos →
      ir.slots 13 = BitVec.ofNat 64 j →
      ir.slots 10 = (if j < len then 1#64 else 0#64) →
      (∀ k, k < pos → ir.outMem (k + 1) = BitVec.ofNat 64 k) →
      ir.outMem (pos + 1) = BitVec.ofNat 64 pos →
      (∀ k, pos ≤ k → k < j → ir.outMem (k + 2) = st0.getD (k + 1) 0#64) →
      (∀ k, j + 1 < k → ir.outMem k = 0#64) →
      ir.effects = [] →
      ∃ ir' : IRState,
        evalIRStmt.evalWhile .machine rem 10
          (.seqList
            [ .assignBinOp 11 .add 13 6
            , .loadWord 12 .inBuf 11
            , .assignBinOp 14 .add 11 6
            , .storeWord .outBuf 14 12
            , .assignBinOp 13 .add 13 6
            , .assignBinOp 10 .ult 13 7
            ]) ir = .cont ir' ∧
        ir'.slots 5 = 0#64 ∧
        ir'.slots 6 = 1#64 ∧
        ir'.slots 7 = BitVec.ofNat 64 len ∧
        ir'.slots 9 = BitVec.ofNat 64 pos ∧
        (∀ k, k < pos → ir'.outMem (k + 1) = BitVec.ofNat 64 k) ∧
        ir'.outMem (pos + 1) = BitVec.ofNat 64 pos ∧
        (∀ k, pos ≤ k → k < len → ir'.outMem (k + 2) = st0.getD (k + 1) 0#64) ∧
        (∀ k, len + 1 < k → ir'.outMem k = 0#64) ∧
        ir'.effects = []
  | 0, j, ir, hrem, _, hjle, _, hs5, hs6, hs7, hs9, _, hs10,
      houtPre, houtPos, houtMid, houtZero, heff => by
      have hjeq : j = len := by omega
      subst hjeq
      have hcond : (ir.slots 10 != 0#64) = false := by simp [hs10]
      exact ⟨ir, evalWhile_false _ 0 _ _ ir hcond,
        hs5, hs6, hs7, hs9, houtPre, houtPos, houtMid, houtZero, heff⟩
  | rem + 1, j, ir, hrem, hpj, hjle, hin, hs5, hs6, hs7, hs9, hs13, hs10,
      houtPre, houtPos, houtMid, houtZero, heff => by
      by_cases hjlt : j < len
      · have hcond : (ir.slots 10 != 0#64) = true := by simp [hs10, hjlt]
        rw [evalWhile_true_succ _ rem _ _ ir hcond]
        have hj1_nat : (BitVec.ofNat 64 (j + 1)).toNat = j + 1 := bv64_toNat_ofNat_lt (by omega)
        have hj2_nat : (BitVec.ofNat 64 (j + 2)).toNat = j + 2 := bv64_toNat_ofNat_lt (by omega)
        have hbody :
            evalIRStmt .machine
              (.seqList
                [ .assignBinOp 11 .add 13 6
                , .loadWord 12 .inBuf 11
                , .assignBinOp 14 .add 11 6
                , .storeWord .outBuf 14 12
                , .assignBinOp 13 .add 13 6
                , .assignBinOp 10 .ult 13 7
                ]) ir =
            .cont ((((((ir.setSlot 11 (BitVec.ofNat 64 (j + 1))).setSlot 12
              (st0.getD (j + 1) 0#64)).setSlot 14 (BitVec.ofNat 64 (j + 2))).writeBuf
              .outBuf (j + 2) (st0.getD (j + 1) 0#64)).setSlot 13
              (BitVec.ofNat 64 (j + 1))).setSlot 10 (if j + 1 < len then 1#64 else 0#64)) := by
          simp only [IRStmt.seqList, evalIRStmt_seq]
          rw [evalIRStmt_assignBinOp_some _ _ _ _ _ _
            (show evalIRBinOp .add _ _ = some (BitVec.ofNat 64 (j + 1)) by
              simp [evalIRBinOp, hs13, hs6, bv64_ofNat_add])]
          dsimp only
          rw [evalIRStmt_loadWord_ok _ _ _ _ _ (by simp [hj1_nat]; unfold MAX_ARRAY_LEN; omega)]
          dsimp only
          rw [evalIRStmt_assignBinOp_some _ _ _ _ _ _
            (show evalIRBinOp .add _ _ = some (BitVec.ofNat 64 (j + 2)) by
              simp [evalIRBinOp, hs6, bv64_ofNat_add])]
          dsimp only
          rw [evalIRStmt_storeWord_ok _ _ _ _ _ (by simp [hj2_nat]; unfold MAX_ARRAY_LEN; omega)]
          dsimp only
          rw [evalIRStmt_assignBinOp_some _ _ _ _ _ _
            (show evalIRBinOp .add _ _ = some (BitVec.ofNat 64 (j + 1)) by
              simp [evalIRBinOp, hs13, hs6, bv64_ofNat_add, IRState.writeBuf, IRState.setSlot])]
          dsimp only
          rw [evalIRStmt_assignBinOp_some _ _ _ _ _ _
            (show evalIRBinOp .ult _ _ = some (if j + 1 < len then 1#64 else 0#64) by
              simp [evalIRBinOp, hs7, bv64_ult_ofNat (j + 1) len (by omega) (by omega)])]
          simp [IRState.readBuf, hin, hj1_nat, hj2_nat, IRState.writeBuf, IRState.setSlot]
        rw [hbody]; dsimp only
        let irNext : IRState :=
          ((((((ir.setSlot 11 (BitVec.ofNat 64 (j + 1))).setSlot 12
            (st0.getD (j + 1) 0#64)).setSlot 14 (BitVec.ofNat 64 (j + 2))).writeBuf
            .outBuf (j + 2) (st0.getD (j + 1) 0#64)).setSlot 13
            (BitVec.ofNat 64 (j + 1))).setSlot 10 (if j + 1 < len then 1#64 else 0#64))
        exact sortedSet_shift_loop st0 len pos hlen rem (j + 1) irNext (by omega) (by omega) (by omega)
          (by simp [irNext, IRState.setSlot, IRState.writeBuf, hin])
          (by simp [irNext, IRState.setSlot, IRState.writeBuf, hs5])
          (by simp [irNext, IRState.setSlot, IRState.writeBuf, hs6])
          (by simp [irNext, IRState.setSlot, IRState.writeBuf, hs7])
          (by simp [irNext, IRState.setSlot, IRState.writeBuf, hs9])
          (by simp [irNext]) (by simp [irNext])
          (fun k hk => by
            have hne : k + 1 ≠ j + 2 := by omega
            simp only [irNext, IRState.setSlot, IRState.writeBuf, hne, ↓reduceIte]
            exact houtPre k hk)
          (by
            have hne : pos + 1 ≠ j + 2 := by omega
            simp only [irNext, IRState.setSlot, IRState.writeBuf, hne, ↓reduceIte]
            exact houtPos)
          (fun k hpk hkj => by
            by_cases hkeq : k = j
            · subst hkeq; simp only [irNext, IRState.setSlot, IRState.writeBuf, ↓reduceIte]
            · have hne : k + 2 ≠ j + 2 := by omega
              simp only [irNext, IRState.setSlot, IRState.writeBuf, hne, ↓reduceIte]
              exact houtMid k hpk (by omega))
          (fun k hk => by
            have hne : k ≠ j + 2 := by omega
            simp only [irNext, IRState.setSlot, IRState.writeBuf, hne, ↓reduceIte]
            exact houtZero k (by omega))
          (by simp [irNext, IRState.setSlot, IRState.writeBuf, heff])
      · have hjeq : j = len := by omega
        subst hjeq
        have hcond : (ir.slots 10 != 0#64) = false := by simp [hs10]
        exact ⟨ir, evalWhile_false _ (rem + 1) _ _ ir hcond,
          hs5, hs6, hs7, hs9, houtPre, houtPos, houtMid, houtZero, heff⟩

/-- Helper: filtered-copy loop for `seatsSortedSetIR` (`release seat`). -/
private theorem sortedSet_release_loop (st0 : List U64) (hinv : SortedSetInv st0) (seat : Seat) :
    ∀ (rem i outIdx : Nat) (ir : IRState),
      i + rem = 64 →
      outIdx ≤ i →
      i ≤ (st0.getD 0 0#64).toNat →
      ir.inMem = (fun k => st0.getD k 0#64) →
      ir.slots 2 = BitVec.ofNat 64 seat.val →
      ir.slots 5 = 0#64 →
      ir.slots 6 = 1#64 →
      ir.slots 7 = BitVec.ofNat 64 (st0.getD 0 0#64).toNat →
      ir.slots 9 = BitVec.ofNat 64 i →
      ir.slots 13 = BitVec.ofNat 64 outIdx →
      ir.slots 10 = (if i < (st0.getD 0 0#64).toNat then 1#64 else 0#64) →
      -- Loop invariant on prefix `outMem[1 .. outIdx]`:
      (∀ k, k < outIdx → (ir.outMem (k + 1)).toNat < 64) →
      (∀ k1 k2, k1 < k2 → k2 < outIdx → (ir.outMem (k1 + 1)).toNat < (ir.outMem (k2 + 1)).toNat) →
      (∀ k, k < outIdx → ∀ j, i ≤ j → j < (st0.getD 0 0#64).toNat → (ir.outMem (k + 1)).toNat < (st0.getD (j + 1) 0#64).toNat) →
      (∀ x : Seat, (∃ k, k < outIdx ∧ (ir.outMem (k + 1)).toNat = x.val) ↔
        (x ≠ seat ∧ ∃ j, j < i ∧ (st0.getD (j + 1) 0#64).toNat = x.val)) →
      (∀ k, outIdx < k → ir.outMem k = 0#64) →
      ir.effects = [] →
      ∃ (outIdx' : Nat) (ir' : IRState),
        evalIRStmt.evalWhile .machine rem 10
          (.seqList
            [ .assignBinOp 11 .add 9 6
            , .loadWord 12 .inBuf 11
            , .assignBinOp 14 .ne 12 2
            , .ifThenElse 14
                (.seqList
                  [ .assignBinOp 11 .add 13 6
                  , .storeWord .outBuf 11 12
                  , .assignBinOp 13 .add 13 6
                  ])
                .nop
            , .assignBinOp 9 .add 9 6
            , .assignBinOp 10 .ult 9 7
            ]) ir = .cont ir' ∧
        outIdx' ≤ (st0.getD 0 0#64).toNat ∧
        ir'.slots 5 = 0#64 ∧
        ir'.slots 13 = BitVec.ofNat 64 outIdx' ∧
        (∀ k, k < outIdx' → (ir'.outMem (k + 1)).toNat < 64) ∧
        (∀ k1 k2, k1 < k2 → k2 < outIdx' → (ir'.outMem (k1 + 1)).toNat < (ir'.outMem (k2 + 1)).toNat) ∧
        (∀ x : Seat, (∃ k, k < outIdx' ∧ (ir'.outMem (k + 1)).toNat = x.val) ↔
          (x ≠ seat ∧ ∃ j, j < (st0.getD 0 0#64).toNat ∧ (st0.getD (j + 1) 0#64).toNat = x.val)) ∧
        (∀ k, outIdx' < k → ir'.outMem k = 0#64) ∧
        ir'.effects = []
  | 0, i, outIdx, ir, hsum, houtLe, hile, _, _, hs5, _, _, _, hs13, hs10,
      helt, hstr, _, hmem, hzero, heff => by
      have hi64 : i = 64 := by omega
      have hlen64 : (st0.getD 0 0#64).toNat = 64 := by have := hinv.countLe; omega
      have hcond : (ir.slots 10 != 0#64) = false := by simp [-List.getD_eq_getElem?_getD, hs10, hi64, hlen64]
      exact ⟨outIdx, ir, evalWhile_false _ 0 _ _ ir hcond, by omega, hs5, hs13,
        helt, hstr, by simpa [-List.getD_eq_getElem?_getD, hi64, hlen64] using hmem, hzero, heff⟩
  | rem + 1, i, outIdx, ir, hsum, houtLe, hile, hin, hs2, hs5, hs6, hs7, hs9, hs13, hs10,
      helt, hstr, hbound, hmem, hzero, heff => by
      have hlenLe := hinv.countLe
      by_cases hilt : i < (st0.getD 0 0#64).toNat
      · have hcond : (ir.slots 10 != 0#64) = true := by simp [-List.getD_eq_getElem?_getD, hs10, hilt]
        rw [evalWhile_true_succ _ rem _ _ ir hcond]
        have hi1_nat : (BitVec.ofNat 64 (i + 1)).toNat = i + 1 := bv64_toNat_ofNat_lt (by omega)
        by_cases hkeep : st0.getD (i + 1) 0#64 ≠ BitVec.ofNat 64 seat.val
        · have hneB : (st0.getD (i + 1) 0#64 != BitVec.ofNat 64 seat.val) = true := by
            simp [-List.getD_eq_getElem?_getD, bne, beq_false_of_ne hkeep]
          have ho1_nat : (BitVec.ofNat 64 (outIdx + 1)).toNat = outIdx + 1 := bv64_toNat_ofNat_lt (by omega)
          have hbody :
              evalIRStmt .machine
                (.seqList
                  [ .assignBinOp 11 .add 9 6
                  , .loadWord 12 .inBuf 11
                  , .assignBinOp 14 .ne 12 2
                  , .ifThenElse 14
                      (.seqList
                        [ .assignBinOp 11 .add 13 6
                        , .storeWord .outBuf 11 12
                        , .assignBinOp 13 .add 13 6
                        ])
                      .nop
                  , .assignBinOp 9 .add 9 6
                  , .assignBinOp 10 .ult 9 7
                  ]) ir =
              .cont ((((((((ir.setSlot 11 (BitVec.ofNat 64 (i + 1))).setSlot 12
                (st0.getD (i + 1) 0#64)).setSlot 14 1#64).setSlot 11
                (BitVec.ofNat 64 (outIdx + 1))).writeBuf .outBuf (outIdx + 1)
                (st0.getD (i + 1) 0#64)).setSlot 13 (BitVec.ofNat 64 (outIdx + 1))).setSlot 9
                (BitVec.ofNat 64 (i + 1))).setSlot 10
                (if i + 1 < (st0.getD 0 0#64).toNat then 1#64 else 0#64)) := by
            simp only [IRStmt.seqList, evalIRStmt_seq]
            rw [evalIRStmt_assignBinOp_some _ _ _ _ _ _
              (show evalIRBinOp .add _ _ = some (BitVec.ofNat 64 (i + 1)) by
                simp [evalIRBinOp, hs9, hs6, bv64_ofNat_add])]
            dsimp only
            rw [evalIRStmt_loadWord_ok _ _ _ _ _ (by simp [hi1_nat]; unfold MAX_ARRAY_LEN; omega)]
            dsimp only
            rw [evalIRStmt_assignBinOp_some _ _ _ _ _ _
              (show evalIRBinOp .ne _ _ = some 1#64 by
                simp [-List.getD_eq_getElem?_getD, evalIRBinOp, IRState.readBuf, hin, hi1_nat, hs2, hneB])]
            dsimp only
            rw [evalIRStmt_ifThenElse_true _ _ _ _ _ (by simp)]
            simp only [evalIRStmt_seq]
            rw [evalIRStmt_assignBinOp_some _ _ _ _ _ _
              (show evalIRBinOp .add _ _ = some (BitVec.ofNat 64 (outIdx + 1)) by
                simp [evalIRBinOp, hs13, hs6, bv64_ofNat_add])]
            dsimp only
            rw [evalIRStmt_storeWord_ok _ _ _ _ _ (by simp [ho1_nat]; unfold MAX_ARRAY_LEN; omega)]
            dsimp only
            rw [evalIRStmt_assignBinOp_some _ _ _ _ _ _
              (show evalIRBinOp .add _ _ = some (BitVec.ofNat 64 (outIdx + 1)) by
                simp [evalIRBinOp, hs13, hs6, bv64_ofNat_add, IRState.writeBuf, IRState.setSlot])]
            dsimp only
            rw [evalIRStmt_assignBinOp_some _ _ _ _ _ _
              (show evalIRBinOp .add _ _ = some (BitVec.ofNat 64 (i + 1)) by
                simp [evalIRBinOp, hs9, hs6, bv64_ofNat_add, IRState.writeBuf, IRState.setSlot])]
            dsimp only
            rw [evalIRStmt_assignBinOp_some _ _ _ _ _ _
              (show evalIRBinOp .ult _ _ = some (if i + 1 < (st0.getD 0 0#64).toNat then 1#64 else 0#64) by
                simp only [evalIRBinOp, IRState.writeBuf, IRState.setSlot, ↓reduceIte,
                  show (7 : Slot) ≠ 9 by decide, show (7 : Slot) ≠ 13 by decide,
                  show (7 : Slot) ≠ 11 by decide, show (7 : Slot) ≠ 14 by decide,
                  show (7 : Slot) ≠ 12 by decide, hs7]
                rw [bv64_ult_ofNat (i + 1) (st0.getD 0 0#64).toNat (by omega) (by omega)]
                simp)]
            simp [-List.getD_eq_getElem?_getD, IRState.readBuf, hin, hi1_nat, ho1_nat, IRState.writeBuf, IRState.setSlot]
          rw [hbody]; dsimp only
          let irNext : IRState :=
            ((((((((ir.setSlot 11 (BitVec.ofNat 64 (i + 1))).setSlot 12
              (st0.getD (i + 1) 0#64)).setSlot 14 1#64).setSlot 11
              (BitVec.ofNat 64 (outIdx + 1))).writeBuf .outBuf (outIdx + 1)
              (st0.getD (i + 1) 0#64)).setSlot 13 (BitVec.ofNat 64 (outIdx + 1))).setSlot 9
              (BitVec.ofNat 64 (i + 1))).setSlot 10
              (if i + 1 < (st0.getD 0 0#64).toNat then 1#64 else 0#64))
          exact sortedSet_release_loop st0 hinv seat rem (i + 1) (outIdx + 1) irNext
            (by omega) (by omega) (by omega)
            (by simp [irNext, IRState.setSlot, IRState.writeBuf, hin])
            (by simp [irNext, IRState.setSlot, IRState.writeBuf, hs2])
            (by simp [irNext, IRState.setSlot, IRState.writeBuf, hs5])
            (by simp [irNext, IRState.setSlot, IRState.writeBuf, hs6])
            (by simp [irNext, IRState.setSlot, IRState.writeBuf, hs7])
            (by simp [irNext]) (by simp [irNext]) (by simp [irNext])
            (fun k hk => by
              simp only [irNext, IRState.setSlot, IRState.writeBuf]
              by_cases hko : k = outIdx
              · subst hko; simp only [↓reduceIte]; exact hinv.elemLt i hilt
              · have hne : k + 1 ≠ outIdx + 1 := by omega
                simp only [hne, ↓reduceIte]; exact helt k (by omega))
            (fun k1 k2 h12 hk2 => by
              simp only [irNext, IRState.setSlot, IRState.writeBuf]
              by_cases h2o : k2 = outIdx
              · subst h2o
                have h1ne : k1 + 1 ≠ k2 + 1 := by omega
                rw [ite_eq_right_iff.mpr (fun h => absurd h h1ne), ite_eq_left_iff.mpr (fun h => absurd rfl h)]
                exact hbound k1 (by omega) i (by omega) hilt
              · have h1ne : k1 + 1 ≠ outIdx + 1 := by omega
                have h2ne : k2 + 1 ≠ outIdx + 1 := by omega
                simp only [h1ne, h2ne, ↓reduceIte]
                exact hstr k1 k2 h12 (by omega))
            (fun k hk j hj hjlt => by
              simp only [irNext, IRState.setSlot, IRState.writeBuf]
              by_cases hko : k = outIdx
              · subst hko; simp only [↓reduceIte]; exact hinv.strict i j (by omega) hjlt
              · have hne : k + 1 ≠ outIdx + 1 := by omega
                simp only [hne, ↓reduceIte]; exact hbound k (by omega) j (by omega) hjlt)
            (fun x => by
              constructor
              · rintro ⟨k, hk, hx⟩
                simp only [irNext, IRState.setSlot, IRState.writeBuf] at hx
                by_cases hko : k = outIdx
                · subst hko
                  simp only [↓reduceIte] at hx
                  refine ⟨?_, i, by omega, hx⟩
                  intro heq; subst heq
                  apply hkeep
                  apply BitVec.eq_of_toNat_eq
                  rw [hx, bv64_toNat_ofNat_lt (by have := x.isLt; omega)]
                · have hne : k + 1 ≠ outIdx + 1 := by omega
                  simp only [hne, ↓reduceIte] at hx
                  obtain ⟨hxne, j, hj, hjx⟩ := (hmem x).mp ⟨k, by omega, hx⟩
                  exact ⟨hxne, j, by omega, hjx⟩
              · rintro ⟨hxne, j, hj, hjx⟩
                by_cases hji : j = i
                · subst hji
                  refine ⟨outIdx, by omega, ?_⟩
                  simp only [irNext, IRState.setSlot, IRState.writeBuf, ↓reduceIte]
                  exact hjx
                · obtain ⟨k, hk, hkx⟩ := (hmem x).mpr ⟨hxne, j, by omega, hjx⟩
                  refine ⟨k, by omega, ?_⟩
                  have hne : k + 1 ≠ outIdx + 1 := by omega
                  simp only [irNext, IRState.setSlot, IRState.writeBuf, hne, ↓reduceIte]
                  exact hkx)
            (fun k hk => by
              have hne : k ≠ outIdx + 1 := by omega
              simp only [irNext, IRState.setSlot, IRState.writeBuf, hne, ↓reduceIte]
              exact hzero k (by omega))
            (by simp [irNext, IRState.setSlot, IRState.writeBuf, heff])
        · have heqSeat : st0.getD (i + 1) 0#64 = BitVec.ofNat 64 seat.val :=
            Classical.byContradiction hkeep
          have hneB : (st0.getD (i + 1) 0#64 != BitVec.ofNat 64 seat.val) = false := by
            simp [-List.getD_eq_getElem?_getD, heqSeat]
          have hbody :
              evalIRStmt .machine
                (.seqList
                  [ .assignBinOp 11 .add 9 6
                  , .loadWord 12 .inBuf 11
                  , .assignBinOp 14 .ne 12 2
                  , .ifThenElse 14
                      (.seqList
                        [ .assignBinOp 11 .add 13 6
                        , .storeWord .outBuf 11 12
                        , .assignBinOp 13 .add 13 6
                        ])
                      .nop
                  , .assignBinOp 9 .add 9 6
                  , .assignBinOp 10 .ult 9 7
                  ]) ir =
              .cont (((((ir.setSlot 11 (BitVec.ofNat 64 (i + 1))).setSlot 12
                (st0.getD (i + 1) 0#64)).setSlot 14 0#64).setSlot 9
                (BitVec.ofNat 64 (i + 1))).setSlot 10
                (if i + 1 < (st0.getD 0 0#64).toNat then 1#64 else 0#64)) := by
            simp only [IRStmt.seqList, evalIRStmt_seq]
            rw [evalIRStmt_assignBinOp_some _ _ _ _ _ _
              (show evalIRBinOp .add _ _ = some (BitVec.ofNat 64 (i + 1)) by
                simp [evalIRBinOp, hs9, hs6, bv64_ofNat_add])]
            dsimp only
            rw [evalIRStmt_loadWord_ok _ _ _ _ _ (by simp [hi1_nat]; unfold MAX_ARRAY_LEN; omega)]
            dsimp only
            rw [evalIRStmt_assignBinOp_some _ _ _ _ _ _
              (show evalIRBinOp .ne _ _ = some 0#64 by
                simp [-List.getD_eq_getElem?_getD, evalIRBinOp, IRState.readBuf, hin, hi1_nat, hs2, hneB])]
            dsimp only
            rw [evalIRStmt_ifThenElse_false _ _ _ _ _ (by simp)]
            simp only [evalIRStmt_nop]
            rw [evalIRStmt_assignBinOp_some _ _ _ _ _ _
              (show evalIRBinOp .add _ _ = some (BitVec.ofNat 64 (i + 1)) by
                simp [evalIRBinOp, hs9, hs6, bv64_ofNat_add])]
            dsimp only
            rw [evalIRStmt_assignBinOp_some _ _ _ _ _ _
              (show evalIRBinOp .ult _ _ = some (if i + 1 < (st0.getD 0 0#64).toNat then 1#64 else 0#64) by
                simp only [evalIRBinOp, IRState.setSlot, ↓reduceIte,
                  show (7 : Slot) ≠ 9 by decide, show (7 : Slot) ≠ 14 by decide,
                  show (7 : Slot) ≠ 12 by decide, show (7 : Slot) ≠ 11 by decide, hs7]
                rw [bv64_ult_ofNat (i + 1) (st0.getD 0 0#64).toNat (by omega) (by omega)]
                simp)]
            simp [-List.getD_eq_getElem?_getD, IRState.readBuf, hin, hi1_nat]
          rw [hbody]; dsimp only
          let irNext : IRState :=
            (((((ir.setSlot 11 (BitVec.ofNat 64 (i + 1))).setSlot 12
              (st0.getD (i + 1) 0#64)).setSlot 14 0#64).setSlot 9
              (BitVec.ofNat 64 (i + 1))).setSlot 10
              (if i + 1 < (st0.getD 0 0#64).toNat then 1#64 else 0#64))
          exact sortedSet_release_loop st0 hinv seat rem (i + 1) outIdx irNext
            (by omega) (by omega) (by omega)
            (by simp [irNext, IRState.setSlot, hin])
            (by simp [irNext, IRState.setSlot, hs2])
            (by simp [irNext, IRState.setSlot, hs5])
            (by simp [irNext, IRState.setSlot, hs6])
            (by simp [irNext, IRState.setSlot, hs7])
            (by simp [irNext]) (by simp [irNext, IRState.setSlot, hs13]) (by simp [irNext])
            helt hstr
            (fun k hk j hj hjlt => hbound k hk j (by omega) hjlt)
            (fun x => by
              simp only [irNext, IRState.setSlot]
              rw [hmem x]
              constructor
              · rintro ⟨hxne, j, hj, hjx⟩; exact ⟨hxne, j, by omega, hjx⟩
              · rintro ⟨hxne, j, hj, hjx⟩
                by_cases hji : j = i
                · subst hji
                  rw [heqSeat, bv64_toNat_ofNat_lt (by have := seat.isLt; omega)] at hjx
                  exact absurd (Fin.ext hjx.symm) hxne
                · exact ⟨hxne, j, by omega, hjx⟩)
            hzero heff
      · have hieq : i = (st0.getD 0 0#64).toNat := by omega
        have hcond : (ir.slots 10 != 0#64) = false := by simp [-List.getD_eq_getElem?_getD, hs10, hieq]
        exact ⟨outIdx, ir, evalWhile_false _ (rem + 1) _ _ ir hcond, by omega, hs5, hs13,
          helt, hstr, by simpa [-List.getD_eq_getElem?_getD, hieq] using hmem, hzero, heff⟩

/-- Exact execution theorem for `seatsSortedSetIR` on every valid sorted-set state `st` and `SeatsInput`. -/
theorem seatsSortedSetIR_eval_spec (st : List U64) (hinv : SortedSetInv st) (inp : SeatsInput) :
    let (cmd, a0, a1, a2) := inp.toCmdArgs
    ∃ res : IRResult,
      evalIRProg seatsSortedSetIR (IRInput.ofMachine st cmd a0 a1 a2) = some res ∧
      SortedSetInv res.outWords ∧
      seatsAbstractContract.step (sortedSetDenotes st) inp
        (sortedSetDenotes res.outWords)
        (decodeSeatsOutcome res.status res.reply)
        res.effects := by
  have hlenLe := hinv.countLe
  let len := (st.getD 0 0#64).toNat
  have hst0 : st.getD 0 0#64 = BitVec.ofNat 64 len := by
    apply BitVec.eq_of_toNat_eq
    rw [bv64_toNat_ofNat_lt (by omega)]
  cases inp with
  | reserve =>
      dsimp only [SeatsInput.toCmdArgs]
      unfold evalIRProg
      simp only [seatsSortedSetIR, IRStmt.seqList, evalIRStmt_seq, evalIRStmt_assignConst]
      rw [evalIRStmt_loadWord_ok _ _ _ _ _ (by simp; decide)]
      dsimp only
      rw [evalIRStmt_assignBinOp_some _ _ _ _ _ _
        (show evalIRBinOp .eq _ _ = some 1#64 by simp [evalIRBinOp, initIRState, IRInput.ofMachine])]
      dsimp only
      rw [evalIRStmt_ifThenElse_true _ _ _ _ _ (by simp)]
      simp only [evalIRStmt_seq]
      by_cases hfull : len = 64
      · -- FULL branch
        rw [evalIRStmt_assignBinOp_some _ _ _ _ _ _
          (show evalIRBinOp .eq _ _ = some 1#64 by
            simp [-List.getD_eq_getElem?_getD, evalIRBinOp, IRState.readBuf, initIRState, IRInput.ofMachine, hst0, hfull])]
        dsimp only
        rw [evalIRStmt_ifThenElse_true _ _ _ _ _ (by simp)]
        simp only [evalIRStmt_seq, evalIRStmt_assignConst]
        rw [evalIRStmt_assignBinOp_some _ _ _ _ _ _
          (show evalIRBinOp .ult _ _ = some 1#64 by simp [evalIRBinOp])]
        dsimp only
        let irStartFull : IRState :=
          (((((((((initIRState (IRInput.ofMachine st 0#64 0#64 0#64 0#64)).setSlot 5 0#64).setSlot 6 1#64).setSlot 8 64#64).setSlot 7
            (((((initIRState (IRInput.ofMachine st 0#64 0#64 0#64 0#64)).setSlot 5 0#64).setSlot 6 1#64).setSlot 8 64#64).readBuf .inBuf 0)).setSlot 15 1#64).setSlot 15 1#64).setSlot 9 0#64).setSlot 14 65#64).setSlot 10 1#64
        obtain ⟨ir', hwhile, hs6, hout, heff⟩ :=
          sortedSet_copy65_loop st 65 0 irStartFull rfl rfl (by simp [irStartFull])
            (by simp [irStartFull]) (by simp [irStartFull]) (by simp [irStartFull])
            (fun k hk => by omega) rfl
        simp only [evalIRStmt_whileLoop]
        simp only [IRStmt.seqList] at hwhile
        rw [show (((((((((initIRState (IRInput.ofMachine st 0#64 0#64 0#64 0#64)).setSlot 5 0#64).setSlot 6 1#64).setSlot 8 64#64).setSlot 7
          (((((initIRState (IRInput.ofMachine st 0#64 0#64 0#64 0#64)).setSlot 5 0#64).setSlot 6 1#64).setSlot 8 64#64).readBuf .inBuf
            (((((initIRState (IRInput.ofMachine st 0#64 0#64 0#64 0#64)).setSlot 5 0#64).setSlot 6 1#64).setSlot 8 64#64).slots 5).toNat)).setSlot 15 1#64).setSlot 15 1#64).setSlot 9 0#64).setSlot 14 65#64).setSlot 10 1#64 = irStartFull by rfl]
        rw [hwhile]
        dsimp only
        rw [evalIRStmt_returnReject_machine]
        dsimp only
        have houtEq : readIROutWords ir' 65 = st := by
          apply List.ext_getElem
          · simp [hinv.len65]
          · intro k hk1 hk2
            rw [readIROutWords_getElem ir' 65 k (by simpa using hk1),
                hout k (by simpa using hk1), list_getD_eq_getElem st 0#64 hk2]
        refine ⟨_, rfl, ?_, Or.inr ⟨?_, ?_, rfl, heff⟩⟩
        · simpa [houtEq] using hinv
        · rintro ⟨k, hk⟩
          have hid := sorted_full_eq_id hinv hfull k.val k.isLt
          have hmem : sortedSetDenotes st k = true :=
            (sortedSetDenotes_eq_true_iff st k).mpr ⟨k.val, by omega, hid⟩
          rw [hmem] at hk; cases hk
        · simp [houtEq]
      · -- NOT FULL branch (len < 64)
        have hlenLt : len < 64 := by omega
        have hne64 : (BitVec.ofNat 64 len == 64#64) = false := by
          apply beq_false_of_ne; intro h
          have hn := congrArg BitVec.toNat h
          rw [bv64_toNat_ofNat_lt (by omega)] at hn
          have h64 : (64#64 : U64).toNat = 64 := rfl
          omega
        rw [evalIRStmt_assignBinOp_some _ _ _ _ _ _
          (show evalIRBinOp .eq _ _ = some 0#64 by
            simp [-List.getD_eq_getElem?_getD, evalIRBinOp, IRState.readBuf, initIRState, IRInput.ofMachine, hst0, hne64])]
        dsimp only
        rw [evalIRStmt_ifThenElse_false _ _ _ _ _ (by simp)]
        simp only [evalIRStmt_seq, evalIRStmt_assignConst]
        rw [evalIRStmt_assignBinOp_some _ _ _ _ _ _
          (show evalIRBinOp .ult _ _ = some (if 0 < len then 1#64 else 0#64) by
            simp [-List.getD_eq_getElem?_getD, evalIRBinOp, IRState.readBuf, initIRState, IRInput.ofMachine, hst0,
              bv64_ult_ofNat 0 len (by decide) (by omega)])]
        dsimp only
        -- Evaluate the initial pre-loop `ifThenElse 10`
        let irPreInit : IRState :=
          ((((((((initIRState (IRInput.ofMachine st 0#64 0#64 0#64 0#64)).setSlot 5 0#64).setSlot 6 1#64).setSlot 8 64#64).setSlot 7
            (((((initIRState (IRInput.ofMachine st 0#64 0#64 0#64 0#64)).setSlot 5 0#64).setSlot 6 1#64).setSlot 8 64#64).readBuf .inBuf 0)).setSlot 15 1#64).setSlot 15 0#64).setSlot 9 0#64).setSlot 10 (if 0 < len then 1#64 else 0#64)
        have hinitCond :
            ∃ ir0,
              evalIRStmt .machine
                (.ifThenElse 10
                  (.seqList
                    [ .assignBinOp 11 .add 9 6
                    , .loadWord 12 .inBuf 11
                    , .assignBinOp 10 .eq 12 9
                    ]) .nop)
                irPreInit = .cont ir0 ∧
              ir0.inMem = (fun k => st.getD k 0#64) ∧
              ir0.slots 5 = 0#64 ∧ ir0.slots 6 = 1#64 ∧
              ir0.slots 7 = BitVec.ofNat 64 len ∧ ir0.slots 9 = 0#64 ∧
              ir0.slots 10 = (if 0 < len ∧ st.getD 1 0#64 = 0#64 then 1#64 else 0#64) ∧
              (∀ k, ir0.outMem k = 0#64) ∧ ir0.effects = [] := by
          dsimp only [irPreInit]
          by_cases h0lt : 0 < len
          · simp only [h0lt, ↓reduceIte]
            rw [evalIRStmt_ifThenElse_true _ _ _ _ _ (by simp)]
            simp only [IRStmt.seqList, evalIRStmt_seq]
            rw [evalIRStmt_assignBinOp_some _ _ _ _ _ _
              (show evalIRBinOp .add _ _ = some 1#64 by simp [evalIRBinOp])]
            dsimp only
            rw [evalIRStmt_loadWord_ok _ _ _ _ _ (by simp; decide)]
            dsimp only
            rw [evalIRStmt_assignBinOp_some _ _ _ _ _ _
              (show evalIRBinOp .eq _ _ = some (if st.getD 1 0#64 == 0#64 then 1#64 else 0#64) by
                simp [-List.getD_eq_getElem?_getD, evalIRBinOp, IRState.readBuf, initIRState, IRInput.ofMachine])]
            refine ⟨_, rfl, rfl, by simp, by simp,
              by simp [-List.getD_eq_getElem?_getD, IRState.readBuf, initIRState, IRInput.ofMachine, hst0], by simp, ?_,
              fun _ => rfl, rfl⟩
            by_cases heq0 : st.getD 1 0#64 = 0#64
            · simp [-List.getD_eq_getElem?_getD, heq0]
            · simp [-List.getD_eq_getElem?_getD, heq0, beq_false_of_ne heq0]
          · simp only [h0lt, ↓reduceIte]
            rw [evalIRStmt_ifThenElse_false _ _ _ _ _ (by simp)]
            exact ⟨_, rfl, rfl, by simp, by simp,
              by simp [-List.getD_eq_getElem?_getD, IRState.readBuf, initIRState, IRInput.ofMachine, hst0], by simp,
              by simp, fun _ => rfl, rfl⟩
        obtain ⟨ir0, hinitEval, hin0, hs50, hs60, hs70, hs90, hs100, hout0, heff0⟩ := hinitCond
        simp only [IRStmt.seqList] at hinitEval
        rw [show ((((((((initIRState (IRInput.ofMachine st 0#64 0#64 0#64 0#64)).setSlot 5 0#64).setSlot 6 1#64).setSlot 8 64#64).setSlot 7
          (((((initIRState (IRInput.ofMachine st 0#64 0#64 0#64 0#64)).setSlot 5 0#64).setSlot 6 1#64).setSlot 8 64#64).readBuf .inBuf
            (((((initIRState (IRInput.ofMachine st 0#64 0#64 0#64 0#64)).setSlot 5 0#64).setSlot 6 1#64).setSlot 8 64#64).slots 5).toNat)).setSlot 15 1#64).setSlot 15 0#64).setSlot 9 0#64).setSlot 10 (if 0 < len then 1#64 else 0#64) = irPreInit by rfl]
        rw [hinitEval]; dsimp only
        obtain ⟨pos, ir1, hgap, hposLe, hposStop, hpreEq, hin1, hs51, hs61, hs71, hs91,
          houtPre1, houtZero1, heff1⟩ :=
          sortedSet_gap_loop st len hlenLt 64 0 ir0 rfl (by omega) hin0 hs50 hs60 hs70 hs90 hs100
            (fun k hk => by omega) (fun k _ => hout0 k) (fun k hk => by omega) heff0
        simp only [evalIRStmt_whileLoop]
        simp only [IRStmt.seqList] at hgap
        rw [hgap]; dsimp only
        have hp1_nat : (BitVec.ofNat 64 (pos + 1)).toNat = pos + 1 := bv64_toNat_ofNat_lt (by omega)
        rw [evalIRStmt_assignBinOp_some _ _ _ _ _ _
          (show evalIRBinOp .add _ _ = some (BitVec.ofNat 64 (pos + 1)) by
            simp [evalIRBinOp, hs91, hs61, bv64_ofNat_add])]
        dsimp only
        rw [evalIRStmt_storeWord_ok _ _ _ _ _ (by simp [hp1_nat]; unfold MAX_ARRAY_LEN; omega)]
        dsimp only
        rw [evalIRStmt_assignMov]
        dsimp only
        rw [evalIRStmt_assignBinOp_some _ _ _ _ _ _
          (show evalIRBinOp .ult _ _ = some (if pos < len then 1#64 else 0#64) by
            simp [evalIRBinOp, hs91, hs71, bv64_ult_ofNat pos len (by omega) (by omega)])]
        dsimp only
        let irPreShift : IRState :=
          ((((ir1.setSlot 11 (BitVec.ofNat 64 (pos + 1))).writeBuf .outBuf
            (BitVec.ofNat 64 (pos + 1)).toNat (ir1.slots 9)).setSlot 13
            (ir1.slots 9)).setSlot 10 (if pos < len then 1#64 else 0#64))
        obtain ⟨ir2, hshift, hs52, hs62, hs72, hs92, houtPre2, houtPos2, houtMid2, houtZero2, heff2⟩ :=
          sortedSet_shift_loop st len pos hlenLt 64 pos irPreShift (by omega) (by omega) hposLe
            (by simp [irPreShift, IRState.setSlot, IRState.writeBuf, hin1])
            (by simp [irPreShift, IRState.setSlot, IRState.writeBuf, hs51])
            (by simp [irPreShift, IRState.setSlot, IRState.writeBuf, hs61])
            (by simp [irPreShift, IRState.setSlot, IRState.writeBuf, hs71])
            (by simp [irPreShift, IRState.setSlot, IRState.writeBuf, hs91])
            (by simp [irPreShift, IRState.setSlot, IRState.writeBuf, hs91])
            (by simp [irPreShift])
            (fun k hk => by
              have hne : k + 1 ≠ pos + 1 := by omega
              simp only [irPreShift, IRState.setSlot, IRState.writeBuf, hp1_nat, hne, ↓reduceIte]
              exact houtPre1 k hk)
            (by simp [irPreShift, IRState.setSlot, IRState.writeBuf, hp1_nat, hs91])
            (fun k h1 h2 => by omega)
            (fun k hk => by
              have hne : k ≠ pos + 1 := by omega
              simp only [irPreShift, IRState.setSlot, IRState.writeBuf, hp1_nat, hne, ↓reduceIte]
              exact houtZero1 k (by omega))
            (by simp [irPreShift, IRState.setSlot, IRState.writeBuf, heff1])
        simp only [IRStmt.seqList] at hshift
        have hirPreEq :
            ((((ir1.setSlot 11 (BitVec.ofNat 64 (pos + 1))).writeBuf .outBuf
                ((ir1.setSlot 11 (BitVec.ofNat 64 (pos + 1))).slots 11).toNat
                ((ir1.setSlot 11 (BitVec.ofNat 64 (pos + 1))).slots 9)).setSlot 13
              (((ir1.setSlot 11 (BitVec.ofNat 64 (pos + 1))).writeBuf .outBuf
                ((ir1.setSlot 11 (BitVec.ofNat 64 (pos + 1))).slots 11).toNat
                ((ir1.setSlot 11 (BitVec.ofNat 64 (pos + 1))).slots 9)).slots 9)).setSlot 10
              (if pos < len then 1#64 else 0#64)) = irPreShift := rfl
        rw [hirPreEq]
        rw [hshift]; dsimp only
        rw [evalIRStmt_assignBinOp_some _ _ _ _ _ _
          (show evalIRBinOp .add _ _ = some (BitVec.ofNat 64 (len + 1)) by
            simp [evalIRBinOp, hs72, hs62, bv64_ofNat_add])]
        dsimp only
        rw [evalIRStmt_storeWord_ok _ _ _ _ _ (by simp [hs52]; decide)]
        dsimp only
        rw [evalIRStmt_returnOk_machine]
        dsimp only
        have hs52nat : ((ir2.setSlot 14 (BitVec.ofNat 64 (len + 1))).slots 5).toNat = 0 := by
          simp [hs52]
        have hs14_2 : (ir2.setSlot 14 (BitVec.ofNat 64 (len + 1))).slots 14 = BitVec.ofNat 64 (len + 1) := rfl
        rw [hs52nat, hs14_2]
        let irFin := (ir2.setSlot 14 (BitVec.ofNat 64 (len + 1))).writeBuf .outBuf 0 (BitVec.ofNat 64 (len + 1))
        have hirFin_out : ∀ k, irFin.outMem k = if k = 0 then BitVec.ofNat 64 (len + 1) else ir2.outMem k := by
          intro k; simp [irFin, IRState.writeBuf, IRState.setSlot]
        have hposLt64 : pos < 64 := by omega
        have hposSeat : Seat := ⟨pos, hposLt64⟩
        -- Prove `pos < st[j+1]` for all `pos ≤ j < len`
        have hgtTail : ∀ j, pos ≤ j → j < len → pos < (st.getD (j + 1) 0#64).toNat := by
          intro j hpj hjlt
          have hposGt : pos < (st.getD (pos + 1) 0#64).toNat := by
            have hge := sorted_ge_index hinv pos (by omega)
            have hne := hposStop (by omega)
            have hneNat : (st.getD (pos + 1) 0#64).toNat ≠ pos := by
              intro heq; apply hne
              apply BitVec.eq_of_toNat_eq
              rw [heq, bv64_toNat_ofNat_lt (by omega)]
            omega
          by_cases hjp : j = pos
          · subst hjp; exact hposGt
          · have hlt := hinv.strict pos j (by omega) (by omega)
            omega
        -- New state `readIROutWords irFin 65` satisfies `SortedSetInv`
        have hlen1Lt : len + 1 < 2 ^ 64 := by omega
        have hlen0 : ((readIROutWords irFin 65).getD 0 0#64).toNat = len + 1 := by
          rw [readIROutWords_getD irFin 65 0 (by decide), hirFin_out 0]
          simp only [↓reduceIte]
          exact bv64_toNat_ofNat_lt hlen1Lt
        have hElem : ∀ i, i < len + 1 →
            ((readIROutWords irFin 65).getD (i + 1) 0#64).toNat =
              if i < pos then i
              else if i = pos then pos
              else (st.getD i 0#64).toNat := by
          intro i hi
          rw [readIROutWords_getD irFin 65 (i + 1) (by omega), hirFin_out (i + 1)]
          simp only [Nat.succ_ne_zero, ↓reduceIte]
          by_cases h1 : i < pos
          · simp only [h1, ↓reduceIte]
            rw [houtPre2 i h1, bv64_toNat_ofNat_lt (by omega)]
          · by_cases h2 : i = pos
            · subst h2; simp only [h1, ↓reduceIte]
              rw [houtPos2, bv64_toNat_ofNat_lt (by omega)]
            · simp only [h1, h2, ↓reduceIte]
              have hmid := houtMid2 (i - 1) (by omega) (by omega)
              have hEq1 : i - 1 + 2 = i + 1 := by omega
              have hEq2 : i - 1 + 1 = i := by omega
              rw [hEq1, hEq2] at hmid
              rw [hmid]
        have hNewInv : SortedSetInv (readIROutWords irFin 65) := by
          refine ⟨by simp, by rw [hlen0]; omega, ?_, ?_, ?_⟩
          · intro i hi
            rw [hlen0] at hi
            rw [hElem i hi]
            split
            · omega
            · split
              · omega
              · have hEq : i - 1 + 1 = i := by omega
                rw [← hEq]
                exact hinv.elemLt (i - 1) (by omega)
          · intro i j hij hj
            rw [hlen0] at hj
            rw [hElem i (by omega), hElem j hj]
            by_cases hi1 : i < pos <;> by_cases hj1 : j < pos
            · simp [hi1, hj1]; omega
            · by_cases hj2 : j = pos
              · simp [hi1, hj2]
              · simp only [hi1, hj1, hj2, ↓reduceIte]
                have hgt := hgtTail (j - 1) (by omega) (by omega)
                have hEq : j - 1 + 1 = j := by omega
                rw [hEq] at hgt; omega
            · omega
            · by_cases hi2 : i = pos
              · subst hi2
                have hj2 : j ≠ i := by omega
                simp only [Nat.lt_irrefl, hj1, hj2, ↓reduceIte]
                have hgt := hgtTail (j - 1) (by omega) (by omega)
                have hEq : j - 1 + 1 = j := by omega
                rw [hEq] at hgt; exact hgt
              · have hj2 : j ≠ pos := by omega
                simp only [hi1, hi2, hj1, hj2, ↓reduceIte]
                have hst := hinv.strict (i - 1) (j - 1) (by omega) (by omega)
                have hEi : i - 1 + 1 = i := by omega
                have hEj : j - 1 + 1 = j := by omega
                rw [hEi, hEj] at hst; exact hst
          · intro i hige hi64
            rw [hlen0] at hige
            rw [readIROutWords_getD irFin 65 (i + 1) (by omega), hirFin_out (i + 1)]
            simp only [Nat.succ_ne_zero, ↓reduceIte]
            exact houtZero2 (i + 1) (by omega)
        -- Prove `isMinFree` and `sortedSetDenotes (readIROutWords irFin 65) = insert pos`
        have hMinFree : (sortedSetDenotes st).isMinFree ⟨pos, hposLt64⟩ := by
          constructor
          · cases hcur : sortedSetDenotes st ⟨pos, hposLt64⟩ with
            | false => rfl
            | true =>
                obtain ⟨i, hilt, hval⟩ := (sortedSetDenotes_eq_true_iff st ⟨pos, hposLt64⟩).mp hcur
                dsimp only at hval
                by_cases hip : i < pos
                · have heq := hpreEq i hip
                  rw [heq, bv64_toNat_ofNat_lt (by omega)] at hval
                  omega
                · have hgt := hgtTail i (by omega) (by omega)
                  omega
          · intro j hj
            have hjlt : j.val < pos := hj
            apply (sortedSetDenotes_eq_true_iff st j).mpr
            refine ⟨j.val, by omega, ?_⟩
            rw [hpreEq j.val hjlt, bv64_toNat_ofNat_lt (by have := j.isLt; omega)]
        have hDenEq : sortedSetDenotes (readIROutWords irFin 65) =
            (sortedSetDenotes st).insert ⟨pos, hposLt64⟩ := by
          funext k
          apply Bool.eq_iff_iff.mpr
          rw [sortedSetDenotes_eq_true_iff]
          simp only [SeatSet.insert]
          by_cases hkpos : k = ⟨pos, hposLt64⟩
          · subst hkpos
            simp only [↓reduceIte, iff_true]
            refine ⟨pos, by rw [hlen0]; omega, ?_⟩
            rw [hElem pos (by omega)]
            simp
          · simp only [hkpos, ↓reduceIte]
            rw [sortedSetDenotes_eq_true_iff]
            have hkne : k.val ≠ pos := fun h => hkpos (Fin.ext h)
            constructor
            · rintro ⟨i, hi, hval⟩
              rw [hlen0] at hi
              rw [hElem i hi] at hval
              by_cases hi1 : i < pos
              · simp only [hi1, ↓reduceIte] at hval
                refine ⟨i, by omega, ?_⟩
                rw [hpreEq i hi1, bv64_toNat_ofNat_lt (by omega), hval]
              · by_cases hi2 : i = pos
                · subst hi2
                  simp only [Nat.lt_irrefl, ↓reduceIte] at hval
                  exact absurd hval.symm hkne
                · simp only [hi1, hi2, ↓reduceIte] at hval
                  refine ⟨i - 1, by omega, ?_⟩
                  have hEq : i - 1 + 1 = i := by omega
                  rw [hEq]; exact hval
            · rintro ⟨j, hj, hval⟩
              by_cases hjp : j < pos
              · refine ⟨j, by rw [hlen0]; omega, ?_⟩
                rw [hElem j (by omega)]
                simp only [hjp, ↓reduceIte]
                rw [hpreEq j hjp, bv64_toNat_ofNat_lt (by omega)] at hval
                exact hval
              · refine ⟨j + 1, by rw [hlen0]; omega, ?_⟩
                rw [hElem (j + 1) (by omega)]
                have h1 : ¬ (j + 1 < pos) := by omega
                have h2 : j + 1 ≠ pos := by omega
                simp only [h1, h2, ↓reduceIte]
                exact hval
        refine ⟨_, rfl, hNewInv, Or.inl ⟨⟨pos, hposLt64⟩, hMinFree, hDenEq, ?_, ?_⟩⟩
        · simp [decodeSeatsOutcome, hs92, IRState.writeBuf, IRState.setSlot]
        · simp [IRState.writeBuf, IRState.setSlot, heff2]
  | release seat =>
      dsimp only [SeatsInput.toCmdArgs]
      unfold evalIRProg
      simp only [seatsSortedSetIR, IRStmt.seqList, evalIRStmt_seq, evalIRStmt_assignConst]
      rw [evalIRStmt_loadWord_ok _ _ _ _ _ (by simp; decide)]
      dsimp only
      rw [evalIRStmt_assignBinOp_some _ _ _ _ _ _
        (show evalIRBinOp .eq _ _ = some 0#64 by simp [evalIRBinOp, initIRState, IRInput.ofMachine])]
      dsimp only
      rw [evalIRStmt_ifThenElse_false _ _ _ _ _ (by simp)]
      simp only [evalIRStmt_seq, evalIRStmt_assignConst]
      rw [evalIRStmt_assignBinOp_some _ _ _ _ _ _
        (show evalIRBinOp .ult _ _ = some (if 0 < len then 1#64 else 0#64) by
          simp [-List.getD_eq_getElem?_getD, evalIRBinOp, IRState.readBuf, initIRState, IRInput.ofMachine, hst0,
            bv64_ult_ofNat 0 len (by decide) (by omega)])]
      dsimp only
      let irRelStart : IRState :=
        ((((((((initIRState (IRInput.ofMachine st 1#64 (BitVec.ofNat 64 seat.val) 0#64 0#64)).setSlot 5 0#64).setSlot 6 1#64).setSlot 8 64#64).setSlot 7
          (((((initIRState (IRInput.ofMachine st 1#64 (BitVec.ofNat 64 seat.val) 0#64 0#64)).setSlot 5 0#64).setSlot 6 1#64).setSlot 8 64#64).readBuf .inBuf 0)).setSlot 15 0#64).setSlot 9 0#64).setSlot 13 0#64).setSlot 10 (if 0 < len then 1#64 else 0#64)
      obtain ⟨outIdx, ir1, hloop, houtLe, hs51, hs131, helt, hstr, hmem, hzero, heff1⟩ :=
        sortedSet_release_loop st hinv seat 64 0 0 irRelStart rfl (by omega) (by omega)
          rfl (by simp [irRelStart, initIRState, IRInput.ofMachine]) (by simp [irRelStart]) (by simp [irRelStart])
          (by simp only [irRelStart, IRState.setSlot, IRState.readBuf, initIRState, IRInput.ofMachine, ↓reduceIte]; exact hst0)
          (by simp [irRelStart]) (by simp [irRelStart])
          (by simp only [irRelStart, IRState.setSlot, ↓reduceIte]; rfl)
          (fun k hk => by omega) (fun k1 k2 _ hk2 => by omega)
          (fun k hk _ _ _ => by omega)
          (fun x => by constructor <;> (rintro ⟨_, h, _⟩; omega))
          (fun _ _ => rfl) rfl
      simp only [evalIRStmt_whileLoop]
      simp only [IRStmt.seqList] at hloop
      rw [show ((((((((initIRState (IRInput.ofMachine st 1#64 (BitVec.ofNat 64 seat.val) 0#64 0#64)).setSlot 5 0#64).setSlot 6 1#64).setSlot 8 64#64).setSlot 7
        (((((initIRState (IRInput.ofMachine st 1#64 (BitVec.ofNat 64 seat.val) 0#64 0#64)).setSlot 5 0#64).setSlot 6 1#64).setSlot 8 64#64).readBuf .inBuf
          (((((initIRState (IRInput.ofMachine st 1#64 (BitVec.ofNat 64 seat.val) 0#64 0#64)).setSlot 5 0#64).setSlot 6 1#64).setSlot 8 64#64).slots 5).toNat)).setSlot 15 0#64).setSlot 9 0#64).setSlot 13 0#64).setSlot 10 (if 0 < len then 1#64 else 0#64) = irRelStart by rfl]
      rw [hloop]; dsimp only
      rw [evalIRStmt_storeWord_ok _ _ _ _ _ (by simp [hs51]; decide)]
      dsimp only
      rw [evalIRStmt_returnOk_machine]
      dsimp only
      have hs51nat : (ir1.slots 5).toNat = 0 := by rw [hs51]; rfl
      rw [hs51nat, hs131]
      let irFin := ir1.writeBuf .outBuf 0 (BitVec.ofNat 64 outIdx)
      have hirFin_out : ∀ k, irFin.outMem k = if k = 0 then BitVec.ofNat 64 outIdx else ir1.outMem k := by
        intro k; simp [irFin, IRState.writeBuf]
      have houtLt : outIdx < 2 ^ 64 := by omega
      have hlen0 : ((readIROutWords irFin 65).getD 0 0#64).toNat = outIdx := by
        rw [readIROutWords_getD irFin 65 0 (by decide), hirFin_out 0]
        simp only [↓reduceIte]
        exact bv64_toNat_ofNat_lt houtLt
      have hNewInv : SortedSetInv (readIROutWords irFin 65) := by
        refine ⟨by simp, by rw [hlen0]; omega, ?_, ?_, ?_⟩
        · intro i hi; rw [hlen0] at hi
          rw [readIROutWords_getD irFin 65 (i + 1) (by omega), hirFin_out (i + 1)]
          simp only [Nat.succ_ne_zero, ↓reduceIte]
          exact helt i hi
        · intro i j hij hj; rw [hlen0] at hj
          rw [readIROutWords_getD irFin 65 (i + 1) (by omega), hirFin_out (i + 1),
              readIROutWords_getD irFin 65 (j + 1) (by omega), hirFin_out (j + 1)]
          simp only [Nat.succ_ne_zero, ↓reduceIte]
          exact hstr i j hij hj
        · intro i hige hi64; rw [hlen0] at hige
          rw [readIROutWords_getD irFin 65 (i + 1) (by omega), hirFin_out (i + 1)]
          simp only [Nat.succ_ne_zero, ↓reduceIte]
          exact hzero (i + 1) (by omega)
      have hDenEq : sortedSetDenotes (readIROutWords irFin 65) =
          (sortedSetDenotes st).erase seat := by
        funext x
        apply Bool.eq_iff_iff.mpr
        rw [sortedSetDenotes_eq_true_iff]
        simp only [SeatSet.erase]
        by_cases hxs : x = seat
        · subst hxs
          simp only [↓reduceIte, Bool.false_eq_true, iff_false]
          rintro ⟨k, hk, hval⟩
          rw [hlen0] at hk
          rw [readIROutWords_getD irFin 65 (k + 1) (by omega), hirFin_out (k + 1)] at hval
          simp only [Nat.succ_ne_zero, ↓reduceIte] at hval
          exact ((hmem x).mp ⟨k, hk, hval⟩).1 rfl
        · simp only [hxs, ↓reduceIte]
          rw [sortedSetDenotes_eq_true_iff]
          constructor
          · rintro ⟨k, hk, hval⟩
            rw [hlen0] at hk
            rw [readIROutWords_getD irFin 65 (k + 1) (by omega), hirFin_out (k + 1)] at hval
            simp only [Nat.succ_ne_zero, ↓reduceIte] at hval
            exact ((hmem x).mp ⟨k, hk, hval⟩).2
          · rintro ⟨j, hj, hval⟩
            obtain ⟨k, hk, hkv⟩ := (hmem x).mpr ⟨hxs, j, hj, hval⟩
            refine ⟨k, by rw [hlen0]; exact hk, ?_⟩
            rw [readIROutWords_getD irFin 65 (k + 1) (by omega), hirFin_out (k + 1)]
            simp only [Nat.succ_ne_zero, ↓reduceIte]
            exact hkv
      refine ⟨_, rfl, hNewInv, hDenEq, ?_, ?_⟩
      · simp [decodeSeatsOutcome, hs51, IRState.writeBuf]
      · simp [IRState.writeBuf, heff1]

/-- Abstraction relation linking concrete 65-word sorted-set states to `SeatSet`. -/
def R_sorted (sc : List U64) (sa : SeatSet) : Prop :=
  SortedSetInv sc ∧ sa = sortedSetDenotes sc

/-- Concrete `TransitionContract` induced by executing `seatsSortedSetIR`. -/
def seatsSortedSetContract : TransitionContract (List U64) SeatsInput U64 SeatsErr EffectRecord where
  init   := fun st => st = sortedSetInit
  inv    := fun st => SortedSetInv st
  dom    := fun _ _ => True
  accept := fun st inp =>
    match inp with
    | .reserve   => (sortedSetDenotes st).hasFree
    | .release _ => True
  step := fun st inp st' out effs =>
    let (cmd, a0, a1, a2) := inp.toCmdArgs
    ∃ res, evalIRProg seatsSortedSetIR (IRInput.ofMachine st cmd a0 a1 a2) = some res ∧
      st' = res.outWords ∧ out = decodeSeatsOutcome res.status res.reply ∧ effs = res.effects

/-- Helper: if a valid sorted-set has no free seats, its length must be `64`. -/
private theorem sortedSet_full_of_no_free {s : List U64}
    (hinv : SortedSetInv s) (hnf : ¬ (sortedSetDenotes s).hasFree) :
    (s.getD 0 0#64).toNat = 64 := by
  suffices ∀ k, k < 64 → k < (s.getD 0 0#64).toNat ∧ (s.getD (k + 1) 0#64).toNat = k by
    have h63 := this 63 (by decide)
    have hle := hinv.countLe
    omega
  intro k
  induction k with
  | zero =>
      intro _
      have hm : sortedSetDenotes s ⟨0, by decide⟩ = true := by
        cases hv : sortedSetDenotes s ⟨0, by decide⟩ with
        | true => rfl
        | false => exact absurd ⟨⟨0, by decide⟩, hv⟩ hnf
      obtain ⟨i, hi, hvi⟩ := (sortedSetDenotes_eq_true_iff s ⟨0, by decide⟩).mp hm
      dsimp only at hvi
      have hge := sorted_ge_index hinv i hi
      have hi0 : i = 0 := by omega
      subst hi0; exact ⟨hi, hvi⟩
  | succ k ih =>
      intro hk
      have ⟨hkl, hkv⟩ := ih (by omega)
      have hm : sortedSetDenotes s ⟨k + 1, hk⟩ = true := by
        cases hv : sortedSetDenotes s ⟨k + 1, hk⟩ with
        | true => rfl
        | false => exact absurd ⟨⟨k + 1, hk⟩, hv⟩ hnf
      obtain ⟨i, hi, hvi⟩ := (sortedSetDenotes_eq_true_iff s ⟨k + 1, hk⟩).mp hm
      dsimp only at hvi
      have hge := sorted_ge_index hinv i hi
      have hgt : k < i := by
        apply Classical.byContradiction; intro hle
        by_cases heq : i = k
        · subst heq; omega
        · have hst := hinv.strict i k (by omega) hkl; omega
      have hieq : i = k + 1 := by omega
      subst hieq; exact ⟨hi, hvi⟩

/-- Flagship target-independent refinement proof #2:
    `seatsSortedSetIR` totally refines the EXACT SAME `seatsAbstractContract`! -/
theorem seatsSortedSetIR_refines_seatsAbs :
    TotalRefines R_sorted seatsSortedSetContract seatsAbstractContract := by
  have href : Refines R_sorted seatsSortedSetContract seatsAbstractContract :=
    { init_sim := fun sc hi => by
        subst hi
        refine ⟨SeatSet.empty, rfl, sortedSetInit_inv, ?_⟩
        funext k; simp [SeatSet.empty, sortedSetDenotes, sortedSetInit]
      dom_preserve := fun _ _ _ _ _ _ _ => trivial
      accept_preserve := fun sc sa i ⟨_, hsa⟩ _ _ _ => by
        subst hsa
        cases i <;> simp [seatsSortedSetContract, seatsAbstractContract]
      step_sim := fun sc sa i sc' out effs ⟨hinv, hsa⟩ _ _ _ hstep => by
        subst hsa
        obtain ⟨res, heval, hsc', hout, heff⟩ := hstep
        subst hsc'; subst hout; subst heff
        obtain ⟨res0, heval0, hinv', hstepA⟩ := seatsSortedSetIR_eval_spec sc hinv i
        have hEq : res = res0 := Option.some.inj (heval.symm.trans heval0)
        subst hEq
        exact ⟨sortedSetDenotes res.outWords, hstepA, hinv', rfl⟩ }
  have hinv : InvPreserved seatsSortedSetContract := by
    refine ⟨fun s hi => by subst hi; exact sortedSetInit_inv, ?_⟩
    intro s i s' out effs hsInv _ hstep
    obtain ⟨res, heval, hs', _, _⟩ := hstep
    subst hs'
    obtain ⟨res0, heval0, hinv', _⟩ := seatsSortedSetIR_eval_spec s hsInv i
    have hEq : res = res0 := Option.some.inj (heval.symm.trans heval0)
    subst hEq; exact hinv'
  have htot : TotalOnDomain seatsSortedSetContract := by
    intro s i hsInv _
    obtain ⟨res, heval, _, _⟩ := seatsSortedSetIR_eval_spec s hsInv i
    exact ⟨res.outWords, decodeSeatsOutcome res.status res.reply, res.effects,
      res, heval, rfl, rfl, rfl⟩
  have hacc : AcceptIffLaw seatsSortedSetContract := fun s i s' out effs hsInv _ hstep =>
    href.preserves_acceptIff seatsAbstractContract_wellFormed.2.1 ⟨hsInv, rfl⟩ hsInv trivial trivial hstep
  have hrej : RejectPreservesLaw seatsSortedSetContract := by
    intro s i s' e effs hsInv _ hstep
    obtain ⟨res, heval, hs', hout, heff⟩ := hstep
    subst hs'; subst heff
    obtain ⟨res0, heval0, hinv', hstepA⟩ := seatsSortedSetIR_eval_spec s hsInv i
    have hEq : res = res0 := Option.some.inj (heval.symm.trans heval0)
    subst hEq
    cases i with
    | release _ =>
        obtain ⟨_, hok, _⟩ := hstepA
        rw [← hout] at hok; cases hok
    | reserve =>
        rcases hstepA with ⟨_, _, _, hok, _⟩ | ⟨hnf, hden', _, heff0⟩
        · rw [← hout] at hok; cases hok
        · have hlen64 : (s.getD 0 0#64).toNat = 64 := sortedSet_full_of_no_free hsInv hnf
          have hfull' : (res.outWords.getD 0 0#64).toNat = 64 :=
            sortedSet_full_of_no_free hinv' (by rw [hden']; exact hnf)
          refine ⟨?_, heff0⟩
          apply List.ext_getElem
          · rw [hinv'.len65, hsInv.len65]
          · intro k hk1 hk2
            rw [← list_getD_eq_getElem res.outWords 0#64 hk1,
                ← list_getD_eq_getElem s 0#64 hk2]
            cases k with
            | zero => apply BitVec.eq_of_toNat_eq; omega
            | succ j =>
                apply BitVec.eq_of_toNat_eq
                have hjlt : j < 64 := by rw [hinv'.len65] at hk1; omega
                rw [sorted_full_eq_id hinv' hfull' j hjlt, sorted_full_eq_id hsInv hlen64 j hjlt]
  have hnv : NonVacuousContract seatsSortedSetContract :=
    nonVacuous_of_laws hinv htot hacc
      ⟨sortedSetInit, rfl⟩
      ⟨sortedSetInit, .reserve, ⟨sortedSetInit, rfl, ReachableFrom.refl _⟩, trivial,
        ⟨⟨0, by decide⟩, by simp [sortedSetDenotes, sortedSetInit]⟩⟩
  exact ⟨⟨hinv, hacc, htot, hrej, hnv⟩, href⟩

/-- Cross-representation observational equivalence corollary:
    for EVERY `SeatsInput` on any concrete bitset state and sorted-set state denoting the
    SAME abstract `SeatSet`, `seatsBitsetIR` and `seatsSortedSetIR` produce IDENTICAL
    observable replies (`Outcome U64 SeatsErr`), IDENTICAL effects (`[]`), and post-states
    still denoting the SAME abstract `SeatSet`! -/
theorem seats_dual_repr_obs_equiv
    (scB scS : List U64) (sa : SeatSet) (inp : SeatsInput)
    (hB : R_bitset scB sa) (hS : R_sorted scS sa)
    {scB' scS' : List U64} {outB outS : Outcome U64 SeatsErr} {effB effS : List EffectRecord}
    (hstepB : seatsBitsetContract.step scB inp scB' outB effB)
    (hstepS : seatsSortedSetContract.step scS inp scS' outS effS) :
    outB = outS ∧ effB = effS ∧ ∃ sa', R_bitset scB' sa' ∧ R_sorted scS' sa' := by
  obtain ⟨mask, rfl, hdenB⟩ := hB
  obtain ⟨sa1, hstepA1, hB'⟩ :=
    seatsBitsetIR_refines_seatsAbs.2.step_sim [mask] sa inp scB' outB effB
      ⟨mask, rfl, hdenB⟩ rfl trivial trivial hstepB
  obtain ⟨sa2, hstepA2, hS'⟩ :=
    seatsSortedSetIR_refines_seatsAbs.2.step_sim scS sa inp scS' outS effS
      hS hS.1 trivial trivial hstepS
  obtain ⟨hsaEq, houtEq, heffEq⟩ :=
    seatsAbstractContract_deterministic sa inp sa1 outB effB sa2 outS effS
      trivial trivial hstepA1 hstepA2
  subst hsaEq
  exact ⟨houtEq, heffEq, sa1, hB', hS'⟩

/-! ============================================================================
    5. Target-Independent Shared Algorithm #3: `searchArgminIR` (Pure, Branchless Select)
    ============================================================================ -/

/-- `WrelaIR` pure program finding the smallest index minimizing a non-empty bounded
    `U64` array (`tie = smallest`), using branchless `select` inside the scan loop. -/
noncomputable def searchArgminIR : IRProg where
  name       := "search_argmin"
  mode       := .pure
  outWords   := 0
  maxEffects := 0
  body := .seqList
    [ .assignConst 5 0#64
    , .assignConst 6 1#64
    , .loadWord 7 .inBuf 5
    , .assignConst 8 0#64
    , .assignConst 9 1#64
    , .assignBinOp 10 .ult 9 0
    , .whileLoop MAX_ARRAY_LEN 10
        (.seqList
          [ .loadWord 11 .inBuf 9
          , .assignBinOp 12 .ult 11 7
          , .select 7 12 11 7
          , .select 8 12 9 8
          , .assignBinOp 9 .add 9 6
          , .assignBinOp 10 .ult 9 0
          ])
    , .returnOk 8
    ]

theorem searchArgminIR_wf : searchArgminIR.wf :=
  ⟨IRStmt.wfSlots_of_bool (by decide), by decide, by decide⟩

/-- Declarative specification of smallest-index argmin on a non-empty bounded `U64` array. -/
def IsArgminSmallest (xs : List U64) (idx : U64) : Prop :=
  ∃ hlt : idx.toNat < xs.length,
    (∀ (j : Nat) (hj : j < xs.length), (xs[idx.toNat]'hlt).toNat ≤ (xs[j]'hj).toNat) ∧
    (∀ (j : Nat) (hj : j < xs.length), j < idx.toNat → (xs[idx.toNat]'hlt).toNat < (xs[j]'hj).toNat)

/-- Pure relational contract for `search_argmin`. -/
def searchArgminAbstractContract : TransitionContract Unit (List U64) U64 Unit EffectRecord where
  init   := fun _ => True
  inv    := fun _ => True
  dom    := fun _ xs => 1 ≤ xs.length ∧ xs.length ≤ MAX_ARRAY_LEN
  accept := fun _ _ => True
  step   := fun _ xs s' out effs =>
    s' = () ∧ effs = [] ∧ ∃ idx, out = .ok idx ∧ IsArgminSmallest xs idx

/-- Inductive loop-invariant proof for `searchArgminIR`. -/
private theorem searchArgmin_loop_spec (xs : List U64)
    (h1len : 1 ≤ xs.length) (hmax : xs.length ≤ MAX_ARRAY_LEN) :
    ∀ (rem i bi : Nat) (ir : IRState),
      xs.length - i ≤ rem →
      1 ≤ i →
      (hile : i ≤ xs.length) →
      (hbi : bi < i) →
      ir.inMem = (fun k => xs.getD k 0#64) →
      ir.slots 0 = BitVec.ofNat 64 xs.length →
      ir.slots 6 = 1#64 →
      ir.slots 7 = xs[bi]'(by omega) →
      ir.slots 8 = BitVec.ofNat 64 bi →
      ir.slots 9 = BitVec.ofNat 64 i →
      ir.slots 10 = (if i < xs.length then 1#64 else 0#64) →
      ir.effects = [] →
      (∀ (j : Nat) (hj : j < i), (xs[bi]'(by omega)).toNat ≤ (xs[j]'(by omega)).toNat) →
      (∀ (j : Nat) (hj : j < bi), (xs[bi]'(by omega)).toNat < (xs[j]'(by omega)).toNat) →
      ∃ (bi' : Nat) (hbi' : bi' < xs.length) (ir' : IRState),
        evalIRStmt.evalWhile .pure rem 10
          (.seqList
            [ .loadWord 11 .inBuf 9
            , .assignBinOp 12 .ult 11 7
            , .select 7 12 11 7
            , .select 8 12 9 8
            , .assignBinOp 9 .add 9 6
            , .assignBinOp 10 .ult 9 0
            ]) ir = .cont ir' ∧
        ir'.slots 8 = BitVec.ofNat 64 bi' ∧
        ir'.effects = [] ∧
        (∀ (j : Nat) (hj : j < xs.length), (xs[bi']'hbi').toNat ≤ (xs[j]'hj).toNat) ∧
        (∀ (j : Nat) (hj : j < xs.length), j < bi' → (xs[bi']'hbi').toNat < (xs[j]'hj).toNat)
  | 0, i, bi, ir, hrem, _, hile, hbi, _, _, _, _, hs8, _, hs10, heff, hle, hst => by
      have hieq : i = xs.length := by omega
      subst hieq
      exact ⟨bi, hbi, ir, evalWhile_false _ 0 _ _ ir (by simp [hs10]), hs8, heff, hle,
        fun j _ hj => hst j hj⟩
  | rem + 1, i, bi, ir, hrem, h1i, hile, hbi, hin, hs0, hs6, hs7, hs8, hs9, hs10, heff, hle, hst => by
      by_cases hilt : i < xs.length
      · have hcond : (ir.slots 10 != 0#64) = true := by simp [hs10, hilt]
        rw [evalWhile_true_succ _ rem _ _ ir hcond]
        have hi_nat : (BitVec.ofNat 64 i).toNat = i := bv64_toNat_ofNat_lt (by unfold MAX_ARRAY_LEN at hmax; omega)
        have hcur : xs.getD i 0#64 = xs[i]'hilt := list_getD_eq_getElem xs 0#64 hilt
        have hbestLt : bi < xs.length := by omega
        let better := BitVec.ult (xs[i]'hilt) (xs[bi]'hbestLt)
        have hbetDef : better = BitVec.ult (xs[i]'hilt) (xs[bi]'hbestLt) := rfl
        have hbody :
            evalIRStmt .pure
              (.seqList
                [ .loadWord 11 .inBuf 9
                , .assignBinOp 12 .ult 11 7
                , .select 7 12 11 7
                , .select 8 12 9 8
                , .assignBinOp 9 .add 9 6
                , .assignBinOp 10 .ult 9 0
                ]) ir =
            .cont ((((((ir.setSlot 11 (xs[i]'hilt)).setSlot 12
              (if better then 1#64 else 0#64)).setSlot 7
              (if better then xs[i]'hilt else xs[bi]'hbestLt)).setSlot 8
              (if better then BitVec.ofNat 64 i else BitVec.ofNat 64 bi)).setSlot 9
              (BitVec.ofNat 64 (i + 1))).setSlot 10
              (if i + 1 < xs.length then 1#64 else 0#64)) := by
          simp only [IRStmt.seqList, evalIRStmt_seq]
          rw [evalIRStmt_loadWord_ok _ _ _ _ _ (by rw [hs9, hi_nat]; omega)]
          dsimp only
          rw [evalIRStmt_assignBinOp_some _ _ _ _ _ _
            (show evalIRBinOp .ult _ _ = some (if better then 1#64 else 0#64) by
              simp [-List.getD_eq_getElem?_getD, evalIRBinOp, IRState.readBuf, hin, hs9, hi_nat, hcur, hs7, hbetDef])]
          dsimp only
          simp only [evalIRStmt_select]
          rw [evalIRStmt_assignBinOp_some _ _ _ _ _ _
            (show evalIRBinOp .add _ _ = some (BitVec.ofNat 64 (i + 1)) by
              simp [evalIRBinOp, hs9, hs6, bv64_ofNat_add])]
          dsimp only
          rw [evalIRStmt_assignBinOp_some _ _ _ _ _ _
            (show evalIRBinOp .ult _ _ = some (if i + 1 < xs.length then 1#64 else 0#64) by
              simp [evalIRBinOp, hs0, bv64_ult_ofNat (i + 1) xs.length (by unfold MAX_ARRAY_LEN at hmax; omega)
                (by unfold MAX_ARRAY_LEN at hmax; omega)])]
          by_cases hbet : better = true
          · simp [-List.getD_eq_getElem?_getD, hbet, IRState.readBuf, hin, hs9, hi_nat, hcur, IRState.setSlot]
          · have hbetF : better = false := Bool.eq_false_iff.mpr hbet
            simp [-List.getD_eq_getElem?_getD, hbetF, IRState.readBuf, hin, hs9, hi_nat, hcur, hs7, hs8, IRState.setSlot]
        rw [hbody]; dsimp only
        let irNext : IRState :=
          ((((((ir.setSlot 11 (xs[i]'hilt)).setSlot 12
            (if better then 1#64 else 0#64)).setSlot 7
            (if better then xs[i]'hilt else xs[bi]'hbestLt)).setSlot 8
            (if better then BitVec.ofNat 64 i else BitVec.ofNat 64 bi)).setSlot 9
            (BitVec.ofNat 64 (i + 1))).setSlot 10
            (if i + 1 < xs.length then 1#64 else 0#64))
        by_cases hbet : better = true
        · have hlt : (xs[i]'hilt).toNat < (xs[bi]'hbestLt).toNat := by
            rw [hbetDef, BitVec.ult] at hbet; exact of_decide_eq_true hbet
          exact searchArgmin_loop_spec xs h1len hmax rem (i + 1) i irNext (by omega) (by omega)
            (by omega) (by omega) (by simp [irNext, IRState.setSlot, hin]) (by simp [irNext, hs0]) (by simp [irNext, hs6])
            (by simp [irNext, hbet]) (by simp [irNext, hbet]) (by simp [irNext]) (by simp [irNext]) (by simp [irNext, heff])
            (fun j hj => by
              by_cases hji : j < i
              · have := hle j hji; omega
              · have heq : j = i := by omega
                subst heq; exact Nat.le_refl _)
            (fun j hj => by
              have := hle j hj; omega)
        · have hbetF : better = false := Bool.eq_false_iff.mpr hbet
          have hge : (xs[bi]'hbestLt).toNat ≤ (xs[i]'hilt).toNat := by
            rw [hbetDef, BitVec.ult] at hbetF
            have hnot := of_decide_eq_false hbetF; omega
          exact searchArgmin_loop_spec xs h1len hmax rem (i + 1) bi irNext (by omega) (by omega)
            (by omega) (by omega) (by simp [irNext, IRState.setSlot, hin]) (by simp [irNext, hs0]) (by simp [irNext, hs6])
            (by simp [irNext, hbetF]) (by simp [irNext, hbetF]) (by simp [irNext]) (by simp [irNext]) (by simp [irNext, heff])
            (fun j hj => by
              by_cases hji : j < i
              · exact hle j hji
              · have heq : j = i := by omega
                subst heq; exact hge)
            hst
      · have hieq : i = xs.length := by omega
        subst hieq
        exact ⟨bi, hbi, ir, evalWhile_false _ (rem + 1) _ _ ir (by simp [hs10]), hs8, heff, hle,
          fun j _ hj => hst j hj⟩

/-- Flagship target-independent pure correctness theorem for `searchArgminIR`. -/
theorem searchArgminIR_correct (xs : List U64)
    (h1len : 1 ≤ xs.length) (hmax : xs.length ≤ MAX_ARRAY_LEN) :
    ∃ res : IRResult,
      evalIRProg searchArgminIR (IRInput.ofPureArray xs) = some res ∧
      res.status = 1#64 ∧
      res.effects = [] ∧
      IsArgminSmallest xs res.reply := by
  unfold evalIRProg
  simp only [searchArgminIR, IRStmt.seqList, evalIRStmt_seq, evalIRStmt_assignConst]
  rw [evalIRStmt_loadWord_ok _ _ _ _ _ (by simp; decide)]
  dsimp only
  rw [evalIRStmt_assignBinOp_some _ _ _ _ _ _
    (show evalIRBinOp .ult _ _ = some (if 1 < xs.length then 1#64 else 0#64) by
      simp [evalIRBinOp, initIRState, IRInput.ofPureArray,
        bv64_ult_ofNat 1 xs.length (by decide) (by unfold MAX_ARRAY_LEN at hmax; omega)])]
  dsimp only
  have h0eq : xs.getD 0 0#64 = xs[0]'(by omega) := list_getD_eq_getElem xs 0#64 (by omega)
  let irStart : IRState :=
    (((((((initIRState (IRInput.ofPureArray xs)).setSlot 5 0#64).setSlot 6 1#64).setSlot 7
      ((((initIRState (IRInput.ofPureArray xs)).setSlot 5 0#64).setSlot 6 1#64).readBuf .inBuf 0)).setSlot 8 0#64).setSlot 9 1#64).setSlot 10
      (if 1 < xs.length then 1#64 else 0#64))
  obtain ⟨bi', hbi', ir', hwhile, hs8', heff', hle', hst'⟩ :=
    searchArgmin_loop_spec xs h1len hmax MAX_ARRAY_LEN 1 0 irStart (by omega) (by omega) h1len (by omega)
      rfl (by simp [irStart, initIRState, IRInput.ofPureArray]) (by simp [irStart])
      (by simp [-List.getD_eq_getElem?_getD, irStart, IRState.readBuf, initIRState, IRInput.ofPureArray, h0eq])
      (by simp [irStart]) (by simp [irStart]) (by simp [irStart]) rfl
      (fun j hj => by cases j with | zero => exact Nat.le_refl _ | succ _ => omega)
      (fun j hj => by omega)
  simp only [evalIRStmt_whileLoop]
  simp only [IRStmt.seqList] at hwhile
  rw [show (((((((initIRState (IRInput.ofPureArray xs)).setSlot 5 0#64).setSlot 6 1#64).setSlot 7
    ((((initIRState (IRInput.ofPureArray xs)).setSlot 5 0#64).setSlot 6 1#64).readBuf .inBuf
      ((((initIRState (IRInput.ofPureArray xs)).setSlot 5 0#64).setSlot 6 1#64).slots 5).toNat)).setSlot 8 0#64).setSlot 9 1#64).setSlot 10
    (if 1 < xs.length then 1#64 else 0#64)) = irStart by rfl]
  rw [hwhile]; dsimp only
  rw [evalIRStmt_returnOk_pure]
  dsimp only
  refine ⟨_, rfl, rfl, heff', ?_⟩
  have hbiNat : (BitVec.ofNat 64 bi').toNat = bi' := bv64_toNat_ofNat_lt (by unfold MAX_ARRAY_LEN at hmax; omega)
  rw [hs8']
  exact ⟨by rw [hbiNat]; exact hbi',
    fun j hj => by simpa only [hbiNat] using hle' j hj,
    fun j hj hlt => by rw [hbiNat] at hlt; simpa only [hbiNat] using hst' j hj hlt⟩

/-- Concrete `TransitionContract` induced by executing `searchArgminIR`. -/
def searchArgminIRContract : TransitionContract Unit (List U64) U64 Unit EffectRecord where
  init   := fun _ => True
  inv    := fun _ => True
  dom    := fun _ xs => 1 ≤ xs.length ∧ xs.length ≤ MAX_ARRAY_LEN
  accept := fun _ _ => True
  step   := fun _ xs s' out effs =>
    s' = () ∧ ∃ res, evalIRProg searchArgminIR (IRInput.ofPureArray xs) = some res ∧
      out = (if res.status == 1#64 then .ok res.reply else .reject ()) ∧ effs = res.effects

/-- Refinement proof linking `searchArgminIRContract` to `searchArgminAbstractContract`. -/
theorem searchArgminIR_refines_argminAbs :
    TotalRefines Eq searchArgminIRContract searchArgminAbstractContract := by
  have href : Refines Eq searchArgminIRContract searchArgminAbstractContract :=
    { init_sim := fun s _ => ⟨s, trivial, rfl⟩
      dom_preserve := fun _ _ _ _ _ _ hd => hd
      accept_preserve := fun _ _ _ _ _ _ _ => Iff.rfl
      step_sim := fun _ _ xs _ out effs _ _ _ hdom ⟨hs', res, heval, hout, heff⟩ => by
        subst hout; subst heff
        obtain ⟨res0, heval0, hst0, heff0, harg⟩ := searchArgminIR_correct xs hdom.1 hdom.2
        have hEq : res = res0 := Option.some.inj (heval.symm.trans heval0)
        subst hEq
        exact ⟨(), ⟨rfl, heff0, res.reply, by simp [hst0], harg⟩, hs'⟩ }
  have hinv : InvPreserved searchArgminIRContract :=
    ⟨fun _ _ => trivial, fun _ _ _ _ _ _ _ _ => trivial⟩
  have htot : TotalOnDomain searchArgminIRContract := by
    intro _ xs _ hdom
    obtain ⟨res, heval, _, _, _⟩ := searchArgminIR_correct xs hdom.1 hdom.2
    exact ⟨(), if res.status == 1#64 then .ok res.reply else .reject (), res.effects,
      rfl, res, heval, rfl, rfl⟩
  have hacc : AcceptIffLaw searchArgminIRContract := by
    intro _ xs _ out _ _ hdom ⟨_, res, heval, hout, _⟩
    subst hout
    obtain ⟨res0, heval0, hst0, _, _⟩ := searchArgminIR_correct xs hdom.1 hdom.2
    have hEq : res = res0 := Option.some.inj (heval.symm.trans heval0)
    subst hEq
    simp [hst0, searchArgminIRContract]
  have hrej : RejectPreservesLaw searchArgminIRContract := by
    intro s xs s' e effs _ hdom ⟨hs', res, heval, hout, _⟩
    obtain ⟨res0, heval0, hst0, _, _⟩ := searchArgminIR_correct xs hdom.1 hdom.2
    have hEq : res = res0 := Option.some.inj (heval.symm.trans heval0)
    subst hEq; simp [hst0] at hout
  have hnv : NonVacuousContract searchArgminIRContract :=
    nonVacuous_of_laws hinv htot hacc
      ⟨(), trivial⟩
      ⟨(), [7#64, 3#64, 9#64], ⟨(), trivial, ReachableFrom.refl ()⟩, ⟨by decide, by decide⟩, trivial⟩
  exact ⟨⟨hinv, hacc, htot, hrej, hnv⟩, href⟩

/-! ============================================================================
    6. Target-Independent Shared Algorithm #4: `fundedLedgerIR` (Conserving Transfer)
    ============================================================================ -/

/-- Number of accounts in the funded conserving ledger. -/
def LEDGER_ACCOUNTS : Nat := 8

/-- Funded non-trivial initial ledger state summing to 2,000 units. -/
def ledgerInitState : List U64 :=
  [1000#64, 500#64, 250#64, 100#64, 50#64, 50#64, 25#64, 25#64]

/-- Exact mathematical `Int` sum of all account balances (NEVER modular wraparound!). -/
def ledgerSumInt (st : List U64) : Int :=
  st.foldl (fun acc w => acc + (w.toNat : Int)) 0

/-- Ledger command payload: `transfer(src, dst, amt)`. -/
structure LedgerInput where
  src : U64
  dst : U64
  amt : U64
  deriving DecidableEq, BEq, Repr

/-- Ledger rejection domain. -/
inductive LedgerErr where
  | rejected

def LedgerErr.ctorIdx : LedgerErr → Nat
  | .rejected => 0

deriving instance DecidableEq, BEq, Repr for LedgerErr

def decodeLedgerOutcome (status reply : U64) : Outcome U64 LedgerErr :=
  if status == 1#64 then .ok reply else .reject .rejected

/-- Audit effect emitted on an accepted transfer. -/
def ledgerTransferEffect (inp : LedgerInput) : EffectRecord :=
  { tag := 1#64, arg0 := inp.src, arg1 := inp.dst, arg2 := inp.amt }

/-- Exact two-sided acceptance condition for a conserving ledger transfer. -/
def ledgerAccept (st : List U64) (inp : LedgerInput) : Prop :=
  inp.src.toNat < LEDGER_ACCOUNTS ∧
  inp.dst.toNat < LEDGER_ACCOUNTS ∧
  inp.src ≠ inp.dst ∧
  inp.amt.toNat ≤ (st.getD inp.src.toNat 0#64).toNat ∧
  (st.getD inp.dst.toNat 0#64).toNat + inp.amt.toNat < 2 ^ 64

/-- Declarative abstract contract for the funded conserving ledger machine. -/
def ledgerAbstractContract : TransitionContract (List U64) LedgerInput U64 LedgerErr EffectRecord where
  init   := fun st => st = ledgerInitState
  inv    := fun st => st.length = LEDGER_ACCOUNTS
  dom    := fun _ _ => True
  accept := ledgerAccept
  step   := fun st inp st' out effs =>
    st'.length = LEDGER_ACCOUNTS ∧
    ((ledgerAccept st inp ∧
      st'.getD inp.src.toNat 0#64 = st.getD inp.src.toNat 0#64 - inp.amt ∧
      st'.getD inp.dst.toNat 0#64 = st.getD inp.dst.toNat 0#64 + inp.amt ∧
      (∀ k, k < LEDGER_ACCOUNTS → k ≠ inp.src.toNat → k ≠ inp.dst.toNat →
        st'.getD k 0#64 = st.getD k 0#64) ∧
      out = .ok inp.amt ∧
      effs = [ledgerTransferEffect inp]) ∨
     (¬ ledgerAccept st inp ∧
      st' = st ∧
      out = .reject .rejected ∧
      effs = []))

/-- Helper lemma: updating one index of a list shifts `ledgerSumInt` by exact `Int` delta. -/
private theorem ledgerSumInt_eq_sum_range (st : List U64) :
    ledgerSumInt st = ((List.range st.length).map (fun k => ((st.getD k 0#64).toNat : Int))).sum := by
  unfold ledgerSumInt
  suffices ∀ (xs : List U64) (acc : Int),
      xs.foldl (fun a w => a + (w.toNat : Int)) acc =
        acc + ((List.range xs.length).map (fun k => ((xs.getD k 0#64).toNat : Int))).sum by
    simpa using this st 0
  intro xs
  induction xs with
  | nil => intro acc; simp
  | cons x rest ih =>
      intro acc
      simp only [List.foldl_cons, List.length_cons, List.range_succ_eq_map,
                 List.map_cons, List.map_map, Function.comp_def, List.sum_cons]
      rw [ih (acc + (x.toNat : Int))]
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      omega

private theorem sum_range_pointwise_cancel (n : Nat) (f g : Nat → Int) (a b : Nat) (d : Int)
    (ha : a < n) (hb : b < n) (hne : a ≠ b)
    (hfa : g a = f a - d) (hfb : g b = f b + d)
    (hother : ∀ k, k < n → k ≠ a → k ≠ b → g k = f k) :
    ((List.range n).map g).sum = ((List.range n).map f).sum := by
  suffices ∀ (m : Nat), m ≤ n →
      ((List.range m).map g).sum =
        ((List.range m).map f).sum + (if b < m then d else 0) - (if a < m then d else 0) by
    have h := this n (Nat.le_refl n)
    simp only [ha, hb, ↓reduceIte] at h
    omega
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
      intro hm
      rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
          List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
          ih (by omega)]
      by_cases hma : m = a
      · subst hma
        rw [hfa]
        by_cases hbm : b < m <;> simp [hbm] <;> omega
      · by_cases hmb : m = b
        · subst hmb
          rw [hfb]
          by_cases ham : a < m <;> simp [ham] <;> omega
        · rw [hother m (by omega) hma hmb]
          have ha_iff : (a < m + 1) ↔ (a < m) := by omega
          have hb_iff : (b < m + 1) ↔ (b < m) := by omega
          by_cases ham : a < m <;> by_cases hbm : b < m <;>
            simp [ha_iff, hb_iff, ham, hbm] <;> omega

/-- Exact mathematical `Int` conservation theorem for `ledgerAbstractContract` (NEVER modular!). -/
theorem ledgerAbstractContract_conserves : Conserves ledgerSumInt ledgerAbstractContract := by
  intro s inp s' out effs hsInv _ ⟨hs'Len, hcases⟩
  rcases hcases with ⟨hacc, hsrc, hdst, hother, _, _⟩ | ⟨_, rfl, _, _⟩
  · rw [ledgerSumInt_eq_sum_range s', ledgerSumInt_eq_sum_range s, hs'Len, hsInv]
    obtain ⟨hsrcLt, hdstLt, hne, hfunds, hnoOv⟩ := hacc
    have hneNat : inp.src.toNat ≠ inp.dst.toNat := fun h => hne (BitVec.eq_of_toNat_eq h)
    have hsrcInt : ((s'.getD inp.src.toNat 0#64).toNat : Int) =
        ((s.getD inp.src.toNat 0#64).toNat : Int) - (inp.amt.toNat : Int) := by
      have haLt := (s.getD inp.src.toNat 0#64).isLt
      have hbLt := inp.amt.isLt
      have hsub : (s.getD inp.src.toNat 0#64 - inp.amt).toNat =
          (s.getD inp.src.toNat 0#64).toNat - inp.amt.toNat := by
        rw [BitVec.toNat_sub]
        have h1 : 2 ^ 64 - inp.amt.toNat + (s.getD inp.src.toNat 0#64).toNat =
            ((s.getD inp.src.toNat 0#64).toNat - inp.amt.toNat) + 2 ^ 64 := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hsrc, hsub]
      omega
    have hdstInt : ((s'.getD inp.dst.toNat 0#64).toNat : Int) =
        ((s.getD inp.dst.toNat 0#64).toNat : Int) + (inp.amt.toNat : Int) := by
      rw [hdst, BitVec.toNat_add, Nat.mod_eq_of_lt hnoOv]
      omega
    exact sum_range_pointwise_cancel LEDGER_ACCOUNTS
      (fun k => ((s.getD k 0#64).toNat : Int))
      (fun k => ((s'.getD k 0#64).toNat : Int))
      inp.src.toNat inp.dst.toNat (inp.amt.toNat : Int)
      hsrcLt hdstLt hneNat hsrcInt hdstInt
      (fun k hk h1 h2 => by rw [hother k hk h1 h2])
  · rfl

/-- Closed-frame projection excluding `inp.src` and `inp.dst`. -/
def ledgerOtherAccounts (inp : LedgerInput) (st : List U64) : Nat → U64 :=
  fun k => if k < LEDGER_ACCOUNTS ∧ k ≠ inp.src.toNat ∧ k ≠ inp.dst.toNat then st.getD k 0#64 else 0#64

theorem ledgerAbstractContract_inputFrameClosed :
    InputFrameClosed ledgerAbstractContract ledgerOtherAccounts := by
  intro s inp s' out effs _ _ ⟨_, hcases⟩
  funext k
  unfold ledgerOtherAccounts
  rcases hcases with ⟨_, _, _, hother, _, _⟩ | ⟨_, rfl, _, _⟩
  · by_cases hk : k < LEDGER_ACCOUNTS ∧ k ≠ inp.src.toNat ∧ k ≠ inp.dst.toNat
    · rw [ite_eq_left_iff.mpr (fun h => absurd hk h), ite_eq_left_iff.mpr (fun h => absurd hk h)]
      exact hother k hk.1 hk.2.1 hk.2.2
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hk), ite_eq_right_iff.mpr (fun h => absurd h hk)]
  · rfl

/-- `WrelaIR` machine program for the funded conserving ledger (`outWords = 8`, `maxEffects = 1`). -/
noncomputable def fundedLedgerIR : IRProg where
  name       := "funded_ledger"
  mode       := .machine
  outWords   := LEDGER_ACCOUNTS
  maxEffects := 1
  body := .seqList
    [ .assignConst 5 0#64
    , .assignConst 6 1#64
    , .assignConst 7 8#64
    -- Copy pre-state balances `inBuf[0..7] -> outBuf[0..7]`
    , .assignConst 8 0#64
    , .assignBinOp 9 .ult 8 7
    , .whileLoop 8 9
        (.seqList
          [ .loadWord 10 .inBuf 8
          , .storeWord .outBuf 8 10
          , .assignBinOp 8 .add 8 6
          , .assignBinOp 9 .ult 8 7
          ])
    -- Validate `cmd == 0`, `src < 8`, `dst < 8`, `src != dst`
    , .assignBinOp 14 .eq 1 5
    , .assignBinOp 15 .ult 2 7
    , .assignBinOp 14 .bitAnd 14 15
    , .assignBinOp 15 .ult 3 7
    , .assignBinOp 14 .bitAnd 14 15
    , .assignBinOp 15 .ne 2 3
    , .assignBinOp 14 .bitAnd 14 15
    , .ifThenElse 14
        (.seqList
          [ .loadWord 10 .inBuf 2
          , .loadWord 11 .inBuf 3
          , .assignBinOp 12 .sub 10 4
          , .assignBinOp 13 .add 11 4
          , .assignBinOp 14 .uge 10 4
          , .assignBinOp 15 .uge 13 11
          , .assignBinOp 14 .bitAnd 14 15
          , .ifThenElse 14
              (.seqList
                [ .storeWord .outBuf 2 12
                , .storeWord .outBuf 3 13
                , .emitEffect 6 2 3 4
                , .returnOk 4
                ])
              (.returnReject 6)
          ])
        (.returnReject 6)
    ]

theorem fundedLedgerIR_wf : fundedLedgerIR.wf :=
  ⟨IRStmt.wfSlots_of_bool (by decide), by decide, by decide⟩

/-- Helper: copy loop for `fundedLedgerIR` (`i = 0..7`). -/
private theorem ledger_copy8_loop (st0 : List U64) :
    ∀ (rem i : Nat) (ir : IRState),
      i + rem = 8 →
      ir.inMem = (fun k => st0.getD k 0#64) →
      ir.slots 1 = 0#64 →
      ir.slots 2 = ir.slots 2 →
      ir.slots 5 = 0#64 →
      ir.slots 6 = 1#64 →
      ir.slots 7 = 8#64 →
      ir.slots 8 = BitVec.ofNat 64 i →
      ir.slots 9 = (if i < 8 then 1#64 else 0#64) →
      (∀ k, k < i → ir.outMem k = st0.getD k 0#64) →
      ir.effects = [] →
      ∃ ir',
        evalIRStmt.evalWhile .machine rem 9
          (.seqList
            [ .loadWord 10 .inBuf 8
            , .storeWord .outBuf 8 10
            , .assignBinOp 8 .add 8 6
            , .assignBinOp 9 .ult 8 7
            ]) ir = .cont ir' ∧
        ir'.inMem = (fun k => st0.getD k 0#64) ∧
        ir'.slots 1 = 0#64 ∧
        ir'.slots 2 = ir.slots 2 ∧
        ir'.slots 3 = ir.slots 3 ∧
        ir'.slots 4 = ir.slots 4 ∧
        ir'.slots 5 = 0#64 ∧
        ir'.slots 6 = 1#64 ∧
        ir'.slots 7 = 8#64 ∧
        (∀ k, k < 8 → ir'.outMem k = st0.getD k 0#64) ∧
        ir'.effects = []
  | 0, i, ir, hsum, hin, hs1, _, hs5, hs6, hs7, _, hs9, hout, heff => by
      have hi8 : i = 8 := by omega
      subst hi8
      exact ⟨ir, evalWhile_false _ 0 _ _ ir (by simp [hs9]),
        hin, hs1, rfl, rfl, rfl, hs5, hs6, hs7, hout, heff⟩
  | rem + 1, i, ir, hsum, hin, hs1, _, hs5, hs6, hs7, hs8, hs9, hout, heff => by
      have hilt : i < 8 := by omega
      have hcond : (ir.slots 9 != 0#64) = true := by simp [hs9, hilt]
      rw [evalWhile_true_succ _ rem _ _ ir hcond]
      have hi_nat : (BitVec.ofNat 64 i).toNat = i := bv64_toNat_ofNat_lt (by omega)
      have hbody :
          evalIRStmt .machine
            (.seqList
              [ .loadWord 10 .inBuf 8
              , .storeWord .outBuf 8 10
              , .assignBinOp 8 .add 8 6
              , .assignBinOp 9 .ult 8 7
              ]) ir =
          .cont ((((ir.setSlot 10 (st0.getD i 0#64)).writeBuf .outBuf i (st0.getD i 0#64)).setSlot 8
            (BitVec.ofNat 64 (i + 1))).setSlot 9 (if i + 1 < 8 then 1#64 else 0#64)) := by
        simp only [IRStmt.seqList, evalIRStmt_seq]
        rw [evalIRStmt_loadWord_ok _ _ _ _ _ (by rw [hs8, hi_nat]; unfold MAX_ARRAY_LEN; omega)]
        dsimp only
        rw [evalIRStmt_storeWord_ok _ _ _ _ _ (by simp [hs8, hi_nat]; unfold MAX_ARRAY_LEN; omega)]
        dsimp only
        rw [evalIRStmt_assignBinOp_some _ _ _ _ _ _
          (show evalIRBinOp .add _ _ = some (BitVec.ofNat 64 (i + 1)) by
            simp [evalIRBinOp, hs8, hs6, bv64_ofNat_add])]
        dsimp only
        rw [evalIRStmt_assignBinOp_some _ _ _ _ _ _
          (show evalIRBinOp .ult _ _ = some (if i + 1 < 8 then 1#64 else 0#64) by
            simp [evalIRBinOp, hs7, bv64_ult_ofNat (i + 1) 8 (by omega) (by decide)])]
        simp [IRState.readBuf, hin, hs8, hi_nat, IRState.setSlot, IRState.writeBuf]
      rw [hbody]; dsimp only
      let irNext : IRState :=
        ((((ir.setSlot 10 (st0.getD i 0#64)).writeBuf .outBuf i (st0.getD i 0#64)).setSlot 8
          (BitVec.ofNat 64 (i + 1))).setSlot 9 (if i + 1 < 8 then 1#64 else 0#64))
      obtain ⟨ir', hrest, hin', hs1', hs2', hs3', hs4', hs5', hs6', hs7', hout', heff'⟩ :=
        ledger_copy8_loop st0 rem (i + 1) irNext (by omega)
          (by simp [irNext, IRState.setSlot, IRState.writeBuf, hin])
          (by simp [irNext, IRState.setSlot, IRState.writeBuf, hs1]) rfl
          (by simp [irNext, IRState.setSlot, IRState.writeBuf, hs5])
          (by simp [irNext, IRState.setSlot, IRState.writeBuf, hs6])
          (by simp [irNext, IRState.setSlot, IRState.writeBuf, hs7])
          (by simp [irNext]) (by simp [irNext])
          (fun k hk => by
            by_cases hki : k = i
            · subst hki; simp [irNext, IRState.setSlot, IRState.writeBuf]
            · simp [irNext, IRState.setSlot, IRState.writeBuf, hki, hout k (by omega)])
          (by simp [irNext, IRState.setSlot, IRState.writeBuf, heff])
      exact ⟨ir', hrest, hin', hs1',
        by simpa [irNext, IRState.setSlot, IRState.writeBuf] using hs2',
        by simpa [irNext, IRState.setSlot, IRState.writeBuf] using hs3',
        by simpa [irNext, IRState.setSlot, IRState.writeBuf] using hs4',
        hs5', hs6', hs7', hout', heff'⟩

/-- Helper: unsigned addition overflow check `!(BitVec.ult (a + b) a) ↔ a.toNat + b.toNat < 2^64`. -/
private theorem uge_add_iff_no_overflow (a b : U64) :
    (!BitVec.ult (a + b) a) = decide (a.toNat + b.toNat < 2 ^ 64) := by
  unfold BitVec.ult
  have ha := a.isLt
  have hb := b.isLt
  by_cases h : a.toNat + b.toNat < 2 ^ 64
  · have hsum : (a + b).toNat = a.toNat + b.toNat := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]
    rw [hsum]
    have hnot : ¬ (a.toNat + b.toNat < a.toNat) := by omega
    simp [h, hnot]
  · have hsum : (a + b).toNat = a.toNat + b.toNat - 2 ^ 64 := by
      rw [BitVec.toNat_add]
      have hge : 2 ^ 64 ≤ a.toNat + b.toNat := by omega
      have hlt : a.toNat + b.toNat - 2 ^ 64 < 2 ^ 64 := by omega
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt]
    rw [hsum]
    have hlt : a.toNat + b.toNat - 2 ^ 64 < a.toNat := by omega
    simp [h, hlt]

/-- Exact execution theorem for `fundedLedgerIR` on every 8-account ledger state and transfer input. -/
theorem fundedLedgerIR_eval_spec (st : List U64) (hinv : st.length = LEDGER_ACCOUNTS)
    (inp : LedgerInput) :
    ∃ res : IRResult,
      evalIRProg fundedLedgerIR (IRInput.ofMachine st 0#64 inp.src inp.dst inp.amt) = some res ∧
      ledgerAbstractContract.step st inp res.outWords
        (decodeLedgerOutcome res.status res.reply) res.effects := by
  unfold evalIRProg
  simp only [fundedLedgerIR, IRStmt.seqList, evalIRStmt_seq, evalIRStmt_assignConst]
  rw [evalIRStmt_assignBinOp_some _ _ _ _ _ _
    (show evalIRBinOp .ult _ _ = some 1#64 by simp [evalIRBinOp])]
  dsimp only
  let irStart : IRState :=
    (((((initIRState (IRInput.ofMachine st 0#64 inp.src inp.dst inp.amt)).setSlot 5 0#64).setSlot 6 1#64).setSlot 7 8#64).setSlot 8 0#64).setSlot 9 1#64
  obtain ⟨ir1, hcopy, hin1, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hout1, heff1⟩ :=
    ledger_copy8_loop st 8 0 irStart rfl rfl (by simp [irStart, initIRState, IRInput.ofMachine]) rfl
      (by simp [irStart]) (by simp [irStart]) (by simp [irStart]) (by simp [irStart]) (by simp [irStart]) (fun k hk => by omega) rfl
  have hs2' : ir1.slots 2 = inp.src := by simpa [irStart, initIRState, IRInput.ofMachine] using hs2
  have hs3' : ir1.slots 3 = inp.dst := by simpa [irStart, initIRState, IRInput.ofMachine] using hs3
  have hs4' : ir1.slots 4 = inp.amt := by simpa [irStart, initIRState, IRInput.ofMachine] using hs4
  simp only [evalIRStmt_whileLoop]
  simp only [IRStmt.seqList] at hcopy
  rw [show (((((initIRState (IRInput.ofMachine st 0#64 inp.src inp.dst inp.amt)).setSlot 5 0#64).setSlot 6 1#64).setSlot 7 8#64).setSlot 8 0#64).setSlot 9 1#64 = irStart from rfl]
  rw [hcopy]; dsimp only
  -- Evaluate validation flags: `cmd == 0`, `src < 8`, `dst < 8`, `src != dst`
  rw [evalIRStmt_assignBinOp_some _ _ _ _ _ _
    (show evalIRBinOp .eq _ _ = some 1#64 by simp [evalIRBinOp, hs1, hs5])]
  dsimp only
  have h8 : (8#64 : U64).toNat = 8 := rfl
  have hsrcUlt : BitVec.ult inp.src 8#64 = decide (inp.src.toNat < 8) := by
    unfold BitVec.ult; rw [h8]
  have hdstUlt : BitVec.ult inp.dst 8#64 = decide (inp.dst.toNat < 8) := by
    unfold BitVec.ult; rw [h8]
  rw [evalIRStmt_assignBinOp_some _ _ _ _ _ _
    (show evalIRBinOp .ult _ _ = some (if inp.src.toNat < 8 then 1#64 else 0#64) by
      simp [evalIRBinOp, hs2', hs7, hsrcUlt])]
  dsimp only
  rw [evalIRStmt_assignBinOp_some _ _ _ _ _ _
    (show evalIRBinOp .bitAnd _ _ = some (if inp.src.toNat < 8 then 1#64 else 0#64) by
      by_cases h : inp.src.toNat < 8 <;> simp [evalIRBinOp, h])]
  dsimp only
  rw [evalIRStmt_assignBinOp_some _ _ _ _ _ _
    (show evalIRBinOp .ult _ _ = some (if inp.dst.toNat < 8 then 1#64 else 0#64) by
      simp [evalIRBinOp, hs3', hs7, hdstUlt])]
  dsimp only
  rw [evalIRStmt_assignBinOp_some _ _ _ _ _ _
    (show evalIRBinOp .bitAnd _ _ = some (if inp.src.toNat < 8 ∧ inp.dst.toNat < 8 then 1#64 else 0#64) by
      by_cases h1 : inp.src.toNat < 8 <;> by_cases h2 : inp.dst.toNat < 8 <;> simp [evalIRBinOp, h1, h2])]
  dsimp only
  rw [evalIRStmt_assignBinOp_some _ _ _ _ _ _
    (show evalIRBinOp .ne _ _ = some (if inp.src ≠ inp.dst then 1#64 else 0#64) by
      by_cases h : inp.src = inp.dst
      · simp [evalIRBinOp, hs2', hs3', h]
      · simp [evalIRBinOp, hs2', hs3', h, bne, beq_false_of_ne h])]
  dsimp only
  rw [evalIRStmt_assignBinOp_some _ _ _ _ _ _
    (show evalIRBinOp .bitAnd _ _ =
      some (if inp.src.toNat < 8 ∧ inp.dst.toNat < 8 ∧ inp.src ≠ inp.dst then 1#64 else 0#64) by
      by_cases h1 : inp.src.toNat < 8 <;> by_cases h2 : inp.dst.toNat < 8 <;>
        by_cases h3 : inp.src = inp.dst <;> simp [evalIRBinOp, h1, h2, h3])]
  dsimp only
  have houtEqSt : readIROutWords ir1 LEDGER_ACCOUNTS = st := by
    apply List.ext_getElem
    · simp [hinv, LEDGER_ACCOUNTS]
    · intro k hk1 hk2
      rw [readIROutWords_getElem ir1 LEDGER_ACCOUNTS k (by simpa using hk1),
          hout1 k (by simpa [LEDGER_ACCOUNTS] using hk1), list_getD_eq_getElem st 0#64 hk2]
  by_cases hvalid : inp.src.toNat < 8 ∧ inp.dst.toNat < 8 ∧ inp.src ≠ inp.dst
  · rw [evalIRStmt_ifThenElse_true _ _ _ _ _ (by simp [hvalid.1, hvalid.2.1, hvalid.2.2])]
    simp only [evalIRStmt_seq]
    rw [evalIRStmt_loadWord_ok _ _ _ _ _ (by simp [hs2']; unfold MAX_ARRAY_LEN; omega)]
    dsimp only
    rw [evalIRStmt_loadWord_ok _ _ _ _ _ (by simp [hs3']; unfold MAX_ARRAY_LEN; omega)]
    dsimp only
    let srcBal := st.getD inp.src.toNat 0#64
    let dstBal := st.getD inp.dst.toNat 0#64
    rw [evalIRStmt_assignBinOp_some _ _ _ _ _ _
      (show evalIRBinOp .sub _ _ = some (srcBal - inp.amt) by
        simp [evalIRBinOp, IRState.readBuf, hin1, hs2', hs4', srcBal])]
    dsimp only
    rw [evalIRStmt_assignBinOp_some _ _ _ _ _ _
      (show evalIRBinOp .add _ _ = some (dstBal + inp.amt) by
        simp [evalIRBinOp, IRState.readBuf, hin1, hs3', hs4', dstBal])]
    dsimp only
    have hfundsBool : (!BitVec.ult srcBal inp.amt) = decide (inp.amt.toNat ≤ srcBal.toNat) := by
      unfold BitVec.ult
      by_cases h : inp.amt.toNat ≤ srcBal.toNat
      · have hnot : ¬ (srcBal.toNat < inp.amt.toNat) := by omega
        simp [h, hnot]
      · have hlt : srcBal.toNat < inp.amt.toNat := by omega
        simp [h, hlt]
    rw [evalIRStmt_assignBinOp_some _ _ _ _ _ _
      (show evalIRBinOp .uge _ _ = some (if inp.amt.toNat ≤ srcBal.toNat then 1#64 else 0#64) by
        simp [-List.getD_eq_getElem?_getD, evalIRBinOp, IRState.readBuf, hin1, hs2', hs4', srcBal, hfundsBool])]
    dsimp only
    rw [evalIRStmt_assignBinOp_some _ _ _ _ _ _
      (show evalIRBinOp .uge _ _ = some (if dstBal.toNat + inp.amt.toNat < 2 ^ 64 then 1#64 else 0#64) by
        simp [evalIRBinOp, IRState.readBuf, hin1, hs3', dstBal, uge_add_iff_no_overflow])]
    dsimp only
    rw [evalIRStmt_assignBinOp_some _ _ _ _ _ _
      (show evalIRBinOp .bitAnd _ _ =
        some (if inp.amt.toNat ≤ srcBal.toNat ∧ dstBal.toNat + inp.amt.toNat < 2 ^ 64 then 1#64 else 0#64) by
        by_cases h1 : inp.amt.toNat ≤ srcBal.toNat <;>
          by_cases h2 : dstBal.toNat + inp.amt.toNat < 2 ^ 64 <;> simp [evalIRBinOp, h1, h2])]
    dsimp only
    by_cases hbal : inp.amt.toNat ≤ srcBal.toNat ∧ dstBal.toNat + inp.amt.toNat < 2 ^ 64
    · simp only [hbal, ↓reduceIte]
      rw [evalIRStmt_ifThenElse_true _ _ _ _ _ (by simp)]
      simp only [evalIRStmt_seq]
      rw [evalIRStmt_storeWord_ok _ _ _ _ _ (by simp [hs2']; unfold MAX_ARRAY_LEN; omega)]
      dsimp only
      rw [evalIRStmt_storeWord_ok _ _ _ _ _ (by simp [hs3']; unfold MAX_ARRAY_LEN; omega)]
      dsimp only
      rw [evalIRStmt_emitEffect_ok _ _ _ _ _ _ (by simp [IRState.writeBuf, IRState.setSlot, heff1]; decide)]
      dsimp only
      rw [evalIRStmt_returnOk_machine]
      dsimp only
      have hneNat : inp.src.toNat ≠ inp.dst.toNat := fun h => hvalid.2.2 (BitVec.eq_of_toNat_eq h)
      refine ⟨_, rfl, by simp, Or.inl ⟨⟨hvalid.1, hvalid.2.1, hvalid.2.2, hbal.1, hbal.2⟩,
        ?_, ?_, ?_, ?_, ?_⟩⟩
      · rw [readIROutWords_getD _ LEDGER_ACCOUNTS inp.src.toNat hvalid.1]
        simp [IRState.pushEffect, IRState.writeBuf, IRState.setSlot, hs2', hs3', hneNat, srcBal]
      · rw [readIROutWords_getD _ LEDGER_ACCOUNTS inp.dst.toNat hvalid.2.1]
        simp [IRState.pushEffect, IRState.writeBuf, IRState.setSlot, hs3', dstBal]
      · intro k hk hks hkd
        rw [readIROutWords_getD _ LEDGER_ACCOUNTS k hk]
        simp [IRState.pushEffect, IRState.writeBuf, IRState.setSlot, hs2', hs3', hks, hkd, hout1 k hk]
      · simp [decodeLedgerOutcome, IRState.pushEffect, IRState.writeBuf, IRState.setSlot, hs4']
      · simp [ledgerTransferEffect, IRState.pushEffect, IRState.writeBuf, IRState.setSlot,
              heff1, hs6, hs2', hs3', hs4']
    · simp only [hbal, ↓reduceIte]
      rw [evalIRStmt_ifThenElse_false _ _ _ _ _ (by simp)]
      rw [evalIRStmt_returnReject_machine]
      dsimp only
      refine ⟨_, rfl, by simp, Or.inr ⟨?_, ?_, rfl, by simp [IRState.setSlot, heff1]⟩⟩
      · rintro ⟨_, _, _, h1, h2⟩; exact hbal ⟨h1, h2⟩
      · simpa [IRState.setSlot, readIROutWords] using houtEqSt
  · simp only [hvalid, ↓reduceIte]
    rw [evalIRStmt_ifThenElse_false _ _ _ _ _ (by simp)]
    rw [evalIRStmt_returnReject_machine]
    dsimp only
    refine ⟨_, rfl, by simp, Or.inr ⟨?_, ?_, rfl, by simp [IRState.setSlot, heff1]⟩⟩
    · rintro ⟨h1, h2, h3, _, _⟩; exact hvalid ⟨h1, h2, h3⟩
    · simpa [IRState.setSlot, readIROutWords] using houtEqSt

/-- Concrete `TransitionContract` induced by executing `fundedLedgerIR`. -/
def fundedLedgerContract : TransitionContract (List U64) LedgerInput U64 LedgerErr EffectRecord where
  init   := fun st => st = ledgerInitState
  inv    := fun st => st.length = LEDGER_ACCOUNTS
  dom    := fun _ _ => True
  accept := ledgerAccept
  step   := fun st inp st' out effs =>
    ∃ res, evalIRProg fundedLedgerIR (IRInput.ofMachine st 0#64 inp.src inp.dst inp.amt) = some res ∧
      st' = res.outWords ∧ out = decodeLedgerOutcome res.status res.reply ∧ effs = res.effects

/-- Flagship target-independent refinement proof #4:
    `fundedLedgerIR` totally refines `ledgerAbstractContract`! -/
theorem fundedLedgerIR_refines_ledgerAbs :
    TotalRefines Eq fundedLedgerContract ledgerAbstractContract := by
  have href : Refines Eq fundedLedgerContract ledgerAbstractContract :=
    { init_sim := fun sc hi => ⟨sc, hi, rfl⟩
      dom_preserve := fun _ _ _ _ _ _ _ => trivial
      accept_preserve := fun _ _ _ heq _ _ _ => by subst heq; exact Iff.rfl
      step_sim := fun sc sa inp sc' out effs heq hcInv _ _ ⟨res, heval, hsc', hout, heff⟩ => by
        subst heq; subst hsc'; subst hout; subst heff
        obtain ⟨res0, heval0, hstepA⟩ := fundedLedgerIR_eval_spec sc hcInv inp
        have hEq : res = res0 := Option.some.inj (heval.symm.trans heval0)
        subst hEq
        exact ⟨res.outWords, hstepA, rfl⟩ }
  have hinv : InvPreserved fundedLedgerContract := by
    refine ⟨fun s hi => by subst hi; rfl, ?_⟩
    intro s inp s' out effs hsInv _ ⟨res, heval, hs', _, _⟩
    subst hs'
    obtain ⟨res0, heval0, hstepA⟩ := fundedLedgerIR_eval_spec s hsInv inp
    have hEq : res = res0 := Option.some.inj (heval.symm.trans heval0)
    subst hEq; exact hstepA.1
  have htot : TotalOnDomain fundedLedgerContract := by
    intro s inp hsInv _
    obtain ⟨res, heval, _⟩ := fundedLedgerIR_eval_spec s hsInv inp
    exact ⟨res.outWords, decodeLedgerOutcome res.status res.reply, res.effects,
      res, heval, rfl, rfl, rfl⟩
  have hacc : AcceptIffLaw fundedLedgerContract := by
    intro s inp s' out effs hsInv _ ⟨res, heval, hs', hout, heff⟩
    subst hs'; subst hout; subst heff
    obtain ⟨res0, heval0, _, hcases⟩ := fundedLedgerIR_eval_spec s hsInv inp
    have hEq : res = res0 := Option.some.inj (heval.symm.trans heval0)
    subst hEq
    rcases hcases with ⟨ha, _, _, _, hok, _⟩ | ⟨hna, _, hrej, _⟩
    · rw [hok]; exact ⟨fun _ => ha, fun _ => rfl⟩
    · rw [hrej]; exact ⟨fun h => (by cases h), fun ha => absurd ha hna⟩
  have hrej : RejectPreservesLaw fundedLedgerContract := by
    intro s inp s' e effs hsInv _ ⟨res, heval, hs', hout, heff⟩
    subst hs'; subst heff
    obtain ⟨res0, heval0, _, hcases⟩ := fundedLedgerIR_eval_spec s hsInv inp
    have hEq : res = res0 := Option.some.inj (heval.symm.trans heval0)
    subst hEq
    rcases hcases with ⟨_, _, _, _, hok, _⟩ | ⟨_, hst, _, heff0⟩
    · rw [← hout] at hok; cases hok
    · exact ⟨hst, heff0⟩
  have hnv : NonVacuousContract fundedLedgerContract :=
    nonVacuous_of_laws hinv htot hacc
      ⟨ledgerInitState, rfl⟩
      ⟨ledgerInitState, { src := 0#64, dst := 1#64, amt := 100#64 },
        ⟨ledgerInitState, rfl, ReachableFrom.refl _⟩, trivial,
        ⟨by decide, by decide, by decide, by decide, by decide⟩⟩
  exact ⟨⟨hinv, hacc, htot, hrej, hnv⟩, href⟩

/-- Derived conservation law for `fundedLedgerIR` via `Refines.preserves_conserves`. -/
theorem fundedLedgerIR_conserves : Conserves ledgerSumInt fundedLedgerContract :=
  fun s inp s' out effs hsInv hdom hstep =>
    fundedLedgerIR_refines_ledgerAbs.2.preserves_conserves
      ledgerAbstractContract_conserves (fun _ _ h => by subst h; rfl)
      rfl hsInv hsInv hdom hstep

/-- Derived closed-frame law for `fundedLedgerIR` via `Refines.preserves_inputFrame`. -/
theorem fundedLedgerIR_frame_closed :
    InputFrameClosed fundedLedgerContract ledgerOtherAccounts :=
  fun s inp s' out effs hsInv hdom hstep =>
    fundedLedgerIR_refines_ledgerAbs.2.preserves_inputFrame
      ledgerAbstractContract_inputFrameClosed (fun _ _ _ h => by subst h; rfl)
      rfl hsInv hsInv hdom hstep

end WrelaIRSpecLib
