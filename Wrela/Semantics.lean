/-
  Wrela.Semantics: Pure mathematical denotational semantics of Wrela specifications
  and stateful machines. Zero dependence on RISC-V or any target ISA.
-/

namespace Wrela.Semantics

/-- Architectural unsigned 64-bit value domain. -/
abbrev U64 := BitVec 64

/-- Constitutional upper bound on pure input array length. -/
def MAX_ARRAY_LEN : Nat := 1024

/-- Unsigned 64-bit comparison operators. -/
inductive CmpOp where
  | eq | ne | lt | le | gt | ge
  deriving DecidableEq, BEq, Repr

/-- Tie-breaking policy for extremal index specifications. -/
inductive TiePolicy where
  | any | smallest | largest
  deriving DecidableEq, BEq, Repr

/-- Built-in pure specification families. -/
inductive PureTask where
  | argmin     (tie : TiePolicy)
  | argmax     (tie : TiePolicy)
  | contains   (op : CmpOp)
  | firstIndex (op : CmpOp)
  | countPred  (op : CmpOp)
  | sumMod64
  deriving DecidableEq, BEq, Repr

/-- Built-in stateful machine families. -/
inductive MachineTask where
  | seats  (cap : Nat)
  | ledger (accounts : Nat)
  deriving DecidableEq, BEq, Repr

/-- Linear step-budget specification (`maxStepsPerN * n + maxStepsConst`). -/
structure BudgetSpec where
  maxStepsPerN  : Nat
  maxStepsConst : Nat
  deriving DecidableEq, BEq, Repr

/-- Canonical lowered Wrela specification. -/
inductive WrelaSpec where
  | pureSpec    (minLen maxLen : Nat) (task : PureTask) (budget : BudgetSpec)
  | machineSpec (task : MachineTask) (budget : BudgetSpec)
  deriving DecidableEq, BEq, Repr

/-! ## Pure Mathematical Denotational Semantics -/

/-- Unsigned 64-bit comparison semantics matching RV64 `BEQ`/`BNE`/`BLTU`/`BGEU`. -/
def evalCmp (op : CmpOp) (a b : U64) : Bool :=
  match op with
  | .eq => a == b
  | .ne => a != b
  | .lt => BitVec.ult a b
  | .le => BitVec.ule a b
  | .gt => BitVec.ult b a
  | .ge => BitVec.ule b a

/-- Admissible input array domain for a pure specification. -/
def pureDomain (minLen maxLen : Nat) (xs : List U64) : Prop :=
  1 ≤ minLen ∧ minLen ≤ xs.length ∧ xs.length ≤ maxLen ∧ maxLen ≤ MAX_ARRAY_LEN

/-- Pure mathematical input-output validity relation for `PureTask`. -/
def denotePureValid (task : PureTask) (xs : List U64) (arg : U64) (out : U64) : Prop :=
  match task with
  | .argmin tie =>
    ∃ h : out.toNat < xs.length,
      (∀ (j : Nat) (hj : j < xs.length), BitVec.ule (xs[out.toNat]'h) (xs[j]'hj) = true) ∧
      (match tie with
       | .any => True
       | .smallest =>
         ∀ (j : Nat) (hj : j < xs.length), j < out.toNat →
           BitVec.ult (xs[out.toNat]'h) (xs[j]'hj) = true
       | .largest =>
         ∀ (j : Nat) (hj : j < xs.length), out.toNat < j →
           BitVec.ult (xs[out.toNat]'h) (xs[j]'hj) = true)
  | .argmax tie =>
    ∃ h : out.toNat < xs.length,
      (∀ (j : Nat) (hj : j < xs.length), BitVec.ule (xs[j]'hj) (xs[out.toNat]'h) = true) ∧
      (match tie with
       | .any => True
       | .smallest =>
         ∀ (j : Nat) (hj : j < xs.length), j < out.toNat →
           BitVec.ult (xs[j]'hj) (xs[out.toNat]'h) = true
       | .largest =>
         ∀ (j : Nat) (hj : j < xs.length), out.toNat < j →
           BitVec.ult (xs[j]'hj) (xs[out.toNat]'h) = true)
  | .contains op =>
    (out = 0#64 ∨ out = 1#64) ∧
    (out = 1#64 ↔ ∃ (j : Nat) (hj : j < xs.length), evalCmp op (xs[j]'hj) arg = true)
  | .firstIndex op =>
    (∃ h : out.toNat < xs.length,
      evalCmp op (xs[out.toNat]'h) arg = true ∧
      ∀ (j : Nat) (hj : j < xs.length), j < out.toNat → evalCmp op (xs[j]'hj) arg = false) ∨
    (out.toNat = xs.length ∧
      ∀ (j : Nat) (hj : j < xs.length), evalCmp op (xs[j]'hj) arg = false)
  | .countPred op =>
    out = BitVec.ofNat 64 (xs.filter (fun x => evalCmp op x arg)).length
  | .sumMod64 =>
    out = xs.foldl (· + ·) 0#64

/-! ## Stateful Machine Transition Semantics -/

/-- Observable result of a single stateful machine transition. -/
structure MachineOutput where
  status    : U64
  reply     : U64
  postState : List U64
  deriving DecidableEq, BEq, Repr

/-- Read bit `s` (0-indexed from LSB) of a 64-bit bitmask. -/
def bitAt (mask : U64) (s : Nat) : Bool :=
  ((mask >>> s) &&& 1#64) == 1#64

/-- Set bit `s` of a 64-bit bitmask. -/
def setBitAt (mask : U64) (s : Nat) : U64 :=
  mask ||| (1#64 <<< s)

/-- Clear bit `s` of a 64-bit bitmask. -/
def clearBitAt (mask : U64) (s : Nat) : U64 :=
  mask &&& ~~~(1#64 <<< s)

/-- Count set bits in positions `0 .. n - 1` of a 64-bit bitmask. -/
def popcountN (mask : U64) : Nat → Nat
  | 0     => 0
  | n + 1 => popcountN mask n + (if bitAt mask n then 1 else 0)

/-- Population count over all 64 bits of a `U64` bitmask. -/
def popcount (mask : U64) : Nat :=
  popcountN mask 64

/-- Number of `U64` state words required by a stateful machine. -/
def machineStateLen : MachineTask → Nat
  | .seats _        => 1
  | .ledger accounts => accounts

/-- Admissible pre/post state domain for a stateful machine. -/
def machineDomain (task : MachineTask) (st : List U64) : Prop :=
  match task with
  | .seats cap =>
    1 ≤ cap ∧ cap ≤ 64 ∧ st.length = 1 ∧
    (∀ s, cap ≤ s → s < 64 → bitAt (st.getD 0 0#64) s = false)
  | .ledger accounts =>
    2 ≤ accounts ∧ accounts ≤ 64 ∧ st.length = accounts

/-- Guard predicate for a conservative, overflow-free ledger transfer. -/
def ledgerTransferGuard (accounts : Nat) (bal : List U64) (src dst amt : U64) : Prop :=
  src.toNat < accounts ∧
  dst.toNat < accounts ∧
  src ≠ dst ∧
  BitVec.ule amt (bal.getD src.toNat 0#64) = true ∧
  (bal.getD dst.toNat 0#64).toNat + amt.toNat < 2 ^ 64

/-- Pure single-step transition semantics for the finite seat bitset allocator. -/
def denoteSeatsStep (cap : Nat) (taken : U64) (cmd a0 : U64) (out : MachineOutput) : Prop :=
  if cmd = 0#64 then
    (∃ s : Nat, s < cap ∧ bitAt taken s = false ∧
      (∀ k : Nat, k < s → bitAt taken k = true) ∧
      out.status = 0#64 ∧ out.reply = BitVec.ofNat 64 s ∧
      out.postState = [setBitAt taken s]) ∨
    ((∀ s : Nat, s < cap → bitAt taken s = true) ∧
      out.status = 1#64 ∧ out.reply = 0#64 ∧ out.postState = [taken])
  else if cmd = 1#64 then
    (a0.toNat < cap ∧ bitAt taken a0.toNat = true ∧
      out.status = 0#64 ∧ out.reply = 0#64 ∧
      out.postState = [clearBitAt taken a0.toNat]) ∨
    (¬ (a0.toNat < cap ∧ bitAt taken a0.toNat = true) ∧
      out.status = 1#64 ∧ out.reply = 0#64 ∧ out.postState = [taken])
  else
    out.status = 1#64 ∧ out.reply = 0#64 ∧ out.postState = [taken]

/-- Pure single-step transition semantics for the conservative transfer ledger. -/
def denoteLedgerStep (accounts : Nat) (bal : List U64) (cmd src dst amt : U64)
    (out : MachineOutput) : Prop :=
  if cmd = 0#64 then
    (ledgerTransferGuard accounts bal src dst amt ∧
      out.status = 0#64 ∧ out.reply = 0#64 ∧
      out.postState =
        (bal.set src.toNat (bal.getD src.toNat 0#64 - amt)).set
          dst.toNat (bal.getD dst.toNat 0#64 + amt)) ∨
    (¬ ledgerTransferGuard accounts bal src dst amt ∧
      out.status = 1#64 ∧ out.reply = 0#64 ∧ out.postState = bal)
  else
    out.status = 1#64 ∧ out.reply = 0#64 ∧ out.postState = bal

/-- Unified single-step transition validity relation for `MachineTask`. -/
def denoteMachineValid (task : MachineTask) (st : List U64)
    (cmd a0 a1 a2 : U64) (out : MachineOutput) : Prop :=
  match task with
  | .seats cap       => denoteSeatsStep cap (st.getD 0 0#64) cmd a0 out
  | .ledger accounts => denoteLedgerStep accounts st cmd a0 a1 a2 out

/-! ## Pure Mathematical Non-Vacuity -/

/-- Non-vacuity obligation for any Wrela specification.
    Pure specs must admit both a valid witness and a forbidden output on a valid domain input.
    Machines must admit a valid accepting transition, a valid rejecting transition,
    and a forbidden output on valid domain states. -/
def specNonVacuous : WrelaSpec → Prop
  | .pureSpec minLen maxLen task _ =>
    (∃ xs arg out, pureDomain minLen maxLen xs ∧ denotePureValid task xs arg out) ∧
    (∃ xs arg out, pureDomain minLen maxLen xs ∧ ¬ denotePureValid task xs arg out)
  | .machineSpec task _ =>
    (∃ st cmd a0 a1 a2 out,
      machineDomain task st ∧ denoteMachineValid task st cmd a0 a1 a2 out ∧ out.status = 0#64) ∧
    (∃ st cmd a0 a1 a2 out,
      machineDomain task st ∧ denoteMachineValid task st cmd a0 a1 a2 out ∧ out.status = 1#64) ∧
    (∃ st cmd a0 a1 a2 out,
      machineDomain task st ∧ ¬ denoteMachineValid task st cmd a0 a1 a2 out)

/-! ## Bitset Lemmas & Constitutional Preservation Proofs -/

theorem bitAt_eq_getLsbD (mask : U64) (s : Nat) : bitAt mask s = mask.getLsbD s := by
  unfold bitAt
  have h1 : (1#64 : U64).toNat = 1 := rfl
  have htest : mask.getLsbD s = decide (((mask >>> s) &&& 1#64).toNat = 1) := by
    rw [BitVec.getLsbD, Nat.testBit]
    simp only [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
    have hmod1 : 1 % 2 ^ 64 = 1 := by decide
    rw [hmod1]
    have hcomm : 1 &&& (mask.toNat >>> s) = (mask.toNat >>> s) &&& 1 := Nat.and_comm _ _
    rw [hcomm]
    have hm : (mask.toNat >>> s) &&& 1 = (mask.toNat >>> s) % 2 := Nat.and_one_is_mod _
    rw [hm]
    have hlt2 : (mask.toNat >>> s) % 2 < 2 := Nat.mod_lt _ (by decide)
    cases h : (mask.toNat >>> s) % 2 with
    | zero => decide
    | succ k =>
      have hk : k = 0 := by omega
      subst hk
      decide
  rw [htest]
  cases h : (((mask >>> s) &&& 1#64) == 1#64) with
  | true =>
    have heq : (mask >>> s) &&& 1#64 = 1#64 := eq_of_beq h
    rw [heq, h1]
    rfl
  | false =>
    symm
    rw [decide_eq_false_iff_not]
    intro heq
    have hbv : (mask >>> s) &&& 1#64 = 1#64 := BitVec.eq_of_toNat_eq (by rw [heq, h1])
    rw [hbv] at h
    exact Bool.noConfusion h

@[simp]
theorem bitAt_zero (s : Nat) : bitAt 0#64 s = false := by
  rw [bitAt_eq_getLsbD]
  simp

private theorem shiftLeft_one_getLsbD_ne (s k : Nat) (hne : k ≠ s) :
    ((1#64 : U64) <<< s).getLsbD k = false := by
  rw [BitVec.getLsbD_shiftLeft]
  by_cases hlt : k < 64
  · by_cases hge : s ≤ k
    · have hsub : 1 ≤ k - s := by omega
      have hpow : 1 < 2 ^ (k - s) := by
        calc 1 < 2 ^ 1 := by decide
          _ ≤ 2 ^ (k - s) := Nat.pow_le_pow_right (by decide) hsub
      have htb : Nat.testBit 1 (k - s) = false := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hpow]
        rfl
      have hlsb : (1#64 : U64).getLsbD (k - s) = false := by
        rw [BitVec.getLsbD]
        exact htb
      simp [hlt, hlsb]
    · simp [hlt, hge]
  · simp [hlt]

theorem bitAt_setBitAt_ne (mask : U64) (s k : Nat) (hne : k ≠ s) :
    bitAt (setBitAt mask s) k = bitAt mask k := by
  rw [bitAt_eq_getLsbD, bitAt_eq_getLsbD]
  unfold setBitAt
  rw [BitVec.getLsbD_or, shiftLeft_one_getLsbD_ne s k hne, Bool.or_false]

theorem bitAt_clearBitAt_ne (mask : U64) (s k : Nat) (hne : k ≠ s) :
    bitAt (clearBitAt mask s) k = bitAt mask k := by
  rw [bitAt_eq_getLsbD, bitAt_eq_getLsbD]
  unfold clearBitAt
  rw [BitVec.getLsbD_and, BitVec.getLsbD_not, shiftLeft_one_getLsbD_ne s k hne]
  by_cases hlt : k < 64
  · simp [hlt]
  · have hpow : mask.toNat < 2 ^ k :=
      Nat.lt_of_lt_of_le mask.isLt (Nat.pow_le_pow_right (by decide) (by omega))
    have hm : mask.getLsbD k = false := by
      rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hpow]
      rfl
    simp [hlt, hm]

private theorem popcountN_le_self (mask : U64) (n : Nat) : popcountN mask n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    unfold popcountN
    cases bitAt mask n <;> simp <;> omega

private theorem popcountN_le_of_upper_zero (mask : U64) (cap n : Nat)
    (h : ∀ s, cap ≤ s → s < n → bitAt mask s = false) :
    popcountN mask n ≤ cap := by
  induction n with
  | zero => exact Nat.zero_le cap
  | succ n ih =>
    by_cases hle : n + 1 ≤ cap
    · exact Nat.le_trans (popcountN_le_self mask (n + 1)) hle
    · have hcap : cap ≤ n := by omega
      have hzero : bitAt mask n = false := h n hcap (Nat.lt_succ_self n)
      have hprev : popcountN mask n ≤ cap :=
        ih (fun s hs1 hs2 => h s hs1 (Nat.lt_succ_of_lt hs2))
      unfold popcountN
      rw [hzero]
      simpa using hprev

/-- Every admissible `seats` domain state obeys `popcount(taken) <= cap`. -/
theorem seats_domain_popcount_le (cap : Nat) (st : List U64)
    (hdom : machineDomain (.seats cap) st) :
    popcount (st.getD 0 0#64) ≤ cap :=
  popcountN_le_of_upper_zero (st.getD 0 0#64) cap 64 hdom.2.2.2

/-- Any valid `seats` transition preserves the `seats` domain invariant. -/
theorem seats_preserves_domain (cap : Nat) (st : List U64) (cmd a0 : U64) (out : MachineOutput)
    (hdom : machineDomain (.seats cap) st)
    (hstep : denoteSeatsStep cap (st.getD 0 0#64) cmd a0 out) :
    machineDomain (.seats cap) out.postState := by
  obtain ⟨h1, h2, _, hupper⟩ := hdom
  unfold denoteSeatsStep at hstep
  split at hstep
  · rcases hstep with ⟨s, hscap, _, _, _, _, hpost⟩ | ⟨_, _, _, hpost⟩
    · rw [hpost]
      refine ⟨h1, h2, rfl, fun k hk1 hk2 => ?_⟩
      simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
      rw [bitAt_setBitAt_ne _ s k (by omega)]
      exact hupper k hk1 hk2
    · rw [hpost]
      refine ⟨h1, h2, rfl, fun k hk1 hk2 => ?_⟩
      simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
      exact hupper k hk1 hk2
  · split at hstep
    · rcases hstep with ⟨ha0, _, _, _, hpost⟩ | ⟨_, _, _, hpost⟩
      · rw [hpost]
        refine ⟨h1, h2, rfl, fun k hk1 hk2 => ?_⟩
        simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
        rw [bitAt_clearBitAt_ne _ a0.toNat k (by omega)]
        exact hupper k hk1 hk2
      · rw [hpost]
        refine ⟨h1, h2, rfl, fun k hk1 hk2 => ?_⟩
        simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
        exact hupper k hk1 hk2
    · obtain ⟨_, _, hpost⟩ := hstep
      rw [hpost]
      refine ⟨h1, h2, rfl, fun k hk1 hk2 => ?_⟩
      simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
      exact hupper k hk1 hk2

/-- Any rejected `seats` transition leaves the bitmask state unchanged. -/
theorem seats_reject_atomic (cap : Nat) (taken cmd a0 : U64) (out : MachineOutput)
    (hstep : denoteSeatsStep cap taken cmd a0 out)
    (hrej : out.status = 1#64) :
    out.postState = [taken] := by
  unfold denoteSeatsStep at hstep
  split at hstep
  · rcases hstep with ⟨_, _, _, _, hst, _, _⟩ | ⟨_, _, _, hpost⟩
    · rw [hrej] at hst; exact absurd hst (by decide)
    · exact hpost
  · split at hstep
    · rcases hstep with ⟨_, _, hst, _, _⟩ | ⟨_, _, _, hpost⟩
      · rw [hrej] at hst; exact absurd hst (by decide)
      · exact hpost
    · exact hstep.2.2

/-- Any rejected `ledger` transition leaves the balance array bit-for-bit unchanged. -/
theorem ledger_reject_atomic (accounts : Nat) (bal : List U64) (cmd src dst amt : U64)
    (out : MachineOutput)
    (hstep : denoteLedgerStep accounts bal cmd src dst amt out)
    (hrej : out.status = 1#64) :
    out.postState = bal := by
  unfold denoteLedgerStep at hstep
  split at hstep
  · rcases hstep with ⟨_, hst, _, _⟩ | ⟨_, _, _, hpost⟩
    · rw [hrej] at hst; exact absurd hst (by decide)
    · exact hpost
  · exact hstep.2.2

/-- Any valid `ledger` transition preserves the `ledger` domain invariant (`postState.length = accounts`). -/
theorem ledger_preserves_domain (accounts : Nat) (bal : List U64) (cmd src dst amt : U64)
    (out : MachineOutput)
    (hdom : machineDomain (.ledger accounts) bal)
    (hstep : denoteLedgerStep accounts bal cmd src dst amt out) :
    machineDomain (.ledger accounts) out.postState := by
  obtain ⟨h1, h2, hlen⟩ := hdom
  unfold denoteLedgerStep at hstep
  split at hstep
  · rcases hstep with ⟨_, _, _, hpost⟩ | ⟨_, _, _, hpost⟩
    · rw [hpost]
      refine ⟨h1, h2, ?_⟩
      simp [hlen]
    · rw [hpost]
      exact ⟨h1, h2, hlen⟩
  · obtain ⟨_, _, hpost⟩ := hstep
    rw [hpost]
    exact ⟨h1, h2, hlen⟩

private theorem bv64_add_comm (a b : U64) : a + b = b + a := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add]
  omega

private theorem bv64_add_assoc (a b c : U64) : (a + b) + c = a + (b + c) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add]
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  omega

private theorem bv64_add_zero (a : U64) : a + 0#64 = a := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  have ha := a.isLt
  omega

private theorem bv64_zero_add (a : U64) : 0#64 + a = a := by
  rw [bv64_add_comm, bv64_add_zero]

private theorem bv64_add_swap (a b c : U64) : (a + b) + c = (c + b) + a := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add]
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  omega

private theorem bv64_add_right_cancel {a b c : U64} (h : a + c = b + c) : a = b := by
  have hnat := congrArg BitVec.toNat h
  simp only [BitVec.toNat_add] at hnat
  apply BitVec.eq_of_toNat_eq
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  omega

private theorem bv64_sub_add_cancel (a b : U64) : (a - b) + b = a := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub]
  have ha := a.isLt
  have hb := b.isLt
  omega

private theorem bv64_add_sub_comm (a b c : U64) : a + (b - c) = (a - c) + b := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub]
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  omega

private theorem foldl_add_shift (xs : List U64) (acc : U64) :
    xs.foldl (· + ·) acc = acc + xs.foldl (· + ·) 0#64 := by
  induction xs generalizing acc with
  | nil =>
    simp
  | cons x rest ih =>
    simp only [List.foldl_cons]
    rw [ih (acc + x), ih (0#64 + x), bv64_zero_add, bv64_add_assoc]

private theorem foldl_add_set (xs : List U64) (i : Nat) (v : U64) (hi : i < xs.length) :
    (xs.set i v).foldl (· + ·) 0#64 + xs[i] = xs.foldl (· + ·) 0#64 + v := by
  induction xs generalizing i with
  | nil =>
    simp at hi
  | cons x rest ih =>
    cases i with
    | zero =>
      simp only [List.set_cons_zero, List.foldl_cons, List.getElem_cons_zero]
      rw [foldl_add_shift rest (0#64 + v), foldl_add_shift rest (0#64 + x),
          bv64_zero_add, bv64_zero_add]
      exact bv64_add_swap v (rest.foldl (· + ·) 0#64) x
    | succ i' =>
      have hi' : i' < rest.length := by simp at hi; omega
      simp only [List.set_cons_succ, List.foldl_cons, List.getElem_cons_succ]
      rw [foldl_add_shift (rest.set i' v) (0#64 + x), foldl_add_shift rest (0#64 + x),
          bv64_zero_add, bv64_add_assoc, ih i' hi', bv64_add_assoc]

/-- Any valid `ledger` transition conserves the total balance across all accounts
    (both accepted transfers and rejected rollbacks). -/
theorem ledger_preserves_sum (accounts : Nat) (bal : List U64) (cmd src dst amt : U64)
    (out : MachineOutput)
    (hdom : machineDomain (.ledger accounts) bal)
    (hstep : denoteLedgerStep accounts bal cmd src dst amt out) :
    out.postState.foldl (· + ·) 0#64 = bal.foldl (· + ·) 0#64 := by
  obtain ⟨_, _, hlen⟩ := hdom
  unfold denoteLedgerStep at hstep
  split at hstep
  · rcases hstep with ⟨hguard, _, _, hpost⟩ | ⟨_, _, _, hpost⟩
    · rw [hpost]
      obtain ⟨hsrc, hdst, hne, _, _⟩ := hguard
      have hsrc_lt : src.toNat < bal.length := by omega
      have hdst_lt : dst.toNat < bal.length := by omega
      have hne_nat : src.toNat ≠ dst.toNat := fun h => hne (BitVec.eq_of_toNat_eq h)
      have hget_src : bal.getD src.toNat 0#64 = bal[src.toNat]'hsrc_lt := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsrc_lt, Option.getD_some]
      have hget_dst : bal.getD dst.toNat 0#64 = bal[dst.toNat]'hdst_lt := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hdst_lt, Option.getD_some]
      rw [hget_src, hget_dst]
      let bal1 := bal.set src.toNat (bal[src.toNat]'hsrc_lt - amt)
      have hlen1 : bal1.length = bal.length := List.length_set
      have hdst_lt1 : dst.toNat < bal1.length := by omega
      have hbal1_dst : bal1[dst.toNat]'hdst_lt1 = bal[dst.toNat]'hdst_lt := by
        dsimp only [bal1]
        exact List.getElem_set_ne hne_nat hdst_lt1
      have h1 : bal1.foldl (· + ·) 0#64 + bal[src.toNat]'hsrc_lt =
          (bal.foldl (· + ·) 0#64 - amt) + bal[src.toNat]'hsrc_lt := by
        rw [foldl_add_set bal src.toNat (bal[src.toNat]'hsrc_lt - amt) hsrc_lt]
        exact bv64_add_sub_comm (bal.foldl (· + ·) 0#64) (bal[src.toNat]'hsrc_lt) amt
      have hsum1 : bal1.foldl (· + ·) 0#64 = bal.foldl (· + ·) 0#64 - amt :=
        bv64_add_right_cancel h1
      have h2 : (bal1.set dst.toNat (bal[dst.toNat]'hdst_lt + amt)).foldl (· + ·) 0#64 +
            bal1[dst.toNat]'hdst_lt1 =
          (bal1.foldl (· + ·) 0#64 + amt) + bal1[dst.toNat]'hdst_lt1 := by
        rw [foldl_add_set bal1 dst.toNat (bal[dst.toNat]'hdst_lt + amt) hdst_lt1, ← hbal1_dst]
        rw [bv64_add_comm (bal1[dst.toNat]'hdst_lt1) amt, ← bv64_add_assoc]
      have hsum2 : (bal1.set dst.toNat (bal[dst.toNat]'hdst_lt + amt)).foldl (· + ·) 0#64 =
          bal1.foldl (· + ·) 0#64 + amt :=
        bv64_add_right_cancel h2
      dsimp only [bal1] at hsum2
      rw [hsum2, hsum1, bv64_sub_add_cancel]
    · rw [hpost]
  · rw [hstep.2.2]

private theorem list_nat_sum_set (xs : List Nat) (i v : Nat) (hi : i < xs.length) :
    (xs.set i v).sum + xs[i] = xs.sum + v := by
  induction xs generalizing i with
  | nil =>
    simp at hi
  | cons x rest ih =>
    cases i with
    | zero =>
      simp only [List.set_cons_zero, List.sum_cons, List.getElem_cons_zero]
      omega
    | succ i' =>
      have hi' : i' < rest.length := by simp at hi; omega
      simp only [List.set_cons_succ, List.sum_cons, List.getElem_cons_succ]
      have h := ih i' hi'
      omega

/-- Any valid `ledger` transition conserves the exact unbounded `Nat` sum of all
    account balances, ruling out modular 64-bit underflow or overflow. -/
theorem ledger_preserves_nat_sum (accounts : Nat) (bal : List U64) (cmd src dst amt : U64)
    (out : MachineOutput)
    (hdom : machineDomain (.ledger accounts) bal)
    (hstep : denoteLedgerStep accounts bal cmd src dst amt out) :
    (out.postState.map BitVec.toNat).sum = (bal.map BitVec.toNat).sum := by
  obtain ⟨_, _, hlen⟩ := hdom
  unfold denoteLedgerStep at hstep
  split at hstep
  · rcases hstep with ⟨hguard, _, _, hpost⟩ | ⟨_, _, _, hpost⟩
    · rw [hpost]
      obtain ⟨hsrc, hdst, hne, hule, hnoovf⟩ := hguard
      have hsrc_lt : src.toNat < bal.length := by omega
      have hdst_lt : dst.toNat < bal.length := by omega
      have hne_nat : src.toNat ≠ dst.toNat := fun h => hne (BitVec.eq_of_toNat_eq h)
      have hget_src : bal.getD src.toNat 0#64 = bal[src.toNat]'hsrc_lt := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsrc_lt, Option.getD_some]
      have hget_dst : bal.getD dst.toNat 0#64 = bal[dst.toNat]'hdst_lt := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hdst_lt, Option.getD_some]
      rw [hget_src] at hule ⊢
      rw [hget_dst] at hnoovf ⊢
      have hle_nat : amt.toNat ≤ (bal[src.toNat]'hsrc_lt).toNat := by
        simpa [BitVec.ule, decide_eq_true_eq] using hule
      have hsub_nat : (bal[src.toNat]'hsrc_lt - amt).toNat =
          (bal[src.toNat]'hsrc_lt).toNat - amt.toNat := by
        rw [BitVec.toNat_sub]
        have ha := (bal[src.toNat]'hsrc_lt).isLt
        omega
      have hadd_nat : (bal[dst.toNat]'hdst_lt + amt).toNat =
          (bal[dst.toNat]'hdst_lt).toNat + amt.toNat := by
        rw [BitVec.toNat_add]
        exact Nat.mod_eq_of_lt hnoovf
      let bal1 := bal.set src.toNat (bal[src.toNat]'hsrc_lt - amt)
      have hlen1 : bal1.length = bal.length := List.length_set
      have hdst_lt1 : dst.toNat < bal1.length := by omega
      have hbal1_dst : bal1[dst.toNat]'hdst_lt1 = bal[dst.toNat]'hdst_lt := by
        dsimp only [bal1]
        exact List.getElem_set_ne hne_nat hdst_lt1
      have h1 := list_nat_sum_set (bal.map BitVec.toNat) src.toNat
        (bal[src.toNat]'hsrc_lt - amt).toNat (by simp [hsrc_lt])
      have h2 := list_nat_sum_set (bal1.map BitVec.toNat) dst.toNat
        (bal[dst.toNat]'hdst_lt + amt).toNat (by simp [hdst_lt1])
      rw [← List.map_set] at h1 h2
      simp only [List.getElem_map] at h1 h2
      rw [hbal1_dst, hadd_nat] at h2
      rw [hsub_nat] at h1
      change (bal1.map BitVec.toNat).sum + (bal[src.toNat]'hsrc_lt).toNat =
        (bal.map BitVec.toNat).sum + ((bal[src.toNat]'hsrc_lt).toNat - amt.toNat) at h1
      dsimp only [bal1] at h1 h2 ⊢
      omega
    · rw [hpost]
  · rw [hstep.2.2]

/-! ## General Automatic Non-Vacuity Theorems -/

private theorem bv64_add_one_ne_self (x : U64) : x + 1#64 ≠ x := by
  intro h
  have hnat := congrArg BitVec.toNat h
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hnat
  have hx := x.isLt
  omega

/-- Every well-formed pure specification is mathematically non-vacuous. -/
theorem nonVacuous_pureSpec (minLen maxLen : Nat) (task : PureTask) (budget : BudgetSpec)
    (h1 : 1 ≤ minLen) (h2 : minLen ≤ maxLen) (h3 : maxLen ≤ MAX_ARRAY_LEN) :
    specNonVacuous (.pureSpec minLen maxLen task budget) := by
  let xs : List U64 := List.replicate minLen 0#64
  have hlen : xs.length = minLen := List.length_replicate
  have hdom : pureDomain minLen maxLen xs := by
    refine ⟨h1, ?_, ?_, h3⟩ <;> simp [hlen] <;> omega
  have hmlt : minLen < 2 ^ 64 := by unfold MAX_ARRAY_LEN at h3; omega
  have hmlt1 : minLen + 1 < 2 ^ 64 := by unfold MAX_ARRAY_LEN at h3; omega
  have hget : ∀ (j : Nat) (hj : j < xs.length), xs[j]'hj = 0#64 := fun j hj => by
    simp [xs]
  constructor
  · -- Valid witness
    cases task with
    | argmin tie =>
      cases tie with
      | any =>
        refine ⟨xs, 0#64, 0#64, hdom, ?_⟩
        refine ⟨by simp [hlen]; omega, fun j hj => ?_, trivial⟩
        simp [hget]
      | smallest =>
        refine ⟨xs, 0#64, 0#64, hdom, ?_⟩
        refine ⟨by simp [hlen]; omega, fun j hj => ?_, fun j hj hlt => by simp at hlt⟩
        simp [hget]
      | largest =>
        refine ⟨xs, 0#64, BitVec.ofNat 64 (minLen - 1), hdom, ?_⟩
        have hto : (BitVec.ofNat 64 (minLen - 1)).toNat = minLen - 1 := by
          simp only [BitVec.toNat_ofNat]
          exact Nat.mod_eq_of_lt (by omega)
        refine ⟨by rw [hto, hlen]; omega, fun j hj => ?_, fun j hj hlt => by rw [hto] at hlt; rw [hlen] at hj; omega⟩
        simp [hget]
    | argmax tie =>
      cases tie with
      | any =>
        refine ⟨xs, 0#64, 0#64, hdom, ?_⟩
        refine ⟨by simp [hlen]; omega, fun j hj => ?_, trivial⟩
        simp [hget]
      | smallest =>
        refine ⟨xs, 0#64, 0#64, hdom, ?_⟩
        refine ⟨by simp [hlen]; omega, fun j hj => ?_, fun j hj hlt => by simp at hlt⟩
        simp [hget]
      | largest =>
        refine ⟨xs, 0#64, BitVec.ofNat 64 (minLen - 1), hdom, ?_⟩
        have hto : (BitVec.ofNat 64 (minLen - 1)).toNat = minLen - 1 := by
          simp only [BitVec.toNat_ofNat]
          exact Nat.mod_eq_of_lt (by omega)
        refine ⟨by rw [hto, hlen]; omega, fun j hj => ?_, fun j hj hlt => by rw [hto] at hlt; rw [hlen] at hj; omega⟩
        simp [hget]
    | contains op =>
      cases hcmp : evalCmp op 0#64 0#64 with
      | true =>
        refine ⟨xs, 0#64, 1#64, hdom, Or.inr rfl, ?_⟩
        constructor
        · intro _
          refine ⟨0, by rw [hlen]; omega, ?_⟩
          rw [hget 0 _]
          exact hcmp
        · intro _; rfl
      | false =>
        refine ⟨xs, 0#64, 0#64, hdom, Or.inl rfl, ?_⟩
        constructor
        · intro h01; exact absurd h01 (by decide)
        · intro ⟨j, hj, he⟩
          rw [hget j hj, hcmp] at he
          exact Bool.noConfusion he
    | firstIndex op =>
      cases hcmp : evalCmp op 0#64 0#64 with
      | true =>
        refine ⟨xs, 0#64, 0#64, hdom, Or.inl ?_⟩
        refine ⟨by simp [hlen]; omega, ?_, fun j hj hlt => by simp at hlt⟩
        rw [hget]
        exact hcmp
      | false =>
        refine ⟨xs, 0#64, BitVec.ofNat 64 minLen, hdom, Or.inr ?_⟩
        have hto : (BitVec.ofNat 64 minLen).toNat = minLen := by
          simp only [BitVec.toNat_ofNat]
          exact Nat.mod_eq_of_lt hmlt
        refine ⟨by rw [hto, hlen], fun j hj => ?_⟩
        rw [hget j hj]
        exact hcmp
    | countPred op =>
      exact ⟨xs, 0#64, BitVec.ofNat 64 (xs.filter (fun x => evalCmp op x 0#64)).length, hdom, rfl⟩
    | sumMod64 =>
      exact ⟨xs, 0#64, xs.foldl (· + ·) 0#64, hdom, rfl⟩
  · -- Invalid witness
    cases task with
    | argmin tie =>
      refine ⟨xs, 0#64, BitVec.ofNat 64 minLen, hdom, ?_⟩
      intro ⟨hlt, _⟩
      have hto : (BitVec.ofNat 64 minLen).toNat = minLen := by
        simp only [BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt hmlt
      rw [hto, hlen] at hlt
      omega
    | argmax tie =>
      refine ⟨xs, 0#64, BitVec.ofNat 64 minLen, hdom, ?_⟩
      intro ⟨hlt, _⟩
      have hto : (BitVec.ofNat 64 minLen).toNat = minLen := by
        simp only [BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt hmlt
      rw [hto, hlen] at hlt
      omega
    | contains op =>
      refine ⟨xs, 0#64, 2#64, hdom, ?_⟩
      intro ⟨h01, _⟩
      rcases h01 with h20 | h21
      · exact absurd h20 (by decide)
      · exact absurd h21 (by decide)
    | firstIndex op =>
      refine ⟨xs, 0#64, BitVec.ofNat 64 (minLen + 1), hdom, ?_⟩
      have hto : (BitVec.ofNat 64 (minLen + 1)).toNat = minLen + 1 := by
        simp only [BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt hmlt1
      intro hvalid
      rcases hvalid with ⟨hlt, _⟩ | ⟨heq, _⟩
      · rw [hto, hlen] at hlt; omega
      · rw [hto, hlen] at heq; omega
    | countPred op =>
      refine ⟨xs, 0#64, BitVec.ofNat 64 (xs.filter (fun x => evalCmp op x 0#64)).length + 1#64, hdom, ?_⟩
      exact bv64_add_one_ne_self _
    | sumMod64 =>
      refine ⟨xs, 0#64, xs.foldl (· + ·) 0#64 + 1#64, hdom, ?_⟩
      exact bv64_add_one_ne_self _

/-- Every well-formed `seats` machine specification is mathematically non-vacuous. -/
theorem nonVacuous_seats (cap : Nat) (budget : BudgetSpec)
    (h1 : 1 ≤ cap) (h2 : cap ≤ 64) :
    specNonVacuous (.machineSpec (.seats cap) budget) := by
  have hdom0 : machineDomain (.seats cap) [0#64] := by
    refine ⟨h1, h2, rfl, fun s _ _ => ?_⟩
    simp [bitAt_zero]
  refine ⟨?_, ?_, ?_⟩
  · -- Accepting transition (reserve slot 0 from empty bitset)
    refine ⟨[0#64], 0#64, 0#64, 0#64, 0#64,
      { status := 0#64, reply := 0#64, postState := [setBitAt 0#64 0] },
      hdom0, ?_, rfl⟩
    dsimp only [denoteMachineValid, denoteSeatsStep]
    split
    · left
      refine ⟨0, by omega, bitAt_zero 0, fun k hk => by omega, rfl, rfl, rfl⟩
    · contradiction
  · -- Rejecting transition (release unset slot 0)
    refine ⟨[0#64], 1#64, 0#64, 0#64, 0#64,
      { status := 1#64, reply := 0#64, postState := [0#64] },
      hdom0, ?_, rfl⟩
    dsimp only [denoteMachineValid, denoteSeatsStep]
    split
    · next h => exact absurd h (by decide)
    · split
      · right
        refine ⟨?_, rfl, rfl, rfl⟩
        intro ⟨_, hbit⟩
        change bitAt 0#64 0 = true at hbit
        rw [bitAt_zero] at hbit
        exact Bool.noConfusion hbit
      · contradiction
  · -- Invalid output (status 0 on unknown command 2)
    refine ⟨[0#64], 2#64, 0#64, 0#64, 0#64,
      { status := 0#64, reply := 0#64, postState := [0#64] },
      hdom0, ?_⟩
    dsimp only [denoteMachineValid, denoteSeatsStep]
    intro h
    split at h
    · next h20 => exact absurd h20 (by decide)
    · split at h
      · next h21 => exact absurd h21 (by decide)
      · exact absurd h.1 (by decide)

/-- Every well-formed `ledger` machine specification is mathematically non-vacuous. -/
theorem nonVacuous_ledger (accounts : Nat) (budget : BudgetSpec)
    (h1 : 2 ≤ accounts) (h2 : accounts ≤ 64) :
    specNonVacuous (.machineSpec (.ledger accounts) budget) := by
  let bal : List U64 := List.replicate accounts 10#64
  have hlen : bal.length = accounts := List.length_replicate
  have hdom : machineDomain (.ledger accounts) bal := ⟨h1, h2, hlen⟩
  have hget0 : bal.getD 0 0#64 = 10#64 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen]; omega)]
    simp [bal]
  have hget1 : bal.getD 1 0#64 = 10#64 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen]; omega)]
    simp [bal]
  refine ⟨?_, ?_, ?_⟩
  · -- Accepting transition (transfer 1 from account 0 to account 1)
    let outOk : MachineOutput :=
      { status := 0#64
        reply := 0#64
        postState := (bal.set 0 (bal.getD 0 0#64 - 1#64)).set 1 (bal.getD 1 0#64 + 1#64) }
    refine ⟨bal, 0#64, 0#64, 1#64, 1#64, outOk, hdom, ?_, rfl⟩
    dsimp only [denoteMachineValid, denoteLedgerStep]
    split
    · left
      refine ⟨?_, rfl, rfl, rfl⟩
      refine ⟨by simp; omega, by simp; omega, by decide, ?_, ?_⟩
      · change BitVec.ule 1#64 (bal.getD 0 0#64) = true
        rw [hget0]
        decide
      · change (bal.getD 1 0#64).toNat + (1#64 : U64).toNat < 2 ^ 64
        rw [hget1]
        decide
    · contradiction
  · -- Rejecting transition (self-transfer src = dst = 0)
    refine ⟨bal, 0#64, 0#64, 0#64, 1#64,
      { status := 1#64, reply := 0#64, postState := bal },
      hdom, ?_, rfl⟩
    dsimp only [denoteMachineValid, denoteLedgerStep]
    split
    · right
      refine ⟨?_, rfl, rfl, rfl⟩
      intro ⟨_, _, hne, _, _⟩
      exact hne rfl
    · contradiction
  · -- Invalid output (status 0 on unknown command 1)
    refine ⟨bal, 1#64, 0#64, 1#64, 1#64,
      { status := 0#64, reply := 0#64, postState := bal },
      hdom, ?_⟩
    dsimp only [denoteMachineValid, denoteLedgerStep]
    intro h
    split at h
    · next h10 => exact absurd h10 (by decide)
    · exact absurd h.1 (by decide)

end Wrela.Semantics
