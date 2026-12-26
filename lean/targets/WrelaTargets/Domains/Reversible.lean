/-
  WrelaTargets.Domains.Reversible: Landauer `erased_bits` thermodynamic reversibility
  cost axis and bijective reversible instruction semantics over WrelaCore.Semantics.U64.
  Proves global bijectivity of all zero-erasure (`erasedBits = 0`) programs and
  strict positive erasure (`erasedBits ≥ 64 > 0`) for any program executing `overwrite`.
-/

import WrelaCore.Semantics

namespace WrelaTargets.Domains.Reversible

open WrelaCore.Semantics

/-! ## Landauer Reversibility Cost Axis -/

/-- Thermodynamic reversibility cost vector tracking execution steps and erased bits. -/
structure RevCost where
  steps      : Nat := 0
  erasedBits : Nat := 0
  deriving DecidableEq, BEq, Repr

/-- Zero reversibility cost. -/
def RevCost.zero : RevCost := {}

/-- Component-wise addition of reversibility cost vectors. -/
def RevCost.add (a b : RevCost) : RevCost :=
  { steps      := a.steps + b.steps
    erasedBits := a.erasedBits + b.erasedBits }

/-- Component-wise partial order (`≤`) on reversibility cost vectors. -/
def RevCost.le (a b : RevCost) : Prop :=
  a.steps ≤ b.steps ∧ a.erasedBits ≤ b.erasedBits

instance : HAdd RevCost RevCost RevCost := ⟨RevCost.add⟩
instance : LE RevCost := ⟨RevCost.le⟩

@[simp] theorem RevCost.add_steps (a b : RevCost) : (a + b).steps = a.steps + b.steps := rfl
@[simp] theorem RevCost.add_erasedBits (a b : RevCost) :
    (a + b).erasedBits = a.erasedBits + b.erasedBits := rfl

@[simp]
theorem RevCost.add_zero (a : RevCost) : a + RevCost.zero = a := by
  cases a
  change RevCost.mk (_ + 0) (_ + 0) = _
  simp

@[simp]
theorem RevCost.zero_add (a : RevCost) : RevCost.zero + a = a := by
  cases a
  change RevCost.mk (0 + _) (0 + _) = _
  simp

theorem RevCost.add_comm (a b : RevCost) : a + b = b + a := by
  cases a; cases b
  change RevCost.mk (_ + _) (_ + _) = RevCost.mk (_ + _) (_ + _)
  simp only [RevCost.mk.injEq]
  exact ⟨Nat.add_comm _ _, Nat.add_comm _ _⟩

theorem RevCost.add_assoc (a b c : RevCost) : (a + b) + c = a + (b + c) := by
  cases a; cases b; cases c
  change RevCost.mk (_ + _ + _) (_ + _ + _) = RevCost.mk (_ + (_ + _)) (_ + (_ + _))
  simp only [RevCost.mk.injEq]
  exact ⟨Nat.add_assoc _ _ _, Nat.add_assoc _ _ _⟩

theorem RevCost.le_refl (a : RevCost) : a.le a :=
  ⟨Nat.le_refl _, Nat.le_refl _⟩

theorem RevCost.le_trans {a b c : RevCost} (hab : a.le b) (hbc : b.le c) : a.le c :=
  ⟨Nat.le_trans hab.1 hbc.1, Nat.le_trans hab.2 hbc.2⟩

theorem RevCost.le_add_right (a b : RevCost) : a.le (a + b) :=
  ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩

/-! ## Reversible Machine State & Instruction Set -/

/-- Register identifier in the unbounded reversible register file. -/
abbrev RegId := Nat

/-- Reversible machine state: register file mapping `RegId` to 64-bit architectural words. -/
structure RevState where
  regs : RegId → U64

/-- Read register `r` from reversible state `st`. -/
def RevState.get (st : RevState) (r : RegId) : U64 :=
  st.regs r

/-- Update register `r` to value `v` in reversible state `st`. -/
def RevState.set (st : RevState) (r : RegId) (v : U64) : RevState :=
  { regs := fun r' => if r' = r then v else st.regs r' }

@[ext]
theorem RevState.ext {s1 s2 : RevState} (h : ∀ r : RegId, s1.get r = s2.get r) : s1 = s2 := by
  cases s1; cases s2
  congr 1
  funext r
  exact h r

@[simp]
theorem RevState.get_set_same (st : RevState) (r : RegId) (v : U64) :
    (st.set r v).get r = v := by
  simp [RevState.set, RevState.get]

@[simp]
theorem RevState.get_set_ne (st : RevState) (r r' : RegId) (v : U64) (hne : r' ≠ r) :
    (st.set r v).get r' = st.get r' := by
  simp [RevState.set, RevState.get, hne]

/-- Reversible + Landauer-costed instruction set over `U64` registers:
    - 7 bijective primitives (`erasedBits = 0`): `rxor`, `rswap`, `radd`, `rsub`,
      `cnot`, `toffoli`, `fredkin`, all with unified 64-bit bitwise semantics and
      strict architectural faults (`none`) on self-aliasing operands.
    - 1 irreversible primitive (`erasedBits = 64`): `overwrite`, which destroys the previous
      64-bit register contents and pays Landauer's 64-bit erasure cost. -/
inductive RevInstr where
  | rxor      (dst src : RegId)
  | rswap     (a b : RegId)
  | radd      (dst src : RegId)
  | rsub      (dst src : RegId)
  | cnot      (ctrl target : RegId)
  | toffoli   (c1 c2 target : RegId)
  | fredkin   (ctrl t1 t2 : RegId)
  | overwrite (dst : RegId) (val : U64)
  deriving DecidableEq, BEq, Repr

/-- Per-instruction Landauer reversibility cost (`overwrite` charges 64 erased bits;
    all 7 bijective primitives charge 0 erased bits). -/
def instrRevCost : RevInstr → RevCost
  | .overwrite _ _ => { steps := 1, erasedBits := 64 }
  | _              => { steps := 1, erasedBits := 0 }

/-- Total static Landauer cost of a reversible instruction list. -/
def progRevCost : List RevInstr → RevCost
  | []      => RevCost.zero
  | i :: is => instrRevCost i + progRevCost is

/-- Syntactic inverse of a reversible instruction (`radd ↔ rsub`; all other bijective
    primitives are self-inverse involutions). -/
def invInstr : RevInstr → RevInstr
  | .rxor dst src       => .rxor dst src
  | .rswap a b          => .rswap a b
  | .radd dst src       => .rsub dst src
  | .rsub dst src       => .radd dst src
  | .cnot ctrl target   => .cnot ctrl target
  | .toffoli c1 c2 t    => .toffoli c1 c2 t
  | .fredkin ctrl t1 t2 => .fredkin ctrl t1 t2
  | .overwrite dst val  => .overwrite dst val

/-- Syntactic inverse of a straight-line reversible program (reverse order, invert each op). -/
def invProg (prog : List RevInstr) : List RevInstr :=
  (prog.map invInstr).reverse

/-- Well-formedness predicate rejecting all self-aliasing operand configurations that would
    break bijectivity or duplicate control/target registers. -/
def RevInstr.noSelfAlias : RevInstr → Prop
  | .rxor dst src       => dst ≠ src
  | .rswap _ _          => True
  | .radd dst src       => dst ≠ src
  | .rsub dst src       => dst ≠ src
  | .cnot ctrl target   => ctrl ≠ target
  | .toffoli c1 c2 t    => c1 ≠ c2 ∧ t ≠ c1 ∧ t ≠ c2
  | .fredkin ctrl t1 t2 => ctrl ≠ t1 ∧ ctrl ≠ t2 ∧ t1 ≠ t2
  | .overwrite _ _      => True

/-- Registers read or written by a reversible instruction. -/
def RevInstr.touchedRegs : RevInstr → List RegId
  | .rxor dst src       => [dst, src]
  | .rswap a b          => [a, b]
  | .radd dst src       => [dst, src]
  | .rsub dst src       => [dst, src]
  | .cnot ctrl target   => [ctrl, target]
  | .toffoli c1 c2 t    => [c1, c2, t]
  | .fredkin ctrl t1 t2 => [ctrl, t1, t2]
  | .overwrite dst _    => [dst]

/-- Registers mutated (written) by a reversible instruction. -/
def RevInstr.writtenRegs : RevInstr → List RegId
  | .rxor dst _         => [dst]
  | .rswap a b          => [a, b]
  | .radd dst _         => [dst]
  | .rsub dst _         => [dst]
  | .cnot _ target      => [target]
  | .toffoli _ _ t      => [t]
  | .fredkin _ t1 t2    => [t1, t2]
  | .overwrite dst _    => [dst]

/-- Deterministic single-step semantics of `RevInstr`, returning `Option RevState`:
    strictly faults (`none`) on ANY self-aliasing operand configuration (`rxor r r`,
    `radd r r`, `rsub r r`, `cnot r r`, duplicate registers in `toffoli` or `fredkin`).
    `cnot`, `toffoli`, and `fredkin` share unified 64-bit lane-wise bitwise semantics. -/
def stepRev (i : RevInstr) (st : RevState) : Option RevState :=
  match i with
  | .rxor dst src =>
    if dst = src then none
    else some (st.set dst (st.get dst ^^^ st.get src))
  | .rswap a b =>
    let va := st.get a
    let vb := st.get b
    some ((st.set a vb).set b va)
  | .radd dst src =>
    if dst = src then none
    else some (st.set dst (st.get dst + st.get src))
  | .rsub dst src =>
    if dst = src then none
    else some (st.set dst (st.get dst - st.get src))
  | .cnot ctrl target =>
    if ctrl = target then none
    else some (st.set target (st.get target ^^^ st.get ctrl))
  | .toffoli c1 c2 target =>
    if c1 = c2 ∨ target = c1 ∨ target = c2 then none
    else some (st.set target (st.get target ^^^ (st.get c1 &&& st.get c2)))
  | .fredkin ctrl t1 t2 =>
    if ctrl = t1 ∨ ctrl = t2 ∨ t1 = t2 then none
    else
      let c := st.get ctrl
      let x := st.get t1
      let y := st.get t2
      let diff := (x ^^^ y) &&& c
      some ((st.set t1 (x ^^^ diff)).set t2 (y ^^^ diff))
  | .overwrite dst val =>
    some (st.set dst val)

/-- Multi-step execution returning `Option (RevState × RevCost)`, propagating faults (`none`). -/
def execRev : List RevInstr → RevState → Option (RevState × RevCost)
  | [],      st => some (st, RevCost.zero)
  | i :: is, st =>
    match stepRev i st with
    | none     => none
    | some st1 =>
      match execRev is st1 with
      | none           => none
      | some (stF, cR) => some (stF, instrRevCost i + cR)

/-! ## Self-Aliasing Fault Proofs -/

/-- All self-aliasing operand configurations strictly fault (`none`) in `stepRev`. -/
theorem stepRev_self_alias_faults (st : RevState) :
    (∀ r, stepRev (.rxor r r) st = none) ∧
    (∀ r, stepRev (.radd r r) st = none) ∧
    (∀ r, stepRev (.rsub r r) st = none) ∧
    (∀ r, stepRev (.cnot r r) st = none) ∧
    (∀ c1 c2 t, (c1 = c2 ∨ t = c1 ∨ t = c2) → stepRev (.toffoli c1 c2 t) st = none) ∧
    (∀ c t1 t2, (c = t1 ∨ c = t2 ∨ t1 = t2) → stepRev (.fredkin c t1 t2) st = none) := by
  refine ⟨fun r => by simp [stepRev],
          fun r => by simp [stepRev],
          fun r => by simp [stepRev],
          fun r => by simp [stepRev],
          fun c1 c2 t h => by simp [stepRev, h],
          fun c t1 t2 h => by simp [stepRev, h]⟩

theorem stepRev_isSome_iff_noSelfAlias (i : RevInstr) (st : RevState) :
    (stepRev i st).isSome = true ↔ i.noSelfAlias := by
  cases i with
  | rxor dst src =>
    unfold stepRev RevInstr.noSelfAlias; by_cases h : dst = src <;> simp [h]
  | rswap a b =>
    simp [stepRev, RevInstr.noSelfAlias]
  | radd dst src =>
    unfold stepRev RevInstr.noSelfAlias; by_cases h : dst = src <;> simp [h]
  | rsub dst src =>
    unfold stepRev RevInstr.noSelfAlias; by_cases h : dst = src <;> simp [h]
  | cnot ctrl target =>
    unfold stepRev RevInstr.noSelfAlias; by_cases h : ctrl = target <;> simp [h]
  | toffoli c1 c2 t =>
    unfold stepRev RevInstr.noSelfAlias
    by_cases h : c1 = c2 ∨ t = c1 ∨ t = c2
    · simp only [h, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, false_iff]
      intro ⟨h1, h2, h3⟩; rcases h with h | h | h <;> contradiction
    · simp only [h, ↓reduceIte, Option.isSome_some, true_iff]
      exact ⟨fun h1 => h (Or.inl h1), fun h2 => h (Or.inr (Or.inl h2)),
             fun h3 => h (Or.inr (Or.inr h3))⟩
  | fredkin ctrl t1 t2 =>
    unfold stepRev RevInstr.noSelfAlias
    by_cases h : ctrl = t1 ∨ ctrl = t2 ∨ t1 = t2
    · simp only [h, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, false_iff]
      intro ⟨h1, h2, h3⟩; rcases h with h | h | h <;> contradiction
    · simp only [h, ↓reduceIte, Option.isSome_some, true_iff]
      exact ⟨fun h1 => h (Or.inl h1), fun h2 => h (Or.inr (Or.inl h2)),
             fun h3 => h (Or.inr (Or.inr h3))⟩
  | overwrite dst val =>
    simp [stepRev, RevInstr.noSelfAlias]

theorem noSelfAlias_invInstr (i : RevInstr) : (invInstr i).noSelfAlias ↔ i.noSelfAlias := by
  cases i <;> simp [invInstr, RevInstr.noSelfAlias]

theorem touchedRegs_invInstr (i : RevInstr) : (invInstr i).touchedRegs = i.touchedRegs := by
  cases i <;> rfl

/-! ## Algebraic Helpers for `U64` Bijectivity -/

private theorem u64_xor_cancel_right (x y : U64) : (x ^^^ y) ^^^ y = x := by
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

private theorem u64_add_sub_cancel (x y : U64) : (x + y) - y = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add]
  have hx := x.isLt
  have hy := y.isLt
  omega

private theorem u64_sub_add_cancel (x y : U64) : (x - y) + y = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub]
  have hx := x.isLt
  have hy := y.isLt
  omega

private theorem u64_fredkin_diff_inv (x y d : U64) :
    (x ^^^ d) ^^^ (y ^^^ d) = x ^^^ y := by
  rw [← BitVec.xor_assoc (x ^^^ d) y d,
      BitVec.xor_assoc x d y,
      BitVec.xor_comm d y,
      ← BitVec.xor_assoc x y d,
      u64_xor_cancel_right (x ^^^ y) d]

/-! ## Core Reversibility & Landauer Soundness Theorems -/

private theorem invInstr_involutive (i : RevInstr) : invInstr (invInstr i) = i := by
  cases i <;> rfl

@[simp]
theorem instrRevCost_invInstr (i : RevInstr) :
    instrRevCost (invInstr i) = instrRevCost i := by
  cases i <;> rfl

/-- Left-inverse property for every zero-erasure `RevInstr` on every non-faulting step. -/
theorem stepRev_inv_left {i : RevInstr} {st st' : RevState}
    (hzero : (instrRevCost i).erasedBits = 0)
    (hstep : stepRev i st = some st') :
    stepRev (invInstr i) st' = some st := by
  cases i with
  | rxor dst src =>
    unfold stepRev at hstep
    by_cases h : dst = src
    · simp [h] at hstep
    · simp only [h, ↓reduceIte, Option.some.injEq] at hstep
      subst hstep
      unfold invInstr stepRev
      simp only [h, ↓reduceIte, Option.some.injEq]
      have hne : src ≠ dst := Ne.symm h
      apply RevState.ext; intro r
      by_cases hr : r = dst
      · subst hr
        simp [RevState.get_set_same, RevState.get_set_ne _ _ _ _ hne, u64_xor_cancel_right]
      · simp [RevState.get_set_ne _ _ _ _ hr]
  | rswap a b =>
    unfold stepRev at hstep
    dsimp only at hstep
    injection hstep with hs'; subst hs'
    unfold invInstr stepRev; dsimp only
    apply congrArg some
    apply RevState.ext; intro r
    by_cases hab : a = b
    · subst hab
      by_cases hr : r = a
      · subst hr; simp [RevState.get_set_same]
      · simp [RevState.get_set_ne _ _ _ _ hr]
    · by_cases hrb : r = b
      · subst hrb
        simp [RevState.get_set_same, RevState.get_set_ne _ _ _ _ hab]
      · by_cases hra : r = a
        · subst hra
          simp [RevState.get_set_same, RevState.get_set_ne _ _ _ _ hab]
        · simp [RevState.get_set_ne _ _ _ _ hrb, RevState.get_set_ne _ _ _ _ hra]
  | radd dst src =>
    unfold stepRev at hstep
    by_cases h : dst = src
    · simp [h] at hstep
    · simp only [h, ↓reduceIte, Option.some.injEq] at hstep
      subst hstep
      unfold invInstr stepRev
      simp only [h, ↓reduceIte, Option.some.injEq]
      have hne : src ≠ dst := Ne.symm h
      apply RevState.ext; intro r
      by_cases hr : r = dst
      · subst hr
        simp [RevState.get_set_same, RevState.get_set_ne _ _ _ _ hne, u64_add_sub_cancel]
      · simp [RevState.get_set_ne _ _ _ _ hr]
  | rsub dst src =>
    unfold stepRev at hstep
    by_cases h : dst = src
    · simp [h] at hstep
    · simp only [h, ↓reduceIte, Option.some.injEq] at hstep
      subst hstep
      unfold invInstr stepRev
      simp only [h, ↓reduceIte, Option.some.injEq]
      have hne : src ≠ dst := Ne.symm h
      apply RevState.ext; intro r
      by_cases hr : r = dst
      · subst hr
        simp [RevState.get_set_same, RevState.get_set_ne _ _ _ _ hne, u64_sub_add_cancel]
      · simp [RevState.get_set_ne _ _ _ _ hr]
  | cnot ctrl target =>
    unfold stepRev at hstep
    by_cases h : ctrl = target
    · simp [h] at hstep
    · simp only [h, ↓reduceIte, Option.some.injEq] at hstep
      subst hstep
      unfold invInstr stepRev
      simp only [h, ↓reduceIte, Option.some.injEq]
      apply RevState.ext; intro r
      by_cases hr : r = target
      · subst hr
        simp [RevState.get_set_same, RevState.get_set_ne _ _ _ _ h, u64_xor_cancel_right]
      · simp [RevState.get_set_ne _ _ _ _ hr]
  | toffoli c1 c2 target =>
    unfold stepRev at hstep
    by_cases h : c1 = c2 ∨ target = c1 ∨ target = c2
    · simp [h] at hstep
    · simp only [h, ↓reduceIte, Option.some.injEq] at hstep
      subst hstep
      unfold invInstr stepRev
      simp only [h, ↓reduceIte, Option.some.injEq]
      have hne1 : c1 ≠ target := fun heq => h (Or.inr (Or.inl heq.symm))
      have hne2 : c2 ≠ target := fun heq => h (Or.inr (Or.inr heq.symm))
      apply RevState.ext; intro r
      by_cases hr : r = target
      · subst hr
        simp [RevState.get_set_same, RevState.get_set_ne _ _ _ _ hne1,
          RevState.get_set_ne _ _ _ _ hne2, u64_xor_cancel_right]
      · simp [RevState.get_set_ne _ _ _ _ hr]
  | fredkin ctrl t1 t2 =>
    unfold stepRev at hstep
    by_cases h : ctrl = t1 ∨ ctrl = t2 ∨ t1 = t2
    · simp [h] at hstep
    · simp only [h, ↓reduceIte, Option.some.injEq] at hstep
      subst hstep
      unfold invInstr stepRev
      simp only [h, ↓reduceIte, Option.some.injEq]
      have hc1 : ctrl ≠ t1 := fun heq => h (Or.inl heq)
      have hc2 : ctrl ≠ t2 := fun heq => h (Or.inr (Or.inl heq))
      have h12 : t1 ≠ t2 := fun heq => h (Or.inr (Or.inr heq))
      have hgetC :
          ((st.set t1 (st.get t1 ^^^ ((st.get t1 ^^^ st.get t2) &&& st.get ctrl))).set t2
            (st.get t2 ^^^ ((st.get t1 ^^^ st.get t2) &&& st.get ctrl))).get ctrl = st.get ctrl := by
        rw [RevState.get_set_ne _ _ _ _ hc2, RevState.get_set_ne _ _ _ _ hc1]
      have hget1 :
          ((st.set t1 (st.get t1 ^^^ ((st.get t1 ^^^ st.get t2) &&& st.get ctrl))).set t2
            (st.get t2 ^^^ ((st.get t1 ^^^ st.get t2) &&& st.get ctrl))).get t1 =
            st.get t1 ^^^ ((st.get t1 ^^^ st.get t2) &&& st.get ctrl) := by
        rw [RevState.get_set_ne _ _ _ _ h12, RevState.get_set_same]
      have hget2 :
          ((st.set t1 (st.get t1 ^^^ ((st.get t1 ^^^ st.get t2) &&& st.get ctrl))).set t2
            (st.get t2 ^^^ ((st.get t1 ^^^ st.get t2) &&& st.get ctrl))).get t2 =
            st.get t2 ^^^ ((st.get t1 ^^^ st.get t2) &&& st.get ctrl) := by
        rw [RevState.get_set_same]
      rw [hgetC, hget1, hget2, u64_fredkin_diff_inv]
      apply RevState.ext; intro r
      by_cases hr2 : r = t2
      · subst hr2
        rw [RevState.get_set_same, u64_xor_cancel_right]
      · by_cases hr1 : r = t1
        · subst hr1
          rw [RevState.get_set_ne _ _ _ _ h12, RevState.get_set_same, u64_xor_cancel_right]
        · rw [RevState.get_set_ne _ _ _ _ hr2, RevState.get_set_ne _ _ _ _ hr1,
              RevState.get_set_ne _ _ _ _ hr2, RevState.get_set_ne _ _ _ _ hr1]
  | overwrite dst val =>
    simp [instrRevCost] at hzero

/-- **Per-Instruction Bijectivity Theorem:**
    Every zero-erasure instruction (`(instrRevCost i).erasedBits = 0`) is strictly bijective
    on its valid non-aliasing domain, with exact two-sided inverse `invInstr i`:
    `stepRev i st = some st' ↔ stepRev (invInstr i) st' = some st`. -/
theorem revInstr_bijective (i : RevInstr) (hzero : (instrRevCost i).erasedBits = 0) :
    ∀ st st' : RevState,
      stepRev i st = some st' ↔ stepRev (invInstr i) st' = some st := by
  intro st st'
  constructor
  · exact stepRev_inv_left hzero
  · intro hinv
    have hzeroInv : (instrRevCost (invInstr i)).erasedBits = 0 := by
      rw [instrRevCost_invInstr]; exact hzero
    have h := stepRev_inv_left hzeroInv hinv
    rwa [invInstr_involutive] at h

/-- On any alias-free, zero-erasure instruction, `stepRev i` is total, injective, and surjective. -/
theorem revInstr_total_bijective (i : RevInstr)
    (hzero : (instrRevCost i).erasedBits = 0) (hno : i.noSelfAlias) :
    (∀ st, ∃ st', stepRev i st = some st' ∧ stepRev (invInstr i) st' = some st) ∧
    (∀ st', ∃ st, stepRev i st = some st') ∧
    (∀ s1 s2 st', stepRev i s1 = some st' → stepRev i s2 = some st' → s1 = s2) := by
  have hnoInv : (invInstr i).noSelfAlias := (noSelfAlias_invInstr i).mpr hno
  refine ⟨?_, ?_, ?_⟩
  · intro st
    have hsome := (stepRev_isSome_iff_noSelfAlias i st).mpr hno
    cases h : stepRev i st with
    | none => rw [h] at hsome; simp at hsome
    | some st' => exact ⟨st', rfl, (revInstr_bijective i hzero st st').mp h⟩
  · intro st'
    have hsome := (stepRev_isSome_iff_noSelfAlias (invInstr i) st').mpr hnoInv
    cases h : stepRev (invInstr i) st' with
    | none => rw [h] at hsome; simp at hsome
    | some st => exact ⟨st, (revInstr_bijective i hzero st st').mpr h⟩
  · intro s1 s2 st' h1 h2
    have hi1 := (revInstr_bijective i hzero s1 st').mp h1
    have hi2 := (revInstr_bijective i hzero s2 st').mp h2
    rw [hi1] at hi2
    exact Option.some.inj hi2

/-! ## Multi-Step Program Composition & Global Invertibility -/

theorem execRev_cost {prog : List RevInstr} {st st' : RevState} {cost : RevCost}
    (hexec : execRev prog st = some (st', cost)) :
    cost = progRevCost prog := by
  induction prog generalizing st st' cost with
  | nil =>
    unfold execRev at hexec
    injection hexec with hpair
    injection hpair with _ hc
    exact hc.symm
  | cons i rest ih =>
    unfold execRev at hexec
    cases hs : stepRev i st with
    | none => rw [hs] at hexec; cases hexec
    | some st1 =>
      rw [hs] at hexec; dsimp only at hexec
      cases hr : execRev rest st1 with
      | none => rw [hr] at hexec; cases hexec
      | some p =>
        rcases p with ⟨stF, cR⟩
        rw [hr] at hexec; dsimp only at hexec
        injection hexec with hpair
        injection hpair with _ hc
        subst hc
        rw [ih hr]
        rfl

theorem execRev_isSome_of_noSelfAlias (prog : List RevInstr)
    (hno : ∀ i ∈ prog, i.noSelfAlias) (st : RevState) :
    ∃ st', execRev prog st = some (st', progRevCost prog) := by
  induction prog generalizing st with
  | nil => exact ⟨st, rfl⟩
  | cons i rest ih =>
    have hi : i.noSelfAlias := hno i (List.Mem.head rest)
    have hrest : ∀ j ∈ rest, j.noSelfAlias := fun j hj => hno j (List.Mem.tail i hj)
    have hsome := (stepRev_isSome_iff_noSelfAlias i st).mpr hi
    cases hs : stepRev i st with
    | none => rw [hs] at hsome; simp at hsome
    | some st1 =>
      rcases ih hrest st1 with ⟨stF, hrun⟩
      refine ⟨stF, ?_⟩
      unfold execRev progRevCost
      rw [hs]; dsimp only; rw [hrun]

theorem execRev_append (p1 p2 : List RevInstr) (st : RevState) :
    execRev (p1 ++ p2) st =
      match execRev p1 st with
      | none => none
      | some (s1, c1) =>
        match execRev p2 s1 with
        | none => none
        | some (s2, c2) => some (s2, c1 + c2) := by
  induction p1 generalizing st with
  | nil =>
    simp only [List.nil_append, execRev]
    cases execRev p2 st with
    | none => rfl
    | some p => rcases p with ⟨s2, c2⟩; simp
  | cons i rest ih =>
    simp only [List.cons_append, execRev]
    cases hs : stepRev i st with
    | none => rfl
    | some st1 =>
      dsimp only
      rw [ih st1]
      cases h1 : execRev rest st1 with
      | none => rfl
      | some p1res =>
        rcases p1res with ⟨s1, c1⟩
        dsimp only
        cases h2 : execRev p2 s1 with
        | none => rfl
        | some p2res =>
          rcases p2res with ⟨s2, c2⟩
          simp [RevCost.add_assoc]

theorem progRevCost_append (p1 p2 : List RevInstr) :
    progRevCost (p1 ++ p2) = progRevCost p1 + progRevCost p2 := by
  induction p1 with
  | nil => simp [progRevCost]
  | cons i rest ih =>
    simp only [List.cons_append, progRevCost, ih, RevCost.add_assoc]

theorem progRevCost_invProg (prog : List RevInstr) :
    progRevCost (invProg prog) = progRevCost prog := by
  induction prog with
  | nil => rfl
  | cons i rest ih =>
    unfold invProg
    simp only [List.map_cons, List.reverse_cons]
    rw [progRevCost_append]
    change progRevCost (invProg rest) + (instrRevCost (invInstr i) + RevCost.zero) =
      instrRevCost i + progRevCost rest
    rw [ih, RevCost.add_zero, instrRevCost_invInstr, RevCost.add_comm]

theorem invProg_involutive (prog : List RevInstr) :
    invProg (invProg prog) = prog := by
  unfold invProg
  rw [List.map_reverse, List.reverse_reverse, List.map_map]
  have hcomp : invInstr ∘ invInstr = id := funext invInstr_involutive
  rw [hcomp, List.map_id]

private theorem execRev_invProg_left {prog : List RevInstr} {st st' : RevState} {cost : RevCost}
    (hzero : (progRevCost prog).erasedBits = 0)
    (hexec : execRev prog st = some (st', cost)) :
    execRev (invProg prog) st' = some (st, progRevCost prog) := by
  induction prog generalizing st st' cost with
  | nil =>
    unfold execRev at hexec
    injection hexec with hpair
    injection hpair with hst _
    subst hst
    rfl
  | cons i rest ih =>
    simp only [progRevCost, RevCost.add_erasedBits] at hzero
    have hi0 : (instrRevCost i).erasedBits = 0 := by omega
    have hrest0 : (progRevCost rest).erasedBits = 0 := by omega
    unfold execRev at hexec
    cases hs : stepRev i st with
    | none => rw [hs] at hexec; cases hexec
    | some st1 =>
      rw [hs] at hexec; dsimp only at hexec
      cases hr : execRev rest st1 with
      | none => rw [hr] at hexec; cases hexec
      | some p =>
        rcases p with ⟨stF, cR⟩
        rw [hr] at hexec; dsimp only at hexec
        injection hexec with hpair
        injection hpair with hstF _
        subst hstF
        have hinvRest := ih hrest0 hr
        have hinvI := stepRev_inv_left hi0 hs
        have hinvCons : invProg (i :: rest) = invProg rest ++ [invInstr i] := by
          simp [invProg]
        rw [hinvCons, execRev_append, hinvRest]; dsimp only
        simp only [execRev, hinvI, RevCost.zero_add, instrRevCost_invInstr, progRevCost, RevCost.add_comm]

/-- **Global Invertibility Theorem for Zero-Erasure Programs:**
    Any program with `erasedBits = 0` is globally invertible via `invProg prog` across all
    non-faulting executions, with exact left and right inverse identities and zero
    erased bits in `invProg prog` as well. -/
theorem zero_erased_bits_program_invertible (prog : List RevInstr)
    (hzero : (progRevCost prog).erasedBits = 0) :
    (∀ st st' cost,
      execRev prog st = some (st', cost) →
      execRev (invProg prog) st' = some (st, progRevCost prog)) ∧
    (∀ st st' cost,
      execRev (invProg prog) st' = some (st, cost) →
      execRev prog st = some (st', progRevCost prog)) ∧
    (progRevCost (invProg prog)).erasedBits = 0 := by
  have hzeroInv : (progRevCost (invProg prog)).erasedBits = 0 := by
    rw [progRevCost_invProg]; exact hzero
  refine ⟨fun st st' cost hex => execRev_invProg_left hzero hex, ?_, hzeroInv⟩
  intro st st' cost hexInv
  have h := execRev_invProg_left hzeroInv hexInv
  rwa [invProg_involutive, progRevCost_invProg] at h

/-- Corollary: for any alias-free zero-erasure program, `execRev prog` is a total bijection
    on `RevState`. -/
theorem zero_erased_bits_execRev_bijective (prog : List RevInstr)
    (hzero : (progRevCost prog).erasedBits = 0)
    (hno : ∀ i ∈ prog, i.noSelfAlias) :
    (∀ st, ∃ st', execRev prog st = some (st', progRevCost prog) ∧
                  execRev (invProg prog) st' = some (st, progRevCost prog)) ∧
    (∀ s1 s2 st' c1 c2,
      execRev prog s1 = some (st', c1) → execRev prog s2 = some (st', c2) → s1 = s2) ∧
    (∀ st', ∃ st, execRev prog st = some (st', progRevCost prog)) := by
  have ⟨hleft, hright, _⟩ := zero_erased_bits_program_invertible prog hzero
  have hnoInv : ∀ i ∈ invProg prog, i.noSelfAlias := by
    intro i hi
    unfold invProg at hi
    rw [List.mem_reverse, List.mem_map] at hi
    rcases hi with ⟨j, hj, rfl⟩
    exact (noSelfAlias_invInstr j).mpr (hno j hj)
  refine ⟨?_, ?_, ?_⟩
  · intro st
    rcases execRev_isSome_of_noSelfAlias prog hno st with ⟨st', hex⟩
    exact ⟨st', hex, hleft st st' _ hex⟩
  · intro s1 s2 st' c1 c2 h1 h2
    have hi1 := hleft s1 st' c1 h1
    have hi2 := hleft s2 st' c2 h2
    rw [hi1] at hi2
    injection hi2 with hpair
    exact (Prod.mk.inj hpair).1
  · intro st'
    rcases execRev_isSome_of_noSelfAlias (invProg prog) hnoInv st' with ⟨st, hexInv⟩
    exact ⟨st, hright st st' _ hexInv⟩

/-! ## Clean Ancilla Uncomputation (`CleanAncilla` & Bennett's Theorem) -/

/-- **Clean Ancilla Specification (`CleanAncilla inputs outputs prog`):**
    Every scratch/ancilla register (`r ∉ inputs ∧ r ∉ outputs`) is strictly restored
    to its exact initial value upon completion of `prog`, closing the garbage-sweeping
    cheat where irreversible entropy is dumped into un-uncomputed scratch registers. -/
def CleanAncilla (inputs outputs : List RegId) (prog : List RevInstr) : Prop :=
  ∀ (st st' : RevState) (cost : RevCost),
    execRev prog st = some (st', cost) →
    ∀ r : RegId, r ∉ inputs → r ∉ outputs → st'.get r = st.get r

private theorem stepRev_preserves_unwritten {i : RevInstr} {st st' : RevState}
    (hstep : stepRev i st = some st') {r : RegId} (hr : r ∉ i.writtenRegs) :
    st'.get r = st.get r := by
  cases i with
  | rxor dst src =>
    unfold stepRev at hstep; unfold RevInstr.writtenRegs at hr
    by_cases h : dst = src
    · simp [h] at hstep
    · simp only [h, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
      have hne : r ≠ dst := fun heq => hr (heq ▸ List.Mem.head [])
      exact RevState.get_set_ne _ _ _ _ hne
  | rswap a b =>
    unfold stepRev at hstep; unfold RevInstr.writtenRegs at hr
    dsimp only at hstep; injection hstep with hs'; subst hs'
    have hna : r ≠ a := fun heq => hr (heq ▸ List.Mem.head _)
    have hnb : r ≠ b := fun heq => hr (List.Mem.tail a (heq ▸ List.Mem.head _))
    rw [RevState.get_set_ne _ _ _ _ hnb, RevState.get_set_ne _ _ _ _ hna]
  | radd dst src =>
    unfold stepRev at hstep; unfold RevInstr.writtenRegs at hr
    by_cases h : dst = src
    · simp [h] at hstep
    · simp only [h, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
      have hne : r ≠ dst := fun heq => hr (heq ▸ List.Mem.head [])
      exact RevState.get_set_ne _ _ _ _ hne
  | rsub dst src =>
    unfold stepRev at hstep; unfold RevInstr.writtenRegs at hr
    by_cases h : dst = src
    · simp [h] at hstep
    · simp only [h, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
      have hne : r ≠ dst := fun heq => hr (heq ▸ List.Mem.head [])
      exact RevState.get_set_ne _ _ _ _ hne
  | cnot ctrl target =>
    unfold stepRev at hstep; unfold RevInstr.writtenRegs at hr
    by_cases h : ctrl = target
    · simp [h] at hstep
    · simp only [h, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
      have hne : r ≠ target := fun heq => hr (heq ▸ List.Mem.head [])
      exact RevState.get_set_ne _ _ _ _ hne
  | toffoli c1 c2 t =>
    unfold stepRev at hstep; unfold RevInstr.writtenRegs at hr
    by_cases h : c1 = c2 ∨ t = c1 ∨ t = c2
    · simp [h] at hstep
    · simp only [h, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
      have hne : r ≠ t := fun heq => hr (heq ▸ List.Mem.head [])
      exact RevState.get_set_ne _ _ _ _ hne
  | fredkin ctrl t1 t2 =>
    unfold stepRev at hstep; unfold RevInstr.writtenRegs at hr
    by_cases h : ctrl = t1 ∨ ctrl = t2 ∨ t1 = t2
    · simp [h] at hstep
    · simp only [h, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
      have hn1 : r ≠ t1 := fun heq => hr (heq ▸ List.Mem.head _)
      have hn2 : r ≠ t2 := fun heq => hr (List.Mem.tail t1 (heq ▸ List.Mem.head _))
      rw [RevState.get_set_ne _ _ _ _ hn2, RevState.get_set_ne _ _ _ _ hn1]
  | overwrite dst val =>
    unfold stepRev at hstep; unfold RevInstr.writtenRegs at hr
    injection hstep with hs'; subst hs'
    have hne : r ≠ dst := fun heq => hr (heq ▸ List.Mem.head [])
    exact RevState.get_set_ne _ _ _ _ hne

private theorem execRev_preserves_unwritten {prog : List RevInstr} {st st' : RevState}
    {cost : RevCost} (hexec : execRev prog st = some (st', cost))
    {r : RegId} (hr : ∀ i ∈ prog, r ∉ i.writtenRegs) :
    st'.get r = st.get r := by
  induction prog generalizing st st' cost with
  | nil =>
    unfold execRev at hexec; injection hexec with hp; injection hp with hs _; subst hs; rfl
  | cons i rest ih =>
    unfold execRev at hexec
    cases hs : stepRev i st with
    | none => rw [hs] at hexec; cases hexec
    | some st1 =>
      rw [hs] at hexec; dsimp only at hexec
      cases hrest : execRev rest st1 with
      | none => rw [hrest] at hexec; cases hexec
      | some p =>
        rcases p with ⟨stF, cR⟩
        rw [hrest] at hexec; dsimp only at hexec
        injection hexec with hp; injection hp with hstF _; subst hstF
        have h1 := stepRev_preserves_unwritten hs (hr i (List.Mem.head rest))
        have h2 := ih hrest (fun j hj => hr j (List.Mem.tail i hj))
        exact h2.trans h1

private theorem stepRev_agree_outside {i : RevInstr} {P : RegId → Prop}
    {s1 s2 s1' s2' : RevState}
    (htouch : ∀ r ∈ i.touchedRegs, P r)
    (hagree : ∀ r, P r → s1.get r = s2.get r)
    (h1 : stepRev i s1 = some s1')
    (h2 : stepRev i s2 = some s2') :
    ∀ r, P r → s1'.get r = s2'.get r := by
  cases i with
  | rxor dst src =>
    unfold stepRev at h1 h2; unfold RevInstr.touchedRegs at htouch
    by_cases h : dst = src
    · simp [h] at h1
    · simp only [h, ↓reduceIte, Option.some.injEq] at h1 h2; subst h1; subst h2
      have hd := hagree dst (htouch dst (by simp))
      have hs := hagree src (htouch src (by simp))
      intro r hr
      by_cases hrd : r = dst
      · subst hrd; simp [RevState.get_set_same, hd, hs]
      · simp [RevState.get_set_ne _ _ _ _ hrd, hagree r hr]
  | rswap a b =>
    unfold stepRev at h1 h2; unfold RevInstr.touchedRegs at htouch
    dsimp only at h1 h2; injection h1 with hs1; injection h2 with hs2; subst hs1; subst hs2
    have ha := hagree a (htouch a (by simp))
    have hb := hagree b (htouch b (by simp))
    intro r hr
    by_cases hrb : r = b
    · subst hrb; simp [RevState.get_set_same, ha]
    · by_cases hra : r = a
      · subst hra; simp [RevState.get_set_ne _ _ _ _ hrb, RevState.get_set_same, hb]
      · simp [RevState.get_set_ne _ _ _ _ hrb, RevState.get_set_ne _ _ _ _ hra, hagree r hr]
  | radd dst src =>
    unfold stepRev at h1 h2; unfold RevInstr.touchedRegs at htouch
    by_cases h : dst = src
    · simp [h] at h1
    · simp only [h, ↓reduceIte, Option.some.injEq] at h1 h2; subst h1; subst h2
      have hd := hagree dst (htouch dst (by simp))
      have hs := hagree src (htouch src (by simp))
      intro r hr
      by_cases hrd : r = dst
      · subst hrd; simp [RevState.get_set_same, hd, hs]
      · simp [RevState.get_set_ne _ _ _ _ hrd, hagree r hr]
  | rsub dst src =>
    unfold stepRev at h1 h2; unfold RevInstr.touchedRegs at htouch
    by_cases h : dst = src
    · simp [h] at h1
    · simp only [h, ↓reduceIte, Option.some.injEq] at h1 h2; subst h1; subst h2
      have hd := hagree dst (htouch dst (by simp))
      have hs := hagree src (htouch src (by simp))
      intro r hr
      by_cases hrd : r = dst
      · subst hrd; simp [RevState.get_set_same, hd, hs]
      · simp [RevState.get_set_ne _ _ _ _ hrd, hagree r hr]
  | cnot ctrl target =>
    unfold stepRev at h1 h2; unfold RevInstr.touchedRegs at htouch
    by_cases h : ctrl = target
    · simp [h] at h1
    · simp only [h, ↓reduceIte, Option.some.injEq] at h1 h2; subst h1; subst h2
      have hc := hagree ctrl (htouch ctrl (by simp))
      have ht := hagree target (htouch target (by simp))
      intro r hr
      by_cases hrt : r = target
      · subst hrt; simp [RevState.get_set_same, hc, ht]
      · simp [RevState.get_set_ne _ _ _ _ hrt, hagree r hr]
  | toffoli c1 c2 t =>
    unfold stepRev at h1 h2; unfold RevInstr.touchedRegs at htouch
    by_cases h : c1 = c2 ∨ t = c1 ∨ t = c2
    · simp [h] at h1
    · simp only [h, ↓reduceIte, Option.some.injEq] at h1 h2; subst h1; subst h2
      have h1v := hagree c1 (htouch c1 (by simp))
      have h2v := hagree c2 (htouch c2 (by simp))
      have htv := hagree t (htouch t (by simp))
      intro r hr
      by_cases hrt : r = t
      · subst hrt; simp [RevState.get_set_same, h1v, h2v, htv]
      · simp [RevState.get_set_ne _ _ _ _ hrt, hagree r hr]
  | fredkin ctrl t1 t2 =>
    unfold stepRev at h1 h2; unfold RevInstr.touchedRegs at htouch
    by_cases h : ctrl = t1 ∨ ctrl = t2 ∨ t1 = t2
    · simp [h] at h1
    · simp only [h, ↓reduceIte, Option.some.injEq] at h1 h2; subst h1; subst h2
      have hcv := hagree ctrl (htouch ctrl (by simp))
      have h1v := hagree t1 (htouch t1 (by simp))
      have h2v := hagree t2 (htouch t2 (by simp))
      intro r hr
      by_cases hr2 : r = t2
      · subst hr2; simp [RevState.get_set_same, hcv, h1v, h2v]
      · by_cases hr1 : r = t1
        · subst hr1; simp [RevState.get_set_ne _ _ _ _ hr2, RevState.get_set_same, hcv, h1v, h2v]
        · simp [RevState.get_set_ne _ _ _ _ hr2, RevState.get_set_ne _ _ _ _ hr1, hagree r hr]
  | overwrite dst val =>
    unfold stepRev at h1 h2
    injection h1 with hs1; injection h2 with hs2; subst hs1; subst hs2
    intro r hr
    by_cases hrd : r = dst
    · subst hrd; simp [RevState.get_set_same]
    · simp [RevState.get_set_ne _ _ _ _ hrd, hagree r hr]

private theorem execRev_agree_outside {prog : List RevInstr} {P : RegId → Prop}
    {s1 s2 s1' s2' : RevState} {c1 c2 : RevCost}
    (htouch : ∀ i ∈ prog, ∀ r ∈ i.touchedRegs, P r)
    (hagree : ∀ r, P r → s1.get r = s2.get r)
    (h1 : execRev prog s1 = some (s1', c1))
    (h2 : execRev prog s2 = some (s2', c2)) :
    ∀ r, P r → s1'.get r = s2'.get r := by
  induction prog generalizing s1 s2 s1' s2' c1 c2 with
  | nil =>
    unfold execRev at h1 h2
    injection h1 with hp1; injection hp1 with hs1 _
    injection h2 with hp2; injection hp2 with hs2 _
    subst hs1; subst hs2; exact hagree
  | cons i rest ih =>
    unfold execRev at h1 h2
    cases hs1 : stepRev i s1 with
    | none => rw [hs1] at h1; cases h1
    | some m1 =>
      rw [hs1] at h1; dsimp only at h1
      cases hr1 : execRev rest m1 with
      | none => rw [hr1] at h1; cases h1
      | some p1 =>
        rcases p1 with ⟨f1, rc1⟩
        rw [hr1] at h1; dsimp only at h1; injection h1 with hp1; injection hp1 with hf1 _; subst hf1
        cases hs2 : stepRev i s2 with
        | none => rw [hs2] at h2; cases h2
        | some m2 =>
          rw [hs2] at h2; dsimp only at h2
          cases hr2 : execRev rest m2 with
          | none => rw [hr2] at h2; cases h2
          | some p2 =>
            rcases p2 with ⟨f2, rc2⟩
            rw [hr2] at h2; dsimp only at h2; injection h2 with hp2; injection hp2 with hf2 _; subst hf2
            have hmid := stepRev_agree_outside (htouch i (List.Mem.head rest)) hagree hs1 hs2
            exact ih (fun j hj => htouch j (List.Mem.tail i hj)) hmid hr1 hr2

/-- **Bennett Clean-Ancilla Uncomputation Theorem (`bennett_clean_ancilla`):**
    For any zero-erasure `compute` phase disjoint from `outputs` (`∀ i ∈ compute, ∀ r ∈ i.touchedRegs, r ∉ outputs`)
    and any `copyOut` phase that writes exclusively to `outputs`, the compute–copy–uncompute
    composite program `compute ++ copyOut ++ invProg compute` satisfies `CleanAncilla inputs outputs`
    (restoring ALL non-output registers — both inputs and scratch ancillae — to their exact
    initial values!). -/
theorem bennett_clean_ancilla (inputs outputs : List RegId)
    (compute copyOut : List RevInstr)
    (hzeroComp : (progRevCost compute).erasedBits = 0)
    (hcompDisj : ∀ i ∈ compute, ∀ r ∈ i.touchedRegs, r ∉ outputs)
    (hcopyWrites : ∀ i ∈ copyOut, ∀ r ∈ i.writtenRegs, r ∈ outputs) :
    CleanAncilla inputs outputs (compute ++ copyOut ++ invProg compute) := by
  intro st stFinal cost hexec r _ hrOut
  rw [List.append_assoc, execRev_append] at hexec
  cases hc : execRev compute st with
  | none => rw [hc] at hexec; cases hexec
  | some p1 =>
    rcases p1 with ⟨st1, c1⟩
    rw [hc] at hexec; dsimp only at hexec
    rw [execRev_append] at hexec
    cases hcp : execRev copyOut st1 with
    | none => rw [hcp] at hexec; cases hexec
    | some p2 =>
      rcases p2 with ⟨st2, c2⟩
      rw [hcp] at hexec; dsimp only at hexec
      cases hu : execRev (invProg compute) st2 with
      | none => rw [hu] at hexec; cases hexec
      | some p3 =>
        rcases p3 with ⟨st3, c3⟩
        rw [hu] at hexec; dsimp only at hexec
        injection hexec with hpair
        injection hpair with hstEq _
        subst hstEq
        have hagree12 : ∀ q, q ∉ outputs → st2.get q = st1.get q := by
          intro q hq
          exact execRev_preserves_unwritten hcp (fun i hi hmem => hq (hcopyWrites i hi q hmem))
        have hinvDisj : ∀ i ∈ invProg compute, ∀ q ∈ i.touchedRegs, q ∉ outputs := by
          intro i hi q hq
          unfold invProg at hi
          rw [List.mem_reverse, List.mem_map] at hi
          rcases hi with ⟨j, hj, rfl⟩
          rw [touchedRegs_invInstr] at hq
          exact hcompDisj j hj q hq
        have hinv1 := execRev_invProg_left hzeroComp hc
        exact execRev_agree_outside hinvDisj hagree12 hu hinv1 r hrOut

/-- Anti-cheat witness: a garbage-sweeping program that computes `r0 &&& r1` into scratch
    ancilla `r2` and copies it to output `r3` WITHOUT uncomputing `r2` has `erasedBits = 0`,
    yet strictly FAILS `CleanAncilla [0, 1] [3]`! -/
theorem dirty_ancilla_fails_clean_ancilla :
    let dirtyProg : List RevInstr := [.toffoli 0 1 2, .rxor 3 2]
    (progRevCost dirtyProg).erasedBits = 0 ∧
    ¬ CleanAncilla [0, 1] [3] dirtyProg := by
  refine ⟨rfl, ?_⟩
  intro hclean
  let st0 : RevState := { regs := fun r => if r = 0 ∨ r = 1 then 1#64 else 0#64 }
  let st1 : RevState := st0.set 2 (st0.get 2 ^^^ (st0.get 0 &&& st0.get 1))
  let st2 : RevState := st1.set 3 (st1.get 3 ^^^ st1.get 2)
  have hs1 : stepRev (.toffoli 0 1 2) st0 = some st1 := by
    unfold stepRev; simp [st1]
  have hs2 : stepRev (.rxor 3 2) st1 = some st2 := by
    unfold stepRev; simp [st2]
  have hrun : execRev [.toffoli 0 1 2, .rxor 3 2] st0 =
      some (st2, instrRevCost (.toffoli 0 1 2) + (instrRevCost (.rxor 3 2) + RevCost.zero)) := by
    simp only [execRev, hs1, hs2]
  have hrest := hclean st0 st2 _ hrun 2 (by decide) (by decide)
  simp [st2, st1, st0, RevState.get, RevState.set] at hrest

/-- Concrete verified Bennett clean-ancilla AND gate: uncomputing scratch ancilla `r2`
    satisfies BOTH `erasedBits = 0` AND `CleanAncilla [0, 1] [3]`! -/
theorem clean_ancilla_toffoli_and_proved :
    let cleanProg : List RevInstr := [.toffoli 0 1 2] ++ [.rxor 3 2] ++ invProg [.toffoli 0 1 2]
    (progRevCost cleanProg).erasedBits = 0 ∧
    CleanAncilla [0, 1] [3] cleanProg := by
  refine ⟨rfl, ?_⟩
  apply bennett_clean_ancilla [0, 1] [3] [.toffoli 0 1 2] [.rxor 3 2] rfl
  · intro i hi r hr
    simp only [List.mem_singleton] at hi; subst hi
    simp only [RevInstr.touchedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide
  · intro i hi r hr
    simp only [List.mem_singleton] at hi; subst hi
    simp only [RevInstr.writtenRegs, List.mem_singleton] at hr
    subst hr; decide

/-! ## Landauer Irreversibility Enforcement (Anti-Cheat Proofs) -/

/-- **Irreversible Overwrite Erasure Theorem (Blocking Landauer Cheats):**
    Any program containing an `overwrite` instruction incurs at least 64 erased bits
    (`erasedBits ≥ 64 > 0`) on every successful execution (and statically in `progRevCost`),
    making it impossible to smuggle irreversible resets under an `erasedBits = 0` budget. -/
theorem irreversible_overwrite_erases_bits (prog : List RevInstr)
    (dst : RegId) (val : U64) (hmem : RevInstr.overwrite dst val ∈ prog)
    {st st' : RevState} {cost : RevCost}
    (hexec : execRev prog st = some (st', cost)) :
    64 ≤ cost.erasedBits ∧ 0 < cost.erasedBits := by
  rw [execRev_cost hexec]
  clear hexec st st' cost
  suffices h64 : 64 ≤ (progRevCost prog).erasedBits by
    exact ⟨h64, by omega⟩
  induction prog with
  | nil => cases hmem
  | cons i rest ih =>
    simp only [progRevCost, RevCost.add_erasedBits]
    cases hmem with
    | head =>
      simp [instrRevCost]
    | tail _ hrest =>
      have := ih hrest
      omega

/-- Exact characterization: a program has `erasedBits = 0` if and only if it contains no `overwrite`. -/
theorem prog_erasedBits_eq_zero_iff_no_overwrite (prog : List RevInstr) :
    (progRevCost prog).erasedBits = 0 ↔ ∀ dst val, RevInstr.overwrite dst val ∉ prog := by
  induction prog with
  | nil =>
    simp [progRevCost, RevCost.zero]
  | cons i rest ih =>
    simp only [progRevCost, RevCost.add_erasedBits]
    constructor
    · intro h0 dst val hmem
      cases hmem with
      | head =>
        simp [instrRevCost] at h0
      | tail _ hrest =>
        have hrest0 : (progRevCost rest).erasedBits = 0 := by omega
        exact (ih.mp hrest0) dst val hrest
    · intro hno
      have hi0 : (instrRevCost i).erasedBits = 0 := by
        cases i with
        | overwrite d v => exact absurd (List.Mem.head rest) (hno d v)
        | _ => rfl
      have hrest0 : (progRevCost rest).erasedBits = 0 := by
        apply ih.mpr
        intro d v hmem
        exact hno d v (List.Mem.tail i hmem)
      omega

/-- Witness of physical information loss: `overwrite` is strictly non-injective (two distinct
    pre-states collapse to the exact same post-state). -/
theorem overwrite_not_injective (dst : RegId) (val : U64) :
    ¬ Function.Injective (stepRev (.overwrite dst val)) := by
  intro hinj
  let s0 : RevState := { regs := fun _ => 0#64 }
  let s1 : RevState := s0.set dst 1#64
  have hsame : stepRev (.overwrite dst val) s0 = stepRev (.overwrite dst val) s1 := by
    apply congrArg some
    apply RevState.ext; intro r
    by_cases hr : r = dst
    · subst hr; simp [RevState.get_set_same]
    · simp [RevState.get_set_ne _ _ _ _ hr, s1]
  have heq : s0 = s1 := hinj hsame
  have hget : s0.get dst = s1.get dst := congrArg (fun s => s.get dst) heq
  simp [s0, s1, RevState.get, RevState.set] at hget

/-! ## Turing-Complete Structured Reversible Control Flow (Janus Conditionals & Reversible Loops) -/

/-- Pure reversible register test predicate evaluated without consuming or erasing state. -/
inductive RevPred where
  | eqZero (r : RegId)
  | neZero (r : RegId)
  | eqReg  (r1 r2 : RegId)
  | ltReg  (r1 r2 : RegId)
  deriving DecidableEq, BEq, Repr

/-- Evaluate a reversible control predicate on `st`. -/
def evalRevPred (p : RevPred) (st : RevState) : Bool :=
  match p with
  | .eqZero r     => st.get r == 0#64
  | .neZero r     => st.get r != 0#64
  | .eqReg r1 r2  => st.get r1 == st.get r2
  | .ltReg r1 r2  => BitVec.ult (st.get r1) (st.get r2)

/-- Structured Turing-complete reversible instruction set (Janus-style reversible
    conditionals `rif` and reversible loops `rloop`, plus immediate reversible arithmetic
    `raddImm`/`rsubImm` and all basic `RevInstr` primitives). -/
inductive RevCtrlInstr where
  | basic   (i : RevInstr)
  | raddImm (dst : RegId) (imm : U64)
  | rsubImm (dst : RegId) (imm : U64)
  | rif     (entryTest : RevPred) (thenProg elseProg : List RevCtrlInstr) (exitAssert : RevPred)
  | rloop   (entryTest : RevPred) (body : List RevCtrlInstr) (exitTest : RevPred)
  deriving BEq, Repr

mutual
  /-- Exact syntactic inverse of a structured reversible control instruction:
      - `raddImm ↔ rsubImm`,
      - `rif entryTest P Q exitAssert` inverts to `rif exitAssert (inv P) (inv Q) entryTest`,
      - `rloop entryTest B exitTest` inverts to `rloop exitTest (inv B) entryTest`! -/
  def invCtrlInstr : RevCtrlInstr → RevCtrlInstr
    | .basic i              => .basic (invInstr i)
    | .raddImm dst imm      => .rsubImm dst imm
    | .rsubImm dst imm      => .raddImm dst imm
    | .rif eT tP eP xA      => .rif xA (invCtrlProg tP) (invCtrlProg eP) eT
    | .rloop eT body xT     => .rloop xT (invCtrlProg body) eT

  /-- Exact syntactic inverse of a structured reversible program (reverse order, invert each op). -/
  def invCtrlProg : List RevCtrlInstr → List RevCtrlInstr
    | []      => []
    | i :: is => invCtrlProg is ++ [invCtrlInstr i]
end

mutual
  /-- Predicate stating a structured reversible instruction contains ZERO irreversible `overwrite` ops. -/
  def ctrlInstrZeroErased : RevCtrlInstr → Prop
    | .basic i         => (instrRevCost i).erasedBits = 0
    | .raddImm _ _     => True
    | .rsubImm _ _     => True
    | .rif _ tP eP _   => ctrlProgZeroErased tP ∧ ctrlProgZeroErased eP
    | .rloop _ body _  => ctrlProgZeroErased body

  /-- Predicate stating a structured reversible program contains ZERO irreversible `overwrite` ops. -/
  def ctrlProgZeroErased : List RevCtrlInstr → Prop
    | []      => True
    | i :: is => ctrlInstrZeroErased i ∧ ctrlProgZeroErased is
end

private theorem invCtrlProg_append (p1 p2 : List RevCtrlInstr) :
    invCtrlProg (p1 ++ p2) = invCtrlProg p2 ++ invCtrlProg p1 := by
  induction p1 with
  | nil => simp [invCtrlProg]
  | cons i rest ih =>
    simp only [List.cons_append, invCtrlProg, ih, List.append_assoc]

private theorem ctrlProgZeroErased_append {p1 p2 : List RevCtrlInstr}
    (h1 : ctrlProgZeroErased p1) (h2 : ctrlProgZeroErased p2) :
    ctrlProgZeroErased (p1 ++ p2) := by
  induction p1 with
  | nil => exact h2
  | cons i rest ih => exact ⟨h1.1, ih h1.2⟩

mutual
  theorem invCtrlInstr_involutive : ∀ i : RevCtrlInstr, invCtrlInstr (invCtrlInstr i) = i
    | .basic b => by
      unfold invCtrlInstr
      cases b <;> rfl
    | .raddImm _ _ => rfl
    | .rsubImm _ _ => rfl
    | .rif eT tP eP xA => by
      simp only [invCtrlInstr, invCtrlProg_involutive tP, invCtrlProg_involutive eP]
    | .rloop eT body xT => by
      simp only [invCtrlInstr, invCtrlProg_involutive body]

  theorem invCtrlProg_involutive : ∀ p : List RevCtrlInstr, invCtrlProg (invCtrlProg p) = p
    | [] => rfl
    | i :: is => by
      simp only [invCtrlProg, invCtrlProg_append, invCtrlProg_involutive is, invCtrlInstr_involutive i]
      rfl
end

mutual
  theorem ctrlInstrZeroErased_inv :
      ∀ i : RevCtrlInstr, ctrlInstrZeroErased i → ctrlInstrZeroErased (invCtrlInstr i)
    | .basic b, h0 => by
      unfold ctrlInstrZeroErased at h0
      unfold invCtrlInstr ctrlInstrZeroErased
      cases b <;> simp [invInstr, instrRevCost] at h0 ⊢
    | .raddImm _ _, _ => trivial
    | .rsubImm _ _, _ => trivial
    | .rif _ tP eP _, ⟨ht, he⟩ =>
      ⟨ctrlProgZeroErased_inv tP ht, ctrlProgZeroErased_inv eP he⟩
    | .rloop _ body _, hb =>
      ctrlProgZeroErased_inv body hb

  theorem ctrlProgZeroErased_inv :
      ∀ p : List RevCtrlInstr, ctrlProgZeroErased p → ctrlProgZeroErased (invCtrlProg p)
    | [], _ => trivial
    | i :: is, ⟨hi, his⟩ =>
      ctrlProgZeroErased_append (ctrlProgZeroErased_inv is his)
        ⟨ctrlInstrZeroErased_inv i hi, trivial⟩
end

mutual
  /-- Exact big-step operational semantics for Turing-complete structured reversible
      control flow (`basic`, `raddImm`, `rsubImm`, Janus `rif`, Janus `rloop`). -/
  inductive ExecRevCtrlInstr : RevCtrlInstr → RevState → RevState → RevCost → Prop where
    | basic {i : RevInstr} {s s' : RevState} :
        stepRev i s = some s' →
        ExecRevCtrlInstr (.basic i) s s' (instrRevCost i)
    | raddImm (dst : RegId) (imm : U64) (s : RevState) :
        ExecRevCtrlInstr (.raddImm dst imm) s (s.set dst (s.get dst + imm))
          { steps := 1, erasedBits := 0 }
    | rsubImm (dst : RegId) (imm : U64) (s : RevState) :
        ExecRevCtrlInstr (.rsubImm dst imm) s (s.set dst (s.get dst - imm))
          { steps := 1, erasedBits := 0 }
    | rifTrue {eT xA : RevPred} {tP eP : List RevCtrlInstr} {s s' : RevState} {c : RevCost} :
        evalRevPred eT s = true →
        ExecRevCtrlProg tP s s' c →
        evalRevPred xA s' = true →
        ExecRevCtrlInstr (.rif eT tP eP xA) s s' ({ steps := 1, erasedBits := 0 } + c)
    | rifFalse {eT xA : RevPred} {tP eP : List RevCtrlInstr} {s s' : RevState} {c : RevCost} :
        evalRevPred eT s = false →
        ExecRevCtrlProg eP s s' c →
        evalRevPred xA s' = false →
        ExecRevCtrlInstr (.rif eT tP eP xA) s s' ({ steps := 1, erasedBits := 0 } + c)
    | rloop {eT xT : RevPred} {body : List RevCtrlInstr} {s s' : RevState} {c : RevCost} :
        evalRevPred eT s = true →
        ExecRevLoop eT body xT s s' c →
        ExecRevCtrlInstr (.rloop eT body xT) s s' c

  /-- Janus reversible loop body iteration: runs `body` at least once, asserts `eT = false`
      on every non-initial iteration (`xT = false`), and exits iff `xT = true`. -/
  inductive ExecRevLoop :
      RevPred → List RevCtrlInstr → RevPred → RevState → RevState → RevCost → Prop where
    | stop {eT xT : RevPred} {body : List RevCtrlInstr} {s s' : RevState} {c : RevCost} :
        ExecRevCtrlProg body s s' c →
        evalRevPred xT s' = true →
        ExecRevLoop eT body xT s s' ({ steps := 1, erasedBits := 0 } + c)
    | again {eT xT : RevPred} {body : List RevCtrlInstr} {s sMid s' : RevState} {c1 c2 : RevCost} :
        ExecRevCtrlProg body s sMid c1 →
        evalRevPred xT sMid = false →
        evalRevPred eT sMid = false →
        ExecRevLoop eT body xT sMid s' c2 →
        ExecRevLoop eT body xT s s' (({ steps := 1, erasedBits := 0 } + c1) + c2)

  /-- Sequential big-step execution of a structured reversible program. -/
  inductive ExecRevCtrlProg : List RevCtrlInstr → RevState → RevState → RevCost → Prop where
    | nil (s : RevState) : ExecRevCtrlProg [] s s RevCost.zero
    | cons {i : RevCtrlInstr} {is : List RevCtrlInstr} {s s1 s2 : RevState} {c1 c2 : RevCost} :
        ExecRevCtrlInstr i s s1 c1 →
        ExecRevCtrlProg is s1 s2 c2 →
        ExecRevCtrlProg (i :: is) s s2 (c1 + c2)
end

private theorem execRevCtrlProg_append {p1 p2 : List RevCtrlInstr} {s s1 s2 : RevState}
    {c1 c2 : RevCost} :
    ExecRevCtrlProg p1 s s1 c1 → ExecRevCtrlProg p2 s1 s2 c2 →
    ExecRevCtrlProg (p1 ++ p2) s s2 (c1 + c2)
  | .nil _, h2 => by
    rw [List.nil_append, RevCost.zero_add]; exact h2
  | .cons hi hrest, h2 => by
    rw [List.cons_append, RevCost.add_assoc]
    exact ExecRevCtrlProg.cons hi (execRevCtrlProg_append hrest h2)

private theorem execRevCtrlProg_single {i : RevCtrlInstr} {s s' : RevState} {c : RevCost}
    (hi : ExecRevCtrlInstr i s s' c) : ExecRevCtrlProg [i] s s' c := by
  have h := ExecRevCtrlProg.cons hi (ExecRevCtrlProg.nil s')
  rwa [RevCost.add_zero] at h

mutual
  private theorem execRevCtrlInstr_invert {i : RevCtrlInstr} {s s' : RevState} {c : RevCost} :
      ExecRevCtrlInstr i s s' c → ctrlInstrZeroErased i →
      ExecRevCtrlInstr (invCtrlInstr i) s' s c ∧ c.erasedBits = 0
    | .basic (i := bi) hstep, h0 => by
      unfold ctrlInstrZeroErased at h0
      have hinv := stepRev_inv_left h0 hstep
      refine ⟨?_, h0⟩
      unfold invCtrlInstr
      rw [← instrRevCost_invInstr bi]
      exact ExecRevCtrlInstr.basic hinv
    | .raddImm dst imm st, _ => by
      refine ⟨?_, rfl⟩
      have hback : (st.set dst (st.get dst + imm)).set dst
          ((st.set dst (st.get dst + imm)).get dst - imm) = st := by
        apply RevState.ext; intro r
        by_cases hr : r = dst
        · subst hr; simp [RevState.get_set_same, u64_add_sub_cancel]
        · simp [RevState.get_set_ne _ _ _ _ hr]
      have hst := ExecRevCtrlInstr.rsubImm dst imm (st.set dst (st.get dst + imm))
      rwa [hback] at hst
    | .rsubImm dst imm st, _ => by
      refine ⟨?_, rfl⟩
      have hback : (st.set dst (st.get dst - imm)).set dst
          ((st.set dst (st.get dst - imm)).get dst + imm) = st := by
        apply RevState.ext; intro r
        by_cases hr : r = dst
        · subst hr; simp [RevState.get_set_same, u64_sub_add_cancel]
        · simp [RevState.get_set_ne _ _ _ _ hr]
      have hst := ExecRevCtrlInstr.raddImm dst imm (st.set dst (st.get dst - imm))
      rwa [hback] at hst
    | .rifTrue heT hp hxA, ⟨ht, _⟩ => by
      have ⟨hpi, hce⟩ := execRevCtrlProg_invert hp ht
      exact ⟨ExecRevCtrlInstr.rifTrue hxA hpi heT, by simp [RevCost.add_erasedBits, hce]⟩
    | .rifFalse heT hp hxA, ⟨_, he⟩ => by
      have ⟨hpi, hce⟩ := execRevCtrlProg_invert hp he
      exact ⟨ExecRevCtrlInstr.rifFalse hxA hpi heT, by simp [RevCost.add_erasedBits, hce]⟩
    | .rloop heT hloop, hbody => by
      have ⟨hinvL, hx2, hce⟩ := (execRevLoop_invert hloop hbody).1 heT
      exact ⟨ExecRevCtrlInstr.rloop hx2 hinvL, hce⟩

  private theorem execRevLoop_invert {eT xT : RevPred} {body : List RevCtrlInstr}
      {s s' : RevState} {c : RevCost} :
      ExecRevLoop eT body xT s s' c → ctrlProgZeroErased body →
      (evalRevPred eT s = true →
        ExecRevLoop xT (invCtrlProg body) eT s' s c ∧ evalRevPred xT s' = true ∧ c.erasedBits = 0) ∧
      (∀ {sFinal : RevState} {cTail : RevCost},
        evalRevPred eT s = false → evalRevPred xT s = false →
        ExecRevLoop xT (invCtrlProg body) eT s sFinal cTail →
        ExecRevLoop xT (invCtrlProg body) eT s' sFinal (c + cTail) ∧
        evalRevPred xT s' = true ∧ c.erasedBits = 0)
    | .stop (c := c1) hb hx2, hbody => by
      have ⟨hbi, hce⟩ := execRevCtrlProg_invert hb hbody
      have hce' : (({ steps := 1, erasedBits := 0 } : RevCost) + c1).erasedBits = 0 := by
        simp [RevCost.add_erasedBits, hce]
      exact ⟨fun he1 => ⟨ExecRevLoop.stop hbi he1, hx2, hce'⟩,
             fun he1 hx1 htail => ⟨ExecRevLoop.again hbi he1 hx1 htail, hx2, hce'⟩⟩
    | .again (c1 := c1) (c2 := c2) hb hxMid heMid hrest, hbody => by
      have ⟨hbi, hce1⟩ := execRevCtrlProg_invert hb hbody
      have ihR := execRevLoop_invert hrest hbody
      constructor
      · intro he1
        have ⟨hrev, hx2, hce2⟩ := ihR.2 heMid hxMid (ExecRevLoop.stop hbi he1)
        rw [RevCost.add_comm] at hrev
        exact ⟨hrev, hx2, by simp [RevCost.add_erasedBits, hce1, hce2]⟩
      · intro sFinal cTail he1 hx1 htail
        have ⟨hrev, hx2, hce2⟩ := ihR.2 heMid hxMid (ExecRevLoop.again hbi he1 hx1 htail)
        have hcostEq : c2 + (({ steps := 1, erasedBits := 0 } + c1) + cTail) =
                       (({ steps := 1, erasedBits := 0 } + c1) + c2) + cTail := by
          rw [← RevCost.add_assoc, RevCost.add_comm c2 ({ steps := 1, erasedBits := 0 } + c1)]
        rw [hcostEq] at hrev
        exact ⟨hrev, hx2, by simp [RevCost.add_erasedBits, hce1, hce2]⟩

  private theorem execRevCtrlProg_invert {p : List RevCtrlInstr} {s s' : RevState} {c : RevCost} :
      ExecRevCtrlProg p s s' c → ctrlProgZeroErased p →
      ExecRevCtrlProg (invCtrlProg p) s' s c ∧ c.erasedBits = 0
    | .nil st, _ => ⟨ExecRevCtrlProg.nil st, rfl⟩
    | .cons hi hrest, ⟨h0i, h0rest⟩ => by
      have ⟨hi', hce1⟩ := execRevCtrlInstr_invert hi h0i
      have ⟨hp', hce2⟩ := execRevCtrlProg_invert hrest h0rest
      have hcomb := execRevCtrlProg_append hp' (execRevCtrlProg_single hi')
      rw [RevCost.add_comm] at hcomb
      exact ⟨hcomb, by simp [RevCost.add_erasedBits, hce1, hce2]⟩
end

/-- **Global Two-Sided Bijectivity Theorem for Structured Reversible Conditionals & Loops (`revCtrl_zero_erased_invertible`):**
    For EVERY Turing-complete structured reversible program `p : List RevCtrlInstr` (containing
    arbitrary nested Janus `rif` conditionals and `rloop` loops, with zero `overwrite` ops):
    1. `ExecRevCtrlProg p s s' c ↔ ExecRevCtrlProg (invCtrlProg p) s' s c` (exact two-sided inverse!),
    2. Every execution pays **zero** Landauer erased bits (`c.erasedBits = 0`), and
    3. `invCtrlProg p` is itself zero-erasure (`ctrlProgZeroErased (invCtrlProg p)`). -/
theorem revCtrl_zero_erased_invertible {p : List RevCtrlInstr}
    (hzero : ctrlProgZeroErased p) :
    ctrlProgZeroErased (invCtrlProg p) ∧
    (∀ s s' c,
      (ExecRevCtrlProg p s s' c → ExecRevCtrlProg (invCtrlProg p) s' s c ∧ c.erasedBits = 0) ∧
      (ExecRevCtrlProg (invCtrlProg p) s' s c → ExecRevCtrlProg p s s' c ∧ c.erasedBits = 0)) := by
  have hinvZero := ctrlProgZeroErased_inv p hzero
  refine ⟨hinvZero, fun s s' c => ⟨fun hf => execRevCtrlProg_invert hf hzero, fun hb => ?_⟩⟩
  have ⟨hback, hce⟩ := execRevCtrlProg_invert hb hinvZero
  rw [invCtrlProg_involutive p] at hback
  exact ⟨hback, hce⟩

/-- Concrete Janus reversible countdown-and-accumulate loop computing `r1 += ∑_{k=1}^{N} k`:
    - Entry test: `r2 == 0` (companion iteration counter starts at 0)
    - Body: `r1 += r0; r0 -= 1; r2 += 1`
    - Exit test: `r0 == 0` (countdown completes!)
    Zero erased bits, exact bit-for-bit inverse via `invCtrlProg`! -/
def revCountdownLoopProg : List RevCtrlInstr :=
  [ .rloop (.eqZero 2)
      [ .basic (.radd 1 0)
      , .rsubImm 0 1#64
      , .raddImm 2 1#64 ]
      (.eqZero 0) ]

theorem revCountdownLoopProg_zero_erased : ctrlProgZeroErased revCountdownLoopProg := by
  unfold revCountdownLoopProg
  simp [ctrlProgZeroErased, ctrlInstrZeroErased, instrRevCost]

/-- **Concrete Turing-Complete Reversible Loop Witness (`reversible_countdown_loop_exact`):**
    Executing `revCountdownLoopProg` from `(r0 = 3, r1 = 0, r2 = 0)` produces `(r0 = 0, r1 = 6, r2 = 3)`
    with `erasedBits = 0`, AND executing `invCtrlProg revCountdownLoopProg` from `(0, 6, 3)`
    reconstructs the EXACT initial state `(3, 0, 0)` with `erasedBits = 0`! -/
theorem reversible_countdown_loop_exact :
    let s0 : RevState := { regs := fun r => if r = 0 then 3#64 else 0#64 }
    let sFinal : RevState := { regs := fun r =>
      if r = 0 then 0#64 else if r = 1 then 6#64 else if r = 2 then 3#64 else 0#64 }
    ∃ c : RevCost,
      c.erasedBits = 0 ∧
      ExecRevCtrlProg revCountdownLoopProg s0 sFinal c ∧
      ExecRevCtrlProg (invCtrlProg revCountdownLoopProg) sFinal s0 c := by
  let s0 : RevState := { regs := fun r => if r = 0 then 3#64 else 0#64 }
  let body : List RevCtrlInstr := [.basic (.radd 1 0), .rsubImm 0 1#64, .raddImm 2 1#64]
  have hbodyStep : ∀ (r0 r1 r2 : U64),
      let st : RevState := { regs := fun r =>
        if r = 0 then r0 else if r = 1 then r1 else if r = 2 then r2 else 0#64 }
      let st' : RevState := { regs := fun r =>
        if r = 0 then r0 - 1#64 else if r = 1 then r1 + r0 else if r = 2 then r2 + 1#64 else 0#64 }
      ExecRevCtrlProg body st st' { steps := 3, erasedBits := 0 } := by
    intro r0 r1 r2
    let st : RevState := { regs := fun r =>
      if r = 0 then r0 else if r = 1 then r1 else if r = 2 then r2 else 0#64 }
    let st1 := st.set 1 (st.get 1 + st.get 0)
    let st2 := st1.set 0 (st1.get 0 - 1#64)
    let st3 := st2.set 2 (st2.get 2 + 1#64)
    have hs1 : stepRev (.radd 1 0) st = some st1 := by unfold stepRev; simp [st1]
    have hst3Eq : st3 = { regs := fun r =>
      if r = 0 then r0 - 1#64 else if r = 1 then r1 + r0 else if r = 2 then r2 + 1#64 else 0#64 } := by
      apply RevState.ext; intro r
      by_cases h0 : r = 0
      · subst h0; simp [st3, st2, st1, st, RevState.get, RevState.set]
      · by_cases h1 : r = 1
        · subst h1; simp [st3, st2, st1, st, RevState.get, RevState.set]
        · by_cases h2 : r = 2
          · subst h2; simp [st3, st2, st1, st, RevState.get, RevState.set]
          · simp [st3, st2, st1, st, RevState.get, RevState.set, h0, h1, h2]
    have hprog : ExecRevCtrlProg body st st3
        (instrRevCost (.radd 1 0) + ({ steps := 1, erasedBits := 0 } +
          ({ steps := 1, erasedBits := 0 } + RevCost.zero))) :=
      ExecRevCtrlProg.cons (ExecRevCtrlInstr.basic hs1)
        (ExecRevCtrlProg.cons (ExecRevCtrlInstr.rsubImm 0 1#64 st1)
          (ExecRevCtrlProg.cons (ExecRevCtrlInstr.raddImm 2 1#64 st2)
            (ExecRevCtrlProg.nil st3)))
    rw [hst3Eq] at hprog
    exact hprog
  let sA : RevState := { regs := fun r =>
    if r = 0 then 3#64 else if r = 1 then 0#64 else if r = 2 then 0#64 else 0#64 }
  let sB : RevState := { regs := fun r =>
    if r = 0 then 2#64 else if r = 1 then 3#64 else if r = 2 then 1#64 else 0#64 }
  let sC : RevState := { regs := fun r =>
    if r = 0 then 1#64 else if r = 1 then 5#64 else if r = 2 then 2#64 else 0#64 }
  let sD : RevState := { regs := fun r =>
    if r = 0 then 0#64 else if r = 1 then 6#64 else if r = 2 then 3#64 else 0#64 }
  have hs0Eq : s0 = sA := by
    apply RevState.ext; intro r; by_cases h0 : r = 0 <;> by_cases h1 : r = 1 <;> by_cases h2 : r = 2 <;> simp [s0, sA, RevState.get, h0, h1, h2]
  have h1 : ExecRevCtrlProg body sA sB { steps := 3, erasedBits := 0 } := hbodyStep 3#64 0#64 0#64
  have h2 : ExecRevCtrlProg body sB sC { steps := 3, erasedBits := 0 } := hbodyStep 2#64 3#64 1#64
  have h3 : ExecRevCtrlProg body sC sD { steps := 3, erasedBits := 0 } := hbodyStep 1#64 5#64 2#64
  have hloop3 : ExecRevLoop (.eqZero 2) body (.eqZero 0) sC sD
      ({ steps := 1, erasedBits := 0 } + { steps := 3, erasedBits := 0 }) :=
    ExecRevLoop.stop h3 (by decide)
  have hloop2 : ExecRevLoop (.eqZero 2) body (.eqZero 0) sB sD _ :=
    ExecRevLoop.again h2 (by decide) (by decide) hloop3
  have hloop1 : ExecRevLoop (.eqZero 2) body (.eqZero 0) sA sD _ :=
    ExecRevLoop.again h1 (by decide) (by decide) hloop2
  have hinstr : ExecRevCtrlInstr (.rloop (.eqZero 2) body (.eqZero 0)) s0 sD
      { steps := 12, erasedBits := 0 } := by
    rw [hs0Eq]; exact ExecRevCtrlInstr.rloop (by decide) hloop1
  have hfwd := execRevCtrlProg_single hinstr
  have ⟨hrev, hce⟩ := (revCtrl_zero_erased_invertible revCountdownLoopProg_zero_erased).2 s0 sD _ |>.1 hfwd
  exact ⟨{ steps := 12, erasedBits := 0 }, hce, hfwd, hrev⟩

end WrelaTargets.Domains.Reversible
