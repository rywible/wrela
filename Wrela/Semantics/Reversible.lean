/-
  Wrela.Semantics.Reversible: Landauer `erased_bits` thermodynamic reversibility
  cost axis and bijective reversible instruction semantics over Wrela.Semantics.U64.
  Proves global bijectivity of all zero-erasure (`erasedBits = 0`) programs and
  strict positive erasure (`erasedBits ≥ 64 > 0`) for any program executing `overwrite`.
-/

import Wrela.Semantics

namespace Wrela.Semantics.Reversible

open Wrela.Semantics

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
      `cnot`, `toffoli`, `fredkin` (with alias-safe no-op guards preventing silent erasure).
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

/-- Deterministic single-step semantics of `RevInstr`.
    Self-aliasing operand configurations (`dst = src`, etc.) execute as identity no-ops so
    that every zero-erasure primitive is unconditionally bijective without information loss. -/
def stepRev (i : RevInstr) (st : RevState) : RevState :=
  match i with
  | .rxor dst src =>
    if dst = src then st
    else st.set dst (st.get dst ^^^ st.get src)
  | .rswap a b =>
    let va := st.get a
    let vb := st.get b
    (st.set a vb).set b va
  | .radd dst src =>
    if dst = src then st
    else st.set dst (st.get dst + st.get src)
  | .rsub dst src =>
    if dst = src then st
    else st.set dst (st.get dst - st.get src)
  | .cnot ctrl target =>
    if ctrl = target then st
    else st.set target (st.get target ^^^ (st.get ctrl &&& 1#64))
  | .toffoli c1 c2 target =>
    if target = c1 ∨ target = c2 then st
    else st.set target (st.get target ^^^ (st.get c1 &&& st.get c2))
  | .fredkin ctrl t1 t2 =>
    if ctrl = t1 ∨ ctrl = t2 ∨ t1 = t2 then st
    else
      let c := st.get ctrl
      let x := st.get t1
      let y := st.get t2
      let diff := (x ^^^ y) &&& c
      (st.set t1 (x ^^^ diff)).set t2 (y ^^^ diff)
  | .overwrite dst val =>
    st.set dst val

/-- Multi-step execution returning final state and accumulated `RevCost`. -/
def execRev : List RevInstr → RevState → RevState × RevCost
  | [],      st => (st, RevCost.zero)
  | i :: is, st =>
    let (stFinal, restCost) := execRev is (stepRev i st)
    (stFinal, instrRevCost i + restCost)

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

/-- Left-inverse property for every zero-erasure `RevInstr`. -/
theorem stepRev_inv_left (i : RevInstr) (hzero : (instrRevCost i).erasedBits = 0)
    (st : RevState) :
    stepRev (invInstr i) (stepRev i st) = st := by
  cases i with
  | rxor dst src =>
    unfold invInstr stepRev
    by_cases h : dst = src
    · simp [h]
    · simp only [h, ↓reduceIte]
      have hne : src ≠ dst := Ne.symm h
      apply RevState.ext; intro r
      by_cases hr : r = dst
      · subst hr
        simp [RevState.get_set_same, RevState.get_set_ne _ _ _ _ hne, u64_xor_cancel_right]
      · simp [RevState.get_set_ne _ _ _ _ hr]
  | rswap a b =>
    unfold invInstr stepRev
    dsimp only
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
    unfold invInstr stepRev
    by_cases h : dst = src
    · simp [h]
    · simp only [h, ↓reduceIte]
      have hne : src ≠ dst := Ne.symm h
      apply RevState.ext; intro r
      by_cases hr : r = dst
      · subst hr
        simp [RevState.get_set_same, RevState.get_set_ne _ _ _ _ hne, u64_add_sub_cancel]
      · simp [RevState.get_set_ne _ _ _ _ hr]
  | rsub dst src =>
    unfold invInstr stepRev
    by_cases h : dst = src
    · simp [h]
    · simp only [h, ↓reduceIte]
      have hne : src ≠ dst := Ne.symm h
      apply RevState.ext; intro r
      by_cases hr : r = dst
      · subst hr
        simp [RevState.get_set_same, RevState.get_set_ne _ _ _ _ hne, u64_sub_add_cancel]
      · simp [RevState.get_set_ne _ _ _ _ hr]
  | cnot ctrl target =>
    unfold invInstr stepRev
    by_cases h : ctrl = target
    · simp [h]
    · simp only [h, ↓reduceIte]
      apply RevState.ext; intro r
      by_cases hr : r = target
      · subst hr
        simp [RevState.get_set_same, RevState.get_set_ne _ _ _ _ h, u64_xor_cancel_right]
      · simp [RevState.get_set_ne _ _ _ _ hr]
  | toffoli c1 c2 target =>
    unfold invInstr stepRev
    by_cases h : target = c1 ∨ target = c2
    · simp [h]
    · simp only [h, ↓reduceIte]
      have hne1 : c1 ≠ target := fun heq => h (Or.inl heq.symm)
      have hne2 : c2 ≠ target := fun heq => h (Or.inr heq.symm)
      apply RevState.ext; intro r
      by_cases hr : r = target
      · subst hr
        simp [RevState.get_set_same, RevState.get_set_ne _ _ _ _ hne1,
          RevState.get_set_ne _ _ _ _ hne2, u64_xor_cancel_right]
      · simp [RevState.get_set_ne _ _ _ _ hr]
  | fredkin ctrl t1 t2 =>
    unfold invInstr stepRev
    by_cases h : ctrl = t1 ∨ ctrl = t2 ∨ t1 = t2
    · simp [h]
    · simp only [h, ↓reduceIte]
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
    with explicit two-sided inverse `invInstr i`. -/
theorem revInstr_bijective (i : RevInstr) (hzero : (instrRevCost i).erasedBits = 0) :
    (∀ st : RevState, stepRev (invInstr i) (stepRev i st) = st) ∧
    (∀ st : RevState, stepRev i (stepRev (invInstr i) st) = st) := by
  refine ⟨stepRev_inv_left i hzero, ?_⟩
  intro st
  have hzeroInv : (instrRevCost (invInstr i)).erasedBits = 0 := by
    rw [instrRevCost_invInstr]; exact hzero
  have h := stepRev_inv_left (invInstr i) hzeroInv st
  rw [invInstr_involutive] at h
  exact h

/-- Corollary: `stepRev i` is both injective and surjective whenever `erasedBits = 0`. -/
theorem revInstr_function_bijective (i : RevInstr) (hzero : (instrRevCost i).erasedBits = 0) :
    Function.Injective (stepRev i) ∧ Function.Surjective (stepRev i) := by
  have ⟨hleft, hright⟩ := revInstr_bijective i hzero
  refine ⟨?_, ?_⟩
  · intro s1 s2 heq
    have := congrArg (stepRev (invInstr i)) heq
    rw [hleft s1, hleft s2] at this
    exact this
  · intro st
    exact ⟨stepRev (invInstr i) st, hright st⟩

/-! ## Multi-Step Program Composition & Global Invertibility -/

theorem execRev_cost (prog : List RevInstr) (st : RevState) :
    (execRev prog st).2 = progRevCost prog := by
  induction prog generalizing st with
  | nil => rfl
  | cons i rest ih =>
    unfold execRev progRevCost
    dsimp only
    rw [ih (stepRev i st)]

theorem execRev_append (p1 p2 : List RevInstr) (st : RevState) :
    execRev (p1 ++ p2) st =
      let (s1, c1) := execRev p1 st
      let (s2, c2) := execRev p2 s1
      (s2, c1 + c2) := by
  induction p1 generalizing st with
  | nil =>
    simp [execRev]
  | cons i rest ih =>
    simp only [List.cons_append, execRev]
    rw [ih (stepRev i st)]
    dsimp only
    rw [RevCost.add_assoc]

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

private theorem execRev_invProg_left (prog : List RevInstr)
    (hzero : (progRevCost prog).erasedBits = 0) (st : RevState) :
    (execRev (invProg prog) (execRev prog st).1).1 = st := by
  induction prog generalizing st with
  | nil =>
    rfl
  | cons i rest ih =>
    simp only [progRevCost, RevCost.add_erasedBits] at hzero
    have hi0 : (instrRevCost i).erasedBits = 0 := by omega
    have hrest0 : (progRevCost rest).erasedBits = 0 := by omega
    have hinvCons : invProg (i :: rest) = invProg rest ++ [invInstr i] := by
      simp [invProg]
    rw [hinvCons, execRev_append]
    dsimp only
    have hrun : (execRev (i :: rest) st).1 = (execRev rest (stepRev i st)).1 := rfl
    rw [hrun, ih hrest0 (stepRev i st)]
    unfold execRev
    dsimp only
    exact (revInstr_bijective i hi0).1 st

/-- **Global Invertibility Theorem for Zero-Erasure Programs:**
    Any program whose total Landauer cost satisfies `erasedBits = 0` is globally
    invertible via `invProg prog`, with exact left and right inverse identities and
    zero information loss (`erasedBits = 0` for the inverse program as well). -/
theorem zero_erased_bits_program_invertible (prog : List RevInstr)
    (hzero : (progRevCost prog).erasedBits = 0) :
    (∀ st : RevState, (execRev (invProg prog) (execRev prog st).1).1 = st) ∧
    (∀ st : RevState, (execRev prog (execRev (invProg prog) st).1).1 = st) ∧
    (progRevCost (invProg prog)).erasedBits = 0 := by
  have hzeroInv : (progRevCost (invProg prog)).erasedBits = 0 := by
    rw [progRevCost_invProg]; exact hzero
  refine ⟨execRev_invProg_left prog hzero, ?_, hzeroInv⟩
  intro st
  have h := execRev_invProg_left (invProg prog) hzeroInv st
  rw [invProg_involutive] at h
  exact h

/-- Corollary: the state transformer `(execRev prog ·).1` of any zero-erasure program
    is globally injective and surjective (bijective). -/
theorem zero_erased_bits_execRev_bijective (prog : List RevInstr)
    (hzero : (progRevCost prog).erasedBits = 0) :
    Function.Injective (fun st => (execRev prog st).1) ∧
    Function.Surjective (fun st => (execRev prog st).1) := by
  have ⟨hleft, hright, _⟩ := zero_erased_bits_program_invertible prog hzero
  refine ⟨?_, ?_⟩
  · intro s1 s2 heq
    have := congrArg (fun s => (execRev (invProg prog) s).1) heq
    dsimp only at this
    rw [hleft s1, hleft s2] at this
    exact this
  · intro st
    exact ⟨(execRev (invProg prog) st).1, hright st⟩

/-! ## Landauer Irreversibility Enforcement (Anti-Cheat Proofs) -/

/-- **Irreversible Overwrite Erasure Theorem (Blocking Landauer Cheats):**
    Any program containing an `overwrite` instruction incurs at least 64 erased bits
    (`erasedBits ≥ 64 > 0`), making it impossible to smuggle irreversible resets under
    an `erasedBits = 0` reversibility budget. -/
theorem irreversible_overwrite_erases_bits (prog : List RevInstr)
    (dst : RegId) (val : U64) (hmem : RevInstr.overwrite dst val ∈ prog)
    (st : RevState) :
    64 ≤ (execRev prog st).2.erasedBits ∧ 0 < (execRev prog st).2.erasedBits := by
  rw [execRev_cost]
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
    apply RevState.ext; intro r
    unfold stepRev
    by_cases hr : r = dst
    · subst hr; simp [RevState.get_set_same]
    · simp [RevState.get_set_ne _ _ _ _ hr, s1]
  have heq : s0 = s1 := hinj hsame
  have hget : s0.get dst = s1.get dst := congrArg (fun s => s.get dst) heq
  simp [s0, s1, RevState.get, RevState.set] at hget

end Wrela.Semantics.Reversible
