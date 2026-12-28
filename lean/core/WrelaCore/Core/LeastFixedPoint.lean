/-
  WrelaCore.Core.LeastFixedPoint: Wave 1 (PX-12) positive finite least fixed points,
  syntactic positivity discipline, Knaster-Tarski / Kleene stabilization bounded by
  finite universe cardinality `|U|`, and derived cyclic-safe graph reachability &
  lexicographic shortest paths.

  Soundness discipline:
  - Zero `sorry`, zero custom axioms (strictly `{propext, Quot.sound, Classical.choice}`),
    zero `native_decide` / `bv_decide`, zero `unsafe` / `partial` / `implemented_by`,
    zero IEEE-754 floats.
  - Pure `WrelaCore` Tier 0A module: zero imports from `WrelaTargets` or `WrelaCI`.
  - No arbitrary fuel cutoffs: Kleene iteration is bounded mathematically by `|U|`.
-/
import WrelaCore.Core.BoundedValues

namespace WrelaCore.Core.LeastFixedPoint

open WrelaCore.Core.BoundedValues

/-! ============================================================================
    1. Finite Universe Carrier (`FinUniverse`)
    ============================================================================ -/

/-- Explicit finite universe carrier for finite relational fixed points. -/
structure FinUniverse (U : Type) where
  elems    : List U
  nodup    : elems.Nodup
  complete : ∀ u : U, u ∈ elems

namespace FinUniverse

/-- Exact finite cardinality `|U|`. -/
def card {U : Type} (u : FinUniverse U) : Nat := u.elems.length

/-- Canonical finite universe for `Fin n`. -/
def fin (n : Nat) : FinUniverse (Fin n) where
  elems    := List.finRange n
  nodup    := List.nodup_finRange n
  complete := fun i => List.mem_finRange i

private theorem nodup_map_of_inj {A B : Type} {f : A → B} (hinj : ∀ x y, f x = f y → x = y) :
    ∀ {xs : List A}, xs.Nodup → (xs.map f).Nodup
  | [], _ => List.nodup_nil
  | x :: rest, hnd => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_of_inj hinj hnd.2⟩
    intro hmem
    obtain ⟨y, hyMem, hyEq⟩ := List.mem_map.mp hmem
    exact hnd.1 ((hinj y x hyEq) ▸ hyMem)

private theorem nodup_flatMap_prod {A B : Type} (xs : List A) (ys : List B)
    (hx : xs.Nodup) (hy : ys.Nodup) :
    (xs.flatMap (fun a => ys.map (fun b => (a, b)))).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    rw [List.nodup_cons] at hx
    simp only [List.flatMap_cons]
    rw [List.nodup_append]
    refine ⟨?_, ih hx.2, ?_⟩
    · exact nodup_map_of_inj (fun _ _ h => (Prod.mk.inj h).2) hy
    · intro p hp1 p2 hp2 heq
      subst heq
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hp1
      obtain ⟨a', ha'Rest, hp2'⟩ := List.mem_flatMap.mp hp2
      obtain ⟨b', _, hpair⟩ := List.mem_map.mp hp2'
      have haEq : a = a' := (Prod.mk.inj hpair).1.symm
      rw [haEq] at hx
      exact hx.1 ha'Rest

/-- Cartesian product of two finite universes (`|A × B| = |A| * |B|`). -/
def prod {A B : Type} (uA : FinUniverse A) (uB : FinUniverse B) : FinUniverse (A × B) where
  elems := uA.elems.flatMap (fun a => uB.elems.map (fun b => (a, b)))
  nodup := nodup_flatMap_prod uA.elems uB.elems uA.nodup uB.nodup
  complete := fun ⟨a, b⟩ =>
    List.mem_flatMap.mpr ⟨a, uA.complete a, List.mem_map.mpr ⟨b, uB.complete b, rfl⟩⟩

end FinUniverse

/-! ============================================================================
    2. Monotone Operators & Syntactic Positivity Discipline (`RelFormula`)
    ============================================================================ -/

/-- Set inclusion over predicate sets `U → Prop`. -/
def SetSub {U : Type} (A B : U → Prop) : Prop :=
  ∀ u : U, A u → B u

/-- Monotonicity of a predicate transformer `F : (U → Prop) → (U → Prop)`. -/
def IsMonotone {U : Type} (F : (U → Prop) → (U → Prop)) : Prop :=
  ∀ A B : U → Prop, SetSub A B → SetSub (F A) (F B)

/-- Monotone relation-step operator over carrier `U`. -/
structure MonotoneOp (U : Type) where
  step : (U → Prop) → (U → Prop)
  mono : IsMonotone step

/-- Core relation-formula AST supporting:
    - Non-recursive base facts (`baseFact`) and base negations (`baseNeg`)
    - Recursive predicate calls (`recCall`)
    - Conjunction (`conj`), disjunction (`disj`), bounded finite existential (`existsFin`)
    - General negation (`notF`), which is strictly rejected by `isPositive` whenever its
      body mentions any recursive call! -/
inductive RelFormula (U : Type) where
  | baseFact  (pred : U → Prop)
  | baseNeg   (pred : U → Prop)
  | recCall   (proj : U → U)
  | conj      (f1 f2 : RelFormula U)
  | disj      (f1 f2 : RelFormula U)
  | existsFin (k : Nat) (body : Fin k → RelFormula U)
  | notF      (f : RelFormula U)

/-- Decidable check whether a formula mentions any recursive predicate call. -/
def hasRec {U : Type} : RelFormula U → Bool
  | .baseFact _       => false
  | .baseNeg _        => false
  | .recCall _        => true
  | .conj f1 f2       => hasRec f1 || hasRec f2
  | .disj f1 f2       => hasRec f1 || hasRec f2
  | .existsFin k body => (List.finRange k).any (fun w => hasRec (body w))
  | .notF f           => hasRec f

/-- Decidable syntactic positivity checker:
    permits recursion ONLY in strictly positive positions (`conj`, `disj`, `existsFin`),
    and strictly rejects recursion under `notF`! -/
def isPositive {U : Type} : RelFormula U → Bool
  | .baseFact _       => true
  | .baseNeg _        => true
  | .recCall _        => true
  | .conj f1 f2       => isPositive f1 && isPositive f2
  | .disj f1 f2       => isPositive f1 && isPositive f2
  | .existsFin k body => (List.finRange k).all (fun w => isPositive (body w))
  | .notF f           => !hasRec f

/-- Denotational semantics of a `RelFormula U` given current recursive relation `R : U → Prop`. -/
def evalRelFormula {U : Type} : RelFormula U → (U → Prop) → (U → Prop)
  | .baseFact pred, _    => pred
  | .baseNeg pred, _     => fun u => ¬ pred u
  | .recCall proj, R     => fun u => R (proj u)
  | .conj f1 f2, R       => fun u => evalRelFormula f1 R u ∧ evalRelFormula f2 R u
  | .disj f1 f2, R       => fun u => evalRelFormula f1 R u ∨ evalRelFormula f2 R u
  | .existsFin k body, R => fun u => ∃ w : Fin k, evalRelFormula (body w) R u
  | .notF f, R           => fun u => ¬ evalRelFormula f R u

/-- Recursion-free formulas are invariant under changing the recursive relation `R`. -/
theorem evalRelFormula_indep_of_not_hasRec {U : Type} :
    ∀ (f : RelFormula U), hasRec f = false →
      ∀ (R1 R2 : U → Prop) (u : U), evalRelFormula f R1 u ↔ evalRelFormula f R2 u
  | .baseFact _, _, _, _, _ => Iff.rfl
  | .baseNeg _, _, _, _, _ => Iff.rfl
  | .recCall _, h, _, _, _ => by cases h
  | .conj f1 f2, h, R1, R2, u => by
    simp only [hasRec, Bool.or_eq_false_iff] at h
    exact and_congr
      (evalRelFormula_indep_of_not_hasRec f1 h.1 R1 R2 u)
      (evalRelFormula_indep_of_not_hasRec f2 h.2 R1 R2 u)
  | .disj f1 f2, h, R1, R2, u => by
    simp only [hasRec, Bool.or_eq_false_iff] at h
    exact or_congr
      (evalRelFormula_indep_of_not_hasRec f1 h.1 R1 R2 u)
      (evalRelFormula_indep_of_not_hasRec f2 h.2 R1 R2 u)
  | .existsFin k body, h, R1, R2, u => by
    simp only [hasRec] at h
    have hall : ∀ w : Fin k, hasRec (body w) = false := by
      intro w
      cases hbw : hasRec (body w) with
      | false => rfl
      | true =>
        have hany : (List.finRange k).any (fun x => hasRec (body x)) = true :=
          List.any_eq_true.mpr ⟨w, List.mem_finRange w, hbw⟩
        rw [hany] at h
        cases h
    exact exists_congr fun w => evalRelFormula_indep_of_not_hasRec (body w) (hall w) R1 R2 u
  | .notF f, h, R1, R2, u =>
    not_congr (evalRelFormula_indep_of_not_hasRec f h R1 R2 u)

/-- Soundness of syntactic positivity: every syntactically positive `RelFormula` denotes
    a monotone predicate transformer! -/
theorem isPositive_implies_monotone {U : Type} :
    ∀ (f : RelFormula U), isPositive f = true → IsMonotone (evalRelFormula f)
  | .baseFact _, _, _, _, _, _, h => h
  | .baseNeg _, _, _, _, _, _, h => h
  | .recCall proj, _, _, _, hsub, u, h => hsub (proj u) h
  | .conj f1 f2, hpos, A, B, hsub, u, ⟨h1, h2⟩ => by
    simp only [isPositive, Bool.and_eq_true] at hpos
    exact ⟨isPositive_implies_monotone f1 hpos.1 A B hsub u h1,
           isPositive_implies_monotone f2 hpos.2 A B hsub u h2⟩
  | .disj f1 f2, hpos, A, B, hsub, u, h => by
    simp only [isPositive, Bool.and_eq_true] at hpos
    rcases h with h1 | h2
    · exact Or.inl (isPositive_implies_monotone f1 hpos.1 A B hsub u h1)
    · exact Or.inr (isPositive_implies_monotone f2 hpos.2 A B hsub u h2)
  | .existsFin k body, hpos, A, B, hsub, u, ⟨w, hw⟩ => by
    simp only [isPositive, List.all_eq_true] at hpos
    exact ⟨w, isPositive_implies_monotone (body w) (hpos w (List.mem_finRange w)) A B hsub u hw⟩
  | .notF f, hpos, A, B, _, u, h => by
    simp only [isPositive, Bool.not_eq_true'] at hpos
    intro hB
    exact h ((evalRelFormula_indep_of_not_hasRec f hpos A B u).mpr hB)

/-- Compile any syntactically positive `RelFormula` into a certified `MonotoneOp`. -/
def toMonotoneOp {U : Type} (f : RelFormula U) (hpos : isPositive f = true) : MonotoneOp U where
  step := evalRelFormula f
  mono := isPositive_implies_monotone f hpos

/-- Negative rejection theorem: direct recursive negation (`¬ R(proj u)`) ALWAYS fails
    `isPositive`! -/
theorem notF_recCall_not_positive {U : Type} (proj : U → U) :
    isPositive (.notF (.recCall proj)) = false := rfl

/-! ============================================================================
    3. Finite Kleene Least Fixed Point (`lfp`) Bounded by `|U|`
    ============================================================================ -/

/-- `k`-step Kleene iteration from `∅` (`fun _ => False`). -/
def lfpIter {U : Type} (F : (U → Prop) → (U → Prop)) : Nat → (U → Prop)
  | 0     => fun _ => False
  | k + 1 => F (lfpIter F k)

/-- Monotone single-step growth of Kleene iterates. -/
theorem lfpIter_mono_step {U : Type} (F : MonotoneOp U) :
    ∀ k : Nat, SetSub (lfpIter F.step k) (lfpIter F.step (k + 1))
  | 0 => fun _ h => False.elim h
  | k + 1 => F.mono _ _ (lfpIter_mono_step F k)

/-- Monotonicity of Kleene iterates across arbitrary iteration counts `j ≤ k`. -/
theorem lfpIter_mono {U : Type} (F : MonotoneOp U) {j k : Nat} (hjk : j ≤ k) :
    SetSub (lfpIter F.step j) (lfpIter F.step k) := by
  induction hjk with
  | refl => exact fun _ h => h
  | step _ ih => exact fun u hu => lfpIter_mono_step F _ u (ih u hu)

/-- Once Kleene iteration stabilizes at step `k` (`F^{k+1}(∅) ⊆ F^k(∅)`), every subsequent
    iterate remains contained in `F^k(∅)`. -/
theorem lfpIter_fixed_of_le {U : Type} (F : MonotoneOp U) {k : Nat}
    (hfix : SetSub (lfpIter F.step (k + 1)) (lfpIter F.step k)) :
    ∀ m, k ≤ m → SetSub (lfpIter F.step m) (lfpIter F.step k) := by
  intro m hkm
  induction hkm with
  | refl => exact fun _ h => h
  | step _ ih =>
    intro u hu
    exact hfix u (F.mono _ _ ih u hu)

/-- Exact count of elements in `elems` satisfying `P` (noncomputable via `Classical.propDecidable`). -/
noncomputable def cardOf {U : Type} (elems : List U) (P : U → Prop) : Nat :=
  (elems.filter (fun u => @decide (P u) (Classical.propDecidable (P u)))).length

private theorem cardOf_le_length {U : Type} (elems : List U) (P : U → Prop) :
    cardOf elems P ≤ elems.length := by
  unfold cardOf
  exact List.length_filter_le _ _

private theorem cardOf_mono {U : Type} (elems : List U) {P Q : U → Prop} (hsub : SetSub P Q) :
    cardOf elems P ≤ cardOf elems Q := by
  unfold cardOf
  induction elems with
  | nil => exact Nat.le_refl 0
  | cons x rest ih =>
    simp only [List.filter_cons]
    by_cases hP : P x
    · have hQ : Q x := hsub x hP
      have hdP : @decide (P x) (Classical.propDecidable (P x)) = true :=
        @decide_eq_true (P x) (Classical.propDecidable (P x)) hP
      have hdQ : @decide (Q x) (Classical.propDecidable (Q x)) = true :=
        @decide_eq_true (Q x) (Classical.propDecidable (Q x)) hQ
      simp only [hdP, hdQ, ↓reduceIte, List.length_cons]
      exact Nat.succ_le_succ ih
    · have hdP : @decide (P x) (Classical.propDecidable (P x)) = false :=
        @decide_eq_false (P x) (Classical.propDecidable (P x)) hP
      by_cases hQ : Q x
      · have hdQ : @decide (Q x) (Classical.propDecidable (Q x)) = true :=
          @decide_eq_true (Q x) (Classical.propDecidable (Q x)) hQ
        simp only [hdP, hdQ, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        omega
      · have hdQ : @decide (Q x) (Classical.propDecidable (Q x)) = false :=
          @decide_eq_false (Q x) (Classical.propDecidable (Q x)) hQ
        simp only [hdP, hdQ, Bool.false_eq_true, ↓reduceIte]
        exact ih

private theorem cardOf_strict_of_witness {U : Type} (elems : List U) {P Q : U → Prop}
    (hsub : SetSub P Q) {w : U} (hw : w ∈ elems) (hwQ : Q w) (hwNP : ¬ P w) :
    cardOf elems P < cardOf elems Q := by
  unfold cardOf at *
  induction elems with
  | nil => cases hw
  | cons x rest ih =>
    simp only [List.filter_cons]
    rcases List.mem_cons.mp hw with rfl | hwRest
    · have hle := cardOf_mono rest hsub
      unfold cardOf at hle
      have hdP : @decide (P w) (Classical.propDecidable (P w)) = false :=
        @decide_eq_false (P w) (Classical.propDecidable (P w)) hwNP
      have hdQ : @decide (Q w) (Classical.propDecidable (Q w)) = true :=
        @decide_eq_true (Q w) (Classical.propDecidable (Q w)) hwQ
      simp only [hdP, hdQ, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      omega
    · have hlt := ih hwRest
      by_cases hP : P x
      · have hQ : Q x := hsub x hP
        have hdP : @decide (P x) (Classical.propDecidable (P x)) = true :=
          @decide_eq_true (P x) (Classical.propDecidable (P x)) hP
        have hdQ : @decide (Q x) (Classical.propDecidable (Q x)) = true :=
          @decide_eq_true (Q x) (Classical.propDecidable (Q x)) hQ
        simp only [hdP, hdQ, ↓reduceIte, List.length_cons]
        omega
      · have hdP : @decide (P x) (Classical.propDecidable (P x)) = false :=
          @decide_eq_false (P x) (Classical.propDecidable (P x)) hP
        by_cases hQ : Q x
        · have hdQ : @decide (Q x) (Classical.propDecidable (Q x)) = true :=
            @decide_eq_true (Q x) (Classical.propDecidable (Q x)) hQ
          simp only [hdP, hdQ, Bool.false_eq_true, ↓reduceIte, List.length_cons]
          omega
        · have hdQ : @decide (Q x) (Classical.propDecidable (Q x)) = false :=
            @decide_eq_false (Q x) (Classical.propDecidable (Q x)) hQ
          simp only [hdP, hdQ, Bool.false_eq_true, ↓reduceIte]
          exact hlt

private theorem cardOf_strict_chain {U : Type} (univ : FinUniverse U) (F : MonotoneOp U) :
    ∀ k : Nat,
      (∀ j, j < k → ¬ SetSub (lfpIter F.step (j + 1)) (lfpIter F.step j)) →
      k ≤ cardOf univ.elems (lfpIter F.step k)
  | 0, _ => Nat.zero_le _
  | k + 1, hstrict => by
    have hprev := cardOf_strict_chain univ F k (fun j hj => hstrict j (Nat.lt_succ_of_lt hj))
    have hns := hstrict k (Nat.lt_succ_self k)
    have hex : ∃ w : U, lfpIter F.step (k + 1) w ∧ ¬ lfpIter F.step k w := by
      apply Classical.byContradiction
      intro hno
      apply hns
      intro u hu
      apply Classical.byContradiction
      intro hnu
      exact hno ⟨u, hu, hnu⟩
    obtain ⟨w, hw1, hw0⟩ := hex
    have hlt := cardOf_strict_of_witness univ.elems (lfpIter_mono_step F k)
      (univ.complete w) hw1 hw0
    omega

/-- Finite least fixed point of `F` over `univ`: mathematical Kleene limit `F^{|U|}(∅)`. -/
def lfp {U : Type} (univ : FinUniverse U) (F : MonotoneOp U) : U → Prop :=
  lfpIter F.step univ.elems.length

/-- **Finite Stabilization Theorem (`lfp_stabilizes`):**
    Strict growth over a finite carrier of size `|U|` can occur at most `|U|` times,
    so `F^{|U| + 1}(∅) ⊆ F^{|U|}(∅)`. -/
theorem lfp_stabilizes {U : Type} (univ : FinUniverse U) (F : MonotoneOp U) :
    SetSub (lfpIter F.step (univ.elems.length + 1)) (lfpIter F.step univ.elems.length) := by
  have hexFix : ∃ j, j ≤ univ.elems.length ∧ SetSub (lfpIter F.step (j + 1)) (lfpIter F.step j) := by
    apply Classical.byContradiction
    intro hno
    have hall : ∀ j, j < univ.elems.length + 1 →
        ¬ SetSub (lfpIter F.step (j + 1)) (lfpIter F.step j) := by
      intro j hj hfix
      exact hno ⟨j, by omega, hfix⟩
    have hgrow := cardOf_strict_chain univ F (univ.elems.length + 1) hall
    have hbound := cardOf_le_length univ.elems (lfpIter F.step (univ.elems.length + 1))
    omega
  obtain ⟨j, hjLe, hjFix⟩ := hexFix
  intro u hu
  have h1 := lfpIter_fixed_of_le F hjFix (univ.elems.length + 1) (by omega) u hu
  exact lfpIter_mono F hjLe u h1

/-- **Fixed-Point Closure (`lfp_closed`):** `F (lfp F) ⊆ lfp F`. -/
theorem lfp_closed {U : Type} (univ : FinUniverse U) (F : MonotoneOp U) :
    SetSub (F.step (lfp univ F)) (lfp univ F) :=
  lfp_stabilizes univ F

/-- **Fixed-Point Pre-Closure (`lfp_pre_fixed`):** `lfp F ⊆ F (lfp F)`. -/
theorem lfp_pre_fixed {U : Type} (univ : FinUniverse U) (F : MonotoneOp U) :
    SetSub (lfp univ F) (F.step (lfp univ F)) :=
  lfpIter_mono_step F univ.elems.length

/-- Exact fixed-point equation: `F (lfp F) u ↔ lfp F u`. -/
theorem lfp_eq_iff {U : Type} (univ : FinUniverse U) (F : MonotoneOp U) (u : U) :
    F.step (lfp univ F) u ↔ lfp univ F u :=
  ⟨lfp_closed univ F u, lfp_pre_fixed univ F u⟩

/-- **True Leastness (`lfp_least`):** `lfp F` is contained in EVERY `F`-closed set `S`. -/
theorem lfp_least {U : Type} (univ : FinUniverse U) (F : MonotoneOp U)
    (S : U → Prop) (hS : SetSub (F.step S) S) :
    SetSub (lfp univ F) S := by
  suffices ∀ k : Nat, SetSub (lfpIter F.step k) S from this univ.elems.length
  intro k
  induction k with
  | zero => exact fun _ h => False.elim h
  | succ m ih => exact fun u hu => hS u (F.mono _ _ ih u hu)

/-- **Least Fixed-Point Induction Principle (`lfp_ind`):**
    to prove `∀ u, lfp F u → P u`, it suffices to show `∀ u, F P u → P u`. -/
theorem lfp_ind {U : Type} (univ : FinUniverse U) (F : MonotoneOp U)
    (P : U → Prop) (hStep : ∀ u, F.step P u → P u) :
    ∀ u, lfp univ F u → P u :=
  lfp_least univ F P hStep

/-- Any `k`-step Kleene iterate is contained in `lfp`. -/
theorem lfpIter_sub_lfp {U : Type} (univ : FinUniverse U) (F : MonotoneOp U) (k : Nat) :
    SetSub (lfpIter F.step k) (lfp univ F) := by
  by_cases hle : k ≤ univ.elems.length
  · exact lfpIter_mono F hle
  · exact lfpIter_fixed_of_le F (lfp_stabilizes univ F) k (by omega)

/-! ============================================================================
    4. Derived Graph Reachability (Cyclic-Safe) & Lexicographic Shortest Path
    ============================================================================ -/

/-- Syntactically positive relation formula for nonempty directed transitive closure:
    `path(a, b) := edge(a, b) ∨ ∃ m : Fin n, path(a, m) ∧ edge(m, b)`. -/
def pathFormula {n : Nat} (edge : Fin n → Fin n → Bool) : RelFormula (Fin n × Fin n) :=
  .disj
    (.baseFact (fun p => edge p.1 p.2 = true))
    (.existsFin n (fun m =>
      .conj (.recCall (fun p => (p.1, m))) (.baseFact (fun p => edge m p.2 = true))))

/-- `pathFormula` is ALWAYS syntactically positive for every graph! -/
theorem pathFormula_isPositive {n : Nat} (edge : Fin n → Fin n → Bool) :
    isPositive (pathFormula edge) = true := by
  unfold pathFormula isPositive
  simp [isPositive]

/-- Certified monotone operator for nonempty transitive closure on `Fin n × Fin n`. -/
def pathOp {n : Nat} (edge : Fin n → Fin n → Bool) : MonotoneOp (Fin n × Fin n) :=
  toMonotoneOp (pathFormula edge) (pathFormula_isPositive edge)

/-- Universe of directed vertex pairs `Fin n × Fin n`. -/
def pairUniverse (n : Nat) : FinUniverse (Fin n × Fin n) :=
  FinUniverse.prod (FinUniverse.fin n) (FinUniverse.fin n)

/-- Derived nonempty transitive closure (`graphPath edge a b`) directly as an instance of `lfp`! -/
def graphPath {n : Nat} (edge : Fin n → Fin n → Bool) (a b : Fin n) : Prop :=
  lfp (pairUniverse n) (pathOp edge) (a, b)

/-- Derived reflexive-transitive reachability (`a = b ∨ graphPath edge a b`). -/
def graphReachable {n : Nat} (edge : Fin n → Fin n → Bool) (a b : Fin n) : Prop :=
  a = b ∨ graphPath edge a b

theorem graphPath_of_edge {n : Nat} {edge : Fin n → Fin n → Bool} {a b : Fin n}
    (he : edge a b = true) : graphPath edge a b :=
  lfp_closed (pairUniverse n) (pathOp edge) (a, b) (Or.inl he)

theorem graphPath_snoc {n : Nat} {edge : Fin n → Fin n → Bool} {a m b : Fin n}
    (hp : graphPath edge a m) (he : edge m b = true) : graphPath edge a b :=
  lfp_closed (pairUniverse n) (pathOp edge) (a, b) (Or.inr ⟨m, hp, he⟩)

/-- Clean induction principle for `graphPath`:
    if `P` contains every direct edge and is closed under right-extension by an edge,
    then `P` holds for every pair in `graphPath`. -/
theorem graphPath_ind {n : Nat} {edge : Fin n → Fin n → Bool}
    (P : Fin n → Fin n → Prop)
    (hEdge : ∀ a b, edge a b = true → P a b)
    (hSnoc : ∀ a m b, P a m → edge m b = true → P a b) :
    ∀ a b, graphPath edge a b → P a b := by
  intro a b hp
  exact lfp_ind (pairUniverse n) (pathOp edge) (fun p => P p.1 p.2)
    (fun ⟨u, v⟩ hstep => by
      rcases hstep with he | ⟨m, hm, hmv⟩
      · exact hEdge u v he
      · exact hSnoc u m v hm hmv)
    (a, b) hp

/-- Transitivity of `graphPath` proved directly via `graphPath_ind`! -/
theorem graphPath_trans {n : Nat} {edge : Fin n → Fin n → Bool} {a b c : Fin n}
    (hab : graphPath edge a b) (hbc : graphPath edge b c) : graphPath edge a c := by
  have hall : ∀ u v, graphPath edge u v → ∀ s, graphPath edge s u → graphPath edge s v := by
    apply graphPath_ind
    · intro u v huv s hsu
      exact graphPath_snoc hsu huv
    · intro u m v ih hmv s hsu
      exact graphPath_snoc (ih s hsu) hmv
  exact hall b c hbc a hab

/-- Cyclic graphs are valid: any directed cycle through `a` yields `graphPath edge a a`. -/
theorem graphPath_cycle_self {n : Nat} {edge : Fin n → Fin n → Bool} {a b : Fin n}
    (hab : edge a b = true) (hba : graphPath edge b a) : graphPath edge a a :=
  graphPath_trans (graphPath_of_edge hab) hba

theorem graphReachable_refl {n : Nat} (edge : Fin n → Fin n → Bool) (a : Fin n) :
    graphReachable edge a a := Or.inl rfl

theorem graphReachable_of_path {n : Nat} {edge : Fin n → Fin n → Bool} {a b : Fin n}
    (h : graphPath edge a b) : graphReachable edge a b := Or.inr h

theorem graphReachable_trans {n : Nat} {edge : Fin n → Fin n → Bool} {a b c : Fin n}
    (hab : graphReachable edge a b) (hbc : graphReachable edge b c) :
    graphReachable edge a c := by
  rcases hab with rfl | h1
  · exact hbc
  · rcases hbc with rfl | h2
    · exact Or.inr h1
    · exact Or.inr (graphPath_trans h1 h2)

/-- Computable boolean Kleene step for `graphPath` (exact reflection of `pathOp`). -/
def pathBoolStep {n : Nat} (edge : Fin n → Fin n → Bool) (cur : Fin n → Fin n → Bool)
    (a b : Fin n) : Bool :=
  edge a b || (List.finRange n).any (fun m => cur a m && edge m b)

/-- `k`-step boolean Kleene iteration for `graphPath`. -/
def pathBoolIter {n : Nat} (edge : Fin n → Fin n → Bool) : Nat → Fin n → Fin n → Bool
  | 0     => fun _ _ => false
  | k + 1 => pathBoolStep edge (pathBoolIter edge k)

/-- Exact correspondence between `pathBoolIter` and `lfpIter (pathOp edge).step`. -/
theorem pathBoolIter_eq_true_iff {n : Nat} (edge : Fin n → Fin n → Bool) :
    ∀ (k : Nat) (a b : Fin n),
      pathBoolIter edge k a b = true ↔ lfpIter (pathOp edge).step k (a, b)
  | 0, a, b => by simp [pathBoolIter, lfpIter]
  | k + 1, a, b => by
    unfold pathBoolIter pathBoolStep lfpIter
    simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true]
    change (edge a b = true ∨ ∃ m, m ∈ List.finRange n ∧ pathBoolIter edge k a m = true ∧ edge m b = true) ↔
           (edge a b = true ∨ ∃ m : Fin n, lfpIter (pathOp edge).step k (a, m) ∧ edge m b = true)
    apply or_congr Iff.rfl
    constructor
    · rintro ⟨m, _, hm, hmb⟩
      exact ⟨m, (pathBoolIter_eq_true_iff edge k a m).mp hm, hmb⟩
    · rintro ⟨m, hm, hmb⟩
      exact ⟨m, List.mem_finRange m, (pathBoolIter_eq_true_iff edge k a m).mpr hm, hmb⟩

/-- Decidable decision procedure for `graphPath` at exact cardinality `(pairUniverse n).elems.length`. -/
def graphPathBool {n : Nat} (edge : Fin n → Fin n → Bool) (a b : Fin n) : Bool :=
  pathBoolIter edge (pairUniverse n).elems.length a b

/-- Soundness & completeness of `graphPathBool`: `graphPathBool edge a b = true ↔ graphPath edge a b`. -/
theorem graphPathBool_eq_true_iff {n : Nat} (edge : Fin n → Fin n → Bool) (a b : Fin n) :
    graphPathBool edge a b = true ↔ graphPath edge a b :=
  pathBoolIter_eq_true_iff edge (pairUniverse n).elems.length a b

/-- Fast `k`-step check sufficient for reachability when a witness has `≤ k` edges. -/
theorem graphPath_of_pathBoolIter {n : Nat} {edge : Fin n → Fin n → Bool} {k : Nat} {a b : Fin n}
    (h : pathBoolIter edge k a b = true) : graphPath edge a b :=
  lfpIter_sub_lfp (pairUniverse n) (pathOp edge) k (a, b)
    ((pathBoolIter_eq_true_iff edge k a b).mp h)

/-- Closed-invariant refutation helper: if `S` is closed under `pathOp` and `¬ S (a, b)`,
    then `¬ graphPath edge a b` (fast `O(1)` symbolic refutation without enumerating `n^2` steps!). -/
theorem not_graphPath_of_closed {n : Nat} {edge : Fin n → Fin n → Bool}
    (S : Fin n → Fin n → Prop)
    (hEdge : ∀ u v, edge u v = true → S u v)
    (hSnoc : ∀ u m v, S u m → edge m v = true → S u v)
    {a b : Fin n} (hnot : ¬ S a b) :
    ¬ graphPath edge a b :=
  fun hp => hnot (graphPath_ind S hEdge hSnoc a b hp)

/-! ### Bounded Simple-Path `shortestPathBest` Using `BestSpec` -/

/-- Weighted directed graph on `Fin n` (`weight u v = some w` iff edge `u → v` has weight `w`). -/
abbrev WeightedAdj (n : Nat) := Fin n → Fin n → Option Nat

/-- Compute the total edge weight of a node sequence `[v0, v1, ..., vk]`, returning `none` if
    any consecutive edge is absent or the sequence has `< 2` nodes. -/
def pathWeight {n : Nat} (adj : WeightedAdj n) : List (Fin n) → Option Nat
  | [] => none
  | [_] => none
  | [u, v] => adj u v
  | u :: v :: w :: rest =>
    match adj u v, pathWeight adj (v :: w :: rest) with
    | some c1, some c2 => some (c1 + c2)
    | _, _ => none

/-- Hop count of a non-empty path node sequence (`nodes.length - 1`). -/
def pathHops {n : Nat} (nodes : List (Fin n)) : Nat :=
  nodes.length - 1

/-- Check whether `nodes` is a valid simple directed path from `src` to `dst` in `adj`. -/
def isValidSimplePath {n : Nat} (adj : WeightedAdj n) (src dst : Fin n)
    (nodes : List (Fin n)) : Bool :=
  match nodes with
  | [] => false
  | [_] => false
  | hd :: rest =>
    (hd == src) &&
    (nodes.getLast? == some dst) &&
    decide (nodes.Nodup) &&
    (pathWeight adj (hd :: rest)).isSome

/-- Generate all simple directed paths of length `≤ maxHops` from `src` to `dst` in `adj`. -/
def enumSimplePathsAux {n : Nat} (adj : WeightedAdj n) (dst : Fin n) :
    Nat → Fin n → List (Fin n) → List (List (Fin n))
  | 0, _, _ => []
  | fuel + 1, cur, visited =>
    (List.finRange n).flatMap fun nxt =>
      if (adj cur nxt).isSome && !visited.any (fun v => v == nxt) then
        if nxt == dst then
          [[cur, nxt]]
        else
          (enumSimplePathsAux adj dst fuel nxt (nxt :: visited)).map (cur :: ·)
      else
        []

/-- Finite domain of simple directed paths from `src` to `dst` (at most `n - 1` hops). -/
def simplePathDomain {n : Nat} (adj : WeightedAdj n) (src dst : Fin n) : List (List (Fin n)) :=
  enumSimplePathsAux adj dst n src [src]

/-- Lexicographic `(cost, hops)` objective key for a path `nodes` in `adj`. -/
def pathCostHops {n : Nat} (adj : WeightedAdj n) (nodes : List (Fin n)) : Nat × Nat :=
  ((pathWeight adj nodes).getD 0, pathHops nodes)

/-- Declarative `BestSpec` for bounded simple shortest paths minimizing lexicographic
    `(cost, hops)` with lexicographic vertex-sequence tie-breaking! -/
def shortestPathBest {n : Nat} (adj : WeightedAdj n) (src dst : Fin n) :
    BestSpec (List (Fin n)) (Nat × Nat) where
  domain   := simplePathDomain adj src dst
  feasible := fun p => isValidSimplePath adj src dst p = true
  key      := pathCostHops adj
  keyOrd   := lexPairOrder natOrder natOrder
  dir      := .minimize
  tie      := .lexicographic
  tieOrd   := lexListOrder (finOrder n)

/-- Computable optimal shortest-path witness finder. -/
def findShortestPath {n : Nat} (adj : WeightedAdj n) (src dst : Fin n) :
    Option (List (Fin n)) :=
  (shortestPathBest adj src dst).computeLex (isValidSimplePath adj src dst)

/-- Soundness theorem: `findShortestPath` ALWAYS satisfies `shortestPathBest` (optimal
    `(cost, hops)`, lexicographic tie-breaking, and `none` iff no simple path exists). -/
theorem findShortestPath_satisfies {n : Nat} (adj : WeightedAdj n) (src dst : Fin n) :
    (shortestPathBest adj src dst).Satisfies (findShortestPath adj src dst) :=
  BestSpec.computeLex_satisfies (shortestPathBest adj src dst) (isValidSimplePath adj src dst)
    rfl (fun _ => Iff.rfl)

end WrelaCore.Core.LeastFixedPoint
