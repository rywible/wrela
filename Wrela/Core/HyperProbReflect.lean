/-
  Wrela.Core.HyperProbReflect: Unified v3+v4 Core Primitives #6, #7, and #8:
    - Core #6: Multi-Run Hyperproperties (`forall run1, run2`) + Trace-Emitting Constant-Time Execution
    - Core #7: Pure Entropy-Tape Exact-Rational Probability & Pearl `do(x)` Structural Causality
    - Core #8: Stratified Reflection (`Spec` as Data + Runtime `verify_cert`)

  Zero `sorry`, zero custom axioms, zero floats, zero `native_decide`/`bv_decide`.
-/
import Wrela.Isa.Rv64
import Wrela.Semantics
import Wrela.Constitution.Bridge

namespace Wrela.Core.HyperProbReflect

open Wrela.Isa.Rv64
open Wrela.Semantics
open Wrela.Constitution

/-! ============================================================================
    Exact Float-Free Nonnegative Rationals (`NNRat`)
    ============================================================================ -/

/-- Exact non-negative rational number `num / den` with strictly positive denominator (`0 < den`).
    Guarantees 100% float-free exact probability and differential-privacy arithmetic. -/
structure NNRat where
  num    : Nat
  den    : Nat
  denPos : 0 < den
  deriving Repr

/-- Exact rational `0`. -/
def NNRat.zero : NNRat := ⟨0, 1, by decide⟩

/-- Exact rational `1`. -/
def NNRat.one : NNRat := ⟨1, 1, by decide⟩

/-- Embed a natural number into `NNRat`. -/
def NNRat.ofNat (n : Nat) : NNRat := ⟨n, 1, by decide⟩

/-- Exact rational equivalence (`a.num * b.den = b.num * a.den`). -/
def NNRat.equiv (a b : NNRat) : Prop :=
  a.num * b.den = b.num * a.den

/-- Exact rational ordering (`a ≤ b` iff `a.num * b.den ≤ b.num * a.den`). -/
def NNRat.le (a b : NNRat) : Prop :=
  a.num * b.den ≤ b.num * a.den

/-- Exact rational addition. -/
def NNRat.add (a b : NNRat) : NNRat :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Nat.mul_pos a.denPos b.denPos⟩

/-- Exact rational multiplication. -/
def NNRat.mul (a b : NNRat) : NNRat :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.denPos b.denPos⟩

/-- Exact rational absolute difference `|a - b|`. -/
def NNRat.absDiff (a b : NNRat) : NNRat :=
  ⟨if b.num * a.den ≤ a.num * b.den
   then a.num * b.den - b.num * a.den
   else b.num * a.den - a.num * b.den,
   a.den * b.den,
   Nat.mul_pos a.denPos b.denPos⟩

/-- Exact rational halving `a / 2`. -/
def NNRat.half (a : NNRat) : NNRat :=
  ⟨a.num, a.den * 2, Nat.mul_pos a.denPos (by decide)⟩

instance (a b : NNRat) : Decidable (NNRat.equiv a b) :=
  inferInstanceAs (Decidable (a.num * b.den = b.num * a.den))

instance (a b : NNRat) : Decidable (NNRat.le a b) :=
  inferInstanceAs (Decidable (a.num * b.den ≤ b.num * a.den))

theorem NNRat.equiv_refl (a : NNRat) : NNRat.equiv a a := rfl

theorem NNRat.equiv_symm {a b : NNRat} (h : NNRat.equiv a b) : NNRat.equiv b a := h.symm

theorem NNRat.equiv_trans {a b c : NNRat}
    (hab : NNRat.equiv a b) (hbc : NNRat.equiv b c) : NNRat.equiv a c := by
  unfold NNRat.equiv at *
  have h1 : a.num * c.den * b.den = c.num * a.den * b.den := by
    calc
      a.num * c.den * b.den = (a.num * b.den) * c.den := by
        rw [Nat.mul_right_comm]
      _ = (b.num * a.den) * c.den := by rw [hab]
      _ = (b.num * c.den) * a.den := by rw [Nat.mul_right_comm]
      _ = (c.num * b.den) * a.den := by rw [hbc]
      _ = c.num * a.den * b.den := by rw [Nat.mul_right_comm]
  exact Nat.eq_of_mul_eq_mul_right b.denPos h1

theorem NNRat.le_refl (a : NNRat) : NNRat.le a a := Nat.le_refl _

theorem NNRat.le_trans {a b c : NNRat}
    (hab : NNRat.le a b) (hbc : NNRat.le b c) : NNRat.le a c := by
  unfold NNRat.le at *
  have h1 : a.num * c.den * b.den ≤ c.num * a.den * b.den := by
    calc
      a.num * c.den * b.den = (a.num * b.den) * c.den := by rw [Nat.mul_right_comm]
      _ ≤ (b.num * a.den) * c.den := Nat.mul_le_mul_right c.den hab
      _ = (b.num * c.den) * a.den := by rw [Nat.mul_right_comm]
      _ ≤ (c.num * b.den) * a.den := Nat.mul_le_mul_right a.den hbc
      _ = c.num * a.den * b.den := by rw [Nat.mul_right_comm]
  exact Nat.le_of_mul_le_mul_right h1 b.denPos

theorem NNRat.le_of_equiv {a b : NNRat} (h : NNRat.equiv a b) : NNRat.le a b :=
  Nat.le_of_eq h

theorem NNRat.equiv_of_le_antisymm {a b : NNRat}
    (h1 : NNRat.le a b) (h2 : NNRat.le b a) : NNRat.equiv a b :=
  Nat.le_antisymm h1 h2

theorem NNRat.add_equiv_congr {a1 a2 b1 b2 : NNRat}
    (ha : NNRat.equiv a1 a2) (hb : NNRat.equiv b1 b2) :
    NNRat.equiv (NNRat.add a1 b1) (NNRat.add a2 b2) := by
  unfold NNRat.equiv NNRat.add at *
  dsimp only
  calc
    (a1.num * b1.den + b1.num * a1.den) * (a2.den * b2.den)
      = (a1.num * a2.den) * (b1.den * b2.den) + (b1.num * b2.den) * (a1.den * a2.den) := by
        rw [Nat.add_mul]; congr 1 <;> ac_rfl
    _ = (a2.num * a1.den) * (b1.den * b2.den) + (b2.num * b1.den) * (a1.den * a2.den) := by
        rw [ha, hb]
    _ = (a2.num * b2.den + b2.num * a2.den) * (a1.den * b1.den) := by
        rw [Nat.add_mul]; congr 1 <;> ac_rfl

theorem NNRat.add_le_add {a1 a2 b1 b2 : NNRat}
    (ha : NNRat.le a1 a2) (hb : NNRat.le b1 b2) :
    NNRat.le (NNRat.add a1 b1) (NNRat.add a2 b2) := by
  unfold NNRat.le NNRat.add at *
  dsimp only
  have hL : (a1.num * b1.den + b1.num * a1.den) * (a2.den * b2.den)
      = (a1.num * a2.den) * (b1.den * b2.den) + (b1.num * b2.den) * (a1.den * a2.den) := by
    rw [Nat.add_mul]; congr 1 <;> ac_rfl
  have hR : (a2.num * b2.den + b2.num * a2.den) * (a1.den * b1.den)
      = (a2.num * a1.den) * (b1.den * b2.den) + (b2.num * b1.den) * (a1.den * a2.den) := by
    rw [Nat.add_mul]; congr 1 <;> ac_rfl
  rw [hL, hR]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ ha) (Nat.mul_le_mul_right _ hb)

theorem NNRat.add_zero_equiv (a : NNRat) : NNRat.equiv (NNRat.add a NNRat.zero) a := by
  unfold NNRat.equiv NNRat.add NNRat.zero
  simp

theorem NNRat.zero_add_equiv (a : NNRat) : NNRat.equiv (NNRat.add NNRat.zero a) a := by
  unfold NNRat.equiv NNRat.add NNRat.zero
  simp

theorem NNRat.add_comm_equiv (a b : NNRat) : NNRat.equiv (NNRat.add a b) (NNRat.add b a) := by
  unfold NNRat.equiv NNRat.add
  dsimp only
  rw [Nat.add_comm (a.num * b.den), Nat.mul_comm a.den b.den]

theorem NNRat.add_assoc_equiv (a b c : NNRat) :
    NNRat.equiv (NNRat.add (NNRat.add a b) c) (NNRat.add a (NNRat.add b c)) := by
  unfold NNRat.equiv NNRat.add
  dsimp only
  simp only [Nat.add_mul, Nat.add_assoc]
  congr 1
  · ac_rfl
  · congr 1 <;> ac_rfl

theorem NNRat.mul_le_mul {a1 a2 b1 b2 : NNRat}
    (ha : NNRat.le a1 a2) (hb : NNRat.le b1 b2) :
    NNRat.le (NNRat.mul a1 b1) (NNRat.mul a2 b2) := by
  unfold NNRat.le NNRat.mul at *
  dsimp only
  have hL : a1.num * b1.num * (a2.den * b2.den) = (a1.num * a2.den) * (b1.num * b2.den) := by ac_rfl
  have hR : a2.num * b2.num * (a1.den * b1.den) = (a2.num * a1.den) * (b2.num * b1.den) := by ac_rfl
  rw [hL, hR]
  exact Nat.mul_le_mul ha hb

theorem NNRat.mul_add_right_equiv (a b c : NNRat) :
    NNRat.equiv (NNRat.mul c (NNRat.add a b)) (NNRat.add (NNRat.mul c a) (NNRat.mul c b)) := by
  unfold NNRat.equiv NNRat.mul NNRat.add
  dsimp only
  simp only [Nat.mul_add, Nat.add_mul]
  congr 1 <;> ac_rfl

theorem NNRat.absDiff_zero_of_equiv {a b : NNRat} (h : NNRat.equiv a b) :
    NNRat.equiv (NNRat.absDiff a b) NNRat.zero := by
  unfold NNRat.equiv NNRat.absDiff NNRat.zero at *
  dsimp only
  rw [h]
  simp

theorem NNRat.absDiff_self (a : NNRat) : NNRat.equiv (NNRat.absDiff a a) NNRat.zero :=
  NNRat.absDiff_zero_of_equiv (NNRat.equiv_refl a)

theorem NNRat.absDiff_comm_equiv (a b : NNRat) :
    NNRat.equiv (NNRat.absDiff a b) (NNRat.absDiff b a) := by
  unfold NNRat.equiv NNRat.absDiff
  dsimp only
  rw [Nat.mul_comm b.den a.den]
  by_cases h1 : b.num * a.den ≤ a.num * b.den
  · by_cases h2 : a.num * b.den ≤ b.num * a.den
    · have heq : a.num * b.den = b.num * a.den := Nat.le_antisymm h2 h1
      simp [heq]
    · simp [h1, h2]
  · have h2 : a.num * b.den ≤ b.num * a.den := Nat.le_of_not_ge h1
    simp [h1, h2]

theorem NNRat.half_zero_of_equiv {a : NNRat} (h : NNRat.equiv a NNRat.zero) :
    NNRat.equiv (NNRat.half a) NNRat.zero := by
  unfold NNRat.equiv NNRat.half NNRat.zero at *
  dsimp only at *
  simp only [Nat.mul_one, Nat.zero_mul] at h ⊢
  exact h

theorem NNRat.half_equiv_congr {a b : NNRat} (h : NNRat.equiv a b) :
    NNRat.equiv (NNRat.half a) (NNRat.half b) := by
  unfold NNRat.equiv NNRat.half at *
  dsimp only
  calc
    a.num * (b.den * 2) = (a.num * b.den) * 2 := by rw [Nat.mul_assoc]
    _ = (b.num * a.den) * 2 := by rw [h]
    _ = b.num * (a.den * 2) := by rw [Nat.mul_assoc]

theorem NNRat.le_add_right (a b : NNRat) : NNRat.le a (NNRat.add a b) := by
  unfold NNRat.le NNRat.add
  dsimp only
  have h1 : a.num * (a.den * b.den) = a.num * b.den * a.den := by
    rw [Nat.mul_comm a.den b.den, ← Nat.mul_assoc]
  rw [h1, Nat.add_mul]
  exact Nat.le_add_right _ _

/-- Conservative exact rational lower envelope of `e^(epsNum / epsDen)`:
    `expBound p q = 1 + (p / q) + (p^2 / (2 q^2)) = (2 q^2 + 2 p q + p^2) / (2 q^2)`.
    Because `1 + x + x^2 / 2 ≤ e^x` for all `x ≥ 0` (and equals `1` at `x = 0`),
    satisfying `Pr[M(db1) ∈ S] ≤ expBound(p, q) * Pr[M(db2) ∈ S]` soundly implies
    true `ε`-differential privacy `Pr[M(db1) ∈ S] ≤ e^(p/q) * Pr[M(db2) ∈ S]`
    with zero floating-point arithmetic. -/
def expBound (epsNum epsDen : Nat) (hDen : 0 < epsDen) : NNRat :=
  ⟨2 * epsDen * epsDen + 2 * epsNum * epsDen + epsNum * epsNum,
   2 * epsDen * epsDen,
   Nat.mul_pos (Nat.mul_pos (by decide) hDen) hDen⟩

theorem expBound_zero (epsDen : Nat) (hDen : 0 < epsDen) :
    NNRat.equiv (expBound 0 epsDen hDen) NNRat.one := by
  unfold NNRat.equiv expBound NNRat.one
  simp

/-! ============================================================================
    Core #7 (Part A): Pure Entropy-Tape Exact-Rational Probability (`FinDist`)
    ============================================================================ -/

/-- Pure deterministic infinite tape of architectural 64-bit random words.
    Randomized Wrela binaries are pure functions of `(input, EntropyTape)`, enabling
    100% pure Lean semantics and deterministic seed replay in `wrela dst`. -/
abbrev EntropyTape := Nat → U64

/-- Sum of exact rational weights in a weighted outcome list. -/
def weightSum {A : Type} (entries : List (A × NNRat)) : NNRat :=
  entries.foldl (fun acc p => NNRat.add acc p.2) NNRat.zero

/-- Exact finite probability distribution over `A` with rational weights summing to `1`. -/
structure FinDist (A : Type) where
  entries : List (A × NNRat)
  sumOne  : NNRat.equiv (weightSum entries) NNRat.one

private theorem foldl_add_congr {A : Type} (f : A → NNRat) (xs : List A)
    {acc1 acc2 : NNRat} (h : NNRat.equiv acc1 acc2) :
    NNRat.equiv
      (xs.foldl (fun acc x => NNRat.add acc (f x)) acc1)
      (xs.foldl (fun acc x => NNRat.add acc (f x)) acc2) := by
  induction xs generalizing acc1 acc2 with
  | nil => exact h
  | cons x rest ih =>
    simp only [List.foldl_cons]
    exact ih (NNRat.add_equiv_congr h (NNRat.equiv_refl _))

private theorem foldl_add_le_congr {A : Type} (f1 f2 : A → NNRat) (xs : List A)
    (hf : ∀ x ∈ xs, NNRat.le (f1 x) (f2 x))
    {acc1 acc2 : NNRat} (hacc : NNRat.le acc1 acc2) :
    NNRat.le
      (xs.foldl (fun acc x => NNRat.add acc (f1 x)) acc1)
      (xs.foldl (fun acc x => NNRat.add acc (f2 x)) acc2) := by
  induction xs generalizing acc1 acc2 with
  | nil => exact hacc
  | cons x rest ih =>
    simp only [List.foldl_cons]
    apply ih (fun y hy => hf y (List.mem_cons_of_mem x hy))
    exact NNRat.add_le_add hacc (hf x (List.mem_cons_self ..))

private theorem foldl_add_shift {A : Type} (f : A → NNRat) (xs : List A) (acc : NNRat) :
    NNRat.equiv
      (xs.foldl (fun a x => NNRat.add a (f x)) acc)
      (NNRat.add acc (xs.foldl (fun a x => NNRat.add a (f x)) NNRat.zero)) := by
  induction xs generalizing acc with
  | nil =>
    exact NNRat.equiv_symm (NNRat.add_zero_equiv acc)
  | cons x rest ih =>
    simp only [List.foldl_cons]
    have h1 := ih (NNRat.add acc (f x))
    have h2 := ih (NNRat.add NNRat.zero (f x))
    have h3 : NNRat.equiv (NNRat.add NNRat.zero (f x)) (f x) := NNRat.zero_add_equiv (f x)
    have h4 : NNRat.equiv
        (NNRat.add (NNRat.add acc (f x)) (rest.foldl (fun a y => NNRat.add a (f y)) NNRat.zero))
        (NNRat.add acc (NNRat.add (f x) (rest.foldl (fun a y => NNRat.add a (f y)) NNRat.zero))) :=
      NNRat.add_assoc_equiv acc (f x) _
    have h5 : NNRat.equiv
        (NNRat.add acc (NNRat.add (NNRat.add NNRat.zero (f x))
          (rest.foldl (fun a y => NNRat.add a (f y)) NNRat.zero)))
        (NNRat.add acc (NNRat.add (f x) (rest.foldl (fun a y => NNRat.add a (f y)) NNRat.zero))) :=
      NNRat.add_equiv_congr (NNRat.equiv_refl acc) (NNRat.add_equiv_congr h3 (NNRat.equiv_refl _))
    exact NNRat.equiv_trans h1
      (NNRat.equiv_trans h4
        (NNRat.equiv_trans (NNRat.equiv_symm h5)
          (NNRat.add_equiv_congr (NNRat.equiv_refl acc) (NNRat.equiv_symm h2))))

private theorem foldl_add_split {A : Type} (f1 f2 : A → NNRat) (xs : List A) :
    NNRat.equiv
      (NNRat.add
        (xs.foldl (fun a x => NNRat.add a (f1 x)) NNRat.zero)
        (xs.foldl (fun a x => NNRat.add a (f2 x)) NNRat.zero))
      (xs.foldl (fun a x => NNRat.add a (NNRat.add (f1 x) (f2 x))) NNRat.zero) := by
  induction xs with
  | nil =>
    exact NNRat.zero_add_equiv NNRat.zero
  | cons x rest ih =>
    simp only [List.foldl_cons]
    have s1 := foldl_add_shift f1 rest (NNRat.add NNRat.zero (f1 x))
    have s2 := foldl_add_shift f2 rest (NNRat.add NNRat.zero (f2 x))
    have s3 := foldl_add_shift (fun y => NNRat.add (f1 y) (f2 y)) rest
      (NNRat.add NNRat.zero (NNRat.add (f1 x) (f2 x)))
    have z1 := NNRat.zero_add_equiv (f1 x)
    have z2 := NNRat.zero_add_equiv (f2 x)
    have z3 := NNRat.zero_add_equiv (NNRat.add (f1 x) (f2 x))
    let r1 := rest.foldl (fun a y => NNRat.add a (f1 y)) NNRat.zero
    let r2 := rest.foldl (fun a y => NNRat.add a (f2 y)) NNRat.zero
    let r12 := rest.foldl (fun a y => NNRat.add a (NNRat.add (f1 y) (f2 y))) NNRat.zero
    have hL : NNRat.equiv
        (NNRat.add
          (rest.foldl (fun a y => NNRat.add a (f1 y)) (NNRat.add NNRat.zero (f1 x)))
          (rest.foldl (fun a y => NNRat.add a (f2 y)) (NNRat.add NNRat.zero (f2 x))))
        (NNRat.add (NNRat.add (f1 x) r1) (NNRat.add (f2 x) r2)) :=
      NNRat.add_equiv_congr
        (NNRat.equiv_trans s1 (NNRat.add_equiv_congr z1 (NNRat.equiv_refl r1)))
        (NNRat.equiv_trans s2 (NNRat.add_equiv_congr z2 (NNRat.equiv_refl r2)))
    have hRearr : NNRat.equiv
        (NNRat.add (NNRat.add (f1 x) r1) (NNRat.add (f2 x) r2))
        (NNRat.add (NNRat.add (f1 x) (f2 x)) (NNRat.add r1 r2)) := by
      have p1 := NNRat.add_assoc_equiv (f1 x) r1 (NNRat.add (f2 x) r2)
      have p2 := NNRat.equiv_symm (NNRat.add_assoc_equiv r1 (f2 x) r2)
      have p3 := NNRat.add_equiv_congr (NNRat.add_comm_equiv r1 (f2 x)) (NNRat.equiv_refl r2)
      have p4 := NNRat.add_assoc_equiv (f2 x) r1 r2
      have pMid := NNRat.equiv_trans p2 (NNRat.equiv_trans p3 p4)
      have p5 := NNRat.add_equiv_congr (NNRat.equiv_refl (f1 x)) pMid
      have p6 := NNRat.equiv_symm (NNRat.add_assoc_equiv (f1 x) (f2 x) (NNRat.add r1 r2))
      exact NNRat.equiv_trans p1 (NNRat.equiv_trans p5 p6)
    have hIH : NNRat.equiv
        (NNRat.add (NNRat.add (f1 x) (f2 x)) (NNRat.add r1 r2))
        (NNRat.add (NNRat.add (f1 x) (f2 x)) r12) :=
      NNRat.add_equiv_congr (NNRat.equiv_refl _) ih
    have hR : NNRat.equiv
        (rest.foldl (fun a y => NNRat.add a (NNRat.add (f1 y) (f2 y)))
          (NNRat.add NNRat.zero (NNRat.add (f1 x) (f2 x))))
        (NNRat.add (NNRat.add (f1 x) (f2 x)) r12) :=
      NNRat.equiv_trans s3 (NNRat.add_equiv_congr z3 (NNRat.equiv_refl r12))
    exact NNRat.equiv_trans hL (NNRat.equiv_trans hRearr (NNRat.equiv_trans hIH (NNRat.equiv_symm hR)))

private theorem foldl_add_zero {A : Type} (f : A → NNRat) (xs : List A)
    (hz : ∀ x ∈ xs, NNRat.equiv (f x) NNRat.zero) :
    NNRat.equiv (xs.foldl (fun acc x => NNRat.add acc (f x)) NNRat.zero) NNRat.zero := by
  induction xs with
  | nil => exact NNRat.equiv_refl NNRat.zero
  | cons x rest ih =>
    simp only [List.foldl_cons]
    have hstep : NNRat.equiv (NNRat.add NNRat.zero (f x)) NNRat.zero :=
      NNRat.equiv_trans (NNRat.zero_add_equiv (f x)) (hz x (List.mem_cons_self ..))
    exact NNRat.equiv_trans (foldl_add_congr f rest hstep)
      (ih (fun y hy => hz y (List.mem_cons_of_mem x hy)))

private theorem foldl_add_mul_const {A : Type} (c : NNRat) (f : A → NNRat) (xs : List A) :
    NNRat.equiv
      (xs.foldl (fun acc x => NNRat.add acc (NNRat.mul c (f x))) NNRat.zero)
      (NNRat.mul c (xs.foldl (fun acc x => NNRat.add acc (f x)) NNRat.zero)) := by
  induction xs with
  | nil =>
    unfold NNRat.equiv NNRat.mul NNRat.zero
    simp
  | cons x rest ih =>
    simp only [List.foldl_cons]
    have s1 := foldl_add_shift (fun y => NNRat.mul c (f y)) rest (NNRat.add NNRat.zero (NNRat.mul c (f x)))
    have z1 := NNRat.zero_add_equiv (NNRat.mul c (f x))
    have s2 := foldl_add_shift f rest (NNRat.add NNRat.zero (f x))
    have z2 := NNRat.zero_add_equiv (f x)
    have hL := NNRat.equiv_trans s1 (NNRat.add_equiv_congr z1 ih)
    have hR0 : NNRat.equiv
        (rest.foldl (fun acc y => NNRat.add acc (f y)) (NNRat.add NNRat.zero (f x)))
        (NNRat.add (f x) (rest.foldl (fun acc y => NNRat.add acc (f y)) NNRat.zero)) :=
      NNRat.equiv_trans s2 (NNRat.add_equiv_congr z2 (NNRat.equiv_refl _))
    have hMulCongr : ∀ {u v : NNRat}, NNRat.equiv u v → NNRat.equiv (NNRat.mul c u) (NNRat.mul c v) := by
      intro u v huv
      unfold NNRat.equiv NNRat.mul at *
      dsimp only
      calc
        c.num * u.num * (c.den * v.den) = (c.num * c.den) * (u.num * v.den) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm u.num, ← Nat.mul_assoc]
        _ = (c.num * c.den) * (v.num * u.den) := by rw [huv]
        _ = c.num * v.num * (c.den * u.den) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm c.den, ← Nat.mul_assoc]
    have hDist := NNRat.mul_add_right_equiv (f x)
      (rest.foldl (fun acc y => NNRat.add acc (f y)) NNRat.zero) c
    exact NNRat.equiv_trans hL
      (NNRat.equiv_trans (NNRat.equiv_symm hDist) (NNRat.equiv_symm (hMulCongr hR0)))

/-- Point-mass (Dirac) distribution assigning probability `1` to `a`. -/
def FinDist.pure {A : Type} (a : A) : FinDist A where
  entries := [(a, NNRat.one)]
  sumOne  := rfl

/-- Pushforward of a finite distribution along a deterministic function `f`. -/
def FinDist.map {A B : Type} (f : A → B) (d : FinDist A) : FinDist B where
  entries := d.entries.map (fun p => (f p.1, p.2))
  sumOne  := by
    unfold weightSum at *
    have h : (d.entries.map (fun p => (f p.1, p.2))).foldl (fun acc p => NNRat.add acc p.2) NNRat.zero =
        d.entries.foldl (fun acc p => NNRat.add acc p.2) NNRat.zero := by
      rw [List.foldl_map]
    rw [h]
    exact d.sumOne

private theorem list_length_pos {A : Type} {xs : List A} (hne : xs ≠ []) : 0 < xs.length := by
  cases xs with
  | nil => exact absurd rfl hne
  | cons _ _ => exact Nat.succ_pos _

private theorem weightSum_uniform_aux {A : Type} (xs : List A) (d : Nat) (hd : 0 < d) :
    NNRat.equiv
      ((xs.map (fun x => (x, (⟨1, d, hd⟩ : NNRat)))).foldl (fun acc p => NNRat.add acc p.2) NNRat.zero)
      ⟨xs.length, d, hd⟩ := by
  induction xs with
  | nil =>
    unfold NNRat.equiv NNRat.zero
    simp
  | cons x rest ih =>
    simp only [List.map_cons, List.foldl_cons, List.length_cons]
    have hshift := foldl_add_shift (fun p : A × NNRat => p.2)
      (rest.map (fun y => (y, (⟨1, d, hd⟩ : NNRat))))
      (NNRat.add NNRat.zero ⟨1, d, hd⟩)
    have hz := NNRat.zero_add_equiv ⟨1, d, hd⟩
    have hstep := NNRat.equiv_trans hshift (NNRat.add_equiv_congr hz ih)
    apply NNRat.equiv_trans hstep
    unfold NNRat.equiv NNRat.add
    dsimp only
    rw [Nat.one_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.add_comm]

/-- Uniform finite distribution over any non-empty list `xs`. -/
def FinDist.uniform {A : Type} (xs : List A) (hne : xs ≠ []) : FinDist A where
  entries := xs.map (fun x => (x, ⟨1, xs.length, list_length_pos hne⟩))
  sumOne  := by
    unfold weightSum
    have h := weightSum_uniform_aux xs xs.length (list_length_pos hne)
    apply NNRat.equiv_trans h
    unfold NNRat.equiv NNRat.one
    simp

/-- Exact rational probability `Pr[X ∈ event]` under finite distribution `d`. -/
def probOf {A : Type} (d : FinDist A) (event : A → Bool) : NNRat :=
  d.entries.foldl (fun acc p => NNRat.add acc (if event p.1 then p.2 else NNRat.zero)) NNRat.zero

theorem probOf_map {A B : Type} (f : A → B) (d : FinDist A) (event : B → Bool) :
    probOf (FinDist.map f d) event = probOf d (fun x => event (f x)) := by
  unfold probOf FinDist.map
  rw [List.foldl_map]

theorem probOf_false {A : Type} (d : FinDist A) :
    NNRat.equiv (probOf d (fun _ => false)) NNRat.zero := by
  unfold probOf
  exact foldl_add_zero (fun p : A × NNRat => if false then p.2 else NNRat.zero) d.entries
    (fun _ _ => NNRat.equiv_refl NNRat.zero)

theorem probOf_true {A : Type} (d : FinDist A) :
    NNRat.equiv (probOf d (fun _ => true)) NNRat.one := by
  unfold probOf
  simpa [weightSum] using d.sumOne

theorem probOf_mono {A : Type} (d : FinDist A) (e1 e2 : A → Bool)
    (himp : ∀ x, e1 x = true → e2 x = true) :
    NNRat.le (probOf d e1) (probOf d e2) := by
  unfold probOf
  apply foldl_add_le_congr
  · intro p _
    cases h1 : e1 p.1 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      unfold NNRat.le NNRat.zero
      simp
    | true =>
      have h2 := himp p.1 h1
      simp only [h2, ↓reduceIte]
      exact NNRat.le_refl _
  · exact NNRat.le_refl _

theorem probOf_le_one {A : Type} (d : FinDist A) (event : A → Bool) :
    NNRat.le (probOf d event) NNRat.one :=
  NNRat.le_trans (probOf_mono d event (fun _ => true) (fun _ _ => rfl))
    (NNRat.le_of_equiv (probOf_true d))

theorem probOf_complement {A : Type} (d : FinDist A) (event : A → Bool) :
    NNRat.equiv (NNRat.add (probOf d event) (probOf d (fun x => !event x))) NNRat.one := by
  unfold probOf
  have hsp := foldl_add_split
    (fun p : A × NNRat => if event p.1 then p.2 else NNRat.zero)
    (fun p : A × NNRat => if !event p.1 then p.2 else NNRat.zero)
    d.entries
  apply NNRat.equiv_trans hsp
  have hpt : ∀ (xs : List (A × NNRat)) (acc1 acc2 : NNRat),
      NNRat.equiv acc1 acc2 →
      NNRat.equiv
        (xs.foldl (fun a p => NNRat.add a
          (NNRat.add (if event p.1 then p.2 else NNRat.zero)
                     (if !event p.1 then p.2 else NNRat.zero))) acc1)
        (xs.foldl (fun a p => NNRat.add a p.2) acc2) := by
    intro xs
    induction xs with
    | nil => intro acc1 acc2 h; exact h
    | cons p rest ih =>
      intro acc1 acc2 h
      simp only [List.foldl_cons]
      apply ih
      cases event p.1 with
      | true =>
        simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        exact NNRat.add_equiv_congr h (NNRat.add_zero_equiv p.2)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
        exact NNRat.add_equiv_congr h (NNRat.zero_add_equiv p.2)
  exact NNRat.equiv_trans (hpt d.entries NNRat.zero NNRat.zero (NNRat.equiv_refl _)) d.sumOne

/-- Exact rational expected steps `E_{x ~ d}[stepsFn x]`. -/
def expectedSteps {A : Type} (d : FinDist A) (stepsFn : A → Nat) : NNRat :=
  d.entries.foldl
    (fun acc p => NNRat.add acc (NNRat.mul (NNRat.ofNat (stepsFn p.1)) p.2))
    NNRat.zero

theorem expectedSteps_const {A : Type} (d : FinDist A) (c : Nat) :
    NNRat.equiv (expectedSteps d (fun _ => c)) (NNRat.ofNat c) := by
  unfold expectedSteps
  have hm := foldl_add_mul_const (NNRat.ofNat c) (fun p : A × NNRat => p.2) d.entries
  apply NNRat.equiv_trans hm
  have hs := d.sumOne
  unfold weightSum NNRat.equiv NNRat.mul NNRat.ofNat NNRat.one at *
  dsimp only at *
  simp only [Nat.mul_one, Nat.one_mul] at hs ⊢
  rw [hs]

theorem expectedSteps_mono {A : Type} (d : FinDist A) (f g : A → Nat)
    (hle : ∀ x, f x ≤ g x) :
    NNRat.le (expectedSteps d f) (expectedSteps d g) := by
  unfold expectedSteps
  apply foldl_add_le_congr
  · intro p _
    apply NNRat.mul_le_mul _ (NNRat.le_refl _)
    unfold NNRat.le NNRat.ofNat
    simpa using hle p.1
  · exact NNRat.le_refl _

/-- Randomized algorithm expected-steps bound over an entropy-tape distribution:
    for every admissible input `inp`, `E_{tape ~ tapeD}[stepsOf inp tape] ≤ bound inp`. -/
def ExpectedStepsBound {In : Type}
    (domain : In → Prop)
    (tapeD : FinDist EntropyTape)
    (stepsOf : In → EntropyTape → Nat)
    (bound : In → NNRat) : Prop :=
  ∀ inp, domain inp → NNRat.le (expectedSteps tapeD (stepsOf inp)) (bound inp)

/-- Pointwise exact rational probability mass `Pr[X = a]` under `d`. -/
def massAt {A : Type} [DecidableEq A] (d : FinDist A) (a : A) : NNRat :=
  probOf d (fun x => decide (x = a))

/-- Exact rational Total Variation distance over an explicit finite support list `support`:
    `TV(d1, d2) = (1 / 2) * ∑_{a ∈ support} |Pr[d1 = a] - Pr[d2 = a]|`. -/
def tvDistanceOn {A : Type} [DecidableEq A] (support : List A) (d1 d2 : FinDist A) : NNRat :=
  NNRat.half
    (support.foldl (fun acc a => NNRat.add acc (NNRat.absDiff (massAt d1 a) (massAt d2 a))) NNRat.zero)

/-- Exact rational Total Variation distance `TV(d1, d2)` over the deduplicated union of supports
    of `d1` and `d2` (zero floating-point arithmetic). -/
def tvDistance {A : Type} [DecidableEq A] (d1 d2 : FinDist A) : NNRat :=
  let supp := (d1.entries.map Prod.fst ++ d2.entries.map Prod.fst).eraseDups
  tvDistanceOn supp d1 d2

theorem tvDistanceOn_zero_of_pointwise {A : Type} [DecidableEq A]
    (support : List A) (d1 d2 : FinDist A)
    (heq : ∀ a, NNRat.equiv (massAt d1 a) (massAt d2 a)) :
    NNRat.equiv (tvDistanceOn support d1 d2) NNRat.zero := by
  unfold tvDistanceOn
  apply NNRat.half_zero_of_equiv
  exact foldl_add_zero (fun a => NNRat.absDiff (massAt d1 a) (massAt d2 a)) support
    (fun a _ => NNRat.absDiff_zero_of_equiv (heq a))

theorem tvDistance_zero_of_pointwise {A : Type} [DecidableEq A] (d1 d2 : FinDist A)
    (heq : ∀ a, NNRat.equiv (massAt d1 a) (massAt d2 a)) :
    NNRat.equiv (tvDistance d1 d2) NNRat.zero :=
  tvDistanceOn_zero_of_pointwise _ d1 d2 heq

theorem tvDistance_self {A : Type} [DecidableEq A] (d : FinDist A) :
    NNRat.equiv (tvDistance d d) NNRat.zero :=
  tvDistance_zero_of_pointwise d d (fun a => NNRat.equiv_refl (massAt d a))

theorem tvDistanceOn_symm {A : Type} [DecidableEq A] (support : List A) (d1 d2 : FinDist A) :
    NNRat.equiv (tvDistanceOn support d1 d2) (tvDistanceOn support d2 d1) := by
  unfold tvDistanceOn
  apply NNRat.half_equiv_congr
  have h : ∀ (xs : List A) (acc1 acc2 : NNRat), NNRat.equiv acc1 acc2 →
      NNRat.equiv
        (xs.foldl (fun acc a => NNRat.add acc (NNRat.absDiff (massAt d1 a) (massAt d2 a))) acc1)
        (xs.foldl (fun acc a => NNRat.add acc (NNRat.absDiff (massAt d2 a) (massAt d1 a))) acc2) := by
    intro xs
    induction xs with
    | nil => intro acc1 acc2 hacc; exact hacc
    | cons a rest ih =>
      intro acc1 acc2 hacc
      simp only [List.foldl_cons]
      exact ih _ _ (NNRat.add_equiv_congr hacc (NNRat.absDiff_comm_equiv _ _))
  exact h support NNRat.zero NNRat.zero (NNRat.equiv_refl _)

/-! ============================================================================
    Core #6: Trace-Emitting Constant-Time Execution & All 7 Hyperproperties
    ============================================================================ -/

/-- Side-channel observation emitted by a single RV64IM architectural step:
    fetched program counter, effective memory address (if load/store), and per-step `CostVec`. -/
structure ObsEvent where
  pc      : U64
  memAddr : Option U64
  cost    : CostVec
  deriving DecidableEq, BEq, Repr

/-- Effective memory address accessed by a decoded RV64IM load or store at state `st`,
    reusing `Wrela.Constitution.instrReadFootprint` / `instrWriteFootprint`. -/
def instrMemAddr (st : MachineState) (i : Instr) : Option U64 :=
  match instrReadFootprint st i with
  | some (addr, _) => some addr
  | none =>
    match instrWriteFootprint st i with
    | some (addr, _) => some addr
    | none => none

/-- Thin trace-emitting execution wrapper directly over `Wrela.Isa.Rv64.step`
    (does NOT duplicate `execInstr`). -/
def stepWithObs (st : MachineState) : Option (MachineState × ObsEvent) :=
  match step st with
  | none => none
  | some st' =>
    let obs : ObsEvent :=
      match st.code st.pc with
      | some w =>
        match decode w with
        | some i => { pc := st.pc, memAddr := instrMemAddr st i, cost := instrCost i }
        | none   => { pc := st.pc, memAddr := none, cost := CostVec.zero }
      | none =>
        { pc := st.pc, memAddr := none, cost := CostVec.zero }
    some (st', obs)

/-- Multi-step trace-emitting execution directly over `stepWithObs`. -/
def stepNWithObs : Nat → MachineState → Option (MachineState × List ObsEvent)
  | 0, st => some (st, [])
  | n + 1, st =>
    match stepWithObs st with
    | none => none
    | some (st1, ev) =>
      match stepNWithObs n st1 with
      | none => none
      | some (st', tr) => some (st', ev :: tr)

/-- Total `CostVec` accumulated across an observation trace. -/
def traceCost (tr : List ObsEvent) : CostVec :=
  tr.foldl (fun acc ev => acc + ev.cost) CostVec.zero

theorem traceCost_cons (ev : ObsEvent) (tr : List ObsEvent) :
    traceCost (ev :: tr) = ev.cost + traceCost tr := by
  unfold traceCost
  suffices ∀ (xs : List ObsEvent) (acc : CostVec),
      xs.foldl (fun a e => a + e.cost) acc = acc + xs.foldl (fun a e => a + e.cost) CostVec.zero by
    simp only [List.foldl_cons, CostVec.zero_add]
    exact this tr ev.cost
  intro xs
  induction xs with
  | nil => intro acc; simp
  | cons x rest ih =>
    intro acc
    simp only [List.foldl_cons, CostVec.zero_add]
    rw [ih (acc + x.cost), ih x.cost, CostVec.add_assoc]

/-- Single-step equivalence: forgetting the `ObsEvent` from `stepWithObs` recovers `step` verbatim. -/
theorem stepWithObs_fst_eq_step (st : MachineState) :
    (stepWithObs st).map Prod.fst = step st := by
  unfold stepWithObs
  cases step st <;> rfl

/-- Multi-step equivalence: forgetting the `ObsEvent` trace from `stepNWithObs` recovers `stepN` verbatim. -/
theorem stepNWithObs_fst_eq_stepN (n : Nat) (st : MachineState) :
    (stepNWithObs n st).map Prod.fst = stepN n st := by
  induction n generalizing st with
  | zero => rfl
  | succ n ih =>
    unfold stepNWithObs stepN
    have h1 := stepWithObs_fst_eq_step st
    cases hobs : stepWithObs st with
    | none =>
      rw [hobs] at h1
      simp only [Option.map_none] at h1
      rw [← h1]
      rfl
    | some p =>
      rcases p with ⟨st1, ev⟩
      rw [hobs] at h1
      simp only [Option.map_some] at h1
      rw [← h1]
      dsimp only
      have ih1 := ih st1
      cases hrest : stepNWithObs n st1 with
      | none =>
        rw [hrest] at ih1
        simpa using ih1
      | some p2 =>
        rcases p2 with ⟨st', tr⟩
        rw [hrest] at ih1
        simpa using ih1

theorem stepWithObs_decode {st st' : MachineState} {w : InstWord} {i : Instr} {ev : ObsEvent}
    (hfetch : st.code st.pc = some w)
    (hdec : decode w = some i)
    (hstep : stepWithObs st = some (st', ev)) :
    step st = some st' ∧
    ev = { pc := st.pc, memAddr := instrMemAddr st i, cost := instrCost i } := by
  unfold stepWithObs at hstep
  cases hs : step st with
  | none => simp [hs] at hstep
  | some s1 =>
    simp only [hs, hfetch, hdec, Option.some.injEq, Prod.mk.injEq] at hstep
    obtain ⟨rfl, rfl⟩ := hstep
    exact ⟨rfl, rfl⟩

theorem stepWithObs_cost {st st' : MachineState} {ev : ObsEvent}
    (h : stepWithObs st = some (st', ev)) :
    st'.cost = st.cost + ev.cost := by
  unfold stepWithObs at h
  cases hs : step st with
  | none => simp [hs] at h
  | some s1 =>
    have hstepEq : step st = some s1 := hs
    unfold step at hs
    cases hf : st.code st.pc with
    | none => simp [hf] at hs
    | some w =>
      simp only [hf] at hs
      cases hd : decode w with
      | none => simp [hd] at hs
      | some i =>
        simp only [hd] at hs
        cases he : execInstr st i with
        | none => simp [he] at hs
        | some s0 =>
          simp only [he, Option.some.injEq] at hs
          subst hs
          simp only [hstepEq, hf, hd, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp [execInstr_cost he]

theorem stepNWithObs_length {n : Nat} {st st' : MachineState} {tr : List ObsEvent}
    (h : stepNWithObs n st = some (st', tr)) : tr.length = n := by
  induction n generalizing st tr with
  | zero =>
    simp only [stepNWithObs, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    rfl
  | succ n ih =>
    unfold stepNWithObs at h
    cases h1 : stepWithObs st with
    | none => simp [h1] at h
    | some p1 =>
      rcases p1 with ⟨st1, ev⟩
      simp only [h1] at h
      cases h2 : stepNWithObs n st1 with
      | none => simp [h2] at h
      | some p2 =>
        rcases p2 with ⟨st2, tr2⟩
        simp only [h2, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp [ih h2]

/-- Total architectural cost accumulated during `stepNWithObs` equals `st.cost + traceCost tr`. -/
theorem stepNWithObs_cost_eq {n : Nat} {st st' : MachineState} {tr : List ObsEvent}
    (h : stepNWithObs n st = some (st', tr)) :
    st'.cost = st.cost + traceCost tr := by
  induction n generalizing st tr with
  | zero =>
    simp only [stepNWithObs, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [traceCost]
  | succ n ih =>
    unfold stepNWithObs at h
    cases h1 : stepWithObs st with
    | none => simp [h1] at h
    | some p1 =>
      rcases p1 with ⟨st1, ev⟩
      simp only [h1] at h
      cases h2 : stepNWithObs n st1 with
      | none => simp [h2] at h
      | some p2 =>
        rcases p2 with ⟨st2, tr2⟩
        simp only [h2, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [ih h2, stepWithObs_cost h1, traceCost_cons, CostVec.add_assoc]

/-- Observable outcome of a single execution: public output, full `ObsEvent` side-channel trace,
    and total 4-axis `CostVec`. -/
structure RunOutcome (PubOut : Type) where
  pubOut : PubOut
  trace  : List ObsEvent
  cost   : CostVec
  deriving DecidableEq, BEq, Repr

/-- Execution relation connecting an input `inp` to its RV64IM halted `RunOutcome` via `stepNWithObs`. -/
def Rv64RunOutcome {In PubOut : Type}
    (initSt : In → MachineState) (haltAddr : U64) (extractPub : MachineState → PubOut)
    (inp : In) (out : RunOutcome PubOut) : Prop :=
  ∃ steps s',
    stepNWithObs steps (initSt inp) = some (s', out.trace) ∧
    s'.pc = haltAddr ∧
    out.pubOut = extractPub s' ∧
    out.cost = s'.cost

/-! ### The 7 Roadmap Hyperproperties (2-Run Quantification) -/

/-- **Hyperproperty #1 (`ConstantTimeNI`):**
    For any two secret-varying inputs agreeing on public inputs (`publicEq in1 in2`),
    both runs produce identical public outputs, identical `ObsEvent` traces
    (every PC, every memory address, every step's `CostVec`), and identical total `CostVec`. -/
def ConstantTimeNI {In PubOut : Type}
    (publicEq : In → In → Prop)
    (runRel : In → RunOutcome PubOut → Prop) : Prop :=
  ∀ in1 in2 out1 out2,
    publicEq in1 in2 →
    runRel in1 out1 →
    runRel in2 out2 →
    out1.pubOut = out2.pubOut ∧
    out1.trace = out2.trace ∧
    out1.cost = out2.cost

/-- **Hyperproperty #2 (`DeclassifyingNI`):**
    For any two runs agreeing on public inputs (`publicEq in1 in2`) AND on the explicit
    declassification projection (`declassifyFn in1 = declassifyFn in2`), both runs produce
    identical public outputs, identical `ObsEvent` traces, and identical total `CostVec`. -/
def DeclassifyingNI {In PubOut Decl : Type}
    (publicEq : In → In → Prop)
    (declassifyFn : In → Decl)
    (runRel : In → RunOutcome PubOut → Prop) : Prop :=
  ∀ in1 in2 out1 out2,
    publicEq in1 in2 →
    declassifyFn in1 = declassifyFn in2 →
    runRel in1 out1 →
    runRel in2 out2 →
    out1.pubOut = out2.pubOut ∧
    out1.trace = out2.trace ∧
    out1.cost = out2.cost

/-- Strict constant-time non-interference is the special case of declassifying NI with
    constant/unit declassification. -/
theorem constantTimeNI_iff_declassifyingNI_unit {In PubOut : Type}
    (publicEq : In → In → Prop) (runRel : In → RunOutcome PubOut → Prop) :
    ConstantTimeNI publicEq runRel ↔
      DeclassifyingNI publicEq (fun _ => ()) runRel := by
  constructor
  · intro h in1 in2 out1 out2 hpub _ r1 r2
    exact h in1 in2 out1 out2 hpub r1 r2
  · intro h in1 in2 out1 out2 hpub r1 r2
    exact h in1 in2 out1 out2 hpub rfl r1 r2

/-- **Hyperproperty #3 (`DiffPrivate`):**
    Exact rational multiplicative differential privacy bound over a finite entropy-tape
    distribution (`Pr[M(db1) ∈ S] ≤ expBound(epsNum / epsDen) * Pr[M(db2) ∈ S]`). -/
def DiffPrivate {In Out : Type}
    (adj : In → In → Prop)
    (epsNum epsDen : Nat) (hDen : 0 < epsDen)
    (tapeD : FinDist EntropyTape)
    (mech : In → EntropyTape → Out) : Prop :=
  ∀ db1 db2 (S : Out → Bool),
    adj db1 db2 →
    NNRat.le
      (probOf (FinDist.map (mech db1) tapeD) S)
      (NNRat.mul (expBound epsNum epsDen hDen) (probOf (FinDist.map (mech db2) tapeD) S))

/-- Post-processing immunity of `DiffPrivate`: composing any differentially private
    mechanism with an arbitrary deterministic function preserves exact `(epsNum, epsDen)` privacy. -/
theorem diffPrivate_postProcessing {In Out Out' : Type}
    {adj : In → In → Prop} {epsNum epsDen : Nat} {hDen : 0 < epsDen}
    {tapeD : FinDist EntropyTape} {mech : In → EntropyTape → Out}
    (hdp : DiffPrivate adj epsNum epsDen hDen tapeD mech)
    (post : Out → Out') :
    DiffPrivate adj epsNum epsDen hDen tapeD (fun x t => post (mech x t)) := by
  intro db1 db2 S hadj
  rw [probOf_map, probOf_map]
  have h := hdp db1 db2 (fun y => S (post y)) hadj
  rwa [probOf_map, probOf_map] at h

/-- **Hyperproperty #4 (`LipschitzStable`):**
    Output perturbation is bounded by `L` times input perturbation (`dist (f x1) (f x2) ≤ L * dist x1 x2`). -/
def LipschitzStable {In Out : Type}
    (distIn : In → In → Nat) (distOut : Out → Out → Nat)
    (L : Nat) (f : In → Out) : Prop :=
  ∀ x1 x2, distOut (f x1) (f x2) ≤ L * distIn x1 x2

/-- Composition of an `L1`-Lipschitz function with an `L2`-Lipschitz function is `(L1 * L2)`-Lipschitz. -/
theorem lipschitzStable_comp {A B C : Type}
    {dA : A → A → Nat} {dB : B → B → Nat} {dC : C → C → Nat}
    {L1 L2 : Nat} {f : A → B} {g : B → C}
    (hf : LipschitzStable dA dB L1 f) (hg : LipschitzStable dB dC L2 g) :
    LipschitzStable dA dC (L2 * L1) (fun x => g (f x)) := by
  intro x1 x2
  calc
    dC (g (f x1)) (g (f x2)) ≤ L2 * dB (f x1) (f x2) := hg (f x1) (f x2)
    _ ≤ L2 * (L1 * dA x1 x2) := Nat.mul_le_mul_left L2 (hf x1 x2)
    _ = (L2 * L1) * dA x1 x2 := (Nat.mul_assoc L2 L1 _).symm

/-- **Hyperproperty #5a (`EpistemicKnows`):**
    In run `r`, an agent with observation function `obs` knows `phi` iff `phi` holds
    in every run `r'` indistinguishable under `obs` (`∀ r', obs r' = obs r → phi r'`). -/
def EpistemicKnows {Run Obs : Type} (obs : Run → Obs) (phi : Run → Prop) (r : Run) : Prop :=
  ∀ r', obs r' = obs r → phi r'

/-- S5 Truth Axiom (T): whatever an agent knows is true in the actual run. -/
theorem epistemicKnows_truth {Run Obs : Type} {obs : Run → Obs} {phi : Run → Prop} {r : Run}
    (hk : EpistemicKnows obs phi r) : phi r :=
  hk r rfl

/-- S5 Distribution Axiom (K): knowledge distributes over implication. -/
theorem epistemicKnows_K {Run Obs : Type} {obs : Run → Obs} {phi psi : Run → Prop} {r : Run}
    (himp : EpistemicKnows obs (fun r' => phi r' → psi r') r)
    (hphi : EpistemicKnows obs phi r) :
    EpistemicKnows obs psi r :=
  fun r' heq => himp r' heq (hphi r' heq)

/-- S5 Positive Introspection Axiom (4): if an agent knows `phi`, it knows that it knows `phi`. -/
theorem epistemicKnows_posIntro {Run Obs : Type} {obs : Run → Obs} {phi : Run → Prop} {r : Run}
    (hk : EpistemicKnows obs phi r) :
    EpistemicKnows obs (EpistemicKnows obs phi) r :=
  fun _ h1 r'' h2 => hk r'' (h2.trans h1)

/-- S5 Negative Introspection Axiom (5): if an agent does not know `phi`, it knows it does not know `phi`. -/
theorem epistemicKnows_negIntro {Run Obs : Type} {obs : Run → Obs} {phi : Run → Prop} {r : Run}
    (hnk : ¬ EpistemicKnows obs phi r) :
    EpistemicKnows obs (fun r' => ¬ EpistemicKnows obs phi r') r :=
  fun _ h1 hk' => hnk (fun r'' h2 => hk' r'' (h2.trans h1.symm))

/-- Everyone in group `Agent` knows `phi` at run `r`. -/
def EveryoneKnows {Agent Run Obs : Type}
    (obs : Agent → Run → Obs) (phi : Run → Prop) (r : Run) : Prop :=
  ∀ a : Agent, EpistemicKnows (obs a) phi r

/-- `k`-fold iterated mutual knowledge `E^k(phi)` across group `Agent`. -/
def IteratedKnows {Agent Run Obs : Type}
    (obs : Agent → Run → Obs) : Nat → (Run → Prop) → Run → Prop
  | 0,     phi, r => phi r
  | k + 1, phi, r => EveryoneKnows obs (IteratedKnows obs k phi) r

/-- **Hyperproperty #5b (`CommonKnowledge`):**
    `phi` is common knowledge among group `Agent` at run `r` iff `phi` holds and
    every finite level of iterated mutual knowledge `E^k(phi)` holds (`∀ k, E^k(phi)`). -/
def CommonKnowledge {Agent Run Obs : Type}
    (obs : Agent → Run → Obs) (phi : Run → Prop) (r : Run) : Prop :=
  ∀ k : Nat, IteratedKnows obs k phi r

theorem commonKnowledge_truth {Agent Run Obs : Type}
    {obs : Agent → Run → Obs} {phi : Run → Prop} {r : Run}
    (hck : CommonKnowledge obs phi r) : phi r :=
  hck 0

theorem commonKnowledge_fixedPoint {Agent Run Obs : Type}
    {obs : Agent → Run → Obs} {phi : Run → Prop} {r : Run}
    (hck : CommonKnowledge obs phi r) :
    EveryoneKnows obs (CommonKnowledge obs phi) r :=
  fun a r' heq k => hck (k + 1) a r' heq

/-- **Hyperproperty #6 (`DeterministicSpec`):**
    2-run determinism: any two valid outputs for the same input must coincide. -/
def DeterministicSpec {In Out : Type} (rel : In → Out → Prop) : Prop :=
  ∀ x y1 y2, rel x y1 → rel x y2 → y1 = y2

/-- Every deterministic Wrela machine specification (`machineIsDet d = true`) satisfies `DeterministicSpec`. -/
theorem machineIsDet_implies_deterministicSpec (d : MachineSpecDef) (hdet : machineIsDet d = true) :
    DeterministicSpec (fun (inp : List U64 × U64 × U64 × U64 × U64) (out : MachineOutput) =>
      denoteMachineValid d inp.1 inp.2.1 inp.2.2.1 inp.2.2.2.1 inp.2.2.2.2 out) := by
  intro inp out1 out2 h1 h2
  rw [denoteMachineValid_iff_det d _ _ _ _ _ out1 hdet] at h1
  rw [denoteMachineValid_iff_det d _ _ _ _ _ out2 hdet] at h2
  exact h1.trans h2.symm

/-- Every deterministic Wrela composition specification (`composeIsDet d = true`) satisfies `DeterministicSpec`. -/
theorem composeIsDet_implies_deterministicSpec (d : ComposeSpecDef) (hdet : composeIsDet d = true) :
    DeterministicSpec (fun (inp : List U64 × U64 × U64 × U64 × U64) (out : MachineOutput) =>
      denoteComposeValid d inp.1 inp.2.1 inp.2.2.1 inp.2.2.2.1 inp.2.2.2.2 out) := by
  intro inp out1 out2 h1 h2
  rw [denoteComposeValid_iff_det d _ _ _ _ _ out1 hdet] at h1
  rw [denoteComposeValid_iff_det d _ _ _ _ _ out2 hdet] at h2
  exact h1.trans h2.symm

/-- **Hyperproperty #7 (`ZkWitnessHiding`):**
    Zero-knowledge witness hiding: for any public statement `stmt` and any two valid witnesses
    `w1, w2` satisfying `rel stmt w1` and `rel stmt w2`, the verifier's view distribution over
    the prover's entropy tape assigns identical exact rational probability to every view `v`. -/
def ZkWitnessHiding {Stmt Wit View : Type} [DecidableEq View]
    (rel : Stmt → Wit → Prop)
    (tapeD : FinDist EntropyTape)
    (verifierView : Stmt → Wit → EntropyTape → View) : Prop :=
  ∀ stmt w1 w2,
    rel stmt w1 →
    rel stmt w2 →
    ∀ v : View,
      NNRat.equiv
        (massAt (FinDist.map (verifierView stmt w1) tapeD) v)
        (massAt (FinDist.map (verifierView stmt w2) tapeD) v)

/-- Any `ZkWitnessHiding` protocol has exact Total Variation distance `0` between verifier views
    generated from any two valid witnesses `w1, w2`. -/
theorem zkWitnessHiding_implies_tvZero {Stmt Wit View : Type} [DecidableEq View]
    {rel : Stmt → Wit → Prop} {tapeD : FinDist EntropyTape}
    {verifierView : Stmt → Wit → EntropyTape → View}
    (hzk : ZkWitnessHiding rel tapeD verifierView)
    {stmt : Stmt} {w1 w2 : Wit} (hw1 : rel stmt w1) (hw2 : rel stmt w2) :
    NNRat.equiv
      (tvDistance (FinDist.map (verifierView stmt w1) tapeD)
                  (FinDist.map (verifierView stmt w2) tapeD))
      NNRat.zero :=
  tvDistance_zero_of_pointwise _ _ (hzk stmt w1 w2 hw1 hw2)

/-! ### Concrete Proved Examples & Counterexamples for Core #6 -/

/-- Branchless constant-time RV64IM binary: returns public register `x11` while ignoring
    secret register `x12` (`ADDI x10, x11, 0; JALR x0, x1, 0`). -/
def ctConstTimeProg : List InstWord :=
  [encode (.ADDI .x10 .x11 0#12), encode (.JALR .x0 .x1 0#12)]

/-- Secret-branching leaky RV64IM binary: branches on secret register `x12`
    (`BEQ x12, x0, +8; ADDI x10, x10, 1; JALR x0, x1, 0`). -/
def leakyBranchProg : List InstWord :=
  [encode (.BEQ .x12 .x0 8#13),
   encode (.ADDI .x10 .x10 1#12),
   encode (.JALR .x0 .x1 0#12)]

/-- Initial RV64IM state carrying a `(publicWord, secretWord)` pair in `(x11, x12)`. -/
def initPubSecState (prog : List InstWord) (pubSec : U64 × U64) : MachineState :=
  { regs := fun r => match r with
      | .x1  => HALT_ADDR
      | .x11 => pubSec.1
      | .x12 => pubSec.2
      | _    => 0#64
    mem  := fun _ => 0#8
    code := loadWords CODE_BASE prog
    pc   := CODE_BASE
    cost := CostVec.zero }

theorem stepWithObs_of_encode {st st' : MachineState} {i : Instr}
    (hfetch : st.code st.pc = some (encode i))
    (hv : i.validEncoding)
    (hstep : step st = some st') :
    stepWithObs st = some (st', { pc := st.pc, memAddr := instrMemAddr st i, cost := instrCost i }) := by
  unfold stepWithObs
  rw [hstep]
  dsimp only
  rw [hfetch]
  dsimp only
  rw [decode_encode i hv]

theorem stepNWithObs_add (m n : Nat) (s : MachineState) :
    stepNWithObs (m + n) s =
      (stepNWithObs m s).bind (fun p =>
        (stepNWithObs n p.1).map (fun q => (q.1, p.2 ++ q.2))) := by
  induction m generalizing s with
  | zero =>
    simp only [Nat.zero_add, stepNWithObs, Option.bind_some, List.nil_append]
    cases stepNWithObs n s <;> rfl
  | succ m ih =>
    rw [Nat.succ_add]
    conv => lhs; unfold stepNWithObs
    conv => rhs; arg 1; unfold stepNWithObs
    cases h1 : stepWithObs s with
    | none => rfl
    | some p1 =>
      dsimp only
      rw [ih p1.1]
      cases h2 : stepNWithObs m p1.1 with
      | none => rfl
      | some p2 =>
        dsimp only
        cases h3 : stepNWithObs n p2.1 <;> simp [h3]

private theorem ctConstTimeProg_run (pub sec : U64) :
    stepNWithObs 2 (initPubSecState ctConstTimeProg (pub, sec)) =
      some ((((initPubSecState ctConstTimeProg (pub, sec))
                |>.setReg .x10 (pub + 0#64)
                |>.setPC (CODE_BASE + 4#64)
                |>.addCost { alu := 1 })
                |>.setReg .x0 ((CODE_BASE + 4#64) + 4#64)
                |>.setPC (HALT_ADDR &&& 0xfffffffffffffffe#64)
                |>.addCost { branch := 1 }),
            [{ pc := CODE_BASE, memAddr := none, cost := { alu := 1 } },
             { pc := CODE_BASE + 4#64, memAddr := none, cost := { branch := 1 } }]) := by
  have hcode0 : (initPubSecState ctConstTimeProg (pub, sec)).code CODE_BASE =
      some (encode (.ADDI .x10 .x11 0#12)) := by
    simpa [initPubSecState, ctConstTimeProg] using
      loadWords_at CODE_BASE ctConstTimeProg 0 (by decide)
  have hcode1 : (initPubSecState ctConstTimeProg (pub, sec)).code (CODE_BASE + 4#64) =
      some (encode (.JALR .x0 .x1 0#12)) := by
    simpa [initPubSecState, ctConstTimeProg] using
      loadWords_at CODE_BASE ctConstTimeProg 1 (by decide)
  have hstep0 : step (initPubSecState ctConstTimeProg (pub, sec)) =
      some (((initPubSecState ctConstTimeProg (pub, sec)).setReg .x10 (pub + 0#64)
              |>.setPC (CODE_BASE + 4#64)).addCost { alu := 1 }) := by
    have hs := step_ADDI (initPubSecState ctConstTimeProg (pub, sec)) .x10 .x11 0#12 hcode0
    simpa [initPubSecState, MachineState.getReg] using hs
  have hobs0 : stepWithObs (initPubSecState ctConstTimeProg (pub, sec)) =
      some ((((initPubSecState ctConstTimeProg (pub, sec)).setReg .x10 (pub + 0#64)
              |>.setPC (CODE_BASE + 4#64)).addCost { alu := 1 }),
            { pc := CODE_BASE, memAddr := none, cost := { alu := 1 } }) :=
    stepWithObs_of_encode hcode0 trivial hstep0
  let s1 := (((initPubSecState ctConstTimeProg (pub, sec)).setReg .x10 (pub + 0#64)
              |>.setPC (CODE_BASE + 4#64)).addCost { alu := 1 })
  have hs1code : s1.code s1.pc = some (encode (.JALR .x0 .x1 0#12)) := by
    simpa [s1] using hcode1
  have hs1x1 : s1.getReg .x1 = HALT_ADDR := by
    simp [s1, initPubSecState, MachineState.getReg, MachineState.setReg]
  have halign : isAlignedPC ((s1.getReg .x1 + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64) = true := by
    rw [hs1x1]; decide
  have hstep1 : step s1 =
      some (((s1.setReg .x0 ((CODE_BASE + 4#64) + 4#64)).setPC (HALT_ADDR &&& 0xfffffffffffffffe#64)).addCost { branch := 1 }) := by
    have hs := step_JALR s1 .x0 .x1 0#12 hs1code halign
    have hpc1 : s1.pc = CODE_BASE + 4#64 := rfl
    have hse0 : BitVec.signExtend 64 0#12 = 0#64 := by decide
    have hadd0 : HALT_ADDR + 0#64 = HALT_ADDR := by decide
    rw [hs1x1, hpc1, hse0, hadd0] at hs
    exact hs
  have hobs1 : stepWithObs s1 =
      some ((((s1.setReg .x0 ((CODE_BASE + 4#64) + 4#64)).setPC (HALT_ADDR &&& 0xfffffffffffffffe#64)).addCost { branch := 1 }),
            { pc := CODE_BASE + 4#64, memAddr := none, cost := { branch := 1 } }) :=
    stepWithObs_of_encode hs1code trivial hstep1
  unfold stepNWithObs
  rw [hobs0]
  dsimp only
  unfold stepNWithObs
  rw [hobs1]
  rfl

private theorem ctConstTimeProg_halted_no_step (pub sec : U64) :
    let s2 := (((initPubSecState ctConstTimeProg (pub, sec))
                |>.setReg .x10 (pub + 0#64)
                |>.setPC (CODE_BASE + 4#64)
                |>.addCost { alu := 1 })
                |>.setReg .x0 ((CODE_BASE + 4#64) + 4#64)
                |>.setPC (HALT_ADDR &&& 0xfffffffffffffffe#64)
                |>.addCost { branch := 1 })
    stepWithObs s2 = none := by
  intro s2
  unfold stepWithObs step
  have hpc : s2.pc = HALT_ADDR := by
    change (HALT_ADDR &&& 0xfffffffffffffffe#64) = HALT_ADDR
    decide
  have hnone : s2.code s2.pc = none := by
    rw [hpc]
    change loadWords CODE_BASE ctConstTimeProg HALT_ADDR = none
    decide
  simp [hnone]

private theorem ctConstTimeProg_unique_halt (pub sec : U64) (steps : Nat) (s' : MachineState)
    (tr : List ObsEvent)
    (hrun : stepNWithObs steps (initPubSecState ctConstTimeProg (pub, sec)) = some (s', tr))
    (hhalt : s'.pc = HALT_ADDR) :
    steps = 2 ∧
    s'.getReg .x10 = pub ∧
    tr = [{ pc := CODE_BASE, memAddr := none, cost := { alu := 1 } },
          { pc := CODE_BASE + 4#64, memAddr := none, cost := { branch := 1 } }] ∧
    s'.cost = { alu := 1, mem := 0, branch := 1, mulDiv := 0 } := by
  have hrun2 := ctConstTimeProg_run pub sec
  match steps with
  | 0 =>
    simp only [stepNWithObs, Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, _⟩ := hrun
    have hne : CODE_BASE ≠ HALT_ADDR := by decide
    exact absurd hhalt hne
  | 1 =>
    unfold stepNWithObs at hrun
    have hcode0 : (initPubSecState ctConstTimeProg (pub, sec)).code CODE_BASE =
        some (encode (.ADDI .x10 .x11 0#12)) := by
      simpa [initPubSecState, ctConstTimeProg] using
        loadWords_at CODE_BASE ctConstTimeProg 0 (by decide)
    have hstep0 : step (initPubSecState ctConstTimeProg (pub, sec)) =
        some (((initPubSecState ctConstTimeProg (pub, sec)).setReg .x10 (pub + 0#64)
                |>.setPC (CODE_BASE + 4#64)).addCost { alu := 1 }) := by
      have hs := step_ADDI (initPubSecState ctConstTimeProg (pub, sec)) .x10 .x11 0#12 hcode0
      simpa [initPubSecState, MachineState.getReg] using hs
    have hobs0 : stepWithObs (initPubSecState ctConstTimeProg (pub, sec)) =
        some ((((initPubSecState ctConstTimeProg (pub, sec)).setReg .x10 (pub + 0#64)
                |>.setPC (CODE_BASE + 4#64)).addCost { alu := 1 }),
              { pc := CODE_BASE, memAddr := none, cost := { alu := 1 } }) :=
      stepWithObs_of_encode hcode0 trivial hstep0
    rw [hobs0] at hrun
    simp only [stepNWithObs, Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, _⟩ := hrun
    have hne : CODE_BASE + 4#64 ≠ HALT_ADDR := by decide
    exact absurd hhalt hne
  | 2 =>
    rw [hrun2, Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    refine ⟨rfl, ?_, rfl, ?_⟩
    · simp [MachineState.getReg, MachineState.setReg, initPubSecState]
    · rfl
  | k + 3 =>
    have hk : k + 3 = 2 + (k + 1) := by omega
    rw [hk, stepNWithObs_add, hrun2] at hrun
    simp only [Option.bind_some] at hrun
    unfold stepNWithObs at hrun
    rw [ctConstTimeProg_halted_no_step pub sec] at hrun
    simp at hrun

/-- Proved concrete RV64IM constant-time non-interference theorem: `ctConstTimeProg` leaks
    zero secret bits via output, PC trace, memory address trace, or `CostVec`. -/
theorem ctConstTimeProg_constantTimeNI :
    ConstantTimeNI
      (fun (a b : U64 × U64) => a.1 = b.1)
      (Rv64RunOutcome (initPubSecState ctConstTimeProg) HALT_ADDR (fun s => s.getReg .x10)) := by
  intro in1 in2 out1 out2 hpub ⟨st1, s1, hr1, hh1, ho1, hc1⟩ ⟨st2, s2, hr2, hh2, ho2, hc2⟩
  obtain ⟨_, hx1, htr1, hcost1⟩ := ctConstTimeProg_unique_halt in1.1 in1.2 st1 s1 out1.trace hr1 hh1
  obtain ⟨_, hx2, htr2, hcost2⟩ := ctConstTimeProg_unique_halt in2.1 in2.2 st2 s2 out2.trace hr2 hh2
  dsimp only at ho1 ho2
  exact ⟨by rw [ho1, ho2, hx1, hx2, hpub],
         htr1.trans htr2.symm,
         by rw [hc1, hc2, hcost1, hcost2]⟩

/-- Proved concrete RV64IM side-channel counterexample: `leakyBranchProg` violates `ConstantTimeNI`
    because branching on secret `x12` changes both the `ObsEvent` trace and total `CostVec`. -/
theorem leakyBranchProg_not_constantTimeNI :
    ¬ ConstantTimeNI
      (fun (a b : U64 × U64) => a.1 = b.1)
      (Rv64RunOutcome (initPubSecState leakyBranchProg) HALT_ADDR (fun s => s.getReg .x10)) := by
  intro hct
  have hbeqValid : (Instr.BEQ .x12 .x0 8#13).validEncoding := by
    change (8#13 : BitVec 13).toNat % 2 = 0
    decide
  -- Secret = 0 takes BEQ (+8 -> JALR): 2 steps, cost = { branch := 2 }
  -- Secret = 1 falls through BEQ -> ADDI -> JALR: 3 steps, cost = { alu := 1, branch := 2 }
  have hrun0 : ∃ s0,
      stepNWithObs 2 (initPubSecState leakyBranchProg (0#64, 0#64)) =
        some (s0, [{ pc := CODE_BASE, memAddr := none, cost := { branch := 1 } },
                   { pc := CODE_BASE + 8#64, memAddr := none, cost := { branch := 1 } }]) ∧
      s0.pc = HALT_ADDR ∧ s0.cost = { alu := 0, mem := 0, branch := 2, mulDiv := 0 } := by
    have hc0 : (initPubSecState leakyBranchProg (0#64, 0#64)).code CODE_BASE =
        some (encode (.BEQ .x12 .x0 8#13)) := by
      simpa [initPubSecState, leakyBranchProg] using
        loadWords_at CODE_BASE leakyBranchProg 0 (by decide)
    have hc2 : (initPubSecState leakyBranchProg (0#64, 0#64)).code (CODE_BASE + 8#64) =
        some (encode (.JALR .x0 .x1 0#12)) := by
      simpa [initPubSecState, leakyBranchProg] using
        loadWords_at CODE_BASE leakyBranchProg 2 (by decide)
    have hs0 := step_BEQ (initPubSecState leakyBranchProg (0#64, 0#64)) .x12 .x0 8#13 hc0
      (by decide) (fun _ => by decide)
    have hcond0 : ((initPubSecState leakyBranchProg (0#64, 0#64)).getReg .x12 ==
                   (initPubSecState leakyBranchProg (0#64, 0#64)).getReg .x0) = true := by
      simp [initPubSecState, MachineState.getReg]
    have hse8 : BitVec.signExtend 64 8#13 = 8#64 := by decide
    simp only [hcond0, ↓reduceIte, hse8] at hs0
    have hobs0 : stepWithObs (initPubSecState leakyBranchProg (0#64, 0#64)) =
        some (((initPubSecState leakyBranchProg (0#64, 0#64)).setPC (CODE_BASE + 8#64)).addCost { branch := 1 },
              { pc := CODE_BASE, memAddr := none, cost := { branch := 1 } }) :=
      stepWithObs_of_encode hc0 hbeqValid hs0
    let s1 := ((initPubSecState leakyBranchProg (0#64, 0#64)).setPC (CODE_BASE + 8#64)).addCost { branch := 1 }
    have hs1c : s1.code s1.pc = some (encode (.JALR .x0 .x1 0#12)) := by simpa [s1] using hc2
    have hs1x1 : s1.getReg .x1 = HALT_ADDR := by simp [s1, initPubSecState, MachineState.getReg]
    have halign : isAlignedPC ((s1.getReg .x1 + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64) = true := by
      rw [hs1x1]; decide
    have hs1 := step_JALR s1 .x0 .x1 0#12 hs1c halign
    let sEnd0 := ((s1.setReg .x0 (s1.pc + 4#64)).setPC ((s1.getReg .x1 + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64)).addCost { branch := 1 }
    have hobs1 : stepWithObs s1 =
        some (sEnd0, { pc := CODE_BASE + 8#64, memAddr := none, cost := { branch := 1 } }) :=
      stepWithObs_of_encode hs1c trivial hs1
    refine ⟨sEnd0, ?_, ?_, rfl⟩
    · unfold stepNWithObs; rw [hobs0]; dsimp only
      unfold stepNWithObs; rw [hobs1]; rfl
    · simp only [sEnd0, MachineState.pc_addCost, MachineState.pc_setPC, hs1x1]; decide
  have hrun1 : ∃ s1f,
      stepNWithObs 3 (initPubSecState leakyBranchProg (0#64, 1#64)) =
        some (s1f, [{ pc := CODE_BASE, memAddr := none, cost := { branch := 1 } },
                    { pc := CODE_BASE + 4#64, memAddr := none, cost := { alu := 1 } },
                    { pc := CODE_BASE + 8#64, memAddr := none, cost := { branch := 1 } }]) ∧
      s1f.pc = HALT_ADDR ∧ s1f.cost = { alu := 1, mem := 0, branch := 2, mulDiv := 0 } := by
    have hc0 : (initPubSecState leakyBranchProg (0#64, 1#64)).code CODE_BASE =
        some (encode (.BEQ .x12 .x0 8#13)) := by
      simpa [initPubSecState, leakyBranchProg] using
        loadWords_at CODE_BASE leakyBranchProg 0 (by decide)
    have hc1 : (initPubSecState leakyBranchProg (0#64, 1#64)).code (CODE_BASE + 4#64) =
        some (encode (.ADDI .x10 .x10 1#12)) := by
      simpa [initPubSecState, leakyBranchProg] using
        loadWords_at CODE_BASE leakyBranchProg 1 (by decide)
    have hc2 : (initPubSecState leakyBranchProg (0#64, 1#64)).code (CODE_BASE + 8#64) =
        some (encode (.JALR .x0 .x1 0#12)) := by
      simpa [initPubSecState, leakyBranchProg] using
        loadWords_at CODE_BASE leakyBranchProg 2 (by decide)
    have hs0 := step_BEQ (initPubSecState leakyBranchProg (0#64, 1#64)) .x12 .x0 8#13 hc0
      (by decide) (fun _ => by decide)
    have hcond1 : ((initPubSecState leakyBranchProg (0#64, 1#64)).getReg .x12 ==
                   (initPubSecState leakyBranchProg (0#64, 1#64)).getReg .x0) = false := by
      simp [initPubSecState, MachineState.getReg]
    simp only [hcond1, Bool.false_eq_true, ↓reduceIte] at hs0
    have hobs0 : stepWithObs (initPubSecState leakyBranchProg (0#64, 1#64)) =
        some (((initPubSecState leakyBranchProg (0#64, 1#64)).setPC (CODE_BASE + 4#64)).addCost { branch := 1 },
              { pc := CODE_BASE, memAddr := none, cost := { branch := 1 } }) :=
      stepWithObs_of_encode hc0 hbeqValid hs0
    let stA := ((initPubSecState leakyBranchProg (0#64, 1#64)).setPC (CODE_BASE + 4#64)).addCost { branch := 1 }
    have hstAc : stA.code stA.pc = some (encode (.ADDI .x10 .x10 1#12)) := by simpa [stA] using hc1
    have hsA := step_ADDI stA .x10 .x10 1#12 hstAc
    have hobs1 : stepWithObs stA =
        some (((stA.setReg .x10 (stA.getReg .x10 + BitVec.signExtend 64 1#12)).setPC (stA.pc + 4#64)).addCost { alu := 1 },
              { pc := CODE_BASE + 4#64, memAddr := none, cost := { alu := 1 } }) :=
      stepWithObs_of_encode hstAc trivial hsA
    let stB := ((stA.setReg .x10 (stA.getReg .x10 + BitVec.signExtend 64 1#12)).setPC (stA.pc + 4#64)).addCost { alu := 1 }
    have hpcB : stB.pc = CODE_BASE + 8#64 := by
      change (CODE_BASE + 4#64) + 4#64 = CODE_BASE + 8#64; decide
    have hstBc : stB.code stB.pc = some (encode (.JALR .x0 .x1 0#12)) := by
      rw [hpcB]; simpa [stB, stA] using hc2
    have hstBx1 : stB.getReg .x1 = HALT_ADDR := by
      simp [stB, stA, initPubSecState, MachineState.getReg, MachineState.setReg]
    have halign : isAlignedPC ((stB.getReg .x1 + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64) = true := by
      rw [hstBx1]; decide
    have hsB := step_JALR stB .x0 .x1 0#12 hstBc halign
    let sEnd1 := ((stB.setReg .x0 (stB.pc + 4#64)).setPC ((stB.getReg .x1 + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64)).addCost { branch := 1 }
    have hobs2 : stepWithObs stB =
        some (sEnd1, { pc := CODE_BASE + 8#64, memAddr := none, cost := { branch := 1 } }) := by
      have h := stepWithObs_of_encode hstBc trivial hsB
      rwa [hpcB] at h
    refine ⟨sEnd1, ?_, ?_, rfl⟩
    · unfold stepNWithObs; rw [hobs0]; dsimp only
      unfold stepNWithObs; rw [hobs1]; dsimp only
      unfold stepNWithObs; rw [hobs2]; rfl
    · simp only [sEnd1, MachineState.pc_addCost, MachineState.pc_setPC, hstBx1]; decide
  obtain ⟨s0, hr0, hh0, hc0⟩ := hrun0
  obtain ⟨s1f, hr1, hh1, hc1⟩ := hrun1
  have hres := hct (0#64, 0#64) (0#64, 1#64)
    { pubOut := s0.getReg .x10
      trace  := [{ pc := CODE_BASE, memAddr := none, cost := { branch := 1 } },
                 { pc := CODE_BASE + 8#64, memAddr := none, cost := { branch := 1 } }]
      cost   := s0.cost }
    { pubOut := s1f.getReg .x10
      trace  := [{ pc := CODE_BASE, memAddr := none, cost := { branch := 1 } },
                 { pc := CODE_BASE + 4#64, memAddr := none, cost := { alu := 1 } },
                 { pc := CODE_BASE + 8#64, memAddr := none, cost := { branch := 1 } }]
      cost   := s1f.cost }
    rfl
    ⟨2, s0, hr0, hh0, rfl, rfl⟩
    ⟨3, s1f, hr1, hh1, rfl, rfl⟩
  have hcostEq : ({ alu := 0, mem := 0, branch := 2, mulDiv := 0 } : CostVec) =
      { alu := 1, mem := 0, branch := 2, mulDiv := 0 } := by
    rw [← hc0, ← hc1]; exact hres.2.2
  exact absurd (congrArg CostVec.alu hcostEq) (by decide)

/-! #### Concrete `SealedAuction` Declassifying NI Example -/

/-- `SealedAuction` state matching the roadmap's controlled-English example:
    `bids` is secret; `closed` and `winner` are public. -/
structure SealedAuctionState where
  bids   : List U64
  closed : Bool
  winner : U64
  deriving DecidableEq, BEq, Repr

/-- Commands accepted by `SealedAuction`. -/
inductive AuctionCmd where
  | bid (user : Nat) (amount : U64)
  | close
  deriving DecidableEq, BEq, Repr

/-- Compute index of the largest bid (smallest index on tie; `0#64` if empty). -/
def argmaxBidsAux : Nat → Nat → U64 → List U64 → U64
  | _, bestIdx, _, [] => BitVec.ofNat 64 bestIdx
  | curIdx, bestIdx, bestVal, b :: rest =>
    if bestVal.toNat < b.toNat then
      argmaxBidsAux (curIdx + 1) curIdx b rest
    else
      argmaxBidsAux (curIdx + 1) bestIdx bestVal rest

def argmaxBids : List U64 → U64
  | []      => 0#64
  | b :: bs => argmaxBidsAux 1 0 b bs

/-- Public input equivalence for `SealedAuction`: agrees on `closed`, `winner`, and public command tag
    (while `bids` and bid `amount` remain secret). -/
def auctionPublicEq (in1 in2 : SealedAuctionState × AuctionCmd) : Prop :=
  in1.1.closed = in2.1.closed ∧
  in1.1.winner = in2.1.winner ∧
  match in1.2, in2.2 with
  | .bid u1 _, .bid u2 _ => u1 = u2
  | .close,    .close    => True
  | _,         _         => False

/-- Explicit declassification rule for `SealedAuction`: releases `argmaxBids(bids)` ONLY when
    `close()` transitions `closed : false → true`. -/
def auctionDeclassify (inp : SealedAuctionState × AuctionCmd) : Option U64 :=
  match inp.2 with
  | .close   => if inp.1.closed = false then some (argmaxBids inp.1.bids) else none
  | .bid _ _ => none

/-- Constant-time observable transition semantics for `SealedAuction` (public `(closed, winner, reply)`
    with fixed constant-time trace & cost per command). -/
def sealedAuctionRun (inp : SealedAuctionState × AuctionCmd)
    (out : RunOutcome (Bool × U64 × U64)) : Prop :=
  match inp.2 with
  | .bid _ _ =>
    out = { pubOut := (inp.1.closed, inp.1.winner, if inp.1.closed then 1#64 else 0#64)
            trace  := [{ pc := CODE_BASE, memAddr := none, cost := { alu := 1 } }]
            cost   := { alu := 1 } }
  | .close =>
    if inp.1.closed = false then
      let w := argmaxBids inp.1.bids
      out = { pubOut := (true, w, w)
              trace  := [{ pc := CODE_BASE, memAddr := none, cost := { alu := 2 } }]
              cost   := { alu := 2 } }
    else
      out = { pubOut := (true, inp.1.winner, 1#64)
              trace  := [{ pc := CODE_BASE, memAddr := none, cost := { alu := 2 } }]
              cost   := { alu := 2 } }

/-- Proved `DeclassifyingNI` theorem for `SealedAuction`: secret bids NEVER leak to public outputs,
    execution traces, or `CostVec`, except `argmaxBids(bids)` on the `closed : false → true` transition. -/
theorem sealedAuction_declassifyingNI :
    DeclassifyingNI auctionPublicEq auctionDeclassify sealedAuctionRun := by
  intro in1 in2 out1 out2 hpub hdecl r1 r2
  rcases in1 with ⟨s1, c1⟩
  rcases in2 with ⟨s2, c2⟩
  obtain ⟨hcl, hwin, hcmd⟩ := hpub
  cases c1 <;> cases c2
  · -- bid vs bid
    unfold sealedAuctionRun at r1 r2
    rw [r1, r2, hcl, hwin]
    exact ⟨rfl, rfl, rfl⟩
  · -- bid vs close (impossible by auctionPublicEq)
    cases hcmd
  · -- close vs bid (impossible by auctionPublicEq)
    cases hcmd
  · -- close vs close
    unfold sealedAuctionRun at r1 r2
    unfold auctionDeclassify at hdecl
    dsimp only at hdecl r1 r2
    cases hs1 : s1.closed with
    | false =>
      have hs2 : s2.closed = false := by rw [← hcl, hs1]
      simp only [hs1, hs2, ↓reduceIte, Option.some.injEq] at hdecl r1 r2
      rw [r1, r2, hdecl]
      exact ⟨rfl, rfl, rfl⟩
    | true =>
      have hs2 : s2.closed = true := by rw [← hcl, hs1]
      simp only [hs1, hs2, Bool.true_eq_false, ↓reduceIte] at r1 r2
      rw [r1, r2, hwin]
      exact ⟨rfl, rfl, rfl⟩

/-! #### Concrete Proved `DiffPrivate` Randomized-Response Mechanism -/

/-- Four-tape uniform distribution extracting two random bits from `tape 0`. -/
def uniform4Tapes : FinDist EntropyTape :=
  FinDist.uniform
    [fun _ => 0#64, fun _ => 1#64, fun _ => 2#64, fun _ => 3#64]
    (by decide)

/-- Warner's randomized response on a private boolean bit: returns `b` with probability `3/4`
    and `!b` with probability `1/4` driven purely by the entropy tape. -/
def randomizedResponse (b : Bool) (tape : EntropyTape) : Bool :=
  if (tape 0) == 0#64 then !b else b

/-- Proved exact rational differential privacy for `randomizedResponse` at `ε = 5/4`
    (`expBound 5 4 = 97/32 ≥ 3`, matching the exact likelihood ratio `3/4 ÷ 1/4 = 3`). -/
theorem randomizedResponse_diffPrivate :
    DiffPrivate (fun (_ _ : Bool) => True) 5 4 (by decide) uniform4Tapes randomizedResponse := by
  intro db1 db2 S _
  cases db1 <;> cases db2 <;>
    cases hSt : S true <;> cases hSf : S false <;>
    simp [probOf, FinDist.map, uniform4Tapes, FinDist.uniform, randomizedResponse,
          NNRat.le, NNRat.mul, NNRat.add, NNRat.zero, expBound, hSt, hSf]

/-! #### Concrete Proved Sigma/XOR-Commitment ZK Witness Hiding & Leak Counterexample -/

/-- Public XOR-split relation over 2-bit words: `w = (w1, w2)` is a valid witness for `stmt`
    iff `w.1 ^^^ w.2 = stmt` (every statement admits 4 distinct valid witnesses). -/
def xorSplitRel (stmt : BitVec 2) (w : BitVec 2 × BitVec 2) : Prop :=
  w.1 ^^^ w.2 = stmt

/-- Honest-verifier masked XOR-commitment transcript: prover masks both shares with fresh
    uniform 2-bit randomness `r` from the entropy tape. -/
def xorCommitView (_stmt : BitVec 2) (w : BitVec 2 × BitVec 2) (tape : EntropyTape) :
    BitVec 2 × BitVec 2 :=
  let r : BitVec 2 := BitVec.setWidth 2 (tape 0)
  (w.1 ^^^ r, w.2 ^^^ r)

/-- Completeness of the masked XOR-commitment protocol: for every valid witness and every tape,
    the verifier's check `v.1 ^^^ v.2 = stmt` always succeeds. -/
theorem xorCommit_complete (stmt : BitVec 2) (w : BitVec 2 × BitVec 2) (tape : EntropyTape)
    (hw : xorSplitRel stmt w) :
    let v := xorCommitView stmt w tape
    v.1 ^^^ v.2 = stmt := by
  dsimp only [xorCommitView]
  let r : BitVec 2 := BitVec.setWidth 2 (tape 0)
  calc
    (w.1 ^^^ r) ^^^ (w.2 ^^^ r)
      = ((w.1 ^^^ r) ^^^ r) ^^^ w.2 := by rw [BitVec.xor_comm w.2 r, ← BitVec.xor_assoc]
    _ = (w.1 ^^^ (r ^^^ r)) ^^^ w.2 := by rw [BitVec.xor_assoc w.1 r r]
    _ = (w.1 ^^^ 0#2) ^^^ w.2       := by rw [BitVec.xor_self]
    _ = w.1 ^^^ w.2                 := by rw [BitVec.xor_zero]
    _ = stmt                        := hw

private theorem xorCommit_pair_eq_iff (stmt : BitVec 2) (w : BitVec 2 × BitVec 2)
    (hw : xorSplitRel stmt w) (r v1 v2 : BitVec 2) :
    ((w.1 ^^^ r, w.2 ^^^ r) = (v1, v2)) ↔ (v1 ^^^ v2 = stmt ∧ r = w.1 ^^^ v1) := by
  constructor
  · intro heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨h1, h2⟩ := heq
    constructor
    · rw [← h1, ← h2]
      calc
        (w.1 ^^^ r) ^^^ (w.2 ^^^ r)
          = ((w.1 ^^^ r) ^^^ r) ^^^ w.2 := by rw [BitVec.xor_comm w.2 r, ← BitVec.xor_assoc]
        _ = (w.1 ^^^ (r ^^^ r)) ^^^ w.2 := by rw [BitVec.xor_assoc w.1 r r]
        _ = (w.1 ^^^ 0#2) ^^^ w.2       := by rw [BitVec.xor_self]
        _ = w.1 ^^^ w.2                 := by rw [BitVec.xor_zero]
        _ = stmt                        := hw
    · calc
        r = 0#2 ^^^ r           := by rw [BitVec.zero_xor]
        _ = (w.1 ^^^ w.1) ^^^ r := by rw [BitVec.xor_self]
        _ = w.1 ^^^ (w.1 ^^^ r) := BitVec.xor_assoc w.1 w.1 r
        _ = w.1 ^^^ v1          := by rw [h1]
  · intro ⟨hstmt, hr⟩
    subst hr
    simp only [Prod.mk.injEq]
    constructor
    · calc
        w.1 ^^^ (w.1 ^^^ v1) = (w.1 ^^^ w.1) ^^^ v1 := (BitVec.xor_assoc w.1 w.1 v1).symm
        _ = 0#2 ^^^ v1 := by rw [BitVec.xor_self]
        _ = v1 := by rw [BitVec.zero_xor]
    · calc
        w.2 ^^^ (w.1 ^^^ v1) = (w.2 ^^^ w.1) ^^^ v1 := (BitVec.xor_assoc w.2 w.1 v1).symm
        _ = (w.1 ^^^ w.2) ^^^ v1 := by rw [BitVec.xor_comm w.2 w.1]
        _ = stmt ^^^ v1 := by rw [hw]
        _ = (v1 ^^^ v2) ^^^ v1 := by rw [hstmt]
        _ = v2 ^^^ (v1 ^^^ v1) := by rw [BitVec.xor_comm v1 v2, BitVec.xor_assoc]
        _ = v2 ^^^ 0#2 := by rw [BitVec.xor_self]
        _ = v2 := by rw [BitVec.xor_zero]

private theorem uniform4_indicator_mass (target : BitVec 2) :
    NNRat.equiv
      (probOf uniform4Tapes (fun t => decide (BitVec.setWidth 2 (t 0) = target)))
      ⟨1, 4, by decide⟩ := by
  have h0123 : target = 0#2 ∨ target = 1#2 ∨ target = 2#2 ∨ target = 3#2 := by
    have hlt : target.toNat < 4 := target.isLt
    match hn : target.toNat with
    | 0 => exact Or.inl (BitVec.eq_of_toNat_eq hn)
    | 1 => exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq hn))
    | 2 => exact Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq hn)))
    | 3 => exact Or.inr (Or.inr (Or.inr (BitVec.eq_of_toNat_eq hn)))
    | n + 4 => omega
  rcases h0123 with rfl | rfl | rfl | rfl <;> decide

private theorem xorCommit_exact_mass (stmt : BitVec 2) (w : BitVec 2 × BitVec 2)
    (hw : xorSplitRel stmt w) (v : BitVec 2 × BitVec 2) :
    NNRat.equiv
      (massAt (FinDist.map (xorCommitView stmt w) uniform4Tapes) v)
      (if v.1 ^^^ v.2 = stmt then ⟨1, 4, by decide⟩ else NNRat.zero) := by
  unfold massAt
  rw [probOf_map]
  by_cases hvalid : v.1 ^^^ v.2 = stmt
  · simp only [hvalid, ↓reduceIte]
    have hfun : (fun t : EntropyTape => decide (xorCommitView stmt w t = v)) =
        (fun t : EntropyTape => decide (BitVec.setWidth 2 (t 0) = w.1 ^^^ v.1)) := by
      funext t
      rcases v with ⟨v1, v2⟩
      dsimp only [xorCommitView] at *
      by_cases heq : BitVec.setWidth 2 (t 0) = w.1 ^^^ v1
      · have hpair : xorCommitView stmt w (t) = (v1, v2) :=
          (xorCommit_pair_eq_iff stmt w hw _ v1 v2).mpr ⟨hvalid, heq⟩
        exact (decide_eq_true hpair).trans (decide_eq_true heq).symm
      · have hnpair : xorCommitView stmt w t ≠ (v1, v2) :=
          fun hp => heq ((xorCommit_pair_eq_iff stmt w hw _ v1 v2).mp hp).2
        exact (decide_eq_false hnpair).trans (decide_eq_false heq).symm
    rw [hfun]
    exact uniform4_indicator_mass (w.1 ^^^ v.1)
  · simp only [hvalid, ↓reduceIte]
    have hfun : (fun t : EntropyTape => decide (xorCommitView stmt w t = v)) =
        (fun _ => false) := by
      funext t
      rcases v with ⟨v1, v2⟩
      dsimp only [xorCommitView] at *
      have hnpair : (w.1 ^^^ BitVec.setWidth 2 (t 0), w.2 ^^^ BitVec.setWidth 2 (t 0)) ≠ (v1, v2) :=
        fun hp => hvalid ((xorCommit_pair_eq_iff stmt w hw _ v1 v2).mp hp).1
      simp [hnpair]
    rw [hfun]
    exact probOf_false uniform4Tapes

/-- Proved Zero-Knowledge Witness Hiding theorem for the masked XOR-commitment protocol:
    the verifier's view distribution over `uniform4Tapes` is strictly independent of which
    valid witness `w1` vs `w2` the prover holds. -/
theorem xorCommit_zkWitnessHiding :
    ZkWitnessHiding xorSplitRel uniform4Tapes xorCommitView := by
  intro stmt w1 w2 hw1 hw2 v
  exact NNRat.equiv_trans
    (xorCommit_exact_mass stmt w1 hw1 v)
    (NNRat.equiv_symm (xorCommit_exact_mass stmt w2 hw2 v))

/-- Buggy protocol that leaks the prover's witness directly in the verifier view. -/
def leakyWitnessView (_stmt : BitVec 2) (w : BitVec 2 × BitVec 2) (_tape : EntropyTape) :
    BitVec 2 × BitVec 2 :=
  w

/-- Proved witness-leak counterexample: `leakyWitnessView` fails `ZkWitnessHiding`. -/
theorem leakyWitnessView_not_zkWitnessHiding :
    ¬ ZkWitnessHiding xorSplitRel uniform4Tapes leakyWitnessView := by
  intro hzk
  have h := hzk 0#2 (0#2, 0#2) (1#2, 1#2)
    (by unfold xorSplitRel; decide) (by unfold xorSplitRel; decide) (0#2, 0#2)
  have hne : ¬ NNRat.equiv
      (massAt (FinDist.map (leakyWitnessView 0#2 (0#2, 0#2)) uniform4Tapes) (0#2, 0#2))
      (massAt (FinDist.map (leakyWitnessView 0#2 (1#2, 1#2)) uniform4Tapes) (0#2, 0#2)) := by
    decide
  exact hne h

/-! ============================================================================
    Core #7 (Part B): Pearl `do(x)` Structural Causal Models & Counterfactuals
    ============================================================================ -/

/-- Exogenous noise assignment mapping noise variable IDs to exact integers. -/
abbrev ExogNoise := Nat → Int

/-- Endogenous variable assignment mapping variable IDs to exact integers. -/
abbrev VarAssign := Nat → Int

/-- A single structural equation `V_var := rhs(endogenous, exogenous)`. -/
structure StructuralEq where
  var : Nat
  rhs : VarAssign → ExogNoise → Int

/-- Pearl Structural Causal Model (SCM): topologically ordered structural equations. -/
structure SCM where
  equations : List StructuralEq

/-- Pointwise update of an endogenous variable assignment. -/
def setVar (env : VarAssign) (v : Nat) (val : Int) : VarAssign :=
  fun k => if k = v then val else env k

/-- Evaluate a Pearl SCM topologically under exogenous noise `u`. -/
def evalScm (scm : SCM) (u : ExogNoise) : VarAssign :=
  scm.equations.foldl (fun env eq => setVar env eq.var (eq.rhs env u)) (fun _ => 0)

/-- Pearl's surgical `do(doVar = doVal)` graph mutilation operator:
    overrides equation `doVar` with the constant `doVal` while keeping every other
    structural equation and the exogenous noise `u` intact. -/
def intervene (doVar : Nat) (doVal : Int) (scm : SCM) : SCM :=
  { equations := scm.equations.map (fun eq =>
      if eq.var = doVar then { var := eq.var, rhs := fun _ _ => doVal } else eq) }

/-- Counterfactual Twin-Run (Pearl Abduction-Action-Prediction):
    returns `(factualAssignment, counterfactualAssignment)` under the exact same
    exogenous noise `u`. -/
def counterfactual (scm : SCM) (u : ExogNoise) (doVar : Nat) (doVal : Int) :
    VarAssign × VarAssign :=
  (evalScm scm u, evalScm (intervene doVar doVal scm) u)

/-- Individual Causal / Treatment Effect on `outVar` under fixed exogenous noise `u`:
    `Y_{do(doVar = x1)}(u) - Y_{do(doVar = x0)}(u)`. -/
def individualCausalEffect (scm : SCM) (u : ExogNoise)
    (doVar outVar : Nat) (x0 x1 : Int) : Int :=
  evalScm (intervene doVar x1 scm) u outVar - evalScm (intervene doVar x0 scm) u outVar

/-- Repeated `do`-intervention on the same variable overwrites the earlier intervention. -/
theorem intervene_overwrite (scm : SCM) (u : ExogNoise) (doVar : Nat) (v1 v2 : Int) :
    evalScm (intervene doVar v2 (intervene doVar v1 scm)) u =
      evalScm (intervene doVar v2 scm) u := by
  unfold evalScm intervene
  dsimp only
  suffices ∀ (eqs : List StructuralEq) (env : VarAssign),
      ((eqs.map (fun eq => if eq.var = doVar then { var := eq.var, rhs := fun _ _ => v1 } else eq)).map
        (fun eq => if eq.var = doVar then { var := eq.var, rhs := fun _ _ => v2 } else eq)).foldl
        (fun e eq => setVar e eq.var (eq.rhs e u)) env =
      (eqs.map (fun eq => if eq.var = doVar then { var := eq.var, rhs := fun _ _ => v2 } else eq)).foldl
        (fun e eq => setVar e eq.var (eq.rhs e u)) env by
    exact this scm.equations (fun _ => 0)
  intro eqs
  induction eqs with
  | nil => intro env; rfl
  | cons eq rest ih =>
    intro env
    by_cases h : eq.var = doVar
    · simp only [List.map_cons, h, ↓reduceIte, List.foldl_cons]
      exact ih _
    · simp only [List.map_cons, h, ↓reduceIte, List.foldl_cons]
      exact ih _

/-! ### Concrete Confounder SCM & Causal Intervention ≠ Observation Theorem -/

/-- Classic pure-confounder SCM:
    - Variable `0` (`Z`, confounder): `Z := u 0`
    - Variable `1` (`X`, treatment):  `X := Z`
    - Variable `2` (`Y`, outcome):    `Y := Z` (zero causal arrow from `X` to `Y`!) -/
def confounderScm : SCM where
  equations :=
    [{ var := 0, rhs := fun _ u => u 0 },
     { var := 1, rhs := fun env _ => env 0 },
     { var := 2, rhs := fun env _ => env 0 }]

/-- Uniform binary exogenous noise distribution `U_0 ∈ {0, 1}`. -/
def confounderNoiseDist : FinDist ExogNoise :=
  FinDist.uniform [fun _ => 0, fun _ => 1] (by decide)

/-- Observationally, `X = 1` implies `Y = 1` with certainty (`Pr[Y = 1 | X = 1] = 1`),
    whereas surgically intervening `do(X = 1)` yields `Pr[Y = 1 | do(X = 1)] = 1/2 ≠ 1`. -/
theorem do_differs_from_observational :
    (∀ u : ExogNoise, evalScm confounderScm u 1 = 1 → evalScm confounderScm u 2 = 1) ∧
    (∃ u : ExogNoise,
      evalScm (intervene 1 1 confounderScm) u 1 = 1 ∧
      evalScm (intervene 1 1 confounderScm) u 2 ≠ 1) ∧
    NNRat.equiv
      (probOf (FinDist.map (fun u => evalScm (intervene 1 1 confounderScm) u 2) confounderNoiseDist)
        (fun y => decide (y = 1)))
      ⟨1, 2, by decide⟩ ∧
    ¬ NNRat.equiv
      (probOf (FinDist.map (fun u => evalScm (intervene 1 1 confounderScm) u 2) confounderNoiseDist)
        (fun y => decide (y = 1)))
      NNRat.one := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u hx
    simpa [evalScm, confounderScm, setVar] using hx
  · refine ⟨fun _ => 0, ?_, ?_⟩
    · simp [evalScm, intervene, confounderScm, setVar]
    · simp [evalScm, intervene, confounderScm, setVar]
  · decide
  · decide

/-- Under the pure-confounder SCM, `X` has strictly zero individual causal effect on `Y`
    for every exogenous noise `u` and every pair of interventions `(x0, x1)`. -/
theorem confounder_zero_causal_effect (u : ExogNoise) (x0 x1 : Int) :
    individualCausalEffect confounderScm u 1 2 x0 x1 = 0 := by
  simp [individualCausalEffect, evalScm, intervene, confounderScm, setVar]

/-- Linear confounded SCM with genuine direct causal effect `3`:
    - `Z := u 0`
    - `X := Z + u 1`
    - `Y := 3 * X + 2 * Z` -/
def directEffectScm : SCM where
  equations :=
    [{ var := 0, rhs := fun _ u => u 0 },
     { var := 1, rhs := fun env u => env 0 + u 1 },
     { var := 2, rhs := fun env _ => 3 * env 1 + 2 * env 0 }]

/-- Proved causal effect theorem: Pearl's `do(X)` isolates the exact causal slope `3`
    on `Y`, completely eliminating the confounder `Z = u 0`. -/
theorem directEffect_causal_effect (u : ExogNoise) (x0 x1 : Int) :
    individualCausalEffect directEffectScm u 1 2 x0 x1 = 3 * (x1 - x0) := by
  simp [individualCausalEffect, evalScm, intervene, directEffectScm, setVar]
  omega

/-- Counterfactual twin-run theorem on `directEffectScm`: holding exogenous noise `u` fixed,
    changing `X` to `x'` shifts `Y` by exactly `3 * (x' - X_factual)`. -/
theorem directEffect_counterfactual_delta (u : ExogNoise) (x' : Int) :
    let (factual, cf) := counterfactual directEffectScm u 1 x'
    cf 2 - factual 2 = 3 * (x' - factual 1) := by
  simp [counterfactual, evalScm, intervene, directEffectScm, setVar]
  omega

/-! ============================================================================
    Core #8: Stratified Reflection (`Spec` as Data + Runtime `verify_cert`)
    ============================================================================ -/

/-- Tarski/Gödel stratification level (`0` = object-level `WrelaSpec`, `k + 1` = meta-level quoting
    specs strictly below `k + 1`). -/
abbrev StratLevel := Nat

/-- Canonical quoted specification payload at stratification level `lvl`.
    Strict level descent (`lvl' < lvl`) in `metaSpec` rules out Gödel/Tarski
    self-referential fixed points by well-foundedness of `Nat.lt`. -/
inductive QuotedSpec : StratLevel → Type where
  | base (wireWords : List U64) : QuotedSpec 0
  | metaSpec {lvl lvl' : StratLevel}
      (wireWords : List U64)
      (inner : QuotedSpec lvl')
      (hlt : lvl' < lvl) : QuotedSpec lvl

/-- Extract the canonical wire words carried by a `QuotedSpec`. -/
def QuotedSpec.wireWords : {lvl : StratLevel} → QuotedSpec lvl → List U64
  | 0, .base ws           => ws
  | _, .metaSpec ws _ _   => ws

/-- Strict stratification depth (nesting height) of a `QuotedSpec`. -/
def QuotedSpec.depth {lvl : StratLevel} : QuotedSpec lvl → Nat
  | .base _            => 0
  | .metaSpec _ inner _ => inner.depth + 1

/-- Every `QuotedSpec lvl` has nesting depth bounded by its stratification level `lvl`,
    making infinite self-referential quoting chains impossible. -/
theorem quotedSpec_depth_le_level :
    ∀ {lvl : StratLevel} (q : QuotedSpec lvl), q.depth ≤ lvl
  | 0, .base _ => Nat.le_refl 0
  | _, .metaSpec _ inner hlt =>
    Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (quotedSpec_depth_le_level inner) hlt)

/-- No `QuotedSpec` can contain a strictly higher-or-equal level inner spec (anti-paradox law). -/
theorem quotedSpec_no_self_level {lvl : StratLevel} (h : lvl < lvl) : False :=
  Nat.lt_irrefl lvl h

/-- Stratified satisfaction relation:
    - Level `0`: `wireWords` decodes via `decodeSpecWire` to a canonical `WrelaSpec` satisfied
      by `bin` with a valid budget-compliant `CostBound`.
    - Level `lvl > 0`: `wireWords` decodes to a canonical `WrelaSpec` satisfied by `bin` AND
      the strictly lower-level quoted spec `inner` (`lvl' < lvl`) is itself satisfiable.
    Structurally recursive on `QuotedSpec`, terminating unconditionally. -/
def stratifiedSatisfies (lvl : StratLevel) : QuotedSpec lvl → List (BitVec 32) → Prop
  | .base ws, bin =>
    ∃ spec cb,
      decodeSpecWire ws = some spec ∧
      TotalCorrect spec bin cb ∧
      WithinBudget spec cb
  | .metaSpec ws inner _, bin =>
    (∃ spec cb,
      decodeSpecWire ws = some spec ∧
      TotalCorrect spec bin cb ∧
      WithinBudget spec cb) ∧
    ∃ innerBin, stratifiedSatisfies _ inner innerBin

/-- A level-0 quoted spec is satisfied iff its decoded canonical `WrelaSpec` is satisfied. -/
theorem stratifiedSatisfies_base_iff (ws : List U64) (bin : List (BitVec 32)) :
    stratifiedSatisfies 0 (.base ws) bin ↔
      ∃ spec cb, decodeSpecWire ws = some spec ∧ TotalCorrect spec bin cb ∧ WithinBudget spec cb :=
  Iff.rfl

/-- Lifting a satisfied level-`lvl'` spec together with a satisfied meta-spec to strictly higher
    level `lvl` (`lvl' < lvl`). -/
theorem stratifiedSatisfies_meta_intro {lvl lvl' : StratLevel} (hlt : lvl' < lvl)
    (ws : List U64) (inner : QuotedSpec lvl')
    (bin innerBin : List (BitVec 32))
    (hmeta : ∃ spec cb, decodeSpecWire ws = some spec ∧ TotalCorrect spec bin cb ∧ WithinBudget spec cb)
    (hinner : stratifiedSatisfies lvl' inner innerBin) :
    stratifiedSatisfies lvl (.metaSpec ws inner hlt) bin :=
  ⟨hmeta, innerBin, hinner⟩

/-- Connecting Stage-2 `CheckerSound` to level-0 `stratifiedSatisfies`:
    whenever a verified RV64IM checker accepts a valid payload `(spec, candWords, candBound)`
    whose prefix wire bytes `specWire` decode to `spec`, `candWords` satisfies `QuotedSpec.base specWire`. -/
theorem checkerSound_certifies_base_quoted
    {checkerWords : List InstWord} {checkerBound : CostBound}
    {payload specWire : List U64} {spec : WrelaSpec}
    {candWords : List InstWord} {candBound : CostBound}
    {steps : Nat} {s' : MachineState}
    (hsound : CheckerSound checkerWords checkerBound)
    (hlen1 : 1 ≤ payload.length)
    (hlen2 : payload.length ≤ MAX_ARRAY_LEN)
    (hrun : stepN steps (initPureState checkerWords { arrays := [payload], scalars := [] }) = some s')
    (hhalt : s'.pc = HALT_ADDR)
    (hacc : s'.getReg .x10 = 0#64)
    (hdecIn : decodeCheckerInputWire payload = some (spec, candWords, candBound))
    (hdecSpec : decodeSpecWire specWire = some spec) :
    stratifiedSatisfies 0 (.base specWire) candWords := by
  obtain ⟨_, hlen, hall, _, _⟩ := hsound
  obtain ⟨steps', s'', hrun', hhalt', _, hok⟩ := hall payload hlen1 hlen2
  have hnoCode : ∀ (st : MachineState),
      st.code = loadWords CODE_BASE checkerWords →
      st.pc = HALT_ADDR →
      step st = none := by
    intro st hcode hpc
    unfold step
    rw [hcode, hpc]
    have hnone : loadWords CODE_BASE checkerWords HALT_ADDR = none := by
      unfold loadWords
      have hoff : (HALT_ADDR - CODE_BASE).toNat = 4096 := by decide
      rw [hoff]
      simp only [show (4096 % 4 == 0) = true by decide, ↓reduceIte]
      unfold MAX_CODE_WORDS at hlen
      exact List.getElem?_eq_none (by omega)
    simp [hnone]
  have heqState : s'' = s' := by
    by_cases hle : steps ≤ steps'
    · obtain ⟨k, hk⟩ : ∃ k, steps' = steps + k := ⟨steps' - steps, by omega⟩
      rw [hk, stepN_add, hrun] at hrun'
      simp only [Option.bind_some] at hrun'
      cases k with
      | zero =>
        simp only [stepN_zero, Option.some.injEq] at hrun'
        exact hrun'.symm
      | succ k' =>
        unfold stepN at hrun'
        rw [hnoCode s' (stepN_code hrun) hhalt] at hrun'
        cases hrun'
    · obtain ⟨k, hk⟩ : ∃ k, steps = steps' + k := ⟨steps - steps', by omega⟩
      rw [hk, stepN_add, hrun'] at hrun
      simp only [Option.bind_some] at hrun
      cases k with
      | zero =>
        simp only [stepN_zero, Option.some.injEq] at hrun
        exact hrun
      | succ k' =>
        unfold stepN at hrun
        rw [hnoCode s'' (stepN_code hrun') hhalt'] at hrun
        cases hrun
  subst heqState
  obtain ⟨spec', cw', cb', hdec', htc, hwb, _⟩ := hok hacc
  rw [hdecIn, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at hdec'
  obtain ⟨rfl, rfl, rfl⟩ := hdec'
  exact ⟨spec, candBound, hdecSpec, htc, hwb⟩

/-! ### Runtime Verifiable Delegation (`verify_cert`) -/

/-- Canonical behavior identifier digest (`BehaviorId`). -/
abbrev BehaviorId := U64

/-- Runtime certificate verifier interface (`verify_cert(behavior_id, in, out, cert)`). -/
structure CertVerifier (In Out Cert : Type) where
  verifyCert : BehaviorId → In → Out → Cert → Bool

/-- Soundness obligation for runtime `verify_cert`:
    whenever `verifyCert behaviorId inp out cert = true`, the host specification
    `specValid inp out` is mathematically guaranteed to hold. -/
def verifyCertSound {In Out Cert : Type}
    (verifier : CertVerifier In Out Cert)
    (behaviorId : BehaviorId)
    (specValid : In → Out → Prop) : Prop :=
  ∀ inp out cert,
    verifier.verifyCert behaviorId inp out cert = true →
    specValid inp out

/-- Delegated untrusted execution guarded by `verify_cert`:
    runs arbitrary untrusted compute (e.g., remote GPU, cloud peer, stochastic solver)
    and commits `out` ONLY when `verifyCert` accepts the succinct certificate. -/
def runDelegated {In Out Cert : Type}
    (verifier : CertVerifier In Out Cert)
    (behaviorId : BehaviorId)
    (untrustedCompute : In → Out × Cert)
    (inp : In) : Option Out :=
  let res := untrustedCompute inp
  if verifier.verifyCert behaviorId inp res.1 res.2 then some res.1 else none

/-- Delegated untrusted execution with a locally verified fallback whenever `verify_cert` rejects. -/
def runDelegatedWithFallback {In Out Cert : Type}
    (verifier : CertVerifier In Out Cert)
    (behaviorId : BehaviorId)
    (untrustedCompute : In → Out × Cert)
    (fallback : In → Out)
    (inp : In) : Out :=
  match runDelegated verifier behaviorId untrustedCompute inp with
  | some out => out
  | none     => fallback inp

/-- Soundness of runtime verifiable delegation:
    for ANY (possibly adversarial) `untrustedCompute`, every output admitted through a sound
    `verify_cert` guard is guaranteed to satisfy the host specification `specValid`. -/
theorem delegated_compute_satisfies_host_spec {In Out Cert : Type}
    {verifier : CertVerifier In Out Cert}
    {behaviorId : BehaviorId}
    {specValid : In → Out → Prop}
    (hsound : verifyCertSound verifier behaviorId specValid)
    (untrustedCompute : In → Out × Cert)
    (inp : In) (out : Out)
    (hrun : runDelegated verifier behaviorId untrustedCompute inp = some out) :
    specValid inp out := by
  unfold runDelegated at hrun
  dsimp only at hrun
  cases hv : verifier.verifyCert behaviorId inp (untrustedCompute inp).1 (untrustedCompute inp).2 with
  | false => simp [hv] at hrun
  | true =>
    simp only [hv, ↓reduceIte, Option.some.injEq] at hrun
    rw [← hrun]
    exact hsound inp (untrustedCompute inp).1 (untrustedCompute inp).2 hv

/-- Total delegation soundness with verified fallback:
    for ANY adversarial `untrustedCompute`, `runDelegatedWithFallback` ALWAYS satisfies
    the host specification on every admissible input. -/
theorem delegated_with_fallback_satisfies_host_spec {In Out Cert : Type}
    {verifier : CertVerifier In Out Cert}
    {behaviorId : BehaviorId}
    {domain : In → Prop}
    {specValid : In → Out → Prop}
    (hsound : verifyCertSound verifier behaviorId specValid)
    (untrustedCompute : In → Out × Cert)
    (fallback : In → Out)
    (hfall : ∀ inp, domain inp → specValid inp (fallback inp))
    (inp : In) (hdom : domain inp) :
    specValid inp (runDelegatedWithFallback verifier behaviorId untrustedCompute fallback inp) := by
  unfold runDelegatedWithFallback
  cases hr : runDelegated verifier behaviorId untrustedCompute inp with
  | none => exact hfall inp hdom
  | some out => exact delegated_compute_satisfies_host_spec hsound untrustedCompute inp out hr

/-- Concrete computable `CertVerifier` for any open-world `PureSpecDef` with `tie = .any`:
    checks `behaviorId` tag, exact output word count, and all `ensures` predicates directly
    against `Wrela.Semantics.evalPredsBool`. -/
def pureSpecCertVerifier (expectedBid : BehaviorId) (d : PureSpecDef) :
    CertVerifier PureInput (List U64) Unit where
  verifyCert bid inp out _ :=
    (bid == expectedBid) &&
    (out.length == d.outWords) &&
    evalPredsBool (EvalEnv.ofPure inp out) d.ensures

/-- Proved soundness of `pureSpecCertVerifier` for any `PureSpecDef` with `tie = .any`. -/
theorem pureSpecCertVerifier_sound (bid : BehaviorId) (d : PureSpecDef) (htie : d.tie = .any) :
    verifyCertSound (pureSpecCertVerifier bid d) bid (denotePureValid d) := by
  intro inp out _ hv
  unfold pureSpecCertVerifier at hv
  simp only [beq_self_eq_true, Bool.true_and, Bool.and_eq_true, beq_iff_eq] at hv
  unfold denotePureValid
  rw [htie]
  exact ⟨hv.1, (evalPredsBool_eq_true_iff (EvalEnv.ofPure inp out) d.ensures).mp hv.2⟩

end Wrela.Core.HyperProbReflect
