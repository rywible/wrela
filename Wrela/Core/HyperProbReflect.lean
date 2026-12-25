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

/-- Non-Zkt variable-latency operand observation for hardware division/remainder instructions
    (`DIV`, `DIVU`, `REM`, `REMU`, `DIVW`, `DIVUW`, `REMW`, `REMUW`).
    Because RISC-V M-extension dividers are outside the Zkt data-independent latency subset,
    executing them on secret-varying operands leaks operand values/bit-lengths through timing. -/
def instrVarLatencyObs (st : MachineState) (i : Instr) : Option (U64 × U64) :=
  match i with
  | .DIV _ rs1 rs2 | .DIVU _ rs1 rs2 | .REM _ rs1 rs2 | .REMU _ rs1 rs2
  | .DIVW _ rs1 rs2 | .DIVUW _ rs1 rs2 | .REMW _ rs1 rs2 | .REMUW _ rs1 rs2 =>
    some (st.getReg rs1, st.getReg rs2)
  | _ => none

/-- Side-channel observation emitted by a single RV64IM architectural step:
    fetched program counter, effective memory address (if load/store), non-Zkt variable-latency
    division/remainder operands (if `DIV*`/`REM*`), and per-step `CostVec`. -/
structure ObsEvent where
  pc            : U64
  memAddr       : Option U64
  varLatencyOps : Option (U64 × U64) := none
  cost          : CostVec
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
        | some i =>
          { pc            := st.pc
            memAddr       := instrMemAddr st i
            varLatencyOps := instrVarLatencyObs st i
            cost          := instrCost i }
        | none =>
          match decodeExt w with
          | some ext =>
            let extAddr : Option U64 :=
              match ext with
              | .vle64 _ rs1 _ | .vse64 _ rs1 _
              | .lr_d _ rs1 _ _ | .sc_d _ rs1 _ _ _
              | .amoswap_d _ rs1 _ _ _ | .amoadd_d _ rs1 _ _ _
              | .amoand_d _ rs1 _ _ _ | .amoor_d _ rs1 _ _ _
              | .amoxor_d _ rs1 _ _ _ | .amominu_d _ rs1 _ _ _
              | .amomaxu_d _ rs1 _ _ _ => some (st.getReg rs1)
              | _ => none
            { pc := st.pc, memAddr := extAddr, varLatencyOps := none, cost := instrCostExt ext }
          | none =>
            { pc := st.pc, memAddr := none, varLatencyOps := none, cost := CostVec.zero }
      | none =>
        { pc := st.pc, memAddr := none, varLatencyOps := none, cost := CostVec.zero }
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
    ev = { pc := st.pc, memAddr := instrMemAddr st i,
           varLatencyOps := instrVarLatencyObs st i, cost := instrCost i } := by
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
      | none =>
        simp only [hd] at hs
        cases hde : decodeExt w with
        | none => simp [hde] at hs
        | some ext =>
          simp only [hde] at hs
          cases he : execExt st ext with
          | none => simp [he] at hs
          | some s0 =>
            simp only [he, Option.some.injEq] at hs
            subst hs
            simp only [hstepEq, hf, hd, hde, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            simp [execExt_cost he]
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
    Termination-sensitive constant-time non-interference:
    1. **Termination equivalence:** for any secret-varying inputs agreeing on public inputs
       (`publicEq in1 in2`), one terminates iff the other terminates (closing secret-dependent
       trap and divergence channels).
    2. **Trace & output equality:** whenever both runs halt, they produce identical public outputs,
       identical `ObsEvent` traces (PC, memory address, non-Zkt division operands, per-step `CostVec`),
       and identical total `CostVec`. -/
def ConstantTimeNI {In PubOut : Type}
    (publicEq : In → In → Prop)
    (runRel : In → RunOutcome PubOut → Prop) : Prop :=
  (∀ in1 in2,
    publicEq in1 in2 →
    ((∃ out1, runRel in1 out1) ↔ (∃ out2, runRel in2 out2))) ∧
  (∀ in1 in2 out1 out2,
    publicEq in1 in2 →
    runRel in1 out1 →
    runRel in2 out2 →
    out1.pubOut = out2.pubOut ∧
    out1.trace = out2.trace ∧
    out1.cost = out2.cost)

/-- **Hyperproperty #2 (`DeclassifyingNI`):**
    Termination-sensitive declassifying constant-time non-interference:
    for any two runs agreeing on public inputs (`publicEq in1 in2`) AND on the explicit
    declassification projection (`declassifyFn in1 = declassifyFn in2`), they have equivalent
    termination behavior AND whenever both halt, they produce identical public outputs,
    identical `ObsEvent` traces, and identical total `CostVec`. -/
def DeclassifyingNI {In PubOut Decl : Type}
    (publicEq : In → In → Prop)
    (declassifyFn : In → Decl)
    (runRel : In → RunOutcome PubOut → Prop) : Prop :=
  (∀ in1 in2,
    publicEq in1 in2 →
    declassifyFn in1 = declassifyFn in2 →
    ((∃ out1, runRel in1 out1) ↔ (∃ out2, runRel in2 out2))) ∧
  (∀ in1 in2 out1 out2,
    publicEq in1 in2 →
    declassifyFn in1 = declassifyFn in2 →
    runRel in1 out1 →
    runRel in2 out2 →
    out1.pubOut = out2.pubOut ∧
    out1.trace = out2.trace ∧
    out1.cost = out2.cost)

/-- Strict constant-time non-interference is the special case of declassifying NI with
    constant/unit declassification. -/
theorem constantTimeNI_iff_declassifyingNI_unit {In PubOut : Type}
    (publicEq : In → In → Prop) (runRel : In → RunOutcome PubOut → Prop) :
    ConstantTimeNI publicEq runRel ↔
      DeclassifyingNI publicEq (fun _ => ()) runRel := by
  constructor
  · intro ⟨hterm, hdet⟩
    exact ⟨fun in1 in2 hpub _ => hterm in1 in2 hpub,
           fun in1 in2 out1 out2 hpub _ r1 r2 => hdet in1 in2 out1 out2 hpub r1 r2⟩
  · intro ⟨hterm, hdet⟩
    exact ⟨fun in1 in2 hpub => hterm in1 in2 hpub rfl,
           fun in1 in2 out1 out2 hpub r1 r2 => hdet in1 in2 out1 out2 hpub rfl r1 r2⟩

/-- **Hyperproperty #3 (`DiffPrivate`):**
    Symmetrized exact rational multiplicative differential privacy bound over a finite
    entropy-tape distribution: for any adjacent databases (`adj db1 db2 ∨ adj db2 db1`),
    `Pr[M(db1) ∈ S] ≤ expBound(epsNum / epsDen) * Pr[M(db2) ∈ S]` in BOTH directions. -/
def DiffPrivate {In Out : Type}
    (adj : In → In → Prop)
    (epsNum epsDen : Nat) (hDen : 0 < epsDen)
    (tapeD : FinDist EntropyTape)
    (mech : In → EntropyTape → Out) : Prop :=
  ∀ db1 db2 (S : Out → Bool),
    (adj db1 db2 ∨ adj db2 db1) →
    NNRat.le
      (probOf (FinDist.map (mech db1) tapeD) S)
      (NNRat.mul (expBound epsNum epsDen hDen) (probOf (FinDist.map (mech db2) tapeD) S))

/-- Symmetrization soundness check: even if `adj` is asymmetric (`adj a b` without `adj b a`),
    `DiffPrivate` enforces the privacy inequality in BOTH directions! -/
theorem diffPrivate_symm_enforced {In Out : Type}
    {adj : In → In → Prop} {epsNum epsDen : Nat} {hDen : 0 < epsDen}
    {tapeD : FinDist EntropyTape} {mech : In → EntropyTape → Out}
    (hdp : DiffPrivate adj epsNum epsDen hDen tapeD mech)
    {db1 db2 : In} (hadj : adj db1 db2) (S : Out → Bool) :
    NNRat.le
      (probOf (FinDist.map (mech db1) tapeD) S)
      (NNRat.mul (expBound epsNum epsDen hDen) (probOf (FinDist.map (mech db2) tapeD) S)) ∧
    NNRat.le
      (probOf (FinDist.map (mech db2) tapeD) S)
      (NNRat.mul (expBound epsNum epsDen hDen) (probOf (FinDist.map (mech db1) tapeD) S)) :=
  ⟨hdp db1 db2 S (Or.inl hadj), hdp db2 db1 S (Or.inr hadj)⟩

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

/-- **Hyperproperty #7 (`ZkWitnessHiding` — Simulator-Based Honest-Verifier Zero-Knowledge):**
    There exists a witness-independent simulator `(sim, simTapeD)` depending ONLY on the public
    statement `stmt` (never on the prover's witness `w`) such that for every valid pair
    `rel stmt w`, the verifier's real transcript distribution over `tapeD` assigns identical
    exact rational probability mass to every view `v` as the simulator's distribution over `simTapeD`. -/
def ZkWitnessHiding {Stmt Wit View : Type} [DecidableEq View]
    (rel : Stmt → Wit → Prop)
    (tapeD : FinDist EntropyTape)
    (verifierView : Stmt → Wit → EntropyTape → View) : Prop :=
  ∃ (sim : Stmt → EntropyTape → View) (simTapeD : FinDist EntropyTape),
    ∀ stmt w,
      rel stmt w →
      ∀ v : View,
        NNRat.equiv
          (massAt (FinDist.map (verifierView stmt w) tapeD) v)
          (massAt (FinDist.map (sim stmt) simTapeD) v)

/-- Simulator-based HVZK (`ZkWitnessHiding`) directly implies witness indistinguishability. -/
theorem zkWitnessHiding_implies_wi {Stmt Wit View : Type} [DecidableEq View]
    {rel : Stmt → Wit → Prop} {tapeD : FinDist EntropyTape}
    {verifierView : Stmt → Wit → EntropyTape → View}
    (hzk : ZkWitnessHiding rel tapeD verifierView)
    {stmt : Stmt} {w1 w2 : Wit} (hw1 : rel stmt w1) (hw2 : rel stmt w2) (v : View) :
    NNRat.equiv
      (massAt (FinDist.map (verifierView stmt w1) tapeD) v)
      (massAt (FinDist.map (verifierView stmt w2) tapeD) v) := by
  obtain ⟨sim, simTapeD, hsim⟩ := hzk
  exact NNRat.equiv_trans (hsim stmt w1 hw1 v) (NNRat.equiv_symm (hsim stmt w2 hw2 v))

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
  tvDistance_zero_of_pointwise _ _ (zkWitnessHiding_implies_wi hzk hw1 hw2)

/-- Black-box simulator HVZK over a keyed family of relations `relFamily : Key → Stmt → Wit → Prop`:
    a single simulator `(sim, simTapeD)` (without access to the secret key/trapdoor `k` or witness `w`)
    must reproduce the verifier view distribution across EVERY relation `relFamily k` in the family.
    Strictly separates genuine zero-knowledge from witness-indistinguishability even when EVERY
    relation `relFamily k` is a unique-witness relation (including `k = 0`, where `stmt = w`)! -/
def ZkFamilyHVZK {Key Stmt Wit View : Type} [DecidableEq View]
    (relFamily : Key → Stmt → Wit → Prop)
    (tapeD : FinDist EntropyTape)
    (verifierView : Stmt → Wit → EntropyTape → View) : Prop :=
  ∃ (sim : Stmt → EntropyTape → View) (simTapeD : FinDist EntropyTape),
    ∀ k stmt w,
      relFamily k stmt w →
      ∀ v : View,
        NNRat.equiv
          (massAt (FinDist.map (verifierView stmt w) tapeD) v)
          (massAt (FinDist.map (sim stmt) simTapeD) v)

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
    stepWithObs st = some (st', { pc := st.pc, memAddr := instrMemAddr st i,
                                  varLatencyOps := instrVarLatencyObs st i, cost := instrCost i }) := by
  unfold stepWithObs
  rw [hstep]
  dsimp only
  rw [hfetch]
  dsimp only
  rw [decode_encode i hv]

theorem stepNWithObs_cons {n : Nat} {s s1 s2 : MachineState} {ev : ObsEvent} {tr : List ObsEvent}
    (h1 : stepWithObs s = some (s1, ev))
    (h2 : stepNWithObs n s1 = some (s2, tr)) :
    stepNWithObs (n + 1) s = some (s2, ev :: tr) := by
  unfold stepNWithObs
  rw [h1]
  dsimp only
  rw [h2]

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

/-- Proved concrete RV64IM constant-time non-interference theorem (including termination
    equivalence): `ctConstTimeProg` terminates in 2 steps for all inputs and leaks zero secret
    bits via output, PC trace, memory address trace, non-Zkt operands, or `CostVec`. -/
theorem ctConstTimeProg_constantTimeNI :
    ConstantTimeNI
      (fun (a b : U64 × U64) => a.1 = b.1)
      (Rv64RunOutcome (initPubSecState ctConstTimeProg) HALT_ADDR (fun s => s.getReg .x10)) := by
  have hhalts : ∀ p : U64 × U64,
      ∃ out, Rv64RunOutcome (initPubSecState ctConstTimeProg) HALT_ADDR (fun s => s.getReg .x10) p out := by
    intro p
    let s2 := (((initPubSecState ctConstTimeProg (p.1, p.2))
                  |>.setReg .x10 (p.1 + 0#64)
                  |>.setPC (CODE_BASE + 4#64)
                  |>.addCost { alu := 1 })
                  |>.setReg .x0 ((CODE_BASE + 4#64) + 4#64)
                  |>.setPC (HALT_ADDR &&& 0xfffffffffffffffe#64)
                  |>.addCost { branch := 1 })
    refine ⟨{ pubOut := s2.getReg .x10
              trace  := [{ pc := CODE_BASE, memAddr := none, cost := { alu := 1 } },
                         { pc := CODE_BASE + 4#64, memAddr := none, cost := { branch := 1 } }]
              cost   := s2.cost },
            2, s2, ctConstTimeProg_run p.1 p.2, ?_, rfl, rfl⟩
    change (HALT_ADDR &&& 0xfffffffffffffffe#64) = HALT_ADDR
    decide
  refine ⟨fun in1 in2 _ => ⟨fun _ => hhalts in2, fun _ => hhalts in1⟩, ?_⟩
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
  intro ⟨_, hct⟩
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

/-! #### C3 Counterexamples: Secret-Dependent Trap Channel & Variable-Latency `DIV` Channel -/

/-- Secret-dependent trap binary: `[BEQ x12, x0, +8; 0; RET]`.
    When secret `x12 == 0`, jumps cleanly to `JALR` and halts; when `x12 != 0`, falls through
    to illegal instruction word `0#32` and traps (never reaches `HALT_ADDR`). -/
def trapLeakProg : List InstWord :=
  [encode (.BEQ .x12 .x0 8#13), 0#32, encode (.JALR .x0 .x1 0#12)]

/-- Proved termination-channel rejection: `trapLeakProg` FAILS `ConstantTimeNI` because
    secret `x12 = 0` halts cleanly while secret `x12 = 1` traps on `0#32`! -/
theorem trapLeakProg_not_constantTimeNI :
    ¬ ConstantTimeNI
      (fun (a b : U64 × U64) => a.1 = b.1)
      (Rv64RunOutcome (initPubSecState trapLeakProg) HALT_ADDR (fun s => s.getReg .x10)) := by
  intro ⟨hterm, _⟩
  have hbeqValid : (Instr.BEQ .x12 .x0 8#13).validEncoding := by
    change (8#13 : BitVec 13).toNat % 2 = 0
    decide
  -- Secret = 0 halts cleanly in 2 steps
  have hterm0 : ∃ out1,
      Rv64RunOutcome (initPubSecState trapLeakProg) HALT_ADDR (fun s => s.getReg .x10)
        (0#64, 0#64) out1 := by
    have hc0 : (initPubSecState trapLeakProg (0#64, 0#64)).code CODE_BASE =
        some (encode (.BEQ .x12 .x0 8#13)) := by
      simpa [initPubSecState, trapLeakProg] using loadWords_at CODE_BASE trapLeakProg 0 (by decide)
    have hc2 : (initPubSecState trapLeakProg (0#64, 0#64)).code (CODE_BASE + 8#64) =
        some (encode (.JALR .x0 .x1 0#12)) := by
      simpa [initPubSecState, trapLeakProg] using loadWords_at CODE_BASE trapLeakProg 2 (by decide)
    have hs0 := step_BEQ (initPubSecState trapLeakProg (0#64, 0#64)) .x12 .x0 8#13 hc0
      (by decide) (fun _ => by decide)
    have hcond0 : ((initPubSecState trapLeakProg (0#64, 0#64)).getReg .x12 ==
                   (initPubSecState trapLeakProg (0#64, 0#64)).getReg .x0) = true := by
      simp [initPubSecState, MachineState.getReg]
    have hse8 : BitVec.signExtend 64 8#13 = 8#64 := by decide
    have hpc0 : (initPubSecState trapLeakProg (0#64, 0#64)).pc = CODE_BASE := rfl
    simp only [hcond0, ↓reduceIte, hse8, hpc0] at hs0
    have hobs0 : stepWithObs (initPubSecState trapLeakProg (0#64, 0#64)) =
        some (((initPubSecState trapLeakProg (0#64, 0#64)).setPC (CODE_BASE + 8#64)).addCost { branch := 1 },
              { pc := CODE_BASE, memAddr := none, varLatencyOps := none, cost := { branch := 1 } }) :=
      stepWithObs_of_encode hc0 hbeqValid hs0
    let s1 := ((initPubSecState trapLeakProg (0#64, 0#64)).setPC (CODE_BASE + 8#64)).addCost { branch := 1 }
    have hs1c : s1.code s1.pc = some (encode (.JALR .x0 .x1 0#12)) := by simpa [s1] using hc2
    have hs1x1 : s1.getReg .x1 = HALT_ADDR := by simp [s1, initPubSecState, MachineState.getReg]
    have halign : isAlignedPC ((s1.getReg .x1 + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64) = true := by
      rw [hs1x1]; decide
    have hs1 := step_JALR s1 .x0 .x1 0#12 hs1c halign
    have hobs1 : stepWithObs s1 =
        some (((s1.setReg .x0 (s1.pc + 4#64)).setPC ((s1.getReg .x1 + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64)).addCost { branch := 1 },
              { pc := CODE_BASE + 8#64, memAddr := none, varLatencyOps := none, cost := { branch := 1 } }) :=
      stepWithObs_of_encode hs1c trivial hs1
    let sEnd := ((s1.setReg .x0 (s1.pc + 4#64)).setPC ((s1.getReg .x1 + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64)).addCost { branch := 1 }
    refine ⟨{ pubOut := sEnd.getReg .x10
              trace  := [{ pc := CODE_BASE, memAddr := none, varLatencyOps := none, cost := { branch := 1 } },
                         { pc := CODE_BASE + 8#64, memAddr := none, varLatencyOps := none, cost := { branch := 1 } }]
              cost   := sEnd.cost },
            2, sEnd, ?_, ?_, rfl, rfl⟩
    · exact stepNWithObs_cons hobs0 (stepNWithObs_cons hobs1 rfl)
    · simp only [sEnd, MachineState.pc_addCost, MachineState.pc_setPC, hs1x1]; decide
  -- By termination equivalence, secret = 1 must also halt
  obtain ⟨out2, steps, s2, hrun2, hhalt2, _, _⟩ := (hterm (0#64, 0#64) (0#64, 1#64) rfl).mp hterm0
  -- Yet secret = 1 traps on word 1 (`0#32`, illegal instruction) and can never reach HALT_ADDR
  have hc0 : (initPubSecState trapLeakProg (0#64, 1#64)).code CODE_BASE =
      some (encode (.BEQ .x12 .x0 8#13)) := by
    simpa [initPubSecState, trapLeakProg] using loadWords_at CODE_BASE trapLeakProg 0 (by decide)
  have hc1 : (initPubSecState trapLeakProg (0#64, 1#64)).code (CODE_BASE + 4#64) = some 0#32 := by
    simpa [initPubSecState, trapLeakProg] using loadWords_at CODE_BASE trapLeakProg 1 (by decide)
  have hs0 := step_BEQ (initPubSecState trapLeakProg (0#64, 1#64)) .x12 .x0 8#13 hc0
    (by decide) (fun _ => by decide)
  have hcond1 : ((initPubSecState trapLeakProg (0#64, 1#64)).getReg .x12 ==
                 (initPubSecState trapLeakProg (0#64, 1#64)).getReg .x0) = false := by
    simp [initPubSecState, MachineState.getReg]
  have hpc0' : (initPubSecState trapLeakProg (0#64, 1#64)).pc = CODE_BASE := rfl
  simp only [hcond1, Bool.false_eq_true, ↓reduceIte, hpc0'] at hs0
  have hobs0 : stepWithObs (initPubSecState trapLeakProg (0#64, 1#64)) =
      some (((initPubSecState trapLeakProg (0#64, 1#64)).setPC (CODE_BASE + 4#64)).addCost { branch := 1 },
            { pc := CODE_BASE, memAddr := none, varLatencyOps := none, cost := { branch := 1 } }) :=
    stepWithObs_of_encode hc0 hbeqValid hs0
  let stTrap := ((initPubSecState trapLeakProg (0#64, 1#64)).setPC (CODE_BASE + 4#64)).addCost { branch := 1 }
  have htrapNone : stepWithObs stTrap = none := by
    unfold stepWithObs step
    have hcodeTrap : stTrap.code stTrap.pc = some 0#32 := by simpa [stTrap] using hc1
    have hdec0 : decode 0#32 = none := by decide
    have hdecExt0 : decodeExt 0#32 = none := by decide
    simp [hcodeTrap, hdec0, hdecExt0]
  match steps with
  | 0 =>
    simp only [stepNWithObs, Option.some.injEq, Prod.mk.injEq] at hrun2
    obtain ⟨rfl, _⟩ := hrun2
    have hne : CODE_BASE ≠ HALT_ADDR := by decide
    exact absurd hhalt2 hne
  | 1 =>
    unfold stepNWithObs at hrun2
    rw [hobs0] at hrun2
    simp only [stepNWithObs, Option.some.injEq, Prod.mk.injEq] at hrun2
    obtain ⟨rfl, _⟩ := hrun2
    have hne : CODE_BASE + 4#64 ≠ HALT_ADDR := by decide
    exact absurd hhalt2 hne
  | k + 2 =>
    unfold stepNWithObs at hrun2
    rw [hobs0] at hrun2
    dsimp only at hrun2
    unfold stepNWithObs at hrun2
    rw [htrapNone] at hrun2
    simp at hrun2

/-- Variable-latency division side-channel binary: `[DIV x10, x12, x11; ADDI x10, x0, 0; RET]`.
    Overwrites `x10` with constant `0`, executes identical PCs and `CostVec`, yet executes a
    non-Zkt hardware `DIV` directly on secret register `x12`! -/
def divLeakProg : List InstWord :=
  [encode (.DIV .x10 .x12 .x11),
   encode (.ADDI .x10 .x0 0#12),
   encode (.JALR .x0 .x1 0#12)]

private theorem step_DIV_helper (s : MachineState) (rd rs1 rs2 : Reg)
    (h : s.code s.pc = some (encode (.DIV rd rs1 rs2))) :
    step s = some (((s.setReg rd (rvDiv64 (s.getReg rs1) (s.getReg rs2))).setPC (s.pc + 4#64)).addCost { mulDiv := 1 }) := by
  rw [step_encode s (.DIV rd rs1 rs2) h trivial]; rfl

private theorem divLeakProg_run (pub sec : U64) :
    ∃ sEnd,
      stepNWithObs 3 (initPubSecState divLeakProg (pub, sec)) =
        some (sEnd,
              [{ pc := CODE_BASE, memAddr := none, varLatencyOps := some (sec, pub), cost := { mulDiv := 1 } },
               { pc := CODE_BASE + 4#64, memAddr := none, varLatencyOps := none, cost := { alu := 1 } },
               { pc := CODE_BASE + 8#64, memAddr := none, varLatencyOps := none, cost := { branch := 1 } }]) ∧
      sEnd.pc = HALT_ADDR := by
  have hc0 : (initPubSecState divLeakProg (pub, sec)).code CODE_BASE =
      some (encode (.DIV .x10 .x12 .x11)) := by
    simpa [initPubSecState, divLeakProg] using loadWords_at CODE_BASE divLeakProg 0 (by decide)
  have hc1 : (initPubSecState divLeakProg (pub, sec)).code (CODE_BASE + 4#64) =
      some (encode (.ADDI .x10 .x0 0#12)) := by
    simpa [initPubSecState, divLeakProg] using loadWords_at CODE_BASE divLeakProg 1 (by decide)
  have hc2 : (initPubSecState divLeakProg (pub, sec)).code (CODE_BASE + 8#64) =
      some (encode (.JALR .x0 .x1 0#12)) := by
    simpa [initPubSecState, divLeakProg] using loadWords_at CODE_BASE divLeakProg 2 (by decide)
  have hs0 := step_DIV_helper (initPubSecState divLeakProg (pub, sec)) .x10 .x12 .x11 hc0
  have hobs0 : stepWithObs (initPubSecState divLeakProg (pub, sec)) =
      some ((((initPubSecState divLeakProg (pub, sec)).setReg .x10 (rvDiv64 sec pub)).setPC (CODE_BASE + 4#64)).addCost { mulDiv := 1 },
            { pc := CODE_BASE, memAddr := none, varLatencyOps := some (sec, pub), cost := { mulDiv := 1 } }) := by
    have h := stepWithObs_of_encode hc0 trivial hs0
    simpa [initPubSecState, MachineState.getReg, instrVarLatencyObs, instrMemAddr,
           instrReadFootprint, instrWriteFootprint, instrCost] using h
  let s1 := (((initPubSecState divLeakProg (pub, sec)).setReg .x10 (rvDiv64 sec pub)).setPC (CODE_BASE + 4#64)).addCost { mulDiv := 1 }
  have hs1c : s1.code s1.pc = some (encode (.ADDI .x10 .x0 0#12)) := by simpa [s1] using hc1
  have hs1 := step_ADDI s1 .x10 .x0 0#12 hs1c
  have hobs1 := stepWithObs_of_encode hs1c trivial hs1
  let s2 := ((s1.setReg .x10 (s1.getReg .x0 + BitVec.signExtend 64 0#12)).setPC (s1.pc + 4#64)).addCost { alu := 1 }
  have hpc2 : s2.pc = CODE_BASE + 8#64 := by
    change (CODE_BASE + 4#64) + 4#64 = CODE_BASE + 8#64; decide
  have hs2c : s2.code s2.pc = some (encode (.JALR .x0 .x1 0#12)) := by
    rw [hpc2]; simpa [s2, s1] using hc2
  have hs2x1 : s2.getReg .x1 = HALT_ADDR := by
    simp [s2, s1, initPubSecState, MachineState.getReg, MachineState.setReg]
  have halign : isAlignedPC ((s2.getReg .x1 + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64) = true := by
    rw [hs2x1]; decide
  have hs2 := step_JALR s2 .x0 .x1 0#12 hs2c halign
  have hobs2 : stepWithObs s2 =
      some ((((s2.setReg .x0 (s2.pc + 4#64)).setPC ((s2.getReg .x1 + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64)).addCost { branch := 1 }),
            { pc := CODE_BASE + 8#64, memAddr := none, varLatencyOps := none, cost := { branch := 1 } }) := by
    have h := stepWithObs_of_encode hs2c trivial hs2
    rwa [hpc2] at h
  let sEnd := ((s2.setReg .x0 (s2.pc + 4#64)).setPC ((s2.getReg .x1 + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64)).addCost { branch := 1 }
  refine ⟨sEnd, ?_, ?_⟩
  · unfold stepNWithObs; rw [hobs0]; dsimp only
    unfold stepNWithObs; rw [hobs1]; dsimp only
    unfold stepNWithObs; rw [hobs2]; rfl
  · simp only [sEnd, MachineState.pc_addCost, MachineState.pc_setPC, hs2x1]; decide

/-- Proved non-Zkt division timing-channel rejection: `divLeakProg` FAILS `ConstantTimeNI`
    even though outputs (`0#64`), PCs, memory addresses, and `CostVec`s are all identical,
    because `ObsEvent.varLatencyOps` exposes the secret dividend in `DIV x10, x12, x11`! -/
theorem divLeakProg_not_constantTimeNI :
    ¬ ConstantTimeNI
      (fun (a b : U64 × U64) => a.1 = b.1)
      (Rv64RunOutcome (initPubSecState divLeakProg) HALT_ADDR (fun s => s.getReg .x10)) := by
  intro ⟨_, hct⟩
  obtain ⟨sA, hrA, hhA⟩ := divLeakProg_run 2#64 10#64
  obtain ⟨sB, hrB, hhB⟩ := divLeakProg_run 2#64 20#64
  have hres := hct (2#64, 10#64) (2#64, 20#64)
    { pubOut := sA.getReg .x10
      trace  := [{ pc := CODE_BASE, memAddr := none, varLatencyOps := some (10#64, 2#64), cost := { mulDiv := 1 } },
                 { pc := CODE_BASE + 4#64, memAddr := none, varLatencyOps := none, cost := { alu := 1 } },
                 { pc := CODE_BASE + 8#64, memAddr := none, varLatencyOps := none, cost := { branch := 1 } }]
      cost   := sA.cost }
    { pubOut := sB.getReg .x10
      trace  := [{ pc := CODE_BASE, memAddr := none, varLatencyOps := some (20#64, 2#64), cost := { mulDiv := 1 } },
                 { pc := CODE_BASE + 4#64, memAddr := none, varLatencyOps := none, cost := { alu := 1 } },
                 { pc := CODE_BASE + 8#64, memAddr := none, varLatencyOps := none, cost := { branch := 1 } }]
      cost   := sB.cost }
    rfl
    ⟨3, sA, hrA, hhA, rfl, rfl⟩
    ⟨3, sB, hrB, hhB, rfl, rfl⟩
  have htrEq := hres.2.1
  dsimp only at htrEq
  have h0 : some (10#64, 2#64) = some (20#64, 2#64) :=
    congrArg (fun tr => (tr.headD { pc := 0#64, memAddr := none, cost := CostVec.zero }).varLatencyOps) htrEq
  have h1020 : (10#64 : U64) = 20#64 := (Prod.mk.inj (Option.some.inj h0)).1
  exact absurd h1020 (by decide)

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
  have htot : ∀ inp, ∃ out, sealedAuctionRun inp out := by
    intro ⟨s, c⟩
    cases c with
    | bid _ _ => exact ⟨_, rfl⟩
    | close =>
      by_cases h : s.closed = false
      · simp only [sealedAuctionRun, h, ↓reduceIte]; exact ⟨_, rfl⟩
      · simp only [sealedAuctionRun, h]; exact ⟨_, rfl⟩
  refine ⟨fun in1 in2 _ _ => ⟨fun _ => htot in2, fun _ => htot in1⟩, ?_⟩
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

/-! #### End-to-End Branchless RV64IM `SealedAuction` `DeclassifyingNI` over `stepNWithObs` -/

/-- Architectural 2-bidder `SealedAuction` input bundle:
    public `(closed, winner, cmd)` + secret `(bid0, bid1)`. -/
structure Rv64AuctionInput where
  closed : U64  -- `0#64` = open, `1#64` = closed
  winner : U64  -- current public winner
  cmd    : U64  -- `0#64` = bid, `1#64` = close
  bid0   : U64  -- secret bid 0
  bid1   : U64  -- secret bid 1
  deriving DecidableEq, BEq, Repr

/-- 10-instruction 100% branchless, Zkt-clean RV64IM `SealedAuction` binary:
    - Computes `argmax2(bid0, bid1) = (bid0 <u bid1) ? 1 : 0` via `SLTU` (branchless).
    - Computes `doReveal = (closed == 0) & (cmd == 1)` via `SLTIU`/`XORI`/`AND` (branchless).
    - Uses constant-time bitmask `mask = 0 - doReveal` to select `argmax2` on open→close
      and `winner` otherwise, writing the result to `x10` and halting via `JALR x0, x1, 0`. -/
def rv64SealedAuctionProg : List InstWord :=
  [ encode (.SLTU  .x5  .x14 .x15)
  , encode (.SLTIU .x6  .x11 1#12)
  , encode (.XORI  .x7  .x13 1#12)
  , encode (.SLTIU .x7  .x7  1#12)
  , encode (.AND   .x6  .x6  .x7)
  , encode (.SUB   .x6  .x0  .x6)
  , encode (.XOR   .x8  .x5  .x12)
  , encode (.AND   .x8  .x8  .x6)
  , encode (.XOR   .x10 .x12 .x8)
  , encode (.JALR  .x0  .x1  0#12) ]

/-- Initial RV64IM state loading public `(closed, winner, cmd)` into `(x11, x12, x13)`
    and secret `(bid0, bid1)` into `(x14, x15)`. -/
def initRv64AuctionState (prog : List InstWord) (inp : Rv64AuctionInput) : MachineState :=
  { regs := fun r => match r with
      | .x1  => HALT_ADDR
      | .x11 => inp.closed
      | .x12 => inp.winner
      | .x13 => inp.cmd
      | .x14 => inp.bid0
      | .x15 => inp.bid1
      | _    => 0#64
    mem  := fun _ => 0#8
    code := loadWords CODE_BASE prog
    pc   := CODE_BASE
    cost := CostVec.zero }

/-- Public input equivalence for RV64IM `SealedAuction`: agrees on public `(closed, winner, cmd)`
    while secret `(bid0, bid1)` may vary arbitrarily. -/
def rv64AuctionPublicEq (a b : Rv64AuctionInput) : Prop :=
  a.closed = b.closed ∧ a.winner = b.winner ∧ a.cmd = b.cmd

/-- Explicit declassification rule for RV64IM `SealedAuction`: releases `argmax2(bid0, bid1)`
    ONLY when `closed == 0#64 ∧ cmd == 1#64`. -/
def rv64AuctionDeclassify (inp : Rv64AuctionInput) : Option U64 :=
  if inp.closed == 0#64 && inp.cmd == 1#64 then
    some (if BitVec.ult inp.bid0 inp.bid1 then 1#64 else 0#64)
  else
    none

/-- Exact constant-time side-channel observation trace of `rv64SealedAuctionProg`
    (strictly independent of all registers, public or secret). -/
def rv64AuctionTrace : List ObsEvent :=
  [ { pc := CODE_BASE + 0#64,  memAddr := none, varLatencyOps := none, cost := { alu := 1 } }
  , { pc := CODE_BASE + 4#64,  memAddr := none, varLatencyOps := none, cost := { alu := 1 } }
  , { pc := CODE_BASE + 8#64,  memAddr := none, varLatencyOps := none, cost := { alu := 1 } }
  , { pc := CODE_BASE + 12#64, memAddr := none, varLatencyOps := none, cost := { alu := 1 } }
  , { pc := CODE_BASE + 16#64, memAddr := none, varLatencyOps := none, cost := { alu := 1 } }
  , { pc := CODE_BASE + 20#64, memAddr := none, varLatencyOps := none, cost := { alu := 1 } }
  , { pc := CODE_BASE + 24#64, memAddr := none, varLatencyOps := none, cost := { alu := 1 } }
  , { pc := CODE_BASE + 28#64, memAddr := none, varLatencyOps := none, cost := { alu := 1 } }
  , { pc := CODE_BASE + 32#64, memAddr := none, varLatencyOps := none, cost := { alu := 1 } }
  , { pc := CODE_BASE + 36#64, memAddr := none, varLatencyOps := none, cost := { branch := 1 } } ]

/-- Exact semantic specification output of `rv64SealedAuctionProg`. -/
def rv64AuctionExpectedOut (inp : Rv64AuctionInput) : U64 :=
  if inp.closed == 0#64 && inp.cmd == 1#64 then
    if BitVec.ult inp.bid0 inp.bid1 then 1#64 else 0#64
  else
    inp.winner

private theorem ult_one_iff_eq_zero (x : U64) : BitVec.ult x 1#64 = (x == 0#64) := by
  cases h : (x == 0#64) with
  | true =>
    have hx : x = 0#64 := beq_iff_eq.mp h
    subst hx; decide
  | false =>
    have hne : x ≠ 0#64 := fun hx => by subst hx; simp at h
    have hpos : 0 < x.toNat := by
      cases hn : x.toNat with
      | zero => exact absurd (BitVec.eq_of_toNat_eq hn) hne
      | succ _ => exact Nat.succ_pos _
    unfold BitVec.ult
    simp only [BitVec.toNat_ofNat, Nat.one_mod, decide_eq_false_iff_not]
    omega

private theorem xor_one_eq_zero_iff (x : U64) : ((x ^^^ 1#64) == 0#64) = (x == 1#64) := by
  cases h : (x == 1#64) with
  | true =>
    have hx : x = 1#64 := beq_iff_eq.mp h
    subst hx; decide
  | false =>
    have hne : x ≠ 1#64 := fun hx => by subst hx; simp at h
    apply beq_false_of_ne
    intro hxz
    apply hne
    calc
      x = x ^^^ 0#64 := by rw [BitVec.xor_zero]
      _ = x ^^^ (1#64 ^^^ 1#64) := by rw [BitVec.xor_self]
      _ = (x ^^^ 1#64) ^^^ 1#64 := (BitVec.xor_assoc x 1#64 1#64).symm
      _ = 0#64 ^^^ 1#64 := by rw [hxz]
      _ = 1#64 := by rw [BitVec.zero_xor]

private theorem branchless_select_eq (winner argmax : U64) (cond : Bool) :
    let flag : U64 := if cond then 1#64 else 0#64
    let mask : U64 := 0#64 - flag
    winner ^^^ ((argmax ^^^ winner) &&& mask) = if cond then argmax else winner := by
  cases cond with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have h0 : (0#64 : U64) - 0#64 = 0#64 := by decide
    rw [h0, BitVec.and_zero, BitVec.xor_zero]
  | true =>
    simp only [↓reduceIte]
    have h1 : (0#64 : U64) - 1#64 = BitVec.allOnes 64 := by decide
    rw [h1, BitVec.and_allOnes]
    calc
      winner ^^^ (argmax ^^^ winner)
        = (winner ^^^ argmax) ^^^ winner := (BitVec.xor_assoc winner argmax winner).symm
      _ = (argmax ^^^ winner) ^^^ winner := by rw [BitVec.xor_comm winner argmax]
      _ = argmax ^^^ (winner ^^^ winner) := BitVec.xor_assoc argmax winner winner
      _ = argmax ^^^ 0#64 := by rw [BitVec.xor_self]
      _ = argmax := by rw [BitVec.xor_zero]

private theorem rv64SealedAuctionProg_exec (inp : Rv64AuctionInput) :
    ∃ sEnd : MachineState,
      stepNWithObs 10 (initRv64AuctionState rv64SealedAuctionProg inp) =
        some (sEnd, rv64AuctionTrace) ∧
      sEnd.pc = HALT_ADDR ∧
      sEnd.getReg .x10 = rv64AuctionExpectedOut inp ∧
      sEnd.cost = { alu := 9, mem := 0, branch := 1, mulDiv := 0 } ∧
      stepWithObs sEnd = none := by
  let s0 := initRv64AuctionState rv64SealedAuctionProg inp
  have hcode : ∀ k (hk : k < rv64SealedAuctionProg.length),
      s0.code (CODE_BASE + BitVec.ofNat 64 (4 * k)) = some rv64SealedAuctionProg[k] := by
    intro k hk
    have hlt : 4 * k < 2 ^ 64 := by
      have : rv64SealedAuctionProg.length = 10 := rfl
      omega
    have hlw := loadWords_at CODE_BASE rv64SealedAuctionProg k hlt
    rw [List.getElem?_eq_getElem hk] at hlw
    exact hlw
  have hpc0 : s0.pc = CODE_BASE := rfl
  have hc0 : s0.code s0.pc = some (encode (.SLTU .x5 .x14 .x15)) := by
    rw [hpc0]
    simpa [s0, rv64SealedAuctionProg] using hcode 0 (by decide)
  let s1 := ((s0.setReg .x5 (if BitVec.ult (s0.getReg .x14) (s0.getReg .x15) then 1#64 else 0#64)).setPC (CODE_BASE + 4#64)).addCost { alu := 1 }
  have hobs0 : stepWithObs s0 = some (s1, { pc := CODE_BASE + 0#64, memAddr := none, varLatencyOps := none, cost := { alu := 1 } }) := by
    have hs := step_SLTU s0 .x5 .x14 .x15 hc0
    have h := stepWithObs_of_encode hc0 trivial hs
    simpa [s1, hpc0, instrMemAddr, instrReadFootprint, instrWriteFootprint, instrVarLatencyObs, instrCost] using h
  have hpc1 : s1.pc = CODE_BASE + 4#64 := rfl
  have hc1 : s1.code s1.pc = some (encode (.SLTIU .x6 .x11 1#12)) := by
    simpa [s1, s0, rv64SealedAuctionProg] using hcode 1 (by decide)
  let s2 := ((s1.setReg .x6 (if BitVec.ult (s1.getReg .x11) (BitVec.signExtend 64 1#12) then 1#64 else 0#64)).setPC (CODE_BASE + 8#64)).addCost { alu := 1 }
  have hpc1_4 : (CODE_BASE + 4#64) + 4#64 = CODE_BASE + 8#64 := by decide
  have hobs1 : stepWithObs s1 = some (s2, { pc := CODE_BASE + 4#64, memAddr := none, varLatencyOps := none, cost := { alu := 1 } }) := by
    have hs := step_SLTIU s1 .x6 .x11 1#12 hc1
    rw [hpc1, hpc1_4] at hs
    exact stepWithObs_of_encode hc1 trivial hs
  have hpc2 : s2.pc = CODE_BASE + 8#64 := rfl
  have hc2 : s2.code s2.pc = some (encode (.XORI .x7 .x13 1#12)) := by
    simpa [s2, s1, s0, rv64SealedAuctionProg] using hcode 2 (by decide)
  let s3 := ((s2.setReg .x7 (s2.getReg .x13 ^^^ BitVec.signExtend 64 1#12)).setPC (CODE_BASE + 12#64)).addCost { alu := 1 }
  have hpc2_4 : (CODE_BASE + 8#64) + 4#64 = CODE_BASE + 12#64 := by decide
  have hobs2 : stepWithObs s2 = some (s3, { pc := CODE_BASE + 8#64, memAddr := none, varLatencyOps := none, cost := { alu := 1 } }) := by
    have hs := step_XORI s2 .x7 .x13 1#12 hc2
    rw [hpc2, hpc2_4] at hs
    exact stepWithObs_of_encode hc2 trivial hs
  have hpc3 : s3.pc = CODE_BASE + 12#64 := rfl
  have hc3 : s3.code s3.pc = some (encode (.SLTIU .x7 .x7 1#12)) := by
    simpa [s3, s2, s1, s0, rv64SealedAuctionProg] using hcode 3 (by decide)
  let s4 := ((s3.setReg .x7 (if BitVec.ult (s3.getReg .x7) (BitVec.signExtend 64 1#12) then 1#64 else 0#64)).setPC (CODE_BASE + 16#64)).addCost { alu := 1 }
  have hpc3_4 : (CODE_BASE + 12#64) + 4#64 = CODE_BASE + 16#64 := by decide
  have hobs3 : stepWithObs s3 = some (s4, { pc := CODE_BASE + 12#64, memAddr := none, varLatencyOps := none, cost := { alu := 1 } }) := by
    have hs := step_SLTIU s3 .x7 .x7 1#12 hc3
    rw [hpc3, hpc3_4] at hs
    exact stepWithObs_of_encode hc3 trivial hs
  have hpc4 : s4.pc = CODE_BASE + 16#64 := rfl
  have hc4 : s4.code s4.pc = some (encode (.AND .x6 .x6 .x7)) := by
    simpa [s4, s3, s2, s1, s0, rv64SealedAuctionProg] using hcode 4 (by decide)
  let s5 := ((s4.setReg .x6 (s4.getReg .x6 &&& s4.getReg .x7)).setPC (CODE_BASE + 20#64)).addCost { alu := 1 }
  have hpc4_4 : (CODE_BASE + 16#64) + 4#64 = CODE_BASE + 20#64 := by decide
  have hobs4 : stepWithObs s4 = some (s5, { pc := CODE_BASE + 16#64, memAddr := none, varLatencyOps := none, cost := { alu := 1 } }) := by
    have hs := step_AND s4 .x6 .x6 .x7 hc4
    rw [hpc4, hpc4_4] at hs
    exact stepWithObs_of_encode hc4 trivial hs
  have hpc5 : s5.pc = CODE_BASE + 20#64 := rfl
  have hc5 : s5.code s5.pc = some (encode (.SUB .x6 .x0 .x6)) := by
    simpa [s5, s4, s3, s2, s1, s0, rv64SealedAuctionProg] using hcode 5 (by decide)
  let s6 := ((s5.setReg .x6 (s5.getReg .x0 - s5.getReg .x6)).setPC (CODE_BASE + 24#64)).addCost { alu := 1 }
  have hpc5_4 : (CODE_BASE + 20#64) + 4#64 = CODE_BASE + 24#64 := by decide
  have hobs5 : stepWithObs s5 = some (s6, { pc := CODE_BASE + 20#64, memAddr := none, varLatencyOps := none, cost := { alu := 1 } }) := by
    have hs := step_SUB s5 .x6 .x0 .x6 hc5
    rw [hpc5, hpc5_4] at hs
    exact stepWithObs_of_encode hc5 trivial hs
  have hpc6 : s6.pc = CODE_BASE + 24#64 := rfl
  have hc6 : s6.code s6.pc = some (encode (.XOR .x8 .x5 .x12)) := by
    simpa [s6, s5, s4, s3, s2, s1, s0, rv64SealedAuctionProg] using hcode 6 (by decide)
  let s7 := ((s6.setReg .x8 (s6.getReg .x5 ^^^ s6.getReg .x12)).setPC (CODE_BASE + 28#64)).addCost { alu := 1 }
  have hpc6_4 : (CODE_BASE + 24#64) + 4#64 = CODE_BASE + 28#64 := by decide
  have hobs6 : stepWithObs s6 = some (s7, { pc := CODE_BASE + 24#64, memAddr := none, varLatencyOps := none, cost := { alu := 1 } }) := by
    have hs := step_XOR s6 .x8 .x5 .x12 hc6
    rw [hpc6, hpc6_4] at hs
    exact stepWithObs_of_encode hc6 trivial hs
  have hpc7 : s7.pc = CODE_BASE + 28#64 := rfl
  have hc7 : s7.code s7.pc = some (encode (.AND .x8 .x8 .x6)) := by
    simpa [s7, s6, s5, s4, s3, s2, s1, s0, rv64SealedAuctionProg] using hcode 7 (by decide)
  let s8 := ((s7.setReg .x8 (s7.getReg .x8 &&& s7.getReg .x6)).setPC (CODE_BASE + 32#64)).addCost { alu := 1 }
  have hpc7_4 : (CODE_BASE + 28#64) + 4#64 = CODE_BASE + 32#64 := by decide
  have hobs7 : stepWithObs s7 = some (s8, { pc := CODE_BASE + 28#64, memAddr := none, varLatencyOps := none, cost := { alu := 1 } }) := by
    have hs := step_AND s7 .x8 .x8 .x6 hc7
    rw [hpc7, hpc7_4] at hs
    exact stepWithObs_of_encode hc7 trivial hs
  have hpc8 : s8.pc = CODE_BASE + 32#64 := rfl
  have hc8 : s8.code s8.pc = some (encode (.XOR .x10 .x12 .x8)) := by
    simpa [s8, s7, s6, s5, s4, s3, s2, s1, s0, rv64SealedAuctionProg] using hcode 8 (by decide)
  let s9 := ((s8.setReg .x10 (s8.getReg .x12 ^^^ s8.getReg .x8)).setPC (CODE_BASE + 36#64)).addCost { alu := 1 }
  have hpc8_4 : (CODE_BASE + 32#64) + 4#64 = CODE_BASE + 36#64 := by decide
  have hobs8 : stepWithObs s8 = some (s9, { pc := CODE_BASE + 32#64, memAddr := none, varLatencyOps := none, cost := { alu := 1 } }) := by
    have hs := step_XOR s8 .x10 .x12 .x8 hc8
    rw [hpc8, hpc8_4] at hs
    exact stepWithObs_of_encode hc8 trivial hs
  have hpc9 : s9.pc = CODE_BASE + 36#64 := rfl
  have hc9 : s9.code s9.pc = some (encode (.JALR .x0 .x1 0#12)) := by
    simpa [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, rv64SealedAuctionProg] using hcode 9 (by decide)
  have hs9x1 : s9.getReg .x1 = HALT_ADDR := by
    simp [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, initRv64AuctionState,
          MachineState.getReg, MachineState.setReg]
  have halign : isAlignedPC ((s9.getReg .x1 + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64) = true := by
    rw [hs9x1]; decide
  have hs9 := step_JALR s9 .x0 .x1 0#12 hc9 halign
  let s10 := ((s9.setReg .x0 (s9.pc + 4#64)).setPC ((s9.getReg .x1 + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64)).addCost { branch := 1 }
  have hobs9 : stepWithObs s9 = some (s10, { pc := CODE_BASE + 36#64, memAddr := none, varLatencyOps := none, cost := { branch := 1 } }) :=
    stepWithObs_of_encode hc9 trivial hs9
  have hpc10 : s10.pc = HALT_ADDR := by
    simp only [s10, MachineState.pc_addCost, MachineState.pc_setPC, hs9x1]; decide
  have hnoStep : stepWithObs s10 = none := by
    unfold stepWithObs step
    rw [hpc10]
    have hnone : s10.code HALT_ADDR = none := by
      change loadWords CODE_BASE rv64SealedAuctionProg HALT_ADDR = none
      decide
    simp [hnone]
  have hse1 : BitVec.signExtend 64 1#12 = 1#64 := by decide
  have hval_x5 : s6.getReg .x5 = if BitVec.ult inp.bid0 inp.bid1 then 1#64 else 0#64 := by
    simp [s6, s5, s4, s3, s2, s1, s0, initRv64AuctionState, MachineState.getReg, MachineState.setReg]
  have hval_x6_s4 : s4.getReg .x6 = if inp.closed == 0#64 then 1#64 else 0#64 := by
    simp [s4, s3, s2, s1, s0, initRv64AuctionState, MachineState.getReg, MachineState.setReg,
          hse1, ult_one_iff_eq_zero]
  have hval_x7_s4 : s4.getReg .x7 = if inp.cmd == 1#64 then 1#64 else 0#64 := by
    simp [s4, s3, s2, s1, s0, initRv64AuctionState, MachineState.getReg, MachineState.setReg,
          hse1, ult_one_iff_eq_zero, xor_one_eq_zero_iff]
  have hval_and : s4.getReg .x6 &&& s4.getReg .x7 =
      if inp.closed == 0#64 && inp.cmd == 1#64 then 1#64 else 0#64 := by
    rw [hval_x6_s4, hval_x7_s4]
    cases (inp.closed == 0#64) <;> cases (inp.cmd == 1#64) <;> decide
  have hval_x6_s7 : s7.getReg .x6 = 0#64 - (if inp.closed == 0#64 && inp.cmd == 1#64 then 1#64 else 0#64) := by
    have hs7x6 : s7.getReg .x6 = 0#64 - (s4.getReg .x6 &&& s4.getReg .x7) := by
      simp [s7, s6, s5, MachineState.getReg, MachineState.setReg]
    rw [hs7x6, hval_and]
  have hval_x12 : s8.getReg .x12 = inp.winner := by
    simp [s8, s7, s6, s5, s4, s3, s2, s1, s0, initRv64AuctionState, MachineState.getReg, MachineState.setReg]
  have hval_x10 : s10.getReg .x10 = rv64AuctionExpectedOut inp := by
    have hx10 : s10.getReg .x10 = s8.getReg .x12 ^^^ ((s6.getReg .x5 ^^^ s6.getReg .x12) &&& s7.getReg .x6) := by
      simp [s10, s9, s8, s7, MachineState.getReg, MachineState.setReg]
    have hx12_6 : s6.getReg .x12 = inp.winner := by
      simp [s6, s5, s4, s3, s2, s1, s0, initRv64AuctionState, MachineState.getReg, MachineState.setReg]
    rw [hx10, hval_x12, hx12_6, hval_x5, hval_x6_s7]
    exact branchless_select_eq inp.winner (if BitVec.ult inp.bid0 inp.bid1 then 1#64 else 0#64)
      (inp.closed == 0#64 && inp.cmd == 1#64)
  refine ⟨s10, ?_, hpc10, hval_x10, rfl, hnoStep⟩
  exact stepNWithObs_cons hobs0
    (stepNWithObs_cons hobs1
      (stepNWithObs_cons hobs2
        (stepNWithObs_cons hobs3
          (stepNWithObs_cons hobs4
            (stepNWithObs_cons hobs5
              (stepNWithObs_cons hobs6
                (stepNWithObs_cons hobs7
                  (stepNWithObs_cons hobs8
                    (stepNWithObs_cons hobs9 rfl)))))))))

private theorem rv64SealedAuctionProg_unique_halt (inp : Rv64AuctionInput)
    (steps : Nat) (s' : MachineState) (tr : List ObsEvent)
    (hrun : stepNWithObs steps (initRv64AuctionState rv64SealedAuctionProg inp) = some (s', tr))
    (hhalt : s'.pc = HALT_ADDR) :
    s'.getReg .x10 = rv64AuctionExpectedOut inp ∧
    tr = rv64AuctionTrace ∧
    s'.cost = { alu := 9, mem := 0, branch := 1, mulDiv := 0 } := by
  obtain ⟨sEnd, hrun10, hpc10, hx10, hcost10, hnoStep⟩ := rv64SealedAuctionProg_exec inp
  by_cases hlt : steps < 10
  · obtain ⟨k, hk⟩ : ∃ k, 10 = steps + (k + 1) := ⟨10 - steps - 1, by omega⟩
    rw [hk, stepNWithObs_add, hrun] at hrun10
    simp only [Option.bind_some] at hrun10
    unfold stepNWithObs at hrun10
    have hnone : stepWithObs s' = none := by
      unfold stepWithObs step
      have hcode : s'.code = loadWords CODE_BASE rv64SealedAuctionProg := by
        have hstepN : stepN steps (initRv64AuctionState rv64SealedAuctionProg inp) = some s' := by
          have h := stepNWithObs_fst_eq_stepN steps (initRv64AuctionState rv64SealedAuctionProg inp)
          rw [hrun] at h; exact h.symm
        exact stepN_code hstepN
      rw [hcode, hhalt]
      have hne : loadWords CODE_BASE rv64SealedAuctionProg HALT_ADDR = none := by decide
      simp [hne]
    rw [hnone] at hrun10
    simp at hrun10
  · by_cases heq : steps = 10
    · subst heq
      rw [hrun10, Option.some.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      exact ⟨hx10, rfl, hcost10⟩
    · obtain ⟨k, hk⟩ : ∃ k, steps = 10 + (k + 1) := ⟨steps - 10 - 1, by omega⟩
      rw [hk, stepNWithObs_add, hrun10] at hrun
      simp only [Option.bind_some] at hrun
      unfold stepNWithObs at hrun
      rw [hnoStep] at hrun
      simp at hrun

/-- End-to-end RV64IM `SealedAuction` `DeclassifyingNI` theorem proved DIRECTLY over `stepNWithObs`:
    `rv64SealedAuctionProg` satisfies termination-sensitive constant-time `DeclassifyingNI`,
    releasing `argmax2(bid0, bid1)` ONLY on `closed == 0 ∧ cmd == 1` with identical PC trace,
    memory trace, non-Zkt operand trace, and `CostVec = { alu := 9, branch := 1 }`! -/
theorem rv64SealedAuction_declassifyingNI :
    DeclassifyingNI
      rv64AuctionPublicEq
      rv64AuctionDeclassify
      (Rv64RunOutcome (initRv64AuctionState rv64SealedAuctionProg) HALT_ADDR (fun s => s.getReg .x10)) := by
  have htot : ∀ inp, ∃ out,
      Rv64RunOutcome (initRv64AuctionState rv64SealedAuctionProg) HALT_ADDR (fun s => s.getReg .x10) inp out := by
    intro inp
    obtain ⟨sEnd, hrun, hpc, _, _, _⟩ := rv64SealedAuctionProg_exec inp
    exact ⟨{ pubOut := sEnd.getReg .x10, trace := rv64AuctionTrace, cost := sEnd.cost },
           10, sEnd, hrun, hpc, rfl, rfl⟩
  refine ⟨fun in1 in2 _ _ => ⟨fun _ => htot in2, fun _ => htot in1⟩, ?_⟩
  intro in1 in2 out1 out2 ⟨hcl, hwin, hcmd⟩ hdecl
    ⟨st1, s1, hr1, hh1, ho1, hc1⟩ ⟨st2, s2, hr2, hh2, ho2, hc2⟩
  obtain ⟨hx1, htr1, hcost1⟩ := rv64SealedAuctionProg_unique_halt in1 st1 s1 out1.trace hr1 hh1
  obtain ⟨hx2, htr2, hcost2⟩ := rv64SealedAuctionProg_unique_halt in2 st2 s2 out2.trace hr2 hh2
  have hexpEq : rv64AuctionExpectedOut in1 = rv64AuctionExpectedOut in2 := by
    unfold rv64AuctionDeclassify at hdecl
    unfold rv64AuctionExpectedOut
    rw [← hcl, ← hcmd] at hdecl ⊢
    cases hcond : (in1.closed == 0#64 && in1.cmd == 1#64) with
    | true =>
      simp only [hcond, ↓reduceIte, Option.some.injEq] at hdecl ⊢
      exact hdecl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact hwin
  dsimp only at ho1 ho2
  exact ⟨by rw [ho1, ho2, hx1, hx2, hexpEq],
         htr1.trans htr2.symm,
         by rw [hc1, hc2, hcost1, hcost2]⟩

/-! #### Canonical Independent `k`-Draw Uniform Entropy-Tape Distributions -/

/-- Construct an `EntropyTape` from a finite list of `k` independent random draws
    (zero-padded for indices `≥ draws.length`, avoiding correlated constant tapes). -/
def tapeOfDraws (draws : List U64) : EntropyTape :=
  fun i => draws.getD i 0#64

/-- All `alphabet.length ^ k` independent `k`-tuples drawn from `alphabet`. -/
def listPow {A : Type} (alphabet : List A) : Nat → List (List A)
  | 0     => [[]]
  | k + 1 => (listPow alphabet k).flatMap (fun rest => alphabet.map (fun x => x :: rest))

theorem listPow_ne_nil {A : Type} {alphabet : List A} (hne : alphabet ≠ []) (k : Nat) :
    listPow alphabet k ≠ [] := by
  induction k with
  | zero => simp [listPow]
  | succ k ih =>
    unfold listPow
    cases hp : listPow alphabet k with
    | nil => exact absurd hp ih
    | cons hd tl =>
      cases ha : alphabet with
      | nil => exact absurd ha hne
      | cons a as => simp

/-- Canonical independent `k`-draw uniform distribution over `EntropyTape`:
    assigns equal rational mass `1 / (alphabet.length ^ k)` to every `k`-tuple of independent
    draws from `alphabet` placed at tape indices `0 .. k - 1`. -/
def uniformIndependentTapes (alphabet : List U64) (hne : alphabet ≠ []) (k : Nat) :
    FinDist EntropyTape :=
  FinDist.uniform ((listPow alphabet k).map tapeOfDraws) (by
    intro h
    have hlen := congrArg List.length h
    simp only [List.length_map, List.length_nil] at hlen
    exact listPow_ne_nil hne k (List.eq_nil_of_length_eq_zero hlen))

/-- Canonical 2-draw independent uniform bit-tape distribution (`tape 0` and `tape 1` are
    statistically independent uniform draws from `{0#64, 1#64}`). -/
def uniform2BitIndependentTapes : FinDist EntropyTape :=
  uniformIndependentTapes [0#64, 1#64] (by decide) 2

/-- Proved statistical independence of draws `tape 0` and `tape 1` under
    `uniform2BitIndependentTapes`:
    `Pr[tape 0 = a ∧ tape 1 = b] = 1/4 = Pr[tape 0 = a] * Pr[tape 1 = b]` for all `a, b ∈ {0, 1}`,
    and `Pr[tape 0 = tape 1] = 1/2` (strictly ruling out constant-tape correlation)! -/
theorem uniform2BitIndependentTapes_independent :
    (∀ a ∈ ([0#64, 1#64] : List U64), ∀ b ∈ ([0#64, 1#64] : List U64),
      NNRat.equiv
        (probOf uniform2BitIndependentTapes (fun t => (t 0 == a) && (t 1 == b)))
        (NNRat.mul
          (probOf uniform2BitIndependentTapes (fun t => t 0 == a))
          (probOf uniform2BitIndependentTapes (fun t => t 1 == b)))) ∧
    NNRat.equiv
      (probOf uniform2BitIndependentTapes (fun t => t 0 == t 1))
      ⟨1, 2, by decide⟩ := by
  refine ⟨?_, by decide⟩
  intro a ha b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

/-! #### Concrete Proved `DiffPrivate` Randomized-Response Mechanism -/

/-- Canonical 1-draw uniform 4-value entropy-tape distribution (`tape 0 ∈ {0, 1, 2, 3}`,
    zero-padded at `i ≥ 1` rather than constant-repeating). -/
def uniform4Tapes : FinDist EntropyTape :=
  uniformIndependentTapes [0#64, 1#64, 2#64, 3#64] (by decide) 1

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
    simp [probOf, FinDist.map, uniform4Tapes, uniformIndependentTapes, listPow, tapeOfDraws,
          FinDist.uniform, randomizedResponse, NNRat.le, NNRat.mul, NNRat.add, NNRat.zero,
          expBound, hSt, hSf]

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

/-- Explicit witness-independent HVZK simulator for `xorCommitView`:
    samples a uniform 2-bit blind `r` from `tape 0` and outputs `(r, r ^^^ stmt)` without
    ever touching the prover's witness `w`! -/
def xorCommitSim (stmt : BitVec 2) (tape : EntropyTape) : BitVec 2 × BitVec 2 :=
  let r : BitVec 2 := BitVec.setWidth 2 (tape 0)
  (r, r ^^^ stmt)

private theorem xorCommitSim_exact_mass (stmt : BitVec 2) (v : BitVec 2 × BitVec 2) :
    NNRat.equiv
      (massAt (FinDist.map (xorCommitSim stmt) uniform4Tapes) v)
      (if v.1 ^^^ v.2 = stmt then ⟨1, 4, by decide⟩ else NNRat.zero) := by
  have hbase : xorSplitRel stmt (0#2, stmt) := by
    unfold xorSplitRel; rw [BitVec.zero_xor]
  have heq : xorCommitSim stmt = xorCommitView stmt (0#2, stmt) := by
    funext t
    unfold xorCommitSim xorCommitView
    simp only [BitVec.zero_xor, BitVec.xor_comm stmt]
  rw [heq]
  exact xorCommit_exact_mass stmt (0#2, stmt) hbase v

/-- Proved Simulator-Based Honest-Verifier Zero-Knowledge (`ZkWitnessHiding`) theorem for
    the masked XOR-commitment protocol: `xorCommitSim` over `uniform4Tapes` reproduces the
    verifier's view distribution identically for every valid `(stmt, w)`! -/
theorem xorCommit_zkWitnessHiding :
    ZkWitnessHiding xorSplitRel uniform4Tapes xorCommitView := by
  refine ⟨xorCommitSim, uniform4Tapes, fun stmt w hw v => ?_⟩
  exact NNRat.equiv_trans
    (xorCommit_exact_mass stmt w hw v)
    (NNRat.equiv_symm (xorCommitSim_exact_mass stmt v))

/-- Buggy protocol that leaks the prover's witness directly in the verifier view. -/
def leakyWitnessView (_stmt : BitVec 2) (w : BitVec 2 × BitVec 2) (_tape : EntropyTape) :
    BitVec 2 × BitVec 2 :=
  w

/-- Proved witness-leak counterexample: `leakyWitnessView` fails simulator-based `ZkWitnessHiding`. -/
theorem leakyWitnessView_not_zkWitnessHiding :
    ¬ ZkWitnessHiding xorSplitRel uniform4Tapes leakyWitnessView := by
  intro hzk
  have h := zkWitnessHiding_implies_wi hzk
    (stmt := 0#2) (w1 := (0#2, 0#2)) (w2 := (1#2, 1#2))
    (by unfold xorSplitRel; decide) (by unfold xorSplitRel; decide) (0#2, 0#2)
  have hne : ¬ NNRat.equiv
      (massAt (FinDist.map (leakyWitnessView 0#2 (0#2, 0#2)) uniform4Tapes) (0#2, 0#2))
      (massAt (FinDist.map (leakyWitnessView 0#2 (1#2, 1#2)) uniform4Tapes) (0#2, 0#2)) := by
    decide
  exact hne h

/-- Keyed family of strictly unique-witness relations `w ^^^ k = stmt` (for `k = 0#2`,
    this is literally `stmt = w`!). Every fixed `k` admits a UNIQUE witness `w = stmt ^^^ k`,
    so naive witness-indistinguishability holds vacuously for every leaky protocol. -/
def uniqueWitnessRelFamily (k stmt w : BitVec 2) : Prop :=
  w ^^^ k = stmt

theorem uniqueWitnessRelFamily_unique (k stmt w1 w2 : BitVec 2)
    (h1 : uniqueWitnessRelFamily k stmt w1)
    (h2 : uniqueWitnessRelFamily k stmt w2) : w1 = w2 := by
  unfold uniqueWitnessRelFamily at h1 h2
  have heq : w1 ^^^ k = w2 ^^^ k := h1.trans h2.symm
  calc
    w1 = w1 ^^^ 0#2 := by rw [BitVec.xor_zero]
    _ = w1 ^^^ (k ^^^ k) := by rw [BitVec.xor_self]
    _ = (w1 ^^^ k) ^^^ k := (BitVec.xor_assoc w1 k k).symm
    _ = (w2 ^^^ k) ^^^ k := by rw [heq]
    _ = w2 ^^^ (k ^^^ k) := BitVec.xor_assoc w2 k k
    _ = w2 ^^^ 0#2 := by rw [BitVec.xor_self]
    _ = w2 := by rw [BitVec.xor_zero]

/-- Leaky view on a single 2-bit witness. -/
def leakyUniqueWitnessView (_stmt w : BitVec 2) (_tape : EntropyTape) : BitVec 2 := w

/-- Masked OTP view hiding a single 2-bit witness under a uniform blind from `tape 0`. -/
def maskedUniqueWitnessView (_stmt w : BitVec 2) (tape : EntropyTape) : BitVec 2 :=
  w ^^^ BitVec.setWidth 2 (tape 0)

/-- Even on a family where EVERY relation has a strictly unique witness (including `k = 0#2`
    where `stmt = w`), `leakyUniqueWitnessView` FAILS black-box simulator `ZkFamilyHVZK`! -/
theorem leakyUniqueWitness_not_zkFamilyHVZK :
    ¬ ZkFamilyHVZK uniqueWitnessRelFamily uniform4Tapes leakyUniqueWitnessView := by
  rintro ⟨sim, simTapeD, hsim⟩
  have h0 := hsim 0#2 0#2 0#2 (by unfold uniqueWitnessRelFamily; decide) 0#2
  have h1 := hsim 1#2 0#2 1#2 (by unfold uniqueWitnessRelFamily; decide) 0#2
  have h01 := NNRat.equiv_trans h0 (NNRat.equiv_symm h1)
  have hne : ¬ NNRat.equiv
      (massAt (FinDist.map (leakyUniqueWitnessView 0#2 0#2) uniform4Tapes) 0#2)
      (massAt (FinDist.map (leakyUniqueWitnessView 0#2 1#2) uniform4Tapes) 0#2) := by
    decide
  exact hne h01

/-- By contrast, `maskedUniqueWitnessView` PASSES black-box simulator `ZkFamilyHVZK` over the
    entire unique-witness family via the uniform simulator `fun _ t => BitVec.setWidth 2 (t 0)`! -/
theorem maskedUniqueWitness_passes_zkFamilyHVZK :
    ZkFamilyHVZK uniqueWitnessRelFamily uniform4Tapes maskedUniqueWitnessView := by
  refine ⟨fun _ t => BitVec.setWidth 2 (t 0), uniform4Tapes, fun k stmt w _ v => ?_⟩
  unfold massAt
  rw [probOf_map, probOf_map]
  have hfun : (fun t : EntropyTape => decide (maskedUniqueWitnessView stmt w t = v)) =
      (fun t : EntropyTape => decide (BitVec.setWidth 2 (t 0) = w ^^^ v)) := by
    funext t
    unfold maskedUniqueWitnessView
    have hiff : (w ^^^ BitVec.setWidth 2 (t 0) = v) ↔ (BitVec.setWidth 2 (t 0) = w ^^^ v) := by
      constructor
      · intro h
        calc
          BitVec.setWidth 2 (t 0) = 0#2 ^^^ BitVec.setWidth 2 (t 0) := by rw [BitVec.zero_xor]
          _ = (w ^^^ w) ^^^ BitVec.setWidth 2 (t 0) := by rw [BitVec.xor_self]
          _ = w ^^^ (w ^^^ BitVec.setWidth 2 (t 0)) := BitVec.xor_assoc w w _
          _ = w ^^^ v := by rw [h]
      · intro h
        rw [h, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
    by_cases heq : BitVec.setWidth 2 (t 0) = w ^^^ v
    · exact (decide_eq_true (hiff.mpr heq)).trans (decide_eq_true heq).symm
    · exact (decide_eq_false (fun h => heq (hiff.mp h))).trans (decide_eq_false heq).symm
  rw [hfun]
  exact NNRat.equiv_trans (uniform4_indicator_mass (w ^^^ v))
    (NNRat.equiv_symm (uniform4_indicator_mass v))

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
    overrides equation `doVar` with the constant `doVal` if present, OR inserts
    `{ var := doVar, rhs := fun _ _ => doVal }` at the head when `doVar` is absent from
    `scm.equations`, guaranteeing `evalScm (intervene v val scm) u v = val` unconditionally! -/
def intervene (doVar : Nat) (doVal : Int) (scm : SCM) : SCM :=
  if scm.equations.any (fun eq => eq.var == doVar) then
    { equations := scm.equations.map (fun eq =>
        if eq.var = doVar then { var := eq.var, rhs := fun _ _ => doVal } else eq) }
  else
    { equations := { var := doVar, rhs := fun _ _ => doVal } :: scm.equations }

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

private theorem foldl_preserves_var_of_absent (eqs : List StructuralEq) (u : ExogNoise)
    (v : Nat) (env : VarAssign)
    (habs : ∀ eq ∈ eqs, eq.var ≠ v) :
    (eqs.foldl (fun e eq => setVar e eq.var (eq.rhs e u)) env) v = env v := by
  induction eqs generalizing env with
  | nil => rfl
  | cons eq rest ih =>
    simp only [List.foldl_cons]
    have hne : eq.var ≠ v := habs eq (List.Mem.head _)
    rw [ih (setVar env eq.var (eq.rhs env u)) (fun eq' h => habs eq' (List.Mem.tail _ h))]
    have hne' : v ≠ eq.var := hne.symm
    simp [setVar, hne']

private theorem foldl_intervene_mapped_present (eqs : List StructuralEq) (u : ExogNoise)
    (v : Nat) (val : Int) (env : VarAssign)
    (hpres : eqs.any (fun eq => eq.var == v) = true) :
    ((eqs.map (fun eq => if eq.var = v then { var := eq.var, rhs := fun _ _ => val } else eq)).foldl
      (fun e eq => setVar e eq.var (eq.rhs e u)) env) v = val := by
  induction eqs generalizing env with
  | nil => simp at hpres
  | cons eq rest ih =>
    simp only [List.any_cons, Bool.or_eq_true, beq_iff_eq] at hpres
    simp only [List.map_cons, List.foldl_cons]
    by_cases heq : eq.var = v
    · simp only [heq, ↓reduceIte]
      by_cases hrest : rest.any (fun eq' => eq'.var == v) = true
      · exact ih _ hrest
      · have hrestF : rest.any (fun eq' => eq'.var == v) = false :=
          Bool.eq_false_iff.mpr hrest
        have habs : ∀ eq' ∈ (rest.map (fun eq =>
            if eq.var = v then { var := eq.var, rhs := fun _ _ => val } else eq)), eq'.var ≠ v := by
          intro eq' hmem
          obtain ⟨orig, horig, rfl⟩ := List.mem_map.mp hmem
          have hno : orig.var ≠ v := by
            intro h
            have htrue : rest.any (fun e => e.var == v) = true :=
              List.any_eq_true.mpr ⟨orig, horig, beq_iff_eq.mpr h⟩
            rw [hrestF] at htrue
            exact Bool.noConfusion htrue
          simp [hno]
        rw [foldl_preserves_var_of_absent _ u v _ habs]
        simp [setVar]
    · simp only [heq, ↓reduceIte]
      have hrest : rest.any (fun eq' => eq'.var == v) = true := by
        rcases hpres with h1 | h2
        · exact absurd h1 heq
        · exact h2
      exact ih _ hrest

/-- Unconditional Pearl `do`-effectiveness theorem: intervening `do(v = val)` forces variable `v`
    to evaluate to `val` for EVERY SCM `scm`, EVERY noise `u`, and EVERY variable `v`
    (even when `v` was absent from `scm.equations`)! -/
theorem evalScm_intervene_self (scm : SCM) (u : ExogNoise) (v : Nat) (val : Int) :
    evalScm (intervene v val scm) u v = val := by
  unfold evalScm intervene
  by_cases hpres : scm.equations.any (fun eq => eq.var == v) = true
  · simp only [hpres, ↓reduceIte]
    exact foldl_intervene_mapped_present scm.equations u v val (fun _ => 0) hpres
  · have hfalse : scm.equations.any (fun eq => eq.var == v) = false :=
      Bool.eq_false_iff.mpr hpres
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte, List.foldl_cons]
    have habs : ∀ eq ∈ scm.equations, eq.var ≠ v := by
      intro eq hmem heq
      have htrue : scm.equations.any (fun e => e.var == v) = true :=
        List.any_eq_true.mpr ⟨eq, hmem, beq_iff_eq.mpr heq⟩
      rw [hfalse] at htrue
      exact Bool.noConfusion htrue
    rw [foldl_preserves_var_of_absent scm.equations u v _ habs]
    simp [setVar]

private theorem map_intervene_idempotent (eqs : List StructuralEq) (doVar : Nat) (v1 v2 : Int) :
    (eqs.map (fun eq => if eq.var = doVar then { var := eq.var, rhs := fun _ _ => v1 } else eq)).map
      (fun eq => if eq.var = doVar then { var := eq.var, rhs := fun _ _ => v2 } else eq) =
    eqs.map (fun eq => if eq.var = doVar then { var := eq.var, rhs := fun _ _ => v2 } else eq) := by
  induction eqs with
  | nil => rfl
  | cons eq rest ih =>
    by_cases h : eq.var = doVar <;> simp [h, ih]

private theorem map_intervene_of_absent (eqs : List StructuralEq) (doVar : Nat) (v2 : Int)
    (habs : ∀ eq ∈ eqs, eq.var ≠ doVar) :
    eqs.map (fun eq => if eq.var = doVar then { var := eq.var, rhs := fun _ _ => v2 } else eq) = eqs := by
  induction eqs with
  | nil => rfl
  | cons eq rest ih =>
    have hne : eq.var ≠ doVar := habs eq (List.Mem.head _)
    simp [hne, ih (fun eq' h => habs eq' (List.Mem.tail _ h))]

/-- Repeated `do`-intervention on the same variable overwrites the earlier intervention
    (whether or not `doVar` originally appeared in `scm.equations`). -/
theorem intervene_overwrite (scm : SCM) (u : ExogNoise) (doVar : Nat) (v1 v2 : Int) :
    evalScm (intervene doVar v2 (intervene doVar v1 scm)) u =
      evalScm (intervene doVar v2 scm) u := by
  have heq : intervene doVar v2 (intervene doVar v1 scm) = intervene doVar v2 scm := by
    unfold intervene
    by_cases hpres : scm.equations.any (fun eq => eq.var == doVar) = true
    · simp only [hpres, ↓reduceIte]
      have hpres1 : (scm.equations.map (fun eq =>
          if eq.var = doVar then { var := eq.var, rhs := fun _ _ => v1 } else eq)).any
          (fun eq => eq.var == doVar) = true := by
        obtain ⟨eq, hmem, hvar⟩ := List.any_eq_true.mp hpres
        have hv : eq.var = doVar := beq_iff_eq.mp hvar
        refine List.any_eq_true.mpr ⟨{ var := eq.var, rhs := fun _ _ => v1 }, ?_, hvar⟩
        have hitem : (if eq.var = doVar then { var := eq.var, rhs := fun _ _ => v1 } else eq) =
            { var := eq.var, rhs := fun _ _ => v1 } := by simp [hv]
        rw [← hitem]
        exact List.mem_map_of_mem hmem
      simp only [hpres1, ↓reduceIte, map_intervene_idempotent]
    · have hfalse : scm.equations.any (fun eq => eq.var == doVar) = false :=
        Bool.eq_false_iff.mpr hpres
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
      have hpres1 : ({ var := doVar, rhs := fun _ _ => v1 } :: scm.equations).any
          (fun eq => eq.var == doVar) = true := by simp
      simp only [hpres1, ↓reduceIte, List.map_cons]
      have habs : ∀ eq ∈ scm.equations, eq.var ≠ doVar := by
        intro eq hmem heq
        have htrue : scm.equations.any (fun e => e.var == doVar) = true :=
          List.any_eq_true.mpr ⟨eq, hmem, beq_iff_eq.mpr heq⟩
        rw [hfalse] at htrue
        exact Bool.noConfusion htrue
      rw [map_intervene_of_absent scm.equations doVar v2 habs]
  rw [heq]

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

/-- Direct and transitive proper sub-quotation relation over `QuotedSpec`. -/
inductive QuotedSubterm : {l1 l2 : StratLevel} → QuotedSpec l1 → QuotedSpec l2 → Prop where
  | step {l1 l2 : StratLevel} (ws : List U64) (inner : QuotedSpec l1) (hlt : l1 < l2) :
      QuotedSubterm inner (.metaSpec ws inner hlt)
  | trans {l1 l2 l3 : StratLevel} {a : QuotedSpec l1} {b : QuotedSpec l2} {c : QuotedSpec l3} :
      QuotedSubterm a b → QuotedSubterm b c → QuotedSubterm a c

/-- Every proper sub-quotation strictly decreases BOTH stratification level and nesting depth. -/
theorem quotedSubterm_level_lt {l1 l2 : StratLevel} {a : QuotedSpec l1} {b : QuotedSpec l2}
    (h : QuotedSubterm a b) : l1 < l2 ∧ a.depth < b.depth := by
  induction h with
  | step _ _ hlt => exact ⟨hlt, Nat.lt_succ_self _⟩
  | trans _ _ ih1 ih2 => exact ⟨Nat.lt_trans ih1.1 ih2.1, Nat.lt_trans ih1.2 ih2.2⟩

/-- Anti-paradox theorem (structural impossibility of self-inclusion):
    NO `QuotedSpec lvl` can ever contain itself directly or transitively as a sub-quotation! -/
theorem quotedSpec_no_self_level {lvl : StratLevel} (q : QuotedSpec lvl) :
    ¬ QuotedSubterm q q := by
  intro h
  exact Nat.lt_irrefl lvl (quotedSubterm_level_lt h).1

/-- No object-level `q : QuotedSpec 0` can ever quote or contain any inner `QuotedSpec`! -/
theorem quotedSpec_zero_no_subterm (q : QuotedSpec 0) :
    ¬ ∃ (lvl' : StratLevel) (q' : QuotedSpec lvl'), QuotedSubterm q' q := by
  rintro ⟨lvl', q', hsub⟩
  exact Nat.not_lt_zero lvl' (quotedSubterm_level_lt hsub).1

/-- Semantic reflection link connecting a meta-level specification `(metaWs, metaSpec)` directly
    to the quoted wire representation `innerWs` of its strictly lower-level inner spec:
    - `innerWs` fits within the constitutional `MAX_ARRAY_LEN` ABI bound (`1 ≤ len ≤ MAX_ARRAY_LEN`).
    - For a pure meta-spec (e.g. proof checker or compiler), `{ arrays := [innerWs], scalars := [] }`
      lies in `pureDomain d` so the meta-binary actually executes and halts validly on `innerWs`!
    - For a stateful machine/compose meta-spec, `innerWs` is embedded verbatim inside `metaWs`. -/
def MetaLinksInner (metaWs innerWs : List U64) (metaSpec : WrelaSpec) : Prop :=
  1 ≤ innerWs.length ∧ innerWs.length ≤ MAX_ARRAY_LEN ∧
  match metaSpec with
  | .pure d => pureDomain d { arrays := [innerWs], scalars := [] }
  | .machine _ | .compose _ => ∃ pre suf, metaWs = pre ++ innerWs ++ suf

/-- Stratified satisfaction relation with mandatory `NonVacuous spec` and explicit `MetaLinksInner`
    binding to `inner.wireWords`:
    - Level `0`: `wireWords` decodes via `decodeSpecWire` to a canonical `WrelaSpec` satisfied
      by `bin` with a valid budget-compliant `CostBound` AND `NonVacuous spec`.
    - Level `lvl > 0`: `wireWords` decodes to a non-vacuous canonical `WrelaSpec` satisfied by
      `bin`, `MetaLinksInner ws inner.wireWords spec` links the meta-spec to `inner.wireWords`,
      AND the strictly lower-level quoted spec `inner` (`lvl' < lvl`) is itself satisfiable.
    Structurally recursive on `QuotedSpec`, terminating unconditionally. -/
def stratifiedSatisfies (lvl : StratLevel) : QuotedSpec lvl → List (BitVec 32) → Prop
  | .base ws, bin =>
    ∃ spec cb,
      decodeSpecWire ws = some spec ∧
      TotalCorrect spec bin cb ∧
      WithinBudget spec cb ∧
      NonVacuous spec
  | .metaSpec ws inner _, bin =>
    (∃ spec cb,
      decodeSpecWire ws = some spec ∧
      TotalCorrect spec bin cb ∧
      WithinBudget spec cb ∧
      NonVacuous spec ∧
      MetaLinksInner ws inner.wireWords spec) ∧
    ∃ innerBin, stratifiedSatisfies _ inner innerBin

/-- A level-0 quoted spec is satisfied iff its decoded canonical `WrelaSpec` is non-vacuous
    and satisfied within budget. -/
theorem stratifiedSatisfies_base_iff (ws : List U64) (bin : List (BitVec 32)) :
    stratifiedSatisfies 0 (.base ws) bin ↔
      ∃ spec cb, decodeSpecWire ws = some spec ∧ TotalCorrect spec bin cb ∧
        WithinBudget spec cb ∧ NonVacuous spec :=
  Iff.rfl

/-- Lifting a satisfied level-`lvl'` spec together with a linked, non-vacuous meta-spec to
    strictly higher level `lvl` (`lvl' < lvl`). -/
theorem stratifiedSatisfies_meta_intro {lvl lvl' : StratLevel} (hlt : lvl' < lvl)
    (ws : List U64) (inner : QuotedSpec lvl')
    (bin innerBin : List (BitVec 32))
    (hmeta : ∃ spec cb,
      decodeSpecWire ws = some spec ∧ TotalCorrect spec bin cb ∧
      WithinBudget spec cb ∧ NonVacuous spec ∧ MetaLinksInner ws inner.wireWords spec)
    (hinner : stratifiedSatisfies lvl' inner innerBin) :
    stratifiedSatisfies lvl (.metaSpec ws inner hlt) bin :=
  ⟨hmeta, innerBin, hinner⟩

/-- Reflection execution soundness: whenever a pure meta-spec satisfies `stratifiedSatisfies`,
    the meta-binary `bin` provably executes on `inner.wireWords` and halts with a valid output! -/
theorem stratifiedSatisfies_pure_meta_runs_on_inner {lvl lvl' : StratLevel} {hlt : lvl' < lvl}
    {ws : List U64} {inner : QuotedSpec lvl'} {bin : List (BitVec 32)} {d : PureSpecDef}
    (hsat : stratifiedSatisfies lvl (.metaSpec ws inner hlt) bin)
    (hdec : decodeSpecWire ws = some (.pure d)) :
    ∃ (cb : CostBound) (steps : Nat) (s' : MachineState),
      stepN steps (initPureState bin { arrays := [inner.wireWords], scalars := [] }) = some s' ∧
      s'.pc = HALT_ADDR ∧
      s'.cost.le (cb.eval inner.wireWords.length) ∧
      denotePureValid d { arrays := [inner.wireWords], scalars := [] }
        (if d.outIsArray then readOutWordsAt standardFrame.outBase s'.mem d.outWords
         else [s'.getReg .x10]) := by
  obtain ⟨⟨spec, cb, hdec', htc, _, _, hlink⟩, _⟩ := hsat
  rw [hdec, Option.some.injEq] at hdec'
  subst hdec'
  obtain ⟨_, _, hrun⟩ := htc
  obtain ⟨_, _, hdom⟩ := hlink
  obtain ⟨steps, s', hstep, hhalt, hcost, hval⟩ := hrun { arrays := [inner.wireWords], scalars := [] } hdom
  exact ⟨cb, steps, s', hstep, hhalt, hcost, hval⟩

/-- Connecting Stage-2 `CheckerSound` to level-0 `stratifiedSatisfies` (preserving `NonVacuous spec`):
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
  obtain ⟨spec', cw', cb', hdec', htc, hwb, hnv⟩ := hok hacc
  rw [hdecIn, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at hdec'
  obtain ⟨rfl, rfl, rfl⟩ := hdec'
  exact ⟨spec, candBound, hdecSpec, htc, hwb, hnv⟩

/-! ### Runtime Verifiable Delegation (`verify_cert`) -/

/-- Canonical 256-bit cryptographic behavior identifier digest (`BehaviorId`, BLAKE3/SHA-256 width). -/
abbrev BehaviorId := BitVec 256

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
