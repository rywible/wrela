/-
  Wrela.Isa.HybridOde: Exact float-free rational interval arithmetic, continuous
  ODE Euler/Taylor-with-exact-remainder flow enclosures, discrete barrier /
  Lyapunov safety envelope invariance for hybrid automata, and a verified
  thermostat safety envelope with an adversarial unsafe-trajectory counterexample.

  Zero `Float`, zero `sorry`, zero custom axioms.
-/

import Wrela.Semantics

namespace Wrela.Isa.HybridOde

/-! ## Exact Rationals (`QPair`, `QRat`) -/

/-- Raw exact rational pair `(numerator, denominator)`. -/
abbrev QPair := Int × Nat

/-- Well-formedness predicate for a raw rational pair (`den > 0`). -/
def QPair.valid (p : QPair) : Prop := 0 < p.2

/-- Exact float-free rational number `num / den` with strictly positive denominator. -/
structure QRat where
  num     : Int
  den     : Nat
  den_pos : 0 < den
  deriving DecidableEq, BEq, Repr

/-- Project a `QRat` to its underlying `QPair`. -/
def QRat.toPair (q : QRat) : QPair := (q.num, q.den)

/-- Construct a `QRat` from a valid `QPair`. -/
def QRat.ofPair (p : QPair) (h : p.valid) : QRat :=
  ⟨p.1, p.2, h⟩

theorem QRat.toPair_valid (q : QRat) : q.toPair.valid := q.den_pos

/-- Embed an exact integer into `QRat`. -/
def QRat.ofInt (z : Int) : QRat := ⟨z, 1, Nat.zero_lt_one⟩

/-- Embed a natural number into `QRat`. -/
def QRat.ofNat (n : Nat) : QRat := ⟨(n : Int), 1, Nat.zero_lt_one⟩

/-- Construct `n / d` with positive denominator `d`. -/
def QRat.mkPos (n : Int) (d : Nat) (h : 0 < d := by omega) : QRat := ⟨n, d, h⟩

/-- Exact rational constants. -/
def QRat.zero : QRat := ⟨0, 1, Nat.zero_lt_one⟩
def QRat.one  : QRat := ⟨1, 1, Nat.zero_lt_one⟩
def QRat.half : QRat := ⟨1, 2, by omega⟩

/-- Exact rational value equivalence via cross-multiplication. -/
def QRat.eqv (a b : QRat) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

/-- Exact rational `≤` via cross-multiplication. -/
def QRat.le (a b : QRat) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

/-- Exact rational `<` via cross-multiplication. -/
def QRat.lt (a b : QRat) : Prop :=
  a.num * (b.den : Int) < b.num * (a.den : Int)

instance : LE QRat := ⟨QRat.le⟩
instance : LT QRat := ⟨QRat.lt⟩

instance (a b : QRat) : Decidable (QRat.eqv a b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) = b.num * (a.den : Int)))

instance (a b : QRat) : Decidable (a ≤ b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) ≤ b.num * (a.den : Int)))

instance (a b : QRat) : Decidable (a < b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) < b.num * (a.den : Int)))

/-- Exact rational addition. -/
def QRat.add (a b : QRat) : QRat :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int),
   a.den * b.den,
   Nat.mul_pos a.den_pos b.den_pos⟩

/-- Exact rational negation. -/
def QRat.neg (a : QRat) : QRat :=
  ⟨-a.num, a.den, a.den_pos⟩

/-- Exact rational subtraction. -/
def QRat.sub (a b : QRat) : QRat :=
  a.add b.neg

/-- Exact rational multiplication. -/
def QRat.mul (a b : QRat) : QRat :=
  ⟨a.num * b.num,
   a.den * b.den,
   Nat.mul_pos a.den_pos b.den_pos⟩

/-- Exact rational absolute value. -/
def QRat.abs (a : QRat) : QRat :=
  if a.num < 0 then a.neg else a

/-- Exact rational minimum. -/
def QRat.min (a b : QRat) : QRat :=
  if a ≤ b then a else b

/-- Exact rational maximum. -/
def QRat.max (a b : QRat) : QRat :=
  if a ≤ b then b else a

instance : Add QRat := ⟨QRat.add⟩
instance : Neg QRat := ⟨QRat.neg⟩
instance : Sub QRat := ⟨QRat.sub⟩
instance : Mul QRat := ⟨QRat.mul⟩

/-! ### Exact Rational Order & Algebraic Lemmas -/

private theorem int_natCast_pos {n : Nat} (h : 0 < n) : (0 : Int) < (n : Int) := by
  omega

private theorem int_le_of_mul_le_mul_right {a b c : Int} (h : a * c ≤ b * c) (hc : 0 < c) :
    a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · have hba : b < a := by omega
    have hmul : b * c < a * c := Int.mul_lt_mul_of_pos_right hba hc
    omega

theorem QRat.eqv_refl (a : QRat) : a.eqv a := rfl

theorem QRat.eqv_symm {a b : QRat} (h : a.eqv b) : b.eqv a := h.symm

theorem QRat.eqv_trans {a b c : QRat} (hab : a.eqv b) (hbc : b.eqv c) : a.eqv c := by
  unfold QRat.eqv at *
  have h1 : a.num * (c.den : Int) * (b.den : Int) =
            c.num * (a.den : Int) * (b.den : Int) := by
    calc a.num * (c.den : Int) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by ac_rfl
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [hab]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by ac_rfl
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [hbc]
      _ = c.num * (a.den : Int) * (b.den : Int) := by ac_rfl
  have hb : (b.den : Int) ≠ 0 := by
    have := b.den_pos; omega
  exact Int.eq_of_mul_eq_mul_right hb h1

theorem QRat.le_refl (a : QRat) : a ≤ a := Int.le_refl _

theorem QRat.le_of_eqv {a b : QRat} (h : a.eqv b) : a ≤ b := by
  change a.num * (b.den : Int) ≤ b.num * (a.den : Int)
  rw [h]
  exact Int.le_refl _

theorem QRat.le_trans {a b c : QRat} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  change a.num * (b.den : Int) ≤ b.num * (a.den : Int) at hab
  change b.num * (c.den : Int) ≤ c.num * (b.den : Int) at hbc
  change a.num * (c.den : Int) ≤ c.num * (a.den : Int)
  have ha : (0 : Int) ≤ (a.den : Int) := by omega
  have hb : (0 : Int) < (b.den : Int) := int_natCast_pos b.den_pos
  have hc : (0 : Int) ≤ (c.den : Int) := by omega
  have h1 : (a.num * (b.den : Int)) * (c.den : Int) ≤
            (b.num * (a.den : Int)) * (c.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hab hc
  have h2 : (b.num * (c.den : Int)) * (a.den : Int) ≤
            (c.num * (b.den : Int)) * (a.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hbc ha
  have h3 : (a.num * (c.den : Int)) * (b.den : Int) ≤
            (c.num * (a.den : Int)) * (b.den : Int) := by
    have eq1 : (a.num * (c.den : Int)) * (b.den : Int) =
               (a.num * (b.den : Int)) * (c.den : Int) := by ac_rfl
    have eq2 : (b.num * (a.den : Int)) * (c.den : Int) =
               (b.num * (c.den : Int)) * (a.den : Int) := by ac_rfl
    have eq3 : (c.num * (b.den : Int)) * (a.den : Int) =
               (c.num * (a.den : Int)) * (b.den : Int) := by ac_rfl
    omega
  exact int_le_of_mul_le_mul_right h3 hb

theorem QRat.le_total (a b : QRat) : a ≤ b ∨ b ≤ a := by
  change a.num * (b.den : Int) ≤ b.num * (a.den : Int) ∨
         b.num * (a.den : Int) ≤ a.num * (b.den : Int)
  omega

theorem QRat.not_le_of_lt {a b : QRat} (h : a < b) : ¬ (b ≤ a) := by
  change a.num * (b.den : Int) < b.num * (a.den : Int) at h
  change ¬ (b.num * (a.den : Int) ≤ a.num * (b.den : Int))
  omega

theorem QRat.nonneg_iff (a : QRat) : QRat.zero ≤ a ↔ 0 ≤ a.num := by
  change (0 : Int) * (a.den : Int) ≤ a.num * (1 : Int) ↔ 0 ≤ a.num
  omega

theorem QRat.nonpos_iff (a : QRat) : a ≤ QRat.zero ↔ a.num ≤ 0 := by
  change a.num * (1 : Int) ≤ (0 : Int) * (a.den : Int) ↔ a.num ≤ 0
  omega

theorem QRat.add_le_add {a b c d : QRat} (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d := by
  change a.num * (b.den : Int) ≤ b.num * (a.den : Int) at hab
  change c.num * (d.den : Int) ≤ d.num * (c.den : Int) at hcd
  change (a.num * (c.den : Int) + c.num * (a.den : Int)) * ((b.den * d.den : Nat) : Int) ≤
         (b.num * (d.den : Int) + d.num * (b.den : Int)) * ((a.den * c.den : Nat) : Int)
  have hcd_nn : (0 : Int) ≤ (c.den : Int) * (d.den : Int) :=
    Int.mul_nonneg (by omega) (by omega)
  have hab_nn : (0 : Int) ≤ (a.den : Int) * (b.den : Int) :=
    Int.mul_nonneg (by omega) (by omega)
  have h1 : (a.num * (b.den : Int)) * ((c.den : Int) * (d.den : Int)) ≤
            (b.num * (a.den : Int)) * ((c.den : Int) * (d.den : Int)) :=
    Int.mul_le_mul_of_nonneg_right hab hcd_nn
  have h2 : (c.num * (d.den : Int)) * ((a.den : Int) * (b.den : Int)) ≤
            (d.num * (c.den : Int)) * ((a.den : Int) * (b.den : Int)) :=
    Int.mul_le_mul_of_nonneg_right hcd hab_nn
  rw [Int.natCast_mul, Int.natCast_mul, Int.add_mul, Int.add_mul]
  have e1 : a.num * (c.den : Int) * ((b.den : Int) * (d.den : Int)) =
            (a.num * (b.den : Int)) * ((c.den : Int) * (d.den : Int)) := by ac_rfl
  have e2 : c.num * (a.den : Int) * ((b.den : Int) * (d.den : Int)) =
            (c.num * (d.den : Int)) * ((a.den : Int) * (b.den : Int)) := by ac_rfl
  have e3 : b.num * (d.den : Int) * ((a.den : Int) * (c.den : Int)) =
            (b.num * (a.den : Int)) * ((c.den : Int) * (d.den : Int)) := by ac_rfl
  have e4 : d.num * (b.den : Int) * ((a.den : Int) * (c.den : Int)) =
            (d.num * (c.den : Int)) * ((a.den : Int) * (b.den : Int)) := by ac_rfl
  rw [e1, e2, e3, e4]
  exact Int.add_le_add h1 h2

theorem QRat.neg_le_neg {a b : QRat} (h : a ≤ b) : -b ≤ -a := by
  change a.num * (b.den : Int) ≤ b.num * (a.den : Int) at h
  change (-b.num) * (a.den : Int) ≤ (-a.num) * (b.den : Int)
  rw [Int.neg_mul, Int.neg_mul]
  omega

theorem QRat.mul_le_mul_of_nonneg_left {a b c : QRat} (hab : a ≤ b) (hc : QRat.zero ≤ c) :
    c * a ≤ c * b := by
  change a.num * (b.den : Int) ≤ b.num * (a.den : Int) at hab
  rw [QRat.nonneg_iff] at hc
  change (c.num * a.num) * ((c.den * b.den : Nat) : Int) ≤
         (c.num * b.num) * ((c.den * a.den : Nat) : Int)
  rw [Int.natCast_mul, Int.natCast_mul]
  have h1 : (c.num * (c.den : Int)) * (a.num * (b.den : Int)) ≤
            (c.num * (c.den : Int)) * (b.num * (a.den : Int)) :=
    Int.mul_le_mul_of_nonneg_left hab (Int.mul_nonneg hc (by omega))
  have e1 : (c.num * a.num) * ((c.den : Int) * (b.den : Int)) =
            (c.num * (c.den : Int)) * (a.num * (b.den : Int)) := by ac_rfl
  have e2 : (c.num * b.num) * ((c.den : Int) * (a.den : Int)) =
            (c.num * (c.den : Int)) * (b.num * (a.den : Int)) := by ac_rfl
  rw [e1, e2]
  exact h1

theorem QRat.mul_le_mul_of_nonneg_right {a b c : QRat} (hab : a ≤ b) (hc : QRat.zero ≤ c) :
    a * c ≤ b * c := by
  change a.num * (b.den : Int) ≤ b.num * (a.den : Int) at hab
  rw [QRat.nonneg_iff] at hc
  change (a.num * c.num) * ((b.den * c.den : Nat) : Int) ≤
         (b.num * c.num) * ((a.den * c.den : Nat) : Int)
  rw [Int.natCast_mul, Int.natCast_mul]
  have h1 : (c.num * (c.den : Int)) * (a.num * (b.den : Int)) ≤
            (c.num * (c.den : Int)) * (b.num * (a.den : Int)) :=
    Int.mul_le_mul_of_nonneg_left hab (Int.mul_nonneg hc (by omega))
  have e1 : (a.num * c.num) * ((b.den : Int) * (c.den : Int)) =
            (c.num * (c.den : Int)) * (a.num * (b.den : Int)) := by ac_rfl
  have e2 : (b.num * c.num) * ((a.den : Int) * (c.den : Int)) =
            (c.num * (c.den : Int)) * (b.num * (a.den : Int)) := by ac_rfl
  rw [e1, e2]
  exact h1

theorem QRat.mul_le_mul_of_nonpos_left {a b c : QRat} (hab : a ≤ b) (hc : c ≤ QRat.zero) :
    c * b ≤ c * a := by
  change a.num * (b.den : Int) ≤ b.num * (a.den : Int) at hab
  rw [QRat.nonpos_iff] at hc
  change (c.num * b.num) * ((c.den * a.den : Nat) : Int) ≤
         (c.num * a.num) * ((c.den * b.den : Nat) : Int)
  rw [Int.natCast_mul, Int.natCast_mul]
  have hnc : 0 ≤ -c.num := by omega
  have h1 : ((-c.num) * (c.den : Int)) * (a.num * (b.den : Int)) ≤
            ((-c.num) * (c.den : Int)) * (b.num * (a.den : Int)) :=
    Int.mul_le_mul_of_nonneg_left hab (Int.mul_nonneg hnc (by omega))
  have e1 : (c.num * b.num) * ((c.den : Int) * (a.den : Int)) =
            - (((-c.num) * (c.den : Int)) * (b.num * (a.den : Int))) := by
    rw [Int.neg_mul, Int.neg_mul, Int.neg_neg]; ac_rfl
  have e2 : (c.num * a.num) * ((c.den : Int) * (b.den : Int)) =
            - (((-c.num) * (c.den : Int)) * (a.num * (b.den : Int))) := by
    rw [Int.neg_mul, Int.neg_mul, Int.neg_neg]; ac_rfl
  rw [e1, e2]
  omega

theorem QRat.mul_le_mul_of_nonpos_right {a b c : QRat} (hab : a ≤ b) (hc : c ≤ QRat.zero) :
    b * c ≤ a * c := by
  change a.num * (b.den : Int) ≤ b.num * (a.den : Int) at hab
  rw [QRat.nonpos_iff] at hc
  change (b.num * c.num) * ((a.den * c.den : Nat) : Int) ≤
         (a.num * c.num) * ((b.den * c.den : Nat) : Int)
  rw [Int.natCast_mul, Int.natCast_mul]
  have hnc : 0 ≤ -c.num := by omega
  have h1 : ((-c.num) * (c.den : Int)) * (a.num * (b.den : Int)) ≤
            ((-c.num) * (c.den : Int)) * (b.num * (a.den : Int)) :=
    Int.mul_le_mul_of_nonneg_left hab (Int.mul_nonneg hnc (by omega))
  have e1 : (b.num * c.num) * ((a.den : Int) * (c.den : Int)) =
            - (((-c.num) * (c.den : Int)) * (b.num * (a.den : Int))) := by
    rw [Int.neg_mul, Int.neg_mul, Int.neg_neg]; ac_rfl
  have e2 : (a.num * c.num) * ((b.den : Int) * (c.den : Int)) =
            - (((-c.num) * (c.den : Int)) * (a.num * (b.den : Int))) := by
    rw [Int.neg_mul, Int.neg_mul, Int.neg_neg]; ac_rfl
  rw [e1, e2]
  omega

theorem QRat.min_le_left (a b : QRat) : QRat.min a b ≤ a := by
  unfold QRat.min
  split
  · exact QRat.le_refl a
  · next h =>
    rcases QRat.le_total a b with hab | hba
    · exact absurd hab h
    · exact hba

theorem QRat.min_le_right (a b : QRat) : QRat.min a b ≤ b := by
  unfold QRat.min
  split
  · assumption
  · exact QRat.le_refl b

theorem QRat.le_min {x a b : QRat} (ha : x ≤ a) (hb : x ≤ b) : x ≤ QRat.min a b := by
  unfold QRat.min
  split <;> assumption

theorem QRat.le_max_left (a b : QRat) : a ≤ QRat.max a b := by
  unfold QRat.max
  split
  · assumption
  · exact QRat.le_refl a

theorem QRat.le_max_right (a b : QRat) : b ≤ QRat.max a b := by
  unfold QRat.max
  split
  · exact QRat.le_refl b
  · next h =>
    rcases QRat.le_total a b with hab | hba
    · exact absurd hab h
    · exact hba

theorem QRat.max_le {x a b : QRat} (ha : a ≤ x) (hb : b ≤ x) : QRat.max a b ≤ x := by
  unfold QRat.max
  split <;> assumption

theorem QRat.abs_bounds {x eps : QRat} (h : x.abs ≤ eps) : -eps ≤ x ∧ x ≤ eps := by
  unfold QRat.abs at h
  split at h
  · next hneg =>
    have h1 : -eps ≤ x := by
      have hneg' := QRat.neg_le_neg h
      change (-eps.num) * (x.den : Int) ≤ (-(-x.num)) * (eps.den : Int) at hneg'
      rw [Int.neg_neg] at hneg'
      exact hneg'
    have h2 : x ≤ eps := by
      have hx0 : x ≤ QRat.zero := by rw [QRat.nonpos_iff]; omega
      have h0e : QRat.zero ≤ eps :=
        QRat.le_trans (by rw [QRat.nonneg_iff]; change 0 ≤ -x.num; omega) h
      exact QRat.le_trans hx0 h0e
    exact ⟨h1, h2⟩
  · next hnonneg =>
    have hx0 : QRat.zero ≤ x := by rw [QRat.nonneg_iff]; omega
    have h0e : QRat.zero ≤ eps := QRat.le_trans hx0 h
    have hne : -eps ≤ QRat.zero := by
      rw [QRat.nonpos_iff]; change -eps.num ≤ 0
      rw [QRat.nonneg_iff] at h0e; omega
    exact ⟨QRat.le_trans hne hx0, h⟩

theorem QRat.add_sub_cancel_eqv (x y : QRat) : (x + (y - x)).eqv y := by
  unfold QRat.eqv
  change (x.num * ((y.den * x.den : Nat) : Int) +
          (y.num * (x.den : Int) + (-x.num) * (y.den : Int)) * (x.den : Int)) * (y.den : Int) =
         y.num * ((x.den * (y.den * x.den) : Nat) : Int)
  rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_mul]
  rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.neg_mul, Int.neg_mul, Int.neg_mul]
  have e1 : x.num * ((y.den : Int) * (x.den : Int)) * (y.den : Int) =
            x.num * (y.den : Int) * (x.den : Int) * (y.den : Int) := by ac_rfl
  have e2 : y.num * (x.den : Int) * (x.den : Int) * (y.den : Int) =
            y.num * ((x.den : Int) * ((y.den : Int) * (x.den : Int))) := by ac_rfl
  rw [e1, e2]
  omega

theorem QRat.add_le_of_eqv_left {a b c : QRat} (hab : a.eqv b) (hbc : b ≤ c) : a ≤ c :=
  QRat.le_trans (QRat.le_of_eqv hab) hbc

theorem QRat.le_of_le_eqv_right {a b c : QRat} (hab : a ≤ b) (hbc : b.eqv c) : a ≤ c :=
  QRat.le_trans hab (QRat.le_of_eqv hbc)

/-! ## Exact Interval Arithmetic (`QInterval`) -/

/-- Exact closed rational interval `[lo, hi]`. -/
structure QInterval where
  lo : QRat
  hi : QRat
  deriving DecidableEq, BEq, Repr

/-- Exact interval membership `x ∈ [I.lo, I.hi]`. -/
def inInterval (x : QRat) (I : QInterval) : Prop :=
  I.lo ≤ x ∧ x ≤ I.hi

/-- Well-formedness (non-emptiness) of an interval: `lo ≤ hi`. -/
def QInterval.valid (I : QInterval) : Prop := I.lo ≤ I.hi

/-- Degenerate exact point interval `[x, x]`. -/
def QInterval.point (x : QRat) : QInterval := ⟨x, x⟩

/-- Exact interval addition `[a, b] + [c, d] = [a + c, b + d]`. -/
def QInterval.add (I J : QInterval) : QInterval :=
  ⟨I.lo + J.lo, I.hi + J.hi⟩

/-- Exact interval negation `-[a, b] = [-b, -a]`. -/
def QInterval.neg (I : QInterval) : QInterval :=
  ⟨-I.hi, -I.lo⟩

/-- Exact interval subtraction `[a, b] - [c, d] = [a - d, b - c]`. -/
def QInterval.sub (I J : QInterval) : QInterval :=
  I.add J.neg

/-- Exact interval multiplication taking the min/max of all four corner products. -/
def QInterval.mul (I J : QInterval) : QInterval :=
  let p1 := I.lo * J.lo
  let p2 := I.lo * J.hi
  let p3 := I.hi * J.lo
  let p4 := I.hi * J.hi
  ⟨QRat.min (QRat.min p1 p2) (QRat.min p3 p4),
   QRat.max (QRat.max p1 p2) (QRat.max p3 p4)⟩

/-- Symmetrically widen an interval by exact error margin `eps`. -/
def QInterval.widen (I : QInterval) (eps : QRat) : QInterval :=
  ⟨I.lo - eps, I.hi + eps⟩

/-- Interval containment `I ⊆ J`. -/
def QInterval.subset (I J : QInterval) : Prop :=
  J.lo ≤ I.lo ∧ I.hi ≤ J.hi

theorem inInterval_point (x : QRat) : inInterval x (QInterval.point x) :=
  ⟨QRat.le_refl x, QRat.le_refl x⟩

theorem inInterval_mono {x : QRat} {I J : QInterval} (hsub : I.subset J) (hx : inInterval x I) :
    inInterval x J :=
  ⟨QRat.le_trans hsub.1 hx.1, QRat.le_trans hx.2 hsub.2⟩

/-- Proved soundness of exact interval addition. -/
theorem inInterval_add {x y : QRat} {I J : QInterval}
    (hx : inInterval x I) (hy : inInterval y J) :
    inInterval (x + y) (I.add J) :=
  ⟨QRat.add_le_add hx.1 hy.1, QRat.add_le_add hx.2 hy.2⟩

/-- Proved soundness of exact interval negation. -/
theorem inInterval_neg {x : QRat} {I : QInterval} (hx : inInterval x I) :
    inInterval (-x) I.neg :=
  ⟨QRat.neg_le_neg hx.2, QRat.neg_le_neg hx.1⟩

/-- Proved soundness of exact interval subtraction. -/
theorem inInterval_sub {x y : QRat} {I J : QInterval}
    (hx : inInterval x I) (hy : inInterval y J) :
    inInterval (x - y) (I.sub J) :=
  inInterval_add hx (inInterval_neg hy)

/-- Proved soundness of exact interval multiplication across all sign combinations. -/
theorem inInterval_mul {x y : QRat} {I J : QInterval}
    (hx : inInterval x I) (hy : inInterval y J) :
    inInterval (x * y) (I.mul J) := by
  unfold QInterval.mul inInterval
  dsimp only
  let p1 := I.lo * J.lo
  let p2 := I.lo * J.hi
  let p3 := I.hi * J.lo
  let p4 := I.hi * J.hi
  let lo4 := QRat.min (QRat.min p1 p2) (QRat.min p3 p4)
  let hi4 := QRat.max (QRat.max p1 p2) (QRat.max p3 p4)
  have hlo1 : lo4 ≤ p1 := QRat.le_trans (QRat.min_le_left _ _) (QRat.min_le_left _ _)
  have hlo2 : lo4 ≤ p2 := QRat.le_trans (QRat.min_le_left _ _) (QRat.min_le_right _ _)
  have hlo3 : lo4 ≤ p3 := QRat.le_trans (QRat.min_le_right _ _) (QRat.min_le_left _ _)
  have hlo4 : lo4 ≤ p4 := QRat.le_trans (QRat.min_le_right _ _) (QRat.min_le_right _ _)
  have hhi1 : p1 ≤ hi4 := QRat.le_trans (QRat.le_max_left _ _) (QRat.le_max_left _ _)
  have hhi2 : p2 ≤ hi4 := QRat.le_trans (QRat.le_max_right _ _) (QRat.le_max_left _ _)
  have hhi3 : p3 ≤ hi4 := QRat.le_trans (QRat.le_max_left _ _) (QRat.le_max_right _ _)
  have hhi4 : p4 ≤ hi4 := QRat.le_trans (QRat.le_max_right _ _) (QRat.le_max_right _ _)
  rcases QRat.le_total QRat.zero x with hxpos | hxneg
  · -- Case 0 ≤ x
    have hxy_lo : x * J.lo ≤ x * y := QRat.mul_le_mul_of_nonneg_left hy.1 hxpos
    have hxy_hi : x * y ≤ x * J.hi := QRat.mul_le_mul_of_nonneg_left hy.2 hxpos
    constructor
    · rcases QRat.le_total QRat.zero J.lo with hjpos | hjneg
      · exact QRat.le_trans hlo1 (QRat.le_trans (QRat.mul_le_mul_of_nonneg_right hx.1 hjpos) hxy_lo)
      · exact QRat.le_trans hlo3 (QRat.le_trans (QRat.mul_le_mul_of_nonpos_right hx.2 hjneg) hxy_lo)
    · rcases QRat.le_total QRat.zero J.hi with hjpos | hjneg
      · exact QRat.le_trans hxy_hi (QRat.le_trans (QRat.mul_le_mul_of_nonneg_right hx.2 hjpos) hhi4)
      · exact QRat.le_trans hxy_hi (QRat.le_trans (QRat.mul_le_mul_of_nonpos_right hx.1 hjneg) hhi2)
  · -- Case x ≤ 0
    have hxy_lo : x * J.hi ≤ x * y := QRat.mul_le_mul_of_nonpos_left hy.2 hxneg
    have hxy_hi : x * y ≤ x * J.lo := QRat.mul_le_mul_of_nonpos_left hy.1 hxneg
    constructor
    · rcases QRat.le_total QRat.zero J.hi with hjpos | hjneg
      · exact QRat.le_trans hlo2 (QRat.le_trans (QRat.mul_le_mul_of_nonneg_right hx.1 hjpos) hxy_lo)
      · exact QRat.le_trans hlo4 (QRat.le_trans (QRat.mul_le_mul_of_nonpos_right hx.2 hjneg) hxy_lo)
    · rcases QRat.le_total QRat.zero J.lo with hjpos | hjneg
      · exact QRat.le_trans hxy_hi (QRat.le_trans (QRat.mul_le_mul_of_nonneg_right hx.2 hjpos) hhi3)
      · exact QRat.le_trans hxy_hi (QRat.le_trans (QRat.mul_le_mul_of_nonpos_right hx.1 hjneg) hhi1)

/-- Proved soundness of interval widening under an exact absolute-error bound. -/
theorem inInterval_widen {x err eps : QRat} {I : QInterval}
    (hx : inInterval x I) (herr : err.abs ≤ eps) :
    inInterval (x + err) (I.widen eps) := by
  have ⟨hlo, hhi⟩ := QRat.abs_bounds herr
  exact ⟨QRat.add_le_add hx.1 hlo, QRat.add_le_add hx.2 hhi⟩

/-! ## Continuous State & Exact ODE Taylor-Remainder Enclosure -/

/-- Exact rational continuous state vector in `ℚ^d`. -/
abbrev ContState (d : Nat) := Fin d → QRat

/-- Exact rational interval box in `ℚ^d`. -/
abbrev BoxState (d : Nat) := Fin d → QInterval

/-- Pointwise membership of a continuous state vector inside a box. -/
def inBox {d : Nat} (x : ContState d) (B : BoxState d) : Prop :=
  ∀ i : Fin d, inInterval (x i) (B i)

/-- Degenerate exact box containing a single continuous state `x`. -/
def pointBox {d : Nat} (x : ContState d) : BoxState d :=
  fun i => QInterval.point (x i)

theorem inBox_pointBox {d : Nat} (x : ContState d) : inBox x (pointBox x) :=
  fun i => inInterval_point (x i)

/-- Exact second-order Euler/Taylor remainder bound `(1/2) · L · M · dt²`
    for an ODE `dx/dt = f(x, u)` with Lipschitz constant `L` and speed bound `M`
    over step `dt ≥ 0`. -/
def taylorRemainder (L M dt : QRat) : QRat :=
  QRat.half * L * M * dt * dt

/-- Exact interval enclosure of one ODE flow step `x(t + dt) ∈ [lo, hi]`
    using an interval extension `fBox` of `f(x, u)` and Taylor remainder bound
    `(1/2) · L · M · dt²`. -/
def odeStepEnclosure {d : Nat} {Ctrl : Type}
    (fBox : BoxState d → Ctrl → BoxState d)
    (L M dt : QRat) (X : BoxState d) (u : Ctrl) : BoxState d :=
  fun i =>
    let euler := (X i).add ((QInterval.point dt).mul (fBox X u i))
    euler.widen (taylorRemainder L M dt)

/-- Exact specification that `xNext` is a sound continuous ODE flow solution
    `x(t + dt)` of `dx/dt = f(x, u)` over `[t, t + dt]` satisfying the
    Lipschitz/Taylor remainder bound `|x(t + dt) - (x(t) + dt·f(x(t), u))| ≤ (1/2) L M dt²`. -/
def ValidOdeFlow {d : Nat} {Ctrl : Type}
    (f : ContState d → Ctrl → ContState d)
    (L M dt : QRat) (u : Ctrl) (x xNext : ContState d) : Prop :=
  QRat.zero ≤ L ∧ QRat.zero ≤ M ∧ QRat.zero ≤ dt ∧
  ∀ i : Fin d, (xNext i - (x i + dt * f x u i)).abs ≤ taylorRemainder L M dt

/-- Soundness of an interval extension `fBox` for vector field `f`. -/
def SoundBoxField {d : Nat} {Ctrl : Type}
    (f : ContState d → Ctrl → ContState d)
    (fBox : BoxState d → Ctrl → BoxState d) : Prop :=
  ∀ (x : ContState d) (X : BoxState d) (u : Ctrl),
    inBox x X → inBox (f x u) (fBox X u)

/-- Fundamental ODE enclosure soundness theorem: any true continuous flow
    `x(t + dt)` satisfying `ValidOdeFlow` from `x ∈ X` is guaranteed to lie inside
    `odeStepEnclosure fBox L M dt X u`. -/
theorem odeStepEnclosure_sound {d : Nat} {Ctrl : Type}
    {f : ContState d → Ctrl → ContState d}
    {fBox : BoxState d → Ctrl → BoxState d}
    {L M dt : QRat} {X : BoxState d} {u : Ctrl} {x xNext : ContState d}
    (hfield : SoundBoxField f fBox)
    (hx : inBox x X)
    (hflow : ValidOdeFlow f L M dt u x xNext) :
    inBox xNext (odeStepEnclosure fBox L M dt X u) := by
  intro i
  have hfx : inInterval (f x u i) (fBox X u i) := hfield x X u hx i
  have hdtf : inInterval (dt * f x u i) ((QInterval.point dt).mul (fBox X u i)) :=
    inInterval_mul (inInterval_point dt) hfx
  have heuler : inInterval (x i + dt * f x u i) ((X i).add ((QInterval.point dt).mul (fBox X u i))) :=
    inInterval_add (hx i) hdtf
  have hrem := hflow.2.2.2 i
  have hwiden := inInterval_widen heuler hrem
  have heqv : ((x i + dt * f x u i) + (xNext i - (x i + dt * f x u i))).eqv (xNext i) :=
    QRat.add_sub_cancel_eqv (x i + dt * f x u i) (xNext i)
  exact ⟨QRat.le_of_le_eqv_right hwiden.1 heqv,
         QRat.add_le_of_eqv_left heqv.symm hwiden.2⟩

/-! ## Hybrid Automaton & Discrete Barrier Certificate Invariance -/

/-- Exact hybrid state `(mode, x)` pairing a discrete controller mode with continuous state. -/
structure HybridState (Mode : Type) (d : Nat) where
  mode : Mode
  x    : ContState d

/-- Continuous-discrete hybrid automaton with exact ODE enclosures and mode jumps. -/
structure HybridAutomaton (Mode Ctrl : Type) (d : Nat) where
  /-- Mode-indexed vector field `dx/dt = flow m x u`. -/
  flow       : Mode → ContState d → Ctrl → ContState d
  /-- Sound interval extension of `flow`. -/
  flowBox    : Mode → BoxState d → Ctrl → BoxState d
  /-- Mode Lipschitz constant `L ≥ 0`. -/
  lipschitz  : Mode → QRat
  /-- Mode velocity bound `M ≥ 0`. -/
  velBound   : Mode → QRat
  /-- Control input law for continuous flow in mode `m`. -/
  ctrlLaw    : Mode → ContState d → Ctrl
  /-- Domain invariant allowing continuous flow in mode `m` from state `x`. -/
  flowInv    : Mode → ContState d → Prop
  /-- Guard enabling discrete mode jump `(m, x) → (m', reset m x m')`. -/
  jumpGuard  : Mode → ContState d → Mode → Prop
  /-- Continuous state reset map on discrete mode jump. -/
  jumpReset  : Mode → ContState d → Mode → ContState d
  /-- Target safety envelope predicate `safe m x`. -/
  safe       : Mode → ContState d → Prop

/-- Single hybrid execution step of duration `dt`: either a continuous ODE enclosure
    flow step (preserving mode) or a guarded discrete mode jump. -/
inductive HybridStep {Mode Ctrl : Type} {d : Nat}
    (H : HybridAutomaton Mode Ctrl d) (dt : QRat) :
    HybridState Mode d → HybridState Mode d → Prop where
  | contFlow {m : Mode} {x x' : ContState d}
      (hinv : H.flowInv m x)
      (henc : inBox x' (odeStepEnclosure (H.flowBox m) (H.lipschitz m) (H.velBound m)
                dt (pointBox x) (H.ctrlLaw m x))) :
      HybridStep H dt ⟨m, x⟩ ⟨m, x'⟩
  | modeJump {m m' : Mode} {x : ContState d}
      (hguard : H.jumpGuard m x m') :
      HybridStep H dt ⟨m, x⟩ ⟨m', H.jumpReset m x m'⟩

/-- Multi-step `n`-step hybrid execution trace from `s₀` to `sₙ`. -/
inductive HybridTrace {Mode Ctrl : Type} {d : Nat}
    (H : HybridAutomaton Mode Ctrl d) (dt : QRat) :
    Nat → HybridState Mode d → HybridState Mode d → Prop where
  | zero (s : HybridState Mode d) :
      HybridTrace H dt 0 s s
  | step {n : Nat} {s₀ s₁ s₂ : HybridState Mode d}
      (htrace : HybridTrace H dt n s₀ s₁)
      (hstep  : HybridStep H dt s₁ s₂) :
      HybridTrace H dt (n + 1) s₀ s₂

/-- Exact rational barrier certificate / negative Lyapunov function `B(mode, x)`. -/
abbrev BarrierFn (Mode : Type) (d : Nat) := Mode → ContState d → QRat

/-- Discrete Barrier Certificate / Lyapunov Safety Envelope Theorem (`hybrid_barrier_invariant`):
    If a barrier function `B(mode, x) ≥ 0` holds initially, implies membership in the
    safe envelope `H.safe`, and is non-decreasing across every continuous ODE enclosure
    flow step and every discrete mode jump, then for ALL `n : Nat` steps:
    1. `B(s₀) ≤ B(sₙ)` (safety margin never degrades),
    2. `0 ≤ B(sₙ)` (barrier certificate remains non-negative), and
    3. `H.safe sₙ.mode sₙ.x` (controller stays inside the safe envelope forever). -/
theorem hybrid_barrier_invariant {Mode Ctrl : Type} {d : Nat}
    (H : HybridAutomaton Mode Ctrl d) (dt : QRat)
    (B : BarrierFn Mode d)
    (hSafeOfBarrier : ∀ m x, QRat.zero ≤ B m x → H.safe m x)
    (hFlowNonDec : ∀ m x x',
      H.flowInv m x →
      QRat.zero ≤ B m x →
      inBox x' (odeStepEnclosure (H.flowBox m) (H.lipschitz m) (H.velBound m)
        dt (pointBox x) (H.ctrlLaw m x)) →
      B m x ≤ B m x')
    (hJumpNonDec : ∀ m m' x,
      H.jumpGuard m x m' →
      QRat.zero ≤ B m x →
      B m x ≤ B m' (H.jumpReset m x m')) :
    ∀ (n : Nat) (s₀ sₙ : HybridState Mode d),
      QRat.zero ≤ B s₀.mode s₀.x →
      HybridTrace H dt n s₀ sₙ →
      B s₀.mode s₀.x ≤ B sₙ.mode sₙ.x ∧
      QRat.zero ≤ B sₙ.mode sₙ.x ∧
      H.safe sₙ.mode sₙ.x := by
  intro n s₀ sₙ hinit htrace
  induction htrace with
  | zero s =>
    exact ⟨QRat.le_refl _, hinit, hSafeOfBarrier s.mode s.x hinit⟩
  | step _ hstep ih =>
    have ⟨hmargin, hnonneg, _⟩ := ih hinit
    cases hstep with
    | contFlow hinv henc =>
      have hinc := hFlowNonDec _ _ _ hinv hnonneg henc
      have hm' := QRat.le_trans hmargin hinc
      have hn' := QRat.le_trans hnonneg hinc
      exact ⟨hm', hn', hSafeOfBarrier _ _ hn'⟩
    | modeJump hguard =>
      have hinc := hJumpNonDec _ _ _ hguard hnonneg
      have hm' := QRat.le_trans hmargin hinc
      have hn' := QRat.le_trans hnonneg hinc
      exact ⟨hm', hn', hSafeOfBarrier _ _ hn'⟩

/-- Convenience corollary lifting a true ODE continuous flow step (`ValidOdeFlow`)
    directly into `HybridStep.contFlow` via `odeStepEnclosure_sound`. -/
theorem hybridStep_of_validOdeFlow {Mode Ctrl : Type} {d : Nat}
    {H : HybridAutomaton Mode Ctrl d} {dt : QRat} {m : Mode} {x x' : ContState d}
    (hfield : SoundBoxField (H.flow m) (H.flowBox m))
    (hinv : H.flowInv m x)
    (hflow : ValidOdeFlow (H.flow m) (H.lipschitz m) (H.velBound m) dt (H.ctrlLaw m x) x x') :
    HybridStep H dt ⟨m, x⟩ ⟨m, x'⟩ :=
  HybridStep.contFlow hinv (odeStepEnclosure_sound hfield (inBox_pointBox x) hflow)

/-! ## Concrete Verified Thermal Safety Envelope (`thermostatSafe_proved`) -/

/-- Discrete operating modes of a two-mode thermostat hybrid controller. -/
inductive ThermostatMode where
  | heating
  | cooling
  deriving DecidableEq, BEq, Repr

/-- Exact temperature envelope bounds `[18°C, 22°C]` and deadband thresholds `[19°C, 21°C]`. -/
def T_MIN : QRat := QRat.ofNat 18
def T_LOW : QRat := QRat.ofNat 19
def T_HIGH : QRat := QRat.ofNat 21
def T_MAX : QRat := QRat.ofNat 22

/-- Exact discrete step size `dt = 1/2`, Lipschitz `L = 1/2`, velocity bound `M = 2`.
    This gives exact Taylor remainder `(1/2) * (1/2) * 2 * (1/2)^2 = 1/8`. -/
def thermoDt : QRat := QRat.half
def thermoL  : QRat := QRat.half
def thermoM  : QRat := QRat.ofNat 2

/-- Safe temperature envelope: `18 ≤ T ≤ 22`. -/
def thermostatSafe (_m : ThermostatMode) (x : ContState 1) : Prop :=
  T_MIN ≤ x ⟨0, Nat.zero_lt_one⟩ ∧ x ⟨0, Nat.zero_lt_one⟩ ≤ T_MAX

/-- Exact rational barrier certificate for the thermostat:
    `B(m, T) = min(0, min(T - 18, 22 - T))`.
    Non-negative (`0 ≤ B`) iff `18 ≤ T ≤ 22`, and constantly `0` throughout the safe set. -/
def thermostatBarrier (_m : ThermostatMode) (x : ContState 1) : QRat :=
  let t := x ⟨0, Nat.zero_lt_one⟩
  QRat.min QRat.zero (QRat.min (t - T_MIN) (T_MAX - t))

/-- Constant heating/cooling rate vector field (`+1°C/s` heating, `-1°C/s` cooling). -/
def thermoFlow (m : ThermostatMode) (_x : ContState 1) (_u : Unit) : ContState 1 :=
  fun _ => match m with
    | .heating => QRat.one
    | .cooling => -QRat.one

/-- Exact point-interval extension of `thermoFlow`. -/
def thermoFlowBox (m : ThermostatMode) (_X : BoxState 1) (_u : Unit) : BoxState 1 :=
  fun _ => QInterval.point (match m with
    | .heating => QRat.one
    | .cooling => -QRat.one)

theorem thermoFlowBox_sound (m : ThermostatMode) :
    SoundBoxField (thermoFlow m) (thermoFlowBox m) := by
  intro x X u _ i
  exact inInterval_point _

/-- Safe deadband thermostat hybrid automaton:
    - Continuous heating allowed only while `T ≤ 21`;
    - Continuous cooling allowed only while `19 ≤ T`;
    - Hysteresis mode jumps switch `heating → cooling` at `T ≥ 21` and
      `cooling → heating` at `T ≤ 19` without discontinuous temperature resets. -/
def safeThermostatAutomaton : HybridAutomaton ThermostatMode Unit 1 where
  flow      := thermoFlow
  flowBox   := thermoFlowBox
  lipschitz := fun _ => thermoL
  velBound  := fun _ => thermoM
  ctrlLaw   := fun _ _ => ()
  flowInv   := fun m x => match m with
    | .heating => x ⟨0, Nat.zero_lt_one⟩ ≤ T_HIGH
    | .cooling => T_LOW ≤ x ⟨0, Nat.zero_lt_one⟩
  jumpGuard := fun m x m' => match m, m' with
    | .heating, .cooling => T_HIGH ≤ x ⟨0, Nat.zero_lt_one⟩
    | .cooling, .heating => x ⟨0, Nat.zero_lt_one⟩ ≤ T_LOW
    | _, _               => False
  jumpReset := fun _ x _ => x
  safe      := thermostatSafe

private theorem thermostatBarrier_nonneg_iff (m : ThermostatMode) (x : ContState 1) :
    QRat.zero ≤ thermostatBarrier m x ↔ thermostatSafe m x := by
  unfold thermostatBarrier thermostatSafe
  dsimp only
  generalize hx0 : x ⟨0, Nat.zero_lt_one⟩ = t
  constructor
  · intro h
    have hmin : QRat.zero ≤ QRat.min (t - T_MIN) (T_MAX - t) :=
      QRat.le_trans h (QRat.min_le_right _ _)
    have hlo : QRat.zero ≤ t - T_MIN := QRat.le_trans hmin (QRat.min_le_left _ _)
    have hhi : QRat.zero ≤ T_MAX - t := QRat.le_trans hmin (QRat.min_le_right _ _)
    change (0 : Int) * ((t.den * 1 : Nat) : Int) ≤ (t.num * 1 + (-18) * (t.den : Int)) * 1 at hlo
    change (0 : Int) * ((1 * t.den : Nat) : Int) ≤ (22 * (t.den : Int) + (-t.num) * 1) * 1 at hhi
    change (18 : Int) * (t.den : Int) ≤ t.num * 1 ∧ t.num * 1 ≤ (22 : Int) * (t.den : Int)
    omega
  · intro ⟨hlo, hhi⟩
    apply QRat.le_min (QRat.le_refl QRat.zero)
    apply QRat.le_min
    · change (18 : Int) * (t.den : Int) ≤ t.num * 1 at hlo
      change (0 : Int) * ((t.den * 1 : Nat) : Int) ≤ (t.num * 1 + (-18) * (t.den : Int)) * 1
      omega
    · change t.num * 1 ≤ (22 : Int) * (t.den : Int) at hhi
      change (0 : Int) * ((1 * t.den : Nat) : Int) ≤ (22 * (t.den : Int) + (-t.num) * 1) * 1
      omega

private theorem thermostatBarrier_le_zero (m : ThermostatMode) (x : ContState 1) :
    thermostatBarrier m x ≤ QRat.zero :=
  QRat.min_le_left _ _

/-- Exact verified arithmetic lemma: in heating mode with `18 ≤ T ≤ 21`,
    the entire Euler+Taylor enclosure `[T + 3/8, T + 5/8]` lies inside `[18, 22]`. -/
private theorem heating_enclosure_safe (x x' : ContState 1)
    (hsafe : thermostatSafe .heating x)
    (hinv : x ⟨0, Nat.zero_lt_one⟩ ≤ T_HIGH)
    (henc : inBox x' (odeStepEnclosure (thermoFlowBox .heating) thermoL thermoM thermoDt
              (pointBox x) ())) :
    thermostatSafe .heating x' := by
  have h0 := henc ⟨0, Nat.zero_lt_one⟩
  unfold odeStepEnclosure pointBox thermoFlowBox thermoL thermoM thermoDt taylorRemainder
    QInterval.point QInterval.widen QInterval.add QInterval.mul inInterval at h0
  dsimp only at h0
  unfold thermostatSafe at hsafe ⊢
  generalize hx : x ⟨0, Nat.zero_lt_one⟩ = t at hsafe hinv h0
  generalize hx' : x' ⟨0, Nat.zero_lt_one⟩ = t' at h0 ⊢
  have ⟨hlo, hhi⟩ := h0
  change ((t.num * 2 + 1 * (t.den : Int)) * 16 + (-2) * ((t.den * 2 : Nat) : Int)) * (t'.den : Int) ≤
         t'.num * ((t.den * 2 * 16 : Nat) : Int) at hlo
  change t'.num * ((t.den * 2 * 16 : Nat) : Int) ≤
         ((t.num * 2 + 1 * (t.den : Int)) * 16 + 2 * ((t.den * 2 : Nat) : Int)) * (t'.den : Int) at hhi
  have ht_lo : (18 : Int) * (t.den : Int) ≤ t.num := by
    have := hsafe.1; change (18 : Int) * (t.den : Int) ≤ t.num * 1 at this; omega
  have ht_hi : t.num ≤ (21 : Int) * (t.den : Int) := by
    change t.num * 1 ≤ (21 : Int) * (t.den : Int) at hinv; omega
  have htd : (0 : Int) < (t.den : Int) := int_natCast_pos t.den_pos
  have ht'd : (0 : Int) < (t'.den : Int) := int_natCast_pos t'.den_pos
  have hmul_td : ((t.den * 2 : Nat) : Int) = (t.den : Int) * 2 := Int.natCast_mul _ _
  have hmul_32 : ((t.den * 2 * 16 : Nat) : Int) = (t.den : Int) * 32 := by
    rw [Int.natCast_mul, Int.natCast_mul]; omega
  rw [hmul_td, hmul_32] at hlo hhi
  constructor
  · change (18 : Int) * (t'.den : Int) ≤ t'.num * 1
    have hstep : (18 * (t'.den : Int)) * ((t.den : Int) * 32) ≤
                 t'.num * ((t.den : Int) * 32) := by
      have h1 : 18 * ((t.den : Int) * 32) ≤
                (t.num * 2 + 1 * (t.den : Int)) * 16 + (-2) * ((t.den : Int) * 2) := by omega
      have h2 := Int.mul_le_mul_of_nonneg_right h1 (by omega : (0 : Int) ≤ (t'.den : Int))
      have h3 : 18 * ((t.den : Int) * 32) * (t'.den : Int) =
                (18 * (t'.den : Int)) * ((t.den : Int) * 32) := by ac_rfl
      omega
    have hres := int_le_of_mul_le_mul_right hstep (by omega : (0 : Int) < (t.den : Int) * 32)
    omega
  · change t'.num * 1 ≤ (22 : Int) * (t'.den : Int)
    have hstep : t'.num * ((t.den : Int) * 32) ≤
                 (22 * (t'.den : Int)) * ((t.den : Int) * 32) := by
      have h1 : (t.num * 2 + 1 * (t.den : Int)) * 16 + 2 * ((t.den : Int) * 2) ≤
                22 * ((t.den : Int) * 32) := by omega
      have h2 := Int.mul_le_mul_of_nonneg_right h1 (by omega : (0 : Int) ≤ (t'.den : Int))
      have h3 : 22 * ((t.den : Int) * 32) * (t'.den : Int) =
                (22 * (t'.den : Int)) * ((t.den : Int) * 32) := by ac_rfl
      omega
    have hres := int_le_of_mul_le_mul_right hstep (by omega : (0 : Int) < (t.den : Int) * 32)
    omega

/-- Exact verified arithmetic lemma: in cooling mode with `19 ≤ T ≤ 22`,
    the entire Euler+Taylor enclosure `[T - 5/8, T - 3/8]` lies inside `[18, 22]`. -/
private theorem cooling_enclosure_safe (x x' : ContState 1)
    (hsafe : thermostatSafe .cooling x)
    (hinv : T_LOW ≤ x ⟨0, Nat.zero_lt_one⟩)
    (henc : inBox x' (odeStepEnclosure (thermoFlowBox .cooling) thermoL thermoM thermoDt
              (pointBox x) ())) :
    thermostatSafe .cooling x' := by
  have h0 := henc ⟨0, Nat.zero_lt_one⟩
  unfold odeStepEnclosure pointBox thermoFlowBox thermoL thermoM thermoDt taylorRemainder
    QInterval.point QInterval.widen QInterval.add QInterval.mul inInterval at h0
  dsimp only at h0
  unfold thermostatSafe at hsafe ⊢
  generalize hx : x ⟨0, Nat.zero_lt_one⟩ = t at hsafe hinv h0
  generalize hx' : x' ⟨0, Nat.zero_lt_one⟩ = t' at h0 ⊢
  have ⟨hlo, hhi⟩ := h0
  change ((t.num * 2 + (-1) * (t.den : Int)) * 16 + (-2) * ((t.den * 2 : Nat) : Int)) * (t'.den : Int) ≤
         t'.num * ((t.den * 2 * 16 : Nat) : Int) at hlo
  change t'.num * ((t.den * 2 * 16 : Nat) : Int) ≤
         ((t.num * 2 + (-1) * (t.den : Int)) * 16 + 2 * ((t.den * 2 : Nat) : Int)) * (t'.den : Int) at hhi
  have ht_lo : (19 : Int) * (t.den : Int) ≤ t.num := by
    change (19 : Int) * (t.den : Int) ≤ t.num * 1 at hinv; omega
  have ht_hi : t.num ≤ (22 : Int) * (t.den : Int) := by
    have := hsafe.2; change t.num * 1 ≤ (22 : Int) * (t.den : Int) at this; omega
  have htd : (0 : Int) < (t.den : Int) := int_natCast_pos t.den_pos
  have ht'd : (0 : Int) < (t'.den : Int) := int_natCast_pos t'.den_pos
  have hmul_td : ((t.den * 2 : Nat) : Int) = (t.den : Int) * 2 := Int.natCast_mul _ _
  have hmul_32 : ((t.den * 2 * 16 : Nat) : Int) = (t.den : Int) * 32 := by
    rw [Int.natCast_mul, Int.natCast_mul]; omega
  rw [hmul_td, hmul_32] at hlo hhi
  constructor
  · change (18 : Int) * (t'.den : Int) ≤ t'.num * 1
    have hstep : (18 * (t'.den : Int)) * ((t.den : Int) * 32) ≤
                 t'.num * ((t.den : Int) * 32) := by
      have h1 : 18 * ((t.den : Int) * 32) ≤
                (t.num * 2 + (-1) * (t.den : Int)) * 16 + (-2) * ((t.den : Int) * 2) := by omega
      have h2 := Int.mul_le_mul_of_nonneg_right h1 (by omega : (0 : Int) ≤ (t'.den : Int))
      have h3 : 18 * ((t.den : Int) * 32) * (t'.den : Int) =
                (18 * (t'.den : Int)) * ((t.den : Int) * 32) := by ac_rfl
      omega
    have hres := int_le_of_mul_le_mul_right hstep (by omega : (0 : Int) < (t.den : Int) * 32)
    omega
  · change t'.num * 1 ≤ (22 : Int) * (t'.den : Int)
    have hstep : t'.num * ((t.den : Int) * 32) ≤
                 (22 * (t'.den : Int)) * ((t.den : Int) * 32) := by
      have h1 : (t.num * 2 + (-1) * (t.den : Int)) * 16 + 2 * ((t.den : Int) * 2) ≤
                22 * ((t.den : Int) * 32) := by omega
      have h2 := Int.mul_le_mul_of_nonneg_right h1 (by omega : (0 : Int) ≤ (t'.den : Int))
      have h3 : 22 * ((t.den : Int) * 32) * (t'.den : Int) =
                (22 * (t'.den : Int)) * ((t.den : Int) * 32) := by ac_rfl
      omega
    have hres := int_le_of_mul_le_mul_right hstep (by omega : (0 : Int) < (t.den : Int) * 32)
    omega

/-- Concrete verified Thermal Control Safety Envelope Theorem (`thermostatSafe_proved`):
    Starting from ANY mode and ANY safe initial temperature `18 ≤ T₀ ≤ 22`,
    `safeThermostatAutomaton` remains strictly inside `[18, 22]` for ALL `n : Nat`
    hybrid steps (arbitrary interleavings of exact ODE enclosure flows and mode switches). -/
theorem thermostatSafe_proved :
    ∀ (n : Nat) (s₀ sₙ : HybridState ThermostatMode 1),
      thermostatSafe s₀.mode s₀.x →
      HybridTrace safeThermostatAutomaton thermoDt n s₀ sₙ →
      thermostatSafe sₙ.mode sₙ.x := by
  intro n s₀ sₙ hinit htrace
  have hb0 : QRat.zero ≤ thermostatBarrier s₀.mode s₀.x :=
    (thermostatBarrier_nonneg_iff s₀.mode s₀.x).mpr hinit
  have hinv := hybrid_barrier_invariant safeThermostatAutomaton thermoDt thermostatBarrier
    (fun m x hb => (thermostatBarrier_nonneg_iff m x).mp hb)
    (fun m x x' hflowInv hb henc => by
      have hsafe := (thermostatBarrier_nonneg_iff m x).mp hb
      have hsafe' : thermostatSafe m x' := by
        cases m with
        | heating => exact heating_enclosure_safe x x' hsafe hflowInv henc
        | cooling => exact cooling_enclosure_safe x x' hsafe hflowInv henc
      exact QRat.le_trans (thermostatBarrier_le_zero m x)
        ((thermostatBarrier_nonneg_iff m x').mpr hsafe'))
    (fun m m' x _ hb => by
      have hsafe := (thermostatBarrier_nonneg_iff m x).mp hb
      exact QRat.le_trans (thermostatBarrier_le_zero m x)
        ((thermostatBarrier_nonneg_iff m' x).mpr hsafe))
    n s₀ sₙ hb0 htrace
  exact hinv.2.2

/-! ## Adversarial Unsafe-Trajectory Cheat Counterexample -/

/-- Cheating/buggy thermostat automaton that omits the upper continuous flow guard
    (`flowInv := fun _ _ => True`), allowing the heater to stay ON past `21°C`. -/
def unsafeThermostatAutomaton : HybridAutomaton ThermostatMode Unit 1 where
  flow      := thermoFlow
  flowBox   := thermoFlowBox
  lipschitz := fun _ => thermoL
  velBound  := fun _ => thermoM
  ctrlLaw   := fun _ _ => ()
  flowInv   := fun _ _ => True
  jumpGuard := fun _ _ _ => False
  jumpReset := fun _ x _ => x
  safe      := thermostatSafe

/-- Concrete safe initial state `s₀ = (heating, 21°C)` inside `[18, 22]`. -/
def unsafeInitState : HybridState ThermostatMode 1 :=
  ⟨.heating, fun _ => T_HIGH⟩

/-- Concrete intermediate states `21.5°C`, `22.0°C`, and unsafe `22.5°C`
    along exact `dt = 1/2`, `dT/dt = +1` heating trajectory. -/
private def tempState (n : Int) (d : Nat) (h : 0 < d := by omega) : HybridState ThermostatMode 1 :=
  ⟨.heating, fun _ => QRat.mkPos n d h⟩

private theorem exact_heating_step (a : Int) :
    HybridStep unsafeThermostatAutomaton thermoDt
      (tempState a 2) (tempState (a + 1) 2) := by
  apply HybridStep.contFlow trivial
  intro i
  have hi : i = ⟨0, Nat.zero_lt_one⟩ := by
    cases i with
    | mk v hv =>
      have : v = 0 := by omega
      subst this; rfl
  subst hi
  constructor
  · change ((a * 2 + 1 * 2) * 16 + (-2) * 4) * 2 ≤ (a + 1) * 64
    omega
  · change (a + 1) * 64 ≤ ((a * 2 + 1 * 2) * 16 + 2 * 4) * 2
    omega

/-- Concrete adversarial counterexample (`unsafeThermostat_violates_envelope`):
    Starting from safe state `(heating, 21°C)` (`21 ∈ [18, 22]`), the unguarded
    cheating thermostat reaches `(heating, 22.5°C)` in 3 valid continuous ODE steps,
    strictly violating both `thermostatSafe` and `0 ≤ thermostatBarrier`. -/
theorem unsafeThermostat_violates_envelope :
    ∃ (n : Nat) (sBad : HybridState ThermostatMode 1),
      thermostatSafe unsafeInitState.mode unsafeInitState.x ∧
      HybridTrace unsafeThermostatAutomaton thermoDt n unsafeInitState sBad ∧
      ¬ thermostatSafe sBad.mode sBad.x ∧
      thermostatBarrier sBad.mode sBad.x < QRat.zero := by
  refine ⟨3, tempState 45 2, ?_, ?_, ?_, ?_⟩
  · -- Safe initial state: 18 ≤ 21 ≤ 22
    exact ⟨by decide, by decide⟩
  · -- 3-step exact ODE trace: 21 (42/2) → 21.5 (43/2) → 22 (44/2) → 22.5 (45/2)
    have hstep1 : HybridStep unsafeThermostatAutomaton thermoDt
        unsafeInitState (tempState 43 2) := by
      apply HybridStep.contFlow trivial
      intro i
      have hi : i = ⟨0, Nat.zero_lt_one⟩ := by
        cases i with
        | mk v hv =>
          have : v = 0 := by omega
          subst this; rfl
      subst hi
      exact ⟨by decide, by decide⟩
    have hstep2 := exact_heating_step 43
    have hstep3 := exact_heating_step 44
    exact HybridTrace.step
      (HybridTrace.step
        (HybridTrace.step (HybridTrace.zero unsafeInitState) hstep1)
        hstep2)
      hstep3
  · -- Violates safe envelope: 45/2 = 22.5 > 22
    intro hsafe
    have hhi : (tempState 45 2).x ⟨0, Nat.zero_lt_one⟩ ≤ T_MAX := hsafe.2
    change (45 : Int) * 1 ≤ (22 : Int) * 2 at hhi
    omega
  · -- Barrier certificate strictly negative at 22.5°C
    decide

/-! ## Bridge to `Wrela.Semantics` Exact Step Budgets -/

/-- Wrela budget expression bounding `n` discrete hybrid control enclosure steps
    (linear in horizon `n`, compatible with `Wrela.Semantics.BudgetExpr`). -/
def hybridHorizonBudget (costPerStep : Nat) :
    Wrela.Semantics.BudgetExpr :=
  { linNum := costPerStep, linDen := 1, logMul := 0, quadMul := 0, constVal := 1 }

theorem hybridHorizonBudget_valid (costPerStep : Nat) :
    (hybridHorizonBudget costPerStep).valid := by
  unfold hybridHorizonBudget Wrela.Semantics.BudgetExpr.valid
  dsimp only
  omega

end Wrela.Isa.HybridOde
