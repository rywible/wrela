/-
  WrelaCore.Core.BoundedValues: Wave 1 (PX-12) bounded value types, exact normalized
  rationals, total checked machine arithmetic, arbitrary-capacity canonical maps,
  bounded sequences with comprehensions/aggregations, bounded strictly-positive trees
  with preorder codecs, declarative selection (`BestSpec` / `ApproxSpec`), and
  stratified reflection preservation.

  Soundness discipline:
  - Zero `sorry`, zero custom axioms (strictly `{propext, Quot.sound, Classical.choice}`),
    zero `native_decide` / `bv_decide`, zero `unsafe` / `partial` / `implemented_by`,
    zero IEEE-754 floats.
  - Pure `WrelaCore` Tier 0A module: zero imports from `WrelaTargets` or `WrelaCI`.
  - No global collection-size constant: `BoundedMap` is parameterized by an explicit
    `maxCap : Nat` (supporting 256-entry maps and larger).
-/
import WrelaCore.Core.DataAndStreams
import WrelaCore.Core.HyperProbReflect

namespace WrelaCore.Core.BoundedValues

open WrelaCore.Semantics
open WrelaCore.Core.DataAndStreams
open WrelaCore.Core.HyperProbReflect

/-! ============================================================================
    1. Normalized Exact Rationals (`CanonRat`)
    ============================================================================ -/

/-- Explicit error domain for exact canonical rational construction, decoding, and division. -/
inductive RatErr where
  | zeroDen
  | nonCanonical
  | divByZero
  deriving DecidableEq, BEq, Repr

/-- Canonical normalized exact rational `num / den`:
    - `den > 0` (sign is always carried on `num`)
    - `Nat.gcd num.natAbs den = 1` (reduced lowest terms)
    - `num = 0 → den = 1` (unique canonical zero `0 / 1`). -/
structure CanonRat where
  num      : Int
  den      : Nat
  denPos   : 0 < den
  coprime  : Nat.gcd num.natAbs den = 1
  zeroNorm : num = 0 → den = 1
  deriving Repr

namespace CanonRat

/-- Structural extensionality: two `CanonRat`s with equal `(num, den)` are identical. -/
theorem ext {a b : CanonRat} (hn : a.num = b.num) (hd : a.den = b.den) : a = b := by
  cases a
  cases b
  simp only [mk.injEq]
  exact ⟨hn, hd⟩

instance : DecidableEq CanonRat := fun a b =>
  if h : a.num = b.num ∧ a.den = b.den then
    isTrue (ext h.1 h.2)
  else
    isFalse (fun heq => h (by subst heq; exact ⟨rfl, rfl⟩))

instance : BEq CanonRat := ⟨fun a b => decide (a = b)⟩

/-- Canonical zero `0 / 1`. -/
def zero : CanonRat where
  num      := 0
  den      := 1
  denPos   := by omega
  coprime  := by decide
  zeroNorm := fun _ => rfl

/-- Canonical one `1 / 1`. -/
def one : CanonRat where
  num      := 1
  den      := 1
  denPos   := by omega
  coprime  := by decide
  zeroNorm := fun h => by cases h

/-- Embed an integer `n` as `n / 1`. -/
def ofInt (n : Int) : CanonRat where
  num      := n
  den      := 1
  denPos   := by omega
  coprime  := Nat.gcd_one_right n.natAbs
  zeroNorm := fun _ => rfl

/-- Embed a natural number `n` as `n / 1`. -/
def ofNat (n : Nat) : CanonRat := ofInt (n : Int)

/-- Embed `CanonRat` into `WRat`. -/
def toWRat (r : CanonRat) : WRat := ⟨r.num, r.den, r.denPos⟩

private theorem gcd_div_gcd_eq_one (a b : Nat) (hb : 0 < b) :
    Nat.gcd (a / Nat.gcd a b) (b / Nat.gcd a b) = 1 := by
  let g := Nat.gcd a b
  have hgPos : 0 < g := Nat.gcd_pos_of_pos_right a hb
  have ha : g * (a / g) = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have hbd : g * (b / g) = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have hmul : g * Nat.gcd (a / g) (b / g) = g * 1 := by
    rw [← Nat.gcd_mul_left, ha, hbd, Nat.mul_one]
  exact Nat.eq_of_mul_eq_mul_left hgPos hmul

private theorem int_tdiv_mul_cancel_of_dvd {n : Int} {g : Nat} (hdvd : g ∣ n.natAbs) :
    n.tdiv (g : Int) * (g : Int) = n := by
  have hrem : (n.tmod (g : Int)).natAbs = 0 := by
    rw [Int.natAbs_tmod, Int.natAbs_natCast]
    exact Nat.mod_eq_zero_of_dvd hdvd
  have hrem0 : n.tmod (g : Int) = 0 := Int.natAbs_eq_zero.mp hrem
  have hdiv := Int.mul_tdiv_add_tmod n (g : Int)
  rw [hrem0, Int.add_zero, Int.mul_comm] at hdiv
  exact hdiv

/-- Normalize an arbitrary fraction `(num, den)` with `0 < den` into canonical lowest terms. -/
def normalize (num : Int) (den : Nat) (hden : 0 < den) : CanonRat :=
  if h0 : num = 0 then
    zero
  else
    let g := Nat.gcd num.natAbs den
    have hgPos : 0 < g := Nat.gcd_pos_of_pos_right num.natAbs hden
    have hgLeDen : g ≤ den := Nat.le_of_dvd hden (Nat.gcd_dvd_right num.natAbs den)
    have hdenPos' : 0 < den / g := Nat.div_pos hgLeDen hgPos
    have hnumAbsPos : 0 < num.natAbs := Int.natAbs_pos.mpr h0
    have hgLeNum : g ≤ num.natAbs := Nat.le_of_dvd hnumAbsPos (Nat.gcd_dvd_left num.natAbs den)
    have hnatAbsDiv : (num.tdiv (g : Int)).natAbs = num.natAbs / g := by
      rw [Int.natAbs_tdiv, Int.natAbs_natCast]
      rfl
    have hcop : Nat.gcd (num.tdiv (g : Int)).natAbs (den / g) = 1 := by
      rw [hnatAbsDiv]
      exact gcd_div_gcd_eq_one num.natAbs den hden
    have hnz : num.tdiv (g : Int) ≠ 0 := by
      intro hdiv0
      have hna0 : (num.tdiv (g : Int)).natAbs = 0 := by rw [hdiv0]; rfl
      rw [hnatAbsDiv] at hna0
      have hpos := Nat.div_pos hgLeNum hgPos
      omega
    { num      := num.tdiv (g : Int)
      den      := den / g
      denPos   := hdenPos'
      coprime  := hcop
      zeroNorm := fun h => absurd h hnz }

/-- Normalization preserves the exact rational value: `normalize(n, d) = n / d`. -/
theorem normalize_val (num : Int) (den : Nat) (hden : 0 < den) :
    (normalize num den hden).num * (den : Int) =
      num * ((normalize num den hden).den : Int) := by
  unfold normalize
  by_cases h0 : num = 0
  · simp [h0, zero]
  · simp only [h0, ↓reduceDIte]
    let g := Nat.gcd num.natAbs den
    have hnum : num.tdiv (g : Int) * (g : Int) = num :=
      int_tdiv_mul_cancel_of_dvd (Nat.gcd_dvd_left num.natAbs den)
    have hdenEq : ((den / g : Nat) : Int) * (g : Int) = (den : Int) := by
      have hnat : (den / g) * g = den := Nat.div_mul_cancel (Nat.gcd_dvd_right num.natAbs den)
      have hcast := congrArg (fun x : Nat => (x : Int)) hnat
      simpa [Int.natCast_mul] using hcast
    calc num.tdiv (g : Int) * (den : Int)
        = num.tdiv (g : Int) * (((den / g : Nat) : Int) * (g : Int)) := by rw [hdenEq]
      _ = (num.tdiv (g : Int) * (g : Int)) * ((den / g : Nat) : Int) := by
          rw [← Int.mul_assoc, Int.mul_right_comm]
      _ = num * ((den / g : Nat) : Int) := by rw [hnum]

/-- Checked canonical constructor: strictly rejects zero denominators AND non-canonical
    encodings (`gcd(|num|, den) ≠ 1` or `num = 0 ∧ den ≠ 1`). -/
def mkChecked (num : Int) (den : Nat) : Except RatErr CanonRat :=
  if hden : 0 < den then
    if hcop : Nat.gcd num.natAbs den = 1 then
      if hzero : num = 0 ∧ den ≠ 1 then
        .error .nonCanonical
      else
        .ok
          { num      := num
            den      := den
            denPos   := hden
            coprime  := hcop
            zeroNorm := fun hn => by
              by_cases hd1 : den = 1
              · exact hd1
              · exact absurd ⟨hn, hd1⟩ hzero }
    else
      .error .nonCanonical
  else
    .error .zeroDen

/-- Exact normalized arithmetic and ordering on `CanonRat`. -/
def add (a b : CanonRat) : CanonRat :=
  normalize (a.num * (b.den : Int) + b.num * (a.den : Int)) (a.den * b.den)
    (Nat.mul_pos a.denPos b.denPos)

def neg (a : CanonRat) : CanonRat where
  num      := -a.num
  den      := a.den
  denPos   := a.denPos
  coprime  := by simpa [Int.natAbs_neg] using a.coprime
  zeroNorm := fun h => a.zeroNorm (by omega)

def sub (a b : CanonRat) : CanonRat := add a (neg b)

def mul (a b : CanonRat) : CanonRat :=
  normalize (a.num * b.num) (a.den * b.den) (Nat.mul_pos a.denPos b.denPos)

/-- Exact checked division rejecting zero divisors with `RatErr.divByZero`. -/
def div (a b : CanonRat) : Except RatErr CanonRat :=
  if hb : b.num = 0 then
    .error .divByZero
  else
    let num' := if b.num < 0 then -(a.num * (b.den : Int)) else a.num * (b.den : Int)
    let den' := a.den * b.num.natAbs
    have hden' : 0 < den' := Nat.mul_pos a.denPos (Int.natAbs_pos.mpr hb)
    .ok (normalize num' den' hden')

def le (a b : CanonRat) : Prop := a.num * (b.den : Int) ≤ b.num * (a.den : Int)
def lt (a b : CanonRat) : Prop := a.num * (b.den : Int) < b.num * (a.den : Int)

instance (a b : CanonRat) : Decidable (le a b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) ≤ b.num * (a.den : Int)))

instance (a b : CanonRat) : Decidable (lt a b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) < b.num * (a.den : Int)))

def ble (a b : CanonRat) : Bool := decide (le a b)
def blt (a b : CanonRat) : Bool := decide (lt a b)

instance : Add CanonRat := ⟨CanonRat.add⟩
instance : Sub CanonRat := ⟨CanonRat.sub⟩
instance : Mul CanonRat := ⟨CanonRat.mul⟩
instance : Neg CanonRat := ⟨CanonRat.neg⟩
instance : LE CanonRat := ⟨CanonRat.le⟩
instance : LT CanonRat := ⟨CanonRat.lt⟩

/-- Canonical equality theorem: structural equality on `CanonRat` is equivalent to
    exact mathematical rational equality `a.num * b.den = b.num * a.den`. -/
theorem eq_iff_cross_mul (a b : CanonRat) :
    a = b ↔ a.num * (b.den : Int) = b.num * (a.den : Int) := by
  constructor
  · intro h; subst h; rfl
  · intro hmul
    by_cases ha0 : a.num = 0
    · rw [ha0, Int.zero_mul] at hmul
      have haden : (a.den : Int) ≠ 0 := by have := a.denPos; omega
      have hb0 : b.num = 0 := by
        rcases Int.mul_eq_zero.mp hmul.symm with h | h
        · exact h
        · exact absurd h haden
      exact ext (ha0.trans hb0.symm) ((a.zeroNorm ha0).trans (b.zeroNorm hb0).symm)
    · have hbden : (b.den : Int) ≠ 0 := by have := b.denPos; omega
      have haden : (a.den : Int) ≠ 0 := by have := a.denPos; omega
      have hnatEq : a.num.natAbs * b.den = b.num.natAbs * a.den := by
        have h := congrArg Int.natAbs hmul
        simpa [Int.natAbs_mul, Int.natAbs_natCast] using h
      have hcopA : Nat.Coprime a.den a.num.natAbs := by
        unfold Nat.Coprime
        rw [Nat.gcd_comm]
        exact a.coprime
      have hcopB : Nat.Coprime b.den b.num.natAbs := by
        unfold Nat.Coprime
        rw [Nat.gcd_comm]
        exact b.coprime
      have hdvdAB : a.den ∣ b.den := by
        have h1 : a.den ∣ a.num.natAbs * b.den := by
          rw [hnatEq]
          exact Nat.dvd_mul_left a.den b.num.natAbs
        exact hcopA.dvd_of_dvd_mul_left h1
      have hdvdBA : b.den ∣ a.den := by
        have h1 : b.den ∣ b.num.natAbs * a.den := by
          rw [← hnatEq]
          exact Nat.dvd_mul_left b.den a.num.natAbs
        exact hcopB.dvd_of_dvd_mul_left h1
      have hdenEq : a.den = b.den := Nat.dvd_antisymm hdvdAB hdvdBA
      rw [hdenEq] at hmul
      have hnumEq : a.num = b.num := Int.eq_of_mul_eq_mul_right hbden hmul
      exact ext hnumEq hdenEq

theorem add_val (a b : CanonRat) :
    (a + b).num * ((a.den * b.den : Nat) : Int) =
      (a.num * (b.den : Int) + b.num * (a.den : Int)) * ((a + b).den : Int) :=
  normalize_val _ _ (Nat.mul_pos a.denPos b.denPos)

theorem mul_val (a b : CanonRat) :
    (a * b).num * ((a.den * b.den : Nat) : Int) =
      (a.num * b.num) * ((a * b).den : Int) :=
  normalize_val _ _ (Nat.mul_pos a.denPos b.denPos)

theorem le_refl (a : CanonRat) : le a a := Int.le_refl _

theorem le_trans {a b c : CanonRat} (hab : le a b) (hbc : le b c) : le a c :=
  WRat.le_trans (a := a.toWRat) (b := b.toWRat) (c := c.toWRat) hab hbc

theorem le_antisymm {a b : CanonRat} (h1 : le a b) (h2 : le b a) : a = b := by
  apply (eq_iff_cross_mul a b).mpr
  unfold le at h1 h2
  omega

theorem lt_irrefl (a : CanonRat) : ¬ lt a a := by
  unfold lt; omega

theorem lt_trans {a b c : CanonRat} (hab : lt a b) (hbc : lt b c) : lt a c := by
  unfold lt at *
  have ha0 : (0 : Int) < (a.den : Int) := by have := a.denPos; omega
  have hb0 : (0 : Int) < (b.den : Int) := by have := b.denPos; omega
  have hc0 : (0 : Int) < (c.den : Int) := by have := c.denPos; omega
  have h1 : a.num * (b.den : Int) * (c.den : Int) < b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_lt_mul_of_pos_right hab hc0
  have h2 : b.num * (c.den : Int) * (a.den : Int) < c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_lt_mul_of_pos_right hbc ha0
  have hmul : (a.num * (c.den : Int)) * (b.den : Int) < (c.num * (a.den : Int)) * (b.den : Int) := by
    have s1 : (a.num * (c.den : Int)) * (b.den : Int) = a.num * (b.den : Int) * (c.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (b.den : Int), ← Int.mul_assoc]
    have s2 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
    have s3 : c.num * (b.den : Int) * (a.den : Int) = (c.num * (a.den : Int)) * (b.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int), ← Int.mul_assoc]
    omega
  exact Int.lt_of_mul_lt_mul_right hmul (by omega)

theorem le_mul_of_ge_one {r x : CanonRat} (hr : le one r) (hx : le zero x) :
    le x (mul r x) := by
  have hval := mul_val r x
  unfold le one at hr
  unfold le zero at hx
  unfold le
  simp only [Int.one_mul, Int.zero_mul, Int.natCast_one, Int.mul_one] at hr hx
  have hdenR : (0 : Int) < (r.den : Int) := by have := r.denPos; omega
  have hdenX : (0 : Int) < (x.den : Int) := by have := x.denPos; omega
  have hdenM : (0 : Int) < ((mul r x).den : Int) := by have := (mul r x).denPos; omega
  have hmulRx : x.num * (r.den : Int) ≤ x.num * r.num := by
    have h1 := Int.mul_le_mul_of_nonneg_left hr hx
    simpa [Int.mul_comm] using h1
  have hstep : x.num * ((mul r x).den : Int) * ((r.den * x.den : Nat) : Int) ≤
      (mul r x).num * (x.den : Int) * ((r.den * x.den : Nat) : Int) := by
    have hL : x.num * ((mul r x).den : Int) * ((r.den * x.den : Nat) : Int) =
        (x.num * (r.den : Int)) * ((x.den : Int) * ((mul r x).den : Int)) := by
      simp only [Int.natCast_mul]
      ac_rfl
    have hR : (mul r x).num * (x.den : Int) * ((r.den * x.den : Nat) : Int) =
        (x.num * r.num) * ((x.den : Int) * ((mul r x).den : Int)) := by
      have hv : (mul r x).num * ((r.den * x.den : Nat) : Int) = r.num * x.num * ((mul r x).den : Int) := hval
      calc (mul r x).num * (x.den : Int) * ((r.den * x.den : Nat) : Int)
          = ((mul r x).num * ((r.den * x.den : Nat) : Int)) * (x.den : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (x.den : Int), ← Int.mul_assoc]
        _ = (r.num * x.num * ((mul r x).den : Int)) * (x.den : Int) := by rw [hv]
        _ = (x.num * r.num) * ((x.den : Int) * ((mul r x).den : Int)) := by
            rw [Int.mul_comm r.num x.num, Int.mul_assoc, Int.mul_comm ((mul r x).den : Int)]
    rw [hL, hR]
    exact Int.mul_le_mul_of_nonneg_right hmulRx (Int.mul_nonneg (by omega) (by omega))
  exact Int.le_of_mul_le_mul_right hstep (by
    have hpos : 0 < r.den * x.den := Nat.mul_pos r.denPos x.denPos
    omega)

/-- Canonical encoding of a `CanonRat` as `(num, den)`. -/
def encode (r : CanonRat) : Int × Nat := (r.num, r.den)

/-- Canonical decoder rejecting zero denominators and non-canonical pairs. -/
def decode (raw : Int × Nat) : Except RatErr CanonRat := mkChecked raw.1 raw.2

/-- Exact round-trip theorem for `CanonRat`. -/
theorem decode_encode (r : CanonRat) : decode (encode r) = .ok r := by
  unfold decode encode mkChecked
  have hnz : ¬ (r.num = 0 ∧ r.den ≠ 1) := fun ⟨h0, h1⟩ => h1 (r.zeroNorm h0)
  simp only [r.denPos, r.coprime, hnz, ↓reduceDIte]

/-- Rejection theorem: zero denominator always yields `RatErr.zeroDen`. -/
theorem decode_rejects_zeroDen (n : Int) : decode (n, 0) = .error .zeroDen := by
  simp [decode, mkChecked]

/-- Rejection theorem: non-canonical zero (`0 / d` with `d > 1`) always yields `RatErr.nonCanonical`. -/
theorem decode_rejects_nonCanonical_zero (d : Nat) (hd : 1 < d) :
    decode (0, d) = .error .nonCanonical := by
  unfold decode mkChecked
  have hpos : 0 < d := by omega
  have hne1 : d ≠ 1 := by omega
  simp [hpos, hne1]

/-- Rejection theorem: non-coprime `(n, d)` with `d > 0` always yields `RatErr.nonCanonical`. -/
theorem decode_rejects_nonCanonical_gcd (n : Int) (d : Nat) (hd : 0 < d)
    (hg : Nat.gcd n.natAbs d ≠ 1) :
    decode (n, d) = .error .nonCanonical := by
  simp [decode, mkChecked, hd, hg]

/-- Rejection theorem: division by `CanonRat.zero` always yields `RatErr.divByZero`. -/
theorem div_zero_err (a : CanonRat) : div a zero = .error .divByZero := by
  simp [div, zero]

/-- Non-zero division correctness: if `div a b = .ok q`, then `mul q b = a`. -/
theorem div_ok_mul_eq {a b q : CanonRat} (h : div a b = .ok q) : mul q b = a := by
  unfold div at h
  by_cases hb : b.num = 0
  · simp [hb] at h
  · simp only [hb, ↓reduceDIte, Except.ok.injEq] at h
    subst h
    let num' := if b.num < 0 then -(a.num * (b.den : Int)) else a.num * (b.den : Int)
    let den' := a.den * b.num.natAbs
    have hden' : 0 < den' := Nat.mul_pos a.denPos (Int.natAbs_pos.mpr hb)
    let q0 := normalize num' den' hden'
    change mul q0 b = a
    apply (eq_iff_cross_mul (mul q0 b) a).mpr
    have hmul := mul_val q0 b
    change (mul q0 b).num * ((q0.den * b.den : Nat) : Int) =
      (q0.num * b.num) * ((mul q0 b).den : Int) at hmul
    have hnorm := normalize_val num' den' hden'
    have hnumSign : num' * b.num = a.num * (b.den : Int) * (b.num.natAbs : Int) := by
      dsimp only [num']
      by_cases hneg : b.num < 0
      · simp only [hneg, ↓reduceIte]
        have habs : (b.num.natAbs : Int) = -b.num := by omega
        rw [habs, Int.neg_mul, Int.mul_neg]
      · simp only [hneg, ↓reduceIte]
        have habs : (b.num.natAbs : Int) = b.num := by omega
        rw [habs]
    have hq0b : q0.num * b.num * (a.den : Int) * (b.num.natAbs : Int) =
        a.num * (b.den : Int) * (q0.den : Int) * (b.num.natAbs : Int) := by
      have h1 : q0.num * ((a.den * b.num.natAbs : Nat) : Int) = num' * (q0.den : Int) := hnorm
      calc q0.num * b.num * (a.den : Int) * (b.num.natAbs : Int)
          = q0.num * ((a.den * b.num.natAbs : Nat) : Int) * b.num := by
            simp only [Int.natCast_mul]; ac_rfl
        _ = num' * (q0.den : Int) * b.num := by rw [h1]
        _ = (num' * b.num) * (q0.den : Int) := by ac_rfl
        _ = (a.num * (b.den : Int) * (b.num.natAbs : Int)) * (q0.den : Int) := by rw [hnumSign]
        _ = a.num * (b.den : Int) * (q0.den : Int) * (b.num.natAbs : Int) := by ac_rfl
    have hbAbsNe0 : (b.num.natAbs : Int) ≠ 0 := by
      have := Int.natAbs_pos.mpr hb; omega
    have hq0b' : q0.num * b.num * (a.den : Int) = a.num * (b.den : Int) * (q0.den : Int) :=
      Int.eq_of_mul_eq_mul_right hbAbsNe0 hq0b
    have hprodNe0 : ((q0.den * b.den : Nat) : Int) ≠ 0 := by
      have := Nat.mul_pos q0.denPos b.denPos; omega
    apply Int.eq_of_mul_eq_mul_right hprodNe0
    calc (mul q0 b).num * (a.den : Int) * ((q0.den * b.den : Nat) : Int)
        = (mul q0 b).num * ((q0.den * b.den : Nat) : Int) * (a.den : Int) := by ac_rfl
      _ = (q0.num * b.num) * ((mul q0 b).den : Int) * (a.den : Int) := by rw [hmul]
      _ = (q0.num * b.num * (a.den : Int)) * ((mul q0 b).den : Int) := by ac_rfl
      _ = (a.num * (b.den : Int) * (q0.den : Int)) * ((mul q0 b).den : Int) := by rw [hq0b']
      _ = a.num * ((mul q0 b).den : Int) * ((q0.den * b.den : Nat) : Int) := by
          simp only [Int.natCast_mul]; ac_rfl

end CanonRat

/-! ============================================================================
    2. Total Checked Machine Arithmetic & Bounds Checks
    ============================================================================ -/

/-- Explicit error domain for total checked integer, bitvector, U64, and I64 arithmetic. -/
inductive ArithErr where
  | divByZero
  | overflow
  | shiftOutOfRange
  | zeroScale
  deriving DecidableEq, BEq, Repr

/-- Explicit error domain for checked sequence indexing, slicing, concatenation, and codecs. -/
inductive SeqErr where
  | outOfBounds
  | invalidRange
  | capacityExceeded
  | belowMinLen
  | trailingBytes
  | malformedEncoding
  | sizeLimitExceeded
  deriving DecidableEq, BEq, Repr

/-- Exact checked integer division rejecting divisor `0`. -/
def intDivChecked (a b : Int) : Except ArithErr Int :=
  if b = 0 then .error .divByZero else .ok (Int.tdiv a b)

/-- Exact checked integer remainder rejecting divisor `0`. -/
def intRemChecked (a b : Int) : Except ArithErr Int :=
  if b = 0 then .error .divByZero else .ok (Int.tmod a b)

/-- Explicit modular `BitVec w` operations and guarded unsigned division/remainder. -/
def bvAdd {w : Nat} (a b : BitVec w) : BitVec w := a + b
def bvSub {w : Nat} (a b : BitVec w) : BitVec w := a - b
def bvMul {w : Nat} (a b : BitVec w) : BitVec w := a * b

def bvShlMask {w : Nat} (hw : 0 < w) (a : BitVec w) (s : Nat) : BitVec w :=
  let _ := hw
  a <<< (s % w)

def bvShrMask {w : Nat} (hw : 0 < w) (a : BitVec w) (s : Nat) : BitVec w :=
  let _ := hw
  a >>> (s % w)

def bvUdivChecked {w : Nat} (a b : BitVec w) : Except ArithErr (BitVec w) :=
  if b == BitVec.ofNat w 0 then .error .divByZero else .ok (a / b)

def bvUremChecked {w : Nat} (a b : BitVec w) : Except ArithErr (BitVec w) :=
  if b == BitVec.ofNat w 0 then .error .divByZero else .ok (a % b)

/-- Strict no-silent-overflow `U64` arithmetic (Contract A §1.2). -/
def u64AddChecked (a b : U64) : Except ArithErr U64 :=
  if a.toNat + b.toNat < 2 ^ 64 then .ok (a + b) else .error .overflow

def u64SubChecked (a b : U64) : Except ArithErr U64 :=
  if b.toNat ≤ a.toNat then .ok (a - b) else .error .overflow

def u64MulChecked (a b : U64) : Except ArithErr U64 :=
  if a.toNat * b.toNat < 2 ^ 64 then .ok (a * b) else .error .overflow

def u64DivChecked (a b : U64) : Except ArithErr U64 :=
  if b == 0#64 then .error .divByZero else .ok (a / b)

def u64RemChecked (a b : U64) : Except ArithErr U64 :=
  if b == 0#64 then .error .divByZero else .ok (a % b)

def u64ShlChecked (a : U64) (s : Nat) : Except ArithErr U64 :=
  if s < 64 then .ok (a <<< s) else .error .shiftOutOfRange

def u64ShrChecked (a : U64) (s : Nat) : Except ArithErr U64 :=
  if s < 64 then .ok (a >>> s) else .error .shiftOutOfRange

/-- Strict no-silent-overflow `I64` arithmetic (Contract A §1.2):
    - Rejects signed overflow on `+`, `-`, `*`, unary `-INT64_MIN`, and `INT64_MIN / -1`.
    - Rejects division and remainder by `0` with `ArithErr.divByZero`.
    - Truncated signed remainder `INT64_MIN % -1` succeeds with `0#64` (non-trapping).
    - Rejects shift count `≥ 64` with `ArithErr.shiftOutOfRange`. -/
def I64_MIN : I64 := 0x8000000000000000#64
def I64_NEG_ONE : I64 := 0xffffffffffffffff#64

def i64AddChecked (a b : I64) : Except ArithErr I64 :=
  match I64.saddChecked a b with
  | some r => .ok r
  | none   => .error .overflow

def i64SubChecked (a b : I64) : Except ArithErr I64 :=
  match I64.ssubChecked a b with
  | some r => .ok r
  | none   => .error .overflow

def i64MulChecked (a b : I64) : Except ArithErr I64 :=
  match I64.smulChecked a b with
  | some r => .ok r
  | none   => .error .overflow

def i64NegChecked (a : I64) : Except ArithErr I64 :=
  if a == I64_MIN then .error .overflow else .ok (-a)

def i64DivChecked (a b : I64) : Except ArithErr I64 :=
  if b == 0#64 then
    .error .divByZero
  else if a == I64_MIN && b == I64_NEG_ONE then
    .error .overflow
  else
    .ok (I64.sdiv a b)

def i64RemChecked (a b : I64) : Except ArithErr I64 :=
  if b == 0#64 then
    .error .divByZero
  else
    .ok (I64.srem a b)

def i64ShlChecked (a : I64) (s : Nat) : Except ArithErr I64 :=
  if s < 64 then .ok (a <<< s) else .error .shiftOutOfRange

def i64SarChecked (a : I64) (s : Nat) : Except ArithErr I64 :=
  if s < 64 then .ok (BitVec.sshiftRight a s) else .error .shiftOutOfRange

theorem i64DivChecked_divByZero (a : I64) :
    i64DivChecked a 0#64 = .error .divByZero := by
  simp [i64DivChecked]

theorem i64DivChecked_minDivNegOne :
    i64DivChecked I64_MIN I64_NEG_ONE = .error .overflow := rfl

theorem i64RemChecked_minRemNegOne :
    i64RemChecked I64_MIN I64_NEG_ONE = .ok 0#64 := rfl

theorem i64RemChecked_divByZero (a : I64) :
    i64RemChecked a 0#64 = .error .divByZero := by
  simp [i64RemChecked]

theorem u64ShlChecked_oob (a : U64) (s : Nat) (hs : 64 ≤ s) :
    u64ShlChecked a s = .error .shiftOutOfRange := by
  unfold u64ShlChecked
  have h : ¬ (s < 64) := by omega
  simp [h]

/-- Checked total list indexing rejecting `idx ≥ xs.length` with `SeqErr.outOfBounds`. -/
def listGetChecked {T : Type} (xs : List T) (idx : Nat) : Except SeqErr T :=
  match xs[idx]? with
  | some v => .ok v
  | none   => .error .outOfBounds

/-- Checked total list slicing rejecting `lo > hi` (`invalidRange`) and `hi > xs.length`
    (`outOfBounds`). -/
def listSliceChecked {T : Type} (xs : List T) (lo hi : Nat) : Except SeqErr (List T) :=
  if lo > hi then
    .error .invalidRange
  else if hi > xs.length then
    .error .outOfBounds
  else
    .ok ((xs.drop lo).take (hi - lo))

theorem listSliceChecked_length {T : Type} {xs res : List T} {lo hi : Nat}
    (h : listSliceChecked xs lo hi = .ok res) :
    lo ≤ hi ∧ hi ≤ xs.length ∧ res.length = hi - lo := by
  unfold listSliceChecked at h
  by_cases h1 : lo > hi
  · simp [h1] at h
  · simp only [h1, ↓reduceIte] at h
    by_cases h2 : hi > xs.length
    · simp [h2] at h
    · simp only [h2, ↓reduceIte, Except.ok.injEq] at h
      subst h
      refine ⟨by omega, by omega, ?_⟩
      simp only [List.length_take, List.length_drop]
      omega

/-! ============================================================================
    3. Strict Total Orders & Canonical Wire Codecs (`WireCodec`)
    ============================================================================ -/

/-- Strict total order law (`Prop`-level) on admissible map/objective keys. -/
structure StrictTotalOrder (K : Type) (lt : K → K → Prop) : Prop where
  irrefl     : ∀ k, ¬ lt k k
  trans      : ∀ a b c, lt a b → lt b c → lt a c
  trichotomy : ∀ a b, lt a b ∨ a = b ∨ lt b a

/-- Computable strict total order bundling a boolean comparator with its proved laws. -/
structure DecStrictOrder (K : Type) where
  lt         : K → K → Bool
  irrefl     : ∀ k, lt k k = false
  trans      : ∀ a b c, lt a b = true → lt b c = true → lt a c = true
  trichotomy : ∀ a b, lt a b = true ∨ a = b ∨ lt b a = true

namespace DecStrictOrder

theorem toStrictTotalOrder {K : Type} (ord : DecStrictOrder K) :
    StrictTotalOrder K (fun a b => ord.lt a b = true) where
  irrefl     := fun k h => by rw [ord.irrefl k] at h; cases h
  trans      := ord.trans
  trichotomy := ord.trichotomy

theorem asymm {K : Type} (ord : DecStrictOrder K) {a b : K}
    (h : ord.lt a b = true) : ord.lt b a = false := by
  cases hba : ord.lt b a with
  | false => rfl
  | true =>
    have hself := ord.trans a b a h hba
    rw [ord.irrefl a] at hself
    cases hself

theorem ne_of_lt {K : Type} (ord : DecStrictOrder K) {a b : K}
    (h : ord.lt a b = true) : a ≠ b := by
  intro heq
  subst heq
  rw [ord.irrefl a] at h
  cases h

theorem eq_of_not_lt {K : Type} (ord : DecStrictOrder K) {a b : K}
    (h1 : ord.lt a b = false) (h2 : ord.lt b a = false) : a = b := by
  rcases ord.trichotomy a b with h | h | h
  · rw [h] at h1; cases h1
  · exact h
  · rw [h] at h2; cases h2

end DecStrictOrder

/-- Standard strict total order on `Nat`. -/
def natOrder : DecStrictOrder Nat where
  lt         := fun a b => decide (a < b)
  irrefl     := fun k => by simp
  trans      := fun a b c h1 h2 => by simp at h1 h2 ⊢; omega
  trichotomy := fun a b => by
    by_cases h1 : a < b
    · left; simp [h1]
    · by_cases h2 : a = b
      · right; left; exact h2
      · right; right; simp; omega

/-- Standard strict total order on `Int`. -/
def intOrder : DecStrictOrder Int where
  lt         := fun a b => decide (a < b)
  irrefl     := fun k => by simp
  trans      := fun a b c h1 h2 => by simp at h1 h2 ⊢; omega
  trichotomy := fun a b => by
    by_cases h1 : a < b
    · left; simp [h1]
    · by_cases h2 : a = b
      · right; left; exact h2
      · right; right; simp; omega

/-- Standard strict total order on `U64`. -/
def u64Order : DecStrictOrder U64 where
  lt         := fun a b => decide (a.toNat < b.toNat)
  irrefl     := fun k => by simp
  trans      := fun a b c h1 h2 => by simp at h1 h2 ⊢; omega
  trichotomy := fun a b => by
    by_cases h1 : a.toNat < b.toNat
    · left; simp [h1]
    · by_cases h2 : a.toNat = b.toNat
      · right; left; exact BitVec.eq_of_toNat_eq h2
      · right; right; simp; omega

/-- Standard strict total order on `Fin n`. -/
def finOrder (n : Nat) : DecStrictOrder (Fin n) where
  lt         := fun a b => decide (a.val < b.val)
  irrefl     := fun k => by simp
  trans      := fun a b c h1 h2 => by simp at h1 h2 ⊢; omega
  trichotomy := fun a b => by
    by_cases h1 : a.val < b.val
    · left; simp [h1]
    · by_cases h2 : a.val = b.val
      · right; left; exact Fin.ext h2
      · right; right; simp; omega

/-- Strict total order on `CanonRat`. -/
def canonRatOrder : DecStrictOrder CanonRat where
  lt         := CanonRat.blt
  irrefl     := fun k => by
    unfold CanonRat.blt CanonRat.lt
    simp
  trans      := fun a b c h1 h2 => by
    unfold CanonRat.blt at h1 h2 ⊢
    rw [decide_eq_true_eq] at h1 h2 ⊢
    exact CanonRat.lt_trans h1 h2
  trichotomy := fun a b => by
    by_cases h1 : CanonRat.lt a b
    · left; unfold CanonRat.blt; simp [h1]
    · by_cases h2 : CanonRat.lt b a
      · right; right; unfold CanonRat.blt; simp [h2]
      · right; left
        apply (CanonRat.eq_iff_cross_mul a b).mpr
        unfold CanonRat.lt at h1 h2
        omega

/-- Lexicographic product order on `A × B`. -/
def lexPairOrder {A B : Type} (ordA : DecStrictOrder A) (ordB : DecStrictOrder B) :
    DecStrictOrder (A × B) where
  lt := fun x y => ordA.lt x.1 y.1 || (!ordA.lt y.1 x.1 && ordB.lt x.2 y.2)
  irrefl := fun x => by simp [ordA.irrefl, ordB.irrefl]
  trans := fun x y z hxy hyz => by
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hxy hyz ⊢
    rcases hxy with h1 | ⟨h1n, h2⟩
    · rcases hyz with h3 | ⟨h3n, _⟩
      · left; exact ordA.trans x.1 y.1 z.1 h1 h3
      · cases hcmp : ordA.lt y.1 z.1 with
        | true => left; exact ordA.trans x.1 y.1 z.1 h1 hcmp
        | false =>
          have heq : y.1 = z.1 := ordA.eq_of_not_lt hcmp h3n
          rw [← heq]; left; exact h1
    · rcases hyz with h3 | ⟨h3n, h4⟩
      · cases hcmp : ordA.lt x.1 y.1 with
        | true => left; exact ordA.trans x.1 y.1 z.1 hcmp h3
        | false =>
          have heq : x.1 = y.1 := ordA.eq_of_not_lt hcmp h1n
          rw [heq]; left; exact h3
      · cases hcmp1 : ordA.lt x.1 y.1 with
        | true =>
          cases hcmp2 : ordA.lt y.1 z.1 with
          | true => left; exact ordA.trans x.1 y.1 z.1 hcmp1 hcmp2
          | false =>
            have heq : y.1 = z.1 := ordA.eq_of_not_lt hcmp2 h3n
            rw [← heq]; left; exact hcmp1
        | false =>
          have heq1 : x.1 = y.1 := ordA.eq_of_not_lt hcmp1 h1n
          cases hcmp2 : ordA.lt y.1 z.1 with
          | true => rw [heq1]; left; exact hcmp2
          | false =>
            have heq2 : y.1 = z.1 := ordA.eq_of_not_lt hcmp2 h3n
            rw [heq1, heq2]
            right
            exact ⟨ordA.irrefl z.1, ordB.trans x.2 y.2 z.2 h2 h4⟩
  trichotomy := fun x y => by
    rcases ordA.trichotomy x.1 y.1 with h1 | h1 | h1
    · left; simp [h1]
    · rcases ordB.trichotomy x.2 y.2 with h2 | h2 | h2
      · left; simp [h1, ordA.irrefl, h2]
      · right; left; exact Prod.ext h1 h2
      · right; right; simp [h1, ordA.irrefl, h2]
    · right; right; simp [h1]

/-- Lexicographic order on `List A`. -/
def lexListLt {A : Type} (lt : A → A → Bool) : List A → List A → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys =>
    if lt x y then true
    else if lt y x then false
    else lexListLt lt xs ys

private theorem lexListLt_irrefl {A : Type} (ord : DecStrictOrder A) :
    ∀ xs : List A, lexListLt ord.lt xs xs = false
  | [] => rfl
  | x :: xs => by simp [lexListLt, ord.irrefl, lexListLt_irrefl ord xs]

private theorem lexListLt_trans {A : Type} (ord : DecStrictOrder A) :
    ∀ (xs ys zs : List A),
      lexListLt ord.lt xs ys = true → lexListLt ord.lt ys zs = true → lexListLt ord.lt xs zs = true
  | [], [], _, h1, _ => by simp [lexListLt] at h1
  | [], _ :: _, [], _, h2 => by simp [lexListLt] at h2
  | [], _ :: _, _ :: _, _, _ => rfl
  | _ :: _, [], _, h1, _ => by simp [lexListLt] at h1
  | _ :: _, _ :: _, [], _, h2 => by simp [lexListLt] at h2
  | x :: xs, y :: ys, z :: zs, h1, h2 => by
    unfold lexListLt at h1 h2 ⊢
    cases hxy : ord.lt x y with
    | true =>
      cases hyz : ord.lt y z with
      | true =>
        have hxz := ord.trans x y z hxy hyz
        simp [hxz]
      | false =>
        simp only [hyz, Bool.false_eq_true, ↓reduceIte] at h2
        cases hzy : ord.lt z y with
        | true => simp [hzy] at h2
        | false =>
          have heq : y = z := ord.eq_of_not_lt hyz hzy
          subst heq
          simp [hxy]
    | false =>
      simp only [hxy, Bool.false_eq_true, ↓reduceIte] at h1
      cases hyx : ord.lt y x with
      | true => simp [hyx] at h1
      | false =>
        have heq1 : x = y := ord.eq_of_not_lt hxy hyx
        subst heq1
        simp only [hyx, Bool.false_eq_true, ↓reduceIte] at h1
        cases hyz : ord.lt x z with
        | true => simp
        | false =>
          simp only [hyz, Bool.false_eq_true, ↓reduceIte] at h2 ⊢
          cases hzy : ord.lt z x with
          | true => simp [hzy] at h2
          | false =>
            simp only [hzy, Bool.false_eq_true, ↓reduceIte] at h2 ⊢
            exact lexListLt_trans ord xs ys zs h1 h2

private theorem lexListLt_trichotomy {A : Type} (ord : DecStrictOrder A) :
    ∀ (xs ys : List A),
      lexListLt ord.lt xs ys = true ∨ xs = ys ∨ lexListLt ord.lt ys xs = true
  | [], [] => Or.inr (Or.inl rfl)
  | [], _ :: _ => Or.inl rfl
  | _ :: _, [] => Or.inr (Or.inr rfl)
  | x :: xs, y :: ys => by
    rcases ord.trichotomy x y with h | h | h
    · left; simp [lexListLt, h]
    · subst h
      rcases lexListLt_trichotomy ord xs ys with ht | ht | ht
      · left; simp [lexListLt, ord.irrefl, ht]
      · right; left; exact congrArg (x :: ·) ht
      · right; right; simp [lexListLt, ord.irrefl, ht]
    · right; right; simp [lexListLt, h]

/-- Computable strict total lexicographic order on `List A`. -/
def lexListOrder {A : Type} (ord : DecStrictOrder A) : DecStrictOrder (List A) where
  lt         := lexListLt ord.lt
  irrefl     := lexListLt_irrefl ord
  trans      := lexListLt_trans ord
  trichotomy := lexListLt_trichotomy ord

/-- Prefix-free canonical byte wire codec for type `A` with proved round-trip and
    per-element encoded byte upper bound `maxBytes`. -/
structure WireCodec (A : Type) where
  encode       : A → List UInt8
  decodePrefix : List UInt8 → Option (A × List UInt8)
  maxBytes     : Nat
  sizeBound    : ∀ a, (encode a).length ≤ maxBytes
  roundTrip    : ∀ a rest, decodePrefix (encode a ++ rest) = some (a, rest)

/-- Encode a 32-bit unsigned length/value in 4 little-endian bytes. -/
def encodeU32LE (n : Nat) : List UInt8 :=
  [ UInt8.ofNat (n % 256)
  , UInt8.ofNat ((n / 256) % 256)
  , UInt8.ofNat ((n / 65536) % 256)
  , UInt8.ofNat ((n / 16777216) % 256) ]

/-- Decode a 4-byte little-endian `u32` prefix. -/
def decodeU32LEPrefix : List UInt8 → Option (Nat × List UInt8)
  | b0 :: b1 :: b2 :: b3 :: rest =>
    some (b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)), rest)
  | _ => none

theorem decodeU32LEPrefix_encode (n : Nat) (hn : n < 2 ^ 32) (rest : List UInt8) :
    decodeU32LEPrefix (encodeU32LE n ++ rest) = some (n, rest) := by
  unfold encodeU32LE decodeU32LEPrefix
  simp only [List.cons_append, List.nil_append, Option.some.injEq, Prod.mk.injEq,
             UInt8.toNat_ofNat', and_true]
  omega

@[simp]
theorem encodeU32LE_length (n : Nat) : (encodeU32LE n).length = 4 := rfl

/-- Canonical 1-byte codec for `UInt8`. -/
def u8WireCodec : WireCodec UInt8 where
  encode       := fun b => [b]
  decodePrefix := fun bs => match bs with | b :: rest => some (b, rest) | [] => none
  maxBytes     := 1
  sizeBound    := fun _ => Nat.le_refl 1
  roundTrip    := fun _ _ => rfl

/-- Canonical 4-byte little-endian codec for `BitVec 32`. -/
def u32WireCodec : WireCodec (BitVec 32) where
  encode       := fun w => encodeU32LE w.toNat
  decodePrefix := fun bs =>
    match decodeU32LEPrefix bs with
    | some (n, rest) => some (BitVec.ofNat 32 n, rest)
    | none           => none
  maxBytes     := 4
  sizeBound    := fun _ => Nat.le_refl 4
  roundTrip    := fun w rest => by
    rw [decodeU32LEPrefix_encode w.toNat w.isLt rest]
    simp

/-- Canonical 8-byte little-endian codec for `U64` (reusing `DataAndStreams.unpackWordLE` /
    `packWordLE`). -/
def u64WireCodec : WireCodec U64 where
  encode       := unpackWordLE
  decodePrefix := fun bs =>
    match bs with
    | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
      some (packWordLE [b0, b1, b2, b3, b4, b5, b6, b7], rest)
    | _ => none
  maxBytes     := 8
  sizeBound    := fun w => by simp [unpackWordLE_length]
  roundTrip    := fun w rest => by
    have hpack := packWordLE_unpackWordLE w
    unfold unpackWordLE at hpack ⊢
    simp only [List.cons_append, List.nil_append, Option.some.injEq, Prod.mk.injEq, and_true]
    exact hpack

/-! ============================================================================
    4. Canonical `BoundedMap K V ord maxCap` (Explicit Capacity — NO 4-Slot Cap)
    ============================================================================ -/

/-- Explicit error domain for `BoundedMap` mutations and canonical interchange decoding. -/
inductive MapErr where
  | full
  | duplicateKey
  | unsortedKeys
  | overCapacity
  | trailingBytes
  | malformedEncoding
  | sizeLimitExceeded
  deriving DecidableEq, BEq, Repr

/-- Strictly ascending key order invariant on association lists. -/
def StrictlySorted {K V : Type} (lt : K → K → Bool) : List (K × V) → Prop
  | [] => True
  | [_] => True
  | (k1, _) :: (k2, v2) :: rest => lt k1 k2 = true ∧ StrictlySorted lt ((k2, v2) :: rest)

/-- Computable checker for `StrictlySorted`. -/
def strictlySortedBool {K V : Type} (lt : K → K → Bool) : List (K × V) → Bool
  | [] => true
  | [_] => true
  | (k1, _) :: (k2, v2) :: rest => lt k1 k2 && strictlySortedBool lt ((k2, v2) :: rest)

theorem strictlySortedBool_iff {K V : Type} (lt : K → K → Bool) :
    ∀ xs : List (K × V), strictlySortedBool lt xs = true ↔ StrictlySorted lt xs
  | [] => by simp [strictlySortedBool, StrictlySorted]
  | [_] => by simp [strictlySortedBool, StrictlySorted]
  | (k1, v1) :: (k2, v2) :: rest => by
    simp only [strictlySortedBool, StrictlySorted, Bool.and_eq_true]
    exact and_congr_right fun _ => strictlySortedBool_iff lt ((k2, v2) :: rest)

/-- Every key in a strictly sorted tail is strictly greater than the head key. -/
theorem strictlySorted_head_lt_mem {K V : Type} (ord : DecStrictOrder K) :
    ∀ {k : K} {v : V} {rest : List (K × V)},
      StrictlySorted ord.lt ((k, v) :: rest) →
      ∀ p ∈ rest, ord.lt k p.1 = true
  | _, _, [], _, _, hmem => by cases hmem
  | k, _, (k2, v2) :: rest, ⟨h12, htail⟩, p, hmem => by
    rcases List.mem_cons.mp hmem with rfl | hrest
    · exact h12
    · exact ord.trans k k2 p.1 h12 (strictlySorted_head_lt_mem ord htail p hrest)

/-- Strictly sorted entries always have duplicate-free keys (`Nodup`). -/
theorem strictlySorted_nodup_keys {K V : Type} (ord : DecStrictOrder K) :
    ∀ {xs : List (K × V)}, StrictlySorted ord.lt xs → (xs.map Prod.fst).Nodup
  | [], _ => List.nodup_nil
  | [_], _ => by simp
  | (k1, v1) :: (k2, v2) :: rest, h => by
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, strictlySorted_nodup_keys ord h.2⟩
    intro hmem
    obtain ⟨p, hpMem, hpEq⟩ := List.mem_map.mp hmem
    have hlt := strictlySorted_head_lt_mem ord h p hpMem
    rw [hpEq, ord.irrefl] at hlt
    cases hlt

/-- Canonical bounded partial map `BoundedMap K V ord maxCap` with explicit per-type capacity
    `maxCap : Nat` (no global 4-slot cap; supports 256-entry maps and larger). -/
structure BoundedMap (K V : Type) (ord : DecStrictOrder K) (maxCap : Nat) where
  entries : List (K × V)
  sorted  : StrictlySorted ord.lt entries
  capOk   : entries.length ≤ maxCap

namespace BoundedMap

/-- Empty bounded map for any explicit `maxCap`. -/
def empty {K V : Type} {ord : DecStrictOrder K} {maxCap : Nat} : BoundedMap K V ord maxCap where
  entries := []
  sorted  := trivial
  capOk   := Nat.zero_le maxCap

/-- Current number of occupied entries. -/
def size {K V : Type} {ord : DecStrictOrder K} {maxCap : Nat}
    (m : BoundedMap K V ord maxCap) : Nat :=
  m.entries.length

/-- Ordered key list (guaranteed `Nodup`). -/
def keys {K V : Type} {ord : DecStrictOrder K} {maxCap : Nat}
    (m : BoundedMap K V ord maxCap) : List K :=
  m.entries.map Prod.fst

/-- Ordered value list corresponding to `keys`. -/
def values {K V : Type} {ord : DecStrictOrder K} {maxCap : Nat}
    (m : BoundedMap K V ord maxCap) : List V :=
  m.entries.map Prod.snd

theorem keys_nodup {K V : Type} {ord : DecStrictOrder K} {maxCap : Nat}
    (m : BoundedMap K V ord maxCap) : m.keys.Nodup :=
  strictlySorted_nodup_keys ord m.sorted

/-- Helper lookup over a sorted entry list. -/
def lookupEntries {K V : Type} (ord : DecStrictOrder K) (k : K) : List (K × V) → Option V
  | [] => none
  | (k1, v1) :: rest =>
    if ord.lt k k1 then none
    else if ord.lt k1 k then lookupEntries ord k rest
    else some v1

/-- Total map lookup. -/
def lookup {K V : Type} {ord : DecStrictOrder K} {maxCap : Nat}
    (m : BoundedMap K V ord maxCap) (k : K) : Option V :=
  lookupEntries ord k m.entries

theorem lookupEntries_some_iff_mem {K V : Type} (ord : DecStrictOrder K) (k : K) (v : V) :
    ∀ {xs : List (K × V)}, StrictlySorted ord.lt xs →
      (lookupEntries ord k xs = some v ↔ (k, v) ∈ xs)
  | [], _ => by simp [lookupEntries]
  | (k1, v1) :: rest, hsort => by
    unfold lookupEntries
    cases hkk1 : ord.lt k k1 with
    | true =>
      simp only [↓reduceIte, reduceCtorEq, false_iff]
      intro hmem
      rcases List.mem_cons.mp hmem with heq | hrest
      · have hkEq : k = k1 := (Prod.mk.inj heq).1
        exact ord.ne_of_lt hkk1 hkEq
      · have hlt := strictlySorted_head_lt_mem ord hsort (k, v) hrest
        have hself := ord.trans k k1 k hkk1 hlt
        rw [ord.irrefl] at hself
        cases hself
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hk1k : ord.lt k1 k with
      | true =>
        simp only [↓reduceIte]
        have htail : StrictlySorted ord.lt rest := by
          cases rest with
          | nil => trivial
          | cons _ _ => exact hsort.2
        rw [lookupEntries_some_iff_mem ord k v htail]
        constructor
        · exact List.Mem.tail _
        · intro hmem
          rcases List.mem_cons.mp hmem with heq | hrest
          · have hkEq : k = k1 := (Prod.mk.inj heq).1
            exact absurd hkEq.symm (ord.ne_of_lt hk1k)
          · exact hrest
      | false =>
        have hkEq : k = k1 := ord.eq_of_not_lt hkk1 hk1k
        subst hkEq
        simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
        constructor
        · intro hv; subst hv; exact List.Mem.head _
        · intro hmem
          rcases List.mem_cons.mp hmem with heq | hrest
          · exact (Prod.mk.inj heq).2.symm
          · have hlt := strictlySorted_head_lt_mem ord hsort (k, v) hrest
            rw [ord.irrefl] at hlt
            cases hlt

/-- Exact lookup specification: `m.lookup k = some v ↔ (k, v) ∈ m.entries`. -/
theorem lookup_some_iff_mem {K V : Type} {ord : DecStrictOrder K} {maxCap : Nat}
    (m : BoundedMap K V ord maxCap) (k : K) (v : V) :
    m.lookup k = some v ↔ (k, v) ∈ m.entries :=
  lookupEntries_some_iff_mem ord k v m.sorted

/-- Sorted insertion returning `(updatedEntries, replacedExisting)`. -/
def insertEntries {K V : Type} (ord : DecStrictOrder K) (k : K) (v : V) :
    List (K × V) → List (K × V) × Bool
  | [] => ([(k, v)], false)
  | (k1, v1) :: rest =>
    if ord.lt k k1 then ((k, v) :: (k1, v1) :: rest, false)
    else if ord.lt k1 k then
      let res := insertEntries ord k v rest
      ((k1, v1) :: res.1, res.2)
    else
      ((k, v) :: rest, true)

private theorem insertEntries_head_gt {K V : Type} (ord : DecStrictOrder K) (k : K) (v : V)
    (k0 : K) (xs : List (K × V))
    (hk0k : ord.lt k0 k = true)
    (hxs : ∀ p ∈ xs, ord.lt k0 p.1 = true) :
    ∀ p ∈ (insertEntries ord k v xs).1, ord.lt k0 p.1 = true := by
  induction xs with
  | nil =>
    intro p hp
    simp only [insertEntries, List.mem_singleton] at hp
    subst hp; exact hk0k
  | cons hd tl ih =>
    rcases hd with ⟨k1, v1⟩
    unfold insertEntries
    by_cases h1 : ord.lt k k1 = true
    · simp only [h1, ↓reduceIte]
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hrest
      · exact hk0k
      · exact hxs p hrest
    · have h1f : ord.lt k k1 = false := Bool.eq_false_iff.mpr h1
      simp only [h1f, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : ord.lt k1 k = true
      · simp only [h2, ↓reduceIte]
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hrest
        · exact hxs (k1, v1) (List.Mem.head _)
        · exact ih (fun q hq => hxs q (List.Mem.tail _ hq)) p hrest
      · have h2f : ord.lt k1 k = false := Bool.eq_false_iff.mpr h2
        simp only [h2f, Bool.false_eq_true, ↓reduceIte]
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hrest
        · exact hk0k
        · exact hxs p (List.Mem.tail _ hrest)

private theorem insertEntries_sorted {K V : Type} (ord : DecStrictOrder K) (k : K) (v : V) :
    ∀ {xs : List (K × V)}, StrictlySorted ord.lt xs →
      StrictlySorted ord.lt (insertEntries ord k v xs).1
  | [], _ => trivial
  | (k1, v1) :: rest, hsort => by
    unfold insertEntries
    cases hkk1 : ord.lt k k1 with
    | true =>
      simp only [↓reduceIte]
      exact ⟨hkk1, hsort⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hk1k : ord.lt k1 k with
      | true =>
        simp only [↓reduceIte]
        have htail : StrictlySorted ord.lt rest := by
          cases rest with
          | nil => trivial
          | cons _ _ => exact hsort.2
        have hih := insertEntries_sorted ord k v htail
        have hgt := insertEntries_head_gt ord k v k1 rest hk1k
          (strictlySorted_head_lt_mem ord hsort)
        cases hres : (insertEntries ord k v rest).1 with
        | nil => trivial
        | cons hd tl =>
          rcases hd with ⟨k2, v2⟩
          rw [hres] at hih hgt
          exact ⟨hgt (k2, v2) (List.Mem.head _), hih⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hkEq : k = k1 := ord.eq_of_not_lt hkk1 hk1k
        subst hkEq
        cases rest with
        | nil => trivial
        | cons _ _ => exact hsort

private theorem insertEntries_length {K V : Type} (ord : DecStrictOrder K) (k : K) (v : V) :
    ∀ (xs : List (K × V)),
      let res := insertEntries ord k v xs
      (res.2 = true → res.1.length = xs.length) ∧
      (res.2 = false → res.1.length = xs.length + 1)
  | [] => by simp [insertEntries]
  | (k1, v1) :: rest => by
    unfold insertEntries
    cases hkk1 : ord.lt k k1 with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hk1k : ord.lt k1 k with
      | true =>
        simp only [↓reduceIte, List.length_cons]
        have ih := insertEntries_length ord k v rest
        exact ⟨fun h => congrArg Nat.succ (ih.1 h), fun h => congrArg Nat.succ (ih.2 h)⟩
      | false => simp

private theorem insertEntries_replaced_iff {K V : Type} (ord : DecStrictOrder K) (k : K) (v : V) :
    ∀ (xs : List (K × V)), (insertEntries ord k v xs).2 = true ↔ (lookupEntries ord k xs).isSome = true
  | [] => by simp [insertEntries, lookupEntries]
  | (k1, v1) :: rest => by
    unfold insertEntries lookupEntries
    cases hkk1 : ord.lt k k1 with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hk1k : ord.lt k1 k with
      | true =>
        simp only [↓reduceIte]
        exact insertEntries_replaced_iff ord k v rest
      | false => simp

private theorem insertEntries_lookup_self {K V : Type} (ord : DecStrictOrder K) (k : K) (v : V) :
    ∀ (xs : List (K × V)), lookupEntries ord k (insertEntries ord k v xs).1 = some v
  | [] => by simp [insertEntries, lookupEntries, ord.irrefl]
  | (k1, v1) :: rest => by
    unfold insertEntries
    cases hkk1 : ord.lt k k1 with
    | true => simp [lookupEntries, ord.irrefl]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hk1k : ord.lt k1 k with
      | true =>
        simp only [↓reduceIte, lookupEntries, hkk1, Bool.false_eq_true, hk1k]
        exact insertEntries_lookup_self ord k v rest
      | false =>
        simp [lookupEntries, ord.irrefl]

private theorem insertEntries_lookup_other {K V : Type} (ord : DecStrictOrder K)
    (k k' : K) (v : V) (hne : k' ≠ k) :
    ∀ (xs : List (K × V)),
      lookupEntries ord k' (insertEntries ord k v xs).1 = lookupEntries ord k' xs
  | [] => by
    unfold insertEntries lookupEntries
    rcases ord.trichotomy k' k with h | h | h
    · simp [h]
    · exact absurd h hne
    · simp [ord.asymm h, h, lookupEntries]
  | (k1, v1) :: rest => by
    unfold insertEntries
    cases hkk1 : ord.lt k k1 with
    | true =>
      simp only [↓reduceIte, lookupEntries]
      rcases ord.trichotomy k' k with hlt | heq | hgt
      · have hlt1 := ord.trans k' k k1 hlt hkk1
        simp [hlt, hlt1]
      · exact absurd heq hne
      · simp [ord.asymm hgt, hgt]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hk1k : ord.lt k1 k with
      | true =>
        simp only [↓reduceIte, lookupEntries]
        cases hk'k1 : ord.lt k' k1 with
        | true => simp
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases hk1k' : ord.lt k1 k' with
          | true =>
            simp only [↓reduceIte]
            exact insertEntries_lookup_other ord k k' v hne rest
          | false => simp
      | false =>
        have hkEq : k = k1 := ord.eq_of_not_lt hkk1 hk1k
        subst hkEq
        simp only [Bool.false_eq_true, ↓reduceIte, lookupEntries]
        rcases ord.trichotomy k' k with h1 | heq | h2
        · simp [h1]
        · exact absurd heq hne
        · simp [ord.asymm h2, h2]

/-- Total bounded map insertion:
    - Overwrites an existing key in place (even when `m.size = maxCap`).
    - Inserts a new key when `m.size < maxCap`.
    - Rejects a new key when `m.size = maxCap` with `MapErr.full`. -/
def insert {K V : Type} {ord : DecStrictOrder K} {maxCap : Nat}
    (m : BoundedMap K V ord maxCap) (k : K) (v : V) :
    Except MapErr (BoundedMap K V ord maxCap) :=
  if hrep : (insertEntries ord k v m.entries).2 = true then
    .ok
      { entries := (insertEntries ord k v m.entries).1
        sorted  := insertEntries_sorted ord k v m.sorted
        capOk   := by
          have hlen := (insertEntries_length ord k v m.entries).1 hrep
          have hcap := m.capOk
          omega }
  else if hlt : m.entries.length < maxCap then
    .ok
      { entries := (insertEntries ord k v m.entries).1
        sorted  := insertEntries_sorted ord k v m.sorted
        capOk   := by
          have hrf : (insertEntries ord k v m.entries).2 = false := Bool.eq_false_iff.mpr hrep
          have hlen := (insertEntries_length ord k v m.entries).2 hrf
          omega }
  else
    .error .full

/-- Full-map rejection theorem: inserting a fresh key at `m.size = maxCap` returns `MapErr.full`. -/
theorem insert_full_rejects {K V : Type} {ord : DecStrictOrder K} {maxCap : Nat}
    (m : BoundedMap K V ord maxCap) (k : K) (v : V)
    (hfull : m.size = maxCap) (hfresh : m.lookup k = none) :
    m.insert k v = .error .full := by
  unfold insert
  have hrep : ¬ (insertEntries ord k v m.entries).2 = true := by
    rw [insertEntries_replaced_iff]
    unfold lookup at hfresh
    rw [hfresh]
    simp
  have hnotlt : ¬ (m.entries.length < maxCap) := by
    unfold size at hfull; omega
  simp [hrep, hnotlt]

/-- Overwrite-at-capacity theorem: updating an existing key succeeds even at `m.size = maxCap`,
    preserving `size` and updating `lookup k`. -/
theorem insert_overwrite_at_cap {K V : Type} {ord : DecStrictOrder K} {maxCap : Nat}
    (m : BoundedMap K V ord maxCap) (k : K) (v0 v : V)
    (hex : m.lookup k = some v0) :
    ∃ m', m.insert k v = .ok m' ∧ m'.size = m.size ∧ m'.lookup k = some v := by
  have hrep : (insertEntries ord k v m.entries).2 = true := by
    rw [insertEntries_replaced_iff]
    unfold lookup at hex
    rw [hex]; rfl
  unfold insert
  simp only [hrep, ↓reduceDIte]
  refine ⟨_, rfl, ?_, insertEntries_lookup_self ord k v m.entries⟩
  exact (insertEntries_length ord k v m.entries).1 hrep

theorem insert_lookup_self {K V : Type} {ord : DecStrictOrder K} {maxCap : Nat}
    {m m' : BoundedMap K V ord maxCap} {k : K} {v : V}
    (h : m.insert k v = .ok m') : m'.lookup k = some v := by
  unfold insert at h
  by_cases hrep : (insertEntries ord k v m.entries).2 = true
  · simp only [hrep, ↓reduceDIte, Except.ok.injEq] at h
    subst h
    exact insertEntries_lookup_self ord k v m.entries
  · have hrf : (insertEntries ord k v m.entries).2 = false := Bool.eq_false_iff.mpr hrep
    simp only [hrf, Bool.false_eq_true, ↓reduceDIte] at h
    by_cases hlt : m.entries.length < maxCap
    · simp only [hlt, ↓reduceDIte, Except.ok.injEq] at h
      subst h
      exact insertEntries_lookup_self ord k v m.entries
    · simp [hlt] at h

theorem insert_lookup_other {K V : Type} {ord : DecStrictOrder K} {maxCap : Nat}
    {m m' : BoundedMap K V ord maxCap} {k k' : K} {v : V}
    (h : m.insert k v = .ok m') (hne : k' ≠ k) :
    m'.lookup k' = m.lookup k' := by
  unfold insert at h
  by_cases hrep : (insertEntries ord k v m.entries).2 = true
  · simp only [hrep, ↓reduceDIte, Except.ok.injEq] at h
    subst h
    exact insertEntries_lookup_other ord k k' v hne m.entries
  · have hrf : (insertEntries ord k v m.entries).2 = false := Bool.eq_false_iff.mpr hrep
    simp only [hrf, Bool.false_eq_true, ↓reduceDIte] at h
    by_cases hlt : m.entries.length < maxCap
    · simp only [hlt, ↓reduceDIte, Except.ok.injEq] at h
      subst h
      exact insertEntries_lookup_other ord k k' v hne m.entries
    · simp [hlt] at h

/-- Sorted removal of key `k`. -/
def removeEntries {K V : Type} (ord : DecStrictOrder K) (k : K) : List (K × V) → List (K × V)
  | [] => []
  | (k1, v1) :: rest =>
    if ord.lt k k1 then (k1, v1) :: rest
    else if ord.lt k1 k then (k1, v1) :: removeEntries ord k rest
    else rest

private theorem removeEntries_mem {K V : Type} (ord : DecStrictOrder K) (k : K) :
    ∀ {xs : List (K × V)} {p : K × V}, p ∈ removeEntries ord k xs → p ∈ xs
  | [], _, hp => by simp [removeEntries] at hp
  | (k1, v1) :: rest, p, hp => by
    unfold removeEntries at hp
    by_cases h1 : ord.lt k k1 = true
    · simp only [h1, ↓reduceIte] at hp; exact hp
    · have h1f : ord.lt k k1 = false := Bool.eq_false_iff.mpr h1
      simp only [h1f, Bool.false_eq_true, ↓reduceIte] at hp
      by_cases h2 : ord.lt k1 k = true
      · simp only [h2, ↓reduceIte] at hp
        rcases List.mem_cons.mp hp with rfl | hrest
        · exact List.Mem.head _
        · exact List.Mem.tail _ (removeEntries_mem ord k hrest)
      · have h2f : ord.lt k1 k = false := Bool.eq_false_iff.mpr h2
        simp only [h2f, Bool.false_eq_true, ↓reduceIte] at hp
        exact List.Mem.tail _ hp

private theorem removeEntries_sorted {K V : Type} (ord : DecStrictOrder K) (k : K) :
    ∀ {xs : List (K × V)}, StrictlySorted ord.lt xs →
      StrictlySorted ord.lt (removeEntries ord k xs)
  | [], _ => trivial
  | (k1, v1) :: rest, hsort => by
    unfold removeEntries
    cases hkk1 : ord.lt k k1 with
    | true => simpa using hsort
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hk1k : ord.lt k1 k with
      | true =>
        simp only [↓reduceIte]
        have htail : StrictlySorted ord.lt rest := by
          cases rest with
          | nil => trivial
          | cons _ _ => exact hsort.2
        have hih := removeEntries_sorted ord k htail
        cases hrem : removeEntries ord k rest with
        | nil => trivial
        | cons hd tl =>
          rcases hd with ⟨k2, v2⟩
          rw [hrem] at hih
          have hmem : (k2, v2) ∈ rest := removeEntries_mem ord k (by rw [hrem]; exact List.Mem.head _)
          exact ⟨strictlySorted_head_lt_mem ord hsort (k2, v2) hmem, hih⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases rest with
        | nil => trivial
        | cons _ _ => exact hsort.2

private theorem removeEntries_length_le {K V : Type} (ord : DecStrictOrder K) (k : K) :
    ∀ xs : List (K × V), (removeEntries ord k xs).length ≤ xs.length
  | [] => Nat.le_refl 0
  | (k1, v1) :: rest => by
    unfold removeEntries
    cases ord.lt k k1 with
    | true => exact Nat.le_refl _
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases ord.lt k1 k with
      | true =>
        simp only [↓reduceIte, List.length_cons]
        exact Nat.succ_le_succ (removeEntries_length_le ord k rest)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
        omega

/-- Total bounded map removal. -/
def remove {K V : Type} {ord : DecStrictOrder K} {maxCap : Nat}
    (m : BoundedMap K V ord maxCap) (k : K) : BoundedMap K V ord maxCap where
  entries := removeEntries ord k m.entries
  sorted  := removeEntries_sorted ord k m.sorted
  capOk   := Nat.le_trans (removeEntries_length_le ord k m.entries) m.capOk

theorem remove_lookup_self {K V : Type} {ord : DecStrictOrder K} {maxCap : Nat}
    (m : BoundedMap K V ord maxCap) (k : K) :
    (m.remove k).lookup k = none := by
  suffices ∀ {xs : List (K × V)}, StrictlySorted ord.lt xs →
      lookupEntries ord k (removeEntries ord k xs) = none from this m.sorted
  intro xs hsort
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k1, v1⟩
    unfold removeEntries
    cases hkk1 : ord.lt k k1 with
    | true => simp [lookupEntries, hkk1]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hk1k : ord.lt k1 k with
      | true =>
        have htail : StrictlySorted ord.lt tl := by
          cases tl with | nil => trivial | cons _ _ => exact hsort.2
        simp [lookupEntries, hkk1, hk1k, ih htail]
      | false =>
        have hkEq : k = k1 := ord.eq_of_not_lt hkk1 hk1k
        subst hkEq
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases tl with
        | nil => rfl
        | cons hd2 tl2 =>
          rcases hd2 with ⟨k2, v2⟩
          simp [lookupEntries, hsort.1]

theorem remove_lookup_other {K V : Type} {ord : DecStrictOrder K} {maxCap : Nat}
    (m : BoundedMap K V ord maxCap) (k k' : K) (hne : k' ≠ k) :
    (m.remove k).lookup k' = m.lookup k' := by
  suffices ∀ {xs : List (K × V)}, StrictlySorted ord.lt xs →
      lookupEntries ord k' (removeEntries ord k xs) = lookupEntries ord k' xs from this m.sorted
  intro xs hsort
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k1, v1⟩
    unfold removeEntries
    cases hkk1 : ord.lt k k1 with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hk1k : ord.lt k1 k with
      | true =>
        have htail : StrictlySorted ord.lt tl := by
          cases tl with | nil => trivial | cons _ _ => exact hsort.2
        simp only [↓reduceIte, lookupEntries]
        cases ord.lt k' k1 with
        | true => simp
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases ord.lt k1 k' with
          | true => simp only [↓reduceIte]; exact ih htail
          | false => simp
      | false =>
        have hkEq : k = k1 := ord.eq_of_not_lt hkk1 hk1k
        subst hkEq
        simp only [Bool.false_eq_true, ↓reduceIte, lookupEntries]
        rcases ord.trichotomy k' k with h1 | heq | h2
        · simp only [h1, ↓reduceIte]
          cases tl with
          | nil => rfl
          | cons hd2 tl2 =>
            rcases hd2 with ⟨k2, v2⟩
            have hk'k2 : ord.lt k' k2 = true := ord.trans k' k k2 h1 hsort.1
            simp [lookupEntries, hk'k2]
        · exact absurd heq hne
        · simp [ord.asymm h2, h2]

/-- Structural extensionality for `BoundedMap`. -/
theorem ext {K V : Type} {ord : DecStrictOrder K} {maxCap : Nat}
    {m1 m2 : BoundedMap K V ord maxCap} (h : m1.entries = m2.entries) : m1 = m2 := by
  cases m1; cases m2; simp only [mk.injEq]; exact h

/-! ### Canonical Binary Interchange Codec for `BoundedMap` -/

/-- Encode a list of `(K, V)` pairs sequentially using key/value wire codecs. -/
def encodePairs {K V : Type} (kc : WireCodec K) (vc : WireCodec V) :
    List (K × V) → List UInt8
  | [] => []
  | (k, v) :: rest => kc.encode k ++ vc.encode v ++ encodePairs kc vc rest

theorem encodePairs_length_le {K V : Type} (kc : WireCodec K) (vc : WireCodec V) :
    ∀ xs : List (K × V), (encodePairs kc vc xs).length ≤ xs.length * (kc.maxBytes + vc.maxBytes)
  | [] => by simp [encodePairs]
  | (k, v) :: rest => by
    simp only [encodePairs, List.length_append, List.length_cons]
    have hk := kc.sizeBound k
    have hv := vc.sizeBound v
    have hr := encodePairs_length_le kc vc rest
    have hmul : (rest.length + 1) * (kc.maxBytes + vc.maxBytes) =
        rest.length * (kc.maxBytes + vc.maxBytes) + (kc.maxBytes + vc.maxBytes) := by
      rw [Nat.add_mul, Nat.one_mul]
    omega

/-- Canonical interchange encoder: `u32` entry count followed by strictly ascending `(K, V)` pairs. -/
def encodeMap {K V : Type} {ord : DecStrictOrder K} {maxCap : Nat}
    (kc : WireCodec K) (vc : WireCodec V) (m : BoundedMap K V ord maxCap) : List UInt8 :=
  encodeU32LE m.entries.length ++ encodePairs kc vc m.entries

/-- Checked total encoded byte upper bound theorem for `encodeMap`. -/
theorem encodeMap_size_bound {K V : Type} {ord : DecStrictOrder K} {maxCap : Nat}
    (kc : WireCodec K) (vc : WireCodec V) (m : BoundedMap K V ord maxCap) :
    (encodeMap kc vc m).length ≤ 4 + maxCap * (kc.maxBytes + vc.maxBytes) := by
  unfold encodeMap
  rw [List.length_append, encodeU32LE_length]
  have h1 := encodePairs_length_le kc vc m.entries
  have h2 : m.entries.length * (kc.maxBytes + vc.maxBytes) ≤
      maxCap * (kc.maxBytes + vc.maxBytes) := Nat.mul_le_mul_right _ m.capOk
  omega

/-- Decode exactly `n` `(K, V)` pairs from a byte buffer. -/
def decodePairs {K V : Type} (kc : WireCodec K) (vc : WireCodec V) :
    Nat → List UInt8 → Except MapErr (List (K × V) × List UInt8)
  | 0, bs => .ok ([], bs)
  | n + 1, bs =>
    match kc.decodePrefix bs with
    | none => .error .malformedEncoding
    | some (k, bs1) =>
      match vc.decodePrefix bs1 with
      | none => .error .malformedEncoding
      | some (v, bs2) =>
        match decodePairs kc vc n bs2 with
        | .error e => .error e
        | .ok (rest, bsEnd) => .ok ((k, v) :: rest, bsEnd)

theorem decodePairs_encodePairs {K V : Type} (kc : WireCodec K) (vc : WireCodec V)
    (xs : List (K × V)) (tail : List UInt8) :
    decodePairs kc vc xs.length (encodePairs kc vc xs ++ tail) = .ok (xs, tail) := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k, v⟩
    simp only [List.length_cons, encodePairs, List.append_assoc, decodePairs]
    rw [kc.roundTrip k (vc.encode v ++ (encodePairs kc vc rest ++ tail))]
    dsimp only
    rw [vc.roundTrip v (encodePairs kc vc rest ++ tail)]
    dsimp only
    rw [ih]

theorem decodePairs_length {K V : Type} (kc : WireCodec K) (vc : WireCodec V) :
    ∀ {n : Nat} {bs rest : List UInt8} {xs : List (K × V)},
      decodePairs kc vc n bs = .ok (xs, rest) → xs.length = n
  | 0, _, _, _, h => by
    simp only [decodePairs, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1]; rfl
  | n + 1, bs, rest, xs, h => by
    unfold decodePairs at h
    cases hk : kc.decodePrefix bs with
    | none => simp [hk] at h
    | some pk =>
      rcases pk with ⟨k, bs1⟩
      simp only [hk] at h
      cases hv : vc.decodePrefix bs1 with
      | none => simp [hv] at h
      | some pv =>
        rcases pv with ⟨v, bs2⟩
        simp only [hv] at h
        cases hr : decodePairs kc vc n bs2 with
        | error e => simp [hr] at h
        | ok pr =>
          rcases pr with ⟨xs', bsEnd⟩
          simp only [hr, Except.ok.injEq, Prod.mk.injEq] at h
          rw [← h.1, List.length_cons]
          exact congrArg Nat.succ (decodePairs_length kc vc hr)

/-- Check strict ascending key order, distinguishing duplicate keys from out-of-order keys. -/
def checkStrictOrder {K V : Type} (ord : DecStrictOrder K) : List (K × V) → Except MapErr Unit
  | [] => .ok ()
  | [_] => .ok ()
  | (k1, _) :: (k2, v2) :: rest =>
    if ord.lt k1 k2 then
      checkStrictOrder ord ((k2, v2) :: rest)
    else if ord.lt k2 k1 then
      .error .unsortedKeys
    else
      .error .duplicateKey

theorem checkStrictOrder_ok_iff {K V : Type} (ord : DecStrictOrder K) :
    ∀ xs : List (K × V), checkStrictOrder ord xs = .ok () ↔ StrictlySorted ord.lt xs
  | [] => by simp [checkStrictOrder, StrictlySorted]
  | [_] => by simp [checkStrictOrder, StrictlySorted]
  | (k1, v1) :: (k2, v2) :: rest => by
    unfold checkStrictOrder StrictlySorted
    cases h12 : ord.lt k1 k2 with
    | true =>
      simp only [↓reduceIte, true_and]
      exact checkStrictOrder_ok_iff ord ((k2, v2) :: rest)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, false_and]
      cases ord.lt k2 k1 <;> simp

/-- Canonical interchange decoder enforcing:
    1. Total encoded byte ceiling (`bs.length ≤ maxWireBytes`)
    2. Valid `u32` count prefix and explicit capacity check (`n ≤ maxCap`)
    3. Complete pair decoding with zero trailing bytes (`trailingBytes`)
    4. Strictly ascending unique keys (`duplicateKey` vs `unsortedKeys`). -/
def decodeMap {K V : Type} (kc : WireCodec K) (vc : WireCodec V)
    (ord : DecStrictOrder K) (maxCap maxWireBytes : Nat)
    (bs : List UInt8) : Except MapErr (BoundedMap K V ord maxCap) :=
  if bs.length > maxWireBytes then
    .error .sizeLimitExceeded
  else
    match decodeU32LEPrefix bs with
    | none => .error .malformedEncoding
    | some (n, bsAfterLen) =>
      if hcap : n ≤ maxCap then
        match hdec : decodePairs kc vc n bsAfterLen with
        | .error e => .error e
        | .ok (xs, []) =>
          match hord : checkStrictOrder ord xs with
          | .error e => .error e
          | .ok () =>
            .ok
              { entries := xs
                sorted  := (checkStrictOrder_ok_iff ord xs).mp hord
                capOk   := by
                  have hlen := decodePairs_length kc vc hdec
                  omega }
        | .ok (_, _ :: _) => .error .trailingBytes
      else
        .error .overCapacity

/-- Exact round-trip theorem for `BoundedMap`: every well-formed map within `maxCap < 2^32`
    and `maxWireBytes` round-trips identically through `encodeMap` / `decodeMap`. -/
theorem decodeMap_encodeMap {K V : Type} {ord : DecStrictOrder K} {maxCap maxWireBytes : Nat}
    (kc : WireCodec K) (vc : WireCodec V)
    (m : BoundedMap K V ord maxCap)
    (hcap32 : maxCap < 2 ^ 32)
    (hwire : (encodeMap kc vc m).length ≤ maxWireBytes) :
    decodeMap kc vc ord maxCap maxWireBytes (encodeMap kc vc m) = .ok m := by
  unfold decodeMap encodeMap
  have hnotgt : ¬ ((encodeU32LE m.entries.length ++ encodePairs kc vc m.entries).length > maxWireBytes) := by
    unfold encodeMap at hwire
    omega
  simp only [hnotgt, ↓reduceIte]
  have hlen32 : m.entries.length < 2 ^ 32 := Nat.lt_of_le_of_lt m.capOk hcap32
  rw [decodeU32LEPrefix_encode m.entries.length hlen32 (encodePairs kc vc m.entries)]
  simp only [m.capOk, ↓reduceDIte]
  have hdp := decodePairs_encodePairs kc vc m.entries []
  rw [List.append_nil] at hdp
  have hchk : checkStrictOrder ord m.entries = .ok () :=
    (checkStrictOrder_ok_iff ord m.entries).mpr m.sorted
  split
  · next e he => rw [hdp] at he; cases he
  · next xs hdec =>
    rw [hdp] at hdec
    have hxs : xs = m.entries := (Prod.mk.inj (Except.ok.inj hdec)).1.symm
    subst hxs
    split
    · next e he => rw [hchk] at he; cases he
    · next hord =>
      exact congrArg Except.ok (ext rfl)
  · next xs hd tl hdec =>
    rw [hdp] at hdec
    have hrem := (Prod.mk.inj (Except.ok.inj hdec)).2
    cases hrem

/-- Rejection theorem: wire payloads exceeding `maxWireBytes` fail with `sizeLimitExceeded`. -/
theorem decodeMap_rejects_sizeLimitExceeded {K V : Type} (kc : WireCodec K) (vc : WireCodec V)
    (ord : DecStrictOrder K) (maxCap maxWireBytes : Nat) (bs : List UInt8)
    (hbig : maxWireBytes < bs.length) :
    decodeMap kc vc ord maxCap maxWireBytes bs = .error .sizeLimitExceeded := by
  unfold decodeMap
  have hgt : bs.length > maxWireBytes := hbig
  simp [hgt]

/-- Rejection theorem: declaring count `n > maxCap` fails with `overCapacity`. -/
theorem decodeMap_rejects_overCapacity {K V : Type} (kc : WireCodec K) (vc : WireCodec V)
    (ord : DecStrictOrder K) (maxCap maxWireBytes n : Nat) (payload : List UInt8)
    (hn32 : n < 2 ^ 32) (hover : maxCap < n)
    (hwire : (encodeU32LE n ++ payload).length ≤ maxWireBytes) :
    decodeMap kc vc ord maxCap maxWireBytes (encodeU32LE n ++ payload) = .error .overCapacity := by
  unfold decodeMap
  have hnotgt : ¬ ((encodeU32LE n ++ payload).length > maxWireBytes) := by omega
  have hnotle : ¬ (n ≤ maxCap) := by omega
  simp only [hnotgt, ↓reduceIte]
  rw [decodeU32LEPrefix_encode n hn32 payload]
  simp [hnotle]

/-- Rejection theorem: trailing bytes after an otherwise valid map fail with `trailingBytes`. -/
theorem decodeMap_rejects_trailingBytes {K V : Type} {ord : DecStrictOrder K}
    {maxCap maxWireBytes : Nat} (kc : WireCodec K) (vc : WireCodec V)
    (m : BoundedMap K V ord maxCap) (extra : UInt8) (rest : List UInt8)
    (hcap32 : maxCap < 2 ^ 32)
    (hwire : (encodeMap kc vc m ++ extra :: rest).length ≤ maxWireBytes) :
    decodeMap kc vc ord maxCap maxWireBytes (encodeMap kc vc m ++ extra :: rest) =
      .error .trailingBytes := by
  unfold encodeMap at hwire
  unfold decodeMap encodeMap
  simp only [List.append_assoc] at hwire ⊢
  have hnotgt : ¬ ((encodeU32LE m.entries.length ++ (encodePairs kc vc m.entries ++ extra :: rest)).length > maxWireBytes) := by
    omega
  simp only [hnotgt, ↓reduceIte]
  have hlen32 : m.entries.length < 2 ^ 32 := Nat.lt_of_le_of_lt m.capOk hcap32
  rw [decodeU32LEPrefix_encode m.entries.length hlen32 (encodePairs kc vc m.entries ++ extra :: rest)]
  simp only [m.capOk, ↓reduceDIte]
  have hdp := decodePairs_encodePairs kc vc m.entries (extra :: rest)
  split
  · next e he => rw [hdp] at he; cases he
  · next xs hdec => rw [hdp] at hdec; cases hdec
  · rfl

/-- Rejection theorem: duplicate adjacent keys in a wire payload fail with `duplicateKey`. -/
theorem decodeMap_rejects_duplicateKey {K V : Type} (kc : WireCodec K) (vc : WireCodec V)
    (ord : DecStrictOrder K) (maxCap maxWireBytes : Nat) (k : K) (v1 v2 : V)
    (hcap : 2 ≤ maxCap)
    (hwire : (encodeU32LE 2 ++ encodePairs kc vc [(k, v1), (k, v2)]).length ≤ maxWireBytes) :
    decodeMap kc vc ord maxCap maxWireBytes
      (encodeU32LE 2 ++ encodePairs kc vc [(k, v1), (k, v2)]) = .error .duplicateKey := by
  unfold decodeMap
  have hnotgt : ¬ ((encodeU32LE 2 ++ encodePairs kc vc [(k, v1), (k, v2)]).length > maxWireBytes) := by
    omega
  simp only [hnotgt, ↓reduceIte]
  rw [decodeU32LEPrefix_encode 2 (by decide) (encodePairs kc vc [(k, v1), (k, v2)])]
  simp only [hcap, ↓reduceDIte]
  have hdp := decodePairs_encodePairs kc vc [(k, v1), (k, v2)] []
  simp only [List.length_cons, List.length_nil, List.append_nil] at hdp
  split
  · next e he => rw [hdp] at he; cases he
  · next xs hdec =>
    rw [hdp] at hdec
    have hxs : xs = [(k, v1), (k, v2)] := (Prod.mk.inj (Except.ok.inj hdec)).1.symm
    subst hxs
    have hchk : checkStrictOrder ord [(k, v1), (k, v2)] = .error .duplicateKey := by
      simp [checkStrictOrder, ord.irrefl]
    split
    · next e he => rw [hchk] at he; exact congrArg Except.error (Except.error.inj he).symm
    · next hord => rw [hchk] at hord; cases hord
  · next xs hd tl hdec => rw [hdp] at hdec; cases hdec

/-- Rejection theorem: descending/unsorted keys in a wire payload fail with `unsortedKeys`. -/
theorem decodeMap_rejects_unsortedKeys {K V : Type} (kc : WireCodec K) (vc : WireCodec V)
    (ord : DecStrictOrder K) (maxCap maxWireBytes : Nat) (k1 k2 : K) (v1 v2 : V)
    (hgt : ord.lt k2 k1 = true) (hcap : 2 ≤ maxCap)
    (hwire : (encodeU32LE 2 ++ encodePairs kc vc [(k1, v1), (k2, v2)]).length ≤ maxWireBytes) :
    decodeMap kc vc ord maxCap maxWireBytes
      (encodeU32LE 2 ++ encodePairs kc vc [(k1, v1), (k2, v2)]) = .error .unsortedKeys := by
  unfold decodeMap
  have hnotgt : ¬ ((encodeU32LE 2 ++ encodePairs kc vc [(k1, v1), (k2, v2)]).length > maxWireBytes) := by
    omega
  simp only [hnotgt, ↓reduceIte]
  rw [decodeU32LEPrefix_encode 2 (by decide) (encodePairs kc vc [(k1, v1), (k2, v2)])]
  simp only [hcap, ↓reduceDIte]
  have hdp := decodePairs_encodePairs kc vc [(k1, v1), (k2, v2)] []
  simp only [List.length_cons, List.length_nil, List.append_nil] at hdp
  split
  · next e he => rw [hdp] at he; cases he
  · next xs hdec =>
    rw [hdp] at hdec
    have hxs : xs = [(k1, v1), (k2, v2)] := (Prod.mk.inj (Except.ok.inj hdec)).1.symm
    subst hxs
    have hchk : checkStrictOrder ord [(k1, v1), (k2, v2)] = .error .unsortedKeys := by
      simp [checkStrictOrder, ord.asymm hgt, hgt]
    split
    · next e he => rw [hchk] at he; exact congrArg Except.error (Except.error.inj he).symm
    · next hord => rw [hchk] at hord; cases hord
  · next xs hd tl hdec => rw [hdp] at hdec; cases hdec

/-- Rejection theorem: truncated/empty byte stream fails with `malformedEncoding`. -/
theorem decodeMap_rejects_malformed_short {K V : Type} (kc : WireCodec K) (vc : WireCodec V)
    (ord : DecStrictOrder K) (maxCap maxWireBytes : Nat) (bs : List UInt8)
    (hshort : bs.length < 4) (hwire : bs.length ≤ maxWireBytes) :
    decodeMap kc vc ord maxCap maxWireBytes bs = .error .malformedEncoding := by
  unfold decodeMap
  have hnotgt : ¬ (bs.length > maxWireBytes) := by omega
  simp only [hnotgt, ↓reduceIte]
  match bs with
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | [_, _, _] => rfl
  | _ :: _ :: _ :: _ :: _ => simp at hshort; omega

end BoundedMap

/-! ============================================================================
    5. Bounded Sequences (`BoundedSeq`), Comprehensions, Aggregations & Codecs
    ============================================================================ -/

/-- Bounded sequence `BoundedSeq T minLen maxLen` enforcing `minLen ≤ data.length ≤ maxLen`. -/
structure BoundedSeq (T : Type) (minLen maxLen : Nat) where
  data  : List T
  minOk : minLen ≤ data.length
  maxOk : data.length ≤ maxLen

namespace BoundedSeq

theorem ext {T : Type} {minLen maxLen : Nat} {a b : BoundedSeq T minLen maxLen}
    (h : a.data = b.data) : a = b := by
  cases a; cases b; simp only [mk.injEq]; exact h

/-- Checked constructor enforcing `[minLen, maxLen]`. -/
def mkChecked {T : Type} (minLen maxLen : Nat) (xs : List T) :
    Except SeqErr (BoundedSeq T minLen maxLen) :=
  if hmin : xs.length < minLen then
    .error .belowMinLen
  else if hmax : maxLen < xs.length then
    .error .capacityExceeded
  else
    .ok ⟨xs, by omega, by omega⟩

/-- Checked total indexing. -/
def getChecked {T : Type} {minLen maxLen : Nat}
    (s : BoundedSeq T minLen maxLen) (idx : Nat) : Except SeqErr T :=
  listGetChecked s.data idx

/-- Checked total slicing into `BoundedSeq T outMin outMax`. -/
def slice {T : Type} {minLen maxLen : Nat}
    (s : BoundedSeq T minLen maxLen) (lo hi outMin outMax : Nat) :
    Except SeqErr (BoundedSeq T outMin outMax) :=
  match listSliceChecked s.data lo hi with
  | .error e => .error e
  | .ok sub  => mkChecked outMin outMax sub

/-- Checked total concatenation into `BoundedSeq T outMin outMax`. -/
def concat {T : Type} {min1 max1 min2 max2 : Nat}
    (a : BoundedSeq T min1 max1) (b : BoundedSeq T min2 max2) (outMin outMax : Nat) :
    Except SeqErr (BoundedSeq T outMin outMax) :=
  mkChecked outMin outMax (a.data ++ b.data)

/-- Order- and duplicate-preserving stable filter (`bytes_filter` semantics). -/
def filterStableList {T : Type} (p : T → Bool) (xs : List T) : List T :=
  xs.filter p

/-- Bounded stable filter preserving duplicates and exact relative order. -/
def filterStable {T : Type} {minLen maxLen : Nat}
    (p : T → Bool) (s : BoundedSeq T minLen maxLen) : BoundedSeq T 0 maxLen where
  data  := filterStableList p s.data
  minOk := Nat.zero_le _
  maxOk := Nat.le_trans (List.length_filter_le p s.data) s.maxOk

theorem filterStableList_count_of_true {T : Type} [BEq T] [LawfulBEq T]
    (p : T → Bool) (xs : List T) (x : T) (hp : p x = true) :
    (filterStableList p xs).count x = xs.count x := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    unfold filterStableList at ih ⊢
    simp only [List.filter_cons, List.count_cons]
    by_cases hpa : p a = true
    · simp [hpa, List.count_cons, ih]
    · have hpaf : p a = false := Bool.eq_false_iff.mpr hpa
      have hne : a ≠ x := fun heq => by subst heq; rw [hp] at hpaf; cases hpaf
      have hbeq : (a == x) = false := beq_false_of_ne hne
      simp [hpaf, hbeq, ih]

theorem filterStableList_sublist {T : Type} (p : T → Bool) (xs : List T) :
    (filterStableList p xs).Sublist xs :=
  List.filter_sublist

/-- Exact length-preserving comprehension image (`map`). -/
def image {A B : Type} {minLen maxLen : Nat}
    (f : A → B) (s : BoundedSeq A minLen maxLen) : BoundedSeq B minLen maxLen where
  data  := s.data.map f
  minOk := by simpa using s.minOk
  maxOk := by simpa using s.maxOk

/-- Order-preserving nested-loop relational join. -/
def joinList {A B : Type} (xs : List A) (ys : List B) (p : A → B → Bool) : List (A × B) :=
  xs.flatMap (fun a => (ys.filter (fun b => p a b)).map (fun b => (a, b)))

def joinBounded {A B : Type} {min1 max1 min2 max2 : Nat}
    (a : BoundedSeq A min1 max1) (b : BoundedSeq B min2 max2)
    (p : A → B → Bool) (outMin outMax : Nat) :
    Except SeqErr (BoundedSeq (A × B) outMin outMax) :=
  mkChecked outMin outMax (joinList a.data b.data p)

/-- Order-preserving deduplication keeping first occurrence of each element. -/
def distinctAux {T : Type} [BEq T] (seen : List T) : List T → List T
  | [] => []
  | x :: xs =>
    if seen.any (fun s => s == x) then distinctAux seen xs
    else x :: distinctAux (x :: seen) xs

def distinct {T : Type} [BEq T] (xs : List T) : List T :=
  distinctAux [] xs

private theorem distinctAux_length_le {T : Type} [BEq T] (seen : List T) :
    ∀ xs : List T, (distinctAux seen xs).length ≤ xs.length
  | [] => Nat.le_refl 0
  | x :: xs => by
    unfold distinctAux
    by_cases h : seen.any (fun s => s == x) = true
    · simp only [h, ↓reduceIte, List.length_cons]
      have := distinctAux_length_le seen xs; omega
    · have hf : seen.any (fun s => s == x) = false := Bool.eq_false_iff.mpr h
      simp only [hf, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      exact Nat.succ_le_succ (distinctAux_length_le (x :: seen) xs)

theorem distinct_length_le {T : Type} [BEq T] (xs : List T) :
    (distinct xs).length ≤ xs.length :=
  distinctAux_length_le [] xs

private theorem distinctAux_not_mem_seen {T : Type} [BEq T] [LawfulBEq T] :
    ∀ (xs seen : List T) (y : T), y ∈ seen → y ∉ distinctAux seen xs
  | [], _, _, _, hmem => by cases hmem
  | x :: xs, seen, y, hySeen, hmem => by
    unfold distinctAux at hmem
    by_cases h : seen.any (fun s => s == x) = true
    · simp only [h, ↓reduceIte] at hmem
      exact distinctAux_not_mem_seen xs seen y hySeen hmem
    · have hf : seen.any (fun s => s == x) = false := Bool.eq_false_iff.mpr h
      simp only [hf, Bool.false_eq_true, ↓reduceIte] at hmem
      rcases List.mem_cons.mp hmem with rfl | hrest
      · exact h (List.any_eq_true.mpr ⟨y, hySeen, beq_self_eq_true y⟩)
      · exact distinctAux_not_mem_seen xs (x :: seen) y (List.Mem.tail _ hySeen) hrest

private theorem distinctAux_nodup {T : Type} [BEq T] [LawfulBEq T] :
    ∀ (xs seen : List T), (distinctAux seen xs).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, seen => by
    unfold distinctAux
    by_cases h : seen.any (fun s => s == x) = true
    · simp only [h, ↓reduceIte]; exact distinctAux_nodup xs seen
    · have hf : seen.any (fun s => s == x) = false := Bool.eq_false_iff.mpr h
      simp only [hf, Bool.false_eq_true, ↓reduceIte, List.nodup_cons]
      exact ⟨distinctAux_not_mem_seen xs (x :: seen) x (List.Mem.head _),
             distinctAux_nodup xs (x :: seen)⟩

theorem distinct_nodup {T : Type} [BEq T] [LawfulBEq T] (xs : List T) :
    (distinct xs).Nodup :=
  distinctAux_nodup xs []

/-- First-seen key-order-preserving `groupBy`. -/
def groupBy {K A : Type} [BEq K] (keyOf : A → K) (xs : List A) : List (K × List A) :=
  let ks := distinct (xs.map keyOf)
  ks.map (fun k => (k, xs.filter (fun a => keyOf a == k)))

theorem groupBy_keys_nodup {K A : Type} [BEq K] [LawfulBEq K] (keyOf : A → K) (xs : List A) :
    ((groupBy keyOf xs).map Prod.fst).Nodup := by
  unfold groupBy
  have hmap : ((distinct (xs.map keyOf)).map (fun k => (k, xs.filter (fun a => keyOf a == k)))).map Prod.fst =
      distinct (xs.map keyOf) := by
    simp [List.map_map, Function.comp_def]
  rw [hmap]
  exact distinct_nodup (xs.map keyOf)

/-- Exact mathematical integer sum aggregation over a list. -/
def sumInt {A : Type} (f : A → Int) : List A → Int
  | [] => 0
  | x :: xs => f x + sumInt f xs

/-- Exact count aggregation over a list. -/
def countPred {A : Type} (p : A → Bool) : List A → Nat
  | [] => 0
  | x :: xs => (if p x then 1 else 0) + countPred p xs

/-- Algebraic aggregation homomorphism law for `sumInt` (enables parallel/incremental lowering). -/
theorem sumInt_append {A : Type} (f : A → Int) (xs ys : List A) :
    sumInt f (xs ++ ys) = sumInt f xs + sumInt f ys := by
  induction xs with
  | nil => simp [sumInt]
  | cons x rest ih => simp [sumInt, ih, Int.add_assoc]

/-- Algebraic aggregation homomorphism law for `countPred`. -/
theorem countPred_append {A : Type} (p : A → Bool) (xs ys : List A) :
    countPred p (xs ++ ys) = countPred p xs + countPred p ys := by
  induction xs with
  | nil => simp [countPred]
  | cons x rest ih => simp [countPred, ih, Nat.add_assoc]

/-- Encode a list of elements via a `WireCodec`. -/
def encodeElems {T : Type} (tc : WireCodec T) : List T → List UInt8
  | [] => []
  | x :: xs => tc.encode x ++ encodeElems tc xs

theorem encodeElems_length_le {T : Type} (tc : WireCodec T) :
    ∀ xs : List T, (encodeElems tc xs).length ≤ xs.length * tc.maxBytes
  | [] => by simp [encodeElems]
  | x :: rest => by
    simp only [encodeElems, List.length_append, List.length_cons]
    have hx := tc.sizeBound x
    have hr := encodeElems_length_le tc rest
    have hmul : (rest.length + 1) * tc.maxBytes = rest.length * tc.maxBytes + tc.maxBytes := by
      rw [Nat.add_mul, Nat.one_mul]
    omega

/-- Decode exactly `n` elements via a `WireCodec`. -/
def decodeElems {T : Type} (tc : WireCodec T) :
    Nat → List UInt8 → Except SeqErr (List T × List UInt8)
  | 0, bs => .ok ([], bs)
  | n + 1, bs =>
    match tc.decodePrefix bs with
    | none => .error .malformedEncoding
    | some (x, bs1) =>
      match decodeElems tc n bs1 with
      | .error e => .error e
      | .ok (xs, bsEnd) => .ok (x :: xs, bsEnd)

theorem decodeElems_encodeElems {T : Type} (tc : WireCodec T) (xs : List T) (tail : List UInt8) :
    decodeElems tc xs.length (encodeElems tc xs ++ tail) = .ok (xs, tail) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.length_cons, encodeElems, List.append_assoc, decodeElems]
    rw [tc.roundTrip x (encodeElems tc rest ++ tail)]
    dsimp only
    rw [ih]

/-- Canonical wire encoder for `BoundedSeq`. -/
def encodeSeq {T : Type} {minLen maxLen : Nat} (tc : WireCodec T)
    (s : BoundedSeq T minLen maxLen) : List UInt8 :=
  encodeU32LE s.data.length ++ encodeElems tc s.data

theorem encodeSeq_size_bound {T : Type} {minLen maxLen : Nat} (tc : WireCodec T)
    (s : BoundedSeq T minLen maxLen) :
    (encodeSeq tc s).length ≤ 4 + maxLen * tc.maxBytes := by
  unfold encodeSeq
  rw [List.length_append, encodeU32LE_length]
  have h1 := encodeElems_length_le tc s.data
  have h2 : s.data.length * tc.maxBytes ≤ maxLen * tc.maxBytes := Nat.mul_le_mul_right _ s.maxOk
  omega

/-- Canonical wire decoder for `BoundedSeq`. -/
def decodeSeq {T : Type} (tc : WireCodec T) (minLen maxLen maxWireBytes : Nat)
    (bs : List UInt8) : Except SeqErr (BoundedSeq T minLen maxLen) :=
  if bs.length > maxWireBytes then
    .error .sizeLimitExceeded
  else
    match decodeU32LEPrefix bs with
    | none => .error .malformedEncoding
    | some (n, bsAfterLen) =>
      if n < minLen then
        .error .belowMinLen
      else if maxLen < n then
        .error .capacityExceeded
      else
        match decodeElems tc n bsAfterLen with
        | .error e => .error e
        | .ok (xs, []) => mkChecked minLen maxLen xs
        | .ok (_, _ :: _) => .error .trailingBytes

theorem decodeSeq_encodeSeq {T : Type} {minLen maxLen maxWireBytes : Nat}
    (tc : WireCodec T) (s : BoundedSeq T minLen maxLen)
    (hmax32 : maxLen < 2 ^ 32)
    (hwire : (encodeSeq tc s).length ≤ maxWireBytes) :
    decodeSeq tc minLen maxLen maxWireBytes (encodeSeq tc s) = .ok s := by
  unfold encodeSeq at hwire
  unfold decodeSeq encodeSeq
  have hnotgt : ¬ ((encodeU32LE s.data.length ++ encodeElems tc s.data).length > maxWireBytes) := by
    omega
  simp only [hnotgt, ↓reduceIte]
  have hlen32 : s.data.length < 2 ^ 32 := Nat.lt_of_le_of_lt s.maxOk hmax32
  rw [decodeU32LEPrefix_encode s.data.length hlen32 (encodeElems tc s.data)]
  have hnotmin : ¬ (s.data.length < minLen) := by have := s.minOk; omega
  have hnotmax : ¬ (maxLen < s.data.length) := by have := s.maxOk; omega
  simp only [hnotmin, hnotmax, ↓reduceIte]
  have hde := decodeElems_encodeElems tc s.data []
  rw [List.append_nil] at hde
  rw [hde]
  simp only [mkChecked, hnotmin, hnotmax, ↓reduceDIte]

end BoundedSeq

/-! ============================================================================
    6. Bounded Strictly-Positive Recursive Trees (`BoundedTree`) & Preorder Codec
    ============================================================================ -/

/-- Strictly positive finite rose tree (`leaf` or `node` with ordered children list). -/
inductive RawTree (A : Type) where
  | leaf (a : A)
  | node (a : A) (children : List (RawTree A))
  deriving Repr

/-- Explicit error domain for bounded tree validation and preorder decoding. -/
inductive TreeErr where
  | overMaxNodes
  | overMaxDepth
  | truncated
  | trailingTokens
  deriving DecidableEq, BEq, Repr

/-- Preorder wire token stream for `RawTree A`. -/
inductive TreeTok (A : Type) where
  | leafTok (a : A)
  | nodeTok (a : A) (arity : Nat)
  deriving DecidableEq, BEq, Repr

namespace RawTree

mutual
  /-- Structurally decreasing total node count. -/
  def nodeCount {A : Type} : RawTree A → Nat
    | .leaf _       => 1
    | .node _ cs    => 1 + forestNodeCount cs

  def forestNodeCount {A : Type} : List (RawTree A) → Nat
    | []      => 0
    | t :: ts => nodeCount t + forestNodeCount ts
end

mutual
  /-- Structurally decreasing tree depth (`leaf` has depth `1`, `node` has `1 + max child depth`). -/
  def depth {A : Type} : RawTree A → Nat
    | .leaf _    => 1
    | .node _ cs => 1 + forestDepth cs

  def forestDepth {A : Type} : List (RawTree A) → Nat
    | []      => 0
    | t :: ts => Nat.max (depth t) (forestDepth ts)
end

mutual
  /-- Structurally decreasing catamorphism (`fold`) over `RawTree A`. -/
  def fold {A B : Type} (fLeaf : A → B) (fNode : A → List B → B) : RawTree A → B
    | .leaf a    => fLeaf a
    | .node a cs => fNode a (foldForest fLeaf fNode cs)

  def foldForest {A B : Type} (fLeaf : A → B) (fNode : A → List B → B) :
      List (RawTree A) → List B
    | []      => []
    | t :: ts => fold fLeaf fNode t :: foldForest fLeaf fNode ts
end

mutual
  /-- Canonical preorder serializer. -/
  def encodePreorder {A : Type} : RawTree A → List (TreeTok A)
    | .leaf a    => [.leafTok a]
    | .node a cs => .nodeTok a cs.length :: encodeForest cs

  def encodeForest {A : Type} : List (RawTree A) → List (TreeTok A)
    | []      => []
    | t :: ts => encodePreorder t ++ encodeForest ts
end

mutual
  theorem encodePreorder_length {A : Type} :
      ∀ t : RawTree A, (encodePreorder t).length = nodeCount t
    | .leaf _ => rfl
    | .node _ cs => by
      simp only [encodePreorder, nodeCount, List.length_cons]
      rw [encodeForest_length cs]
      omega

  theorem encodeForest_length {A : Type} :
      ∀ ts : List (RawTree A), (encodeForest ts).length = forestNodeCount ts
    | [] => rfl
    | t :: ts => by
      simp only [encodeForest, forestNodeCount, List.length_append]
      rw [encodePreorder_length t, encodeForest_length ts]
end

theorem nodeCount_pos {A : Type} (t : RawTree A) : 1 ≤ t.nodeCount := by
  cases t <;> simp [nodeCount]

theorem depth_pos {A : Type} (t : RawTree A) : 1 ≤ t.depth := by
  cases t <;> simp [depth]

mutual
  theorem depth_le_nodeCount {A : Type} : ∀ t : RawTree A, t.depth ≤ t.nodeCount
    | .leaf _ => Nat.le_refl 1
    | .node _ cs => by
      simp only [depth, nodeCount]
      have h := forestDepth_le_forestNodeCount cs
      omega

  theorem forestDepth_le_forestNodeCount {A : Type} :
      ∀ ts : List (RawTree A), forestDepth ts ≤ forestNodeCount ts
    | [] => Nat.le_refl 0
    | t :: ts => by
      simp only [forestDepth, forestNodeCount]
      have h1 := depth_le_nodeCount t
      have h2 := forestDepth_le_forestNodeCount ts
      have hmax : Nat.max t.depth (forestDepth ts) ≤ t.depth + forestDepth ts :=
        Nat.max_le.mpr ⟨by omega, by omega⟩
      omega
end

/-- Structurally-decreasing preorder decoder consuming at least 1 token per tree. -/
def decodePreorderFuel {A : Type} :
    Nat → List (TreeTok A) → Except TreeErr (RawTree A × List (TreeTok A))
  | 0, _ => .error .truncated
  | _ + 1, [] => .error .truncated
  | _ + 1, .leafTok a :: rest => .ok (.leaf a, rest)
  | fuel + 1, .nodeTok a arity :: rest =>
    match decodeForestFuel fuel arity rest with
    | .error e => .error e
    | .ok (cs, rem) => .ok (.node a cs, rem)
where
  decodeForestFuel :
      Nat → Nat → List (TreeTok A) → Except TreeErr (List (RawTree A) × List (TreeTok A))
    | _, 0, toks => .ok ([], toks)
    | 0, _ + 1, _ => .error .truncated
    | fuel + 1, k + 1, toks =>
      match decodePreorderFuel (fuel + 1) toks with
      | .error e => .error e
      | .ok (t, toks1) =>
        match decodeForestFuel fuel k toks1 with
        | .error e => .error e
        | .ok (ts, toks2) => .ok (t :: ts, toks2)

private theorem decodePreorderFuel_roundTrip_aux {A : Type} :
    (∀ (t : RawTree A) (tail : List (TreeTok A)) (fuel : Nat),
      t.nodeCount ≤ fuel →
      decodePreorderFuel fuel (encodePreorder t ++ tail) = .ok (t, tail)) ∧
    (∀ (ts : List (RawTree A)) (tail : List (TreeTok A)) (fuel : Nat),
      forestNodeCount ts ≤ fuel →
      decodePreorderFuel.decodeForestFuel fuel ts.length (encodeForest ts ++ tail) = .ok (ts, tail)) := by
  suffices h : ∀ (n : Nat),
      (∀ (t : RawTree A) (tail : List (TreeTok A)) (fuel : Nat),
        t.nodeCount ≤ n → t.nodeCount ≤ fuel →
        decodePreorderFuel fuel (encodePreorder t ++ tail) = .ok (t, tail)) ∧
      (∀ (ts : List (RawTree A)) (tail : List (TreeTok A)) (fuel : Nat),
        forestNodeCount ts ≤ n → forestNodeCount ts ≤ fuel →
        decodePreorderFuel.decodeForestFuel fuel ts.length (encodeForest ts ++ tail) = .ok (ts, tail)) by
    exact ⟨fun t tail fuel hf => (h t.nodeCount).1 t tail fuel (Nat.le_refl _) hf,
           fun ts tail fuel hf => (h (forestNodeCount ts)).2 ts tail fuel (Nat.le_refl _) hf⟩
  intro n
  induction n with
  | zero =>
    refine ⟨fun t _ _ h0 _ => ?_, fun ts tail fuel h0 _ => ?_⟩
    · have hp := nodeCount_pos t; omega
    · cases ts with
      | nil => cases fuel <;> simp [encodeForest, decodePreorderFuel.decodeForestFuel]
      | cons t rest =>
        simp only [forestNodeCount] at h0
        have hp := nodeCount_pos t; omega
  | succ m ih =>
    refine ⟨?_, ?_⟩
    · intro t tail fuel hn hf
      cases t with
      | leaf a =>
        cases fuel with
        | zero => simp [nodeCount] at hf
        | succ k => simp [encodePreorder, decodePreorderFuel]
      | node a cs =>
        cases fuel with
        | zero => simp [nodeCount] at hf
        | succ k =>
          simp only [nodeCount] at hn hf
          simp only [encodePreorder, List.cons_append, decodePreorderFuel]
          rw [ih.2 cs tail k (by omega) (by omega)]
    · intro ts tail fuel hn hf
      cases ts with
      | nil =>
        cases fuel <;> simp [encodeForest, decodePreorderFuel.decodeForestFuel]
      | cons t rest =>
        cases fuel with
        | zero =>
          simp only [forestNodeCount] at hf
          have hp := nodeCount_pos t; omega
        | succ k =>
          simp only [forestNodeCount] at hn hf
          simp only [encodeForest, List.append_assoc, List.length_cons,
                     decodePreorderFuel.decodeForestFuel]
          have hposT := nodeCount_pos t
          have ht : t.nodeCount ≤ m + 1 := by omega
          have htFuel : t.nodeCount ≤ k + 1 := by omega
          have hdecT : decodePreorderFuel (k + 1) (encodePreorder t ++ (encodeForest rest ++ tail)) =
              .ok (t, encodeForest rest ++ tail) := by
            cases t with
            | leaf a => simp [encodePreorder, decodePreorderFuel]
            | node a cs =>
              simp only [nodeCount] at ht htFuel
              simp only [encodePreorder, List.cons_append, decodePreorderFuel]
              rw [ih.2 cs (encodeForest rest ++ tail) k (by omega) (by omega)]
          rw [hdecT]
          dsimp only
          rw [ih.2 rest tail k (by omega) (by omega)]

end RawTree

/-- Bounded strictly-positive recursive tree enforcing `nodeCount ≤ maxNodes ∧ depth ≤ maxDepth`. -/
structure BoundedTree (A : Type) (maxNodes maxDepth : Nat) where
  tree    : RawTree A
  nodesOk : tree.nodeCount ≤ maxNodes
  depthOk : tree.depth ≤ maxDepth

namespace BoundedTree

theorem ext {A : Type} {maxNodes maxDepth : Nat}
    {t1 t2 : BoundedTree A maxNodes maxDepth} (h : t1.tree = t2.tree) : t1 = t2 := by
  cases t1; cases t2; simp only [mk.injEq]; exact h

/-- Encode a `BoundedTree` as a canonical preorder token stream. -/
def encodeTree {A : Type} {maxNodes maxDepth : Nat} (t : BoundedTree A maxNodes maxDepth) :
    List (TreeTok A) :=
  t.tree.encodePreorder

theorem encodeTree_length_le {A : Type} {maxNodes maxDepth : Nat}
    (t : BoundedTree A maxNodes maxDepth) :
    (encodeTree t).length ≤ maxNodes := by
  unfold encodeTree
  rw [RawTree.encodePreorder_length]
  exact t.nodesOk

/-- Decode a canonical preorder token stream enforcing `maxNodes`, `maxDepth`,
    completeness (`truncated`), and exact consumption (`trailingTokens`). -/
def decodeTree {A : Type} (maxNodes maxDepth : Nat) (toks : List (TreeTok A)) :
    Except TreeErr (BoundedTree A maxNodes maxDepth) :=
  match RawTree.decodePreorderFuel toks.length toks with
  | .error e => .error e
  | .ok (_, _ :: _) => .error .trailingTokens
  | .ok (t, []) =>
    if hnodes : t.nodeCount ≤ maxNodes then
      if hdepth : t.depth ≤ maxDepth then
        .ok ⟨t, hnodes, hdepth⟩
      else
        .error .overMaxDepth
    else
      .error .overMaxNodes

/-- Exact preorder round-trip theorem for `BoundedTree`. -/
theorem decodeTree_encodeTree {A : Type} {maxNodes maxDepth : Nat}
    (t : BoundedTree A maxNodes maxDepth) :
    decodeTree maxNodes maxDepth (encodeTree t) = .ok t := by
  unfold decodeTree encodeTree
  have hlen : t.tree.encodePreorder.length = t.tree.nodeCount :=
    RawTree.encodePreorder_length t.tree
  have hrt := RawTree.decodePreorderFuel_roundTrip_aux.1 t.tree [] t.tree.encodePreorder.length
    (by omega)
  rw [List.append_nil] at hrt
  rw [hrt]
  simp only [t.nodesOk, t.depthOk, ↓reduceDIte]

/-- Rejection theorem: decoding a valid tree whose `nodeCount > maxNodes` yields `overMaxNodes`. -/
theorem decodeTree_rejects_overMaxNodes {A : Type} (maxNodes maxDepth : Nat) (t : RawTree A)
    (hover : maxNodes < t.nodeCount) :
    decodeTree maxNodes maxDepth t.encodePreorder = .error .overMaxNodes := by
  unfold decodeTree
  have hlen : t.encodePreorder.length = t.nodeCount := RawTree.encodePreorder_length t
  have hrt := RawTree.decodePreorderFuel_roundTrip_aux.1 t [] t.encodePreorder.length (by omega)
  rw [List.append_nil] at hrt
  rw [hrt]
  have hnot : ¬ (t.nodeCount ≤ maxNodes) := by omega
  simp [hnot]

/-- Rejection theorem: decoding a valid tree whose `nodeCount ≤ maxNodes` but `depth > maxDepth`
    yields `overMaxDepth`. -/
theorem decodeTree_rejects_overMaxDepth {A : Type} (maxNodes maxDepth : Nat) (t : RawTree A)
    (hnodes : t.nodeCount ≤ maxNodes) (hover : maxDepth < t.depth) :
    decodeTree maxNodes maxDepth t.encodePreorder = .error .overMaxDepth := by
  unfold decodeTree
  have hlen : t.encodePreorder.length = t.nodeCount := RawTree.encodePreorder_length t
  have hrt := RawTree.decodePreorderFuel_roundTrip_aux.1 t [] t.encodePreorder.length (by omega)
  rw [List.append_nil] at hrt
  rw [hrt]
  have hnot : ¬ (t.depth ≤ maxDepth) := by omega
  simp [hnodes, hnot]

/-- Rejection theorem: trailing tokens after a valid encoded tree yield `trailingTokens`. -/
theorem decodeTree_rejects_trailingTokens {A : Type} (maxNodes maxDepth : Nat)
    (t : RawTree A) (extra : TreeTok A) (rest : List (TreeTok A)) :
    decodeTree maxNodes maxDepth (t.encodePreorder ++ extra :: rest) = .error .trailingTokens := by
  unfold decodeTree
  have hlen : t.nodeCount ≤ (t.encodePreorder ++ extra :: rest).length := by
    rw [List.length_append, RawTree.encodePreorder_length]; omega
  have hrt := RawTree.decodePreorderFuel_roundTrip_aux.1 t (extra :: rest) _ hlen
  rw [hrt]

/-- Rejection theorem: empty token stream yields `truncated`. -/
theorem decodeTree_rejects_empty {A : Type} (maxNodes maxDepth : Nat) :
    decodeTree (A := A) maxNodes maxDepth [] = .error .truncated := by
  simp [decodeTree, RawTree.decodePreorderFuel]

end BoundedTree

/-! ============================================================================
    7. Declarative Selection (`BestSpec`) & Approximation (`ApproxSpec`)
    ============================================================================ -/

/-- Optimization direction for `BestSpec`. -/
inductive OptDir where
  | minimize
  | maximize
  deriving DecidableEq, BEq, Repr

/-- Explicit tie-breaking policy for `BestSpec`. -/
inductive TiePolicy where
  | lexicographic
  | unique
  | any
  deriving DecidableEq, BEq, Repr

/-- Declarative selection specification (`best { x : A where feasible(x) min/max key(x) tie ... }`)
    over a proved finite domain `domain : List A`. -/
structure BestSpec (A K : Type) where
  domain   : List A
  feasible : A → Prop
  key      : A → K
  keyOrd   : DecStrictOrder K
  dir      : OptDir
  tie      : TiePolicy
  tieOrd   : DecStrictOrder A

namespace BestSpec

/-- Objective comparison (`k1` is strictly better than `k2` under `spec.dir`). -/
def betterKey {A K : Type} (spec : BestSpec A K) (k1 k2 : K) : Bool :=
  match spec.dir with
  | .minimize => spec.keyOrd.lt k1 k2
  | .maximize => spec.keyOrd.lt k2 k1

theorem betterKey_irrefl {A K : Type} (spec : BestSpec A K) (k : K) :
    spec.betterKey k k = false := by
  cases hd : spec.dir <;> simp [betterKey, hd, spec.keyOrd.irrefl]

theorem betterKey_trans {A K : Type} (spec : BestSpec A K) {a b c : K}
    (h1 : spec.betterKey a b = true) (h2 : spec.betterKey b c = true) :
    spec.betterKey a c = true := by
  cases hd : spec.dir with
  | minimize =>
    simp only [betterKey, hd] at h1 h2 ⊢
    exact spec.keyOrd.trans a b c h1 h2
  | maximize =>
    simp only [betterKey, hd] at h1 h2 ⊢
    exact spec.keyOrd.trans c b a h2 h1

theorem betterKey_asymm {A K : Type} (spec : BestSpec A K) {a b : K}
    (h : spec.betterKey a b = true) : spec.betterKey b a = false := by
  cases hd : spec.dir with
  | minimize =>
    simp only [betterKey, hd] at h ⊢
    exact spec.keyOrd.asymm h
  | maximize =>
    simp only [betterKey, hd] at h ⊢
    exact spec.keyOrd.asymm h

theorem betterKey_eq_of_not_better {A K : Type} (spec : BestSpec A K) {a b : K}
    (h1 : spec.betterKey a b = false) (h2 : spec.betterKey b a = false) : a = b := by
  cases hd : spec.dir with
  | minimize =>
    simp only [betterKey, hd] at h1 h2
    exact spec.keyOrd.eq_of_not_lt h1 h2
  | maximize =>
    simp only [betterKey, hd] at h1 h2
    exact spec.keyOrd.eq_of_not_lt h2 h1

/-- Optimality of a feasible candidate `x` over `spec.domain`. -/
def IsOptimal {A K : Type} (spec : BestSpec A K) (x : A) : Prop :=
  x ∈ spec.domain ∧
  spec.feasible x ∧
  ∀ y ∈ spec.domain, spec.feasible y → spec.betterKey (spec.key y) (spec.key x) = false

/-- Total declarative selection judgment with explicit empty-domain outcome (`none` iff
    no feasible element exists — NEVER undefined!). -/
def Satisfies {A K : Type} (spec : BestSpec A K) : Option A → Prop
  | none => ∀ x ∈ spec.domain, ¬ spec.feasible x
  | some x =>
    spec.IsOptimal x ∧
    match spec.tie with
    | .any => True
    | .unique =>
      ∀ y ∈ spec.domain, spec.feasible y → spec.key y = spec.key x → y = x
    | .lexicographic =>
      ∀ y ∈ spec.domain, spec.feasible y → spec.key y = spec.key x →
        y = x ∨ spec.tieOrd.lt x y = true

/-- Variant binding empty-domain outcome to a named rejection error `emptyErr : E`. -/
def SatisfiesNamed {A K E : Type} (emptyErr : E) (spec : BestSpec A K) : Except E A → Prop
  | .error e => e = emptyErr ∧ spec.Satisfies none
  | .ok x    => spec.Satisfies (some x)

theorem empty_iff_none {A K : Type} (spec : BestSpec A K) :
    spec.Satisfies none ↔ ∀ x ∈ spec.domain, ¬ spec.feasible x := Iff.rfl

theorem some_is_optimal {A K : Type} {spec : BestSpec A K} {x : A}
    (h : spec.Satisfies (some x)) : spec.IsOptimal x := h.1

/-- Uniqueness theorem under `TiePolicy.unique`: at most one winner can satisfy `spec`. -/
theorem unique_determines_winner {A K : Type} {spec : BestSpec A K}
    (htie : spec.tie = .unique) {x y : A}
    (hx : spec.Satisfies (some x)) (hy : spec.Satisfies (some y)) : x = y := by
  have hnotxy : spec.betterKey (spec.key x) (spec.key y) = false :=
    hy.1.2.2 x hx.1.1 hx.1.2.1
  have hnotyx : spec.betterKey (spec.key y) (spec.key x) = false :=
    hx.1.2.2 y hy.1.1 hy.1.2.1
  have hkeq : spec.key y = spec.key x :=
    spec.betterKey_eq_of_not_better hnotyx hnotxy
  have hu := hx.2
  rw [htie] at hu
  exact (hu y hy.1.1 hy.1.2.1 hkeq).symm

/-- Uniqueness theorem under `TiePolicy.lexicographic`: lexicographic tie-breaking uniquely
    determines the winner! -/
theorem lex_determines_winner {A K : Type} {spec : BestSpec A K}
    (htie : spec.tie = .lexicographic) {x y : A}
    (hx : spec.Satisfies (some x)) (hy : spec.Satisfies (some y)) : x = y := by
  have hnotxy : spec.betterKey (spec.key x) (spec.key y) = false :=
    hy.1.2.2 x hx.1.1 hx.1.2.1
  have hnotyx : spec.betterKey (spec.key y) (spec.key x) = false :=
    hx.1.2.2 y hy.1.1 hy.1.2.1
  have hkeq : spec.key y = spec.key x :=
    spec.betterKey_eq_of_not_better hnotyx hnotxy
  have hlx := hx.2
  have hly := hy.2
  rw [htie] at hlx hly
  rcases hlx y hy.1.1 hy.1.2.1 hkeq with rfl | hltXY
  · rfl
  · rcases hly x hx.1.1 hx.1.2.1 hkeq.symm with rfl | hltYX
    · rfl
    · have hcontra := spec.tieOrd.asymm hltXY
      rw [hltYX] at hcontra
      cases hcontra

/-- Combined strict preference: `a` strictly beats `b` on `(key, tieOrd)`. -/
def beatsLex {A K : Type} (spec : BestSpec A K) (a b : A) : Bool :=
  spec.betterKey (spec.key a) (spec.key b) ||
    (!spec.betterKey (spec.key b) (spec.key a) && spec.tieOrd.lt a b)

theorem beatsLex_trans {A K : Type} (spec : BestSpec A K) {a b c : A}
    (hab : spec.beatsLex a b = true) (hbc : spec.beatsLex b c = true) :
    spec.beatsLex a c = true := by
  unfold beatsLex at hab hbc ⊢
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hab hbc ⊢
  rcases hab with h1 | ⟨h1n, h2⟩
  · rcases hbc with h3 | ⟨h3n, _⟩
    · left; exact spec.betterKey_trans h1 h3
    · cases hkb : spec.betterKey (spec.key b) (spec.key c) with
      | true => left; exact spec.betterKey_trans h1 hkb
      | false =>
        have heq := spec.betterKey_eq_of_not_better hkb h3n
        rw [← heq]; left; exact h1
  · rcases hbc with h3 | ⟨h3n, h4⟩
    · cases hka : spec.betterKey (spec.key a) (spec.key b) with
      | true => left; exact spec.betterKey_trans hka h3
      | false =>
        have heq := spec.betterKey_eq_of_not_better hka h1n
        rw [heq]; left; exact h3
    · cases hka : spec.betterKey (spec.key a) (spec.key b) with
      | true =>
        cases hkb : spec.betterKey (spec.key b) (spec.key c) with
        | true => left; exact spec.betterKey_trans hka hkb
        | false =>
          have heq := spec.betterKey_eq_of_not_better hkb h3n
          rw [← heq]; left; exact hka
      | false =>
        have heq1 := spec.betterKey_eq_of_not_better hka h1n
        cases hkb : spec.betterKey (spec.key b) (spec.key c) with
        | true => rw [heq1]; left; exact hkb
        | false =>
          have heq2 := spec.betterKey_eq_of_not_better hkb h3n
          rw [heq1, heq2]
          right
          exact ⟨spec.betterKey_irrefl _, spec.tieOrd.trans a b c h2 h4⟩

/-- Computable lexicographic best-element fold over a list of feasible candidates. -/
def pickBestLex {A K : Type} (spec : BestSpec A K) : List A → Option A
  | [] => none
  | x :: xs =>
    match pickBestLex spec xs with
    | none => some x
    | some best => if spec.beatsLex x best then some x else some best

private theorem pickBestLex_none_iff {A K : Type} (spec : BestSpec A K) (xs : List A) :
    pickBestLex spec xs = none ↔ xs = [] := by
  cases xs with
  | nil => simp [pickBestLex]
  | cons x rest =>
    unfold pickBestLex
    cases pickBestLex spec rest <;> simp
    split <;> simp

private theorem pickBestLex_mem_and_opt {A K : Type} (spec : BestSpec A K) :
    ∀ {xs : List A} {w : A}, pickBestLex spec xs = some w →
      w ∈ xs ∧ ∀ y ∈ xs, y = w ∨ spec.beatsLex w y = true
  | [], _, h => by cases h
  | x :: rest, w, h => by
    unfold pickBestLex at h
    cases hrec : pickBestLex spec rest with
    | none =>
      rw [hrec] at h
      simp only [Option.some.injEq] at h
      subst h
      have hnil : rest = [] := (pickBestLex_none_iff spec rest).mp hrec
      subst hnil
      exact ⟨List.Mem.head _, fun y hy => by simp at hy; exact Or.inl hy⟩
    | some b =>
      rw [hrec] at h
      obtain ⟨hbMem, hbBest⟩ := pickBestLex_mem_and_opt spec hrec
      by_cases hxb : spec.beatsLex x b = true
      · simp only [hxb, ↓reduceIte, Option.some.injEq] at h
        subst h
        refine ⟨List.Mem.head _, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hyRest
        · left; rfl
        · rcases hbBest y hyRest with rfl | hby
          · right; exact hxb
          · right; exact spec.beatsLex_trans hxb hby
      · have hxbf : spec.beatsLex x b = false := Bool.eq_false_iff.mpr hxb
        simp only [hxbf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
        subst h
        refine ⟨List.Mem.tail _ hbMem, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hyRest
        · by_cases hyeq : y = b
          · left; exact hyeq
          · right
            unfold beatsLex at hxbf ⊢
            simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, Bool.not_eq_false'] at hxbf
            rcases hxbf with ⟨h1, h2⟩
            cases hby : spec.betterKey (spec.key b) (spec.key y) with
            | true => simp
            | false =>
              rcases spec.tieOrd.trichotomy y b with hlt | heq | hgt
              · rcases h2 with h2' | h2'
                · rw [hby] at h2'; cases h2'
                · rw [hlt] at h2'; cases h2'
              · exact absurd heq hyeq
              · simp [h1, hgt]
        · exact hbBest y hyRest

/-- Computable solver for decidable `BestSpec` with `TiePolicy.lexicographic`. -/
def computeLex {A K : Type} (spec : BestSpec A K) (feasBool : A → Bool) : Option A :=
  pickBestLex spec (spec.domain.filter feasBool)

/-- Soundness of `computeLex`: whenever `feasBool` reflects `spec.feasible` and
    `spec.tie = .lexicographic`, `computeLex` satisfies `spec.Satisfies`! -/
theorem computeLex_satisfies {A K : Type} (spec : BestSpec A K) (feasBool : A → Bool)
    (htie : spec.tie = .lexicographic)
    (hfeas : ∀ a, feasBool a = true ↔ spec.feasible a) :
    spec.Satisfies (spec.computeLex feasBool) := by
  unfold computeLex
  cases hp : pickBestLex spec (spec.domain.filter feasBool) with
  | none =>
    intro x hx hfx
    have hnil := (pickBestLex_none_iff spec _).mp hp
    have hmem : x ∈ spec.domain.filter feasBool :=
      List.mem_filter.mpr ⟨hx, (hfeas x).mpr hfx⟩
    rw [hnil] at hmem
    cases hmem
  | some w =>
    obtain ⟨hwFilt, hwBeats⟩ := pickBestLex_mem_and_opt spec hp
    have ⟨hwDom, hwFeasB⟩ := List.mem_filter.mp hwFilt
    have hwFeas := (hfeas w).mp hwFeasB
    refine ⟨⟨hwDom, hwFeas, ?_⟩, ?_⟩
    · intro y hyDom hyFeas
      have hyFilt : y ∈ spec.domain.filter feasBool :=
        List.mem_filter.mpr ⟨hyDom, (hfeas y).mpr hyFeas⟩
      rcases hwBeats y hyFilt with rfl | hbw
      · exact spec.betterKey_irrefl _
      · unfold beatsLex at hbw
        simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hbw
        rcases hbw with hlt | ⟨hnot, _⟩
        · exact spec.betterKey_asymm hlt
        · exact hnot
    · rw [htie]
      intro y hyDom hyFeas hkeq
      have hyFilt : y ∈ spec.domain.filter feasBool :=
        List.mem_filter.mpr ⟨hyDom, (hfeas y).mpr hyFeas⟩
      rcases hwBeats y hyFilt with rfl | hbw
      · left; rfl
      · unfold beatsLex at hbw
        rw [hkeq, spec.betterKey_irrefl] at hbw
        simp only [Bool.false_or, Bool.not_false, Bool.true_and] at hbw
        right; exact hbw

end BestSpec

/-- Behavioral approximation specification (`ensure feasible(r) ∧ cost(r) ≤ ratio * optimum`)
    over an explicit nonempty, nonnegative finite minimization domain.
    Purely behavioral (`BehaviorId`): contains zero deployment step/cost budgets (`DeployId`). -/
structure ApproxSpec (A : Type) where
  domain     : List A
  feasible   : A → Prop
  cost       : A → CanonRat
  ratio      : CanonRat
  ratioGeOne : CanonRat.le CanonRat.one ratio
  nonEmpty   : ∃ x ∈ domain, feasible x
  nonNeg     : ∀ x ∈ domain, feasible x → CanonRat.le CanonRat.zero (cost x)

namespace ApproxSpec

/-- Behavioral approximation satisfaction predicate. -/
def Satisfies {A : Type} (spec : ApproxSpec A) (res : A) : Prop :=
  res ∈ spec.domain ∧
  spec.feasible res ∧
  ∃ opt ∈ spec.domain,
    spec.feasible opt ∧
    (∀ y ∈ spec.domain, spec.feasible y → CanonRat.le (spec.cost opt) (spec.cost y)) ∧
    CanonRat.le (spec.cost res) (CanonRat.mul spec.ratio (spec.cost opt))

/-- Any exact optimal feasible solution automatically satisfies any `ApproxSpec` with `ratio ≥ 1`. -/
theorem optimal_satisfies {A : Type} (spec : ApproxSpec A) {opt : A}
    (hdom : opt ∈ spec.domain) (hfeas : spec.feasible opt)
    (hopt : ∀ y ∈ spec.domain, spec.feasible y → CanonRat.le (spec.cost opt) (spec.cost y)) :
    spec.Satisfies opt :=
  ⟨hdom, hfeas, opt, hdom, hfeas, hopt,
    CanonRat.le_mul_of_ge_one spec.ratioGeOne (spec.nonNeg opt hdom hfeas)⟩

end ApproxSpec

/-! ============================================================================
    8. Reflection Stratification Preservation (Bridge to `HyperProbReflect`)
    ============================================================================ -/

/-- Strict reflection stratification discipline: quoting or evaluating satisfaction of a
    `Spec<innerLevel>` from `outerLevel` requires strict level descent `innerLevel < outerLevel`. -/
def StratValid (innerLevel outerLevel : StratLevel) : Prop :=
  innerLevel < outerLevel

/-- Behavior-only stratified quotation reference (excludes `DeployId` and step budgets). -/
structure StratifiedQuoteRef (outerLevel : StratLevel) where
  innerLevel   : StratLevel
  quoted       : QuotedSpec innerLevel
  stratOk      : StratValid innerLevel outerLevel
  behaviorOnly : Bool := true

/-- Self-quotation / same-level satisfaction is mathematically impossible! -/
theorem stratValid_irrefl (L : StratLevel) : ¬ StratValid L L :=
  Nat.lt_irrefl L

theorem stratValid_asymm {L1 L2 : StratLevel} (h : StratValid L1 L2) : ¬ StratValid L2 L1 :=
  Nat.not_lt.mpr (Nat.le_of_lt h)

theorem stratValid_trans {L1 L2 L3 : StratLevel}
    (h1 : StratValid L1 L2) (h2 : StratValid L2 L3) : StratValid L1 L3 :=
  Nat.lt_trans h1 h2

/-- Object-level (`L = 0`) specifications can never quote any inner specification. -/
theorem stratValid_zero_impossible (L : StratLevel) : ¬ StratValid L 0 :=
  Nat.not_lt_zero L

/-- Bridge to `WrelaCore.Core.HyperProbReflect.quotedSpec_no_self_level`:
    no `QuotedSpec L` can contain itself directly or transitively. -/
theorem stratified_no_self_quotation {L : StratLevel} (q : QuotedSpec L) :
    ¬ QuotedSubterm q q :=
  quotedSpec_no_self_level q

end WrelaCore.Core.BoundedValues
