/-
  Wrela.Isa.IsingPbit: Audited, zero-dependency, float-free exact integer & exact-rational
  Ising Hamiltonian and Stoquastic Trotterized Transverse-Field p-bit model.

  Provides:
  - Exact integer spins (`Spin`, `spinVal : Bool → Int`) and symmetric zero-diagonal
    `IsingHamiltonian n` with exact integer `isingEnergy` and exact single-flip delta.
  - Exact rational (`ExactRat`, ZERO IEEE-754 floats) Stoquastic Trotterized
    Transverse-Field Ising Model (`TrotterState P n`, `trotterEnergy`, deterministic
    `EntropyTape`-driven Glauber/Metropolis + worldline cluster-flip `trotterStep`).
  - Verified classical guard (`verifiedGuard`, `guardedCommit`, `guardedTrotterSearch`)
    wrapping arbitrary untrusted/chaotic/undervolted/Hogwild p-bit proposals with proved
    `guarded_pbit_soundness` and RV64 verifier bridge (`rv64_guard_bridge_soundness`).
  - Proved Ground-State Equivalence Theorems:
    * `maxCut_ising_ground_state_equiv` (+ `.wrela` `PureSpecDef` bridge `maxCut_wrela_spec_equiv`)
    * `exactSat_ising_ground_state_equiv` (+ `.wrela` `PureSpecDef` bridge `exactSat_wrela_spec_equiv`)
-/
import Wrela.Isa.Rv64
import Wrela.Semantics

namespace Wrela.Isa.IsingPbit

open Wrela.Isa.Rv64
open Wrela.Semantics

/-! ## Exact Float-Free Rational Arithmetic (`ExactRat`) -/

/-- Exact rational number `num / den` with strictly positive denominator (zero IEEE-754 floats). -/
structure ExactRat where
  num    : Int
  den    : Nat
  denPos : 0 < den

/-- Embed an exact integer as an `ExactRat` with denominator `1`. -/
def ExactRat.ofInt (z : Int) : ExactRat :=
  { num := z, den := 1, denPos := Nat.zero_lt_one }

/-- Exact rational addition. -/
def ExactRat.add (a b : ExactRat) : ExactRat :=
  { num    := a.num * (b.den : Int) + b.num * (a.den : Int)
    den    := a.den * b.den
    denPos := Nat.mul_pos a.denPos b.denPos }

/-- Exact rational negation. -/
def ExactRat.neg (a : ExactRat) : ExactRat :=
  { num := -a.num, den := a.den, denPos := a.denPos }

/-- Exact rational subtraction. -/
def ExactRat.sub (a b : ExactRat) : ExactRat :=
  ExactRat.add a (ExactRat.neg b)

/-- Exact rational multiplication. -/
def ExactRat.mul (a b : ExactRat) : ExactRat :=
  { num    := a.num * b.num
    den    := a.den * b.den
    denPos := Nat.mul_pos a.denPos b.denPos }

/-- Exact rational order `a ≤ b` via cross-multiplication (`a.num * b.den ≤ b.num * a.den`). -/
def ExactRat.le (a b : ExactRat) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

/-- Exact rational equivalence `a == b` (`a.num * b.den = b.num * a.den`). -/
def ExactRat.equiv (a b : ExactRat) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

theorem ExactRat.le_refl (a : ExactRat) : a.le a :=
  Int.le_refl _

theorem ExactRat.le_trans {a b c : ExactRat} (hab : a.le b) (hbc : b.le c) : a.le c := by
  unfold ExactRat.le at *
  have ha : (0 : Int) < (a.den : Int) := by have := a.denPos; omega
  have hb : (0 : Int) < (b.den : Int) := by have := b.denPos; omega
  have hc : (0 : Int) < (c.den : Int) := by have := c.denPos; omega
  have h1 : a.num * (b.den : Int) * (c.den : Int) ≤ b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt hc)
  have h2 : b.num * (c.den : Int) * (a.den : Int) ≤ c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hbc (Int.le_of_lt ha)
  have hmid : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
  have h3 : a.num * (b.den : Int) * (c.den : Int) ≤ c.num * (b.den : Int) * (a.den : Int) :=
    Int.le_trans h1 (hmid ▸ h2)
  have hL : a.num * (b.den : Int) * (c.den : Int) = (a.num * (c.den : Int)) * (b.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (c.den : Int), ← Int.mul_assoc]
  have hR : c.num * (b.den : Int) * (a.den : Int) = (c.num * (a.den : Int)) * (b.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int), ← Int.mul_assoc]
  rw [hL, hR] at h3
  exact Int.le_of_mul_le_mul_right h3 hb

theorem ExactRat.ofInt_le_iff (x y : Int) :
    (ExactRat.ofInt x).le (ExactRat.ofInt y) ↔ x ≤ y := by
  simp [ExactRat.le, ExactRat.ofInt]

/-! ## Exact Integer Finite Sums (`sumInt`, `sumPairs`) -/

/-- Exact integer sum `∑_{k=0}^{m-1} f k`. -/
def sumInt : Nat → (Nat → Int) → Int
  | 0,     _ => 0
  | k + 1, f => sumInt k f + f k

/-- Exact integer sum over strictly ordered pairs `0 ≤ i < j < n`. -/
def sumPairs (n : Nat) (f : Nat → Nat → Int) : Int :=
  sumInt n (fun j => sumInt j (fun i => f i j))

theorem sumInt_zero_fn (m : Nat) (f : Nat → Int) (h : ∀ k, k < m → f k = 0) :
    sumInt m f = 0 := by
  induction m with
  | zero => rfl
  | succ k ih =>
    unfold sumInt
    rw [ih (fun j hj => h j (by omega)), h k (Nat.lt_succ_self k)]
    rfl

theorem sumInt_congr (m : Nat) (f g : Nat → Int) (h : ∀ k, k < m → f k = g k) :
    sumInt m f = sumInt m g := by
  induction m with
  | zero => rfl
  | succ k ih =>
    unfold sumInt
    rw [ih (fun j hj => h j (by omega)), h k (Nat.lt_succ_self k)]

theorem sumInt_add (m : Nat) (f g : Nat → Int) :
    sumInt m (fun k => f k + g k) = sumInt m f + sumInt m g := by
  induction m with
  | zero => rfl
  | succ k ih =>
    unfold sumInt
    dsimp only
    rw [ih]
    omega

theorem sumInt_sub (m : Nat) (f g : Nat → Int) :
    sumInt m (fun k => f k - g k) = sumInt m f - sumInt m g := by
  induction m with
  | zero => rfl
  | succ k ih =>
    unfold sumInt
    dsimp only
    rw [ih]
    omega

theorem sumInt_neg (m : Nat) (f : Nat → Int) :
    sumInt m (fun k => -f k) = -sumInt m f := by
  induction m with
  | zero => rfl
  | succ k ih =>
    unfold sumInt
    dsimp only
    rw [ih]
    omega

theorem sumInt_mul_left (m : Nat) (c : Int) (f : Nat → Int) :
    sumInt m (fun k => c * f k) = c * sumInt m f := by
  induction m with
  | zero => simp [sumInt]
  | succ k ih =>
    unfold sumInt
    rw [ih, Int.mul_add]

theorem sumInt_const (m : Nat) (c : Int) :
    sumInt m (fun _ => c) = (m : Int) * c := by
  induction m with
  | zero => simp [sumInt]
  | succ k ih =>
    unfold sumInt
    rw [ih, Int.natCast_succ, Int.add_mul, Int.one_mul]

theorem sumInt_le_sumInt (m : Nat) (f g : Nat → Int) (h : ∀ k, k < m → f k ≤ g k) :
    sumInt m f ≤ sumInt m g := by
  induction m with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    unfold sumInt
    have h1 := ih (fun j hj => h j (by omega))
    have h2 := h k (Nat.lt_succ_self k)
    omega

theorem sumInt_nonneg (m : Nat) (f : Nat → Int) (h : ∀ k, k < m → 0 ≤ f k) :
    0 ≤ sumInt m f := by
  have h0 : sumInt m (fun _ => 0) = 0 := sumInt_zero_fn m _ (fun _ _ => rfl)
  rw [← h0]
  exact sumInt_le_sumInt m _ f h

theorem sumInt_single (m idx : Nat) (f : Nat → Int) (hidx : idx < m)
    (hzero : ∀ k, k < m → k ≠ idx → f k = 0) :
    sumInt m f = f idx := by
  induction m with
  | zero => omega
  | succ k ih =>
    unfold sumInt
    by_cases heq : k = idx
    · subst heq
      have hprev : sumInt k f = 0 := sumInt_zero_fn k f (fun j hj => hzero j (by omega) (by omega))
      rw [hprev, Int.zero_add]
    · have hfk : f k = 0 := hzero k (Nat.lt_succ_self k) heq
      rw [hfk, Int.add_zero]
      exact ih (by omega) (fun j hj hne => hzero j (by omega) hne)

theorem sumPairs_zero_fn (n : Nat) (f : Nat → Nat → Int)
    (h : ∀ i j, i < j → j < n → f i j = 0) :
    sumPairs n f = 0 := by
  unfold sumPairs
  exact sumInt_zero_fn n _ (fun j hj => sumInt_zero_fn j _ (fun i hi => h i j hi hj))

theorem sumPairs_congr (n : Nat) (f g : Nat → Nat → Int)
    (h : ∀ i j, i < j → j < n → f i j = g i j) :
    sumPairs n f = sumPairs n g := by
  unfold sumPairs
  exact sumInt_congr n _ _ (fun j hj => sumInt_congr j _ _ (fun i hi => h i j hi hj))

theorem sumPairs_add (n : Nat) (f g : Nat → Nat → Int) :
    sumPairs n (fun i j => f i j + g i j) = sumPairs n f + sumPairs n g := by
  unfold sumPairs
  rw [← sumInt_add]
  exact sumInt_congr n _ _ (fun j _ => sumInt_add j _ _)

theorem sumPairs_sub (n : Nat) (f g : Nat → Nat → Int) :
    sumPairs n (fun i j => f i j - g i j) = sumPairs n f - sumPairs n g := by
  unfold sumPairs
  rw [← sumInt_sub]
  exact sumInt_congr n _ _ (fun j _ => sumInt_sub j _ _)

theorem sumPairs_neg (n : Nat) (f : Nat → Nat → Int) :
    sumPairs n (fun i j => -f i j) = -sumPairs n f := by
  unfold sumPairs
  rw [← sumInt_neg]
  exact sumInt_congr n _ _ (fun j _ => sumInt_neg j _)

theorem sumPairs_mul_left (n : Nat) (c : Int) (f : Nat → Nat → Int) :
    sumPairs n (fun i j => c * f i j) = c * sumPairs n f := by
  unfold sumPairs
  rw [← sumInt_mul_left]
  exact sumInt_congr n _ _ (fun j _ => sumInt_mul_left j c _)

theorem sumPairs_single (n i0 j0 : Nat) (f : Nat → Nat → Int)
    (hij : i0 < j0) (hj : j0 < n)
    (hzero : ∀ i j, i < j → j < n → (i ≠ i0 ∨ j ≠ j0) → f i j = 0) :
    sumPairs n f = f i0 j0 := by
  unfold sumPairs
  rw [sumInt_single n j0 _ hj]
  · exact sumInt_single j0 i0 _ hij (fun i hi hne => hzero i j0 hi hj (Or.inl hne))
  · intro j hjn hne
    exact sumInt_zero_fn j _ (fun i hi => hzero i j hi hjn (Or.inr hne))

/-! ## Binary Spins, Configurations, and Wrela Word Encoding -/

/-- Classical Ising spin restricted to `{-1, +1}`. -/
def Spin := { z : Int // z = -1 ∨ z = 1 }

/-- Canonical map from boolean bit to integer spin (`true ↦ +1`, `false ↦ -1`). -/
def spinVal (b : Bool) : Int :=
  if b then 1 else -1

/-- Convert a boolean bit into a `Spin` in `{-1, +1}`. -/
def spinOfBool (b : Bool) : Spin :=
  ⟨spinVal b, by cases b <;> simp [spinVal]⟩

/-- Convert a `Spin` back into a boolean bit (`+1 ↦ true`, `-1 ↦ false`). -/
def boolOfSpin (s : Spin) : Bool :=
  decide (s.val = 1)

@[simp]
theorem boolOfSpin_spinOfBool (b : Bool) : boolOfSpin (spinOfBool b) = b := by
  cases b <;> rfl

@[simp]
theorem spinOfBool_boolOfSpin (s : Spin) : spinOfBool (boolOfSpin s) = s := by
  rcases s with ⟨v, hv⟩
  rcases hv with rfl | rfl <;> rfl

@[simp]
theorem spinVal_sq (b : Bool) : spinVal b * spinVal b = 1 := by
  cases b <;> rfl

@[simp]
theorem spinVal_not (b : Bool) : spinVal (!b) = -spinVal b := by
  cases b <;> rfl

theorem spinVal_mul_eq (a b : Bool) :
    spinVal a * spinVal b = if a = b then 1 else -1 := by
  cases a <;> cases b <;> rfl

theorem spinVal_mul_le_one (a b : Bool) : spinVal a * spinVal b ≤ 1 := by
  cases a <;> cases b <;> decide

/-- Spin configuration of `n` binary Ising variables. -/
abbrev SpinConfig (n : Nat) := Fin n → Bool

/-- Lookup spin `i` in `{-1, +1}` (or `0` if out of bounds). -/
def spinAt {n : Nat} (s : SpinConfig n) (i : Nat) : Int :=
  if h : i < n then spinVal (s ⟨i, h⟩) else 0

@[simp]
theorem spinAt_lt {n : Nat} (s : SpinConfig n) (i : Nat) (h : i < n) :
    spinAt s i = spinVal (s ⟨i, h⟩) := by
  simp [spinAt, h]

/-- Flip spin `idx` in configuration `s`. -/
def flipSpin {n : Nat} (s : SpinConfig n) (idx : Fin n) : SpinConfig n :=
  fun j => if j = idx then !(s j) else s j

@[simp]
theorem flipSpin_involutive {n : Nat} (s : SpinConfig n) (idx : Fin n) :
    flipSpin (flipSpin s idx) idx = s := by
  funext j
  unfold flipSpin
  by_cases h : j = idx
  · subst h; simp
  · simp [h]

private theorem spinAt_flip {n : Nat} (s : SpinConfig n) (idx : Fin n) (i : Nat) (hi : i < n) :
    spinAt (flipSpin s idx) i = if i = idx.val then -spinAt s i else spinAt s i := by
  rw [spinAt_lt _ i hi, spinAt_lt _ i hi]
  unfold flipSpin
  by_cases h : i = idx.val
  · simp [h]
  · simp [h, Fin.ext_iff]

/-- Encode a `SpinConfig n` as a canonical Wrela `List U64` of length `n` (`true ↦ 1#64`, `false ↦ 0#64`). -/
def spinConfigToWordsAux {n : Nat} (s : SpinConfig n) : Nat → List U64
  | 0     => []
  | k + 1 =>
    spinConfigToWordsAux s k ++
      [if h : k < n then (if s ⟨k, h⟩ then 1#64 else 0#64) else 0#64]

def spinConfigToWords {n : Nat} (s : SpinConfig n) : List U64 :=
  spinConfigToWordsAux s n

private theorem spinConfigToWordsAux_length {n : Nat} (s : SpinConfig n) :
    ∀ k : Nat, (spinConfigToWordsAux s k).length = k
  | 0 => rfl
  | k + 1 => by
    unfold spinConfigToWordsAux
    rw [List.length_append, spinConfigToWordsAux_length s k]
    rfl

@[simp]
theorem spinConfigToWords_length {n : Nat} (s : SpinConfig n) :
    (spinConfigToWords s).length = n :=
  spinConfigToWordsAux_length s n

private theorem spinConfigToWordsAux_getD {n : Nat} (s : SpinConfig n) (idx : Nat) :
    ∀ k : Nat,
      (spinConfigToWordsAux s k).getD idx 0#64 =
        if idx < k then
          if h : idx < n then (if s ⟨idx, h⟩ then 1#64 else 0#64) else 0#64
        else 0#64
  | 0 => by simp [spinConfigToWordsAux]
  | k + 1 => by
    unfold spinConfigToWordsAux
    have hlen : (spinConfigToWordsAux s k).length = k := spinConfigToWordsAux_length s k
    simp only [List.getD_eq_getElem?_getD]
    by_cases hlt : idx < k
    · rw [List.getElem?_append_left (by omega)]
      have ih := spinConfigToWordsAux_getD s idx k
      simp only [List.getD_eq_getElem?_getD] at ih
      rw [ih]
      have hlt1 : idx < k + 1 := by omega
      simp [hlt, hlt1]
    · by_cases heq : idx = k
      · subst heq
        rw [List.getElem?_append_right (by omega)]
        simp [hlen]
      · rw [List.getElem?_append_right (by omega)]
        have hgt : idx - (spinConfigToWordsAux s k).length ≥ 1 := by omega
        have hnone : ([if h : k < n then if s ⟨k, h⟩ then 1#64 else 0#64 else 0#64] : List U64)[idx - (spinConfigToWordsAux s k).length]? = none :=
          List.getElem?_eq_none (by simp; omega)
        rw [hnone]
        have hnlt : ¬ (idx < k + 1) := by omega
        simp [hnlt]

@[simp]
theorem spinConfigToWords_getD {n : Nat} (s : SpinConfig n) (i : Fin n) :
    (spinConfigToWords s).getD i.val 0#64 = if s i then 1#64 else 0#64 := by
  unfold spinConfigToWords
  rw [spinConfigToWordsAux_getD s i.val n]
  simp [i.isLt]

/-! ## Classical Ising Hamiltonian & Exact Energy Algebra -/

/-- Exact integer Ising Hamiltonian over `n` spins with symmetric, zero-diagonal coupling
    matrix `J` and local fields `h`. -/
structure IsingHamiltonian (n : Nat) where
  J        : Nat → Nat → Int
  h        : Nat → Int
  symm     : ∀ i j, i < n → j < n → J i j = J j i
  zeroDiag : ∀ i, i < n → J i i = 0

/-- Zero Ising Hamiltonian (`J = 0`, `h = 0`). -/
def IsingHamiltonian.zero (n : Nat) : IsingHamiltonian n :=
  { J := fun _ _ => 0, h := fun _ => 0, symm := fun _ _ _ _ => rfl, zeroDiag := fun _ _ => rfl }

/-- Superposition (component-wise sum) of two Ising Hamiltonians on `n` spins. -/
def IsingHamiltonian.add {n : Nat} (H1 H2 : IsingHamiltonian n) : IsingHamiltonian n :=
  { J := fun i j => H1.J i j + H2.J i j
    h := fun i => H1.h i + H2.h i
    symm := fun i j hi hj => by rw [H1.symm i j hi hj, H2.symm i j hi hj]
    zeroDiag := fun i hi => by rw [H1.zeroDiag i hi, H2.zeroDiag i hi]; rfl }

/-- Exact integer classical Ising energy:
    `E(s) = - ∑_{0 ≤ i < j < n} J_{ij} s_i s_j - ∑_{0 ≤ i < n} h_i s_i`. -/
def isingEnergy {n : Nat} (H : IsingHamiltonian n) (s : SpinConfig n) : Int :=
  -sumPairs n (fun i j => H.J i j * spinAt s i * spinAt s j) -
   sumInt n (fun i => H.h i * spinAt s i)

/-- Effective local field acting on spin `i`: `h_eff(i) = ∑_{j=0}^{n-1} J_{ij} s_j + h_i`. -/
def localField {n : Nat} (H : IsingHamiltonian n) (s : SpinConfig n) (i : Fin n) : Int :=
  sumInt n (fun j => H.J i.val j * spinAt s j) + H.h i.val

/-- Ground-state optimality predicate: `s` minimizes `isingEnergy H` over all `SpinConfig n`. -/
def isGroundState {n : Nat} (H : IsingHamiltonian n) (s : SpinConfig n) : Prop :=
  ∀ s' : SpinConfig n, isingEnergy H s ≤ isingEnergy H s'

@[simp]
theorem isingEnergy_zero {n : Nat} (s : SpinConfig n) :
    isingEnergy (IsingHamiltonian.zero n) s = 0 := by
  unfold isingEnergy IsingHamiltonian.zero
  have hp : sumPairs n (fun i j => (0 : Int) * spinAt s i * spinAt s j) = 0 :=
    sumPairs_zero_fn n _ (fun _ _ _ _ => by simp)
  have hl : sumInt n (fun i => (0 : Int) * spinAt s i) = 0 :=
    sumInt_zero_fn n _ (fun _ _ => by simp)
  rw [hp, hl]
  rfl

theorem isingEnergy_add {n : Nat} (H1 H2 : IsingHamiltonian n) (s : SpinConfig n) :
    isingEnergy (H1.add H2) s = isingEnergy H1 s + isingEnergy H2 s := by
  unfold isingEnergy IsingHamiltonian.add
  have hp : sumPairs n (fun i j => (H1.J i j + H2.J i j) * spinAt s i * spinAt s j) =
      sumPairs n (fun i j => H1.J i j * spinAt s i * spinAt s j) +
      sumPairs n (fun i j => H2.J i j * spinAt s i * spinAt s j) := by
    rw [← sumPairs_add]
    exact sumPairs_congr n _ _ (fun i j _ _ => by
      rw [Int.add_mul, Int.add_mul])
  have hl : sumInt n (fun i => (H1.h i + H2.h i) * spinAt s i) =
      sumInt n (fun i => H1.h i * spinAt s i) +
      sumInt n (fun i => H2.h i * spinAt s i) := by
    rw [← sumInt_add]
    exact sumInt_congr n _ _ (fun i _ => Int.add_mul _ _ _)
  rw [hp, hl]
  omega

private theorem sumInt_split_at (n k : Nat) (hk : k < n) (f : Nat → Int) :
    sumInt n f =
      sumInt k f + f k +
      sumInt n (fun j => if k < j then f j else 0) := by
  induction n with
  | zero => omega
  | succ m ih =>
    change sumInt m f + f m =
      sumInt k f + f k +
      (sumInt m (fun j => if k < j then f j else 0) + (if k < m then f m else 0))
    by_cases hm : m = k
    · subst hm
      have hz : sumInt m (fun j => if m < j then f j else 0) = 0 :=
        sumInt_zero_fn m _ (fun j hj => by
          have hn : ¬ (m < j) := by omega
          simp [hn])
      have hmn : ¬ (m < m) := Nat.lt_irrefl m
      simp [hz, hmn]
    · have hkm : k < m := by omega
      rw [ih hkm]
      simp [hkm]
      omega

/-- Exact single-spin-flip energy delta theorem:
    `E(flipSpin s i) - E(s) = 2 * spinVal (s i) * localField H s i`. -/
theorem isingEnergy_flip {n : Nat} (H : IsingHamiltonian n) (s : SpinConfig n) (idx : Fin n) :
    isingEnergy H (flipSpin s idx) - isingEnergy H s =
      2 * spinVal (s idx) * localField H s idx := by
  unfold isingEnergy localField
  let s' := flipSpin s idx
  -- Linear field contribution
  have hlin :
      (-sumInt n (fun i => H.h i * spinAt s' i)) - (-sumInt n (fun i => H.h i * spinAt s i)) =
        2 * spinVal (s idx) * H.h idx.val := by
    have hdiff : sumInt n (fun i => H.h i * spinAt s i) - sumInt n (fun i => H.h i * spinAt s' i) =
        sumInt n (fun i => H.h i * spinAt s i - H.h i * spinAt s' i) :=
      (sumInt_sub n _ _).symm
    have hsingle : sumInt n (fun i => H.h i * spinAt s i - H.h i * spinAt s' i) =
        H.h idx.val * spinAt s idx.val - H.h idx.val * spinAt s' idx.val := by
      apply sumInt_single n idx.val _ idx.isLt
      intro k hk hne
      have hsf := spinAt_flip s idx k hk
      simp [s', hsf, hne]
    have hidx_flip : spinAt s' idx.val = -spinAt s idx.val := by
      have hsf := spinAt_flip s idx idx.val idx.isLt
      simpa [s'] using hsf
    have hidx_at : spinAt s idx.val = spinVal (s idx) := spinAt_lt s idx.val idx.isLt
    have hcalc : H.h idx.val * spinVal (s idx) - H.h idx.val * (-spinVal (s idx)) =
        2 * spinVal (s idx) * H.h idx.val := by
      rw [Int.mul_neg, Int.sub_neg, Int.mul_comm (H.h idx.val) (spinVal (s idx)), Int.mul_assoc]
      omega
    rw [hidx_flip, hidx_at] at hsingle
    omega
  -- Quadratic coupling contribution
  have hquad :
      (-sumPairs n (fun i j => H.J i j * spinAt s' i * spinAt s' j)) -
      (-sumPairs n (fun i j => H.J i j * spinAt s i * spinAt s j)) =
        2 * spinVal (s idx) * sumInt n (fun j => H.J idx.val j * spinAt s j) := by
    have hsub :
        sumPairs n (fun i j => H.J i j * spinAt s i * spinAt s j) -
        sumPairs n (fun i j => H.J i j * spinAt s' i * spinAt s' j) =
        sumPairs n (fun i j =>
          H.J i j * spinAt s i * spinAt s j - H.J i j * spinAt s' i * spinAt s' j) :=
      (sumPairs_sub n _ _).symm
    let g : Nat → Int := fun j =>
      sumInt j (fun i => H.J i j * spinAt s i * spinAt s j - H.J i j * spinAt s' i * spinAt s' j)
    have hg_lt : ∀ j, j < idx.val → g j = 0 := by
      intro j hj
      apply sumInt_zero_fn j
      intro i hi
      have hsi := spinAt_flip s idx i (by omega)
      have hsj := spinAt_flip s idx j (by omega)
      have hni : i ≠ idx.val := by omega
      have hnj : j ≠ idx.val := by omega
      simp [s', hsi, hsj, hni, hnj]
    have hg_eq : g idx.val =
        2 * spinVal (s idx) * sumInt idx.val (fun i => H.J idx.val i * spinAt s i) := by
      rw [← sumInt_mul_left]
      apply sumInt_congr idx.val
      intro i hi
      have hsi := spinAt_flip s idx i (by omega)
      have hsj := spinAt_flip s idx idx.val idx.isLt
      have hni : i ≠ idx.val := by omega
      simp only [s', hsi, hsj, hni, ↓reduceIte]
      rw [H.symm i idx.val (by omega) idx.isLt, spinAt_lt s idx.val idx.isLt]
      rw [Int.mul_neg, Int.sub_neg]
      have h1 : H.J idx.val i * spinAt s i * spinVal (s idx) =
          spinVal (s idx) * (H.J idx.val i * spinAt s i) := Int.mul_comm _ _
      rw [h1, Int.mul_assoc]
      omega
    have hg_gt : ∀ j, idx.val < j → j < n →
        g j = 2 * spinVal (s idx) * (H.J idx.val j * spinAt s j) := by
      intro j hgt hjn
      change sumInt j (fun i =>
          H.J i j * spinAt s i * spinAt s j - H.J i j * spinAt s' i * spinAt s' j) = _
      have hsing := sumInt_single j idx.val
        (fun i => H.J i j * spinAt s i * spinAt s j - H.J i j * spinAt s' i * spinAt s' j)
        hgt
        (fun i hi hne => by
          have hsi := spinAt_flip s idx i (by omega)
          have hsj := spinAt_flip s idx j hjn
          have hnj : j ≠ idx.val := by omega
          simp [s', hsi, hsj, hne, hnj])
      rw [hsing]
      have hsi := spinAt_flip s idx idx.val idx.isLt
      have hsj := spinAt_flip s idx j hjn
      have hnj : j ≠ idx.val := by omega
      simp only [s', hsi, hsj, hnj, ↓reduceIte]
      rw [spinAt_lt s idx.val idx.isLt]
      rw [Int.mul_neg, Int.neg_mul, Int.sub_neg]
      have h1 : H.J idx.val j * spinVal (s idx) * spinAt s j =
          spinVal (s idx) * (H.J idx.val j * spinAt s j) := by
        rw [Int.mul_comm (H.J idx.val j) (spinVal (s idx)), Int.mul_assoc]
      rw [h1, Int.mul_assoc]
      omega
    have hsum_g : sumInt n g =
        2 * spinVal (s idx) * sumInt idx.val (fun i => H.J idx.val i * spinAt s i) +
        2 * spinVal (s idx) * sumInt n (fun j => if idx.val < j then H.J idx.val j * spinAt s j else 0) := by
      rw [sumInt_split_at n idx.val idx.isLt g]
      rw [sumInt_zero_fn idx.val g hg_lt, Int.zero_add, hg_eq]
      congr 1
      rw [← sumInt_mul_left]
      apply sumInt_congr n
      intro j hjn
      by_cases hgt : idx.val < j
      · simp [hgt, hg_gt j hgt hjn]
      · simp [hgt]
    have hsplit_rhs :
        sumInt n (fun j => H.J idx.val j * spinAt s j) =
          sumInt idx.val (fun i => H.J idx.val i * spinAt s i) +
          sumInt n (fun j => if idx.val < j then H.J idx.val j * spinAt s j else 0) := by
      rw [sumInt_split_at n idx.val idx.isLt (fun j => H.J idx.val j * spinAt s j)]
      rw [H.zeroDiag idx.val idx.isLt, Int.zero_mul, Int.add_zero]
    have hpairs : sumPairs n (fun i j =>
        H.J i j * spinAt s i * spinAt s j - H.J i j * spinAt s' i * spinAt s' j) = sumInt n g := rfl
    rw [hsplit_rhs, Int.mul_add]
    omega
  change ((-sumPairs n (fun i j => H.J i j * spinAt s' i * spinAt s' j)) -
          sumInt n (fun i => H.h i * spinAt s' i)) -
         ((-sumPairs n (fun i j => H.J i j * spinAt s i * spinAt s j)) -
          sumInt n (fun i => H.h i * spinAt s i)) = _
  rw [Int.mul_add]
  omega

/-! ## Stoquastic Trotterized Transverse-Field Ising Model (Trotterized p-bits) -/

/-- Pure deterministic entropy tape (`Wrela` Core #7: `Nat → U64`). -/
abbrev EntropyTape := Nat → U64

/-- Stoquastic Trotterized transverse-field p-bit machine state with `P` Trotter replicas
    of `n` spins each, exact rational transverse coupling `gammaNum / gammaDen ≥ 0`
    (ferromagnetic along imaginary time ⇒ strictly sign-problem-free / stoquastic),
    exact rational inverse temperature `betaNum / betaDen`, and step counter `stepIdx`. -/
structure TrotterState (P n : Nat) where
  replicas    : Fin P → SpinConfig n
  gammaNum    : Nat
  gammaDen    : Nat
  gammaDenPos : 0 < gammaDen
  betaNum     : Nat
  betaDen     : Nat
  betaDenPos  : 0 < betaDen
  stepIdx     : Nat

/-- Stoquasticity condition: non-negative transverse-field inter-replica coupling
    `gammaNum / gammaDen ≥ 0` with `gammaDen > 0` (zero quantum sign problem). -/
def isStoquasticCoupling (gammaNum gammaDen : Nat) : Prop :=
  0 < gammaDen ∧ 0 ≤ gammaNum

/-- Sum of classical Ising energies across all `P` Trotter replicas. -/
def trotterClassicalSum {P n : Nat} (H : IsingHamiltonian n)
    (replicas : Fin P → SpinConfig n) : Int :=
  sumInt P (fun k => if hk : k < P then isingEnergy H (replicas ⟨k, hk⟩) else 0)

/-- Ferromagnetic inter-replica imaginary-time correlation sum (periodic boundary
    conditions `k ↔ (k + 1) mod P`). -/
def trotterReplicaCoupling {P n : Nat} (hP : 0 < P)
    (replicas : Fin P → SpinConfig n) : Int :=
  sumInt P (fun k =>
    if hk : k < P then
      let kNext : Fin P := ⟨(k + 1) % P, Nat.mod_lt _ hP⟩
      sumInt n (fun i => spinAt (replicas ⟨k, hk⟩) i * spinAt (replicas kNext) i)
    else 0)

/-- Cleared-denominator exact integer Trotter energy (`P * gammaDen * E_Trotter`):
    `gammaDen * ∑_k E_H(σ^(k)) - P * gammaNum * ∑_k ∑_i s_i^(k) s_i^(k+1 mod P)`. -/
def trotterEnergyScaled {P n : Nat} (hP : 0 < P) (H : IsingHamiltonian n)
    (st : TrotterState P n) : Int :=
  (st.gammaDen : Int) * trotterClassicalSum H st.replicas -
  (P : Int) * (st.gammaNum : Int) * trotterReplicaCoupling hP st.replicas

/-- Exact rational Trotterized transverse-field energy (ZERO IEEE-754 floats):
    `(1 / P) * ∑_k E_H(σ^(k)) - (gammaNum / gammaDen) * ∑_k ∑_i s_i^(k) s_i^(k+1 mod P)`. -/
def trotterEnergy {P n : Nat} (hP : 0 < P) (H : IsingHamiltonian n)
    (st : TrotterState P n) : ExactRat :=
  { num    := trotterEnergyScaled hP H st
    den    := P * st.gammaDen
    denPos := Nat.mul_pos hP st.gammaDenPos }

/-- Inter-replica coupling is bounded above by `P * n` for every replica configuration. -/
theorem trotterReplicaCoupling_le_max {P n : Nat} (hP : 0 < P)
    (replicas : Fin P → SpinConfig n) :
    trotterReplicaCoupling hP replicas ≤ (P : Int) * (n : Int) := by
  unfold trotterReplicaCoupling
  have hconst : sumInt P (fun _ => (n : Int)) = (P : Int) * (n : Int) := sumInt_const P (n : Int)
  rw [← hconst]
  apply sumInt_le_sumInt
  intro k hk
  simp only [hk, ↓reduceDIte]
  have hinner : sumInt n (fun _ => (1 : Int)) = (n : Int) := by
    rw [sumInt_const, Int.mul_one]
  rw [← hinner]
  apply sumInt_le_sumInt
  intro i hi
  simp only [spinAt_lt _ i hi]
  exact spinVal_mul_le_one _ _

/-- Uniform replicas (`∀ k, replicas k = s`) saturate the maximum ferromagnetic coupling `P * n`. -/
theorem trotterReplicaCoupling_uniform {P n : Nat} (hP : 0 < P) (s : SpinConfig n) :
    trotterReplicaCoupling hP (fun _ => s) = (P : Int) * (n : Int) := by
  unfold trotterReplicaCoupling
  have hconst : sumInt P (fun _ => (n : Int)) = (P : Int) * (n : Int) := sumInt_const P (n : Int)
  rw [← hconst]
  apply sumInt_congr
  intro k hk
  simp only [hk, ↓reduceDIte]
  have hinner : sumInt n (fun _ => (1 : Int)) = (n : Int) := by
    rw [sumInt_const, Int.mul_one]
  rw [← hinner]
  apply sumInt_congr
  intro i hi
  simp [spinAt_lt _ i hi]

/-- Exact cleared-denominator energy delta when flipping spin `i` in Trotter replica `k`. -/
def trotterSingleFlipDelta {P n : Nat} (hP : 0 < P) (H : IsingHamiltonian n)
    (st : TrotterState P n) (k : Fin P) (i : Fin n) : Int :=
  let s := st.replicas k
  let dE_class := 2 * spinVal (s i) * localField H s i
  let dE_quant :=
    if P ≤ 1 then 0
    else
      let kPrev : Fin P := ⟨(k.val + P - 1) % P, Nat.mod_lt _ hP⟩
      let kNext : Fin P := ⟨(k.val + 1) % P, Nat.mod_lt _ hP⟩
      let nbrSum := spinVal (st.replicas kPrev i) + spinVal (st.replicas kNext i)
      2 * spinVal (s i) * nbrSum
  (st.gammaDen : Int) * dE_class + (P : Int) * (st.gammaNum : Int) * dE_quant

/-- Float-free exact rational Glauber/Metropolis acceptance test driven by 64-bit entropy `u`.
    Always accepts `dEScaled ≤ 0`; for `dEScaled > 0`, accepts with exact rational probability
    `1 / (1 + (betaNum / betaDen) * (dEScaled / (P * gammaDen)))`. -/
def acceptDeltaExact (P gammaDen betaNum betaDen : Nat) (dEScaled : Int) (u : U64) : Bool :=
  if dEScaled ≤ 0 then true
  else
    let dPos : Nat := dEScaled.toNat
    let scale : Nat := P * gammaDen
    let numer : Nat := betaDen * scale
    let denom : Nat := numer + betaNum * dPos
    decide (u.toNat * denom < numer * (2 ^ 64))

/-- Deterministic single-spin Glauber/Metropolis update on one Trotter replica. -/
def trotterGlauberStep {P n : Nat} (hP : 0 < P) (hn : 0 < n) (H : IsingHamiltonian n)
    (st : TrotterState P n) (tape : EntropyTape) : TrotterState P n :=
  let base := 4 * st.stepIdx
  let k : Fin P := ⟨(tape base).toNat % P, Nat.mod_lt _ hP⟩
  let i : Fin n := ⟨(tape (base + 1)).toNat % n, Nat.mod_lt _ hn⟩
  let u : U64   := tape (base + 2)
  let dE := trotterSingleFlipDelta hP H st k i
  if acceptDeltaExact P st.gammaDen st.betaNum st.betaDen dE u then
    { st with replicas := fun r => if r = k then flipSpin (st.replicas r) i else st.replicas r }
  else
    st

/-- Non-local imaginary-time worldline cluster flip across all `P` Trotter replicas at site `i`
    (quantum tunneling move escaping classical local minima). -/
def worldlineClusterFlip {P n : Nat} (hP : 0 < P) (hn : 0 < n) (H : IsingHamiltonian n)
    (st : TrotterState P n) (tape : EntropyTape) : TrotterState P n :=
  let base := 4 * st.stepIdx
  let i : Fin n := ⟨(tape (base + 3)).toNat % n, Nat.mod_lt _ hn⟩
  let u : U64   := tape (base + 3) ^^^ 0x9e3779b97f4a7c15#64
  let proposedReplicas : Fin P → SpinConfig n := fun r => flipSpin (st.replicas r) i
  let stProp : TrotterState P n := { st with replicas := proposedReplicas }
  let dE := trotterEnergyScaled hP H stProp - trotterEnergyScaled hP H st
  if acceptDeltaExact P st.gammaDen st.betaNum st.betaDen dE u then stProp else st

/-- One complete deterministic `entropyTape`-driven stoquastic Trotter step combining
    a local Glauber/Metropolis update and a non-local worldline cluster-flip move. -/
def trotterStep {P n : Nat} (hP : 0 < P) (hn : 0 < n) (H : IsingHamiltonian n)
    (tape : EntropyTape) (st : TrotterState P n) : TrotterState P n :=
  let s1 := trotterGlauberStep hP hn H st tape
  let s2 := worldlineClusterFlip hP hn H s1 tape
  { s2 with stepIdx := st.stepIdx + 1 }

/-- Run `steps` deterministic stoquastic Trotter updates. -/
def trotterRun {P n : Nat} (hP : 0 < P) (hn : 0 < n) (H : IsingHamiltonian n)
    (tape : EntropyTape) : Nat → TrotterState P n → TrotterState P n
  | 0,     st => st
  | k + 1, st => trotterRun hP hn H tape k (trotterStep hP hn H tape st)

/-- Extract the lowest-classical-energy replica among indices `[0, k)`. -/
def bestReplicaAux {P n : Nat} (hP : 0 < P) (H : IsingHamiltonian n)
    (replicas : Fin P → SpinConfig n) : Nat → SpinConfig n
  | 0     => replicas ⟨0, hP⟩
  | k + 1 =>
    let bestPrev := bestReplicaAux hP H replicas k
    if hk : k < P then
      let cand := replicas ⟨k, hk⟩
      if isingEnergy H cand < isingEnergy H bestPrev then cand else bestPrev
    else bestPrev

/-- Lowest-classical-energy spin configuration across all `P` Trotter replicas. -/
def bestReplica {P n : Nat} (hP : 0 < P) (H : IsingHamiltonian n)
    (st : TrotterState P n) : SpinConfig n :=
  bestReplicaAux hP H st.replicas P

private theorem bestReplicaAux_le {P n : Nat} (hP : 0 < P) (H : IsingHamiltonian n)
    (replicas : Fin P → SpinConfig n) :
    ∀ k : Nat, ∀ j : Fin P, j.val < k →
      isingEnergy H (bestReplicaAux hP H replicas k) ≤ isingEnergy H (replicas j)
  | 0, _, hj => by omega
  | k + 1, j, hj => by
    unfold bestReplicaAux
    by_cases hk : k < P
    · simp only [hk, ↓reduceDIte]
      by_cases hjk : j.val = k
      · have hfin : j = ⟨k, hk⟩ := Fin.ext hjk
        subst hfin
        split <;> omega
      · have hprev := bestReplicaAux_le hP H replicas k j (by omega)
        split <;> omega
    · simp only [hk, ↓reduceDIte]
      exact bestReplicaAux_le hP H replicas k j (by omega)

/-- `bestReplica` achieves energy ≤ every individual Trotter replica. -/
theorem bestReplica_le_all {P n : Nat} (hP : 0 < P) (H : IsingHamiltonian n)
    (st : TrotterState P n) (k : Fin P) :
    isingEnergy H (bestReplica hP H st) ≤ isingEnergy H (st.replicas k) :=
  bestReplicaAux_le hP H st.replicas P k k.isLt

/-! ## Verified Classical Guard & `guarded_pbit_soundness` -/

/-- Verified classical guard deciding whether a candidate `SpinConfig n` satisfies a
    `.wrela` `PureSpecDef` (with `TiePolicy.any`) using `Wrela.Semantics.evalPredsBool`. -/
def verifiedPureGuard (d : PureSpecDef) (inp : PureInput) {n : Nat}
    (cand : SpinConfig n) : Bool :=
  let out := spinConfigToWords cand
  (d.tie == .any) && (out.length == d.outWords) &&
    evalPredsBool (EvalEnv.ofPure inp out) d.ensures

/-- Unified verified classical guard over `WrelaSpec` wrapping untrusted p-bit proposals. -/
def verifiedGuard (spec : WrelaSpec) (inp : PureInput) {n : Nat}
    (cand : SpinConfig n) : Bool :=
  match spec with
  | .pure d => verifiedPureGuard d inp cand
  | _       => false

/-- Guarded commit wrapper: accepts an arbitrary (possibly chaotic/undervolted/Hogwild)
    p-bit proposal ONLY if `verifiedGuard` returns `true`. -/
def guardedCommit {n : Nat} (spec : WrelaSpec) (inp : PureInput)
    (cand : SpinConfig n) : Option (SpinConfig n) :=
  if verifiedGuard spec inp cand then some cand else none

/-- Guarded search wrapper around an arbitrary untrusted/chaotic proposal stream `Nat → SpinConfig n`. -/
def guardedProposalStream {n : Nat} (spec : WrelaSpec) (inp : PureInput)
    (proposals : Nat → SpinConfig n) : Nat → Option (SpinConfig n)
  | 0     => none
  | k + 1 =>
    match guardedCommit spec inp (proposals k) with
    | some ok => some ok
    | none    => guardedProposalStream spec inp proposals k

/-- End-to-end guarded stoquastic Trotter search: runs `steps` of `trotterStep`, extracts
    `bestReplica`, and commits ONLY if it passes `verifiedGuard`. -/
def guardedTrotterSearch {P n : Nat} (hP : 0 < P) (hn : 0 < n)
    (spec : WrelaSpec) (inp : PureInput) (H : IsingHamiltonian n)
    (init : TrotterState P n) (tape : EntropyTape) (steps : Nat) : Option (SpinConfig n) :=
  let finalSt := trotterRun hP hn H tape steps init
  guardedCommit spec inp (bestReplica hP H finalSt)

private theorem tiePolicy_beq_any_iff (t : TiePolicy) : (t == .any) = true ↔ t = .any := by
  cases t <;> decide

/-- Exact semantic characterization of `verifiedPureGuard`: it returns `true` iff `d.tie = .any`
    and `spinConfigToWords cand` satisfies `denotePureValid d inp`. -/
theorem verifiedPureGuard_eq_true_iff {n : Nat} (d : PureSpecDef) (inp : PureInput)
    (cand : SpinConfig n) :
    verifiedPureGuard d inp cand = true ↔
      (d.tie = .any ∧ denotePureValid d inp (spinConfigToWords cand)) := by
  unfold verifiedPureGuard
  dsimp only
  rw [Bool.and_eq_true, Bool.and_eq_true, tiePolicy_beq_any_iff, beq_iff_eq, evalPredsBool_eq_true_iff]
  constructor
  · intro ⟨⟨htie, hlen⟩, hens⟩
    refine ⟨htie, ?_⟩
    unfold denotePureValid
    rw [htie]
    exact ⟨hlen, hens⟩
  · intro ⟨htie, hv⟩
    unfold denotePureValid at hv
    rw [htie] at hv
    exact ⟨⟨htie, hv.1⟩, hv.2⟩

/-- **Guarded p-bit Soundness Theorem (`guarded_pbit_soundness`):**
    Regardless of how chaotic, noisy, undervolted, or Hogwild an untrusted p-bit /
    Trotter sampler proposal is, `guardedCommit` ONLY emits states that are formally
    proved to satisfy the `.wrela` specification `denotePureValid d inp`. -/
theorem guarded_pbit_soundness {n : Nat} (d : PureSpecDef) (inp : PureInput)
    (proposal accepted : SpinConfig n)
    (hcommit : guardedCommit (.pure d) inp proposal = some accepted) :
    denotePureValid d inp (spinConfigToWords accepted) := by
  unfold guardedCommit verifiedGuard at hcommit
  cases hg : verifiedPureGuard d inp proposal with
  | true =>
    simp only [hg, ↓reduceIte, Option.some.injEq] at hcommit
    subst hcommit
    exact ((verifiedPureGuard_eq_true_iff d inp proposal).mp hg).2
  | false =>
    simp [hg] at hcommit

/-- Soundness of guarding an arbitrary untrusted/chaotic proposal stream of any length. -/
theorem guarded_proposalStream_soundness {n : Nat} (d : PureSpecDef) (inp : PureInput)
    (proposals : Nat → SpinConfig n) (trials : Nat) (accepted : SpinConfig n)
    (h : guardedProposalStream (.pure d) inp proposals trials = some accepted) :
    denotePureValid d inp (spinConfigToWords accepted) := by
  induction trials with
  | zero => cases h
  | succ k ih =>
    unfold guardedProposalStream at h
    cases hc : guardedCommit (.pure d) inp (proposals k) with
    | some okVal =>
      rw [hc] at h
      simp only [Option.some.injEq] at h
      subst h
      exact guarded_pbit_soundness d inp (proposals k) okVal hc
    | none =>
      rw [hc] at h
      exact ih h

/-- End-to-end soundness of `guardedTrotterSearch`: any committed Trotter output
    provably satisfies `denotePureValid d inp`. -/
theorem guarded_trotter_soundness {P n : Nat} (hP : 0 < P) (hn : 0 < n)
    (d : PureSpecDef) (inp : PureInput) (H : IsingHamiltonian n)
    (init : TrotterState P n) (tape : EntropyTape) (steps : Nat)
    (accepted : SpinConfig n)
    (h : guardedTrotterSearch hP hn (.pure d) inp H init tape steps = some accepted) :
    denotePureValid d inp (spinConfigToWords accepted) :=
  guarded_pbit_soundness d inp (bestReplica hP H (trotterRun hP hn H tape steps init)) accepted h

/-- RV64-checkable guard soundness bridge: if an RV64IM checker program implements
    `verifiedPureGuard d inp` (returning `x10 = 1#64` iff the guard passes), then
    every candidate accepted by running that RV64IM binary satisfies `denotePureValid d inp`. -/
theorem rv64_guard_bridge_soundness {n : Nat} (d : PureSpecDef) (inp : PureInput)
    (cand : SpinConfig n) (initState finalState : MachineState) (steps : Nat)
    (hrun : stepN steps initState = some finalState)
    (himpl : finalState.getReg .x10 = if verifiedPureGuard d inp cand then 1#64 else 0#64)
    (hacc : finalState.getReg .x10 = 1#64) :
    denotePureValid d inp (spinConfigToWords cand) := by
  have _ := hrun
  cases hg : verifiedPureGuard d inp cand with
  | true =>
    exact ((verifiedPureGuard_eq_true_iff d inp cand).mp hg).2
  | false =>
    rw [hg] at himpl
    rw [hacc] at himpl
    exact absurd himpl (by decide)

/-! ## Ground-State Equivalence Theorem 1: Weighted Max-Cut (`maxCut_ising_ground_state_equiv`) -/

/-- Exact integer-weighted undirected simple graph on `n` vertices. -/
structure WeightedGraph (n : Nat) where
  w        : Nat → Nat → Int
  symm     : ∀ i j, i < n → j < n → w i j = w j i
  zeroDiag : ∀ i, i < n → w i i = 0

/-- Total edge weight `∑_{0 ≤ i < j < n} w_{ij}` of `G`. -/
def totalEdgeWeight {n : Nat} (G : WeightedGraph n) : Int :=
  sumPairs n (fun i j => G.w i j)

/-- Exact integer cut weight of partition `s : SpinConfig n`:
    sum of `w_{ij}` over all edges `0 ≤ i < j < n` with `s i ≠ s j`. -/
def cutValue {n : Nat} (G : WeightedGraph n) (s : SpinConfig n) : Int :=
  sumPairs n (fun i j =>
    if hi : i < n then
      if hj : j < n then
        if s ⟨i, hi⟩ ≠ s ⟨j, hj⟩ then G.w i j else 0
      else 0
    else 0)

/-- Antiferromagnetic Ising Hamiltonian encoding Weighted Max-Cut (`J_{ij} = -w_{ij}`, `h_i = 0`). -/
def maxCutHamiltonian {n : Nat} (G : WeightedGraph n) : IsingHamiltonian n :=
  { J := fun i j => -G.w i j
    h := fun _ => 0
    symm := fun i j hi hj => by rw [G.symm i j hi hj]
    zeroDiag := fun i hi => by rw [G.zeroDiag i hi]; rfl }

/-- Exact closed-form energy identity for Weighted Max-Cut:
    `isingEnergy (maxCutHamiltonian G) s = totalEdgeWeight G - 2 * cutValue G s`. -/
theorem maxCut_energy_identity {n : Nat} (G : WeightedGraph n) (s : SpinConfig n) :
    isingEnergy (maxCutHamiltonian G) s = totalEdgeWeight G - 2 * cutValue G s := by
  unfold isingEnergy maxCutHamiltonian totalEdgeWeight cutValue
  have hlin : sumInt n (fun i => (0 : Int) * spinAt s i) = 0 :=
    sumInt_zero_fn n _ (fun _ _ => by simp)
  rw [hlin, Int.sub_zero, ← sumPairs_neg, ← sumPairs_mul_left, ← sumPairs_sub]
  apply sumPairs_congr
  intro i j hij hj
  have hi : i < n := by omega
  simp only [spinAt_lt _ i hi, spinAt_lt _ j hj, hi, hj, ↓reduceDIte]
  cases hsi : s ⟨i, hi⟩ <;> cases hsj : s ⟨j, hj⟩ <;> simp [spinVal] <;> omega

/-- Order-reversing exact equivalence between Max-Cut Ising energy and cut weight. -/
theorem maxCut_energy_le_iff {n : Nat} (G : WeightedGraph n) (s1 s2 : SpinConfig n) :
    isingEnergy (maxCutHamiltonian G) s1 ≤ isingEnergy (maxCutHamiltonian G) s2 ↔
      cutValue G s2 ≤ cutValue G s1 := by
  rw [maxCut_energy_identity G s1, maxCut_energy_identity G s2]
  omega

/-- **Max-Cut Ising Ground-State Equivalence Theorem (`maxCut_ising_ground_state_equiv`):**
    A spin configuration `s` is a ground state minimizing `isingEnergy (maxCutHamiltonian G)`
    **if and only if** `s` maximizes `cutValue G` over all partitions of `G`. -/
theorem maxCut_ising_ground_state_equiv {n : Nat} (G : WeightedGraph n) (s : SpinConfig n) :
    isGroundState (maxCutHamiltonian G) s ↔
      ∀ s' : SpinConfig n, cutValue G s' ≤ cutValue G s := by
  unfold isGroundState
  constructor
  · intro h s'
    exact (maxCut_energy_le_iff G s s').mp (h s')
  · intro h s'
    exact (maxCut_energy_le_iff G s s').mpr (h s')

/-- Exact `.wrela` `WExpr` computing the cut weight contribution of edge `(i, j)`. -/
def maxCutEdgeExpr {n : Nat} (G : WeightedGraph n) (i j : Nat) : WExpr :=
  WExpr.ite
    (WPred.cmp .ne (WExpr.outWord i) (WExpr.outWord j))
    (WExpr.lit (BitVec.ofNat 64 (G.w i j).toNat))
    (WExpr.lit 0#64)

private def maxCutInnerExpr {n : Nat} (G : WeightedGraph n) (j : Nat) : Nat → WExpr
  | 0     => WExpr.lit 0#64
  | i + 1 => WExpr.binOp .add (maxCutInnerExpr G j i) (maxCutEdgeExpr G i j)

private def maxCutOuterExpr {n : Nat} (G : WeightedGraph n) : Nat → WExpr
  | 0     => WExpr.lit 0#64
  | j + 1 => WExpr.binOp .add (maxCutOuterExpr G j) (maxCutInnerExpr G j j)

/-- Explicit `.wrela` `PureSpecDef` expressing Weighted Max-Cut (`cutValue G s ≥ targetCut`). -/
def maxCutWrelaSpec {n : Nat} (G : WeightedGraph n) (targetCut : Nat) : PureSpecDef :=
  { arrayBounds := []
    scalarCount := 0
    outWords    := n
    outIsArray  := true
    requires    := []
    ensures     := [WPred.cmp .ge (maxCutOuterExpr G n) (WExpr.lit (BitVec.ofNat 64 targetCut))]
    tie         := .any
    budget      := { constVal := 1 } }

private theorem eval_maxCutInnerExpr {n : Nat} (G : WeightedGraph n) (inp : PureInput)
    (s : SpinConfig n) (j : Nat) (hj : j < n)
    (hnn : ∀ i k, i < k → k < n → 0 ≤ G.w i k) :
    ∀ k : Nat, k ≤ j →
      evalExpr (EvalEnv.ofPure inp (spinConfigToWords s)) (maxCutInnerExpr G j k) =
        BitVec.ofNat 64
          (sumInt k (fun i =>
            if hi : i < n then
              if hj' : j < n then
                if s ⟨i, hi⟩ ≠ s ⟨j, hj'⟩ then G.w i j else 0
              else 0
            else 0)).toNat
  | 0, _ => rfl
  | k + 1, hk => by
    unfold maxCutInnerExpr sumInt
    simp only [evalExpr, evalArith]
    rw [eval_maxCutInnerExpr G inp s j hj hnn k (by omega)]
    have hk_lt : k < n := by omega
    have hnonneg_prev : 0 ≤ sumInt k (fun i =>
        if hi : i < n then
          if hj' : j < n then
            if s ⟨i, hi⟩ ≠ s ⟨j, hj'⟩ then G.w i j else 0
          else 0
        else 0) := by
      apply sumInt_nonneg
      intro i hi
      by_cases hin : i < n
      · simp only [hin, hj, ↓reduceDIte]
        split
        · exact hnn i j (by omega) hj
        · exact Int.le_refl 0
      · simp [hin]
    have hterm_nn : 0 ≤ (if s ⟨k, hk_lt⟩ ≠ s ⟨j, hj⟩ then G.w k j else 0) := by
      split
      · exact hnn k j (by omega) hj
      · exact Int.le_refl 0
    have hedge : evalExpr (EvalEnv.ofPure inp (spinConfigToWords s)) (maxCutEdgeExpr G k j) =
        BitVec.ofNat 64 (if s ⟨k, hk_lt⟩ ≠ s ⟨j, hj⟩ then G.w k j else 0).toNat := by
      unfold maxCutEdgeExpr
      simp only [evalExpr, evalPredBool, evalCmp, EvalEnv.ofPure,
        spinConfigToWords_getD s ⟨k, hk_lt⟩, spinConfigToWords_getD s ⟨j, hj⟩]
      cases s ⟨k, hk_lt⟩ <;> cases s ⟨j, hj⟩ <;> rfl
    rw [hedge]
    have hsum_simp : sumInt k (fun i =>
        if hi : i < n then
          if hj' : j < n then
            if s ⟨i, hi⟩ ≠ s ⟨j, hj'⟩ then G.w i j else 0
          else 0
        else 0) =
      sumInt k (fun i =>
        if hi : i < n then if s ⟨i, hi⟩ ≠ s ⟨j, hj⟩ then G.w i j else 0 else 0) :=
      sumInt_congr k _ _ (fun i _ => by
        by_cases hi : i < n <;> simp [hi, hj])
    simp only [hk_lt, hj, ↓reduceDIte]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have hnn_s : 0 ≤ sumInt k (fun i =>
        if hi : i < n then if s ⟨i, hi⟩ ≠ s ⟨j, hj⟩ then G.w i j else 0 else 0) := by
      rw [← hsum_simp]; exact hnonneg_prev
    have htoNat : (sumInt k (fun i =>
          if hi : i < n then if s ⟨i, hi⟩ ≠ s ⟨j, hj⟩ then G.w i j else 0 else 0) +
        (if s ⟨k, hk_lt⟩ ≠ s ⟨j, hj⟩ then G.w k j else 0)).toNat =
      (sumInt k (fun i =>
          if hi : i < n then if s ⟨i, hi⟩ ≠ s ⟨j, hj⟩ then G.w i j else 0 else 0)).toNat +
      (if s ⟨k, hk_lt⟩ ≠ s ⟨j, hj⟩ then G.w k j else 0).toNat := by omega
    rw [htoNat, Nat.add_mod_mod, Nat.mod_add_mod]

private theorem eval_maxCutOuterExpr {n : Nat} (G : WeightedGraph n) (inp : PureInput)
    (s : SpinConfig n) (hnn : ∀ i j, i < j → j < n → 0 ≤ G.w i j) :
    ∀ m : Nat, m ≤ n →
      evalExpr (EvalEnv.ofPure inp (spinConfigToWords s)) (maxCutOuterExpr G m) =
        BitVec.ofNat 64
          (sumInt m (fun j => sumInt j (fun i =>
            if hi : i < n then
              if hj : j < n then
                if s ⟨i, hi⟩ ≠ s ⟨j, hj⟩ then G.w i j else 0
              else 0
            else 0))).toNat
  | 0, _ => rfl
  | m + 1, hm => by
    unfold maxCutOuterExpr sumInt
    simp only [evalExpr, evalArith]
    rw [eval_maxCutOuterExpr G inp s hnn m (by omega),
        eval_maxCutInnerExpr G inp s m (by omega) hnn m (Nat.le_refl m)]
    have hnn_inner : ∀ j, j < n → 0 ≤ sumInt j (fun i =>
        if hi : i < n then
          if hj : j < n then
            if s ⟨i, hi⟩ ≠ s ⟨j, hj⟩ then G.w i j else 0
          else 0
        else 0) := by
      intro j hj
      apply sumInt_nonneg
      intro i hi
      have hin : i < n := by omega
      simp only [hin, hj, ↓reduceDIte]
      split
      · exact hnn i j hi hj
      · exact Int.le_refl 0
    have h1 : 0 ≤ sumInt m (fun j => sumInt j (fun i =>
        if hi : i < n then
          if hj : j < n then
            if s ⟨i, hi⟩ ≠ s ⟨j, hj⟩ then G.w i j else 0
          else 0
        else 0)) := sumInt_nonneg m _ (fun j hj => hnn_inner j (by omega))
    have h2 : 0 ≤ sumInt m (fun i =>
        if hi : i < n then
          if hj : m < n then
            if s ⟨i, hi⟩ ≠ s ⟨m, hj⟩ then G.w i m else 0
          else 0
        else 0) := hnn_inner m (by omega)
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have htoNat : (sumInt m (fun j => sumInt j (fun i =>
          if hi : i < n then
            if hj : j < n then
              if s ⟨i, hi⟩ ≠ s ⟨j, hj⟩ then G.w i j else 0
            else 0
          else 0)) +
        sumInt m (fun i =>
          if hi : i < n then
            if hj : m < n then
              if s ⟨i, hi⟩ ≠ s ⟨m, hj⟩ then G.w i m else 0
            else 0
          else 0)).toNat =
      (sumInt m (fun j => sumInt j (fun i =>
          if hi : i < n then
            if hj : j < n then
              if s ⟨i, hi⟩ ≠ s ⟨j, hj⟩ then G.w i j else 0
            else 0
          else 0))).toNat +
      (sumInt m (fun i =>
          if hi : i < n then
            if hj : m < n then
              if s ⟨i, hi⟩ ≠ s ⟨m, hj⟩ then G.w i m else 0
            else 0
          else 0)).toNat := by omega
    rw [htoNat, Nat.add_mod_mod, Nat.mod_add_mod]

private theorem cutValue_bounds {n : Nat} (G : WeightedGraph n) (s : SpinConfig n)
    (hnn : ∀ i j, i < j → j < n → 0 ≤ G.w i j) :
    0 ≤ cutValue G s ∧ cutValue G s ≤ totalEdgeWeight G := by
  unfold cutValue totalEdgeWeight sumPairs
  constructor
  · apply sumInt_nonneg
    intro j hj
    apply sumInt_nonneg
    intro i hi
    have hin : i < n := by omega
    simp only [hin, hj, ↓reduceDIte]
    split
    · exact hnn i j hi hj
    · exact Int.le_refl 0
  · apply sumInt_le_sumInt
    intro j hj
    apply sumInt_le_sumInt
    intro i hi
    have hin : i < n := by omega
    simp only [hin, hj, ↓reduceDIte]
    split
    · exact Int.le_refl _
    · exact hnn i j hi hj

/-- **Weighted Max-Cut `.wrela` Spec Bridge Theorem (`maxCut_wrela_spec_equiv`):**
    For any non-negative weighted graph `G` with `totalEdgeWeight G < 2^64` and threshold
    `targetCut < 2^64`, `spinConfigToWords s` satisfies the `.wrela` spec `maxCutWrelaSpec G targetCut`
    **if and only if** `cutValue G s ≥ targetCut`.
    In particular, when `targetCut` equals the optimal cut value, `s` satisfies the `.wrela`
    spec **if and only if** `s` is a ground state of `maxCutHamiltonian G`! -/
theorem maxCut_wrela_spec_equiv {n : Nat} (G : WeightedGraph n) (inp : PureInput)
    (targetCut : Nat) (s : SpinConfig n)
    (hnn : ∀ i j, i < j → j < n → 0 ≤ G.w i j)
    (hfit : totalEdgeWeight G < (2 ^ 64 : Int))
    (htfit : targetCut < 2 ^ 64) :
    denotePureValid (maxCutWrelaSpec G targetCut) inp (spinConfigToWords s) ↔
      (targetCut : Int) ≤ cutValue G s := by
  have hbounds := cutValue_bounds G s hnn
  have heval := eval_maxCutOuterExpr G inp s hnn n (Nat.le_refl n)
  unfold denotePureValid maxCutWrelaSpec denotePureEnsures
  simp only [spinConfigToWords_length, true_and, List.mem_singleton, forall_eq, evalPred, evalCmp]
  rw [heval]
  unfold evalExpr
  change BitVec.ule (BitVec.ofNat 64 targetCut) (BitVec.ofNat 64 (cutValue G s).toNat) = true ↔ _
  simp only [BitVec.ule, BitVec.toNat_ofNat, decide_eq_true_eq]
  have hcut_lt : (cutValue G s).toNat < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt htfit, Nat.mod_eq_of_lt hcut_lt]
  omega

/-! ## Ground-State Equivalence Theorem 2: Exact 2-SAT & Max-2-SAT (`exactSat_ising_ground_state_equiv`) -/

/-- Exact 2-literal Boolean clause `(x_i = b1 ∨ x_j = b2)` with distinct ordered variables `i < j`. -/
structure Clause2 (n : Nat) where
  i   : Fin n
  j   : Fin n
  hlt : i.val < j.val
  b1  : Bool
  b2  : Bool

/-- Truth evaluation of a 2-SAT clause under spin configuration `s`. -/
def Clause2.satisfied {n : Nat} (c : Clause2 n) (s : SpinConfig n) : Bool :=
  (s c.i == c.b1) || (s c.j == c.b2)

/-- Count of unsatisfied clauses in `cs` under spin configuration `s`. -/
def sat2UnsatCount {n : Nat} : List (Clause2 n) → SpinConfig n → Nat
  | [],        _ => 0
  | c :: rest, s => (if c.satisfied s then 0 else 1) + sat2UnsatCount rest s

/-- Propositional satisfaction of a 2-SAT formula `cs`. -/
def sat2Satisfies {n : Nat} (cs : List (Clause2 n)) (s : SpinConfig n) : Prop :=
  ∀ c ∈ cs, c.satisfied s = true

theorem sat2UnsatCount_eq_zero_iff {n : Nat} (cs : List (Clause2 n)) (s : SpinConfig n) :
    sat2UnsatCount cs s = 0 ↔ sat2Satisfies cs s := by
  induction cs with
  | nil =>
    simp [sat2UnsatCount, sat2Satisfies]
  | cons c rest ih =>
    unfold sat2Satisfies at ih ⊢
    change (if c.satisfied s then 0 else 1) + sat2UnsatCount rest s = 0 ↔
      ∀ c' ∈ c :: rest, c'.satisfied s = true
    simp only [List.mem_cons, forall_eq_or_imp]
    rw [← ih]
    cases hc : c.satisfied s <;> simp

/-- Exact quadratic Ising Hamiltonian encoding a single 2-SAT clause `(x_i = b1 ∨ x_j = b2)`:
    `J_{ij} = J_{ji} = -spinVal(b1)*spinVal(b2)`, `h_i = spinVal(b1)`, `h_j = spinVal(b2)`.
    Satisfies `isingEnergy H_c s + 1 = 4 * 1[¬ c.satisfied s]` identically! -/
def clause2Hamiltonian {n : Nat} (c : Clause2 n) : IsingHamiltonian n :=
  { J := fun u v =>
      if (u = c.i.val ∧ v = c.j.val) ∨ (u = c.j.val ∧ v = c.i.val) then
        -(spinVal c.b1 * spinVal c.b2)
      else 0
    h := fun u =>
      if u = c.i.val then spinVal c.b1
      else if u = c.j.val then spinVal c.b2
      else 0
    symm := fun u v _ _ => by
      by_cases h1 : u = c.i.val ∧ v = c.j.val
      · simp [h1]
      · by_cases h2 : u = c.j.val ∧ v = c.i.val
        · simp [h2]
        · have h1' : ¬ (v = c.i.val ∧ u = c.j.val) := fun ⟨hv, hu⟩ => h2 ⟨hu, hv⟩
          have h2' : ¬ (v = c.j.val ∧ u = c.i.val) := fun ⟨hv, hu⟩ => h1 ⟨hu, hv⟩
          simp [h1, h2, h1', h2']
    zeroDiag := fun u _ => by
      have hne : c.i.val ≠ c.j.val := Nat.ne_of_lt c.hlt
      have hno : ¬ ((u = c.i.val ∧ u = c.j.val) ∨ (u = c.j.val ∧ u = c.i.val)) := by
        intro h
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hne (h1.symm.trans h2)
        · exact hne (h2.symm.trans h1)
      simp [hno] }

/-- Compositional exact Ising Hamiltonian for an arbitrary 2-SAT formula `cs`. -/
def sat2Hamiltonian {n : Nat} : List (Clause2 n) → IsingHamiltonian n
  | []        => IsingHamiltonian.zero n
  | c :: rest => (clause2Hamiltonian c).add (sat2Hamiltonian rest)

private theorem clause2_energy_identity {n : Nat} (c : Clause2 n) (s : SpinConfig n) :
    isingEnergy (clause2Hamiltonian c) s + 1 =
      if c.satisfied s then 0 else 4 := by
  unfold isingEnergy clause2Hamiltonian
  have hne : c.i.val ≠ c.j.val := Nat.ne_of_lt c.hlt
  -- Pair term picks out strictly the single pair (c.i.val, c.j.val)
  have hpair :
      sumPairs n (fun u v =>
        (if (u = c.i.val ∧ v = c.j.val) ∨ (u = c.j.val ∧ v = c.i.val) then
          -(spinVal c.b1 * spinVal c.b2) else 0) * spinAt s u * spinAt s v) =
      -(spinVal c.b1 * spinVal c.b2) * spinVal (s c.i) * spinVal (s c.j) := by
    rw [sumPairs_single n c.i.val c.j.val _ c.hlt c.j.isLt]
    · simp
    · intro u v huv _ hneq
      have hno : ¬ ((u = c.i.val ∧ v = c.j.val) ∨ (u = c.j.val ∧ v = c.i.val)) := by
        intro h
        rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · rcases hneq with hnu | hnv
          · exact hnu hu
          · exact hnv hv
        · have := c.hlt; omega
      simp [hno]
  -- Linear term picks out the two distinct sites c.i.val and c.j.val
  have hlin :
      sumInt n (fun u =>
        (if u = c.i.val then spinVal c.b1
         else if u = c.j.val then spinVal c.b2
         else 0) * spinAt s u) =
      spinVal c.b1 * spinVal (s c.i) + spinVal c.b2 * spinVal (s c.j) := by
    have hsplit : sumInt n (fun u =>
        (if u = c.i.val then spinVal c.b1
         else if u = c.j.val then spinVal c.b2
         else 0) * spinAt s u) =
      sumInt n (fun u =>
        (if u = c.i.val then spinVal c.b1 * spinAt s u else 0) +
        (if u = c.j.val then spinVal c.b2 * spinAt s u else 0)) := by
      apply sumInt_congr
      intro u _
      by_cases hui : u = c.i.val
      · subst hui
        simp [hne]
      · by_cases huj : u = c.j.val
        · subst huj
          simp [hui]
        · simp [hui, huj]
    rw [hsplit, sumInt_add]
    have hi : sumInt n (fun u => if u = c.i.val then spinVal c.b1 * spinAt s u else 0) =
        spinVal c.b1 * spinVal (s c.i) := by
      rw [sumInt_single n c.i.val _ c.i.isLt (fun u _ h => by simp [h])]
      simp
    have hj : sumInt n (fun u => if u = c.j.val then spinVal c.b2 * spinAt s u else 0) =
        spinVal c.b2 * spinVal (s c.j) := by
      rw [sumInt_single n c.j.val _ c.j.isLt (fun u _ h => by simp [h])]
      simp
    rw [hi, hj]
  rw [hpair, hlin]
  unfold Clause2.satisfied
  cases c.b1 <;> cases c.b2 <;> cases s c.i <;> cases s c.j <;> decide

/-- Exact closed-form 2-SAT Ising energy identity for arbitrary formulas `cs`:
    `isingEnergy (sat2Hamiltonian cs) s + cs.length = 4 * sat2UnsatCount cs s`. -/
theorem sat2_energy_identity {n : Nat} (cs : List (Clause2 n)) (s : SpinConfig n) :
    isingEnergy (sat2Hamiltonian cs) s + (cs.length : Int) =
      4 * (sat2UnsatCount cs s : Int) := by
  induction cs with
  | nil =>
    simp [sat2Hamiltonian, sat2UnsatCount]
  | cons c rest ih =>
    unfold sat2Hamiltonian sat2UnsatCount
    rw [isingEnergy_add]
    have hc := clause2_energy_identity c s
    simp only [List.length_cons, Int.natCast_add, Int.natCast_one]
    cases hsat : c.satisfied s <;> simp [hsat] at hc ⊢ <;> omega

/-- Universal energy lower bound: `isingEnergy (sat2Hamiltonian cs) s ≥ -cs.length`. -/
theorem sat2_energy_lower_bound {n : Nat} (cs : List (Clause2 n)) (s : SpinConfig n) :
    -(cs.length : Int) ≤ isingEnergy (sat2Hamiltonian cs) s := by
  have h := sat2_energy_identity cs s
  omega

/-- Exact zero-violation characterization: `E(s) = -cs.length` iff `s` satisfies all clauses. -/
theorem sat2_energy_eq_neg_len_iff {n : Nat} (cs : List (Clause2 n)) (s : SpinConfig n) :
    isingEnergy (sat2Hamiltonian cs) s = -(cs.length : Int) ↔ sat2Satisfies cs s := by
  have h := sat2_energy_identity cs s
  rw [← sat2UnsatCount_eq_zero_iff cs s]
  omega

/-- General Max-2-SAT ground-state equivalence: `s` is a ground state of `sat2Hamiltonian cs`
    iff `s` minimizes the number of unsatisfied clauses across all spin assignments. -/
theorem max2Sat_ising_ground_state_equiv {n : Nat} (cs : List (Clause2 n)) (s : SpinConfig n) :
    isGroundState (sat2Hamiltonian cs) s ↔
      ∀ s' : SpinConfig n, sat2UnsatCount cs s ≤ sat2UnsatCount cs s' := by
  unfold isGroundState
  constructor
  · intro h s'
    have h1 := sat2_energy_identity cs s
    have h2 := sat2_energy_identity cs s'
    have hle := h s'
    omega
  · intro h s'
    have h1 := sat2_energy_identity cs s
    have h2 := sat2_energy_identity cs s'
    have hle := h s'
    omega

/-- **Exact-SAT Ising Ground-State Equivalence Theorem (`exactSat_ising_ground_state_equiv`):**
    For any satisfiable 2-SAT formula `cs`, a spin configuration `s` is a ground state
    minimizing `isingEnergy (sat2Hamiltonian cs)` **if and only if** `s` satisfies every
    clause in `cs`. -/
theorem exactSat_ising_ground_state_equiv {n : Nat} (cs : List (Clause2 n))
    (hsat : ∃ s0 : SpinConfig n, sat2Satisfies cs s0) (s : SpinConfig n) :
    isGroundState (sat2Hamiltonian cs) s ↔ sat2Satisfies cs s := by
  obtain ⟨s0, hs0⟩ := hsat
  rw [max2Sat_ising_ground_state_equiv cs s, ← sat2UnsatCount_eq_zero_iff cs s]
  have hs0_zero : sat2UnsatCount cs s0 = 0 := (sat2UnsatCount_eq_zero_iff cs s0).mpr hs0
  constructor
  · intro h
    have hle := h s0
    omega
  · intro h0 s'
    omega

/-- Encode a `Clause2 n` directly as a `Wrela.Semantics.WPred` over `outWord`. -/
def sat2ClausePred {n : Nat} (c : Clause2 n) : WPred :=
  WPred.or
    (WPred.cmp .eq (WExpr.outWord c.i.val) (WExpr.lit (if c.b1 then 1#64 else 0#64)))
    (WPred.cmp .eq (WExpr.outWord c.j.val) (WExpr.lit (if c.b2 then 1#64 else 0#64)))

/-- Explicit `.wrela` `PureSpecDef` expressing exact satisfaction of a 2-SAT formula `cs`. -/
def sat2WrelaSpec {n : Nat} (cs : List (Clause2 n)) : PureSpecDef :=
  { arrayBounds := []
    scalarCount := 0
    outWords    := n
    outIsArray  := true
    requires    := []
    ensures     := cs.map sat2ClausePred
    tie         := .any
    budget      := { constVal := 1 } }

private theorem evalPred_sat2ClausePred {n : Nat} (c : Clause2 n)
    (inp : PureInput) (s : SpinConfig n) :
    evalPred (EvalEnv.ofPure inp (spinConfigToWords s)) (sat2ClausePred c) ↔
      c.satisfied s = true := by
  unfold sat2ClausePred Clause2.satisfied
  simp only [evalPred, evalExpr, evalCmp, EvalEnv.ofPure,
    spinConfigToWords_getD s c.i, spinConfigToWords_getD s c.j]
  cases c.b1 <;> cases c.b2 <;> cases s c.i <;> cases s c.j <;> decide

/-- Exact `.wrela` denotational equivalence for `sat2WrelaSpec`. -/
theorem sat2WrelaSpec_valid_iff {n : Nat} (cs : List (Clause2 n))
    (inp : PureInput) (s : SpinConfig n) :
    denotePureValid (sat2WrelaSpec cs) inp (spinConfigToWords s) ↔ sat2Satisfies cs s := by
  unfold denotePureValid sat2WrelaSpec denotePureEnsures sat2Satisfies
  simp only [spinConfigToWords_length, true_and, List.mem_map]
  constructor
  · intro h c hc
    exact (evalPred_sat2ClausePred c inp s).mp (h (sat2ClausePred c) ⟨c, hc, rfl⟩)
  · intro h p hp
    rcases hp with ⟨c, hc, rfl⟩
    exact (evalPred_sat2ClausePred c inp s).mpr (h c hc)

/-- **End-to-End Exact-SAT `.wrela` Spec ↔ Ising Ground-State Equivalence Theorem:**
    For any satisfiable 2-SAT formula `cs`, a spin configuration `s` is a ground state
    of `sat2Hamiltonian cs` **if and only if** `spinConfigToWords s` satisfies the
    `.wrela` specification `sat2WrelaSpec cs` **if and only if** `verifiedGuard` accepts `s`. -/
theorem exactSat_wrela_spec_equiv {n : Nat} (cs : List (Clause2 n))
    (hsat : ∃ s0 : SpinConfig n, sat2Satisfies cs s0)
    (inp : PureInput) (s : SpinConfig n) :
    (isGroundState (sat2Hamiltonian cs) s ↔
      denotePureValid (sat2WrelaSpec cs) inp (spinConfigToWords s)) ∧
    (verifiedGuard (.pure (sat2WrelaSpec cs)) inp s = true ↔
      sat2Satisfies cs s) := by
  constructor
  · rw [exactSat_ising_ground_state_equiv cs hsat s, sat2WrelaSpec_valid_iff cs inp s]
  · unfold verifiedGuard
    rw [verifiedPureGuard_eq_true_iff (sat2WrelaSpec cs) inp s, sat2WrelaSpec_valid_iff cs inp s]
    simp [sat2WrelaSpec]

end Wrela.Isa.IsingPbit
