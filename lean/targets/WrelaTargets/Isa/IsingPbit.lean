/-
  WrelaTargets.Isa.IsingPbit: Audited, zero-dependency, float-free exact integer & exact-rational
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
import WrelaCore.Isa.Rv64
import WrelaCore.Semantics

namespace WrelaTargets.Isa.IsingPbit

open WrelaCore.Isa.Rv64
open WrelaCore.Semantics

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

/-- Strict exact rational order `a < b` via cross-multiplication (`a.num * b.den < b.num * a.den`). -/
def ExactRat.lt (a b : ExactRat) : Prop :=
  a.num * (b.den : Int) < b.num * (a.den : Int)

instance (a b : ExactRat) : Decidable (a.le b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) ≤ b.num * (a.den : Int)))

instance (a b : ExactRat) : Decidable (a.lt b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) < b.num * (a.den : Int)))

/-- Exact rational equivalence `a == b` (`a.num * b.den = b.num * a.den`). -/
def ExactRat.equiv (a b : ExactRat) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

instance (a b : ExactRat) : Decidable (a.equiv b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) = b.num * (a.den : Int)))

def ExactRat.zero : ExactRat := ExactRat.ofInt 0
def ExactRat.one  : ExactRat := ExactRat.ofInt 1

/-- Exact rational integer power `a^k`. -/
def ExactRat.pow (a : ExactRat) : Nat → ExactRat
  | 0     => ExactRat.one
  | k + 1 => ExactRat.mul (a.pow k) a

/-- Reduce an `ExactRat` by `gcd(|num|, den)` for compact exact arithmetic without changing value. -/
def ExactRat.reduce (a : ExactRat) : ExactRat :=
  let g := Nat.gcd a.num.natAbs a.den
  if hg : 0 < g then
    { num    := a.num.tdiv (g : Int)
      den    := a.den / g
      denPos := by
        have hdiv : g ∣ a.den := Nat.gcd_dvd_right _ _
        have hle : g ≤ a.den := Nat.le_of_dvd a.denPos hdiv
        exact Nat.div_pos hle hg }
  else a

/-- Exact rational division `a / b` when `0 < b.num`. -/
def ExactRat.divPos (a b : ExactRat) (hb : 0 < b.num) : ExactRat :=
  { num    := a.num * (b.den : Int)
    den    := a.den * b.num.toNat
    denPos := Nat.mul_pos a.denPos (by omega) }

theorem ExactRat.equiv_refl (a : ExactRat) : a.equiv a := rfl

theorem ExactRat.equiv_symm {a b : ExactRat} (h : a.equiv b) : b.equiv a := h.symm

theorem ExactRat.equiv_trans {a b c : ExactRat} (hab : a.equiv b) (hbc : b.equiv c) : a.equiv c := by
  unfold ExactRat.equiv at *
  have hb : (b.den : Int) ≠ 0 := by have := b.denPos; omega
  apply Int.eq_of_mul_eq_mul_right hb
  grind

theorem ExactRat.reduce_equiv (a : ExactRat) : a.reduce.equiv a := by
  unfold ExactRat.reduce ExactRat.equiv
  dsimp only
  by_cases hg : 0 < a.num.natAbs.gcd a.den
  · simp only [hg, ↓reduceDIte]
    let g := Nat.gcd a.num.natAbs a.den
    have hd1 : g ∣ a.num.natAbs := Nat.gcd_dvd_left _ _
    have hd2 : g ∣ a.den := Nat.gcd_dvd_right _ _
    have hden_eq : (a.den / g) * g = a.den := Nat.div_mul_cancel hd2
    have hnum_eq : a.num.tdiv (g : Int) * (g : Int) = a.num := by
      rcases hd1 with ⟨q, hq⟩
      cases hn : a.num with
      | ofNat m =>
        simp only [hn] at hq
        have hq' : m = g * q := hq
        have hdiv : m / g = q := by rw [hq', Nat.mul_div_cancel_left q hg]
        change ((m / g : Nat) : Int) * (g : Int) = (m : Int)
        rw [hdiv, ← Int.natCast_mul, Nat.mul_comm, ← hq']
      | negSucc m =>
        simp only [hn] at hq
        have hq' : m + 1 = g * q := hq
        have hdiv : (m + 1) / g = q := by rw [hq', Nat.mul_div_cancel_left q hg]
        change (-(((m + 1) / g : Nat) : Int)) * (g : Int) = Int.negSucc m
        rw [hdiv, Int.neg_mul, ← Int.natCast_mul, Nat.mul_comm, ← hq']
        omega
    have hgne : (g : Int) ≠ 0 := by omega
    apply Int.eq_of_mul_eq_mul_right hgne
    have hden_int : ((a.den / g : Nat) : Int) * (g : Int) = (a.den : Int) := by
      rw [← Int.natCast_mul, hden_eq]
    grind
  · simp only [hg, ↓reduceDIte]

theorem ExactRat.mul_equiv {a₁ a₂ b₁ b₂ : ExactRat} (ha : a₁.equiv a₂) (hb : b₁.equiv b₂) :
    (a₁.mul b₁).equiv (a₂.mul b₂) := by
  unfold ExactRat.equiv ExactRat.mul at *; dsimp only; simp only [Int.natCast_mul]; grind

theorem ExactRat.add_equiv {a₁ a₂ b₁ b₂ : ExactRat} (ha : a₁.equiv a₂) (hb : b₁.equiv b₂) :
    (a₁.add b₁).equiv (a₂.add b₂) := by
  unfold ExactRat.equiv ExactRat.add at *; dsimp only; simp only [Int.natCast_mul]; grind

theorem ExactRat.sub_equiv {a₁ a₂ b₁ b₂ : ExactRat} (ha : a₁.equiv a₂) (hb : b₁.equiv b₂) :
    (a₁.sub b₁).equiv (a₂.sub b₂) := by
  unfold ExactRat.equiv ExactRat.sub ExactRat.add ExactRat.neg at *; dsimp only; simp only [Int.natCast_mul]; grind

theorem ExactRat.mul_comm_equiv (a b : ExactRat) : (a.mul b).equiv (b.mul a) := by
  unfold ExactRat.equiv ExactRat.mul; dsimp only; simp only [Int.natCast_mul]; grind

theorem ExactRat.mul_assoc_equiv (a b c : ExactRat) :
    ((a.mul b).mul c).equiv (a.mul (b.mul c)) := by
  unfold ExactRat.equiv ExactRat.mul; dsimp only; simp only [Int.natCast_mul]; grind

theorem ExactRat.one_mul_equiv (a : ExactRat) : (ExactRat.one.mul a).equiv a := by
  unfold ExactRat.equiv ExactRat.mul ExactRat.one ExactRat.ofInt; dsimp only; simp only [Int.natCast_mul]; grind

theorem ExactRat.mul_one_equiv (a : ExactRat) : (a.mul ExactRat.one).equiv a := by
  unfold ExactRat.equiv ExactRat.mul ExactRat.one ExactRat.ofInt; dsimp only; simp only [Int.natCast_mul]; grind

theorem ExactRat.zero_mul_equiv (a : ExactRat) : (ExactRat.zero.mul a).equiv ExactRat.zero := by
  unfold ExactRat.equiv ExactRat.mul ExactRat.zero ExactRat.ofInt; dsimp only; simp only [Int.natCast_mul]; grind

theorem ExactRat.add_zero_equiv (a : ExactRat) : (a.add ExactRat.zero).equiv a := by
  unfold ExactRat.equiv ExactRat.add ExactRat.zero ExactRat.ofInt; dsimp only; simp only [Int.natCast_mul]; grind

theorem ExactRat.divPos_mul_equiv (a b c : ExactRat) (hc : 0 < c.num) :
    ((a.divPos c hc).mul b).equiv ((a.mul b).divPos c hc) := by
  unfold ExactRat.equiv ExactRat.divPos ExactRat.mul; dsimp only; simp only [Int.natCast_mul]; grind

theorem ExactRat.divPos_equiv_congr {a₁ a₂ c : ExactRat} (hc : 0 < c.num) (ha : a₁.equiv a₂) :
    (a₁.divPos c hc).equiv (a₂.divPos c hc) := by
  unfold ExactRat.equiv ExactRat.divPos at *; dsimp only; simp only [Int.natCast_mul]; grind

theorem ExactRat.pow_equiv {a b : ExactRat} (h : a.equiv b) : ∀ n : Nat, (a.pow n).equiv (b.pow n)
  | 0     => ExactRat.equiv_refl _
  | k + 1 => ExactRat.mul_equiv (ExactRat.pow_equiv h k) h

theorem ExactRat.pow_add_equiv (a : ExactRat) (m : Nat) :
    ∀ n : Nat, (a.pow (m + n)).equiv ((a.pow m).mul (a.pow n))
  | 0     => ExactRat.equiv_symm (ExactRat.mul_one_equiv (a.pow m))
  | k + 1 =>
    ExactRat.equiv_trans
      (ExactRat.mul_equiv (ExactRat.pow_add_equiv a m k) (ExactRat.equiv_refl a))
      (ExactRat.mul_assoc_equiv (a.pow m) (a.pow k) a)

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

theorem ExactRat.le_of_equiv {a b : ExactRat} (h : a.equiv b) : a.le b :=
  Int.le_of_eq h

theorem ExactRat.le_of_le_equiv_right {a b c : ExactRat} (hab : a.le b) (hbc : b.equiv c) : a.le c :=
  ExactRat.le_trans hab (ExactRat.le_of_equiv hbc)

theorem ExactRat.le_of_equiv_left {a b c : ExactRat} (hab : a.equiv b) (hbc : b.le c) : a.le c :=
  ExactRat.le_trans (ExactRat.le_of_equiv hab) hbc

theorem ExactRat.nonneg_iff (a : ExactRat) : ExactRat.zero.le a ↔ 0 ≤ a.num := by
  unfold ExactRat.le ExactRat.zero ExactRat.ofInt; dsimp only; omega

theorem ExactRat.pos_iff (a : ExactRat) : ExactRat.zero.lt a ↔ 0 < a.num := by
  unfold ExactRat.lt ExactRat.zero ExactRat.ofInt; dsimp only; omega

theorem ExactRat.add_le_add {a b c d : ExactRat} (hab : a.le b) (hcd : c.le d) :
    (a.add c).le (b.add d) := by
  unfold ExactRat.le ExactRat.add at *; dsimp only; simp only [Int.natCast_mul]
  have ha : (0 : Int) < (a.den : Int) := by have := a.denPos; omega
  have hb : (0 : Int) < (b.den : Int) := by have := b.denPos; omega
  have hc : (0 : Int) < (c.den : Int) := by have := c.denPos; omega
  have hd : (0 : Int) < (d.den : Int) := by have := d.denPos; omega
  have h1 : a.num * (b.den : Int) * ((c.den : Int) * (d.den : Int)) ≤
            b.num * (a.den : Int) * ((c.den : Int) * (d.den : Int)) :=
    Int.mul_le_mul_of_nonneg_right hab (Int.mul_nonneg (Int.le_of_lt hc) (Int.le_of_lt hd))
  have h2 : c.num * (d.den : Int) * ((a.den : Int) * (b.den : Int)) ≤
            d.num * (c.den : Int) * ((a.den : Int) * (b.den : Int)) :=
    Int.mul_le_mul_of_nonneg_right hcd (Int.mul_nonneg (Int.le_of_lt ha) (Int.le_of_lt hb))
  grind

theorem ExactRat.mul_le_mul_of_nonneg_left {a b c : ExactRat}
    (hab : a.le b) (hc : ExactRat.zero.le c) : (c.mul a).le (c.mul b) := by
  unfold ExactRat.le ExactRat.mul at *; dsimp only; simp only [Int.natCast_mul]
  have hcn : 0 ≤ c.num := (ExactRat.nonneg_iff c).mp hc
  have hcd : (0 : Int) < (c.den : Int) := by have := c.denPos; omega
  have h1 := Int.mul_le_mul_of_nonneg_left hab (Int.mul_nonneg hcn (Int.le_of_lt hcd))
  grind

theorem ExactRat.mul_le_mul_of_nonneg_right {a b c : ExactRat}
    (hab : a.le b) (hc : ExactRat.zero.le c) : (a.mul c).le (b.mul c) :=
  ExactRat.le_of_equiv_left (ExactRat.mul_comm_equiv a c)
    (ExactRat.le_of_le_equiv_right (ExactRat.mul_le_mul_of_nonneg_left hab hc) (ExactRat.mul_comm_equiv c b))

theorem ExactRat.zero_le_mul {a b : ExactRat} (ha : ExactRat.zero.le a) (hb : ExactRat.zero.le b) :
    ExactRat.zero.le (a.mul b) := by
  rw [ExactRat.nonneg_iff] at ha hb ⊢
  exact Int.mul_nonneg ha hb

theorem ExactRat.zero_lt_mul {a b : ExactRat} (ha : ExactRat.zero.lt a) (hb : ExactRat.zero.lt b) :
    ExactRat.zero.lt (a.mul b) := by
  rw [ExactRat.pos_iff] at ha hb ⊢
  exact Int.mul_pos ha hb

theorem ExactRat.pow_nonneg {a : ExactRat} (ha : ExactRat.zero.le a) : ∀ k : Nat, ExactRat.zero.le (a.pow k)
  | 0     => by unfold ExactRat.pow; rw [ExactRat.nonneg_iff]; change 0 ≤ (1 : Int); omega
  | k + 1 => ExactRat.zero_le_mul (ExactRat.pow_nonneg ha k) ha

theorem ExactRat.pow_pos {a : ExactRat} (ha : ExactRat.zero.lt a) : ∀ k : Nat, ExactRat.zero.lt (a.pow k)
  | 0     => by unfold ExactRat.pow; rw [ExactRat.pos_iff]; change 0 < (1 : Int); omega
  | k + 1 => ExactRat.zero_lt_mul (ExactRat.pow_pos ha k) ha

theorem ExactRat.pow_le_one {a : ExactRat} (ha0 : ExactRat.zero.le a) (ha1 : a.le ExactRat.one) :
    ∀ k : Nat, (a.pow k).le ExactRat.one
  | 0     => ExactRat.le_refl _
  | k + 1 =>
    ExactRat.le_trans
      (ExactRat.mul_le_mul_of_nonneg_right (ExactRat.pow_le_one ha0 ha1 k) ha0)
      (ExactRat.le_of_equiv_left (ExactRat.one_mul_equiv a) ha1)

theorem ExactRat.pow_mono {a b : ExactRat} (ha0 : ExactRat.zero.le a) (hab : a.le b) :
    ∀ k : Nat, (a.pow k).le (b.pow k)
  | 0     => ExactRat.le_refl _
  | k + 1 =>
    have hb0 : ExactRat.zero.le b := ExactRat.le_trans ha0 hab
    ExactRat.le_trans
      (ExactRat.mul_le_mul_of_nonneg_right (ExactRat.pow_mono ha0 hab k) ha0)
      (ExactRat.mul_le_mul_of_nonneg_left hab (ExactRat.pow_nonneg hb0 k))

/-- Fast exact binary exponentiation with `gcd` reduction (provably `equiv` to `ExactRat.pow`). -/
def ExactRat.powFastAux : Nat → ExactRat → ExactRat → Nat → ExactRat
  | 0,        acc, _,    _ => acc
  | fuel + 1, acc, base, e =>
    if e = 0 then acc
    else
      let acc' := if e % 2 = 1 then (acc.mul base).reduce else acc
      let base' := (base.mul base).reduce
      ExactRat.powFastAux fuel acc' base' (e / 2)

def ExactRat.powFast (a : ExactRat) (e : Nat) : ExactRat :=
  ExactRat.powFastAux (e + 1) ExactRat.one a.reduce e

private theorem ExactRat.powFastAux_equiv :
    ∀ (fuel : Nat) (acc base : ExactRat) (e : Nat),
      e < fuel → (ExactRat.powFastAux fuel acc base e).equiv (acc.mul (base.pow e))
  | 0, _, _, _, h => by omega
  | fuel + 1, acc, base, e, hlt => by
    unfold ExactRat.powFastAux
    by_cases he : e = 0
    · subst he
      simp only [↓reduceIte]
      exact ExactRat.equiv_symm (ExactRat.mul_one_equiv acc)
    · simp only [he, ↓reduceIte]
      have hdiv_lt : e / 2 < fuel := by omega
      have ih := ExactRat.powFastAux_equiv fuel
        (if e % 2 = 1 then (acc.mul base).reduce else acc)
        (base.mul base).reduce (e / 2) hdiv_lt
      have hbase_sq : ∀ k : Nat, (((base.mul base).reduce).pow k).equiv (base.pow (2 * k)) := by
        intro k
        induction k with
        | zero => exact ExactRat.equiv_refl _
        | succ r ihr =>
          have h1 : (((base.mul base).reduce).pow (r + 1)).equiv ((base.pow (2 * r)).mul (base.mul base)) :=
            ExactRat.mul_equiv ihr (ExactRat.reduce_equiv _)
          have h2 : (base.pow (2 * r + 2)).equiv ((base.pow (2 * r)).mul (base.pow 2)) :=
            ExactRat.pow_add_equiv base (2 * r) 2
          have hsq : (base.pow 2).equiv (base.mul base) :=
            ExactRat.mul_equiv (ExactRat.one_mul_equiv base) (ExactRat.equiv_refl base)
          have hidx : 2 * (r + 1) = 2 * r + 2 := by omega
          rw [hidx]
          exact ExactRat.equiv_trans h1
            (ExactRat.equiv_trans (ExactRat.mul_equiv (ExactRat.equiv_refl _) hsq.symm) h2.symm)
      apply ExactRat.equiv_trans ih
      by_cases hmod : e % 2 = 1
      · simp only [hmod, ↓reduceIte]
        have heq : e = 2 * (e / 2) + 1 := by omega
        have h1 : ((acc.mul base).reduce.mul (((base.mul base).reduce).pow (e / 2))).equiv
            ((acc.mul base).mul (base.pow (2 * (e / 2)))) :=
          ExactRat.mul_equiv (ExactRat.reduce_equiv _) (hbase_sq (e / 2))
        have h2 : ((acc.mul base).mul (base.pow (2 * (e / 2)))).equiv
            (acc.mul ((base.pow (2 * (e / 2))).mul base)) :=
          ExactRat.equiv_trans (ExactRat.mul_assoc_equiv _ _ _)
            (ExactRat.mul_equiv (ExactRat.equiv_refl acc) (ExactRat.mul_comm_equiv _ _))
        conv => rhs; rw [heq]
        exact ExactRat.equiv_trans h1 h2
      · simp only [hmod, ↓reduceIte]
        have heq : e = 2 * (e / 2) := by omega
        conv => rhs; rw [heq]
        exact ExactRat.mul_equiv (ExactRat.equiv_refl acc) (hbase_sq (e / 2))

theorem ExactRat.powFast_equiv (a : ExactRat) (e : Nat) :
    (a.powFast e).equiv (a.pow e) := by
  unfold ExactRat.powFast
  have h1 := ExactRat.powFastAux_equiv (e + 1) ExactRat.one a.reduce e (Nat.lt_succ_self e)
  exact ExactRat.equiv_trans h1
    (ExactRat.equiv_trans (ExactRat.one_mul_equiv _) (ExactRat.pow_equiv (ExactRat.reduce_equiv a) e))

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

/-- Non-trivial stoquasticity condition: strictly positive transverse-field inter-replica
    coupling `gammaNum / gammaDen > 0` (`gammaNum > 0 ∧ gammaDen > 0`, ferromagnetic along
    imaginary time ⇒ strictly sign-problem-free / stoquastic). -/
def isStoquasticCoupling (gammaNum gammaDen : Nat) : Prop :=
  0 < gammaNum ∧ 0 < gammaDen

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

/-- Exact rational Trotter energy of uniform replicas (`∀ k, replicas k = s`):
    `E_Trotter(s, ..., s) == E_H(s) - (gammaNum * P * n) / gammaDen`. -/
theorem trotterEnergy_uniform {P n : Nat} (hP : 0 < P)
    (H : IsingHamiltonian n) (st : TrotterState P n) (s : SpinConfig n) :
    (trotterEnergy hP H { st with replicas := fun _ => s }).equiv
      (ExactRat.sub (ExactRat.ofInt (isingEnergy H s))
        { num := (st.gammaNum : Int) * (P : Int) * (n : Int)
          den := st.gammaDen
          denPos := st.gammaDenPos }) := by
  have hclass : trotterClassicalSum H (fun _ : Fin P => s) = (P : Int) * isingEnergy H s := by
    unfold trotterClassicalSum
    rw [← sumInt_const P (isingEnergy H s)]
    exact sumInt_congr P _ _ (fun k hk => by simp [hk])
  have hcoup : trotterReplicaCoupling hP (fun _ : Fin P => s) = (P : Int) * (n : Int) :=
    trotterReplicaCoupling_uniform hP s
  unfold ExactRat.equiv trotterEnergy trotterEnergyScaled ExactRat.sub ExactRat.add ExactRat.neg
    ExactRat.ofInt
  dsimp only
  rw [hclass, hcoup]
  simp only [Int.natCast_mul, Int.natCast_one, Int.one_mul, Int.mul_one]
  have h1 :
      (st.gammaDen : Int) * ((P : Int) * isingEnergy H s) * (st.gammaDen : Int) =
      (isingEnergy H s * (st.gammaDen : Int)) * ((P : Int) * (st.gammaDen : Int)) := by
    rw [Int.mul_comm (P : Int) (isingEnergy H s), ← Int.mul_assoc,
        Int.mul_comm (st.gammaDen : Int) (isingEnergy H s), Int.mul_assoc, Int.mul_assoc]
  have h2 :
      (P : Int) * (st.gammaNum : Int) * ((P : Int) * (n : Int)) * (st.gammaDen : Int) =
      (st.gammaNum : Int) * (P : Int) * (n : Int) * ((P : Int) * (st.gammaDen : Int)) := by
    calc (P : Int) * (st.gammaNum : Int) * ((P : Int) * (n : Int)) * (st.gammaDen : Int)
        = ((st.gammaNum : Int) * (P : Int)) * ((n : Int) * (P : Int)) * (st.gammaDen : Int) := by
          rw [Int.mul_comm (P : Int) (st.gammaNum : Int), Int.mul_comm (P : Int) (n : Int)]
      _ = (st.gammaNum : Int) * (P : Int) * (n : Int) * ((P : Int) * (st.gammaDen : Int)) := by
          rw [← Int.mul_assoc ((st.gammaNum : Int) * (P : Int)) (n : Int) (P : Int),
              Int.mul_assoc ((st.gammaNum : Int) * (P : Int) * (n : Int)) (P : Int) (st.gammaDen : Int)]
  rw [Int.sub_mul, Int.add_mul, Int.neg_mul, h1, h2]
  omega

/-- When transverse coupling vanishes (`gammaNum = 0`), uniform replicas recover the exact
    classical Ising energy `isingEnergy H s`. -/
theorem trotterEnergy_uniform_zero_gamma {P n : Nat} (hP : 0 < P)
    (H : IsingHamiltonian n) (st : TrotterState P n) (s : SpinConfig n)
    (hg0 : st.gammaNum = 0) :
    (trotterEnergy hP H { st with replicas := fun _ => s }).equiv
      (ExactRat.ofInt (isingEnergy H s)) := by
  cases st with
  | mk reps gNum gDen gDenPos bNum bDen bDenPos stepIdx =>
    dsimp only at hg0 ⊢
    subst hg0
    have hu := trotterEnergy_uniform hP H
      { replicas := reps, gammaNum := 0, gammaDen := gDen, gammaDenPos := gDenPos,
        betaNum := bNum, betaDen := bDen, betaDenPos := bDenPos, stepIdx := stepIdx } s
    unfold ExactRat.equiv ExactRat.ofInt at hu ⊢
    unfold ExactRat.sub ExactRat.add ExactRat.neg at hu
    dsimp only at hu ⊢
    simp only [Int.natCast_zero, Int.zero_mul, Int.neg_zero, Int.add_zero, Nat.one_mul,
      Int.natCast_one, Int.mul_one] at hu ⊢
    have hdenNe : (gDen : Int) ≠ 0 := by omega
    have hmul :
        (trotterEnergy hP H
          { replicas := fun _ => s, gammaNum := 0, gammaDen := gDen, gammaDenPos := gDenPos,
            betaNum := bNum, betaDen := bDen, betaDenPos := bDenPos, stepIdx := stepIdx }).num *
          (gDen : Int) =
        (isingEnergy H s *
          ((trotterEnergy hP H
            { replicas := fun _ => s, gammaNum := 0, gammaDen := gDen, gammaDenPos := gDenPos,
              betaNum := bNum, betaDen := bDen, betaDenPos := bDenPos, stepIdx := stepIdx }).den : Int)) *
          (gDen : Int) := by
      rw [hu, Int.mul_assoc, Int.mul_assoc]
      congr 1
      rw [Int.mul_comm (gDen : Int)]
    exact Int.eq_of_mul_eq_mul_right hdenNe hmul

/-- Under non-trivial stoquastic coupling (`isStoquasticCoupling st.gammaNum st.gammaDen`),
    the ferromagnetic inter-replica coupling weight is strictly positive and every replica
    configuration satisfies the exact alignment lower bound on `trotterEnergyScaled`. -/
theorem trotterEnergyScaled_stoquastic_alignment_bound {P n : Nat} (hP : 0 < P)
    (H : IsingHamiltonian n) (st : TrotterState P n)
    (hstoq : isStoquasticCoupling st.gammaNum st.gammaDen) :
    0 < (P : Int) * (st.gammaNum : Int) ∧
    (st.gammaDen : Int) * trotterClassicalSum H st.replicas -
      (P : Int) * (st.gammaNum : Int) * ((P : Int) * (n : Int)) ≤
      trotterEnergyScaled hP H st := by
  have hpos : 0 < (P : Int) * (st.gammaNum : Int) := by
    have h1 : (0 : Int) < (P : Int) := by omega
    have h2 : (0 : Int) < (st.gammaNum : Int) := by have := hstoq.1; omega
    exact Int.mul_pos h1 h2
  refine ⟨hpos, ?_⟩
  unfold trotterEnergyScaled
  have hle := trotterReplicaCoupling_le_max hP st.replicas
  have hmul := Int.mul_le_mul_of_nonneg_left hle (Int.le_of_lt hpos)
  omega

/-- Flip spin `i` in a single Trotter replica `k`. -/
def flipReplicaSpin {P n : Nat} (replicas : Fin P → SpinConfig n)
    (k : Fin P) (i : Fin n) : Fin P → SpinConfig n :=
  fun r => if r = k then flipSpin (replicas r) i else replicas r

/-- Non-local imaginary-time worldline cluster flip across all `P` replicas at site `i`. -/
def clusterFlipReplicas {P n : Nat} (replicas : Fin P → SpinConfig n)
    (i : Fin n) : Fin P → SpinConfig n :=
  fun r => flipSpin (replicas r) i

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

private theorem mod_add_one_eq_iff {P k k0 : Nat} (hP2 : 2 ≤ P) (hk : k < P) (hk0 : k0 < P) :
    (k + 1) % P = k0 ↔ k = (k0 + P - 1) % P := by
  by_cases hz : k0 = 0
  · subst hz
    have hprev : (0 + P - 1) % P = P - 1 := by
      have h0 : 0 + P - 1 = P - 1 := by omega
      rw [h0]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hprev]
    constructor
    · intro h
      by_cases hlt : k + 1 < P
      · rw [Nat.mod_eq_of_lt hlt] at h; omega
      · omega
    · intro h; subst h
      have hsum : P - 1 + 1 = P := by omega
      rw [hsum, Nat.mod_self]
  · have hprev : (k0 + P - 1) % P = k0 - 1 := by
      have h1 : k0 + P - 1 = (k0 - 1) + P := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hprev]
    constructor
    · intro h
      by_cases hlt : k + 1 < P
      · rw [Nat.mod_eq_of_lt hlt] at h; omega
      · have hEq : k + 1 = P := by omega
        rw [hEq, Nat.mod_self] at h; omega
    · intro h; subst h
      have h1 : k0 - 1 + 1 = k0 := by omega
      rw [h1, Nat.mod_eq_of_lt hk0]

private theorem prev_ne_self {P k0 : Nat} (hP2 : 2 ≤ P) (hk0 : k0 < P) :
    (k0 + P - 1) % P ≠ k0 := by
  by_cases hz : k0 = 0
  · subst hz
    have hprev : (0 + P - 1) % P = P - 1 := by
      have h0 : 0 + P - 1 = P - 1 := by omega
      rw [h0]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hprev]; omega
  · have hprev : (k0 + P - 1) % P = k0 - 1 := by
      have h1 : k0 + P - 1 = (k0 - 1) + P := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hprev]; omega

private theorem next_ne_self {P k0 : Nat} (hP2 : 2 ≤ P) (hk0 : k0 < P) :
    (k0 + 1) % P ≠ k0 := by
  by_cases hlt : k0 + 1 < P
  · rw [Nat.mod_eq_of_lt hlt]; omega
  · have hEq : k0 + 1 = P := by omega
    rw [hEq, Nat.mod_self]; omega

private theorem trotterClassicalSum_singleFlip {P n : Nat} (H : IsingHamiltonian n)
    (replicas : Fin P → SpinConfig n) (k0 : Fin P) (i0 : Fin n) :
    trotterClassicalSum H (flipReplicaSpin replicas k0 i0) - trotterClassicalSum H replicas =
      2 * spinVal (replicas k0 i0) * localField H (replicas k0) i0 := by
  unfold trotterClassicalSum
  rw [← sumInt_sub]
  rw [sumInt_single P k0.val _ k0.isLt]
  · simp only [k0.isLt, ↓reduceDIte, flipReplicaSpin, ↓reduceIte]
    exact isingEnergy_flip H (replicas k0) i0
  · intro k hk hne
    simp only [hk, ↓reduceDIte, flipReplicaSpin]
    have hfinNe : (⟨k, hk⟩ : Fin P) ≠ k0 := fun h => hne (congrArg Fin.val h)
    simp [hfinNe]

private theorem trotterReplicaCoupling_singleFlip {P n : Nat} (hP : 0 < P)
    (replicas : Fin P → SpinConfig n) (k0 : Fin P) (i0 : Fin n) :
    trotterReplicaCoupling hP (flipReplicaSpin replicas k0 i0) -
      trotterReplicaCoupling hP replicas =
    if P ≤ 1 then 0
    else
      -(2 * spinVal (replicas k0 i0) *
        (spinVal (replicas ⟨(k0.val + P - 1) % P, Nat.mod_lt _ hP⟩ i0) +
         spinVal (replicas ⟨(k0.val + 1) % P, Nat.mod_lt _ hP⟩ i0))) := by
  let r' := flipReplicaSpin replicas k0 i0
  have hspin_ne : ∀ (a : Fin P) (j : Nat) (hj : j < n), j ≠ i0.val →
      spinAt (r' a) j = spinAt (replicas a) j := by
    intro a j hj hne
    unfold r' flipReplicaSpin
    by_cases ha : a = k0
    · subst ha
      simp only [↓reduceIte]
      rw [spinAt_flip (replicas a) i0 j hj]
      simp [hne]
    · simp [ha]
  have hspin_eq : ∀ (a : Fin P),
      spinAt (r' a) i0.val =
        if a = k0 then -spinVal (replicas k0 i0) else spinVal (replicas a i0) := by
    intro a
    unfold r' flipReplicaSpin
    by_cases ha : a = k0
    · subst ha
      simp only [↓reduceIte]
      rw [spinAt_flip (replicas a) i0 i0.val i0.isLt, spinAt_lt _ i0.val i0.isLt]
      simp
    · simp only [ha, ↓reduceIte]
      exact spinAt_lt _ i0.val i0.isLt
  have hterm : ∀ (k : Nat) (hk : k < P),
      let kFin : Fin P := ⟨k, hk⟩
      let kNext : Fin P := ⟨(k + 1) % P, Nat.mod_lt _ hP⟩
      sumInt n (fun j => spinAt (r' kFin) j * spinAt (r' kNext) j) -
      sumInt n (fun j => spinAt (replicas kFin) j * spinAt (replicas kNext) j) =
        spinAt (r' kFin) i0.val * spinAt (r' kNext) i0.val -
        spinVal (replicas kFin i0) * spinVal (replicas kNext i0) := by
    intro k hk
    dsimp only
    rw [← sumInt_sub]
    rw [sumInt_single n i0.val _ i0.isLt]
    · rw [spinAt_lt (replicas ⟨k, hk⟩) i0.val i0.isLt,
          spinAt_lt (replicas ⟨(k + 1) % P, Nat.mod_lt _ hP⟩) i0.val i0.isLt]
    · intro j hj hne
      rw [hspin_ne _ j hj hne, hspin_ne _ j hj hne]
      omega
  unfold trotterReplicaCoupling
  rw [← sumInt_sub]
  by_cases hP1 : P ≤ 1
  · simp only [hP1, ↓reduceIte]
    apply sumInt_zero_fn
    intro k hk
    simp only [hk, ↓reduceDIte]
    rw [hterm k hk]
    have hPeq : P = 1 := by omega
    have hk0_eq : (⟨k, hk⟩ : Fin P) = k0 := Fin.ext (by omega)
    have hkn_eq : (⟨(k + 1) % P, Nat.mod_lt _ hP⟩ : Fin P) = k0 := Fin.ext (by omega)
    rw [hspin_eq, hspin_eq, hk0_eq, hkn_eq]
    simp [Int.neg_mul, Int.mul_neg]
  · simp only [hP1, ↓reduceIte]
    have hP2 : 2 ≤ P := by omega
    let kPrev : Fin P := ⟨(k0.val + P - 1) % P, Nat.mod_lt _ hP⟩
    let kNext0 : Fin P := ⟨(k0.val + 1) % P, Nat.mod_lt _ hP⟩
    have hprev_ne : kPrev.val ≠ k0.val := prev_ne_self hP2 k0.isLt
    have hnext_ne : kNext0.val ≠ k0.val := next_ne_self hP2 k0.isLt
    have hpoint : ∀ k, k < P →
        (if hk : k < P then
          sumInt n (fun j => spinAt (r' ⟨k, hk⟩) j * spinAt (r' ⟨(k + 1) % P, Nat.mod_lt _ hP⟩) j)
        else 0) -
        (if hk : k < P then
          sumInt n (fun j => spinAt (replicas ⟨k, hk⟩) j * spinAt (replicas ⟨(k + 1) % P, Nat.mod_lt _ hP⟩) j)
        else 0) =
        (if k = k0.val then -(2 * spinVal (replicas k0 i0) * spinVal (replicas kNext0 i0)) else 0) +
        (if k = kPrev.val then -(2 * spinVal (replicas k0 i0) * spinVal (replicas kPrev i0)) else 0) := by
      intro k hk
      simp only [hk, ↓reduceDIte]
      rw [hterm k hk, hspin_eq, hspin_eq]
      by_cases h1 : k = k0.val
      · have hfin : (⟨k, hk⟩ : Fin P) = k0 := Fin.ext h1
        have hkn : (⟨(k + 1) % P, Nat.mod_lt _ hP⟩ : Fin P) = kNext0 := Fin.ext (by simp [kNext0, h1])
        have hkn_ne : kNext0 ≠ k0 := fun h => hnext_ne (congrArg Fin.val h)
        have hne_prev : k ≠ kPrev.val := by omega
        rw [hfin, hkn]
        simp only [↓reduceIte, hkn_ne, hne_prev, Int.neg_mul]
        have hmul : 2 * spinVal (replicas k0 i0) * spinVal (replicas kNext0 i0) =
            spinVal (replicas k0 i0) * spinVal (replicas kNext0 i0) +
            spinVal (replicas k0 i0) * spinVal (replicas kNext0 i0) := by
          rw [Int.mul_assoc]; omega
        omega
      · have hfin_ne : (⟨k, hk⟩ : Fin P) ≠ k0 := fun h => h1 (congrArg Fin.val h)
        by_cases h2 : k = kPrev.val
        · have hfp : (⟨k, hk⟩ : Fin P) = kPrev := Fin.ext h2
          have hkn_val : (k + 1) % P = k0.val :=
            (mod_add_one_eq_iff hP2 hk k0.isLt).mpr h2
          have hkn : (⟨(k + 1) % P, Nat.mod_lt _ hP⟩ : Fin P) = k0 := Fin.ext hkn_val
          have hprev_ne_fin : kPrev ≠ k0 := fun h => hprev_ne (congrArg Fin.val h)
          rw [hkn, hfp]
          simp only [hprev_ne_fin, ↓reduceIte, h2, Int.mul_neg]
          rw [Int.mul_comm (spinVal (replicas kPrev i0)) (spinVal (replicas k0 i0))]
          have hmul : 2 * spinVal (replicas k0 i0) * spinVal (replicas kPrev i0) =
              spinVal (replicas k0 i0) * spinVal (replicas kPrev i0) +
              spinVal (replicas k0 i0) * spinVal (replicas kPrev i0) := by
            rw [Int.mul_assoc]; omega
          omega
        · have hkn_ne_val : (k + 1) % P ≠ k0.val := by
            intro heq
            exact h2 ((mod_add_one_eq_iff hP2 hk k0.isLt).mp heq)
          have hkn_ne : (⟨(k + 1) % P, Nat.mod_lt _ hP⟩ : Fin P) ≠ k0 :=
            fun h => hkn_ne_val (congrArg Fin.val h)
          simp [hfin_ne, hkn_ne, h1, h2]
    rw [sumInt_congr P _ _ hpoint, sumInt_add]
    have hs1 : sumInt P (fun k =>
        if k = k0.val then -(2 * spinVal (replicas k0 i0) * spinVal (replicas kNext0 i0)) else 0) =
      -(2 * spinVal (replicas k0 i0) * spinVal (replicas kNext0 i0)) := by
      rw [sumInt_single P k0.val _ k0.isLt (fun k _ hne => by simp [hne])]
      simp
    have hs2 : sumInt P (fun k =>
        if k = kPrev.val then -(2 * spinVal (replicas k0 i0) * spinVal (replicas kPrev i0)) else 0) =
      -(2 * spinVal (replicas k0 i0) * spinVal (replicas kPrev i0)) := by
      rw [sumInt_single P kPrev.val _ kPrev.isLt (fun k _ hne => by simp [hne])]
      simp
    dsimp only [kPrev, kNext0] at hs1 hs2
    rw [hs1, hs2, Int.mul_add]
    omega

/-- **Exact Single-Spin-Flip Trotter Energy Delta Theorem (`trotterEnergyScaled_singleFlip_eq_delta`):**
    For ALL replica counts `P ≥ 1`, flipping spin `i` in replica `k` changes the cleared-denominator
    Trotter energy `trotterEnergyScaled` by **identically** `trotterSingleFlipDelta hP H st k i`! -/
theorem trotterEnergyScaled_singleFlip_eq_delta {P n : Nat} (hP : 0 < P)
    (H : IsingHamiltonian n) (st : TrotterState P n) (k : Fin P) (i : Fin n) :
    trotterEnergyScaled hP H { st with replicas := flipReplicaSpin st.replicas k i } -
      trotterEnergyScaled hP H st =
    trotterSingleFlipDelta hP H st k i := by
  unfold trotterEnergyScaled trotterSingleFlipDelta
  dsimp only
  have hcl := trotterClassicalSum_singleFlip H st.replicas k i
  have hcp := trotterReplicaCoupling_singleFlip hP st.replicas k i
  have h1 : (st.gammaDen : Int) * trotterClassicalSum H (flipReplicaSpin st.replicas k i) -
      (st.gammaDen : Int) * trotterClassicalSum H st.replicas =
      (st.gammaDen : Int) * (2 * spinVal (st.replicas k i) * localField H (st.replicas k) i) := by
    rw [← Int.mul_sub, hcl]
  have h2 : (P : Int) * (st.gammaNum : Int) *
      trotterReplicaCoupling hP (flipReplicaSpin st.replicas k i) -
      (P : Int) * (st.gammaNum : Int) * trotterReplicaCoupling hP st.replicas =
      (P : Int) * (st.gammaNum : Int) *
        (if P ≤ 1 then 0
         else
           -(2 * spinVal (st.replicas k i) *
             (spinVal (st.replicas ⟨(k.val + P - 1) % P, Nat.mod_lt _ hP⟩ i) +
              spinVal (st.replicas ⟨(k.val + 1) % P, Nat.mod_lt _ hP⟩ i)))) := by
    rw [← Int.mul_sub, hcp]
  split at h2
  · next hle =>
    simp only [hle, ↓reduceIte, Int.mul_zero] at h2 ⊢
    omega
  · next hgt =>
    simp only [hgt, ↓reduceIte] at h2 ⊢
    rw [Int.mul_neg] at h2
    omega

/-- **Worldline Cluster-Flip Coupling Invariance Theorem (`trotterReplicaCoupling_clusterFlip_invariant`):**
    Simultaneously flipping spin `i` across ALL `P` Trotter replicas leaves the
    ferromagnetic imaginary-time coupling `trotterReplicaCoupling` strictly invariant! -/
theorem trotterReplicaCoupling_clusterFlip_invariant {P n : Nat} (hP : 0 < P)
    (replicas : Fin P → SpinConfig n) (i : Fin n) :
    trotterReplicaCoupling hP (clusterFlipReplicas replicas i) =
      trotterReplicaCoupling hP replicas := by
  unfold trotterReplicaCoupling clusterFlipReplicas
  apply sumInt_congr
  intro k hk
  simp only [hk, ↓reduceDIte]
  apply sumInt_congr
  intro j hj
  rw [spinAt_flip _ i j hj, spinAt_flip _ i j hj]
  by_cases hji : j = i.val
  · simp [hji, Int.neg_mul, Int.mul_neg]
  · simp [hji]

/-- Exact cleared-denominator Trotter energy delta of a non-local worldline cluster flip:
    depends purely on the sum of classical single-flip deltas across all `P` replicas
    (inter-replica transverse coupling cancels identically!). -/
theorem trotterEnergyScaled_clusterFlip_eq_delta {P n : Nat} (hP : 0 < P)
    (H : IsingHamiltonian n) (st : TrotterState P n) (i : Fin n) :
    trotterEnergyScaled hP H { st with replicas := clusterFlipReplicas st.replicas i } -
      trotterEnergyScaled hP H st =
    (st.gammaDen : Int) * sumInt P (fun k =>
      if hk : k < P then
        2 * spinVal (st.replicas ⟨k, hk⟩ i) * localField H (st.replicas ⟨k, hk⟩) i
      else 0) := by
  unfold trotterEnergyScaled
  dsimp only
  rw [trotterReplicaCoupling_clusterFlip_invariant hP st.replicas i]
  have hcl : trotterClassicalSum H (clusterFlipReplicas st.replicas i) -
      trotterClassicalSum H st.replicas =
      sumInt P (fun k =>
        if hk : k < P then
          2 * spinVal (st.replicas ⟨k, hk⟩ i) * localField H (st.replicas ⟨k, hk⟩) i
        else 0) := by
    unfold trotterClassicalSum clusterFlipReplicas
    rw [← sumInt_sub]
    apply sumInt_congr
    intro k hk
    simp only [hk, ↓reduceDIte]
    exact isingEnergy_flip H (st.replicas ⟨k, hk⟩) i
  have hmul : (st.gammaDen : Int) * trotterClassicalSum H (clusterFlipReplicas st.replicas i) -
      (st.gammaDen : Int) * trotterClassicalSum H st.replicas =
      (st.gammaDen : Int) * sumInt P (fun k =>
        if hk : k < P then
          2 * spinVal (st.replicas ⟨k, hk⟩ i) * localField H (st.replicas ⟨k, hk⟩) i
        else 0) := by
    rw [← Int.mul_sub, hcl]
  omega

/-! ## Exact Float-Free Metropolis-Hastings (`min(1, e^(-βΔE))`) & Boltzmann Detailed Balance -/

/-- Exact factorial `n!` for alternating Taylor bounds of `e^(-s)` (`s ∈ [0, 1]`). -/
def isingFact : Nat → Nat
  | 0     => 1
  | n + 1 => (n + 1) * isingFact n

theorem isingFact_pos : ∀ n : Nat, 0 < isingFact n
  | 0     => Nat.zero_lt_one
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (isingFact_pos n)

/-- Exact `j`-th term `s^j / j!` of the alternating Taylor series for `e^(-s)`. -/
def expNegTerm (s : ExactRat) (j : Nat) : ExactRat :=
  (s.pow j).mul ⟨1, isingFact j, isingFact_pos j⟩

/-- Exact alternating Taylor partial sum `S_m(s) = ∑_{j=0}^{m} (-1)^j s^j / j!`. -/
def expNegSum (s : ExactRat) : Nat → ExactRat
  | 0     => ExactRat.one
  | j + 1 =>
    if (j + 1) % 2 == 0 then
      (expNegSum s j).add (expNegTerm s (j + 1))
    else
      (expNegSum s j).sub (expNegTerm s (j + 1))

/-- Exact rational lower bound `S_{2k+1}(s) ≤ e^(-s)` for any `s ∈ [0, 1]`. -/
def expNegLo (s : ExactRat) (k : Nat) : ExactRat :=
  expNegSum s (2 * k + 1)

/-- Exact rational upper bound `e^(-s) ≤ S_{2k}(s)` for any `s ∈ [0, 1]`. -/
def expNegHi (s : ExactRat) (k : Nat) : ExactRat :=
  expNegSum s (2 * k)

theorem expNegTerm_nonneg {s : ExactRat} (hs0 : ExactRat.zero.le s) (j : Nat) :
    ExactRat.zero.le (expNegTerm s j) :=
  ExactRat.zero_le_mul (ExactRat.pow_nonneg hs0 j)
    (by rw [ExactRat.nonneg_iff]; change 0 ≤ (1 : Int); omega)

theorem expNegTerm_antitone {s : ExactRat} (hs0 : ExactRat.zero.le s) (hs1 : s.le ExactRat.one) (j : Nat) :
    (expNegTerm s (j + 1)).le (expNegTerm s j) := by
  unfold expNegTerm
  have hfact : (⟨1, isingFact (j + 1), isingFact_pos (j + 1)⟩ : ExactRat).le
               ⟨1, isingFact j, isingFact_pos j⟩ := by
    change (1 : Int) * (isingFact j : Int) ≤ (1 : Int) * (isingFact (j + 1) : Int)
    have hfs : isingFact (j + 1) = (j + 1) * isingFact j := rfl
    have hmul : isingFact j ≤ (j + 1) * isingFact j := Nat.le_mul_of_pos_left _ (Nat.succ_pos j)
    rw [hfs]; omega
  have hpow : (s.pow (j + 1)).le (s.pow j) :=
    ExactRat.le_of_le_equiv_right
      (ExactRat.mul_le_mul_of_nonneg_left hs1 (ExactRat.pow_nonneg hs0 j))
      (ExactRat.mul_one_equiv (s.pow j))
  exact ExactRat.le_trans
    (ExactRat.mul_le_mul_of_nonneg_right hpow (by rw [ExactRat.nonneg_iff]; change 0 ≤ (1 : Int); omega))
    (ExactRat.mul_le_mul_of_nonneg_left hfact (ExactRat.pow_nonneg hs0 j))

theorem expNegLo_le_expNegHi {s : ExactRat} (hs0 : ExactRat.zero.le s) (k : Nat) :
    (expNegLo s k).le (expNegHi s k) := by
  unfold expNegLo expNegHi
  have hstep : expNegSum s (2 * k + 1) = (expNegSum s (2 * k)).sub (expNegTerm s (2 * k + 1)) := by
    change (if (2 * k + 1) % 2 == 0 then _ else _) = _
    have hodd : (2 * k + 1) % 2 = 1 := by omega
    simp [hodd]
  rw [hstep]
  have hnn := expNegTerm_nonneg hs0 (2 * k + 1)
  have hneg : (expNegTerm s (2 * k + 1)).neg.le ExactRat.zero := by
    rw [ExactRat.nonneg_iff] at hnn
    unfold ExactRat.le ExactRat.neg ExactRat.zero ExactRat.ofInt; dsimp only; omega
  exact ExactRat.le_of_le_equiv_right
    (ExactRat.add_le_add (ExactRat.le_refl _) hneg)
    (ExactRat.add_zero_equiv _)

theorem expNegLo_mono {s : ExactRat} (hs0 : ExactRat.zero.le s) (hs1 : s.le ExactRat.one) (k : Nat) :
    (expNegLo s k).le (expNegLo s (k + 1)) := by
  unfold expNegLo
  have h1 : expNegSum s (2 * (k + 1) + 1) =
      ((expNegSum s (2 * k + 1)).add (expNegTerm s (2 * k + 2))).sub (expNegTerm s (2 * k + 3)) := by
    have hidx : 2 * (k + 1) + 1 = (2 * k + 2) + 1 := by omega
    rw [hidx]
    have hs1 : expNegSum s ((2 * k + 2) + 1) = (expNegSum s (2 * k + 2)).sub (expNegTerm s (2 * k + 3)) := by
      change (if (2 * k + 2 + 1) % 2 == 0 then _ else _) = _
      have : (2 * k + 2 + 1) % 2 = 1 := by omega
      simp [this]
    have hs2 : expNegSum s (2 * k + 2) = (expNegSum s (2 * k + 1)).add (expNegTerm s (2 * k + 2)) := by
      change (if (2 * k + 1 + 1) % 2 == 0 then _ else _) = _
      have : (2 * k + 1 + 1) % 2 = 0 := by omega
      simp [this]
    rw [hs1, hs2]
  rw [h1]
  have hanti := expNegTerm_antitone hs0 hs1 (2 * k + 2)
  have hidx23 : 2 * k + 2 + 1 = 2 * k + 3 := by omega
  rw [hidx23] at hanti
  have hdiff : ExactRat.zero.le ((expNegTerm s (2 * k + 2)).sub (expNegTerm s (2 * k + 3))) := by
    unfold ExactRat.le at hanti
    unfold ExactRat.le ExactRat.zero ExactRat.ofInt ExactRat.sub ExactRat.add ExactRat.neg
    dsimp only at hanti ⊢
    simp only [Int.neg_mul]
    omega
  have hrearr : ((expNegSum s (2 * k + 1)).add ((expNegTerm s (2 * k + 2)).sub (expNegTerm s (2 * k + 3)))).equiv
      (((expNegSum s (2 * k + 1)).add (expNegTerm s (2 * k + 2))).sub (expNegTerm s (2 * k + 3))) := by
    unfold ExactRat.equiv ExactRat.sub ExactRat.add ExactRat.neg; dsimp only; simp only [Int.natCast_mul]; grind
  exact ExactRat.le_of_equiv_left (ExactRat.add_zero_equiv _).symm
    (ExactRat.le_of_le_equiv_right (ExactRat.add_le_add (ExactRat.le_refl _) hdiff) hrearr)

theorem expNegHi_anti {s : ExactRat} (hs0 : ExactRat.zero.le s) (hs1 : s.le ExactRat.one) (k : Nat) :
    (expNegHi s (k + 1)).le (expNegHi s k) := by
  unfold expNegHi
  have h1 : expNegSum s (2 * (k + 1)) =
      ((expNegSum s (2 * k)).sub (expNegTerm s (2 * k + 1))).add (expNegTerm s (2 * k + 2)) := by
    have hidx : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [hidx]
    have hs1 : expNegSum s ((2 * k + 1) + 1) = (expNegSum s (2 * k + 1)).add (expNegTerm s (2 * k + 2)) := by
      change (if (2 * k + 1 + 1) % 2 == 0 then _ else _) = _
      have : (2 * k + 1 + 1) % 2 = 0 := by omega
      simp [this]
    have hs2 : expNegSum s (2 * k + 1) = (expNegSum s (2 * k)).sub (expNegTerm s (2 * k + 1)) := by
      change (if (2 * k + 1) % 2 == 0 then _ else _) = _
      have : (2 * k + 1) % 2 = 1 := by omega
      simp [this]
    rw [hs1, hs2]
  rw [h1]
  have hanti := expNegTerm_antitone hs0 hs1 (2 * k + 1)
  have hidx12 : 2 * k + 1 + 1 = 2 * k + 2 := by omega
  rw [hidx12] at hanti
  have hdiff : ((expNegTerm s (2 * k + 1)).neg.add (expNegTerm s (2 * k + 2))).le ExactRat.zero := by
    unfold ExactRat.le at hanti
    unfold ExactRat.le ExactRat.zero ExactRat.ofInt ExactRat.add ExactRat.neg
    dsimp only at hanti ⊢
    simp only [Int.neg_mul]
    omega
  have hrearr : (((expNegSum s (2 * k)).sub (expNegTerm s (2 * k + 1))).add (expNegTerm s (2 * k + 2))).equiv
      ((expNegSum s (2 * k)).add ((expNegTerm s (2 * k + 1)).neg.add (expNegTerm s (2 * k + 2)))) := by
    unfold ExactRat.equiv ExactRat.sub ExactRat.add ExactRat.neg; dsimp only; simp only [Int.natCast_mul]; grind
  exact ExactRat.le_of_equiv_left hrearr
    (ExactRat.le_of_le_equiv_right (ExactRat.add_le_add (ExactRat.le_refl _) hdiff) (ExactRat.add_zero_equiv _))

theorem expNegLo_mono_le {s : ExactRat} (hs0 : ExactRat.zero.le s) (hs1 : s.le ExactRat.one)
    {k m : Nat} (hkm : k ≤ m) : (expNegLo s k).le (expNegLo s m) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  induction d with
  | zero => exact ExactRat.le_refl _
  | succ r ihr => exact ExactRat.le_trans (ihr (by omega)) (expNegLo_mono hs0 hs1 (k + r))

theorem expNegHi_anti_le {s : ExactRat} (hs0 : ExactRat.zero.le s) (hs1 : s.le ExactRat.one)
    {k m : Nat} (hkm : k ≤ m) : (expNegHi s m).le (expNegHi s k) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  induction d with
  | zero => exact ExactRat.le_refl _
  | succ r ihr => exact ExactRat.le_trans (expNegHi_anti hs0 hs1 (k + r)) (ihr (by omega))

theorem expNegLo_nonneg {s : ExactRat} (hs0 : ExactRat.zero.le s) (hs1 : s.le ExactRat.one) (k : Nat) :
    ExactRat.zero.le (expNegLo s k) := by
  have h0 : ExactRat.zero.le (expNegLo s 0) := by
    change ExactRat.zero.le (ExactRat.one.sub ((ExactRat.one.mul s).mul ⟨1, 1, by decide⟩))
    unfold ExactRat.le ExactRat.one ExactRat.ofInt at hs1
    unfold ExactRat.le ExactRat.zero ExactRat.one ExactRat.ofInt ExactRat.sub ExactRat.add ExactRat.neg ExactRat.mul
    dsimp only at hs1 ⊢; simp only [Int.natCast_mul]; grind
  exact ExactRat.le_trans h0 (expNegLo_mono_le hs0 hs1 (Nat.zero_le k))

theorem expNegHi_le_one {s : ExactRat} (hs0 : ExactRat.zero.le s) (hs1 : s.le ExactRat.one) (k : Nat) :
    (expNegHi s k).le ExactRat.one :=
  expNegHi_anti_le hs0 hs1 (Nat.zero_le k)

/-- Strictly positive lower bound `1/3 ≤ expNegLo s (k + 1)` for EVERY `s ∈ [0, 1]` and `k : Nat`
    via the exact algebraic factorization `6·S_3(s) - 2 = (1 - s)·(3 + (1 - s)²) ≥ 0`! -/
theorem expNegLo_succ_pos {s : ExactRat} (hs0 : ExactRat.zero.le s) (hs1 : s.le ExactRat.one) (k : Nat) :
    ExactRat.zero.lt (expNegLo s (k + 1)) := by
  have h1_3 : (⟨1, 3, by decide⟩ : ExactRat).le (expNegLo s 1) := by
    change (⟨1, 3, by decide⟩ : ExactRat).le
      ((((ExactRat.one.sub ((ExactRat.one.mul s).mul ⟨1, 1, by decide⟩)).add
         (((ExactRat.one.mul s).mul s).mul ⟨1, 2, by decide⟩)).sub
         ((((ExactRat.one.mul s).mul s).mul s).mul ⟨1, 6, by decide⟩)))
    have hsn : 0 ≤ s.num := (ExactRat.nonneg_iff s).mp hs0
    unfold ExactRat.le ExactRat.one ExactRat.ofInt at hs1
    unfold ExactRat.le ExactRat.one ExactRat.ofInt ExactRat.sub ExactRat.add ExactRat.neg ExactRat.mul
    dsimp only at hs1 ⊢
    simp only [Int.natCast_mul]
    have hsd : 0 < (s.den : Int) := by have := s.denPos; omega
    have hle : s.num ≤ (s.den : Int) := by omega
    have hfac : 0 ≤ ((s.den : Int) - s.num) * (3 * (s.den : Int) * (s.den : Int) +
        ((s.den : Int) - s.num) * ((s.den : Int) - s.num)) :=
      Int.mul_nonneg (by omega)
        (Int.add_nonneg
          (Int.mul_nonneg (Int.mul_nonneg (by omega) (Int.le_of_lt hsd)) (Int.le_of_lt hsd))
          (Int.mul_nonneg (by omega) (by omega)))
    have hcube : 0 ≤ ((s.den : Int) * (s.den : Int) * (s.den : Int)) :=
      Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt hsd) (Int.le_of_lt hsd)) (Int.le_of_lt hsd)
    have hbig := Int.mul_nonneg hfac hcube
    -- Cross-multiplied difference equals `2 * s.den^3 * (s.den - s.num) * (3*s.den^2 + (s.den - s.num)^2) ≥ 0`
    have hpoly : 4 * (s.den : Int) * (s.den : Int) * (s.den : Int) -
        6 * s.num * (s.den : Int) * (s.den : Int) +
        3 * s.num * s.num * (s.den : Int) -
        s.num * s.num * s.num =
        ((s.den : Int) - s.num) * (3 * (s.den : Int) * (s.den : Int) +
          ((s.den : Int) - s.num) * ((s.den : Int) - s.num)) := by grind
    grind
  have hge := ExactRat.le_trans h1_3 (expNegLo_mono_le hs0 hs1 (by omega : 1 ≤ k + 1))
  unfold ExactRat.le at hge
  unfold ExactRat.lt ExactRat.zero ExactRat.ofInt; dsimp only at hge ⊢
  have hd : 0 < ((expNegLo s (k + 1)).den : Int) := by have := (expNegLo s (k + 1)).denPos; omega
  omega

/-- Exact rational error bound: `expNegHi s k - expNegLo s k ≤ 1 / (2k + 1)!`. -/
theorem expNegHi_sub_expNegLo_le {s : ExactRat} (hs0 : ExactRat.zero.le s) (hs1 : s.le ExactRat.one) (k : Nat) :
    ((expNegHi s k).sub (expNegLo s k)).le ⟨1, isingFact (2 * k + 1), isingFact_pos (2 * k + 1)⟩ := by
  unfold expNegHi expNegLo
  have hstep : expNegSum s (2 * k + 1) = (expNegSum s (2 * k)).sub (expNegTerm s (2 * k + 1)) := by
    change (if (2 * k + 1) % 2 == 0 then _ else _) = _
    have : (2 * k + 1) % 2 = 1 := by omega
    simp [this]
  rw [hstep]
  have hdiff : ((expNegSum s (2 * k)).sub ((expNegSum s (2 * k)).sub (expNegTerm s (2 * k + 1)))).equiv
      (expNegTerm s (2 * k + 1)) := by
    unfold ExactRat.equiv ExactRat.sub ExactRat.add ExactRat.neg; dsimp only; simp only [Int.natCast_mul]; grind
  apply ExactRat.le_of_equiv_left hdiff
  unfold expNegTerm
  exact ExactRat.le_of_le_equiv_right
    (ExactRat.mul_le_mul_of_nonneg_right (ExactRat.pow_le_one hs0 hs1 (2 * k + 1))
      (by rw [ExactRat.nonneg_iff]; change 0 ≤ (1 : Int); omega))
    (ExactRat.one_mul_equiv _)

/-- Unit-step rational `1 / D ∈ (0, 1]` for any positive denominator `0 < D`. -/
def unitStepRat (D : Nat) (hD : 0 < D) : ExactRat :=
  { num := 1, den := D, denPos := hD }

theorem unitStepRat_bounds (D : Nat) (hD : 0 < D) :
    ExactRat.zero.le (unitStepRat D hD) ∧ (unitStepRat D hD).le ExactRat.one := by
  unfold ExactRat.le unitStepRat ExactRat.zero ExactRat.one ExactRat.ofInt; dsimp only; omega

/-- Exact rational lower bound for `e^(-N / D) = (e^(-1 / D))^N` at Taylor precision `k`. -/
def expNegScaledLo (D : Nat) (hD : 0 < D) (N k : Nat) : ExactRat :=
  (expNegLo (unitStepRat D hD) k).pow N

/-- Exact rational upper bound for `e^(-N / D) = (e^(-1 / D))^N` at Taylor precision `k`. -/
def expNegScaledHi (D : Nat) (hD : 0 < D) (N k : Nat) : ExactRat :=
  (expNegHi (unitStepRat D hD) k).pow N

/-- Fast reduced-fraction lower bound for `e^(-N / D)` (provably `equiv` to `expNegScaledLo`). -/
def expNegScaledLoFast (D : Nat) (hD : 0 < D) (N k : Nat) : ExactRat :=
  (expNegLo (unitStepRat D hD) k).powFast N

/-- Fast reduced-fraction upper bound for `e^(-N / D)` (provably `equiv` to `expNegScaledHi`). -/
def expNegScaledHiFast (D : Nat) (hD : 0 < D) (N k : Nat) : ExactRat :=
  (expNegHi (unitStepRat D hD) k).powFast N

theorem expNegScaledLoFast_equiv (D : Nat) (hD : 0 < D) (N k : Nat) :
    (expNegScaledLoFast D hD N k).equiv (expNegScaledLo D hD N k) :=
  ExactRat.powFast_equiv _ N

theorem expNegScaledHiFast_equiv (D : Nat) (hD : 0 < D) (N k : Nat) :
    (expNegScaledHiFast D hD N k).equiv (expNegScaledHi D hD N k) :=
  ExactRat.powFast_equiv _ N

theorem expNegScaled_sandwich (D : Nat) (hD : 0 < D) (N k : Nat) :
    ExactRat.zero.le (expNegScaledLo D hD N k) ∧
    (expNegScaledLo D hD N k).le (expNegScaledHi D hD N k) ∧
    (expNegScaledHi D hD N k).le ExactRat.one := by
  have ⟨hs0, hs1⟩ := unitStepRat_bounds D hD
  have hlo0 := expNegLo_nonneg hs0 hs1 k
  have hhi0 := ExactRat.le_trans hlo0 (expNegLo_le_expNegHi hs0 k)
  exact ⟨ExactRat.pow_nonneg hlo0 N,
         ExactRat.pow_mono hlo0 (expNegLo_le_expNegHi hs0 k) N,
         ExactRat.pow_le_one hhi0 (expNegHi_le_one hs0 hs1 k) N⟩

/-- Certified float-free Metropolis-Hastings acceptance decision for `u / 2^64 < e^(-N / D)`
    at Taylor precision `k`: returns `some true` ONLY when `u / 2^64 < expNegScaledLo`,
    `some false` ONLY when `expNegScaledHi ≤ u / 2^64`, and `none` if `u / 2^64` falls
    strictly inside the `[lo, hi]` bracket (triggering higher precision refinement). -/
def acceptMetropolisCert (D : Nat) (hD : 0 < D) (N k : Nat) (u : U64) : Option Bool :=
  let uRat : ExactRat := { num := (u.toNat : Int), den := 2 ^ 64, denPos := Nat.two_pow_pos 64 }
  let lo := expNegScaledLoFast D hD N k
  let hi := expNegScaledHiFast D hD N k
  if uRat.lt lo then some true
  else if hi.le uRat then some false
  else none

/-- Soundness of `acceptMetropolisCert`: every certified accept/reject holds for ALL
    higher Taylor precisions `m ≥ k` (and therefore for the exact real `e^(-N / D)`!). -/
theorem acceptMetropolisCert_sound (D : Nat) (hD : 0 < D) (N k : Nat) (u : U64) :
    let uRat : ExactRat := { num := (u.toNat : Int), den := 2 ^ 64, denPos := Nat.two_pow_pos 64 }
    (acceptMetropolisCert D hD N k u = some true →
      ∀ m : Nat, k ≤ m → uRat.lt (expNegScaledLo D hD N m) ∧ uRat.lt (expNegScaledHi D hD N m)) ∧
    (acceptMetropolisCert D hD N k u = some false →
      ∀ m : Nat, k ≤ m → (expNegScaledLo D hD N m).le uRat ∧ (expNegScaledHi D hD N m).le uRat) := by
  have ⟨hs0, hs1⟩ := unitStepRat_bounds D hD
  have hlt_of_eqv : ∀ {x y z : ExactRat}, x.lt y → y.equiv z → x.lt z := by
    intro x y z hxy hyz
    unfold ExactRat.lt ExactRat.equiv at *
    have hx : (0 : Int) < (x.den : Int) := by have := x.denPos; omega
    have hy : (0 : Int) < (y.den : Int) := by have := y.denPos; omega
    have hz : (0 : Int) < (z.den : Int) := by have := z.denPos; omega
    have h1 := Int.mul_lt_mul_of_pos_right hxy hz
    have h2 : x.num * (z.den : Int) * (y.den : Int) < z.num * (x.den : Int) * (y.den : Int) := by
      have hmid : y.num * (x.den : Int) * (z.den : Int) = z.num * (y.den : Int) * (x.den : Int) := by
        rw [Int.mul_right_comm y.num (x.den : Int) (z.den : Int), hyz]
      rw [Int.mul_right_comm x.num (z.den : Int) (y.den : Int),
          Int.mul_right_comm z.num (x.den : Int) (y.den : Int)]
      exact hmid ▸ h1
    exact Int.lt_of_mul_lt_mul_right h2 (Int.le_of_lt hy)
  have hlt_le : ∀ {x y z : ExactRat}, x.lt y → y.le z → x.lt z := by
    intro x y z hxy hyz
    unfold ExactRat.lt ExactRat.le at *
    have hx : (0 : Int) < (x.den : Int) := by have := x.denPos; omega
    have hy : (0 : Int) < (y.den : Int) := by have := y.denPos; omega
    have hz : (0 : Int) < (z.den : Int) := by have := z.denPos; omega
    have h1 := Int.mul_lt_mul_of_pos_right hxy hz
    have h2 := Int.mul_le_mul_of_nonneg_right hyz (Int.le_of_lt hx)
    have hmid : y.num * (x.den : Int) * (z.den : Int) = y.num * (z.den : Int) * (x.den : Int) :=
      Int.mul_right_comm y.num (x.den : Int) (z.den : Int)
    have h3 : x.num * (z.den : Int) * (y.den : Int) < z.num * (x.den : Int) * (y.den : Int) := by
      rw [Int.mul_right_comm x.num (z.den : Int) (y.den : Int),
          Int.mul_right_comm z.num (x.den : Int) (y.den : Int)]
      exact Int.lt_of_lt_of_le h1 (hmid ▸ h2)
    exact Int.lt_of_mul_lt_mul_right h3 (Int.le_of_lt hy)
  dsimp only
  constructor
  · intro htrue m hkm
    unfold acceptMetropolisCert at htrue; dsimp only at htrue
    split at htrue
    · next hlt =>
      have hlt_k := hlt_of_eqv hlt (expNegScaledLoFast_equiv D hD N k)
      have hmono := ExactRat.pow_mono (expNegLo_nonneg hs0 hs1 k) (expNegLo_mono_le hs0 hs1 hkm) N
      have hlo_m := hlt_le hlt_k hmono
      exact ⟨hlo_m, hlt_le hlo_m (expNegScaled_sandwich D hD N m).2.1⟩
    · split at htrue <;> cases htrue
  · intro hfalse m hkm
    unfold acceptMetropolisCert at hfalse; dsimp only at hfalse
    split at hfalse
    · cases hfalse
    · split at hfalse
      · next hle =>
        have hle_k := ExactRat.le_of_equiv_left (expNegScaledHiFast_equiv D hD N k).symm hle
        have hhi_m_nn := ExactRat.le_trans (expNegLo_nonneg hs0 hs1 m) (expNegLo_le_expNegHi hs0 m)
        have hanti := ExactRat.pow_mono hhi_m_nn (expNegHi_anti_le hs0 hs1 hkm) N
        have hhi_m := ExactRat.le_trans hanti hle_k
        exact ⟨ExactRat.le_trans (expNegScaled_sandwich D hD N m).2.1 hhi_m, hhi_m⟩
      · cases hfalse

/-- Exact float-free Metropolis-Hastings acceptance test `min(1, e^(-β·ΔE))` driven by
    64-bit entropy `u` (REPLACING the broken `1 / (1 + βΔE)` detailed-balance violation!).
    Always accepts `dEScaled ≤ 0`; for `dEScaled > 0`, tests `u / 2^64 < e^(-(betaNum·dEScaled) / (P·gammaDen·betaDen))`
    using exact rational alternating Taylor bounds (precision `k = 12` gives error `< 1/25! < 2^-83 ≪ 2^-64`,
    falling back to `k = 16` on any sub-ULP boundary). -/
def acceptDeltaExact (P gammaDen betaNum betaDen : Nat) (dEScaled : Int) (u : U64) : Bool :=
  if dEScaled ≤ 0 then true
  else if hD : 0 < P * gammaDen * betaDen then
    let D := P * gammaDen * betaDen
    let N := betaNum * dEScaled.toNat
    if 65 * D ≤ N then
      decide (u.toNat = 0)
    else
      match acceptMetropolisCert D hD N 12 u with
      | some b => b
      | none   =>
        match acceptMetropolisCert D hD N 16 u with
        | some b => b
        | none   => false
  else false

/-! ### Exact Boltzmann Detailed Balance Theorem (`metropolis_exact_detailed_balance`) -/

/-- Exact integer lower bound `E_min(H) ≤ E(s)` for every spin configuration `s : SpinConfig n`. -/
def isingEnergyLowerBound {n : Nat} (H : IsingHamiltonian n) : Int :=
  -sumPairs n (fun i j => ((H.J i j).natAbs : Int)) -
   sumInt n (fun i => ((H.h i).natAbs : Int))

theorem isingEnergy_ge_lowerBound {n : Nat} (H : IsingHamiltonian n) (s : SpinConfig n) :
    isingEnergyLowerBound H ≤ isingEnergy H s := by
  unfold isingEnergyLowerBound isingEnergy
  have hterm_le : ∀ (c : Int) (b : Int), (b = -1 ∨ b = 1) → c * b ≤ (c.natAbs : Int) := by
    intro c b hb; rcases hb with rfl | rfl <;> omega
  have hp : sumPairs n (fun i j => H.J i j * spinAt s i * spinAt s j) ≤
            sumPairs n (fun i j => ((H.J i j).natAbs : Int)) := by
    unfold sumPairs
    apply sumInt_le_sumInt; intro j hj
    apply sumInt_le_sumInt; intro i hi
    have hsi : spinAt s i = -1 ∨ spinAt s i = 1 := by
      rw [spinAt_lt s i (by omega)]; cases s ⟨i, by omega⟩ <;> simp [spinVal]
    have hsj : spinAt s j = -1 ∨ spinAt s j = 1 := by
      rw [spinAt_lt s j hj]; cases s ⟨j, hj⟩ <;> simp [spinVal]
    have hmul : spinAt s i * spinAt s j = -1 ∨ spinAt s i * spinAt s j = 1 := by
      rcases hsi with h1 | h1 <;> rcases hsj with h2 | h2 <;> simp [h1, h2]
    dsimp only
    rw [Int.mul_assoc]
    exact hterm_le (H.J i j) (spinAt s i * spinAt s j) hmul
  have hl : sumInt n (fun i => H.h i * spinAt s i) ≤
            sumInt n (fun i => ((H.h i).natAbs : Int)) := by
    apply sumInt_le_sumInt; intro i hi
    have hsi : spinAt s i = -1 ∨ spinAt s i = 1 := by
      rw [spinAt_lt s i hi]; cases s ⟨i, hi⟩ <;> simp [spinVal]
    exact hterm_le (H.h i) (spinAt s i) hsi
  omega

/-- Check whether `x` and `y` differ by exactly one single-spin flip (`∃ i, y = flipSpin x i`). -/
def isSingleFlipNeighbor {n : Nat} (x y : SpinConfig n) : Bool :=
  (List.finRange n).any (fun i => (List.finRange n).all (fun j => y j == flipSpin x i j))

theorem isSingleFlipNeighbor_iff {n : Nat} (x y : SpinConfig n) :
    isSingleFlipNeighbor x y = true ↔ ∃ i : Fin n, y = flipSpin x i := by
  unfold isSingleFlipNeighbor
  rw [List.any_eq_true]
  constructor
  · rintro ⟨i, _, hall⟩
    refine ⟨i, funext (fun j => ?_)⟩
    exact beq_iff_eq.mp (List.all_eq_true.mp hall j (List.mem_finRange j))
  · rintro ⟨i, rfl⟩
    exact ⟨i, List.mem_finRange i, List.all_eq_true.mpr (fun j _ => beq_self_eq_true _)⟩

theorem isSingleFlipNeighbor_symm {n : Nat} (x y : SpinConfig n) :
    isSingleFlipNeighbor x y = isSingleFlipNeighbor y x := by
  apply Bool.eq_iff_iff.mpr
  rw [isSingleFlipNeighbor_iff, isSingleFlipNeighbor_iff]
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨i, (flipSpin_involutive x i).symm⟩
  · rintro ⟨i, rfl⟩; exact ⟨i, (flipSpin_involutive y i).symm⟩

/-- Exact unnormalized Boltzmann weight lower/upper rational envelope
    `π̃(x) = e^(-β · (E(x) - E_min))` at Taylor precision `k`. -/
def boltzmannWeightLo {n : Nat} (H : IsingHamiltonian n) (betaNum betaDen : Nat)
    (hDen : 0 < betaDen) (k : Nat) (x : SpinConfig n) : ExactRat :=
  expNegScaledLo betaDen hDen (betaNum * (isingEnergy H x - isingEnergyLowerBound H).toNat) k

def boltzmannWeightHi {n : Nat} (H : IsingHamiltonian n) (betaNum betaDen : Nat)
    (hDen : 0 < betaDen) (k : Nat) (x : SpinConfig n) : ExactRat :=
  expNegScaledHi betaDen hDen (betaNum * (isingEnergy H x - isingEnergyLowerBound H).toNat) k

/-- Exact Metropolis-Hastings acceptance probability `min(1, e^(-β·(E(y) - E(x))))`
    lower and upper rational envelopes at Taylor precision `k`. -/
def metropolisAcceptLo {n : Nat} (H : IsingHamiltonian n) (betaNum betaDen : Nat)
    (hDen : 0 < betaDen) (k : Nat) (x y : SpinConfig n) : ExactRat :=
  if isingEnergy H y ≤ isingEnergy H x then
    ExactRat.one
  else
    expNegScaledLo betaDen hDen (betaNum * (isingEnergy H y - isingEnergy H x).toNat) k

def metropolisAcceptHi {n : Nat} (H : IsingHamiltonian n) (betaNum betaDen : Nat)
    (hDen : 0 < betaDen) (k : Nat) (x y : SpinConfig n) : ExactRat :=
  if isingEnergy H y ≤ isingEnergy H x then
    ExactRat.one
  else
    expNegScaledHi betaDen hDen (betaNum * (isingEnergy H y - isingEnergy H x).toNat) k

/-- Symmetric uniform single-spin-flip proposal kernel `Q(x → y) = 1/n` if `y = flipSpin x i`, else `0`. -/
def singleFlipProposal {n : Nat} (hn : 0 < n) (x y : SpinConfig n) : ExactRat :=
  if isSingleFlipNeighbor x y then ⟨1, n, hn⟩ else ExactRat.zero

/-- Exact Metropolis-Hastings single-spin-flip transition kernel `P(x → y) = Q(x → y) · min(1, e^(-βΔE))`. -/
def metropolisTransLo {n : Nat} (hn : 0 < n) (H : IsingHamiltonian n) (betaNum betaDen : Nat)
    (hDen : 0 < betaDen) (k : Nat) (x y : SpinConfig n) : ExactRat :=
  (singleFlipProposal hn x y).mul (metropolisAcceptLo H betaNum betaDen hDen k x y)

def metropolisTransHi {n : Nat} (hn : 0 < n) (H : IsingHamiltonian n) (betaNum betaDen : Nat)
    (hDen : 0 < betaDen) (k : Nat) (x y : SpinConfig n) : ExactRat :=
  (singleFlipProposal hn x y).mul (metropolisAcceptHi H betaNum betaDen hDen k x y)

/-- Core algebraic exact detailed-balance lemma for ANY base `q : ExactRat` and ANY
    non-negative integer energies `Nx, Ny : Nat`:
    `q^Nx · min(1, q^(Ny - Nx)) == q^Ny · min(1, q^(Nx - Ny))`. -/
private theorem metropolis_pow_balance (q : ExactRat) (Nx Ny : Nat) :
    ((q.pow Nx).mul (if Ny ≤ Nx then ExactRat.one else q.pow (Ny - Nx))).equiv
    ((q.pow Ny).mul (if Nx ≤ Ny then ExactRat.one else q.pow (Nx - Ny))) := by
  by_cases hle : Ny ≤ Nx
  · simp only [hle, ↓reduceIte]
    by_cases heq : Nx ≤ Ny
    · have hxy : Nx = Ny := by omega
      subst hxy; simp only [Nat.le_refl, ↓reduceIte]; exact ExactRat.equiv_refl _
    · simp only [heq, ↓reduceIte]
      have hadd : Ny + (Nx - Ny) = Nx := by omega
      exact ExactRat.equiv_trans (ExactRat.mul_one_equiv _)
        (ExactRat.equiv_trans (by rw [hadd]; exact ExactRat.equiv_refl _)
          (ExactRat.pow_add_equiv q Ny (Nx - Ny)))
  · have hlt : Nx ≤ Ny := by omega
    simp only [hle, hlt, ↓reduceIte]
    have hadd : Nx + (Ny - Nx) = Ny := by omega
    exact ExactRat.equiv_trans (ExactRat.pow_add_equiv q Nx (Ny - Nx)).symm
      (ExactRat.equiv_trans (by rw [hadd]; exact ExactRat.equiv_refl _)
        (ExactRat.equiv_symm (ExactRat.mul_one_equiv _)))

/-- **EXACT METROPOLIS-HASTINGS DETAILED BALANCE THEOREM (`metropolis_exact_detailed_balance`):**
    For EVERY `n`-spin Ising Hamiltonian `H` (`0 < n`), EVERY inverse temperature
    `β = betaNum / betaDen`, EVERY pair of spin configurations `x, y : SpinConfig n`,
    EVERY Taylor precision `k : Nat`, and ANY positive partition function `Z > 0`:
    1. **Exact detailed balance** `π(x) · P(x → y) == π(y) · P(y → x)` holds identically on BOTH
       exact rational lower and upper Boltzmann envelopes (which converge to the true real
       Boltzmann distribution `π(x) ∝ e^(-β H(x))` at rate `O(1/(2k+1)!) → 0`)!
    2. **Normalized Boltzmann detailed balance** `(π̃(x) / Z) · P(x → y) == (π̃(y) / Z) · P(y → x)`
       holds identically for any positive normalization constant `Z`!
    3. **Strict positivity**: `0 < boltzmannWeightLo H betaNum betaDen hDen (k + 1) x` for all `x`! -/
theorem metropolis_exact_detailed_balance {n : Nat} (hn : 0 < n) (H : IsingHamiltonian n)
    (betaNum betaDen : Nat) (hDen : 0 < betaDen) (k : Nat) (x y : SpinConfig n) :
    ((boltzmannWeightLo H betaNum betaDen hDen k x).mul
      (metropolisTransLo hn H betaNum betaDen hDen k x y)).equiv
    ((boltzmannWeightLo H betaNum betaDen hDen k y).mul
      (metropolisTransLo hn H betaNum betaDen hDen k y x)) ∧
    ((boltzmannWeightHi H betaNum betaDen hDen k x).mul
      (metropolisTransHi hn H betaNum betaDen hDen k x y)).equiv
    ((boltzmannWeightHi H betaNum betaDen hDen k y).mul
      (metropolisTransHi hn H betaNum betaDen hDen k y x)) ∧
    (∀ (Z : ExactRat) (hZ : 0 < Z.num),
      (((boltzmannWeightLo H betaNum betaDen hDen k x).divPos Z hZ).mul
        (metropolisTransLo hn H betaNum betaDen hDen k x y)).equiv
      (((boltzmannWeightLo H betaNum betaDen hDen k y).divPos Z hZ).mul
        (metropolisTransLo hn H betaNum betaDen hDen k y x))) ∧
    ExactRat.zero.lt (boltzmannWeightLo H betaNum betaDen hDen (k + 1) x) := by
  have hEx := isingEnergy_ge_lowerBound H x
  have hEy := isingEnergy_ge_lowerBound H y
  let Nx := betaNum * (isingEnergy H x - isingEnergyLowerBound H).toNat
  let Ny := betaNum * (isingEnergy H y - isingEnergyLowerBound H).toNat
  have hsymQ : singleFlipProposal hn x y = singleFlipProposal hn y x := by
    unfold singleFlipProposal; rw [isSingleFlipNeighbor_symm]
  have hbal : ∀ (q : ExactRat),
      ((q.pow Nx).mul ((singleFlipProposal hn x y).mul
        (if isingEnergy H y ≤ isingEnergy H x then ExactRat.one
         else q.pow (betaNum * (isingEnergy H y - isingEnergy H x).toNat)))).equiv
      ((q.pow Ny).mul ((singleFlipProposal hn y x).mul
        (if isingEnergy H x ≤ isingEnergy H y then ExactRat.one
         else q.pow (betaNum * (isingEnergy H x - isingEnergy H y).toNat)))) := by
    intro q
    rw [hsymQ]
    have hrearr : ∀ (a b c : ExactRat), (a.mul (b.mul c)).equiv (b.mul (a.mul c)) := by
      intro a b c
      exact ExactRat.equiv_trans (ExactRat.mul_assoc_equiv a b c).symm
        (ExactRat.equiv_trans (ExactRat.mul_equiv (ExactRat.mul_comm_equiv a b) (ExactRat.equiv_refl c))
          (ExactRat.mul_assoc_equiv b a c))
    apply ExactRat.equiv_trans (hrearr _ _ _)
    apply ExactRat.equiv_trans _ (hrearr _ _ _).symm
    apply ExactRat.mul_equiv (ExactRat.equiv_refl _)
    by_cases hle : isingEnergy H y ≤ isingEnergy H x
    · simp only [hle, ↓reduceIte]
      by_cases hge : isingEnergy H x ≤ isingEnergy H y
      · have heqE : isingEnergy H x = isingEnergy H y := by omega
        have hN : Nx = Ny := by simp only [Nx, Ny, heqE]
        simp only [hge, ↓reduceIte, hN]; exact ExactRat.equiv_refl _
      · simp only [hge, ↓reduceIte]
        have hadd : Ny + betaNum * (isingEnergy H x - isingEnergy H y).toNat = Nx := by
          simp only [Nx, Ny]; rw [← Nat.mul_add]; congr 1; omega
        exact ExactRat.equiv_trans (ExactRat.mul_one_equiv _)
          (ExactRat.equiv_trans (by rw [← hadd]; exact ExactRat.equiv_refl _)
            (ExactRat.pow_add_equiv q Ny _))
    · have hge : isingEnergy H x ≤ isingEnergy H y := by omega
      simp only [hle, hge, ↓reduceIte]
      have hadd : Nx + betaNum * (isingEnergy H y - isingEnergy H x).toNat = Ny := by
        simp only [Nx, Ny]; rw [← Nat.mul_add]; congr 1; omega
      exact ExactRat.equiv_trans (ExactRat.pow_add_equiv q Nx _).symm
        (ExactRat.equiv_trans (by rw [hadd]; exact ExactRat.equiv_refl _)
          (ExactRat.equiv_symm (ExactRat.mul_one_equiv _)))
  have hlo := hbal (expNegLo (unitStepRat betaDen hDen) k)
  have hhi := hbal (expNegHi (unitStepRat betaDen hDen) k)
  refine ⟨hlo, hhi, ?_, ?_⟩
  · intro Z hZ
    exact ExactRat.equiv_trans (ExactRat.divPos_mul_equiv _ _ Z hZ)
      (ExactRat.equiv_trans (ExactRat.divPos_equiv_congr hZ hlo)
        (ExactRat.divPos_mul_equiv _ _ Z hZ).symm)
  · have ⟨hs0, hs1⟩ := unitStepRat_bounds betaDen hDen
    exact ExactRat.pow_pos (expNegLo_succ_pos hs0 hs1 k) Nx

/-- **Trotterized Metropolis-Hastings Detailed Balance Theorem (`metropolis_trotter_detailed_balance`):**
    Exact detailed balance ALSO holds on the full `P`-replica stoquastic Trotter Hamiltonian
    `trotterEnergyScaled hP H` (with effective denominator `D = P * gammaDen * betaDen`)
    for ANY symmetric proposal pair of replica configurations `r1, r2` (covering BOTH
    single-replica flips and non-local worldline cluster flips!). -/
theorem metropolis_trotter_detailed_balance {P n : Nat} (hP : 0 < P) (H : IsingHamiltonian n)
    (st : TrotterState P n) (r1 r2 : Fin P → SpinConfig n) (k : Nat) :
    let D := P * st.gammaDen * st.betaDen
    have hD : 0 < D := Nat.mul_pos (Nat.mul_pos hP st.gammaDenPos) st.betaDenPos
    let E1 := trotterEnergyScaled hP H { st with replicas := r1 }
    let E2 := trotterEnergyScaled hP H { st with replicas := r2 }
    let Emin := (st.gammaDen : Int) * ((P : Int) * isingEnergyLowerBound H) -
                (P : Int) * (st.gammaNum : Int) * ((P : Int) * (n : Int))
    let pi1 := expNegScaledLo D hD (st.betaNum * (E1 - Emin).toNat) k
    let pi2 := expNegScaledLo D hD (st.betaNum * (E2 - Emin).toNat) k
    let acc12 := if E2 ≤ E1 then ExactRat.one else expNegScaledLo D hD (st.betaNum * (E2 - E1).toNat) k
    let acc21 := if E1 ≤ E2 then ExactRat.one else expNegScaledLo D hD (st.betaNum * (E1 - E2).toNat) k
    (pi1.mul acc12).equiv (pi2.mul acc21) := by
  intro D hD E1 E2 Emin pi1 pi2 acc12 acc21
  have hE_ge : ∀ r : Fin P → SpinConfig n, Emin ≤ trotterEnergyScaled hP H { st with replicas := r } := by
    intro r
    unfold trotterEnergyScaled Emin
    dsimp only
    have hcl : (P : Int) * isingEnergyLowerBound H ≤ trotterClassicalSum H r := by
      unfold trotterClassicalSum
      rw [← sumInt_const P (isingEnergyLowerBound H)]
      apply sumInt_le_sumInt; intro j hj; simp only [hj, ↓reduceDIte]
      exact isingEnergy_ge_lowerBound H (r ⟨j, hj⟩)
    have hcp := trotterReplicaCoupling_le_max hP r
    have h1 := Int.mul_le_mul_of_nonneg_left hcl (show (0 : Int) ≤ (st.gammaDen : Int) by omega)
    have h2 := Int.mul_le_mul_of_nonneg_left hcp
      (Int.mul_nonneg (show (0 : Int) ≤ (P : Int) by omega) (show (0 : Int) ≤ (st.gammaNum : Int) by omega))
    omega
  have h1 := hE_ge r1
  have h2 := hE_ge r2
  let q := expNegLo (unitStepRat D hD) k
  by_cases hle : E2 ≤ E1
  · simp only [pi1, pi2, acc12, acc21, expNegScaledLo, hle, ↓reduceIte]
    by_cases hge : E1 ≤ E2
    · have hEeq : E1 = E2 := by omega
      simp only [hEeq, Int.le_refl, ↓reduceIte]; exact ExactRat.equiv_refl _
    · simp only [hge, ↓reduceIte]
      have hadd : st.betaNum * (E2 - Emin).toNat + st.betaNum * (E1 - E2).toNat =
                  st.betaNum * (E1 - Emin).toNat := by
        rw [← Nat.mul_add]; congr 1; omega
      exact ExactRat.equiv_trans (ExactRat.mul_one_equiv _)
        (ExactRat.equiv_trans (by rw [← hadd]; exact ExactRat.equiv_refl _)
          (ExactRat.pow_add_equiv q _ _))
  · have hge : E1 ≤ E2 := by omega
    simp only [pi1, pi2, acc12, acc21, expNegScaledLo, hle, hge, ↓reduceIte]
    have hadd : st.betaNum * (E1 - Emin).toNat + st.betaNum * (E2 - E1).toNat =
                st.betaNum * (E2 - Emin).toNat := by
      rw [← Nat.mul_add]; congr 1; omega
    exact ExactRat.equiv_trans (ExactRat.pow_add_equiv q _ _).symm
      (ExactRat.equiv_trans (by rw [hadd]; exact ExactRat.equiv_refl _)
        (ExactRat.equiv_symm (ExactRat.mul_one_equiv _)))

/-- The old broken rational acceptance proxy `1 / (1 + β·ΔE)` (for `ΔE > 0`, else `1`)
    that violated detailed balance prior to upgrading to exact Metropolis-Hastings. -/
def brokenProxyAccept (beta : Nat) (dE : Int) : ExactRat :=
  if dE ≤ 0 then ExactRat.one
  else ⟨1, 1 + beta * dE.toNat, by omega⟩

/-- **Negative Counterexample (`broken_proxy_violates_detailed_balance`):**
    Proves constructively that the old `1 / (1 + β·ΔE)` formula VIOLATES Kolmogorov's
    cycle condition on a 3-state energy ladder `(E0 = 0, E1 = 1, E2 = 2)` at `β = 1`:
    - Forward cycle `0 → 1 → 2 → 0` has acceptance product `1/2 · 1/2 · 1 = 1/4`,
    - Reverse cycle `0 → 2 → 1 → 0` has acceptance product `1/3 · 1 · 1 = 1/3`,
    - `1/4 ≠ 1/3`, so **NO strictly positive stationary distribution `π`** can satisfy
      detailed balance under `1 / (1 + β·ΔE)`! -/
theorem broken_proxy_violates_detailed_balance :
    let E : Fin 3 → Int := fun i => (i.val : Int)
    let fwd := ((brokenProxyAccept 1 (E 1 - E 0)).mul (brokenProxyAccept 1 (E 2 - E 1))).mul
                 (brokenProxyAccept 1 (E 0 - E 2))
    let rev := ((brokenProxyAccept 1 (E 2 - E 0)).mul (brokenProxyAccept 1 (E 1 - E 2))).mul
                 (brokenProxyAccept 1 (E 0 - E 1))
    ¬ fwd.equiv rev ∧
    ¬ ∃ (π : Fin 3 → ExactRat),
        (∀ i, ExactRat.zero.lt (π i)) ∧
        (∀ i j, ((π i).mul (brokenProxyAccept 1 (E j - E i))).equiv
                ((π j).mul (brokenProxyAccept 1 (E i - E j)))) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨π, hpos, hdb⟩
  have h01 := hdb 0 1
  have h12 := hdb 1 2
  have h20 := hdb 2 0
  have hp0 : 0 < (π 0).num := (ExactRat.pos_iff _).mp (hpos 0)
  have hp1 : 0 < (π 1).num := (ExactRat.pos_iff _).mp (hpos 1)
  have hp2 : 0 < (π 2).num := (ExactRat.pos_iff _).mp (hpos 2)
  have hd0 : 0 < ((π 0).den : Int) := by have := (π 0).denPos; omega
  have hd1 : 0 < ((π 1).den : Int) := by have := (π 1).denPos; omega
  have hd2 : 0 < ((π 2).den : Int) := by have := (π 2).denPos; omega
  unfold ExactRat.equiv ExactRat.mul brokenProxyAccept ExactRat.one ExactRat.ofInt at h01 h12 h20
  dsimp only at h01 h12 h20
  -- `h01`: `π0 / 2 = π1`, `h12`: `π1 / 2 = π2`, `h20`: `π2 = π0 / 3` -> `π0 / 4 = π0 / 3` -> contradiction!
  have hprod_pos : 0 < (π 0).num * (π 1).num * (π 2).num :=
    Int.mul_pos (Int.mul_pos hp0 hp1) hp2
  have hden_pos : 0 < ((π 0).den : Int) * ((π 1).den : Int) * ((π 2).den : Int) :=
    Int.mul_pos (Int.mul_pos hd0 hd1) hd2
  have hcontra : 3 * ((π 0).num * (π 1).num * (π 2).num * ((π 0).den : Int) * ((π 1).den : Int) * ((π 2).den : Int)) =
                 4 * ((π 0).num * (π 1).num * (π 2).num * ((π 0).den : Int) * ((π 1).den : Int) * ((π 2).den : Int)) := by
    simp only [Int.natCast_mul] at h01 h12 h20
    grind
  have hnz : 0 < (π 0).num * (π 1).num * (π 2).num * ((π 0).den : Int) * ((π 1).den : Int) * ((π 2).den : Int) := by
    have : (π 0).num * (π 1).num * (π 2).num * ((π 0).den : Int) * ((π 1).den : Int) * ((π 2).den : Int) =
           ((π 0).num * (π 1).num * (π 2).num) * (((π 0).den : Int) * ((π 1).den : Int) * ((π 2).den : Int)) := by grind
    rw [this]; exact Int.mul_pos hprod_pos hden_pos
  omega

/-- Deterministic single-spin Glauber/Metropolis update on one Trotter replica
    consuming distinct entropy words `tape (base + 0..2)` with `base = 5 * st.stepIdx`. -/
def trotterGlauberStep {P n : Nat} (hP : 0 < P) (hn : 0 < n) (H : IsingHamiltonian n)
    (st : TrotterState P n) (tape : EntropyTape) : TrotterState P n :=
  let base := 5 * st.stepIdx
  let k : Fin P := ⟨(tape base).toNat % P, Nat.mod_lt _ hP⟩
  let i : Fin n := ⟨(tape (base + 1)).toNat % n, Nat.mod_lt _ hn⟩
  let u : U64   := tape (base + 2)
  let dE := trotterSingleFlipDelta hP H st k i
  if acceptDeltaExact P st.gammaDen st.betaNum st.betaDen dE u then
    { st with replicas := flipReplicaSpin st.replicas k i }
  else
    st

/-- Non-local imaginary-time worldline cluster flip across all `P` Trotter replicas at site `i`
    (quantum tunneling move escaping classical local minima), consuming independent entropy words
    `tape (base + 3)` for site selection and `tape (base + 4)` for acceptance. -/
def worldlineClusterFlip {P n : Nat} (hP : 0 < P) (hn : 0 < n) (H : IsingHamiltonian n)
    (st : TrotterState P n) (tape : EntropyTape) : TrotterState P n :=
  let base := 5 * st.stepIdx
  let i : Fin n := ⟨(tape (base + 3)).toNat % n, Nat.mod_lt _ hn⟩
  let u : U64   := tape (base + 4)
  let stProp : TrotterState P n := { st with replicas := clusterFlipReplicas st.replicas i }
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
    `.wrela` `PureSpecDef` (with `TiePolicy.any`) using `WrelaCore.Semantics.evalPredsBool`. -/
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

/-! ## Explicit `{0, 1}` Booleanity Constraints on `.wrela` Output Words -/

/-- Explicit booleanity predicate asserting `outWord i = 0#64 ∨ outWord i = 1#64`. -/
def boolOutPred (i : Nat) : WPred :=
  WPred.or
    (WPred.cmp .eq (WExpr.outWord i) (WExpr.lit 0#64))
    (WPred.cmp .eq (WExpr.outWord i) (WExpr.lit 1#64))

/-- Explicit list of booleanity predicates `[boolOutPred 0, ..., boolOutPred (n - 1)]`
    ruling out arbitrary non-binary output words such as `[0#64, 1#64, 2#64]`. -/
def boolOutPreds : Nat → List WPred
  | 0     => []
  | k + 1 => boolOutPreds k ++ [boolOutPred k]

/-- Decode a candidate `List U64` into a `SpinConfig n` (`1#64 ↦ true`, otherwise `false`). -/
def wordsToSpinConfig (n : Nat) (out : List U64) : SpinConfig n :=
  fun i => out.getD i.val 0#64 == 1#64

private theorem mem_boolOutPreds_iff (n : Nat) (p : WPred) :
    p ∈ boolOutPreds n ↔ ∃ i, i < n ∧ p = boolOutPred i := by
  induction n with
  | zero =>
    simp [boolOutPreds]
  | succ k ih =>
    unfold boolOutPreds
    rw [List.mem_append, List.mem_singleton, ih]
    constructor
    · rintro (⟨i, hi, rfl⟩ | rfl)
      · exact ⟨i, by omega, rfl⟩
      · exact ⟨k, Nat.lt_succ_self k, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      by_cases heq : i = k
      · subst heq; exact Or.inr rfl
      · exact Or.inl ⟨i, by omega, rfl⟩

private theorem evalPred_boolOutPred_iff (inp : PureInput) (out : List U64) (i : Nat) :
    evalPred (EvalEnv.ofPure inp out) (boolOutPred i) ↔
      out.getD i 0#64 = 0#64 ∨ out.getD i 0#64 = 1#64 := by
  simp [boolOutPred, evalPred, evalCmp, evalExpr, EvalEnv.ofPure]

theorem evalPreds_boolOutPreds_iff (inp : PureInput) (out : List U64) (n : Nat) :
    (∀ p ∈ boolOutPreds n, evalPred (EvalEnv.ofPure inp out) p) ↔
      ∀ i, i < n → out.getD i 0#64 = 0#64 ∨ out.getD i 0#64 = 1#64 := by
  constructor
  · intro h i hi
    exact (evalPred_boolOutPred_iff inp out i).mp
      (h (boolOutPred i) ((mem_boolOutPreds_iff n (boolOutPred i)).mpr ⟨i, hi, rfl⟩))
  · intro h p hp
    obtain ⟨i, hi, rfl⟩ := (mem_boolOutPreds_iff n p).mp hp
    exact (evalPred_boolOutPred_iff inp out i).mpr (h i hi)

theorem spinConfigToWords_satisfies_boolOutPreds {n : Nat} (inp : PureInput) (s : SpinConfig n) :
    ∀ p ∈ boolOutPreds n, evalPred (EvalEnv.ofPure inp (spinConfigToWords s)) p := by
  rw [evalPreds_boolOutPreds_iff]
  intro i hi
  rw [spinConfigToWords_getD s ⟨i, hi⟩]
  cases s ⟨i, hi⟩ <;> simp

/-- Every length-`n` word list whose entries lie in `{0#64, 1#64}` is the exact encoding
    `spinConfigToWords (wordsToSpinConfig n out)` of a genuine binary `SpinConfig n`. -/
theorem spinConfigToWords_wordsToSpinConfig {n : Nat} (out : List U64)
    (hlen : out.length = n)
    (hbool : ∀ i, i < n → out.getD i 0#64 = 0#64 ∨ out.getD i 0#64 = 1#64) :
    spinConfigToWords (wordsToSpinConfig n out) = out := by
  apply List.ext_getElem
  · rw [spinConfigToWords_length, hlen]
  · intro i h1 h2
    have hi : i < n := by omega
    have hgetL : (spinConfigToWords (wordsToSpinConfig n out))[i]'h1 =
        (spinConfigToWords (wordsToSpinConfig n out)).getD i 0#64 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
    have hgetR : out[i]'h2 = out.getD i 0#64 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
    rw [hgetL, hgetR, spinConfigToWords_getD (wordsToSpinConfig n out) ⟨i, hi⟩]
    unfold wordsToSpinConfig
    rcases hbool i hi with h0 | h1v
    · rw [h0]; decide
    · rw [h1v]; decide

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

/-- Explicit `.wrela` `PureSpecDef` expressing Weighted Max-Cut with mandatory `{0, 1}`
    booleanity (`∀ i < n, outWord i = 0#64 ∨ outWord i = 1#64`) AND `cutValue G s ≥ targetCut`. -/
def maxCutWrelaSpec {n : Nat} (G : WeightedGraph n) (targetCut : Nat) : PureSpecDef :=
  { arrayBounds := []
    scalarCount := 0
    outWords    := n
    outIsArray  := true
    requires    := []
    ensures     := boolOutPreds n ++
      [WPred.cmp .ge (maxCutOuterExpr G n) (WExpr.lit (BitVec.ofNat 64 targetCut))]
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
    For any non-negative weighted graph `G` with `totalEdgeWeight G < 2^64`, threshold
    `targetCut < 2^64`, and **arbitrary candidate word list `out : List U64`**,
    `out` satisfies `maxCutWrelaSpec G targetCut` **if and only if** `out = spinConfigToWords s`
    for a genuine binary partition `s : SpinConfig n` achieving `cutValue G s ≥ targetCut`.
    Non-binary outputs (e.g. `[0#64, 1#64, 2#64]`) are unconditionally rejected! -/
theorem maxCut_wrela_spec_equiv {n : Nat} (G : WeightedGraph n) (inp : PureInput)
    (targetCut : Nat) (out : List U64)
    (hnn : ∀ i j, i < j → j < n → 0 ≤ G.w i j)
    (hfit : totalEdgeWeight G < (2 ^ 64 : Int))
    (htfit : targetCut < 2 ^ 64) :
    denotePureValid (maxCutWrelaSpec G targetCut) inp out ↔
      ∃ s : SpinConfig n, out = spinConfigToWords s ∧ (targetCut : Int) ≤ cutValue G s := by
  have hcut_iff : ∀ s : SpinConfig n,
      evalPred (EvalEnv.ofPure inp (spinConfigToWords s))
        (WPred.cmp .ge (maxCutOuterExpr G n) (WExpr.lit (BitVec.ofNat 64 targetCut))) ↔
      (targetCut : Int) ≤ cutValue G s := by
    intro s
    have hbounds := cutValue_bounds G s hnn
    have heval := eval_maxCutOuterExpr G inp s hnn n (Nat.le_refl n)
    simp only [evalPred, evalCmp]
    rw [heval]
    unfold evalExpr
    change BitVec.ule (BitVec.ofNat 64 targetCut) (BitVec.ofNat 64 (cutValue G s).toNat) = true ↔ _
    simp only [BitVec.ule, BitVec.toNat_ofNat, decide_eq_true_eq]
    have hcut_lt : (cutValue G s).toNat < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt htfit, Nat.mod_eq_of_lt hcut_lt]
    omega
  unfold denotePureValid maxCutWrelaSpec denotePureEnsures
  dsimp only
  constructor
  · intro ⟨hlen, hens⟩
    have hbool : ∀ i, i < n → out.getD i 0#64 = 0#64 ∨ out.getD i 0#64 = 1#64 :=
      (evalPreds_boolOutPreds_iff inp out n).mp (fun p hp => hens p (List.mem_append_left _ hp))
    let s := wordsToSpinConfig n out
    have houtEq : out = spinConfigToWords s :=
      (spinConfigToWords_wordsToSpinConfig out hlen hbool).symm
    have hge := hens _ (List.mem_append_right _ (List.Mem.head _))
    rw [houtEq] at hge
    exact ⟨s, houtEq, (hcut_iff s).mp hge⟩
  · rintro ⟨s, rfl, hcut⟩
    refine ⟨spinConfigToWords_length s, ?_⟩
    intro p hp
    rcases List.mem_append.mp hp with hb | hc
    · exact spinConfigToWords_satisfies_boolOutPreds inp s p hb
    · simp only [List.mem_singleton] at hc
      subst hc
      exact (hcut_iff s).mpr hcut

/-- Unit-weight triangle graph `K_3` on 3 vertices (true Max-Cut = 2). -/
def triangleK3 : WeightedGraph 3 :=
  { w        := fun i j => if i ≠ j ∧ i < 3 ∧ j < 3 then 1 else 0
    symm     := fun i j hi hj => by
      by_cases hne : i = j
      · subst hne; simp
      · have hne' : j ≠ i := fun h => hne h.symm
        simp [hne, hne', hi, hj]
    zeroDiag := fun i _ => by simp }

/-- Every binary partition of `K_3` cuts at most 2 of its 3 edges. -/
theorem triangleK3_maxCut_le_two (s : SpinConfig 3) : cutValue triangleK3 s ≤ 2 := by
  have h0 : s ⟨0, by omega⟩ = s 0 := rfl
  have h1 : s ⟨1, by omega⟩ = s 1 := rfl
  have h2 : s ⟨2, by omega⟩ = s 2 := rfl
  simp only [cutValue, sumPairs, sumInt, triangleK3]
  simp only [show (0 : Nat) < 3 by decide, show (1 : Nat) < 3 by decide,
             show (2 : Nat) < 3 by decide, ↓reduceDIte]
  rw [h0, h1, h2]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> decide

/-- Explicit soundness witness: non-binary output `[0#64, 1#64, 2#64]` on triangle `K_3`
    (which would otherwise fake a 3-cut under pairwise `!=` alone) is strictly REJECTED
    by `maxCutWrelaSpec triangleK3 targetCut` for EVERY `targetCut`! -/
theorem triangleK3_rejects_nonbinary (inp : PureInput) (targetCut : Nat) :
    ¬ denotePureValid (maxCutWrelaSpec triangleK3 targetCut) inp [0#64, 1#64, 2#64] := by
  intro hv
  have hens := hv.2
  have hb2 : evalPred (EvalEnv.ofPure inp [0#64, 1#64, 2#64]) (boolOutPred 2) :=
    hens (boolOutPred 2) (List.mem_append_left _
      ((mem_boolOutPreds_iff 3 (boolOutPred 2)).mpr ⟨2, by omega, rfl⟩))
  have h2 := (evalPred_boolOutPred_iff inp [0#64, 1#64, 2#64] 2).mp hb2
  simp at h2

/-! ## Real Encoded RV64IM Classical Guard Binary & Non-Vacuous `rv64_guard_bridge_soundness` -/

/-- Concrete 20-instruction branchless RV64IM classical guard program for `maxCutWrelaSpec triangleK3 2`.
    Reads candidate words `(w0, w1, w2)` from RAM at `x5 + 0/8/16`, checks strict `{0, 1}`
    booleanity of all 3 words (`w <u 2`), computes exact `K_3` cut weight
    `1[w0 ≠ w1] + 1[w0 ≠ w2] + 1[w1 ≠ w2]`, checks `cut ≥ 2`, writes `1#64` (accept) or
    `0#64` (reject) into `x10`, and halts via `JALR x0, x1, 0`. -/
def rv64K3GuardInstrs : List Instr :=
  [ .LD    .x11 .x5  0#12     -- 0:  x11 := w0
  , .LD    .x12 .x5  8#12     -- 1:  x12 := w1
  , .LD    .x13 .x5  16#12    -- 2:  x13 := w2
  , .SLTIU .x14 .x11 2#12     -- 3:  x14 := (w0 <u 2)
  , .SLTIU .x15 .x12 2#12     -- 4:  x15 := (w1 <u 2)
  , .SLTIU .x16 .x13 2#12     -- 5:  x16 := (w2 <u 2)
  , .AND   .x14 .x14 .x15     -- 6:  x14 := bool(w0) & bool(w1)
  , .AND   .x14 .x14 .x16     -- 7:  x14 := bool(w0) & bool(w1) & bool(w2)
  , .XOR   .x15 .x11 .x12     -- 8:  x15 := w0 ^ w1
  , .SLTU  .x15 .x0  .x15     -- 9:  x15 := (w0 != w1)
  , .XOR   .x16 .x11 .x13     -- 10: x16 := w0 ^ w2
  , .SLTU  .x16 .x0  .x16     -- 11: x16 := (w0 != w2)
  , .XOR   .x17 .x12 .x13     -- 12: x17 := w1 ^ w2
  , .SLTU  .x17 .x0  .x17     -- 13: x17 := (w1 != w2)
  , .ADD   .x15 .x15 .x16     -- 14: x15 := e01 + e02
  , .ADD   .x15 .x15 .x17     -- 15: x15 := e01 + e02 + e12
  , .SLTIU .x15 .x15 2#12     -- 16: x15 := (cut <u 2)
  , .XORI  .x15 .x15 1#12     -- 17: x15 := (cut >= 2)
  , .AND   .x10 .x14 .x15     -- 18: x10 := allBool & (cut >= 2)
  , .JALR  .x0  .x1  0#12 ]   -- 19: halt to HALT_ADDR

/-- Encoded raw 32-bit RV64IM machine words of `rv64K3GuardInstrs`. -/
def rv64K3GuardWords : List InstWord :=
  rv64K3GuardInstrs.map encode

/-- Construct the initial RV64IM machine state loading `candWords` into RAM at `RAM_BASE`
    (`x5 = RAM_BASE`, `x1 = HALT_ADDR`) and executing `words` from `CODE_BASE`. -/
def initRv64GuardState (words : List InstWord) (candWords : List Word) : MachineState :=
  { regs := fun r => match r with
      | .x1 => HALT_ADDR
      | .x5 => RAM_BASE
      | _   => 0#64
    mem  := initMemWords RAM_BASE candWords
    code := loadWords CODE_BASE words
    pc   := CODE_BASE
    cost := CostVec.zero }

/-- Pure boolean specification of the `K_3` Max-Cut (`targetCut = 2`) + booleanity guard
    over arbitrary 64-bit triple `(w0, w1, w2)`. -/
def k3GuardCheckBool (w0 w1 w2 : Word) : Bool :=
  let b0 := BitVec.ult w0 2#64
  let b1 := BitVec.ult w1 2#64
  let b2 := BitVec.ult w2 2#64
  let c01 : Nat := if w0 != w1 then 1 else 0
  let c02 : Nat := if w0 != w2 then 1 else 0
  let c12 : Nat := if w1 != w2 then 1 else 0
  b0 && b1 && b2 && decide (2 ≤ c01 + c02 + c12)

private theorem bitvec_xor_ult_zero (a b : Word) :
    (if BitVec.ult 0#64 (a ^^^ b) then (1#64 : Word) else 0#64) =
      if a != b then 1#64 else 0#64 := by
  by_cases hab : a = b
  · subst hab
    simp [BitVec.xor_self]
  · have hne : a ^^^ b ≠ 0#64 := by
      intro hxor
      apply hab
      have h1 : (a ^^^ b) ^^^ b = 0#64 ^^^ b := congrArg (· ^^^ b) hxor
      simpa [BitVec.xor_assoc, BitVec.xor_self] using h1
    have hpos : 0 < (a ^^^ b).toNat := by
      cases h : (a ^^^ b).toNat with
      | zero =>
        exfalso
        apply hne
        exact BitVec.eq_of_toNat_eq h
      | succ _ => exact Nat.succ_pos _
    have hult : BitVec.ult 0#64 (a ^^^ b) = true := decide_eq_true hpos
    have hbn : (a != b) = true := bne_iff_ne.mpr hab
    simp [hult, hbn]

private theorem rv64K3Guard_code_at (k : Nat) (hk : k < 20) (instr : Instr)
    (heq : rv64K3GuardInstrs[k]'(by
      have hlen : rv64K3GuardInstrs.length = 20 := rfl; omega) = instr) :
    loadWords CODE_BASE rv64K3GuardWords (CODE_BASE + BitVec.ofNat 64 (4 * k)) =
      some (encode instr) := by
  rw [← heq]
  exact loadWords_map_encode CODE_BASE rv64K3GuardInstrs k
    (by have hlen : rv64K3GuardInstrs.length = 20 := rfl; omega) (by omega)

/-- Exact execution proof for the actual encoded RV64IM guard binary `rv64K3GuardWords`:
    running `WrelaCore.Isa.Rv64.stepN 20` on ANY arbitrary triple `[w0, w1, w2]` halts at
    `HALT_ADDR` in 20 steps (`alu := 16, mem := 3, branch := 1`) with
    `x10 = if k3GuardCheckBool w0 w1 w2 then 1#64 else 0#64`. -/
theorem rv64K3Guard_stepN_exact (w0 w1 w2 : Word) :
    ∃ sFinal : MachineState,
      stepN 20 (initRv64GuardState rv64K3GuardWords [w0, w1, w2]) = some sFinal ∧
      sFinal.pc = HALT_ADDR ∧
      sFinal.cost = { alu := 16, mem := 3, branch := 1, mulDiv := 0 } ∧
      sFinal.getReg .x10 = if k3GuardCheckBool w0 w1 w2 then 1#64 else 0#64 := by
  let s0 := initRv64GuardState rv64K3GuardWords [w0, w1, w2]
  have hcode : ∀ (s : MachineState) (k : Nat) (hk : k < 20) (instr : Instr),
      s.code = s0.code → s.pc = CODE_BASE + BitVec.ofNat 64 (4 * k) →
      rv64K3GuardInstrs[k]'(by have : rv64K3GuardInstrs.length = 20 := rfl; omega) = instr →
      s.code s.pc = some (encode instr) := by
    intro s k hk instr hcd hpc heq
    rw [hcd, hpc]
    exact rv64K3Guard_code_at k hk instr heq
  have hm0 : readDword s0.mem (RAM_BASE + BitVec.signExtend 64 0#12) = w0 := by
    have h := readDword_initMemWords RAM_BASE [w0, w1, w2] 0 (by simp) (by simp)
    simpa [s0, initRv64GuardState] using h
  have hm1 : readDword s0.mem (RAM_BASE + BitVec.signExtend 64 8#12) = w1 := by
    have h := readDword_initMemWords RAM_BASE [w0, w1, w2] 1 (by simp) (by simp)
    simpa [s0, initRv64GuardState] using h
  have hm2 : readDword s0.mem (RAM_BASE + BitVec.signExtend 64 16#12) = w2 := by
    have h := readDword_initMemWords RAM_BASE [w0, w1, w2] 2 (by simp) (by simp)
    simpa [s0, initRv64GuardState] using h
  -- Step 0: LD x11, 0(x5)
  have hc0 : s0.code s0.pc = some (encode (.LD .x11 .x5 0#12)) :=
    hcode s0 0 (by omega) (.LD .x11 .x5 0#12) rfl
      (by show CODE_BASE = CODE_BASE + BitVec.ofNat 64 (4 * 0); decide) rfl
  have hs0 : step s0 = some (((s0.setReg .x11 w0).setPC (CODE_BASE + 4#64)).addCost { mem := 1 }) := by
    have h := step_LD s0 .x11 .x5 0#12 hc0
      (by simp [s0, initRv64GuardState, MachineState.getReg]; decide)
    have hrx5 : s0.getReg .x5 = RAM_BASE := rfl
    rw [hrx5, hm0] at h
    exact h
  let s1 := ((s0.setReg .x11 w0).setPC (CODE_BASE + 4#64)).addCost { mem := 1 }
  -- Step 1: LD x12, 8(x5)
  have hs1 : step s1 = some (((s1.setReg .x12 w1).setPC (CODE_BASE + 8#64)).addCost { mem := 1 }) := by
    have h := step_LD s1 .x12 .x5 8#12 (hcode s1 1 (by omega) (.LD .x12 .x5 8#12) rfl rfl rfl)
      (by simp [s1, s0, initRv64GuardState, MachineState.getReg, MachineState.setReg]; decide)
    have hrx5 : s1.getReg .x5 = RAM_BASE := rfl
    have hmem : s1.mem = s0.mem := rfl
    rw [hrx5, hmem, hm1] at h
    exact h
  let s2 := ((s1.setReg .x12 w1).setPC (CODE_BASE + 8#64)).addCost { mem := 1 }
  -- Step 2: LD x13, 16(x5)
  have hs2 : step s2 = some (((s2.setReg .x13 w2).setPC (CODE_BASE + 12#64)).addCost { mem := 1 }) := by
    have h := step_LD s2 .x13 .x5 16#12 (hcode s2 2 (by omega) (.LD .x13 .x5 16#12) rfl rfl rfl)
      (by simp [s2, s1, s0, initRv64GuardState, MachineState.getReg, MachineState.setReg]; decide)
    have hrx5 : s2.getReg .x5 = RAM_BASE := rfl
    have hmem : s2.mem = s0.mem := rfl
    rw [hrx5, hmem, hm2] at h
    exact h
  let s3 := ((s2.setReg .x13 w2).setPC (CODE_BASE + 12#64)).addCost { mem := 1 }
  let b0w : Word := if BitVec.ult w0 2#64 then 1#64 else 0#64
  let b1w : Word := if BitVec.ult w1 2#64 then 1#64 else 0#64
  let b2w : Word := if BitVec.ult w2 2#64 then 1#64 else 0#64
  -- Step 3: SLTIU x14, x11, 2
  have hs3 : step s3 = some (((s3.setReg .x14 b0w).setPC (CODE_BASE + 16#64)).addCost { alu := 1 }) := by
    have h := step_SLTIU s3 .x14 .x11 2#12 (hcode s3 3 (by omega) (.SLTIU .x14 .x11 2#12) rfl rfl rfl)
    have hr : s3.getReg .x11 = w0 := rfl
    rw [hr] at h; exact h
  let s4 := ((s3.setReg .x14 b0w).setPC (CODE_BASE + 16#64)).addCost { alu := 1 }
  -- Step 4: SLTIU x15, x12, 2
  have hs4 : step s4 = some (((s4.setReg .x15 b1w).setPC (CODE_BASE + 20#64)).addCost { alu := 1 }) := by
    have h := step_SLTIU s4 .x15 .x12 2#12 (hcode s4 4 (by omega) (.SLTIU .x15 .x12 2#12) rfl rfl rfl)
    have hr : s4.getReg .x12 = w1 := rfl
    rw [hr] at h; exact h
  let s5 := ((s4.setReg .x15 b1w).setPC (CODE_BASE + 20#64)).addCost { alu := 1 }
  -- Step 5: SLTIU x16, x13, 2
  have hs5 : step s5 = some (((s5.setReg .x16 b2w).setPC (CODE_BASE + 24#64)).addCost { alu := 1 }) := by
    have h := step_SLTIU s5 .x16 .x13 2#12 (hcode s5 5 (by omega) (.SLTIU .x16 .x13 2#12) rfl rfl rfl)
    have hr : s5.getReg .x13 = w2 := rfl
    rw [hr] at h; exact h
  let s6 := ((s5.setReg .x16 b2w).setPC (CODE_BASE + 24#64)).addCost { alu := 1 }
  -- Step 6: AND x14, x14, x15
  have hs6 : step s6 = some (((s6.setReg .x14 (b0w &&& b1w)).setPC (CODE_BASE + 28#64)).addCost { alu := 1 }) := by
    have h := step_AND s6 .x14 .x14 .x15 (hcode s6 6 (by omega) (.AND .x14 .x14 .x15) rfl rfl rfl)
    have hr1 : s6.getReg .x14 = b0w := rfl
    have hr2 : s6.getReg .x15 = b1w := rfl
    rw [hr1, hr2] at h; exact h
  let s7 := ((s6.setReg .x14 (b0w &&& b1w)).setPC (CODE_BASE + 28#64)).addCost { alu := 1 }
  let allBoolW : Word := (b0w &&& b1w) &&& b2w
  -- Step 7: AND x14, x14, x16
  have hs7 : step s7 = some (((s7.setReg .x14 allBoolW).setPC (CODE_BASE + 32#64)).addCost { alu := 1 }) := by
    have h := step_AND s7 .x14 .x14 .x16 (hcode s7 7 (by omega) (.AND .x14 .x14 .x16) rfl rfl rfl)
    have hr1 : s7.getReg .x14 = b0w &&& b1w := rfl
    have hr2 : s7.getReg .x16 = b2w := rfl
    rw [hr1, hr2] at h; exact h
  let s8 := ((s7.setReg .x14 allBoolW).setPC (CODE_BASE + 32#64)).addCost { alu := 1 }
  -- Step 8: XOR x15, x11, x12
  have hs8 : step s8 = some (((s8.setReg .x15 (w0 ^^^ w1)).setPC (CODE_BASE + 36#64)).addCost { alu := 1 }) := by
    have h := step_XOR s8 .x15 .x11 .x12 (hcode s8 8 (by omega) (.XOR .x15 .x11 .x12) rfl rfl rfl)
    have hr1 : s8.getReg .x11 = w0 := rfl
    have hr2 : s8.getReg .x12 = w1 := rfl
    rw [hr1, hr2] at h; exact h
  let s9 := ((s8.setReg .x15 (w0 ^^^ w1)).setPC (CODE_BASE + 36#64)).addCost { alu := 1 }
  let e01w : Word := if w0 != w1 then 1#64 else 0#64
  -- Step 9: SLTU x15, x0, x15
  have hs9 : step s9 = some (((s9.setReg .x15 e01w).setPC (CODE_BASE + 40#64)).addCost { alu := 1 }) := by
    have h := step_SLTU s9 .x15 .x0 .x15 (hcode s9 9 (by omega) (.SLTU .x15 .x0 .x15) rfl rfl rfl)
    have hr1 : s9.getReg .x0 = 0#64 := rfl
    have hr2 : s9.getReg .x15 = w0 ^^^ w1 := rfl
    rw [hr1, hr2, bitvec_xor_ult_zero] at h; exact h
  let s10 := ((s9.setReg .x15 e01w).setPC (CODE_BASE + 40#64)).addCost { alu := 1 }
  -- Step 10: XOR x16, x11, x13
  have hs10 : step s10 = some (((s10.setReg .x16 (w0 ^^^ w2)).setPC (CODE_BASE + 44#64)).addCost { alu := 1 }) := by
    have h := step_XOR s10 .x16 .x11 .x13 (hcode s10 10 (by omega) (.XOR .x16 .x11 .x13) rfl rfl rfl)
    have hr1 : s10.getReg .x11 = w0 := rfl
    have hr2 : s10.getReg .x13 = w2 := rfl
    rw [hr1, hr2] at h; exact h
  let s11 := ((s10.setReg .x16 (w0 ^^^ w2)).setPC (CODE_BASE + 44#64)).addCost { alu := 1 }
  let e02w : Word := if w0 != w2 then 1#64 else 0#64
  -- Step 11: SLTU x16, x0, x16
  have hs11 : step s11 = some (((s11.setReg .x16 e02w).setPC (CODE_BASE + 48#64)).addCost { alu := 1 }) := by
    have h := step_SLTU s11 .x16 .x0 .x16 (hcode s11 11 (by omega) (.SLTU .x16 .x0 .x16) rfl rfl rfl)
    have hr1 : s11.getReg .x0 = 0#64 := rfl
    have hr2 : s11.getReg .x16 = w0 ^^^ w2 := rfl
    rw [hr1, hr2, bitvec_xor_ult_zero] at h; exact h
  let s12 := ((s11.setReg .x16 e02w).setPC (CODE_BASE + 48#64)).addCost { alu := 1 }
  -- Step 12: XOR x17, x12, x13
  have hs12 : step s12 = some (((s12.setReg .x17 (w1 ^^^ w2)).setPC (CODE_BASE + 52#64)).addCost { alu := 1 }) := by
    have h := step_XOR s12 .x17 .x12 .x13 (hcode s12 12 (by omega) (.XOR .x17 .x12 .x13) rfl rfl rfl)
    have hr1 : s12.getReg .x12 = w1 := rfl
    have hr2 : s12.getReg .x13 = w2 := rfl
    rw [hr1, hr2] at h; exact h
  let s13 := ((s12.setReg .x17 (w1 ^^^ w2)).setPC (CODE_BASE + 52#64)).addCost { alu := 1 }
  let e12w : Word := if w1 != w2 then 1#64 else 0#64
  -- Step 13: SLTU x17, x0, x17
  have hs13 : step s13 = some (((s13.setReg .x17 e12w).setPC (CODE_BASE + 56#64)).addCost { alu := 1 }) := by
    have h := step_SLTU s13 .x17 .x0 .x17 (hcode s13 13 (by omega) (.SLTU .x17 .x0 .x17) rfl rfl rfl)
    have hr1 : s13.getReg .x0 = 0#64 := rfl
    have hr2 : s13.getReg .x17 = w1 ^^^ w2 := rfl
    rw [hr1, hr2, bitvec_xor_ult_zero] at h; exact h
  let s14 := ((s13.setReg .x17 e12w).setPC (CODE_BASE + 56#64)).addCost { alu := 1 }
  -- Step 14: ADD x15, x15, x16
  have hs14 : step s14 = some (((s14.setReg .x15 (e01w + e02w)).setPC (CODE_BASE + 60#64)).addCost { alu := 1 }) := by
    have h := step_ADD s14 .x15 .x15 .x16 (hcode s14 14 (by omega) (.ADD .x15 .x15 .x16) rfl rfl rfl)
    have hr1 : s14.getReg .x15 = e01w := rfl
    have hr2 : s14.getReg .x16 = e02w := rfl
    rw [hr1, hr2] at h; exact h
  let s15 := ((s14.setReg .x15 (e01w + e02w)).setPC (CODE_BASE + 60#64)).addCost { alu := 1 }
  let cutW : Word := (e01w + e02w) + e12w
  -- Step 15: ADD x15, x15, x17
  have hs15 : step s15 = some (((s15.setReg .x15 cutW).setPC (CODE_BASE + 64#64)).addCost { alu := 1 }) := by
    have h := step_ADD s15 .x15 .x15 .x17 (hcode s15 15 (by omega) (.ADD .x15 .x15 .x17) rfl rfl rfl)
    have hr1 : s15.getReg .x15 = e01w + e02w := rfl
    have hr2 : s15.getReg .x17 = e12w := rfl
    rw [hr1, hr2] at h; exact h
  let s16 := ((s15.setReg .x15 cutW).setPC (CODE_BASE + 64#64)).addCost { alu := 1 }
  let lt2W : Word := if BitVec.ult cutW 2#64 then 1#64 else 0#64
  -- Step 16: SLTIU x15, x15, 2
  have hs16 : step s16 = some (((s16.setReg .x15 lt2W).setPC (CODE_BASE + 68#64)).addCost { alu := 1 }) := by
    have h := step_SLTIU s16 .x15 .x15 2#12 (hcode s16 16 (by omega) (.SLTIU .x15 .x15 2#12) rfl rfl rfl)
    have hr : s16.getReg .x15 = cutW := rfl
    rw [hr] at h; exact h
  let s17 := ((s16.setReg .x15 lt2W).setPC (CODE_BASE + 68#64)).addCost { alu := 1 }
  let ge2W : Word := lt2W ^^^ 1#64
  -- Step 17: XORI x15, x15, 1
  have hs17 : step s17 = some (((s17.setReg .x15 ge2W).setPC (CODE_BASE + 72#64)).addCost { alu := 1 }) := by
    have h := step_XORI s17 .x15 .x15 1#12 (hcode s17 17 (by omega) (.XORI .x15 .x15 1#12) rfl rfl rfl)
    have hr : s17.getReg .x15 = lt2W := rfl
    rw [hr] at h; exact h
  let s18 := ((s17.setReg .x15 ge2W).setPC (CODE_BASE + 72#64)).addCost { alu := 1 }
  let outW : Word := allBoolW &&& ge2W
  -- Step 18: AND x10, x14, x15
  have hs18 : step s18 = some (((s18.setReg .x10 outW).setPC (CODE_BASE + 76#64)).addCost { alu := 1 }) := by
    have h := step_AND s18 .x10 .x14 .x15 (hcode s18 18 (by omega) (.AND .x10 .x14 .x15) rfl rfl rfl)
    have hr1 : s18.getReg .x14 = allBoolW := rfl
    have hr2 : s18.getReg .x15 = ge2W := rfl
    rw [hr1, hr2] at h; exact h
  let s19 := ((s18.setReg .x10 outW).setPC (CODE_BASE + 76#64)).addCost { alu := 1 }
  -- Step 19: JALR x0, x1, 0
  have hs19x1 : s19.getReg .x1 = HALT_ADDR := rfl
  have hs19 : step s19 = some (((s19.setReg .x0 (s19.pc + 4#64)).setPC HALT_ADDR).addCost { branch := 1 }) := by
    have h := step_JALR s19 .x0 .x1 0#12 (hcode s19 19 (by omega) (.JALR .x0 .x1 0#12) rfl rfl rfl) (by rw [hs19x1]; decide)
    have htarget : (HALT_ADDR + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64 = HALT_ADDR := by decide
    rw [hs19x1, htarget] at h
    exact h
  let s20 := ((s19.setReg .x0 (s19.pc + 4#64)).setPC HALT_ADDR).addCost { branch := 1 }
  refine ⟨s20, ?_, rfl, rfl, ?_⟩
  · rw [stepN_cons _ _ _ hs0, stepN_cons _ _ _ hs1, stepN_cons _ _ _ hs2, stepN_cons _ _ _ hs3,
        stepN_cons _ _ _ hs4, stepN_cons _ _ _ hs5, stepN_cons _ _ _ hs6, stepN_cons _ _ _ hs7,
        stepN_cons _ _ _ hs8, stepN_cons _ _ _ hs9, stepN_cons _ _ _ hs10, stepN_cons _ _ _ hs11,
        stepN_cons _ _ _ hs12, stepN_cons _ _ _ hs13, stepN_cons _ _ _ hs14, stepN_cons _ _ _ hs15,
        stepN_cons _ _ _ hs16, stepN_cons _ _ _ hs17, stepN_cons _ _ _ hs18, stepN_cons _ _ _ hs19,
        stepN_zero]
  · have hx10 : s20.getReg .x10 = outW := by
      simp [s20, s19, MachineState.getReg, MachineState.setReg]
    rw [hx10]
    unfold outW allBoolW ge2W lt2W cutW b0w b1w b2w e01w e02w e12w k3GuardCheckBool
    dsimp only
    cases BitVec.ult w0 2#64 <;> cases BitVec.ult w1 2#64 <;> cases BitVec.ult w2 2#64 <;>
      cases (w0 != w1) <;> cases (w0 != w2) <;> cases (w1 != w2) <;> decide

private theorem triangleK3_nonneg : ∀ i j, i < j → j < 3 → 0 ≤ triangleK3.w i j := by
  intro i j _ _
  unfold triangleK3
  dsimp only
  split <;> omega

private theorem triangleK3_total_lt : totalEdgeWeight triangleK3 < (2 ^ 64 : Int) := by
  unfold totalEdgeWeight sumPairs sumInt triangleK3
  decide

private theorem k3GuardCheckBool_iff_valid (inp : PureInput) (w0 w1 w2 : Word) :
    k3GuardCheckBool w0 w1 w2 = true ↔
      denotePureValid (maxCutWrelaSpec triangleK3 2) inp [w0, w1, w2] := by
  rw [maxCut_wrela_spec_equiv triangleK3 inp 2 [w0, w1, w2] triangleK3_nonneg triangleK3_total_lt (by decide)]
  unfold k3GuardCheckBool
  dsimp only
  have hult2 : ∀ w : Word, BitVec.ult w 2#64 = true ↔ (w = 0#64 ∨ w = 1#64) := by
    intro w
    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq]
    constructor
    · intro h
      have hlt : w.toNat < 2 := by omega
      rcases (show w.toNat = 0 ∨ w.toNat = 1 by omega) with h0 | h1
      · exact Or.inl (BitVec.eq_of_toNat_eq h0)
      · exact Or.inr (BitVec.eq_of_toNat_eq h1)
    · rintro (rfl | rfl) <;> decide
  constructor
  · intro h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hb0, hb1⟩, hb2⟩, hcut⟩ := h
    have hw0 := (hult2 w0).mp hb0
    have hw1 := (hult2 w1).mp hb1
    have hw2 := (hult2 w2).mp hb2
    let s : SpinConfig 3 := fun idx =>
      match idx.val with
      | 0 => w0 == 1#64
      | 1 => w1 == 1#64
      | _ => w2 == 1#64
    refine ⟨s, ?_, ?_⟩
    · rcases hw0 with rfl | rfl <;> rcases hw1 with rfl | rfl <;> rcases hw2 with rfl | rfl <;>
        rfl
    · rcases hw0 with rfl | rfl <;> rcases hw1 with rfl | rfl <;> rcases hw2 with rfl | rfl <;>
        simp [cutValue, sumPairs, sumInt, triangleK3, s] at hcut ⊢
  · rintro ⟨s, hEq, hcut⟩
    have h0 : w0 = if s 0 then 1#64 else 0#64 := by
      have h := congrArg (fun l => l.getD 0 0#64) hEq
      rw [spinConfigToWords_getD s ⟨0, by omega⟩] at h
      exact h
    have h1 : w1 = if s 1 then 1#64 else 0#64 := by
      have h := congrArg (fun l => l.getD 1 0#64) hEq
      rw [spinConfigToWords_getD s ⟨1, by omega⟩] at h
      exact h
    have h2 : w2 = if s 2 then 1#64 else 0#64 := by
      have h := congrArg (fun l => l.getD 2 0#64) hEq
      rw [spinConfigToWords_getD s ⟨2, by omega⟩] at h
      exact h
    have hf0 : s ⟨0, by omega⟩ = s 0 := rfl
    have hf1 : s ⟨1, by omega⟩ = s 1 := rfl
    have hf2 : s ⟨2, by omega⟩ = s 2 := rfl
    simp only [cutValue, sumPairs, sumInt, triangleK3] at hcut
    simp only [show (0 : Nat) < 3 by decide, show (1 : Nat) < 3 by decide,
               show (2 : Nat) < 3 by decide, ↓reduceDIte] at hcut
    rw [hf0, hf1, hf2] at hcut
    rw [h0, h1, h2]
    revert hcut
    cases s 0 <;> cases s 1 <;> cases s 2 <;> decide

/-- **Actual Encoded RV64IM Guard Completeness & Equivalence:**
    Running `WrelaCore.Isa.Rv64.stepN 20` on the actual encoded binary `rv64K3GuardWords` computes
    `verifiedPureGuard (maxCutWrelaSpec triangleK3 2) inp cand` directly into register `x10`! -/
theorem rv64K3Guard_computes_verifiedPureGuard (inp : PureInput) (cand : SpinConfig 3) :
    ∃ sFinal : MachineState,
      stepN 20 (initRv64GuardState rv64K3GuardWords (spinConfigToWords cand)) = some sFinal ∧
      sFinal.pc = HALT_ADDR ∧
      sFinal.getReg .x10 =
        if verifiedPureGuard (maxCutWrelaSpec triangleK3 2) inp cand then 1#64 else 0#64 := by
  have hlist : spinConfigToWords cand =
      [ if cand ⟨0, by omega⟩ then 1#64 else 0#64
      , if cand ⟨1, by omega⟩ then 1#64 else 0#64
      , if cand ⟨2, by omega⟩ then 1#64 else 0#64 ] := rfl
  rw [hlist]
  obtain ⟨sFinal, hrun, hpc, _, hx10⟩ := rv64K3Guard_stepN_exact
    (if cand ⟨0, by omega⟩ then 1#64 else 0#64)
    (if cand ⟨1, by omega⟩ then 1#64 else 0#64)
    (if cand ⟨2, by omega⟩ then 1#64 else 0#64)
  refine ⟨sFinal, hrun, hpc, ?_⟩
  rw [hx10]
  have heq : k3GuardCheckBool
      (if cand ⟨0, by omega⟩ then 1#64 else 0#64)
      (if cand ⟨1, by omega⟩ then 1#64 else 0#64)
      (if cand ⟨2, by omega⟩ then 1#64 else 0#64) =
      verifiedPureGuard (maxCutWrelaSpec triangleK3 2) inp cand := by
    apply Bool.eq_iff_iff.mpr
    rw [k3GuardCheckBool_iff_valid inp, ← hlist, verifiedPureGuard_eq_true_iff]
    simp [maxCutWrelaSpec]
  rw [heq]

/-- **Non-Vacuous RV64IM Guard Bridge Soundness (`rv64_guard_bridge_soundness`):**
    Executing the actual encoded 20-instruction RV64IM guard binary `rv64K3GuardWords` via
    `WrelaCore.Isa.Rv64.stepN 20` on ANY arbitrary candidate triple `[w0, w1, w2]`:
    if `stepN 20` halts with `x10 = 1#64`, then `[w0, w1, w2]` provably satisfies
    `denotePureValid (maxCutWrelaSpec triangleK3 2) inp [w0, w1, w2]` AND equals
    `spinConfigToWords s` for a binary partition `s : SpinConfig 3` with `cutValue triangleK3 s ≥ 2`! -/
theorem rv64_guard_bridge_soundness (inp : PureInput) (w0 w1 w2 : Word)
    (finalState : MachineState)
    (hrun : stepN 20 (initRv64GuardState rv64K3GuardWords [w0, w1, w2]) = some finalState)
    (hacc : finalState.getReg .x10 = 1#64) :
    denotePureValid (maxCutWrelaSpec triangleK3 2) inp [w0, w1, w2] ∧
    ∃ s : SpinConfig 3, [w0, w1, w2] = spinConfigToWords s ∧ 2 ≤ cutValue triangleK3 s := by
  obtain ⟨sExact, hExact, _, _, hx10⟩ := rv64K3Guard_stepN_exact w0 w1 w2
  have hstEq : finalState = sExact := Option.some.inj (hrun.symm.trans hExact)
  subst hstEq
  rw [hacc] at hx10
  have hcheck : k3GuardCheckBool w0 w1 w2 = true := by
    cases hk : k3GuardCheckBool w0 w1 w2 with
    | true => rfl
    | false =>
      rw [hk] at hx10
      exact absurd hx10 (by decide)
  have hval := (k3GuardCheckBool_iff_valid inp w0 w1 w2).mp hcheck
  exact ⟨hval, (maxCut_wrela_spec_equiv triangleK3 inp 2 [w0, w1, w2]
    triangleK3_nonneg triangleK3_total_lt (by decide)).mp hval⟩

/-- Executing the actual encoded RV64IM guard binary on the adversarial non-binary triple
    `[0#64, 1#64, 2#64]` halts cleanly at `HALT_ADDR` with `x10 = 0#64` (REJECTED). -/
theorem rv64K3Guard_rejects_nonbinary :
    ∃ sFinal : MachineState,
      stepN 20 (initRv64GuardState rv64K3GuardWords [0#64, 1#64, 2#64]) = some sFinal ∧
      sFinal.pc = HALT_ADDR ∧
      sFinal.getReg .x10 = 0#64 := by
  obtain ⟨sFinal, hrun, hpc, _, hx10⟩ := rv64K3Guard_stepN_exact 0#64 1#64 2#64
  refine ⟨sFinal, hrun, hpc, ?_⟩
  rw [hx10]
  decide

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

/-- Encode a `Clause2 n` directly as a `WrelaCore.Semantics.WPred` over `outWord`. -/
def sat2ClausePred {n : Nat} (c : Clause2 n) : WPred :=
  WPred.or
    (WPred.cmp .eq (WExpr.outWord c.i.val) (WExpr.lit (if c.b1 then 1#64 else 0#64)))
    (WPred.cmp .eq (WExpr.outWord c.j.val) (WExpr.lit (if c.b2 then 1#64 else 0#64)))

/-- Explicit `.wrela` `PureSpecDef` expressing exact satisfaction of a 2-SAT formula `cs`
    with mandatory `{0, 1}` booleanity (`∀ i < n, outWord i = 0#64 ∨ outWord i = 1#64`). -/
def sat2WrelaSpec {n : Nat} (cs : List (Clause2 n)) : PureSpecDef :=
  { arrayBounds := []
    scalarCount := 0
    outWords    := n
    outIsArray  := true
    requires    := []
    ensures     := boolOutPreds n ++ cs.map sat2ClausePred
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

/-- Exact `.wrela` denotational equivalence for `sat2WrelaSpec` over arbitrary `out : List U64`. -/
theorem sat2WrelaSpec_valid_iff {n : Nat} (cs : List (Clause2 n))
    (inp : PureInput) (out : List U64) :
    denotePureValid (sat2WrelaSpec cs) inp out ↔
      ∃ s : SpinConfig n, out = spinConfigToWords s ∧ sat2Satisfies cs s := by
  unfold denotePureValid sat2WrelaSpec denotePureEnsures sat2Satisfies
  dsimp only
  constructor
  · intro ⟨hlen, hens⟩
    have hbool : ∀ i, i < n → out.getD i 0#64 = 0#64 ∨ out.getD i 0#64 = 1#64 :=
      (evalPreds_boolOutPreds_iff inp out n).mp (fun p hp => hens p (List.mem_append_left _ hp))
    let s := wordsToSpinConfig n out
    have houtEq : out = spinConfigToWords s :=
      (spinConfigToWords_wordsToSpinConfig out hlen hbool).symm
    refine ⟨s, houtEq, ?_⟩
    intro c hc
    have hp := hens (sat2ClausePred c)
      (List.mem_append_right _ (List.mem_map.mpr ⟨c, hc, rfl⟩))
    rw [houtEq] at hp
    exact (evalPred_sat2ClausePred c inp s).mp hp
  · rintro ⟨s, rfl, hsat⟩
    refine ⟨spinConfigToWords_length s, ?_⟩
    intro p hp
    rcases List.mem_append.mp hp with hb | hc
    · exact spinConfigToWords_satisfies_boolOutPreds inp s p hb
    · obtain ⟨c, hcmem, rfl⟩ := List.mem_map.mp hc
      exact (evalPred_sat2ClausePred c inp s).mpr (hsat c hcmem)

/-- **End-to-End Exact-SAT `.wrela` Spec ↔ Ising Ground-State Equivalence Theorem:**
    For any satisfiable 2-SAT formula `cs` and **arbitrary candidate word list `out : List U64`**,
    `out` satisfies the `.wrela` specification `sat2WrelaSpec cs` **if and only if**
    `out = spinConfigToWords s` for a binary assignment `s : SpinConfig n` that is a ground state
    of `sat2Hamiltonian cs` AND is accepted by `verifiedGuard`. -/
theorem exactSat_wrela_spec_equiv {n : Nat} (cs : List (Clause2 n))
    (hsat : ∃ s0 : SpinConfig n, sat2Satisfies cs s0)
    (inp : PureInput) (out : List U64) :
    denotePureValid (sat2WrelaSpec cs) inp out ↔
      ∃ s : SpinConfig n,
        out = spinConfigToWords s ∧
        isGroundState (sat2Hamiltonian cs) s ∧
        verifiedGuard (.pure (sat2WrelaSpec cs)) inp s = true := by
  rw [sat2WrelaSpec_valid_iff cs inp out]
  constructor
  · rintro ⟨s, rfl, hs⟩
    refine ⟨s, rfl, (exactSat_ising_ground_state_equiv cs hsat s).mpr hs, ?_⟩
    unfold verifiedGuard
    rw [verifiedPureGuard_eq_true_iff (sat2WrelaSpec cs) inp s]
    exact ⟨rfl, (sat2WrelaSpec_valid_iff cs inp (spinConfigToWords s)).mpr ⟨s, rfl, hs⟩⟩
  · rintro ⟨s, rfl, hgs, _⟩
    exact ⟨s, rfl, (exactSat_ising_ground_state_equiv cs hsat s).mp hgs⟩

/-- Non-binary outputs (e.g. `[0#64, 1#64, 2#64]`) are strictly rejected by `sat2WrelaSpec`. -/
theorem sat2WrelaSpec_rejects_nonbinary (cs : List (Clause2 3)) (inp : PureInput) :
    ¬ denotePureValid (sat2WrelaSpec cs) inp [0#64, 1#64, 2#64] := by
  intro hv
  have hb2 : evalPred (EvalEnv.ofPure inp [0#64, 1#64, 2#64]) (boolOutPred 2) :=
    hv.2 (boolOutPred 2) (List.mem_append_left _
      ((mem_boolOutPreds_iff 3 (boolOutPred 2)).mpr ⟨2, by omega, rfl⟩))
  have h2 := (evalPred_boolOutPred_iff inp [0#64, 1#64, 2#64] 2).mp hb2
  simp at h2

end WrelaTargets.Isa.IsingPbit
