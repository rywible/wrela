/-
  WrelaTargets.Isa.Quantum: Exact float-free unitary quantum circuit semantics over the
  dyadic cyclotomic ring `ℤ[1/2, √2, i]`.
  Every amplitude is represented exactly as 4 integers `(a, b, c, d)` scaled by
  `2^(-k)`, denoting `(a + b√2 + (c + d√2)i) / 2^k` — zero `Float`, zero
  irrational approximation error.

  Proves:
  - Exact gate unitarity (`hadamard_unitary`, `pauliX_unitary`, `pauliZ_unitary`,
    `phaseS_unitary`, `cnot_unitary`, `cz_unitary`, `toffoli_unitary`)
  - Exact `n`-qubit probability norm preservation (`norm_preserved_unitary`)
  - Exact Bell state synthesis (`bell_state_exact`)
  - Exact 1-qubit Deutsch algorithm distinguishing constant vs balanced oracles
    in 1 query with probability 1 (`deutsch_jozsa_1qubit_exact`)
  - Constructive quantum No-Cloning Theorem (`no_cloning_theorem`)

  Zero `Float`, zero `sorry`, zero custom axioms.
-/

import WrelaCore.Semantics

namespace WrelaTargets.Isa.Quantum

/-! ## Exact Dyadic Cyclotomic Ring `ℤ[1/2, √2, i]` -/

/-- Exact amplitude in `ℤ[1/2, √2, i]`, denoting
    `(a + b√2 + (c + d√2)i) / 2^k`.
    Syntactic `DecidableEq`/`BEq` are intentionally NOT derived so callers cannot
    confuse different `2^k` representations; `BEq` is defined semantically via `.eqv`. -/
structure DyadicCyc where
  a : Int
  b : Int
  c : Int
  d : Int
  k : Nat
  deriving Repr

/-- Exact mathematical equality in `ℤ[1/2, √2, i]`.
    Exact by `ℚ`-linear independence of `{1, √2, i, i√2}`. -/
def DyadicCyc.eqv (x y : DyadicCyc) : Prop :=
  let s1 : Int := ((2 ^ y.k : Nat) : Int)
  let s2 : Int := ((2 ^ x.k : Nat) : Int)
  x.a * s1 = y.a * s2 ∧
  x.b * s1 = y.b * s2 ∧
  x.c * s1 = y.c * s2 ∧
  x.d * s1 = y.d * s2

instance (x y : DyadicCyc) : Decidable (x.eqv y) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- Semantic `BEq` on `DyadicCyc` aligned with exact mathematical equivalence `DyadicCyc.eqv`. -/
instance : BEq DyadicCyc := ⟨fun x y => decide (x.eqv y)⟩

theorem DyadicCyc.beq_iff_eqv (x y : DyadicCyc) : (x == y) = true ↔ x.eqv y := by
  change decide (x.eqv y) = true ↔ x.eqv y
  exact decide_eq_true_iff

/-- Exact ring constants: `0`, `1`, `-1`, `i`, `1/√2 = √2 / 2`, `-1/√2`, `√2`,
    and primitive 8th root of unity `ω₈ = e^(iπ/4) = (√2 + i√2)/2` with conjugate `ω₈* = ω₈⁻¹`. -/
def qzero        : DyadicCyc := ⟨0, 0, 0, 0, 0⟩
def qone         : DyadicCyc := ⟨1, 0, 0, 0, 0⟩
def qnegOne      : DyadicCyc := ⟨-1, 0, 0, 0, 0⟩
def qi           : DyadicCyc := ⟨0, 0, 1, 0, 0⟩
def qinvSqrt2    : DyadicCyc := ⟨0, 1, 0, 0, 1⟩
def qnegInvSqrt2 : DyadicCyc := ⟨0, -1, 0, 0, 1⟩
def qsqrt2       : DyadicCyc := ⟨0, 1, 0, 0, 0⟩
def qHalf        : DyadicCyc := ⟨1, 0, 0, 0, 1⟩
def qomega8      : DyadicCyc := ⟨0, 1, 0, 1, 1⟩
def qomega8Conj  : DyadicCyc := ⟨0, 1, 0, -1, 1⟩

/-- Canonicalize a `DyadicCyc` by stripping common trailing powers of `2` (mapping `0` to `qzero`). -/
def DyadicCyc.normalizeAux (a b c d : Int) : Nat → DyadicCyc
  | 0 => ⟨a, b, c, d, 0⟩
  | k + 1 =>
    if a % 2 == 0 && b % 2 == 0 && c % 2 == 0 && d % 2 == 0 then
      DyadicCyc.normalizeAux (a / 2) (b / 2) (c / 2) (d / 2) k
    else
      ⟨a, b, c, d, k + 1⟩

def DyadicCyc.normalize (x : DyadicCyc) : DyadicCyc :=
  if x.a == 0 && x.b == 0 && x.c == 0 && x.d == 0 then qzero
  else DyadicCyc.normalizeAux x.a x.b x.c x.d x.k

/-- Exact negation `-x`. -/
def qneg (x : DyadicCyc) : DyadicCyc :=
  ⟨-x.a, -x.b, -x.c, -x.d, x.k⟩

/-- Exact addition `x + y` aligning to `max x.k y.k`. -/
def qadd (x y : DyadicCyc) : DyadicCyc :=
  if x.k ≤ y.k then
    let s : Int := ((2 ^ (y.k - x.k) : Nat) : Int)
    ⟨x.a * s + y.a, x.b * s + y.b, x.c * s + y.c, x.d * s + y.d, y.k⟩
  else
    let s : Int := ((2 ^ (x.k - y.k) : Nat) : Int)
    ⟨x.a + y.a * s, x.b + y.b * s, x.c + y.c * s, x.d + y.d * s, x.k⟩

/-- Exact subtraction `x - y`. -/
def qsub (x y : DyadicCyc) : DyadicCyc :=
  qadd x (qneg y)

/-- Exact multiplication `x * y` in `ℤ[1/2, √2, i]`. -/
def qmul (x y : DyadicCyc) : DyadicCyc :=
  ⟨x.a * y.a + 2 * x.b * y.b - x.c * y.c - 2 * x.d * y.d,
   x.a * y.b + x.b * y.a - x.c * y.d - x.d * y.c,
   x.a * y.c + 2 * x.b * y.d + x.c * y.a + 2 * x.d * y.b,
   x.a * y.d + x.b * y.c + x.c * y.b + x.d * y.a,
   x.k + y.k⟩

/-- Exact complex conjugation `conj(x)`. -/
def qconj (x : DyadicCyc) : DyadicCyc :=
  ⟨x.a, x.b, -x.c, -x.d, x.k⟩

/-- Exact squared modulus `|x|² = x · conj(x)` in `ℤ[1/2, √2] ⊆ ℤ[1/2, √2, i]`. -/
def qnormSq (x : DyadicCyc) : DyadicCyc :=
  ⟨x.a * x.a + 2 * x.b * x.b + x.c * x.c + 2 * x.d * x.d,
   2 * (x.a * x.b + x.c * x.d),
   0,
   0,
   x.k + x.k⟩

/-! ### Exact Ring Equivalence & Algebraic Laws -/

private theorem pow2_ne_zero_int (k : Nat) : ((2 ^ k : Nat) : Int) ≠ 0 := by
  have h := Nat.two_pow_pos k
  omega

private theorem pow2_mul_int (m n : Nat) :
    ((2 ^ m : Nat) : Int) * ((2 ^ n : Nat) : Int) = ((2 ^ (m + n) : Nat) : Int) := by
  rw [← Int.natCast_mul, ← Nat.pow_add]

private theorem pow2_sub_mul_int {j k : Nat} (h : j ≤ k) :
    ((2 ^ (k - j) : Nat) : Int) * ((2 ^ j : Nat) : Int) = ((2 ^ k : Nat) : Int) := by
  rw [pow2_mul_int, Nat.sub_add_cancel h]

theorem DyadicCyc.eqv_refl (x : DyadicCyc) : x.eqv x :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem DyadicCyc.eqv_symm {x y : DyadicCyc} (h : x.eqv y) : y.eqv x :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩

theorem DyadicCyc.eqv_trans {x y z : DyadicCyc} (hxy : x.eqv y) (hyz : y.eqv z) : x.eqv z := by
  rcases hxy with ⟨ha1, hb1, hc1, hd1⟩
  rcases hyz with ⟨ha2, hb2, hc2, hd2⟩
  have hne := pow2_ne_zero_int y.k
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Int.eq_of_mul_eq_mul_right hne; grind
  · apply Int.eq_of_mul_eq_mul_right hne; grind
  · apply Int.eq_of_mul_eq_mul_right hne; grind
  · apply Int.eq_of_mul_eq_mul_right hne; grind

/-- Rescale a `DyadicCyc` by multiplying all components and denominator by `2^m`. -/
def DyadicCyc.scalePow2 (x : DyadicCyc) (m : Nat) : DyadicCyc :=
  let s : Int := ((2 ^ m : Nat) : Int)
  ⟨x.a * s, x.b * s, x.c * s, x.d * s, x.k + m⟩

theorem DyadicCyc.eqv_scalePow2 (x : DyadicCyc) (m : Nat) :
    x.eqv (x.scalePow2 m) := by
  unfold DyadicCyc.eqv DyadicCyc.scalePow2
  dsimp only
  have hm := pow2_mul_int x.k m
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

private theorem normalizeAux_eqv : ∀ (k : Nat) (a b c d : Int),
    (DyadicCyc.normalizeAux a b c d k).eqv ⟨a, b, c, d, k⟩
  | 0, a, b, c, d => DyadicCyc.eqv_refl _
  | k + 1, a, b, c, d => by
    unfold DyadicCyc.normalizeAux
    split
    · next heven =>
      simp only [Bool.and_eq_true, beq_iff_eq] at heven
      rcases heven with ⟨⟨⟨ha, hb⟩, hc⟩, hd⟩
      have ih := normalizeAux_eqv k (a / 2) (b / 2) (c / 2) (d / 2)
      apply DyadicCyc.eqv_trans ih
      unfold DyadicCyc.eqv; dsimp only
      have hp : ((2 ^ (k + 1) : Nat) : Int) = ((2 ^ k : Nat) : Int) * 2 := by
        rw [Nat.pow_succ, Int.natCast_mul]; rfl
      have ha' : a / 2 * 2 = a := by omega
      have hb' : b / 2 * 2 = b := by omega
      have hc' : c / 2 * 2 = c := by omega
      have hd' : d / 2 * 2 = d := by omega
      rw [hp]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> grind
    · exact DyadicCyc.eqv_refl _

theorem DyadicCyc.normalize_eqv (x : DyadicCyc) : (x.normalize).eqv x := by
  unfold DyadicCyc.normalize
  split
  · next hz =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hz
    rcases hz with ⟨⟨⟨ha, hb⟩, hc⟩, hd⟩
    unfold DyadicCyc.eqv qzero; dsimp only
    rw [ha, hb, hc, hd]; simp
  · exact normalizeAux_eqv x.k x.a x.b x.c x.d

/-- Canonical scaled-sum representation of `qadd x y` at denominator `2^(x.k + y.k)`. -/
private def qaddScaled (x y : DyadicCyc) : DyadicCyc :=
  let sx : Int := ((2 ^ y.k : Nat) : Int)
  let sy : Int := ((2 ^ x.k : Nat) : Int)
  ⟨x.a * sx + y.a * sy,
   x.b * sx + y.b * sy,
   x.c * sx + y.c * sy,
   x.d * sx + y.d * sy,
   x.k + y.k⟩

private theorem qadd_eqv_scaled (x y : DyadicCyc) : (qadd x y).eqv (qaddScaled x y) := by
  unfold qadd qaddScaled DyadicCyc.eqv
  split
  · next hle =>
    dsimp only
    have hmul := pow2_mul_int x.k y.k
    have hsub := pow2_sub_mul_int hle
    refine ⟨?_, ?_, ?_, ?_⟩ <;> grind
  · next hgt =>
    have hle : y.k ≤ x.k := by omega
    dsimp only
    have hmul := pow2_mul_int x.k y.k
    have hsub := pow2_sub_mul_int hle
    refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem qneg_congr {x y : DyadicCyc} (h : x.eqv y) : (qneg x).eqv (qneg y) := by
  rcases h with ⟨ha, hb, hc, hd⟩
  unfold DyadicCyc.eqv qneg
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem qconj_congr {x y : DyadicCyc} (h : x.eqv y) : (qconj x).eqv (qconj y) := by
  rcases h with ⟨ha, hb, hc, hd⟩
  unfold DyadicCyc.eqv qconj
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem qadd_congr {x₁ x₂ y₁ y₂ : DyadicCyc} (hx : x₁.eqv x₂) (hy : y₁.eqv y₂) :
    (qadd x₁ y₁).eqv (qadd x₂ y₂) := by
  apply DyadicCyc.eqv_trans (qadd_eqv_scaled x₁ y₁)
  apply DyadicCyc.eqv_trans _ (DyadicCyc.eqv_symm (qadd_eqv_scaled x₂ y₂))
  rcases hx with ⟨hxa, hxb, hxc, hxd⟩
  rcases hy with ⟨hya, hyb, hyc, hyd⟩
  unfold DyadicCyc.eqv qaddScaled
  dsimp only
  have hm1 := pow2_mul_int x₁.k y₁.k
  have hm2 := pow2_mul_int x₂.k y₂.k
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem qsub_congr {x₁ x₂ y₁ y₂ : DyadicCyc} (hx : x₁.eqv x₂) (hy : y₁.eqv y₂) :
    (qsub x₁ y₁).eqv (qsub x₂ y₂) :=
  qadd_congr hx (qneg_congr hy)

theorem qmul_congr {x₁ x₂ y₁ y₂ : DyadicCyc} (hx : x₁.eqv x₂) (hy : y₁.eqv y₂) :
    (qmul x₁ y₁).eqv (qmul x₂ y₂) := by
  rcases hx with ⟨hxa, hxb, hxc, hxd⟩
  rcases hy with ⟨hya, hyb, hyc, hyd⟩
  unfold DyadicCyc.eqv qmul
  dsimp only
  have hm1 := pow2_mul_int x₁.k y₁.k
  have hm2 := pow2_mul_int x₂.k y₂.k
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem qnormSq_eqv_mul_conj (x : DyadicCyc) : (qnormSq x).eqv (qmul x (qconj x)) := by
  unfold DyadicCyc.eqv qnormSq qmul qconj
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem qnormSq_congr {x y : DyadicCyc} (h : x.eqv y) : (qnormSq x).eqv (qnormSq y) :=
  DyadicCyc.eqv_trans (qnormSq_eqv_mul_conj x)
    (DyadicCyc.eqv_trans (qmul_congr h (qconj_congr h)) (DyadicCyc.eqv_symm (qnormSq_eqv_mul_conj y)))

theorem qadd_comm (x y : DyadicCyc) : (qadd x y).eqv (qadd y x) := by
  apply DyadicCyc.eqv_trans (qadd_eqv_scaled x y)
  apply DyadicCyc.eqv_trans _ (DyadicCyc.eqv_symm (qadd_eqv_scaled y x))
  unfold DyadicCyc.eqv qaddScaled
  dsimp only
  have h1 := pow2_mul_int x.k y.k
  have h2 := pow2_mul_int y.k x.k
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem qadd_assoc (x y z : DyadicCyc) : (qadd (qadd x y) z).eqv (qadd x (qadd y z)) := by
  have h1 : (qadd (qadd x y) z).eqv (qaddScaled (qaddScaled x y) z) :=
    DyadicCyc.eqv_trans (qadd_congr (qadd_eqv_scaled x y) (DyadicCyc.eqv_refl z))
      (qadd_eqv_scaled _ z)
  have h2 : (qadd x (qadd y z)).eqv (qaddScaled x (qaddScaled y z)) :=
    DyadicCyc.eqv_trans (qadd_congr (DyadicCyc.eqv_refl x) (qadd_eqv_scaled y z))
      (qadd_eqv_scaled x _)
  apply DyadicCyc.eqv_trans h1
  apply DyadicCyc.eqv_trans _ (DyadicCyc.eqv_symm h2)
  unfold DyadicCyc.eqv qaddScaled
  dsimp only
  have hmxy := pow2_mul_int x.k y.k
  have hmyz := pow2_mul_int y.k z.k
  have h1' := pow2_mul_int (x.k + y.k) z.k
  have h2' := pow2_mul_int x.k (y.k + z.k)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem qadd_zero_left (x : DyadicCyc) : (qadd qzero x).eqv x := by
  apply DyadicCyc.eqv_trans (qadd_eqv_scaled qzero x)
  unfold DyadicCyc.eqv qaddScaled qzero
  dsimp only
  have hm := pow2_mul_int 0 x.k
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem qadd_zero_right (x : DyadicCyc) : (qadd x qzero).eqv x :=
  DyadicCyc.eqv_trans (qadd_comm x qzero) (qadd_zero_left x)

theorem qneg_neg (x : DyadicCyc) : (qneg (qneg x)).eqv x := by
  unfold DyadicCyc.eqv qneg
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem qmul_qadd_left (c x y : DyadicCyc) :
    (qmul c (qadd x y)).eqv (qadd (qmul c x) (qmul c y)) := by
  have h1 : (qmul c (qadd x y)).eqv (qmul c (qaddScaled x y)) :=
    qmul_congr (DyadicCyc.eqv_refl c) (qadd_eqv_scaled x y)
  have h2 : (qadd (qmul c x) (qmul c y)).eqv (qaddScaled (qmul c x) (qmul c y)) :=
    qadd_eqv_scaled _ _
  apply DyadicCyc.eqv_trans h1
  apply DyadicCyc.eqv_trans _ (DyadicCyc.eqv_symm h2)
  unfold DyadicCyc.eqv qmul qaddScaled
  dsimp only
  have hcx := pow2_mul_int c.k x.k
  have hcy := pow2_mul_int c.k y.k
  have hxy := pow2_mul_int x.k y.k
  have hl := pow2_mul_int c.k (x.k + y.k)
  have hr := pow2_mul_int (c.k + x.k) (c.k + y.k)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem qmul_qsub_left (c x y : DyadicCyc) :
    (qmul c (qsub x y)).eqv (qsub (qmul c x) (qmul c y)) := by
  unfold qsub
  apply DyadicCyc.eqv_trans (qmul_qadd_left c x (qneg y))
  apply qadd_congr (DyadicCyc.eqv_refl _)
  unfold DyadicCyc.eqv qmul qneg
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem qmul_assoc (x y z : DyadicCyc) :
    (qmul (qmul x y) z).eqv (qmul x (qmul y z)) := by
  unfold DyadicCyc.eqv qmul
  dsimp only
  have h1 := pow2_mul_int (x.k + y.k) z.k
  have h2 := pow2_mul_int x.k (y.k + z.k)
  have h3 := pow2_mul_int x.k y.k
  have h4 := pow2_mul_int y.k z.k
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem qmul_comm (x y : DyadicCyc) : (qmul x y).eqv (qmul y x) := by
  unfold DyadicCyc.eqv qmul
  dsimp only
  have h1 := pow2_mul_int x.k y.k
  have h2 := pow2_mul_int y.k x.k
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-! ### Exact Integral Domain Property (`ℤ[1/2, √2, i]` has Zero Divisors-Free Multiplication) -/

/-- Galois conjugation `√2 ↦ -√2` in `ℤ[1/2, √2, i]`. -/
def qgaloisConj (x : DyadicCyc) : DyadicCyc :=
  ⟨x.a, -x.b, x.c, -x.d, x.k⟩

/-- Exact integer field norm `N_{ℚ(√2, i)/ℚ}(a + b√2 + (c + d√2)i)` of the numerator. -/
def qfieldNorm (x : DyadicCyc) : Int :=
  let n1 := x.a * x.a + 2 * x.b * x.b + x.c * x.c + 2 * x.d * x.d
  let n2 := 2 * (x.a * x.b + x.c * x.d)
  n1 * n1 - 2 * n2 * n2

private theorem nat_sq_eq_two_mul_sq : ∀ (a b : Nat), a * a = 2 * (b * b) → a = 0 ∧ b = 0 := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b h
    by_cases ha0 : a = 0
    · subst ha0
      have hb0 : b * b = 0 := by omega
      exact ⟨rfl, (Nat.mul_eq_zero.mp hb0).elim id id⟩
    · have ha_even : a % 2 = 0 := by
        by_cases hodd : a % 2 = 1
        · have : (a * a) % 2 = 1 := by
            have := Nat.div_add_mod a 2
            have : a * a = 2 * (2 * (a / 2) * (a / 2) + 2 * (a / 2)) + 1 := by grind
            omega
          omega
        · omega
      let a' := a / 2
      have ha_eq : a = 2 * a' := by omega
      have hb_sq : b * b = 2 * (a' * a') := by rw [ha_eq] at h; grind
      have hb_even : b % 2 = 0 := by
        by_cases hodd : b % 2 = 1
        · have : (b * b) % 2 = 1 := by
            have := Nat.div_add_mod b 2
            have : b * b = 2 * (2 * (b / 2) * (b / 2) + 2 * (b / 2)) + 1 := by grind
            omega
          omega
        · omega
      let b' := b / 2
      have hb_eq : b = 2 * b' := by omega
      have ha'_sq : a' * a' = 2 * (b' * b') := by rw [hb_eq] at hb_sq; grind
      have hlt : a' < a := by omega
      have ⟨ha'0, _⟩ := ih a' hlt b' ha'_sq
      omega

private theorem int_sq_eq_two_mul_sq {a b : Int} (h : a * a = 2 * (b * b)) : a = 0 ∧ b = 0 := by
  have hnat : a.natAbs * a.natAbs = 2 * (b.natAbs * b.natAbs) := by
    have h1 : (a * a).natAbs = a.natAbs * a.natAbs := Int.natAbs_mul a a
    have h2 : (2 * (b * b)).natAbs = 2 * (b.natAbs * b.natAbs) := by
      rw [Int.natAbs_mul, Int.natAbs_mul]; rfl
    rw [← h1, ← h2, h]
  have ⟨ha, hb⟩ := nat_sq_eq_two_mul_sq a.natAbs b.natAbs hnat
  exact ⟨Int.natAbs_eq_zero.mp ha, Int.natAbs_eq_zero.mp hb⟩

private theorem qfieldNorm_eq_sum_of_squares (x : DyadicCyc) :
    qfieldNorm x =
      (x.a * x.a - 2 * x.b * x.b) * (x.a * x.a - 2 * x.b * x.b) +
      (x.c * x.c - 2 * x.d * x.d) * (x.c * x.c - 2 * x.d * x.d) +
      2 * ((x.a * x.c - 2 * x.b * x.d) * (x.a * x.c - 2 * x.b * x.d)) +
      4 * ((x.a * x.d - x.b * x.c) * (x.a * x.d - x.b * x.c)) := by
  unfold qfieldNorm; dsimp only; grind

private theorem int_sq_nonneg (z : Int) : 0 ≤ z * z := by
  rcases Int.le_total 0 z with h | h
  · exact Int.mul_nonneg h h
  · have h2 : 0 ≤ -z := by omega
    have := Int.mul_nonneg h2 h2
    have heq : (-z) * (-z) = z * z := by grind
    omega

theorem qfieldNorm_ne_zero_of_not_eqv_zero {x : DyadicCyc} (hnz : ¬ x.eqv qzero) :
    qfieldNorm x ≠ 0 := by
  intro hz
  rw [qfieldNorm_eq_sum_of_squares] at hz
  have hs1 := int_sq_nonneg (x.a * x.a - 2 * x.b * x.b)
  have hs2 := int_sq_nonneg (x.c * x.c - 2 * x.d * x.d)
  have hs3 := int_sq_nonneg (x.a * x.c - 2 * x.b * x.d)
  have hs4 := int_sq_nonneg (x.a * x.d - x.b * x.c)
  have h1z : (x.a * x.a - 2 * x.b * x.b) * (x.a * x.a - 2 * x.b * x.b) = 0 := by omega
  have h2z : (x.c * x.c - 2 * x.d * x.d) * (x.c * x.c - 2 * x.d * x.d) = 0 := by omega
  have hab : x.a * x.a = 2 * (x.b * x.b) := by
    have h0 := (Int.mul_eq_zero.mp h1z).elim id id; grind
  have hcd : x.c * x.c = 2 * (x.d * x.d) := by
    have h0 := (Int.mul_eq_zero.mp h2z).elim id id; grind
  have ⟨ha0, hb0⟩ := int_sq_eq_two_mul_sq hab
  have ⟨hc0, hd0⟩ := int_sq_eq_two_mul_sq hcd
  apply hnz
  unfold DyadicCyc.eqv qzero; dsimp only
  rw [ha0, hb0, hc0, hd0]; simp

private theorem qmul_fieldNorm_factor (x : DyadicCyc) :
    (qmul (qmul (qconj x) (qgaloisConj (qnormSq x))) x).eqv ⟨qfieldNorm x, 0, 0, 0, 4 * x.k⟩ := by
  unfold DyadicCyc.eqv qmul qconj qgaloisConj qnormSq qfieldNorm
  dsimp only
  have hk : x.k + (x.k + x.k) + x.k = 4 * x.k := by omega
  rw [hk]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem qmul_zero_right (x : DyadicCyc) : (qmul x qzero).eqv qzero := by
  unfold DyadicCyc.eqv qmul qzero; dsimp only; simp

theorem qmul_zero_left (x : DyadicCyc) : (qmul qzero x).eqv qzero := by
  unfold DyadicCyc.eqv qmul qzero; dsimp only; simp

/-- **Integral Domain Theorem (`DyadicCyc.eqv_zero_of_mul_eqv_zero`):**
    `ℤ[1/2, √2, i]` has ZERO non-trivial zero divisors: `x · y ≈ 0 → x ≈ 0 ∨ y ≈ 0`. -/
theorem DyadicCyc.eqv_zero_of_mul_eqv_zero {x y : DyadicCyc} (h : (qmul x y).eqv qzero) :
    x.eqv qzero ∨ y.eqv qzero := by
  by_cases hx : x.eqv qzero
  · exact Or.inl hx
  · right
    have hfn : qfieldNorm x ≠ 0 := qfieldNorm_ne_zero_of_not_eqv_zero hx
    let fac := qmul (qconj x) (qgaloisConj (qnormSq x))
    have h1 : (qmul ⟨qfieldNorm x, 0, 0, 0, 4 * x.k⟩ y).eqv (qmul (qmul fac x) y) :=
      qmul_congr (DyadicCyc.eqv_symm (qmul_fieldNorm_factor x)) (DyadicCyc.eqv_refl y)
    have h2 : (qmul (qmul fac x) y).eqv (qmul fac (qmul x y)) := qmul_assoc fac x y
    have h3 : (qmul fac (qmul x y)).eqv (qmul fac qzero) := qmul_congr (DyadicCyc.eqv_refl fac) h
    have h4 : (qmul fac qzero).eqv qzero := qmul_zero_right fac
    have hall := DyadicCyc.eqv_trans h1 (DyadicCyc.eqv_trans h2 (DyadicCyc.eqv_trans h3 h4))
    unfold DyadicCyc.eqv qmul qzero at hall
    dsimp only at hall
    rcases hall with ⟨ha, hb, hc, hd⟩
    have ha0 : qfieldNorm x * y.a = 0 := by omega
    have hb0 : qfieldNorm x * y.b = 0 := by omega
    have hc0 : qfieldNorm x * y.c = 0 := by omega
    have hd0 : qfieldNorm x * y.d = 0 := by omega
    have hya := (Int.mul_eq_zero.mp ha0).resolve_left hfn
    have hyb := (Int.mul_eq_zero.mp hb0).resolve_left hfn
    have hyc := (Int.mul_eq_zero.mp hc0).resolve_left hfn
    have hyd := (Int.mul_eq_zero.mp hd0).resolve_left hfn
    unfold DyadicCyc.eqv qzero; dsimp only
    rw [hya, hyb, hyc, hyd]; simp

theorem qnormSq_neg (x : DyadicCyc) : (qnormSq (qneg x)).eqv (qnormSq x) := by
  unfold DyadicCyc.eqv qnormSq qneg
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem qnormSq_mul_qi (x : DyadicCyc) : (qnormSq (qmul qi x)).eqv (qnormSq x) := by
  unfold DyadicCyc.eqv qnormSq qmul qi
  dsimp only
  have h1 := pow2_mul_int 0 x.k
  have h2 := pow2_mul_int (0 + x.k) (0 + x.k)
  have h3 := pow2_mul_int x.k x.k
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem qnormSq_mul_neg_qi (x : DyadicCyc) : (qnormSq (qmul (qneg qi) x)).eqv (qnormSq x) := by
  unfold DyadicCyc.eqv qnormSq qmul qneg qi
  dsimp only
  have h1 := pow2_mul_int 0 x.k
  have h2 := pow2_mul_int (0 + x.k) (0 + x.k)
  have h3 := pow2_mul_int x.k x.k
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem qmul_qi_two (x : DyadicCyc) : (qmul qi (qmul qi x)).eqv (qneg x) := by
  unfold DyadicCyc.eqv qmul qi qneg
  dsimp only
  have h1 := pow2_mul_int 0 x.k
  have h2 := pow2_mul_int 0 (0 + x.k)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem qmul_qi_three (x : DyadicCyc) : (qmul qi (qmul qi (qmul qi x))).eqv (qmul (qneg qi) x) := by
  unfold DyadicCyc.eqv qmul qi qneg
  dsimp only
  have h1 := pow2_mul_int 0 x.k
  have h2 := pow2_mul_int 0 (0 + x.k)
  have h3 := pow2_mul_int 0 (0 + (0 + x.k))
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem qmul_neg_qi_qi (x : DyadicCyc) : (qmul (qneg qi) (qmul qi x)).eqv x := by
  unfold DyadicCyc.eqv qmul qi qneg
  dsimp only
  have h1 := pow2_mul_int 0 x.k
  have h2 := pow2_mul_int 0 (0 + x.k)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem qmul_qi_neg_qi (x : DyadicCyc) : (qmul qi (qmul (qneg qi) x)).eqv x := by
  unfold DyadicCyc.eqv qmul qi qneg
  dsimp only
  have h1 := pow2_mul_int 0 x.k
  have h2 := pow2_mul_int 0 (0 + x.k)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem qconj_qmul_qi_inner (x y : DyadicCyc) :
    (qmul (qconj (qmul qi x)) y).eqv (qmul (qconj x) (qmul (qneg qi) y)) := by
  unfold DyadicCyc.eqv qmul qconj qi qneg
  dsimp only
  have h1 : 0 + x.k + y.k = x.k + (0 + y.k) := by omega
  rw [h1]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem qconj_qmul_neg_qi_inner (x y : DyadicCyc) :
    (qmul (qconj (qmul (qneg qi) x)) y).eqv (qmul (qconj x) (qmul qi y)) := by
  unfold DyadicCyc.eqv qmul qconj qi qneg
  dsimp only
  have h1 : 0 + x.k + y.k = x.k + (0 + y.k) := by omega
  rw [h1]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem qconj_qneg_inner (x y : DyadicCyc) :
    (qmul (qconj (qneg x)) y).eqv (qmul (qconj x) (qneg y)) := by
  unfold DyadicCyc.eqv qmul qconj qneg
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- Exact 2-component Hadamard self-adjointness identity in `ℤ[1/2, √2, i]`:
    `conj((x1 + x2)/√2)·y1 + conj((x1 - x2)/√2)·y2 = conj(x1)·(y1 + y2)/√2 + conj(x2)·(y1 - y2)/√2`. -/
theorem hadamard_pair_innerProd (x1 x2 y1 y2 : DyadicCyc) :
    (qadd (qmul (qconj (qmul qinvSqrt2 (qadd x1 x2))) y1)
          (qmul (qconj (qmul qinvSqrt2 (qsub x1 x2))) y2)).eqv
    (qadd (qmul (qconj x1) (qmul qinvSqrt2 (qadd y1 y2)))
          (qmul (qconj x2) (qmul qinvSqrt2 (qsub y1 y2)))) := by
  let x1' := x1.scalePow2 x2.k
  let x2' := x2.scalePow2 x1.k
  let y1' := y1.scalePow2 y2.k
  let y2' := y2.scalePow2 y1.k
  have hx1 : x1.eqv x1' := DyadicCyc.eqv_scalePow2 x1 x2.k
  have hx2 : x2.eqv x2' := DyadicCyc.eqv_scalePow2 x2 x1.k
  have hy1 : y1.eqv y1' := DyadicCyc.eqv_scalePow2 y1 y2.k
  have hy2 : y2.eqv y2' := DyadicCyc.eqv_scalePow2 y2 y1.k
  have hlhs :
      (qadd (qmul (qconj (qmul qinvSqrt2 (qadd x1 x2))) y1)
            (qmul (qconj (qmul qinvSqrt2 (qsub x1 x2))) y2)).eqv
      (qadd (qmul (qconj (qmul qinvSqrt2 (qadd x1' x2'))) y1')
            (qmul (qconj (qmul qinvSqrt2 (qsub x1' x2'))) y2')) :=
    qadd_congr
      (qmul_congr (qconj_congr (qmul_congr (DyadicCyc.eqv_refl _) (qadd_congr hx1 hx2))) hy1)
      (qmul_congr (qconj_congr (qmul_congr (DyadicCyc.eqv_refl _) (qsub_congr hx1 hx2))) hy2)
  have hrhs :
      (qadd (qmul (qconj x1') (qmul qinvSqrt2 (qadd y1' y2')))
            (qmul (qconj x2') (qmul qinvSqrt2 (qsub y1' y2')))).eqv
      (qadd (qmul (qconj x1) (qmul qinvSqrt2 (qadd y1 y2)))
            (qmul (qconj x2) (qmul qinvSqrt2 (qsub y1 y2)))) :=
    qadd_congr
      (qmul_congr (qconj_congr (DyadicCyc.eqv_symm hx1))
        (qmul_congr (DyadicCyc.eqv_refl _) (qadd_congr (DyadicCyc.eqv_symm hy1) (DyadicCyc.eqv_symm hy2))))
      (qmul_congr (qconj_congr (DyadicCyc.eqv_symm hx2))
        (qmul_congr (DyadicCyc.eqv_refl _) (qsub_congr (DyadicCyc.eqv_symm hy1) (DyadicCyc.eqv_symm hy2))))
  apply DyadicCyc.eqv_trans hlhs
  apply DyadicCyc.eqv_trans _ hrhs
  have hadd_same : ∀ (u v : DyadicCyc), u.k = v.k →
      qadd u v = ⟨u.a + v.a, u.b + v.b, u.c + v.c, u.d + v.d, v.k⟩ := by
    intro u v hk
    unfold qadd
    have hle : u.k ≤ v.k := by omega
    have hsub : v.k - u.k = 0 := by omega
    simp only [hle, ↓reduceIte, hsub, Nat.pow_zero, Int.natCast_one, Int.mul_one]
  have hkx : x1'.k = x2'.k := by dsimp [x1', x2', DyadicCyc.scalePow2]; omega
  have hky : y1'.k = y2'.k := by dsimp [y1', y2', DyadicCyc.scalePow2]; omega
  unfold qsub
  rw [hadd_same x1' x2' hkx, hadd_same x1' (qneg x2') hkx,
      hadd_same y1' y2' hky, hadd_same y1' (qneg y2') hky]
  rw [hadd_same
    (qmul (qconj (qmul qinvSqrt2 ⟨x1'.a + x2'.a, x1'.b + x2'.b, x1'.c + x2'.c, x1'.d + x2'.d, x2'.k⟩)) y1')
    (qmul (qconj (qmul qinvSqrt2 ⟨x1'.a + (qneg x2').a, x1'.b + (qneg x2').b, x1'.c + (qneg x2').c, x1'.d + (qneg x2').d, (qneg x2').k⟩)) y2')
    (by unfold qmul qconj qneg qinvSqrt2; dsimp only; omega)]
  rw [hadd_same
    (qmul (qconj x1') (qmul qinvSqrt2 ⟨y1'.a + y2'.a, y1'.b + y2'.b, y1'.c + y2'.c, y1'.d + y2'.d, y2'.k⟩))
    (qmul (qconj x2') (qmul qinvSqrt2 ⟨y1'.a + (qneg y2').a, y1'.b + (qneg y2').b, y1'.c + (qneg y2').c, y1'.d + (qneg y2').d, (qneg y2').k⟩))
    (by unfold qmul qconj qneg qinvSqrt2; dsimp only; omega)]
  unfold DyadicCyc.eqv qmul qconj qinvSqrt2 qneg
  dsimp only
  have hkeq : 1 + x2'.k + y2'.k = x2'.k + (1 + y2'.k) := by omega
  rw [hkeq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem qmul_qi_four (x : DyadicCyc) :
    (qmul qi (qmul qi (qmul qi (qmul qi x)))).eqv x :=
  DyadicCyc.eqv_trans (qmul_qi_two _)
    (DyadicCyc.eqv_trans (qneg_congr (qmul_qi_two x)) (qneg_neg x))

/-! ### Exact Cyclotomic Power-Basis Ring `ℤ[ω₈, 1/2]` (`ω₈⁴ = -1`) & Clifford+T Algebra -/

/-- Exact dyadic 8th-cyclotomic ring element `(c0 + c1·ω₈ + c2·ω₈² + c3·ω₈³) / 2^k`
    where `ω₈ = e^(iπ/4)` satisfies `ω₈⁴ = -1` and `(ω₈ + ω₈⁻¹)/2 = 1/√2`. -/
structure Cyc8 where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  k  : Nat
  deriving Repr

/-- Exact addition in `ℤ[ω₈, 1/2]`. -/
def Cyc8.add (x y : Cyc8) : Cyc8 :=
  if x.k ≤ y.k then
    let s : Int := ((2 ^ (y.k - x.k) : Nat) : Int)
    ⟨x.c0 * s + y.c0, x.c1 * s + y.c1, x.c2 * s + y.c2, x.c3 * s + y.c3, y.k⟩
  else
    let s : Int := ((2 ^ (x.k - y.k) : Nat) : Int)
    ⟨x.c0 + y.c0 * s, x.c1 + y.c1 * s, x.c2 + y.c2 * s, x.c3 + y.c3 * s, x.k⟩

/-- Exact multiplication in `ℤ[ω₈, 1/2]` reducing `ω₈⁴ = -1`, `ω₈⁵ = -ω₈`, `ω₈⁶ = -ω₈²`. -/
def Cyc8.mul (x y : Cyc8) : Cyc8 :=
  ⟨x.c0 * y.c0 - x.c1 * y.c3 - x.c2 * y.c2 - x.c3 * y.c1,
   x.c0 * y.c1 + x.c1 * y.c0 - x.c2 * y.c3 - x.c3 * y.c2,
   x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0 - x.c3 * y.c3,
   x.c0 * y.c3 + x.c1 * y.c2 + x.c2 * y.c1 + x.c3 * y.c0,
   x.k + y.k⟩

/-- Canonical isomorphism `ℤ[ω₈, 1/2] → ℤ[1/2, √2, i]` via
    `ω₈ = (√2 + i√2)/2`, `ω₈² = i`, `ω₈³ = (-√2 + i√2)/2`. -/
def Cyc8.toDyadicCyc (x : Cyc8) : DyadicCyc :=
  ⟨2 * x.c0, x.c1 - x.c3, 2 * x.c2, x.c1 + x.c3, x.k + 1⟩

/-- Inverse isomorphism `ℤ[1/2, √2, i] → ℤ[ω₈, 1/2]` via
    `√2 = ω₈ - ω₈³`, `i = ω₈²`, `i√2 = ω₈ + ω₈³`. -/
def DyadicCyc.toCyc8 (x : DyadicCyc) : Cyc8 :=
  ⟨x.a, x.b + x.d, x.c, x.d - x.b, x.k⟩

/-- Exact ring isomorphism round-trip: `x.toCyc8.toDyadicCyc ≈ x`. -/
theorem DyadicCyc.toCyc8_toDyadicCyc_eqv (x : DyadicCyc) :
    (x.toCyc8.toDyadicCyc).eqv x := by
  unfold DyadicCyc.toCyc8 Cyc8.toDyadicCyc DyadicCyc.eqv; dsimp only
  have hp : ((2 ^ (x.k + 1) : Nat) : Int) = ((2 ^ x.k : Nat) : Int) * 2 := by
    rw [Nat.pow_succ, Int.natCast_mul]; rfl
  rw [hp]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- `Cyc8.toDyadicCyc` is an exact ring homomorphism preserving addition and multiplication! -/
theorem Cyc8.toDyadicCyc_mul (x y : Cyc8) :
    (x.mul y).toDyadicCyc.eqv (qmul x.toDyadicCyc y.toDyadicCyc) := by
  unfold Cyc8.mul Cyc8.toDyadicCyc qmul DyadicCyc.eqv; dsimp only
  have hp1 : ((2 ^ (x.k + y.k + 1) : Nat) : Int) = ((2 ^ (x.k + y.k) : Nat) : Int) * 2 := by
    rw [Nat.pow_succ, Int.natCast_mul]; rfl
  have hp2 : ((2 ^ (x.k + 1 + (y.k + 1)) : Nat) : Int) = ((2 ^ (x.k + y.k) : Nat) : Int) * 4 := by
    have : x.k + 1 + (y.k + 1) = (x.k + y.k) + 2 := by omega
    rw [this, Nat.pow_add, Int.natCast_mul]; rfl
  rw [hp1, hp2]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- Exact cyclotomic identities for `ω₈ = e^(iπ/4)`:
    `ω₈² = i`, `ω₈⁴ = -1`, `ω₈ · ω₈* = 1`, and `(ω₈ + ω₈*)/2 = 1/√2`. -/
theorem qomega8_identities :
    (qmul qomega8 qomega8).eqv qi ∧
    (qmul (qmul qomega8 qomega8) (qmul qomega8 qomega8)).eqv qnegOne ∧
    (qmul qomega8 qomega8Conj).eqv qone ∧
    (qmul qHalf (qadd qomega8 qomega8Conj)).eqv qinvSqrt2 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

theorem qmul_omega8_two (x : DyadicCyc) :
    (qmul qomega8 (qmul qomega8 x)).eqv (qmul qi x) := by
  unfold DyadicCyc.eqv qmul qomega8 qi; dsimp only
  have hp1 : ((2 ^ (1 + (1 + x.k)) : Nat) : Int) = 4 * ((2 ^ x.k : Nat) : Int) := by
    have : 1 + (1 + x.k) = 2 + x.k := by omega
    rw [this, Nat.pow_add, Int.natCast_mul]; rfl
  have hp2 : ((2 ^ (0 + x.k) : Nat) : Int) = ((2 ^ x.k : Nat) : Int) := by simp
  rw [hp1, hp2]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem qmul_omega8Conj_omega8 (x : DyadicCyc) :
    (qmul qomega8Conj (qmul qomega8 x)).eqv x := by
  unfold DyadicCyc.eqv qmul qomega8 qomega8Conj; dsimp only
  have hp1 : ((2 ^ (1 + (1 + x.k)) : Nat) : Int) = 4 * ((2 ^ x.k : Nat) : Int) := by
    have : 1 + (1 + x.k) = 2 + x.k := by omega
    rw [this, Nat.pow_add, Int.natCast_mul]; rfl
  rw [hp1]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem qmul_omega8_omega8Conj (x : DyadicCyc) :
    (qmul qomega8 (qmul qomega8Conj x)).eqv x := by
  unfold DyadicCyc.eqv qmul qomega8 qomega8Conj; dsimp only
  have hp1 : ((2 ^ (1 + (1 + x.k)) : Nat) : Int) = 4 * ((2 ^ x.k : Nat) : Int) := by
    have : 1 + (1 + x.k) = 2 + x.k := by omega
    rw [this, Nat.pow_add, Int.natCast_mul]; rfl
  rw [hp1]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem qnormSq_mul_omega8 (x : DyadicCyc) :
    (qnormSq (qmul qomega8 x)).eqv (qnormSq x) := by
  unfold DyadicCyc.eqv qnormSq qmul qomega8; dsimp only
  have hp1 : ((2 ^ ((1 + x.k) + (1 + x.k)) : Nat) : Int) = 4 * ((2 ^ (x.k + x.k) : Nat) : Int) := by
    have : (1 + x.k) + (1 + x.k) = 2 + (x.k + x.k) := by omega
    rw [this, Nat.pow_add, Int.natCast_mul]; rfl
  rw [hp1]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem qnormSq_mul_omega8Conj (x : DyadicCyc) :
    (qnormSq (qmul qomega8Conj x)).eqv (qnormSq x) := by
  unfold DyadicCyc.eqv qnormSq qmul qomega8Conj; dsimp only
  have hp1 : ((2 ^ ((1 + x.k) + (1 + x.k)) : Nat) : Int) = 4 * ((2 ^ (x.k + x.k) : Nat) : Int) := by
    have : (1 + x.k) + (1 + x.k) = 2 + (x.k + x.k) := by omega
    rw [this, Nat.pow_add, Int.natCast_mul]; rfl
  rw [hp1]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem qconj_qmul_omega8_inner (x y : DyadicCyc) :
    (qmul (qconj (qmul qomega8 x)) y).eqv (qmul (qconj x) (qmul qomega8Conj y)) := by
  unfold DyadicCyc.eqv qmul qconj qomega8 qomega8Conj; dsimp only
  have hk : 1 + x.k + y.k = x.k + (1 + y.k) := by omega
  rw [hk]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem qconj_qmul_omega8Conj_inner (x y : DyadicCyc) :
    (qmul (qconj (qmul qomega8Conj x)) y).eqv (qmul (qconj x) (qmul qomega8 y)) := by
  unfold DyadicCyc.eqv qmul qconj qomega8 qomega8Conj; dsimp only
  have hk : 1 + x.k + y.k = x.k + (1 + y.k) := by omega
  rw [hk]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- Exact Hadamard 2-component involution: `((x+y)/√2 + (x-y)/√2)/√2 = x`. -/
theorem hadamard_pair_involutive_fst (x y : DyadicCyc) :
    (qmul qinvSqrt2 (qadd (qmul qinvSqrt2 (qadd x y)) (qmul qinvSqrt2 (qsub x y)))).eqv x := by
  let x' := x.scalePow2 y.k
  let y' := y.scalePow2 x.k
  have hx : x.eqv x' := DyadicCyc.eqv_scalePow2 x y.k
  have hy : y.eqv y' := DyadicCyc.eqv_scalePow2 y x.k
  -- Reduce to same-scale operands `x'` and `y'` (both at scale `x.k + y.k`)
  have hcongr :
      (qmul qinvSqrt2 (qadd (qmul qinvSqrt2 (qadd x y)) (qmul qinvSqrt2 (qsub x y)))).eqv
      (qmul qinvSqrt2 (qadd (qmul qinvSqrt2 (qadd x' y')) (qmul qinvSqrt2 (qsub x' y')))) :=
    qmul_congr (DyadicCyc.eqv_refl _)
      (qadd_congr
        (qmul_congr (DyadicCyc.eqv_refl _) (qadd_congr hx hy))
        (qmul_congr (DyadicCyc.eqv_refl _) (qsub_congr hx hy)))
  apply DyadicCyc.eqv_trans hcongr
  apply DyadicCyc.eqv_trans _ (DyadicCyc.eqv_symm hx)
  -- Direct exact ring verification for same-scale `x'`, `y'`
  have hadd_same : ∀ (u v : DyadicCyc), u.k = v.k →
      qadd u v = ⟨u.a + v.a, u.b + v.b, u.c + v.c, u.d + v.d, v.k⟩ := by
    intro u v hk
    unfold qadd
    have hle : u.k ≤ v.k := by omega
    have hsub : v.k - u.k = 0 := by omega
    simp only [hle, ↓reduceIte, hsub, Nat.pow_zero, Int.natCast_one, Int.mul_one]
  have hk : x'.k = y'.k := by dsimp [x', y', DyadicCyc.scalePow2]; omega
  have h1 := hadd_same x' y' hk
  have h2 := hadd_same x' (qneg y') hk
  unfold qsub
  rw [h1, h2]
  rw [hadd_same
    (qmul qinvSqrt2 ⟨x'.a + y'.a, x'.b + y'.b, x'.c + y'.c, x'.d + y'.d, y'.k⟩)
    (qmul qinvSqrt2 ⟨x'.a + (qneg y').a, x'.b + (qneg y').b, x'.c + (qneg y').c, x'.d + (qneg y').d, (qneg y').k⟩)
    rfl]
  unfold DyadicCyc.eqv qmul qinvSqrt2 qneg
  dsimp only
  have hp1 : ((2 ^ (1 + (1 + y'.k)) : Nat) : Int) = 4 * ((2 ^ y'.k : Nat) : Int) := by
    have : 1 + (1 + y'.k) = 2 + y'.k := by omega
    rw [this, Nat.pow_add, Int.natCast_mul]
    rfl
  rw [hp1, hk]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- Exact Hadamard 2-component involution: `((x+y)/√2 - (x-y)/√2)/√2 = y`. -/
theorem hadamard_pair_involutive_snd (x y : DyadicCyc) :
    (qmul qinvSqrt2 (qsub (qmul qinvSqrt2 (qadd x y)) (qmul qinvSqrt2 (qsub x y)))).eqv y := by
  let x' := x.scalePow2 y.k
  let y' := y.scalePow2 x.k
  have hx : x.eqv x' := DyadicCyc.eqv_scalePow2 x y.k
  have hy : y.eqv y' := DyadicCyc.eqv_scalePow2 y x.k
  have hcongr :
      (qmul qinvSqrt2 (qsub (qmul qinvSqrt2 (qadd x y)) (qmul qinvSqrt2 (qsub x y)))).eqv
      (qmul qinvSqrt2 (qsub (qmul qinvSqrt2 (qadd x' y')) (qmul qinvSqrt2 (qsub x' y')))) :=
    qmul_congr (DyadicCyc.eqv_refl _)
      (qsub_congr
        (qmul_congr (DyadicCyc.eqv_refl _) (qadd_congr hx hy))
        (qmul_congr (DyadicCyc.eqv_refl _) (qsub_congr hx hy)))
  apply DyadicCyc.eqv_trans hcongr
  apply DyadicCyc.eqv_trans _ (DyadicCyc.eqv_symm hy)
  have hadd_same : ∀ (u v : DyadicCyc), u.k = v.k →
      qadd u v = ⟨u.a + v.a, u.b + v.b, u.c + v.c, u.d + v.d, v.k⟩ := by
    intro u v hk
    unfold qadd
    have hle : u.k ≤ v.k := by omega
    have hsub : v.k - u.k = 0 := by omega
    simp only [hle, ↓reduceIte, hsub, Nat.pow_zero, Int.natCast_one, Int.mul_one]
  have hk : x'.k = y'.k := by dsimp [x', y', DyadicCyc.scalePow2]; omega
  have h1 := hadd_same x' y' hk
  have h2 := hadd_same x' (qneg y') hk
  unfold qsub
  rw [h1, h2]
  rw [hadd_same
    (qmul qinvSqrt2 ⟨x'.a + y'.a, x'.b + y'.b, x'.c + y'.c, x'.d + y'.d, y'.k⟩)
    (qneg (qmul qinvSqrt2 ⟨x'.a + (qneg y').a, x'.b + (qneg y').b, x'.c + (qneg y').c, x'.d + (qneg y').d, (qneg y').k⟩))
    rfl]
  unfold DyadicCyc.eqv qmul qinvSqrt2 qneg
  dsimp only
  have hp1 : ((2 ^ (1 + (1 + y'.k)) : Nat) : Int) = 4 * ((2 ^ y'.k : Nat) : Int) := by
    have : 1 + (1 + y'.k) = 2 + y'.k := by omega
    rw [this, Nat.pow_add, Int.natCast_mul]
    rfl
  rw [hp1]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- Exact dyadic cyclotomic parallelogram law for Hadamard norm preservation:
    `|(x + y)/√2|² + |(x - y)/√2|² = |x|² + |y|²`. -/
theorem hadamard_pair_normSq (x y : DyadicCyc) :
    (qadd (qnormSq (qmul qinvSqrt2 (qadd x y)))
          (qnormSq (qmul qinvSqrt2 (qsub x y)))).eqv
    (qadd (qnormSq x) (qnormSq y)) := by
  let x' := x.scalePow2 y.k
  let y' := y.scalePow2 x.k
  have hx : x.eqv x' := DyadicCyc.eqv_scalePow2 x y.k
  have hy : y.eqv y' := DyadicCyc.eqv_scalePow2 y x.k
  have hlhs :
      (qadd (qnormSq (qmul qinvSqrt2 (qadd x y))) (qnormSq (qmul qinvSqrt2 (qsub x y)))).eqv
      (qadd (qnormSq (qmul qinvSqrt2 (qadd x' y'))) (qnormSq (qmul qinvSqrt2 (qsub x' y')))) :=
    qadd_congr
      (qnormSq_congr (qmul_congr (DyadicCyc.eqv_refl _) (qadd_congr hx hy)))
      (qnormSq_congr (qmul_congr (DyadicCyc.eqv_refl _) (qsub_congr hx hy)))
  have hrhs :
      (qadd (qnormSq x') (qnormSq y')).eqv (qadd (qnormSq x) (qnormSq y)) :=
    qadd_congr (qnormSq_congr (DyadicCyc.eqv_symm hx)) (qnormSq_congr (DyadicCyc.eqv_symm hy))
  apply DyadicCyc.eqv_trans hlhs
  apply DyadicCyc.eqv_trans _ hrhs
  have hadd_same : ∀ (u v : DyadicCyc), u.k = v.k →
      qadd u v = ⟨u.a + v.a, u.b + v.b, u.c + v.c, u.d + v.d, v.k⟩ := by
    intro u v hk
    unfold qadd
    have hle : u.k ≤ v.k := by omega
    have hsub : v.k - u.k = 0 := by omega
    simp only [hle, ↓reduceIte, hsub, Nat.pow_zero, Int.natCast_one, Int.mul_one]
  have hk : x'.k = y'.k := by dsimp [x', y', DyadicCyc.scalePow2]; omega
  unfold qsub
  rw [hadd_same x' y' hk, hadd_same x' (qneg y') hk]
  rw [hadd_same
    (qnormSq (qmul qinvSqrt2 ⟨x'.a + y'.a, x'.b + y'.b, x'.c + y'.c, x'.d + y'.d, y'.k⟩))
    (qnormSq (qmul qinvSqrt2 ⟨x'.a + (qneg y').a, x'.b + (qneg y').b, x'.c + (qneg y').c, x'.d + (qneg y').d, (qneg y').k⟩))
    rfl]
  rw [hadd_same (qnormSq x') (qnormSq y') (by unfold qnormSq; dsimp only; omega)]
  unfold DyadicCyc.eqv qnormSq qmul qinvSqrt2 qneg
  dsimp only
  have hp : ((2 ^ ((1 + y'.k) + (1 + y'.k)) : Nat) : Int) =
            4 * ((2 ^ (y'.k + y'.k) : Nat) : Int) := by
    have : (1 + y'.k) + (1 + y'.k) = 2 + (y'.k + y'.k) := by omega
    rw [this, Nat.pow_add, Int.natCast_mul]
    rfl
  rw [hp]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-! ## `n`-Qubit Quantum States & Exact Basis Bit Indexing -/

/-- Exact `n`-qubit state vector assigning a `DyadicCyc` amplitude to each of
    the `2^n` computational basis states `0 .. 2^n - 1`. -/
abbrev QState (n : Nat) := Fin (2 ^ n) → DyadicCyc

/-- Pointwise exact amplitude equivalence of two `n`-qubit quantum states. -/
def QState.eqv {n : Nat} (ψ φ : QState n) : Prop :=
  ∀ i : Fin (2 ^ n), (ψ i).eqv (φ i)

theorem QState.eqv_refl {n : Nat} (ψ : QState n) : QState.eqv ψ ψ :=
  fun i => DyadicCyc.eqv_refl (ψ i)

theorem QState.eqv_symm {n : Nat} {ψ φ : QState n} (h : QState.eqv ψ φ) : QState.eqv φ ψ :=
  fun i => DyadicCyc.eqv_symm (h i)

theorem QState.eqv_trans {n : Nat} {ψ φ χ : QState n}
    (h1 : QState.eqv ψ φ) (h2 : QState.eqv φ χ) : QState.eqv ψ χ :=
  fun i => DyadicCyc.eqv_trans (h1 i) (h2 i)

/-- Computational basis state `|idx⟩` of `n` qubits. -/
def basisState (n : Nat) (idx : Fin (2 ^ n)) : QState n :=
  fun i => if i == idx then qone else qzero

/-- Pointwise state addition `ψ + φ`. -/
def stateAdd {n : Nat} (ψ φ : QState n) : QState n :=
  fun i => qadd (ψ i) (φ i)

/-- Scalar multiplication `c · ψ`. -/
def stateScale {n : Nat} (c : DyadicCyc) (ψ : QState n) : QState n :=
  fun i => qmul c (ψ i)

/-- Extract bit `q` of computational basis index `idx`. -/
def bitAt (idx q : Nat) : Bool :=
  decide ((idx / 2 ^ q) % 2 = 1)

/-- Flip bit `q` of computational basis index `idx`. -/
def flipBit (idx q : Nat) : Nat :=
  if bitAt idx q then idx - 2 ^ q else idx + 2 ^ q

private theorem bitAt_add_pow2_false {idx q : Nat} (h : bitAt idx q = false) :
    bitAt (idx + 2 ^ q) q = true := by
  unfold bitAt at h ⊢
  simp only [decide_eq_false_iff_not] at h
  simp only [decide_eq_true_eq]
  rw [Nat.add_div_right _ (Nat.two_pow_pos q)]
  omega

private theorem bitAt_sub_pow2_true {idx q : Nat} (h : bitAt idx q = true) :
    2 ^ q ≤ idx ∧ bitAt (idx - 2 ^ q) q = false := by
  unfold bitAt at h ⊢
  simp only [decide_eq_true_eq] at h
  have hge1 : 1 ≤ idx / 2 ^ q := by
    cases hdiv : idx / 2 ^ q with
    | zero => rw [hdiv] at h; simp at h
    | succ _ => omega
  have hge : 2 ^ q ≤ idx := by
    have := Nat.div_add_mod idx (2 ^ q)
    have hmul : 2 ^ q * 1 ≤ 2 ^ q * (idx / 2 ^ q) := Nat.mul_le_mul_left (2 ^ q) hge1
    omega
  refine ⟨hge, ?_⟩
  simp only [decide_eq_false_iff_not]
  have heq : (idx - 2 ^ q) + 2 ^ q = idx := Nat.sub_add_cancel hge
  have hdiv : ((idx - 2 ^ q) + 2 ^ q) / 2 ^ q = (idx - 2 ^ q) / 2 ^ q + 1 :=
    Nat.add_div_right _ (Nat.two_pow_pos q)
  rw [heq] at hdiv
  omega

theorem flipBit_lt {n idx q : Nat} (hidx : idx < 2 ^ n) (hq : q < n) :
    flipBit idx q < 2 ^ n := by
  unfold flipBit
  cases hb : bitAt idx q with
  | true =>
    simp only [↓reduceIte]
    have hsub : idx - 2 ^ q ≤ idx := Nat.sub_le _ _
    omega
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold bitAt at hb
    simp only [decide_eq_false_iff_not] at hb
    have hdecomp : 2 ^ n = 2 ^ (n - q) * 2 ^ q := by
      rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have heven : 2 ^ (n - q) = 2 * 2 ^ (n - q - 1) := by
      conv => lhs; rw [show n - q = (n - q - 1) + 1 by omega]
      rw [Nat.pow_succ, Nat.mul_comm]
    have hqlt : idx / 2 ^ q < 2 ^ (n - q) := by
      rw [hdecomp] at hidx
      exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos q)).mpr hidx
    have hqle : idx / 2 ^ q + 2 ≤ 2 ^ (n - q) := by omega
    have hmod := Nat.div_add_mod idx (2 ^ q)
    have hmodlt : idx % 2 ^ q < 2 ^ q := Nat.mod_lt idx (Nat.two_pow_pos q)
    have hmul1 : (idx / 2 ^ q + 2) * 2 ^ q ≤ 2 ^ (n - q) * 2 ^ q :=
      Nat.mul_le_mul_right (2 ^ q) hqle
    have hmul2 : (idx / 2 ^ q + 2) * 2 ^ q = 2 ^ q * (idx / 2 ^ q) + 2 ^ q + 2 ^ q := by
      rw [Nat.add_mul, Nat.mul_comm (idx / 2 ^ q) (2 ^ q)]
      omega
    omega

theorem flipBit_flipBit (idx q : Nat) : flipBit (flipBit idx q) q = idx := by
  unfold flipBit
  cases hb : bitAt idx q with
  | true =>
    simp only [↓reduceIte]
    have ⟨hge, hbf⟩ := bitAt_sub_pow2_true hb
    simp only [hbf, Bool.false_eq_true, ↓reduceIte]
    omega
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hbt := bitAt_add_pow2_false hb
    simp only [hbt, ↓reduceIte]
    omega

theorem bitAt_flipBit_self (idx q : Nat) : bitAt (flipBit idx q) q = !bitAt idx q := by
  unfold flipBit
  cases hb : bitAt idx q with
  | true =>
    simp only [↓reduceIte, Bool.not_true]
    exact (bitAt_sub_pow2_true hb).2
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
    exact bitAt_add_pow2_false hb

theorem bitAt_flipBit_other {idx q q' : Nat} (hne : q' ≠ q) :
    bitAt (flipBit idx q) q' = bitAt idx q' := by
  by_cases hlt : q' < q
  · -- `q' < q`: `2^q` is an even multiple of `2^q'`
    have hpow : 2 ^ q = (2 * 2 ^ (q - q' - 1)) * 2 ^ q' := by
      conv => lhs; rw [show q = (q - q' - 1) + 1 + q' by omega]
      rw [Nat.pow_add, Nat.pow_succ, Nat.mul_comm (2 ^ (q - q' - 1)) 2]
    unfold flipBit
    cases hb : bitAt idx q with
    | true =>
      simp only [↓reduceIte]
      have ⟨hge, _⟩ := bitAt_sub_pow2_true hb
      have heq : (idx - 2 ^ q) + (2 * 2 ^ (q - q' - 1)) * 2 ^ q' = idx := by
        rw [← hpow]; exact Nat.sub_add_cancel hge
      have hdiv : ((idx - 2 ^ q) + (2 * 2 ^ (q - q' - 1)) * 2 ^ q') / 2 ^ q' =
                  (idx - 2 ^ q) / 2 ^ q' + 2 * 2 ^ (q - q' - 1) :=
        Nat.add_mul_div_right _ _ (Nat.two_pow_pos q')
      rw [heq] at hdiv
      unfold bitAt
      have hmod : (idx / 2 ^ q') % 2 = ((idx - 2 ^ q) / 2 ^ q') % 2 := by omega
      rw [hmod]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hdiv : (idx + (2 * 2 ^ (q - q' - 1)) * 2 ^ q') / 2 ^ q' =
                  idx / 2 ^ q' + 2 * 2 ^ (q - q' - 1) :=
        Nat.add_mul_div_right _ _ (Nat.two_pow_pos q')
      rw [← hpow] at hdiv
      unfold bitAt
      have hmod : ((idx + 2 ^ q) / 2 ^ q') % 2 = (idx / 2 ^ q') % 2 := by omega
      rw [hmod]
  · -- `q < q'`: `flipBit idx q` stays inside the same `2^(q+1)` block
    have hgt : q + 1 ≤ q' := by omega
    have hblk : flipBit idx q / 2 ^ (q + 1) = idx / 2 ^ (q + 1) := by
      rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
      unfold flipBit
      cases hb : bitAt idx q with
      | true =>
        simp only [↓reduceIte]
        have ⟨hge, _⟩ := bitAt_sub_pow2_true hb
        have heq : (idx - 2 ^ q) + 2 ^ q = idx := Nat.sub_add_cancel hge
        have hdiv : ((idx - 2 ^ q) + 2 ^ q) / 2 ^ q = (idx - 2 ^ q) / 2 ^ q + 1 :=
          Nat.add_div_right _ (Nat.two_pow_pos q)
        rw [heq] at hdiv
        unfold bitAt at hb
        simp only [decide_eq_true_eq] at hb
        omega
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [Nat.add_div_right _ (Nat.two_pow_pos q)]
        unfold bitAt at hb
        simp only [decide_eq_false_iff_not] at hb
        omega
    have hdiv_q' : flipBit idx q / 2 ^ q' = idx / 2 ^ q' := by
      have hp : 2 ^ q' = 2 ^ (q + 1) * 2 ^ (q' - (q + 1)) := by
        rw [← Nat.pow_add, Nat.add_sub_cancel' hgt]
      rw [hp, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hblk]
    unfold bitAt
    rw [hdiv_q']

/-- Typed `Fin (2^n)` wrapper for `flipBit`. -/
def flipBitFin {n : Nat} (i : Fin (2 ^ n)) (q : Fin n) : Fin (2 ^ n) :=
  ⟨flipBit i.val q.val, flipBit_lt i.isLt q.isLt⟩

theorem flipBitFin_flipBitFin {n : Nat} (i : Fin (2 ^ n)) (q : Fin n) :
    flipBitFin (flipBitFin i q) q = i := by
  apply Fin.ext
  exact flipBit_flipBit i.val q.val

/-! ## Exact Unitary Quantum Gates, Adjoints, & Circuits -/

/-- Exact universal Clifford+T+Toffoli unitary gates over `n` qubits:
    `H`, `X`, `Z`, `S`, `Sdg` (`S† = S³`), `T` (`π/8` phase `ω₈`), `Tdg` (`T† = T⁷`),
    `CNOT`, `CZ`, `Toffoli`.
    `Toffoli` enforces all three qubit indices distinct (`c1 ≠ tgt`, `c2 ≠ tgt`, `c1 ≠ c2`). -/
inductive QGate (n : Nat) where
  | H       (q : Fin n)
  | X       (q : Fin n)
  | Z       (q : Fin n)
  | S       (q : Fin n)
  | Sdg     (q : Fin n)
  | T       (q : Fin n)
  | Tdg     (q : Fin n)
  | CNOT    (ctrl tgt : Fin n) (hne : ctrl ≠ tgt)
  | CZ      (ctrl tgt : Fin n) (hne : ctrl ≠ tgt)
  | Toffoli (c1 c2 tgt : Fin n) (h1 : c1 ≠ tgt) (h2 : c2 ≠ tgt) (h12 : c1 ≠ c2)

/-- Exact Hermitian adjoint `g†` of a unitary gate (`S† = Sdg`, `T† = Tdg`, all others self-adjoint). -/
def adjointGate {n : Nat} : QGate n → QGate n
  | .H q                      => .H q
  | .X q                      => .X q
  | .Z q                      => .Z q
  | .S q                      => .Sdg q
  | .Sdg q                    => .S q
  | .T q                      => .Tdg q
  | .Tdg q                    => .T q
  | .CNOT ctrl tgt hne        => .CNOT ctrl tgt hne
  | .CZ ctrl tgt hne          => .CZ ctrl tgt hne
  | .Toffoli c1 c2 tgt h1 h2 h12 => .Toffoli c1 c2 tgt h1 h2 h12

@[simp]
theorem adjointGate_involutive {n : Nat} (g : QGate n) :
    adjointGate (adjointGate g) = g := by
  cases g <;> rfl

/-- Quantum circuit as an ordered list of exact unitary gates. -/
abbrev Circuit (n : Nat) := List (QGate n)

/-- Adjoint (reverse-and-conjugate-transpose) of a quantum circuit. -/
def adjointCircuit {n : Nat} (circ : Circuit n) : Circuit n :=
  (circ.map adjointGate).reverse

/-- Apply one exact unitary gate to an `n`-qubit state vector `ψ`. -/
def applyGate {n : Nat} (g : QGate n) (ψ : QState n) : QState n :=
  match g with
  | .H q => fun i =>
    let partner := flipBitFin i q
    if bitAt i.val q.val then
      qmul qinvSqrt2 (qsub (ψ partner) (ψ i))
    else
      qmul qinvSqrt2 (qadd (ψ i) (ψ partner))
  | .X q => fun i =>
    ψ (flipBitFin i q)
  | .Z q => fun i =>
    if bitAt i.val q.val then qneg (ψ i) else ψ i
  | .S q => fun i =>
    if bitAt i.val q.val then qmul qi (ψ i) else ψ i
  | .Sdg q => fun i =>
    if bitAt i.val q.val then qmul (qneg qi) (ψ i) else ψ i
  | .T q => fun i =>
    if bitAt i.val q.val then qmul qomega8 (ψ i) else ψ i
  | .Tdg q => fun i =>
    if bitAt i.val q.val then qmul qomega8Conj (ψ i) else ψ i
  | .CNOT ctrl tgt _ => fun i =>
    if bitAt i.val ctrl.val then ψ (flipBitFin i tgt) else ψ i
  | .CZ ctrl tgt _ => fun i =>
    if bitAt i.val ctrl.val && bitAt i.val tgt.val then qneg (ψ i) else ψ i
  | .Toffoli c1 c2 tgt _ _ _ => fun i =>
    if bitAt i.val c1.val && bitAt i.val c2.val then ψ (flipBitFin i tgt) else ψ i

/-- Compose a quantum circuit left-to-right on an initial state `ψ`. -/
def applyCircuit {n : Nat} (circ : Circuit n) (ψ : QState n) : QState n :=
  circ.foldl (fun st g => applyGate g st) ψ

theorem applyCircuit_append {n : Nat} (c1 c2 : Circuit n) (ψ : QState n) :
    applyCircuit (c1 ++ c2) ψ = applyCircuit c2 (applyCircuit c1 ψ) := by
  unfold applyCircuit
  exact List.foldl_append

theorem applyGate_congr {n : Nat} (g : QGate n) {ψ φ : QState n} (h : QState.eqv ψ φ) :
    QState.eqv (applyGate g ψ) (applyGate g φ) := by
  cases g with
  | H q =>
    intro i; unfold applyGate; dsimp only
    split
    · exact qmul_congr (DyadicCyc.eqv_refl _) (qsub_congr (h _) (h _))
    · exact qmul_congr (DyadicCyc.eqv_refl _) (qadd_congr (h _) (h _))
  | X q =>
    intro i; exact h _
  | Z q =>
    intro i; unfold applyGate; dsimp only
    split
    · exact qneg_congr (h _)
    · exact h _
  | S q =>
    intro i; unfold applyGate; dsimp only
    split
    · exact qmul_congr (DyadicCyc.eqv_refl _) (h _)
    · exact h _
  | Sdg q =>
    intro i; unfold applyGate; dsimp only
    split
    · exact qmul_congr (DyadicCyc.eqv_refl _) (h _)
    · exact h _
  | T q =>
    intro i; unfold applyGate; dsimp only
    split
    · exact qmul_congr (DyadicCyc.eqv_refl _) (h _)
    · exact h _
  | Tdg q =>
    intro i; unfold applyGate; dsimp only
    split
    · exact qmul_congr (DyadicCyc.eqv_refl _) (h _)
    · exact h _
  | CNOT ctrl tgt _ =>
    intro i; unfold applyGate; dsimp only
    split
    · exact h _
    · exact h _
  | CZ ctrl tgt _ =>
    intro i; unfold applyGate; dsimp only
    split
    · exact qneg_congr (h _)
    · exact h _
  | Toffoli c1 c2 tgt _ _ _ =>
    intro i; unfold applyGate; dsimp only
    split
    · exact h _
    · exact h _

theorem applyCircuit_congr {n : Nat} (circ : Circuit n) :
    ∀ {ψ φ : QState n}, QState.eqv ψ φ → QState.eqv (applyCircuit circ ψ) (applyCircuit circ φ) := by
  induction circ with
  | nil => intro _ _ h; exact h
  | cons g rest ih =>
    intro ψ φ h
    exact ih (applyGate_congr g h)

/-! ## Gate Unitarity & Adjoint Theorems (`S† = S³`, `U† U = I`, `U U† = I`) -/

/-- Exact identity `S† = S³`: `applyGate (.Sdg q)` equals three applications of `S`. -/
theorem phaseSdg_eq_S3 {n : Nat} (q : Fin n) (ψ : QState n) :
    QState.eqv (applyGate (.Sdg q) ψ) (applyCircuit [.S q, .S q, .S q] ψ) := by
  intro i
  unfold applyCircuit applyGate
  dsimp only [List.foldl]
  split
  · exact DyadicCyc.eqv_symm (qmul_qi_three _)
  · exact DyadicCyc.eqv_refl _

/-- Hadamard exact unitarity (`H * H = I`). -/
theorem hadamard_unitary {n : Nat} (q : Fin n) (ψ : QState n) :
    QState.eqv (applyGate (.H q) (applyGate (.H q) ψ)) ψ := by
  intro i
  unfold applyGate
  dsimp only
  have hflip := flipBitFin_flipBitFin i q
  have hbit := bitAt_flipBit_self i.val q.val
  cases hb : bitAt i.val q.val with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hbit' : bitAt (flipBitFin i q).val q.val = true := by
      change bitAt (flipBit i.val q.val) q.val = true
      rw [hbit, hb]; rfl
    simp only [hbit', ↓reduceIte, hflip]
    exact hadamard_pair_involutive_fst (ψ i) (ψ (flipBitFin i q))
  | true =>
    simp only [↓reduceIte]
    have hbit' : bitAt (flipBitFin i q).val q.val = false := by
      change bitAt (flipBit i.val q.val) q.val = false
      rw [hbit, hb]; rfl
    simp only [hbit', Bool.false_eq_true, ↓reduceIte, hflip]
    exact hadamard_pair_involutive_snd (ψ (flipBitFin i q)) (ψ i)

/-- Pauli-X exact unitarity (`X * X = I`). -/
theorem pauliX_unitary {n : Nat} (q : Fin n) (ψ : QState n) :
    QState.eqv (applyGate (.X q) (applyGate (.X q) ψ)) ψ := by
  intro i
  unfold applyGate
  dsimp only
  rw [flipBitFin_flipBitFin]
  exact DyadicCyc.eqv_refl _

/-- Pauli-Z exact unitarity (`Z * Z = I`). -/
theorem pauliZ_unitary {n : Nat} (q : Fin n) (ψ : QState n) :
    QState.eqv (applyGate (.Z q) (applyGate (.Z q) ψ)) ψ := by
  intro i
  unfold applyGate
  dsimp only
  split
  · exact qneg_neg _
  · exact DyadicCyc.eqv_refl _

/-- Phase gate `S² = Z` and exact unitarity `S⁴ = I`. -/
theorem phaseS_sq_eq_Z {n : Nat} (q : Fin n) (ψ : QState n) :
    QState.eqv (applyGate (.S q) (applyGate (.S q) ψ)) (applyGate (.Z q) ψ) := by
  intro i
  unfold applyGate
  dsimp only
  split
  · exact qmul_qi_two _
  · exact DyadicCyc.eqv_refl _

theorem phaseS_unitary {n : Nat} (q : Fin n) (ψ : QState n) :
    QState.eqv (applyCircuit [.S q, .S q, .S q, .S q] ψ) ψ := by
  intro i
  unfold applyCircuit applyGate
  dsimp only [List.foldl]
  split
  · exact qmul_qi_four _
  · exact DyadicCyc.eqv_refl _

/-- Exact Clifford+T phase-gate hierarchy: `T² = S`, `T⁴ = Z`, `T⁸ = I`, and `T† = T⁷`. -/
theorem phaseT_sq_eq_S {n : Nat} (q : Fin n) (ψ : QState n) :
    QState.eqv (applyGate (.T q) (applyGate (.T q) ψ)) (applyGate (.S q) ψ) := by
  intro i; unfold applyGate; dsimp only
  split
  · exact qmul_omega8_two _
  · exact DyadicCyc.eqv_refl _

theorem phaseT_four_eq_Z {n : Nat} (q : Fin n) (ψ : QState n) :
    QState.eqv (applyCircuit [.T q, .T q, .T q, .T q] ψ) (applyGate (.Z q) ψ) := by
  have h1 := phaseT_sq_eq_S q ψ
  have h2 := phaseT_sq_eq_S q (applyGate (.T q) (applyGate (.T q) ψ))
  have h3 := QState.eqv_trans h2 (applyGate_congr (.S q) h1)
  exact QState.eqv_trans h3 (phaseS_sq_eq_Z q ψ)

theorem phaseT_eight_eq_I {n : Nat} (q : Fin n) (ψ : QState n) :
    QState.eqv (applyCircuit [.T q, .T q, .T q, .T q, .T q, .T q, .T q, .T q] ψ) ψ := by
  have hsplit : ([.T q, .T q, .T q, .T q, .T q, .T q, .T q, .T q] : Circuit n) =
      [.T q, .T q, .T q, .T q] ++ [.T q, .T q, .T q, .T q] := rfl
  rw [hsplit, applyCircuit_append]
  exact QState.eqv_trans
    (phaseT_four_eq_Z q _)
    (QState.eqv_trans (applyGate_congr (.Z q) (phaseT_four_eq_Z q ψ)) (pauliZ_unitary q ψ))

theorem phaseTdg_eq_T7 {n : Nat} (q : Fin n) (ψ : QState n) :
    QState.eqv (applyGate (.Tdg q) ψ)
               (applyCircuit [.T q, .T q, .T q, .T q, .T q, .T q, .T q] ψ) := by
  have h8 := phaseT_eight_eq_I q ψ
  have hstep : QState.eqv
      (applyGate (.Tdg q) (applyGate (.T q) (applyCircuit [.T q, .T q, .T q, .T q, .T q, .T q, .T q] ψ)))
      (applyGate (.Tdg q) ψ) := by
    have hcomm : applyGate (.T q) (applyCircuit [.T q, .T q, .T q, .T q, .T q, .T q, .T q] ψ) =
        applyCircuit [.T q, .T q, .T q, .T q, .T q, .T q, .T q, .T q] ψ := rfl
    rw [hcomm]
    exact applyGate_congr (.Tdg q) h8
  have hcancel : QState.eqv
      (applyGate (.Tdg q) (applyGate (.T q) (applyCircuit [.T q, .T q, .T q, .T q, .T q, .T q, .T q] ψ)))
      (applyCircuit [.T q, .T q, .T q, .T q, .T q, .T q, .T q] ψ) := by
    intro i; unfold applyGate; dsimp only
    split
    · exact qmul_omega8Conj_omega8 _
    · exact DyadicCyc.eqv_refl _
  exact QState.eqv_trans (QState.eqv_symm hstep) hcancel

/-- CNOT exact unitarity (`CNOT * CNOT = I`). -/
theorem cnot_unitary {n : Nat} (ctrl tgt : Fin n) (hne : ctrl ≠ tgt) (ψ : QState n) :
    QState.eqv (applyGate (.CNOT ctrl tgt hne) (applyGate (.CNOT ctrl tgt hne) ψ)) ψ := by
  intro i
  unfold applyGate
  dsimp only
  have hval_ne : ctrl.val ≠ tgt.val := fun h => hne (Fin.ext h)
  cases hc : bitAt i.val ctrl.val with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact DyadicCyc.eqv_refl _
  | true =>
    simp only [↓reduceIte]
    have hc' : bitAt (flipBitFin i tgt).val ctrl.val = true := by
      change bitAt (flipBit i.val tgt.val) ctrl.val = true
      rw [bitAt_flipBit_other hval_ne, hc]
    simp only [hc', ↓reduceIte, flipBitFin_flipBitFin]
    exact DyadicCyc.eqv_refl _

/-- CZ exact unitarity (`CZ * CZ = I`). -/
theorem cz_unitary {n : Nat} (ctrl tgt : Fin n) (hne : ctrl ≠ tgt) (ψ : QState n) :
    QState.eqv (applyGate (.CZ ctrl tgt hne) (applyGate (.CZ ctrl tgt hne) ψ)) ψ := by
  intro i
  unfold applyGate
  dsimp only
  split
  · exact qneg_neg _
  · exact DyadicCyc.eqv_refl _

/-- Toffoli (CCNOT) exact unitarity (`Toffoli * Toffoli = I`). -/
theorem toffoli_unitary {n : Nat} (c1 c2 tgt : Fin n)
    (h1 : c1 ≠ tgt) (h2 : c2 ≠ tgt) (h12 : c1 ≠ c2) (ψ : QState n) :
    QState.eqv (applyGate (.Toffoli c1 c2 tgt h1 h2 h12)
                          (applyGate (.Toffoli c1 c2 tgt h1 h2 h12) ψ)) ψ := by
  intro i
  unfold applyGate
  dsimp only
  have h1' : c1.val ≠ tgt.val := fun h => h1 (Fin.ext h)
  have h2' : c2.val ≠ tgt.val := fun h => h2 (Fin.ext h)
  cases hc : (bitAt i.val c1.val && bitAt i.val c2.val) with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact DyadicCyc.eqv_refl _
  | true =>
    simp only [↓reduceIte]
    have hc' : (bitAt (flipBitFin i tgt).val c1.val && bitAt (flipBitFin i tgt).val c2.val) = true := by
      change (bitAt (flipBit i.val tgt.val) c1.val && bitAt (flipBit i.val tgt.val) c2.val) = true
      rw [bitAt_flipBit_other h1', bitAt_flipBit_other h2', hc]
    simp only [hc', ↓reduceIte, flipBitFin_flipBitFin]
    exact DyadicCyc.eqv_refl _

/-- **Universal Left-Adjoint Unitarity (`g† · g = I`) for ALL gates `g : QGate n`:** -/
theorem applyGate_adjoint_left {n : Nat} (g : QGate n) (ψ : QState n) :
    QState.eqv (applyGate (adjointGate g) (applyGate g ψ)) ψ := by
  cases g with
  | H q => exact hadamard_unitary q ψ
  | X q => exact pauliX_unitary q ψ
  | Z q => exact pauliZ_unitary q ψ
  | S q =>
    intro i; unfold adjointGate applyGate; dsimp only
    split
    · exact qmul_neg_qi_qi _
    · exact DyadicCyc.eqv_refl _
  | Sdg q =>
    intro i; unfold adjointGate applyGate; dsimp only
    split
    · exact qmul_qi_neg_qi _
    · exact DyadicCyc.eqv_refl _
  | T q =>
    intro i; unfold adjointGate applyGate; dsimp only
    split
    · exact qmul_omega8Conj_omega8 _
    · exact DyadicCyc.eqv_refl _
  | Tdg q =>
    intro i; unfold adjointGate applyGate; dsimp only
    split
    · exact qmul_omega8_omega8Conj _
    · exact DyadicCyc.eqv_refl _
  | CNOT ctrl tgt hne => exact cnot_unitary ctrl tgt hne ψ
  | CZ ctrl tgt hne => exact cz_unitary ctrl tgt hne ψ
  | Toffoli c1 c2 tgt h1 h2 h12 => exact toffoli_unitary c1 c2 tgt h1 h2 h12 ψ

/-- **Universal Right-Adjoint Unitarity (`g · g† = I`) for ALL gates `g : QGate n`:** -/
theorem applyGate_adjoint_right {n : Nat} (g : QGate n) (ψ : QState n) :
    QState.eqv (applyGate g (applyGate (adjointGate g) ψ)) ψ := by
  have h := applyGate_adjoint_left (adjointGate g) ψ
  rwa [adjointGate_involutive] at h

/-- Multi-gate circuit left-adjoint unitarity (`C† · C = I`). -/
theorem applyCircuit_adjoint_left {n : Nat} (circ : Circuit n) :
    ∀ ψ : QState n, QState.eqv (applyCircuit (adjointCircuit circ) (applyCircuit circ ψ)) ψ := by
  induction circ with
  | nil => intro ψ; exact QState.eqv_refl ψ
  | cons g rest ih =>
    intro ψ
    have hadj : adjointCircuit (g :: rest) = adjointCircuit rest ++ [adjointGate g] := by
      simp [adjointCircuit]
    rw [hadj, applyCircuit_append]
    change QState.eqv (applyGate (adjointGate g) (applyCircuit (adjointCircuit rest) (applyCircuit rest (applyGate g ψ)))) ψ
    exact QState.eqv_trans (applyGate_congr (adjointGate g) (ih (applyGate g ψ)))
      (applyGate_adjoint_left g ψ)

/-! ## Exact Cyclotomic Inner Product `⟨ψ, φ⟩`, Adjointness & Norm Preservation -/

/-- Sum a list of exact `DyadicCyc` values. -/
def sumList : List DyadicCyc → DyadicCyc
  | []      => qzero
  | x :: xs => qadd x (sumList xs)

/-- Sum `f 0 + f 1 + ... + f (m - 1)` in `DyadicCyc`. -/
def sumRange (m : Nat) (f : Nat → DyadicCyc) : DyadicCyc :=
  sumList ((List.range m).map f)

/-- Exact cyclotomic inner product `⟨ψ, φ⟩ = ∑_{k < 2^n} conj(ψ_k) · φ_k` in `ℤ[1/2, √2, i]`. -/
def innerProd {n : Nat} (ψ φ : QState n) : DyadicCyc :=
  sumRange (2 ^ n) (fun i => if h : i < 2 ^ n then qmul (qconj (ψ ⟨i, h⟩)) (φ ⟨i, h⟩) else qzero)

/-- Exact total probability norm `∑_{k < 2^n} |ψ_k|²` of an `n`-qubit quantum state. -/
def stateNormSq {n : Nat} (ψ : QState n) : DyadicCyc :=
  sumRange (2 ^ n) (fun i => if h : i < 2 ^ n then qnormSq (ψ ⟨i, h⟩) else qzero)

private theorem sumList_append (xs ys : List DyadicCyc) :
    (sumList (xs ++ ys)).eqv (qadd (sumList xs) (sumList ys)) := by
  induction xs with
  | nil =>
    simp only [List.nil_append, sumList]
    exact DyadicCyc.eqv_symm (qadd_zero_left _)
  | cons x rest ih =>
    simp only [List.cons_append, sumList]
    exact DyadicCyc.eqv_trans (qadd_congr (DyadicCyc.eqv_refl x) ih)
      (DyadicCyc.eqv_symm (qadd_assoc x (sumList rest) (sumList ys)))

private theorem sumList_map_congr {α : Type} (xs : List α) (f g : α → DyadicCyc)
    (h : ∀ x ∈ xs, (f x).eqv (g x)) :
    (sumList (xs.map f)).eqv (sumList (xs.map g)) := by
  induction xs with
  | nil => exact DyadicCyc.eqv_refl _
  | cons x rest ih =>
    simp only [List.map_cons, sumList]
    exact qadd_congr (h x (by simp)) (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

private theorem sumList_map_qadd {α : Type} (xs : List α) (f g : α → DyadicCyc) :
    (qadd (sumList (xs.map f)) (sumList (xs.map g))).eqv
    (sumList (xs.map (fun x => qadd (f x) (g x)))) := by
  induction xs with
  | nil =>
    simp only [List.map_nil, sumList]
    exact qadd_zero_left qzero
  | cons x rest ih =>
    simp only [List.map_cons, sumList]
    -- (f x + Sf) + (g x + Sg) = (f x + g x) + (Sf + Sg)
    have hrearr : ∀ a b c d : DyadicCyc,
        (qadd (qadd a b) (qadd c d)).eqv (qadd (qadd a c) (qadd b d)) := by
      intro a b c d
      apply DyadicCyc.eqv_trans (qadd_assoc a b (qadd c d))
      apply DyadicCyc.eqv_trans _ (DyadicCyc.eqv_symm (qadd_assoc a c (qadd b d)))
      apply qadd_congr (DyadicCyc.eqv_refl a)
      apply DyadicCyc.eqv_trans (DyadicCyc.eqv_symm (qadd_assoc b c d))
      apply DyadicCyc.eqv_trans (qadd_congr (qadd_comm b c) (DyadicCyc.eqv_refl d))
      exact qadd_assoc c b d
    exact DyadicCyc.eqv_trans (hrearr _ _ _ _) (qadd_congr (DyadicCyc.eqv_refl _) ih)

private theorem list_range_add (a b : Nat) :
    List.range (a + b) = List.range a ++ (List.range b).map (fun k => a + k) := by
  induction b with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, List.range_succ, List.range_succ, List.map_append, List.map_singleton,
      ← List.append_assoc, ih]

private theorem bitAt_block_lo (m q k : Nat) (hk : k < 2 ^ q) :
    bitAt (m * 2 ^ (q + 1) + k) q = false := by
  unfold bitAt
  simp only [decide_eq_false_iff_not]
  have h1 : m * 2 ^ (q + 1) = (m * 2) * 2 ^ q := by
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ q) 2, Nat.mul_assoc]
  rw [h1, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos q)]
  have hdiv : k / 2 ^ q = 0 := Nat.div_eq_of_lt hk
  omega

private theorem bitAt_block_hi (m q k : Nat) (hk : k < 2 ^ q) :
    bitAt (m * 2 ^ (q + 1) + 2 ^ q + k) q = true := by
  unfold bitAt
  simp only [decide_eq_true_eq]
  have h1 : m * 2 ^ (q + 1) + 2 ^ q = (m * 2 + 1) * 2 ^ q := by
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ q) 2, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
  rw [h1, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos q)]
  have hdiv : k / 2 ^ q = 0 := Nat.div_eq_of_lt hk
  omega

private theorem filter_map_all_true {α β : Type} (xs : List α) (g : α → β) (p : β → Bool)
    (h : ∀ x ∈ xs, p (g x) = true) :
    (xs.map g).filter p = xs.map g := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.map_cons, List.filter_cons, h x (by simp), ↓reduceIte]
    rw [ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

private theorem filter_map_all_false {α β : Type} (xs : List α) (g : α → β) (p : β → Bool)
    (h : ∀ x ∈ xs, p (g x) = false) :
    (xs.map g).filter p = [] := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.map_cons, List.filter_cons, h x (by simp), Bool.false_eq_true, ↓reduceIte]
    exact ih (fun y hy => h y (List.mem_cons_of_mem x hy))

/-- Exact qubit-pair decomposition of `sumRange (m * 2^(q+1)) f`:
    sums all basis indices paired as `(i, i + 2^q)` over `bitAt i q = false`. -/
private theorem sumRange_pair_blocks (q : Nat) (f : Nat → DyadicCyc) :
    ∀ m : Nat,
      (sumRange (m * 2 ^ (q + 1)) f).eqv
      (sumList (((List.range (m * 2 ^ (q + 1))).filter (fun i => !bitAt i q)).map
        (fun i => qadd (f i) (f (i + 2 ^ q)))))
  | 0 => by
    simp [sumRange, sumList, DyadicCyc.eqv_refl]
  | m + 1 => by
    have ih := sumRange_pair_blocks q f m
    let B := 2 ^ (q + 1)
    have hB : B = 2 ^ q + 2 ^ q := by
      dsimp [B]; rw [Nat.pow_succ]; omega
    have hsplit : (m + 1) * B = m * B + 2 ^ q + 2 ^ q := by
      rw [Nat.succ_mul, hB, Nat.add_assoc]
    have hrange : List.range ((m + 1) * B) =
        List.range (m * B) ++
        (List.range (2 ^ q)).map (fun k => m * B + k) ++
        (List.range (2 ^ q)).map (fun k => m * B + 2 ^ q + k) := by
      rw [hsplit, list_range_add, list_range_add]
    have hfilt_lo :
        ((List.range (2 ^ q)).map (fun k => m * B + k)).filter (fun i => !bitAt i q) =
        (List.range (2 ^ q)).map (fun k => m * B + k) := by
      apply filter_map_all_true
      intro k hk
      rw [List.mem_range] at hk
      rw [bitAt_block_lo m q k hk]
      rfl
    have hfilt_hi :
        ((List.range (2 ^ q)).map (fun k => m * B + 2 ^ q + k)).filter (fun i => !bitAt i q) =
        [] := by
      apply filter_map_all_false
      intro k hk
      rw [List.mem_range] at hk
      rw [bitAt_block_hi m q k hk]
      rfl
    unfold sumRange at ih ⊢
    change (sumList ((List.range ((m + 1) * B)).map f)).eqv
      (sumList (((List.range ((m + 1) * B)).filter (fun i => !bitAt i q)).map
        (fun i => qadd (f i) (f (i + 2 ^ q)))))
    rw [hrange]
    simp only [List.map_append, List.filter_append, hfilt_lo, hfilt_hi, List.append_nil]
    have hlhs1 := sumList_append
      (((List.range (m * B)).map f) ++ (((List.range (2 ^ q)).map (fun k => m * B + k)).map f))
      (((List.range (2 ^ q)).map (fun k => m * B + 2 ^ q + k)).map f)
    have hlhs2 := sumList_append
      ((List.range (m * B)).map f)
      (((List.range (2 ^ q)).map (fun k => m * B + k)).map f)
    have hlhs3 := DyadicCyc.eqv_trans hlhs1
      (qadd_congr hlhs2 (DyadicCyc.eqv_refl _))
    have hlhs4 := DyadicCyc.eqv_trans hlhs3 (qadd_assoc _ _ _)
    have hpair_blk :
        (qadd
          (sumList (((List.range (2 ^ q)).map (fun k => m * B + k)).map f))
          (sumList (((List.range (2 ^ q)).map (fun k => m * B + 2 ^ q + k)).map f))).eqv
        (sumList (((List.range (2 ^ q)).map (fun k => m * B + k)).map
          (fun i => qadd (f i) (f (i + 2 ^ q))))) := by
      rw [List.map_map, List.map_map, List.map_map]
      dsimp only [Function.comp_def]
      have hcomm : (fun k => f (m * B + 2 ^ q + k)) = (fun k => f (m * B + k + 2 ^ q)) := by
        funext k
        have : m * B + 2 ^ q + k = m * B + k + 2 ^ q := by omega
        rw [this]
      rw [hcomm]
      exact sumList_map_qadd (List.range (2 ^ q)) (fun k => f (m * B + k)) (fun k => f (m * B + k + 2 ^ q))
    have hrhs := sumList_append
      (((List.range (m * B)).filter (fun i => !bitAt i q)).map (fun i => qadd (f i) (f (i + 2 ^ q))))
      (((List.range (2 ^ q)).map (fun k => m * B + k)).map (fun i => qadd (f i) (f (i + 2 ^ q))))
    exact DyadicCyc.eqv_trans hlhs4
      (DyadicCyc.eqv_trans (qadd_congr ih hpair_blk) (DyadicCyc.eqv_symm hrhs))

private theorem sumRange_pair_qubit {n : Nat} (q : Fin n) (f : Nat → DyadicCyc) :
    (sumRange (2 ^ n) f).eqv
    (sumList (((List.range (2 ^ n)).filter (fun i => !bitAt i q.val)).map
      (fun i => qadd (f i) (f (i + 2 ^ q.val))))) := by
  have hpow : 2 ^ n = 2 ^ (n - (q.val + 1)) * 2 ^ (q.val + 1) := by
    rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
  rw [hpow]
  exact sumRange_pair_blocks q.val f (2 ^ (n - (q.val + 1)))

private theorem stateNormSq_eqv_of_pair {n : Nat} (q : Fin n) (ψ φ : QState n)
    (hpair : ∀ (i : Fin (2 ^ n)), bitAt i.val q.val = false →
      (qadd (qnormSq (ψ i)) (qnormSq (ψ (flipBitFin i q)))).eqv
      (qadd (qnormSq (φ i)) (qnormSq (φ (flipBitFin i q))))) :
    (stateNormSq ψ).eqv (stateNormSq φ) := by
  unfold stateNormSq
  apply DyadicCyc.eqv_trans (sumRange_pair_qubit q _)
  apply DyadicCyc.eqv_trans _ (DyadicCyc.eqv_symm (sumRange_pair_qubit q _))
  apply sumList_map_congr
  intro i hi
  rw [List.mem_filter, List.mem_range] at hi
  rcases hi with ⟨hlt, hbit⟩
  have hbf : bitAt i q.val = false := by
    cases hb : bitAt i q.val <;> simp [hb] at hbit; rfl
  have hlt2 : i + 2 ^ q.val < 2 ^ n := by
    have hf := flipBit_lt hlt q.isLt
    unfold flipBit at hf
    simpa [hbf] using hf
  simp only [hlt, hlt2, ↓reduceDIte]
  have hfin_eq : flipBitFin ⟨i, hlt⟩ q = ⟨i + 2 ^ q.val, hlt2⟩ := by
    apply Fin.ext
    unfold flipBitFin flipBit
    simp [hbf]
  have hp := hpair ⟨i, hlt⟩ hbf
  rw [hfin_eq] at hp
  exact hp

/-- Exact probability norm preservation for every single unitary gate `g : QGate n`. -/
theorem norm_preserved_gate {n : Nat} (g : QGate n) (ψ : QState n) :
    (stateNormSq (applyGate g ψ)).eqv (stateNormSq ψ) := by
  cases g with
  | H q =>
    apply stateNormSq_eqv_of_pair q
    intro i hbf
    unfold applyGate
    dsimp only
    have hbt : bitAt (flipBitFin i q).val q.val = true := by
      change bitAt (flipBit i.val q.val) q.val = true
      rw [bitAt_flipBit_self, hbf]; rfl
    simp only [hbf, hbt, Bool.false_eq_true, ↓reduceIte, flipBitFin_flipBitFin]
    exact hadamard_pair_normSq (ψ i) (ψ (flipBitFin i q))
  | X q =>
    apply stateNormSq_eqv_of_pair q
    intro i _
    unfold applyGate
    dsimp only
    rw [flipBitFin_flipBitFin]
    exact qadd_comm _ _
  | Z q =>
    unfold stateNormSq sumRange
    apply sumList_map_congr
    intro i _
    split
    · unfold applyGate; dsimp only
      split
      · exact qnormSq_neg _
      · exact DyadicCyc.eqv_refl _
    · exact DyadicCyc.eqv_refl _
  | S q =>
    unfold stateNormSq sumRange
    apply sumList_map_congr
    intro i _
    split
    · unfold applyGate; dsimp only
      split
      · exact qnormSq_mul_qi _
      · exact DyadicCyc.eqv_refl _
    · exact DyadicCyc.eqv_refl _
  | Sdg q =>
    unfold stateNormSq sumRange
    apply sumList_map_congr
    intro i _
    split
    · unfold applyGate; dsimp only
      split
      · exact qnormSq_mul_neg_qi _
      · exact DyadicCyc.eqv_refl _
    · exact DyadicCyc.eqv_refl _
  | T q =>
    unfold stateNormSq sumRange
    apply sumList_map_congr
    intro i _
    split
    · unfold applyGate; dsimp only
      split
      · exact qnormSq_mul_omega8 _
      · exact DyadicCyc.eqv_refl _
    · exact DyadicCyc.eqv_refl _
  | Tdg q =>
    unfold stateNormSq sumRange
    apply sumList_map_congr
    intro i _
    split
    · unfold applyGate; dsimp only
      split
      · exact qnormSq_mul_omega8Conj _
      · exact DyadicCyc.eqv_refl _
    · exact DyadicCyc.eqv_refl _
  | CNOT ctrl tgt hne =>
    apply stateNormSq_eqv_of_pair tgt
    intro i _
    unfold applyGate
    dsimp only
    have hval_ne : ctrl.val ≠ tgt.val := fun h => hne (Fin.ext h)
    have hctrl : bitAt (flipBitFin i tgt).val ctrl.val = bitAt i.val ctrl.val :=
      bitAt_flipBit_other hval_ne
    rw [hctrl, flipBitFin_flipBitFin]
    split
    · exact qadd_comm _ _
    · exact DyadicCyc.eqv_refl _
  | CZ ctrl tgt _ =>
    unfold stateNormSq sumRange
    apply sumList_map_congr
    intro i _
    split
    · unfold applyGate; dsimp only
      split
      · exact qnormSq_neg _
      · exact DyadicCyc.eqv_refl _
    · exact DyadicCyc.eqv_refl _
  | Toffoli c1 c2 tgt h1 h2 _ =>
    apply stateNormSq_eqv_of_pair tgt
    intro i _
    unfold applyGate
    dsimp only
    have h1' : c1.val ≠ tgt.val := fun h => h1 (Fin.ext h)
    have h2' : c2.val ≠ tgt.val := fun h => h2 (Fin.ext h)
    have hc1 : bitAt (flipBitFin i tgt).val c1.val = bitAt i.val c1.val :=
      bitAt_flipBit_other h1'
    have hc2 : bitAt (flipBitFin i tgt).val c2.val = bitAt i.val c2.val :=
      bitAt_flipBit_other h2'
    rw [hc1, hc2, flipBitFin_flipBitFin]
    split
    · exact qadd_comm _ _
    · exact DyadicCyc.eqv_refl _

/-- Exact congruence of `innerProd` under `QState.eqv`. -/
theorem innerProd_congr {n : Nat} {ψ₁ ψ₂ φ₁ φ₂ : QState n}
    (hψ : QState.eqv ψ₁ ψ₂) (hφ : QState.eqv φ₁ φ₂) :
    (innerProd ψ₁ φ₁).eqv (innerProd ψ₂ φ₂) := by
  unfold innerProd sumRange
  apply sumList_map_congr
  intro i _
  split
  · exact qmul_congr (qconj_congr (hψ _)) (hφ _)
  · exact DyadicCyc.eqv_refl _

/-- Self inner product equals exact squared probability norm: `⟨ψ, ψ⟩ ≈ ‖ψ‖²`. -/
theorem innerProd_self_eqv_stateNormSq {n : Nat} (ψ : QState n) :
    (innerProd ψ ψ).eqv (stateNormSq ψ) := by
  unfold innerProd stateNormSq sumRange
  apply sumList_map_congr
  intro i _
  split
  · exact DyadicCyc.eqv_trans (qmul_comm _ _) (DyadicCyc.eqv_symm (qnormSq_eqv_mul_conj _))
  · exact DyadicCyc.eqv_refl _

private theorem innerProd_eqv_of_pair {n : Nat} (q : Fin n) (ψ₁ φ₁ ψ₂ φ₂ : QState n)
    (hpair : ∀ (i : Fin (2 ^ n)), bitAt i.val q.val = false →
      (qadd (qmul (qconj (ψ₁ i)) (φ₁ i))
            (qmul (qconj (ψ₁ (flipBitFin i q))) (φ₁ (flipBitFin i q)))).eqv
      (qadd (qmul (qconj (ψ₂ i)) (φ₂ i))
            (qmul (qconj (ψ₂ (flipBitFin i q))) (φ₂ (flipBitFin i q))))) :
    (innerProd ψ₁ φ₁).eqv (innerProd ψ₂ φ₂) := by
  unfold innerProd
  apply DyadicCyc.eqv_trans (sumRange_pair_qubit q _)
  apply DyadicCyc.eqv_trans _ (DyadicCyc.eqv_symm (sumRange_pair_qubit q _))
  apply sumList_map_congr
  intro i hi
  rw [List.mem_filter, List.mem_range] at hi
  rcases hi with ⟨hlt, hbit⟩
  have hbf : bitAt i q.val = false := by
    cases hb : bitAt i q.val <;> simp [hb] at hbit; rfl
  have hlt2 : i + 2 ^ q.val < 2 ^ n := by
    have hf := flipBit_lt hlt q.isLt
    unfold flipBit at hf
    simpa [hbf] using hf
  simp only [hlt, hlt2, ↓reduceDIte]
  have hfin_eq : flipBitFin ⟨i, hlt⟩ q = ⟨i + 2 ^ q.val, hlt2⟩ := by
    apply Fin.ext
    unfold flipBitFin flipBit
    simp [hbf]
  have hp := hpair ⟨i, hlt⟩ hbf
  rw [hfin_eq] at hp
  exact hp

/-- **Exact Hermitian Adjointness Theorem (`innerProd_applyGate_adjoint`):**
    For EVERY gate `g : QGate n` and ALL states `ψ, φ : QState n`,
    `⟨applyGate g ψ, φ⟩ ≈ ⟨ψ, applyGate (adjointGate g) φ⟩`! -/
theorem innerProd_applyGate_adjoint {n : Nat} (g : QGate n) (ψ φ : QState n) :
    (innerProd (applyGate g ψ) φ).eqv (innerProd ψ (applyGate (adjointGate g) φ)) := by
  cases g with
  | H q =>
    apply innerProd_eqv_of_pair q
    intro i hbf
    unfold adjointGate applyGate; dsimp only
    have hbt : bitAt (flipBitFin i q).val q.val = true := by
      change bitAt (flipBit i.val q.val) q.val = true
      rw [bitAt_flipBit_self, hbf]; rfl
    simp only [hbf, hbt, Bool.false_eq_true, ↓reduceIte, flipBitFin_flipBitFin]
    exact hadamard_pair_innerProd (ψ i) (ψ (flipBitFin i q)) (φ i) (φ (flipBitFin i q))
  | X q =>
    apply innerProd_eqv_of_pair q
    intro i _
    unfold adjointGate applyGate; dsimp only
    rw [flipBitFin_flipBitFin]
    exact qadd_comm _ _
  | Z q =>
    unfold innerProd sumRange
    apply sumList_map_congr
    intro i _
    split
    · unfold adjointGate applyGate; dsimp only
      split
      · exact qconj_qneg_inner _ _
      · exact DyadicCyc.eqv_refl _
    · exact DyadicCyc.eqv_refl _
  | S q =>
    unfold innerProd sumRange
    apply sumList_map_congr
    intro i _
    split
    · unfold adjointGate applyGate; dsimp only
      split
      · exact qconj_qmul_qi_inner _ _
      · exact DyadicCyc.eqv_refl _
    · exact DyadicCyc.eqv_refl _
  | Sdg q =>
    unfold innerProd sumRange
    apply sumList_map_congr
    intro i _
    split
    · unfold adjointGate applyGate; dsimp only
      split
      · exact qconj_qmul_neg_qi_inner _ _
      · exact DyadicCyc.eqv_refl _
    · exact DyadicCyc.eqv_refl _
  | T q =>
    unfold innerProd sumRange
    apply sumList_map_congr
    intro i _
    split
    · unfold adjointGate applyGate; dsimp only
      split
      · exact qconj_qmul_omega8_inner _ _
      · exact DyadicCyc.eqv_refl _
    · exact DyadicCyc.eqv_refl _
  | Tdg q =>
    unfold innerProd sumRange
    apply sumList_map_congr
    intro i _
    split
    · unfold adjointGate applyGate; dsimp only
      split
      · exact qconj_qmul_omega8Conj_inner _ _
      · exact DyadicCyc.eqv_refl _
    · exact DyadicCyc.eqv_refl _
  | CNOT ctrl tgt hne =>
    apply innerProd_eqv_of_pair tgt
    intro i _
    unfold adjointGate applyGate; dsimp only
    have hval_ne : ctrl.val ≠ tgt.val := fun h => hne (Fin.ext h)
    have hctrl : bitAt (flipBitFin i tgt).val ctrl.val = bitAt i.val ctrl.val :=
      bitAt_flipBit_other hval_ne
    rw [hctrl, flipBitFin_flipBitFin]
    split
    · exact qadd_comm _ _
    · exact DyadicCyc.eqv_refl _
  | CZ ctrl tgt _ =>
    unfold innerProd sumRange
    apply sumList_map_congr
    intro i _
    split
    · unfold adjointGate applyGate; dsimp only
      split
      · exact qconj_qneg_inner _ _
      · exact DyadicCyc.eqv_refl _
    · exact DyadicCyc.eqv_refl _
  | Toffoli c1 c2 tgt h1 h2 _ =>
    apply innerProd_eqv_of_pair tgt
    intro i _
    unfold adjointGate applyGate; dsimp only
    have h1' : c1.val ≠ tgt.val := fun h => h1 (Fin.ext h)
    have h2' : c2.val ≠ tgt.val := fun h => h2 (Fin.ext h)
    have hc1 : bitAt (flipBitFin i tgt).val c1.val = bitAt i.val c1.val :=
      bitAt_flipBit_other h1'
    have hc2 : bitAt (flipBitFin i tgt).val c2.val = bitAt i.val c2.val :=
      bitAt_flipBit_other h2'
    rw [hc1, hc2, flipBitFin_flipBitFin]
    split
    · exact qadd_comm _ _
    · exact DyadicCyc.eqv_refl _

/-- Multi-gate circuit adjointness: `⟨C ψ, φ⟩ ≈ ⟨ψ, C† φ⟩`. -/
theorem innerProd_applyCircuit_adjoint {n : Nat} (circ : Circuit n) :
    ∀ ψ φ : QState n,
      (innerProd (applyCircuit circ ψ) φ).eqv (innerProd ψ (applyCircuit (adjointCircuit circ) φ)) := by
  induction circ with
  | nil => intro ψ φ; exact DyadicCyc.eqv_refl _
  | cons g rest ih =>
    intro ψ φ
    have hadj : adjointCircuit (g :: rest) = adjointCircuit rest ++ [adjointGate g] := by
      simp [adjointCircuit]
    rw [hadj, applyCircuit_append]
    change (innerProd (applyCircuit rest (applyGate g ψ)) φ).eqv
           (innerProd ψ (applyGate (adjointGate g) (applyCircuit (adjointCircuit rest) φ)))
    exact DyadicCyc.eqv_trans (ih (applyGate g ψ) φ)
      (innerProd_applyGate_adjoint g ψ (applyCircuit (adjointCircuit rest) φ))

/-- Full inner-product unitarity preservation: `⟨C ψ, C φ⟩ ≈ ⟨ψ, φ⟩`. -/
theorem innerProd_preserved_circuit {n : Nat} (circ : Circuit n) (ψ φ : QState n) :
    (innerProd (applyCircuit circ ψ) (applyCircuit circ φ)).eqv (innerProd ψ φ) :=
  DyadicCyc.eqv_trans (innerProd_applyCircuit_adjoint circ ψ (applyCircuit circ φ))
    (innerProd_congr (QState.eqv_refl ψ) (applyCircuit_adjoint_left circ φ))

/-- Exact Unitary Probability Norm Preservation Theorem (`norm_preserved_unitary`):
    Applying ANY unitary quantum circuit `circ : Circuit n` to ANY state `ψ : QState n`
    preserves `∑_{k < 2^n} |α_k|²` with zero rounding error! -/
theorem norm_preserved_unitary {n : Nat} (circ : Circuit n) :
    ∀ ψ : QState n, (stateNormSq (applyCircuit circ ψ)).eqv (stateNormSq ψ) := by
  induction circ with
  | nil =>
    intro ψ
    exact DyadicCyc.eqv_refl _
  | cons g rest ih =>
    intro ψ
    exact DyadicCyc.eqv_trans (ih (applyGate g ψ)) (norm_preserved_gate g ψ)

/-- Corollary: normalized unit states (`∑ |α_k|² = 1`) remain exact unit norm `1`
    under any quantum circuit. -/
theorem norm_one_preserved_unitary {n : Nat} (circ : Circuit n) (ψ : QState n)
    (hnorm : (stateNormSq ψ).eqv qone) :
    (stateNormSq (applyCircuit circ ψ)).eqv qone :=
  DyadicCyc.eqv_trans (norm_preserved_unitary circ ψ) hnorm

/-! ## Exact Bell State Entanglement Theorem (`bell_state_exact`) -/

/-- Two-qubit computational basis state `|00⟩`. -/
def ket00 : QState 2 := basisState 2 ⟨0, by omega⟩

/-- Exact maximally entangled Bell state `(|00⟩ + |11⟩) / √2`. -/
def bellState : QState 2 :=
  fun i => if i.val == 0 || i.val == 3 then qinvSqrt2 else qzero

/-- Bell-state synthesis circuit: `H` on qubit `0`, then `CNOT(0, 1)`. -/
def bellCircuit : Circuit 2 :=
  [.H ⟨0, by omega⟩, .CNOT ⟨0, by omega⟩ ⟨1, by omega⟩ (by decide)]

/-- Exact Bell State Theorem (`bell_state_exact`):
    Applying `H(0)` then `CNOT(0, 1)` to `|00⟩` produces the exact maximally entangled
    Bell state `(|00⟩ + |11⟩)/√2` with exact squared norm `1`. -/
theorem bell_state_exact :
    QState.eqv (applyCircuit bellCircuit ket00) bellState ∧
    (stateNormSq (applyCircuit bellCircuit ket00)).eqv qone := by
  constructor
  · intro i
    rcases i with ⟨v, hv⟩
    match v with
    | 0 =>
      have h : (applyCircuit bellCircuit ket00 ⟨0, by decide⟩).eqv (bellState ⟨0, by decide⟩) := by decide
      exact h
    | 1 =>
      have h : (applyCircuit bellCircuit ket00 ⟨1, by decide⟩).eqv (bellState ⟨1, by decide⟩) := by decide
      exact h
    | 2 =>
      have h : (applyCircuit bellCircuit ket00 ⟨2, by decide⟩).eqv (bellState ⟨2, by decide⟩) := by decide
      exact h
    | 3 =>
      have h : (applyCircuit bellCircuit ket00 ⟨3, by decide⟩).eqv (bellState ⟨3, by decide⟩) := by decide
      exact h
    | v + 4 => omega
  · decide

/-! ## Exact 1-Qubit Deutsch Algorithm (`deutsch_jozsa_1qubit_exact`) -/

/-- Exact 2-qubit phase/XOR oracle `U_f : |x, y⟩ ↦ |x, y ⊕ f(x)⟩`
    for an arbitrary boolean function `f : Bool → Bool`. -/
def applyDeutschOracle (f : Bool → Bool) (ψ : QState 2) : QState 2 :=
  fun i =>
    let x := bitAt i.val 0
    if f x then ψ (flipBitFin i ⟨1, by omega⟩) else ψ i

/-- Exact 1-qubit Deutsch algorithm using a SINGLE query to `applyDeutschOracle f`:
    `X(1) ; H(0) ; H(1) ; U_f ; H(0)` starting from `|00⟩`. -/
def deutschCircuitOutput (f : Bool → Bool) : QState 2 :=
  let prep : Circuit 2 := [.X ⟨1, by omega⟩, .H ⟨0, by omega⟩, .H ⟨1, by omega⟩]
  let afterPrep := applyCircuit prep ket00
  let afterOracle := applyDeutschOracle f afterPrep
  applyGate (.H ⟨0, by omega⟩) afterOracle

/-- Exact probability of measuring query qubit `0` as `0` (`|ψ(00)|² + |ψ(10)|²`). -/
def probQubit0Zero (ψ : QState 2) : DyadicCyc :=
  qadd (qnormSq (ψ ⟨0, by omega⟩)) (qnormSq (ψ ⟨2, by omega⟩))

/-- Exact probability of measuring query qubit `0` as `1` (`|ψ(01)|² + |ψ(11)|²`). -/
def probQubit0One (ψ : QState 2) : DyadicCyc :=
  qadd (qnormSq (ψ ⟨1, by omega⟩)) (qnormSq (ψ ⟨3, by omega⟩))

/-- Exact 1-Qubit Deutsch-Jozsa Theorem (`deutsch_jozsa_1qubit_exact`):
    For EVERY boolean oracle `f : Bool → Bool`, a SINGLE oracle query produces:
    - If `f` is constant (`f false = f true`): probability `1` of measuring `0`
      and probability `0` of measuring `1`;
    - If `f` is balanced (`f false ≠ f true`): probability `1` of measuring `1`
      and probability `0` of measuring `0`. -/
theorem deutsch_jozsa_1qubit_exact (f : Bool → Bool) :
    let out := deutschCircuitOutput f
    (f false = f true → (probQubit0Zero out).eqv qone ∧ (probQubit0One out).eqv qzero) ∧
    (f false ≠ f true → (probQubit0One out).eqv qone ∧ (probQubit0Zero out).eqv qzero) := by
  have hcase : ∀ (b0 b1 : Bool), f false = b0 → f true = b1 →
      let out := deutschCircuitOutput f
      (b0 = b1 → (probQubit0Zero out).eqv qone ∧ (probQubit0One out).eqv qzero) ∧
      (b0 ≠ b1 → (probQubit0One out).eqv qone ∧ (probQubit0Zero out).eqv qzero) := by
    intro b0 b1 hb0 hb1
    have hfun : f = fun x => if x then b1 else b0 := by
      funext x
      cases x
      · exact hb0
      · exact hb1
    subst hfun
    cases b0 <;> cases b1
    · exact ⟨fun _ => ⟨by decide, by decide⟩, fun h => absurd rfl h⟩
    · exact ⟨(fun h => by cases h), fun _ => ⟨by decide, by decide⟩⟩
    · exact ⟨(fun h => by cases h), fun _ => ⟨by decide, by decide⟩⟩
    · exact ⟨fun _ => ⟨by decide, by decide⟩, fun h => absurd rfl h⟩
  exact hcase (f false) (f true) rfl rfl

/-! ## Generalized Quantum No-Cloning Theorem (Arbitrary Non-Zero Phases + Ancilla Register) -/

/-- Single-qubit states `|0⟩`, `|1⟩`, and `|+⟩ = (|0⟩ + |1⟩) / √2`. -/
def ket0 : QState 1 := basisState 1 ⟨0, by omega⟩
def ket1 : QState 1 := basisState 1 ⟨1, by omega⟩
def ketPlus : QState 1 := fun _ => qinvSqrt2

/-- Exact tensor product `|a⟩ ⊗ |b⟩` of two 1-qubit states (qubit 0 = bit 0, qubit 1 = bit 1). -/
def tensor2 (a b : QState 1) : QState 2 :=
  fun i => qmul (a ⟨i.val % 2, Nat.mod_lt _ (by omega)⟩)
                (b ⟨i.val / 2, by have := i.isLt; omega⟩)

/-- General exact tensor product `|ψ⟩ ⊗ |φ⟩ : QState (n1 + n2)` (low `n1` bits = `ψ`, high `n2` bits = `φ`). -/
def tensorProd {n1 n2 : Nat} (ψ : QState n1) (φ : QState n2) : QState (n1 + n2) :=
  fun i =>
    qmul (ψ ⟨i.val % 2 ^ n1, Nat.mod_lt _ (Nat.two_pow_pos n1)⟩)
         (φ ⟨i.val / 2 ^ n1, by
           have hi : i.val < 2 ^ n2 * 2 ^ n1 :=
             Nat.lt_of_lt_of_eq i.isLt (by rw [Nat.pow_add, Nat.mul_comm])
           exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos n1)).mpr hi⟩)

/-- Linearity of an `n`-qubit quantum operator over `ℤ[1/2, √2, i]`. -/
def IsLinearOp {n : Nat} (U : QState n → QState n) : Prop :=
  (∀ ψ φ, QState.eqv (U (stateAdd ψ φ)) (stateAdd (U ψ) (U φ))) ∧
  (∀ c ψ, QState.eqv (U (stateScale c ψ)) (stateScale c (U ψ))) ∧
  (∀ ψ φ, QState.eqv ψ φ → QState.eqv (U ψ) (U φ))

/-- Unitarity of an `n`-qubit quantum operator: linear and norm-preserving. -/
def IsUnitaryOp {n : Nat} (U : QState n → QState n) : Prop :=
  IsLinearOp U ∧ ∀ ψ, (stateNormSq (U ψ)).eqv (stateNormSq ψ)

/-- Exact linearity decomposition `|+⟩ ⊗ |0⟩ = (1/√2)(|0⟩ ⊗ |0⟩) + (1/√2)(|1⟩ ⊗ |0⟩)`. -/
private theorem ketPlus_tensor_decomp :
    QState.eqv (tensor2 ketPlus ket0)
      (stateAdd (stateScale qinvSqrt2 (tensor2 ket0 ket0))
                (stateScale qinvSqrt2 (tensor2 ket1 ket0))) := by
  intro i
  rcases i with ⟨v, hv⟩
  match v with
  | 0 =>
    have h : (tensor2 ketPlus ket0 ⟨0, by decide⟩).eqv
      (stateAdd (stateScale qinvSqrt2 (tensor2 ket0 ket0)) (stateScale qinvSqrt2 (tensor2 ket1 ket0)) ⟨0, by decide⟩) := by decide
    exact h
  | 1 =>
    have h : (tensor2 ketPlus ket0 ⟨1, by decide⟩).eqv
      (stateAdd (stateScale qinvSqrt2 (tensor2 ket0 ket0)) (stateScale qinvSqrt2 (tensor2 ket1 ket0)) ⟨1, by decide⟩) := by decide
    exact h
  | 2 =>
    have h : (tensor2 ketPlus ket0 ⟨2, by decide⟩).eqv
      (stateAdd (stateScale qinvSqrt2 (tensor2 ket0 ket0)) (stateScale qinvSqrt2 (tensor2 ket1 ket0)) ⟨2, by decide⟩) := by decide
    exact h
  | 3 =>
    have h : (tensor2 ketPlus ket0 ⟨3, by decide⟩).eqv
      (stateAdd (stateScale qinvSqrt2 (tensor2 ket0 ket0)) (stateScale qinvSqrt2 (tensor2 ket1 ket0)) ⟨3, by decide⟩) := by decide
    exact h
  | v + 4 => omega

private theorem qmul_qadd_right (x y c : DyadicCyc) :
    (qmul (qadd x y) c).eqv (qadd (qmul x c) (qmul y c)) :=
  DyadicCyc.eqv_trans (qmul_comm _ _)
    (DyadicCyc.eqv_trans (qmul_qadd_left c x y)
      (qadd_congr (qmul_comm c x) (qmul_comm c y)))

private theorem ketPlus_tensor_anc_decomp {m : Nat} (anc : QState m) :
    QState.eqv (tensorProd (tensor2 ketPlus ket0) anc)
      (stateAdd (stateScale qinvSqrt2 (tensorProd (tensor2 ket0 ket0) anc))
                (stateScale qinvSqrt2 (tensorProd (tensor2 ket1 ket0) anc))) := by
  intro i
  unfold tensorProd stateAdd stateScale
  have hd := ketPlus_tensor_decomp ⟨i.val % 2 ^ 2, Nat.mod_lt _ (Nat.two_pow_pos 2)⟩
  unfold stateAdd stateScale at hd
  apply DyadicCyc.eqv_trans (qmul_congr hd (DyadicCyc.eqv_refl _))
  apply DyadicCyc.eqv_trans (qmul_qadd_right _ _ _)
  exact qadd_congr (qmul_assoc _ _ _) (qmul_assoc _ _ _)

private theorem sumList_eqv_zero_of_all_zero {xs : List DyadicCyc}
    (h : ∀ x ∈ xs, x.eqv qzero) : (sumList xs).eqv qzero := by
  induction xs with
  | nil => exact DyadicCyc.eqv_refl qzero
  | cons x rest ih =>
    unfold sumList
    exact DyadicCyc.eqv_trans
      (qadd_congr (h x (by simp)) (ih (fun y hy => h y (List.mem_cons_of_mem x hy))))
      (qadd_zero_left qzero)

/-- Any state with non-zero total squared norm has at least one non-zero basis amplitude. -/
theorem exists_nonzero_of_stateNormSq_ne_zero {m : Nat} (ψ : QState m)
    (hnorm : ¬ (stateNormSq ψ).eqv qzero) :
    ∃ k : Fin (2 ^ m), ¬ (ψ k).eqv qzero := by
  by_cases hex : ∃ k : Fin (2 ^ m), ¬ (ψ k).eqv qzero
  · exact hex
  · exfalso
    apply hnorm
    unfold stateNormSq sumRange
    apply sumList_eqv_zero_of_all_zero
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨idx, _, rfl⟩
    split
    · next hlt =>
      have hz : (ψ ⟨idx, hlt⟩).eqv qzero := by
        by_cases h0 : (ψ ⟨idx, hlt⟩).eqv qzero
        · exact h0
        · exact absurd ⟨⟨idx, hlt⟩, h0⟩ hex
      exact DyadicCyc.eqv_trans (qnormSq_congr hz) (by decide)
    · exact DyadicCyc.eqv_refl qzero

/-- **Generalized Constructive Quantum No-Cloning Theorem (`no_cloning_theorem`):**
    No linear unitary operator `U` on `(2 + m)` qubits can clone `|0⟩`, `|1⟩`, and `|+⟩`
    even WITH:
    - arbitrary non-zero global phase factors `c₀, c₁, c₊ ∈ ℤ[1/2, √2, i]` (`c₊ ≠ 0`), AND
    - an arbitrary `m`-qubit ancilla/environment register `|anc⟩` ending in arbitrary
      state-dependent junk states `|j₀⟩, |j₁⟩, |j₊⟩` (`‖j₊‖² ≠ 0`)! -/
theorem no_cloning_theorem {m : Nat} (U : QState (2 + m) → QState (2 + m))
    (hunitary : IsUnitaryOp U)
    (anc j₀ j₁ jP : QState m)
    (c₀ c₁ cP : DyadicCyc)
    (hcP : ¬ cP.eqv qzero)
    (hjP : ¬ (stateNormSq jP).eqv qzero)
    (h0 : QState.eqv (U (tensorProd (tensor2 ket0 ket0) anc))
                     (stateScale c₀ (tensorProd (tensor2 ket0 ket0) j₀)))
    (h1 : QState.eqv (U (tensorProd (tensor2 ket1 ket0) anc))
                     (stateScale c₁ (tensorProd (tensor2 ket1 ket1) j₁)))
    (hp : QState.eqv (U (tensorProd (tensor2 ketPlus ket0) anc))
                     (stateScale cP (tensorProd (tensor2 ketPlus ketPlus) jP))) :
    False := by
  rcases hunitary.1 with ⟨hadd, hscale, hcong⟩
  rcases exists_nonzero_of_stateNormSq_ne_zero jP hjP with ⟨k, hjk⟩
  -- Step 1: Linearity of `U` yields:
  -- `U(|+⟩⊗|0⟩⊗|anc⟩) ≈ (1/√2)·c₀·(|00⟩⊗|j₀⟩) + (1/√2)·c₁·(|11⟩⊗|j₁⟩)`.
  have hlin1 : QState.eqv (U (tensorProd (tensor2 ketPlus ket0) anc))
      (stateAdd (U (stateScale qinvSqrt2 (tensorProd (tensor2 ket0 ket0) anc)))
                (U (stateScale qinvSqrt2 (tensorProd (tensor2 ket1 ket0) anc)))) :=
    QState.eqv_trans (hcong _ _ (ketPlus_tensor_anc_decomp anc)) (hadd _ _)
  have hlin2 : QState.eqv (U (tensorProd (tensor2 ketPlus ket0) anc))
      (stateAdd (stateScale qinvSqrt2 (stateScale c₀ (tensorProd (tensor2 ket0 ket0) j₀)))
                (stateScale qinvSqrt2 (stateScale c₁ (tensorProd (tensor2 ket1 ket1) j₁)))) := by
    intro i
    have hs0 := DyadicCyc.eqv_trans (hscale qinvSqrt2 _ i)
      (qmul_congr (DyadicCyc.eqv_refl qinvSqrt2) (h0 i))
    have hs1 := DyadicCyc.eqv_trans (hscale qinvSqrt2 _ i)
      (qmul_congr (DyadicCyc.eqv_refl qinvSqrt2) (h1 i))
    exact DyadicCyc.eqv_trans (hlin1 i) (qadd_congr hs0 hs1)
  -- Step 2: Evaluate at basis index `idx = 1 + 4 * k.val` (`|10⟩ ⊗ |k⟩`).
  have hlt : 1 + 4 * k.val < 2 ^ (2 + m) := by
    rw [Nat.pow_add]
    have hk := k.isLt
    have : 2 ^ 2 = 4 := rfl
    rw [this]; omega
  let idx : Fin (2 ^ (2 + m)) := ⟨1 + 4 * k.val, hlt⟩
  have hmod : idx.val % 2 ^ 2 = 1 := by
    show (1 + 4 * k.val) % 4 = 1; omega
  have hdiv : idx.val / 2 ^ 2 = k.val := by
    show (1 + 4 * k.val) / 4 = k.val; omega
  have hfin1 : (⟨idx.val % 2 ^ 2, Nat.mod_lt _ (Nat.two_pow_pos 2)⟩ : Fin (2 ^ 2)) = ⟨1, by decide⟩ :=
    Fin.ext hmod
  have hfink : (⟨idx.val / 2 ^ 2, by
      have hi : idx.val < 2 ^ m * 2 ^ 2 :=
        Nat.lt_of_lt_of_eq idx.isLt (by rw [Nat.pow_add, Nat.mul_comm])
      exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 2)).mpr hi⟩ : Fin (2 ^ m)) = k :=
    Fin.ext hdiv
  -- Linearity branch evaluates to exact `0` at `|10⟩ ⊗ |k⟩` regardless of `c₀, c₁, j₀, j₁`:
  have h0_zero : (tensor2 ket0 ket0 ⟨1, by decide⟩).eqv qzero := by decide
  have h1_zero : (tensor2 ket1 ket1 ⟨1, by decide⟩).eqv qzero := by decide
  have hlin_zero :
      (stateAdd (stateScale qinvSqrt2 (stateScale c₀ (tensorProd (tensor2 ket0 ket0) j₀)))
                (stateScale qinvSqrt2 (stateScale c₁ (tensorProd (tensor2 ket1 ket1) j₁))) idx).eqv qzero := by
    unfold stateAdd stateScale tensorProd
    rw [hfin1, hfink]
    have ht0 : (qmul qinvSqrt2 (qmul c₀ (qmul (tensor2 ket0 ket0 ⟨1, by decide⟩) (j₀ k)))).eqv qzero :=
      DyadicCyc.eqv_trans
        (qmul_congr (DyadicCyc.eqv_refl _) (qmul_congr (DyadicCyc.eqv_refl _)
          (DyadicCyc.eqv_trans (qmul_congr h0_zero (DyadicCyc.eqv_refl _)) (qmul_zero_left _))))
        (DyadicCyc.eqv_trans (qmul_congr (DyadicCyc.eqv_refl _) (qmul_zero_right _)) (qmul_zero_right _))
    have ht1 : (qmul qinvSqrt2 (qmul c₁ (qmul (tensor2 ket1 ket1 ⟨1, by decide⟩) (j₁ k)))).eqv qzero :=
      DyadicCyc.eqv_trans
        (qmul_congr (DyadicCyc.eqv_refl _) (qmul_congr (DyadicCyc.eqv_refl _)
          (DyadicCyc.eqv_trans (qmul_congr h1_zero (DyadicCyc.eqv_refl _)) (qmul_zero_left _))))
        (DyadicCyc.eqv_trans (qmul_congr (DyadicCyc.eqv_refl _) (qmul_zero_right _)) (qmul_zero_right _))
    exact DyadicCyc.eqv_trans (qadd_congr ht0 ht1) (qadd_zero_left qzero)
  -- Cloning branch evaluates to `cP · ((1/2) · jP k)`:
  have hprod_zero : (qmul cP (qmul (tensor2 ketPlus ketPlus ⟨1, by decide⟩) (jP k))).eqv qzero := by
    have heq := DyadicCyc.eqv_trans (DyadicCyc.eqv_symm (hp idx))
      (DyadicCyc.eqv_trans (hlin2 idx) hlin_zero)
    unfold stateScale tensorProd at heq
    rwa [hfin1, hfink] at heq
  -- By integral-domain property of `ℤ[1/2, √2, i]`, one of `cP`, `1/2`, `jP k` must be `0`!
  rcases DyadicCyc.eqv_zero_of_mul_eqv_zero hprod_zero with hc0 | hrest
  · exact hcP hc0
  · rcases DyadicCyc.eqv_zero_of_mul_eqv_zero hrest with hhalf0 | hjk0
    · have hne : ¬ (tensor2 ketPlus ketPlus ⟨1, by decide⟩).eqv qzero := by decide
      exact hne hhalf0
    · exact hjk hjk0

/-- Special case (`m = 0`, no ancilla): no 2-qubit unitary `U` can clone `|0⟩, |1⟩, |+⟩`
    even up to arbitrary non-zero global phases `c₀, c₁, cP`. -/
theorem no_cloning_2qubit (U : QState 2 → QState 2)
    (hunitary : IsUnitaryOp U)
    (c₀ c₁ cP : DyadicCyc)
    (hcP : ¬ cP.eqv qzero)
    (h0 : QState.eqv (U (tensor2 ket0 ket0)) (stateScale c₀ (tensor2 ket0 ket0)))
    (h1 : QState.eqv (U (tensor2 ket1 ket0)) (stateScale c₁ (tensor2 ket1 ket1)))
    (hp : QState.eqv (U (tensor2 ketPlus ket0)) (stateScale cP (tensor2 ketPlus ketPlus))) :
    False := by
  let anc0 : QState 0 := fun _ => qone
  have ht0 : ∀ ψ : QState 2, QState.eqv (tensorProd ψ anc0) ψ := by
    intro ψ i
    unfold tensorProd anc0
    have hmod : i.val % 2 ^ 2 = i.val := Nat.mod_eq_of_lt i.isLt
    have hfin : (⟨i.val % 2 ^ 2, Nat.mod_lt _ (Nat.two_pow_pos 2)⟩ : Fin (2 ^ 2)) = i := Fin.ext hmod
    rw [hfin]
    unfold DyadicCyc.eqv qmul qone; dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩ <;> grind
  have hnorm0 : ¬ (stateNormSq anc0).eqv qzero := by decide
  have hcong := hunitary.1.2.2
  have hscale_cong : ∀ (c : DyadicCyc) (ψ φ : QState 2),
      QState.eqv ψ φ → QState.eqv (stateScale c ψ) (stateScale c φ) :=
    fun c _ _ h i => qmul_congr (DyadicCyc.eqv_refl c) (h i)
  exact no_cloning_theorem (m := 0) U hunitary anc0 anc0 anc0 anc0 c₀ c₁ cP hcP hnorm0
    (QState.eqv_trans (hcong _ _ (ht0 _)) (QState.eqv_trans h0 (hscale_cong c₀ _ _ (QState.eqv_symm (ht0 _)))))
    (QState.eqv_trans (hcong _ _ (ht0 _)) (QState.eqv_trans h1 (hscale_cong c₁ _ _ (QState.eqv_symm (ht0 _)))))
    (QState.eqv_trans (hcong _ _ (ht0 _)) (QState.eqv_trans hp (hscale_cong cP _ _ (QState.eqv_symm (ht0 _)))))

private theorem qneg_qadd (x y : DyadicCyc) :
    (qneg (qadd x y)).eqv (qadd (qneg x) (qneg y)) := by
  have h1 : (qneg (qadd x y)).eqv (qneg (qaddScaled x y)) := qneg_congr (qadd_eqv_scaled x y)
  have h2 : (qadd (qneg x) (qneg y)).eqv (qaddScaled (qneg x) (qneg y)) := qadd_eqv_scaled _ _
  apply DyadicCyc.eqv_trans h1
  apply DyadicCyc.eqv_trans _ (DyadicCyc.eqv_symm h2)
  unfold DyadicCyc.eqv qneg qaddScaled
  dsimp only
  have hm := pow2_mul_int x.k y.k
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

private theorem qneg_qmul_right (c x : DyadicCyc) :
    (qneg (qmul c x)).eqv (qmul c (qneg x)) := by
  unfold DyadicCyc.eqv qneg qmul
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

private theorem qadd_rearr4 (a b c d : DyadicCyc) :
    (qadd (qadd a b) (qadd c d)).eqv (qadd (qadd a c) (qadd b d)) := by
  apply DyadicCyc.eqv_trans (qadd_assoc a b (qadd c d))
  apply DyadicCyc.eqv_trans _ (DyadicCyc.eqv_symm (qadd_assoc a c (qadd b d)))
  apply qadd_congr (DyadicCyc.eqv_refl a)
  apply DyadicCyc.eqv_trans (DyadicCyc.eqv_symm (qadd_assoc b c d))
  apply DyadicCyc.eqv_trans (qadd_congr (qadd_comm b c) (DyadicCyc.eqv_refl d))
  exact qadd_assoc c b d

private theorem qsub_qadd_swap (a b c d : DyadicCyc) :
    (qsub (qadd a b) (qadd c d)).eqv (qadd (qsub a c) (qsub b d)) := by
  unfold qsub
  exact DyadicCyc.eqv_trans
    (qadd_congr (DyadicCyc.eqv_refl _) (qneg_qadd c d))
    (qadd_rearr4 a b (qneg c) (qneg d))

/-- Every elementary quantum gate acts as an exact linear operator on `QState n`. -/
theorem applyGate_isLinearOp {n : Nat} (g : QGate n) : IsLinearOp (applyGate g) := by
  refine ⟨?_, ?_, fun _ _ h => applyGate_congr g h⟩
  · intro ψ φ i
    cases g with
    | H q =>
      unfold applyGate stateAdd; dsimp only
      split
      · exact DyadicCyc.eqv_trans
          (qmul_congr (DyadicCyc.eqv_refl _) (qsub_qadd_swap _ _ _ _))
          (qmul_qadd_left _ _ _)
      · exact DyadicCyc.eqv_trans
          (qmul_congr (DyadicCyc.eqv_refl _) (qadd_rearr4 _ _ _ _))
          (qmul_qadd_left _ _ _)
    | X q => exact DyadicCyc.eqv_refl _
    | Z q =>
      unfold applyGate stateAdd; dsimp only
      split
      · exact qneg_qadd _ _
      · exact DyadicCyc.eqv_refl _
    | S q =>
      unfold applyGate stateAdd; dsimp only
      split
      · exact qmul_qadd_left _ _ _
      · exact DyadicCyc.eqv_refl _
    | Sdg q =>
      unfold applyGate stateAdd; dsimp only
      split
      · exact qmul_qadd_left _ _ _
      · exact DyadicCyc.eqv_refl _
    | T q =>
      unfold applyGate stateAdd; dsimp only
      split
      · exact qmul_qadd_left _ _ _
      · exact DyadicCyc.eqv_refl _
    | Tdg q =>
      unfold applyGate stateAdd; dsimp only
      split
      · exact qmul_qadd_left _ _ _
      · exact DyadicCyc.eqv_refl _
    | CNOT ctrl tgt _ =>
      unfold applyGate stateAdd; dsimp only
      split <;> exact DyadicCyc.eqv_refl _
    | CZ ctrl tgt _ =>
      unfold applyGate stateAdd; dsimp only
      split
      · exact qneg_qadd _ _
      · exact DyadicCyc.eqv_refl _
    | Toffoli c1 c2 tgt _ _ _ =>
      unfold applyGate stateAdd; dsimp only
      split <;> exact DyadicCyc.eqv_refl _
  · intro c ψ i
    cases g with
    | H q =>
      unfold applyGate stateScale; dsimp only
      split
      · exact DyadicCyc.eqv_trans
          (qmul_congr (DyadicCyc.eqv_refl _) (DyadicCyc.eqv_symm (qmul_qsub_left c _ _)))
          (DyadicCyc.eqv_trans (DyadicCyc.eqv_symm (qmul_assoc _ _ _))
            (DyadicCyc.eqv_trans (qmul_congr (qmul_comm _ _) (DyadicCyc.eqv_refl _))
              (qmul_assoc _ _ _)))
      · exact DyadicCyc.eqv_trans
          (qmul_congr (DyadicCyc.eqv_refl _) (DyadicCyc.eqv_symm (qmul_qadd_left c _ _)))
          (DyadicCyc.eqv_trans (DyadicCyc.eqv_symm (qmul_assoc _ _ _))
            (DyadicCyc.eqv_trans (qmul_congr (qmul_comm _ _) (DyadicCyc.eqv_refl _))
              (qmul_assoc _ _ _)))
    | X q => exact DyadicCyc.eqv_refl _
    | Z q =>
      unfold applyGate stateScale; dsimp only
      split
      · exact qneg_qmul_right c _
      · exact DyadicCyc.eqv_refl _
    | S q =>
      unfold applyGate stateScale; dsimp only
      split
      · exact DyadicCyc.eqv_trans (DyadicCyc.eqv_symm (qmul_assoc _ _ _))
          (DyadicCyc.eqv_trans (qmul_congr (qmul_comm _ _) (DyadicCyc.eqv_refl _))
            (qmul_assoc _ _ _))
      · exact DyadicCyc.eqv_refl _
    | Sdg q =>
      unfold applyGate stateScale; dsimp only
      split
      · exact DyadicCyc.eqv_trans (DyadicCyc.eqv_symm (qmul_assoc _ _ _))
          (DyadicCyc.eqv_trans (qmul_congr (qmul_comm _ _) (DyadicCyc.eqv_refl _))
            (qmul_assoc _ _ _))
      · exact DyadicCyc.eqv_refl _
    | T q =>
      unfold applyGate stateScale; dsimp only
      split
      · exact DyadicCyc.eqv_trans (DyadicCyc.eqv_symm (qmul_assoc _ _ _))
          (DyadicCyc.eqv_trans (qmul_congr (qmul_comm _ _) (DyadicCyc.eqv_refl _))
            (qmul_assoc _ _ _))
      · exact DyadicCyc.eqv_refl _
    | Tdg q =>
      unfold applyGate stateScale; dsimp only
      split
      · exact DyadicCyc.eqv_trans (DyadicCyc.eqv_symm (qmul_assoc _ _ _))
          (DyadicCyc.eqv_trans (qmul_congr (qmul_comm _ _) (DyadicCyc.eqv_refl _))
            (qmul_assoc _ _ _))
      · exact DyadicCyc.eqv_refl _
    | CNOT ctrl tgt _ =>
      unfold applyGate stateScale; dsimp only
      split <;> exact DyadicCyc.eqv_refl _
    | CZ ctrl tgt _ =>
      unfold applyGate stateScale; dsimp only
      split
      · exact qneg_qmul_right c _
      · exact DyadicCyc.eqv_refl _
    | Toffoli c1 c2 tgt _ _ _ =>
      unfold applyGate stateScale; dsimp only
      split <;> exact DyadicCyc.eqv_refl _

/-- Every quantum circuit acts as an exact unitary (linear + norm-preserving) operator. -/
theorem applyCircuit_isUnitaryOp {n : Nat} (circ : Circuit n) :
    IsUnitaryOp (applyCircuit circ) := by
  refine ⟨?_, norm_preserved_unitary circ⟩
  induction circ with
  | nil =>
    exact ⟨fun _ _ => QState.eqv_refl _, fun _ _ => QState.eqv_refl _, fun _ _ h => h⟩
  | cons g rest ih =>
    rcases applyGate_isLinearOp g with ⟨ga, gs, gc⟩
    rcases ih with ⟨ra, rs, rc⟩
    refine ⟨?_, ?_, fun _ _ h => rc _ _ (gc _ _ h)⟩
    · intro ψ φ
      exact QState.eqv_trans (rc _ _ (ga ψ φ)) (ra _ _)
    · intro c ψ
      exact QState.eqv_trans (rc _ _ (gs c ψ)) (rs c _)

/-- Corollary: no concrete `(2 + m)`-qubit quantum circuit can clone `|0⟩`, `|1⟩`, and `|+⟩`,
    even with arbitrary non-zero global phases `c₀, c₁, cP` and arbitrary ancilla qubits! -/
theorem no_cloning_circuit {m : Nat} (circ : Circuit (2 + m))
    (anc j₀ j₁ jP : QState m)
    (c₀ c₁ cP : DyadicCyc)
    (hcP : ¬ cP.eqv qzero)
    (hjP : ¬ (stateNormSq jP).eqv qzero)
    (h0 : QState.eqv (applyCircuit circ (tensorProd (tensor2 ket0 ket0) anc))
                     (stateScale c₀ (tensorProd (tensor2 ket0 ket0) j₀)))
    (h1 : QState.eqv (applyCircuit circ (tensorProd (tensor2 ket1 ket0) anc))
                     (stateScale c₁ (tensorProd (tensor2 ket1 ket1) j₁)))
    (hp : QState.eqv (applyCircuit circ (tensorProd (tensor2 ketPlus ket0) anc))
                     (stateScale cP (tensorProd (tensor2 ketPlus ketPlus) jP))) :
    False :=
  no_cloning_theorem (applyCircuit circ) (applyCircuit_isUnitaryOp circ)
    anc j₀ j₁ jP c₀ c₁ cP hcP hjP h0 h1 hp

/-! ## Born-Rule Measurement Probabilities, Projective Collapse, & Bell Entanglement -/

/-- Orthogonal computational-basis projector `P_{q = outcome}` collapsing qubit `q`
    of an `n`-qubit state `ψ` to classical measurement outcome `outcome : Bool`
    (unnormalized post-measurement branch `P_outcome |ψ⟩`). -/
def projectQubit {n : Nat} (ψ : QState n) (q : Fin n) (outcome : Bool) : QState n :=
  fun i => if bitAt i.val q.val == outcome then ψ i else qzero

/-- Exact Born-rule probability `Pr(q = outcome) = ‖P_{q = outcome} |ψ⟩‖²` in `ℤ[1/2, √2, i]`. -/
def bornProb {n : Nat} (ψ : QState n) (q : Fin n) (outcome : Bool) : DyadicCyc :=
  stateNormSq (projectQubit ψ q outcome)

/-- Projective measurement idempotence: `P_{q = b} (P_{q = b} |ψ⟩) = P_{q = b} |ψ⟩`. -/
theorem projectQubit_idempotent {n : Nat} (ψ : QState n) (q : Fin n) (outcome : Bool) :
    QState.eqv (projectQubit (projectQubit ψ q outcome) q outcome) (projectQubit ψ q outcome) := by
  intro i; unfold projectQubit
  cases (bitAt i.val q.val == outcome) <;> simp [DyadicCyc.eqv_refl]

/-- Orthogonality of post-measurement branches: `⟨P_{q = 0} ψ, P_{q = 1} ψ⟩ = 0`. -/
theorem projectQubit_orthogonal {n : Nat} (ψ : QState n) (q : Fin n) :
    (innerProd (projectQubit ψ q false) (projectQubit ψ q true)).eqv qzero := by
  unfold innerProd sumRange
  apply sumList_eqv_zero_of_all_zero
  intro x hx
  rw [List.mem_map] at hx
  rcases hx with ⟨idx, _, rfl⟩
  split
  · next hlt =>
    unfold projectQubit
    cases bitAt idx q.val
    · simp only [beq_self_eq_true, ↓reduceIte]
      exact qmul_zero_right _
    · simp only [↓reduceIte, beq_self_eq_true]
      exact DyadicCyc.eqv_trans (qmul_congr (by decide : (qconj qzero).eqv qzero) (DyadicCyc.eqv_refl _))
        (qmul_zero_left _)
  · exact DyadicCyc.eqv_refl qzero

/-- **Exact Born-Rule Total Probability Law (`bornProb_add_eq_stateNormSq`):**
    For EVERY `n`-qubit state `ψ` and EVERY measured qubit `q : Fin n`,
    `Pr(q = 0) + Pr(q = 1) = ‖ψ‖²` (hence `= 1` for normalized quantum states). -/
theorem bornProb_add_eq_stateNormSq {n : Nat} (ψ : QState n) (q : Fin n) :
    (qadd (bornProb ψ q false) (bornProb ψ q true)).eqv (stateNormSq ψ) := by
  unfold bornProb stateNormSq sumRange
  apply DyadicCyc.eqv_trans (sumList_map_qadd (List.range (2 ^ n)) _ _)
  apply sumList_map_congr
  intro i _
  split
  · unfold projectQubit
    cases bitAt i q.val
    · simp only [beq_self_eq_true, ↓reduceIte]
      exact DyadicCyc.eqv_trans
        (qadd_congr (DyadicCyc.eqv_refl _) (by decide : (qnormSq qzero).eqv qzero))
        (qadd_zero_right _)
    · simp only [↓reduceIte, beq_self_eq_true]
      exact DyadicCyc.eqv_trans
        (qadd_congr (by decide : (qnormSq qzero).eqv qzero) (DyadicCyc.eqv_refl _))
        (qadd_zero_left _)
  · exact qadd_zero_left qzero

/-- **Bell-State Entanglement / Non-Separability Theorem (`bellState_entangled`):**
    The Bell state `(|00⟩ + |11⟩)/√2` is genuinely entangled: there exist NO single-qubit
    states `a, b : QState 1` whose tensor product `|a⟩ ⊗ |b⟩` equals `bellState`! -/
theorem bellState_entangled :
    ¬ ∃ a b : QState 1, QState.eqv bellState (tensor2 a b) := by
  rintro ⟨a, b, h⟩
  have h0 := h ⟨0, by decide⟩
  have h1 := h ⟨1, by decide⟩
  have h3 := h ⟨3, by decide⟩
  dsimp only [bellState, tensor2] at h0 h1 h3
  have hb0 : (bellState ⟨0, by decide⟩) = qinvSqrt2 := rfl
  have hb1 : (bellState ⟨1, by decide⟩) = qzero := rfl
  have hb3 : (bellState ⟨3, by decide⟩) = qinvSqrt2 := rfl
  change qinvSqrt2.eqv (qmul (a ⟨0, by decide⟩) (b ⟨0, by decide⟩)) at h0
  change qzero.eqv (qmul (a ⟨1, by decide⟩) (b ⟨0, by decide⟩)) at h1
  change qinvSqrt2.eqv (qmul (a ⟨1, by decide⟩) (b ⟨1, by decide⟩)) at h3
  have hnz : ¬ qinvSqrt2.eqv qzero := by decide
  rcases DyadicCyc.eqv_zero_of_mul_eqv_zero (DyadicCyc.eqv_symm h1) with ha1 | hb0z
  · exact hnz (DyadicCyc.eqv_trans h3
      (DyadicCyc.eqv_trans (qmul_congr ha1 (DyadicCyc.eqv_refl _)) (qmul_zero_left _)))
  · exact hnz (DyadicCyc.eqv_trans h0
      (DyadicCyc.eqv_trans (qmul_congr (DyadicCyc.eqv_refl _) hb0z) (qmul_zero_right _)))

/-- **Bell-State Born-Rule Measurement & Projective Collapse Theorem (`bellState_measurement_collapse`):**
    Measuring qubit `0` of `bellState` yields `0` or `1` each with exact probability `1/2`,
    collapsing the normalized state to `|00⟩` (on outcome `0`) or `|11⟩` (on outcome `1`),
    so subsequent measurement of qubit `1` is 100% correlated (`Pr = 1`) with qubit `0`! -/
theorem bellState_measurement_collapse :
    (bornProb bellState ⟨0, by decide⟩ false).eqv qHalf ∧
    (bornProb bellState ⟨0, by decide⟩ true).eqv qHalf ∧
    QState.eqv (stateScale qsqrt2 (projectQubit bellState ⟨0, by decide⟩ false)) (basisState 2 ⟨0, by decide⟩) ∧
    QState.eqv (stateScale qsqrt2 (projectQubit bellState ⟨0, by decide⟩ true))  (basisState 2 ⟨3, by decide⟩) ∧
    (bornProb (stateScale qsqrt2 (projectQubit bellState ⟨0, by decide⟩ false)) ⟨1, by decide⟩ false).eqv qone ∧
    (bornProb (stateScale qsqrt2 (projectQubit bellState ⟨0, by decide⟩ true))  ⟨1, by decide⟩ true).eqv qone := by
  refine ⟨by decide, by decide, ?_, ?_, by decide, by decide⟩
  · intro i; rcases i with ⟨v, hv⟩
    match v with
    | 0 =>
      have h : (stateScale qsqrt2 (projectQubit bellState ⟨0, by decide⟩ false) ⟨0, by decide⟩).eqv (basisState 2 ⟨0, by decide⟩ ⟨0, by decide⟩) := by decide
      exact h
    | 1 =>
      have h : (stateScale qsqrt2 (projectQubit bellState ⟨0, by decide⟩ false) ⟨1, by decide⟩).eqv (basisState 2 ⟨0, by decide⟩ ⟨1, by decide⟩) := by decide
      exact h
    | 2 =>
      have h : (stateScale qsqrt2 (projectQubit bellState ⟨0, by decide⟩ false) ⟨2, by decide⟩).eqv (basisState 2 ⟨0, by decide⟩ ⟨2, by decide⟩) := by decide
      exact h
    | 3 =>
      have h : (stateScale qsqrt2 (projectQubit bellState ⟨0, by decide⟩ false) ⟨3, by decide⟩).eqv (basisState 2 ⟨0, by decide⟩ ⟨3, by decide⟩) := by decide
      exact h
    | _ + 4 => omega
  · intro i; rcases i with ⟨v, hv⟩
    match v with
    | 0 =>
      have h : (stateScale qsqrt2 (projectQubit bellState ⟨0, by decide⟩ true) ⟨0, by decide⟩).eqv (basisState 2 ⟨3, by decide⟩ ⟨0, by decide⟩) := by decide
      exact h
    | 1 =>
      have h : (stateScale qsqrt2 (projectQubit bellState ⟨0, by decide⟩ true) ⟨1, by decide⟩).eqv (basisState 2 ⟨3, by decide⟩ ⟨1, by decide⟩) := by decide
      exact h
    | 2 =>
      have h : (stateScale qsqrt2 (projectQubit bellState ⟨0, by decide⟩ true) ⟨2, by decide⟩).eqv (basisState 2 ⟨3, by decide⟩ ⟨2, by decide⟩) := by decide
      exact h
    | 3 =>
      have h : (stateScale qsqrt2 (projectQubit bellState ⟨0, by decide⟩ true) ⟨3, by decide⟩).eqv (basisState 2 ⟨3, by decide⟩ ⟨3, by decide⟩) := by decide
      exact h
    | _ + 4 => omega

/-! ## General `n`-Qubit Deutsch-Jozsa Algorithm (`deutsch_jozsa_n_qubit_exact`) -/

/-- Exact power `(1/√2)^k` in `ℤ[1/2, √2, i]`. -/
def qpowInvSqrt2 : Nat → DyadicCyc
  | 0     => qone
  | k + 1 => qmul qinvSqrt2 (qpowInvSqrt2 k)

/-- Apply Hadamard `H` sequentially to the lowest `k` qubits `0, 1, ..., k - 1` of an `m`-qubit register. -/
def hadamardPrefix (m : Nat) : (k : Nat) → k ≤ m → Circuit m
  | 0,     _  => []
  | k + 1, hk => hadamardPrefix m k (by omega) ++ [.H ⟨k, hk⟩]

/-- Exact `(n + 1)`-qubit Deutsch-Jozsa XOR oracle `U_f : |x, y⟩ ↦ |x, y ⊕ f(x)⟩`
    where the low `n` bits encode `x : Fin (2^n)` and bit `n` is the target qubit `y`. -/
def applyDjOracle (n : Nat) (f : Fin (2 ^ n) → Bool) (ψ : QState (n + 1)) : QState (n + 1) :=
  fun i =>
    let x : Fin (2 ^ n) := ⟨i.val % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩
    if f x then ψ (flipBitFin i ⟨n, Nat.lt_succ_self n⟩) else ψ i

/-- Complete `n`-qubit Deutsch-Jozsa algorithm using a SINGLE query to `applyDjOracle n f`:
    `|0^n, 0⟩ ↦ X(n) ↦ H^{⊗(n+1)} ↦ U_f ↦ H^{⊗n} ⊗ I`. -/
def deutschJozsaN (n : Nat) (f : Fin (2 ^ n) → Bool) : QState (n + 1) :=
  let ket0All : QState (n + 1) := basisState (n + 1) ⟨0, Nat.two_pow_pos (n + 1)⟩
  let afterPrep := applyCircuit ([.X ⟨n, Nat.lt_succ_self n⟩] ++ hadamardPrefix (n + 1) (n + 1) (Nat.le_refl _)) ket0All
  let afterOracle := applyDjOracle n f afterPrep
  applyCircuit (hadamardPrefix (n + 1) n (Nat.le_succ n)) afterOracle

/-- Exact signed oracle balance sum `∑_{x < 2^n} (-1)^{f(x)}`. -/
def djSignedSum (n : Nat) (f : Fin (2 ^ n) → Bool) : Int :=
  (List.finRange (2 ^ n)).foldl (fun acc x => acc + if f x then -1 else 1) 0

/-- Constant `n`-qubit Boolean oracle predicate (`∃ c, ∀ x, f x = c`). -/
def djIsConstant (n : Nat) (f : Fin (2 ^ n) → Bool) : Prop :=
  ∃ c : Bool, ∀ x : Fin (2 ^ n), f x = c

/-- Balanced `n`-qubit Boolean oracle predicate (`∑_{x < 2^n} (-1)^{f(x)} = 0`). -/
def djIsBalanced (n : Nat) (f : Fin (2 ^ n) → Bool) : Prop :=
  djSignedSum n f = 0

/-- Exact Born-rule probability of measuring ALL `n` query qubits as `0^n`
    (summing over both ancilla outcomes `|0^n, 0⟩` at index `0` and `|0^n, 1⟩` at index `2^n`). -/
def djProbAllZero (n : Nat) (ψ : QState (n + 1)) : DyadicCyc :=
  let idx0 : Fin (2 ^ (n + 1)) := ⟨0, Nat.two_pow_pos (n + 1)⟩
  let idx1 : Fin (2 ^ (n + 1)) := ⟨2 ^ n, by rw [Nat.pow_succ]; have := Nat.two_pow_pos n; omega⟩
  qadd (qnormSq (ψ idx0)) (qnormSq (ψ idx1))

private theorem qmul_one_left (x : DyadicCyc) : (qmul qone x).eqv x := by
  unfold DyadicCyc.eqv qmul qone; dsimp only; simp

private theorem qmul_one_right (x : DyadicCyc) : (qmul x qone).eqv x :=
  DyadicCyc.eqv_trans (qmul_comm x qone) (qmul_one_left x)

private theorem qmul_qpowInvSqrt2_add (a b : Nat) :
    (qmul (qpowInvSqrt2 a) (qpowInvSqrt2 b)).eqv (qpowInvSqrt2 (a + b)) := by
  induction a with
  | zero =>
    simp only [Nat.zero_add, qpowInvSqrt2]
    exact qmul_one_left _
  | succ k ih =>
    have hidx : k + 1 + b = (k + b) + 1 := by omega
    rw [hidx]
    change (qmul (qmul qinvSqrt2 (qpowInvSqrt2 k)) (qpowInvSqrt2 b)).eqv
      (qmul qinvSqrt2 (qpowInvSqrt2 (k + b)))
    exact DyadicCyc.eqv_trans (qmul_assoc _ _ _) (qmul_congr (DyadicCyc.eqv_refl _) ih)

private theorem qnormSq_qpowInvSqrt2 (k : Nat) :
    (qnormSq (qpowInvSqrt2 k)).eqv ⟨1, 0, 0, 0, k⟩ := by
  induction k with
  | zero => decide
  | succ r ih =>
    unfold qpowInvSqrt2
    have hmul_norm : ∀ u v : DyadicCyc, (qnormSq (qmul u v)).eqv (qmul (qnormSq u) (qnormSq v)) := by
      intro u v
      have hconj_mul : (qconj (qmul u v)).eqv (qmul (qconj u) (qconj v)) := by
        unfold DyadicCyc.eqv qconj qmul; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind
      apply DyadicCyc.eqv_trans (qnormSq_eqv_mul_conj (qmul u v))
      apply DyadicCyc.eqv_trans (qmul_congr (DyadicCyc.eqv_refl _) hconj_mul)
      have hrearr : (qmul (qmul u v) (qmul (qconj u) (qconj v))).eqv
          (qmul (qmul u (qconj u)) (qmul v (qconj v))) := by
        apply DyadicCyc.eqv_trans (qmul_assoc _ _ _)
        apply DyadicCyc.eqv_trans _ (DyadicCyc.eqv_symm (qmul_assoc _ _ _))
        apply qmul_congr (DyadicCyc.eqv_refl u)
        apply DyadicCyc.eqv_trans (DyadicCyc.eqv_symm (qmul_assoc _ _ _))
        apply DyadicCyc.eqv_trans (qmul_congr (qmul_comm _ _) (DyadicCyc.eqv_refl _))
        exact qmul_assoc _ _ _
      exact DyadicCyc.eqv_trans hrearr
        (qmul_congr (DyadicCyc.eqv_symm (qnormSq_eqv_mul_conj u))
                    (DyadicCyc.eqv_symm (qnormSq_eqv_mul_conj v)))
    apply DyadicCyc.eqv_trans (hmul_norm qinvSqrt2 (qpowInvSqrt2 r))
    apply DyadicCyc.eqv_trans (qmul_congr (by decide : (qnormSq qinvSqrt2).eqv qHalf) ih)
    unfold DyadicCyc.eqv qmul qHalf; dsimp only
    have hk : 1 + r = r + 1 := by omega
    rw [hk]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

private theorem hadamardPrefix_prep_state (n : Nat) :
    ∀ (k : Nat) (hk : k ≤ n + 1) (i : Fin (2 ^ (n + 1))),
      (applyCircuit (hadamardPrefix (n + 1) k hk)
        (applyGate (.X ⟨n, Nat.lt_succ_self n⟩) (basisState (n + 1) ⟨0, Nat.two_pow_pos (n + 1)⟩)) i).eqv
        (if i.val / 2 ^ k = (if k ≤ n then 2 ^ (n - k) else 0) then
          if k = n + 1 && bitAt i.val n then qneg (qpowInvSqrt2 k) else qpowInvSqrt2 k
         else qzero) := by
  intro k hk
  induction k with
  | zero =>
    intro i
    dsimp only [hadamardPrefix, applyCircuit, List.foldl, applyGate, basisState, qpowInvSqrt2]
    have hle0 : (0 : Nat) ≤ n := Nat.zero_le n
    have hne0 : (0 : Nat) ≠ n + 1 := by omega
    simp only [hle0, ↓reduceIte, Nat.pow_zero, Nat.div_one, Nat.sub_zero,
      decide_eq_false hne0, Bool.false_and, Bool.false_eq_true]
    have hflip0 : flipBitFin i ⟨n, Nat.lt_succ_self n⟩ == ⟨0, Nat.two_pow_pos (n + 1)⟩ ↔ i.val = 2 ^ n := by
      rw [beq_iff_eq, Fin.ext_iff]
      dsimp only [flipBitFin, flipBit]
      have hilt : i.val < 2 ^ (n + 1) := i.isLt
      have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
      cases hb : bitAt i.val n with
      | true =>
        simp only [↓reduceIte]
        have ⟨hge, _⟩ := bitAt_sub_pow2_true hb
        omega
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hpos := Nat.two_pow_pos n
        constructor
        · intro h; omega
        · intro h
          unfold bitAt at hb; rw [h, Nat.div_self hpos] at hb; simp at hb
    by_cases hi : i.val = 2 ^ n
    · have hbeq : (flipBitFin i ⟨n, Nat.lt_succ_self n⟩ == ⟨0, Nat.two_pow_pos (n + 1)⟩) = true :=
        hflip0.mpr hi
      simp only [hi, hbeq, ↓reduceIte]; exact DyadicCyc.eqv_refl _
    · have hbeq : (flipBitFin i ⟨n, Nat.lt_succ_self n⟩ == ⟨0, Nat.two_pow_pos (n + 1)⟩) = false := by
        cases h : (flipBitFin i ⟨n, Nat.lt_succ_self n⟩ == ⟨0, Nat.two_pow_pos (n + 1)⟩)
        · rfl
        · exact absurd (hflip0.mp h) hi
      simp only [hi, hbeq, Bool.false_eq_true, ↓reduceIte]; exact DyadicCyc.eqv_refl _
  | succ k ihk =>
    have ih := ihk (by omega)
    intro i
    have hhp : hadamardPrefix (n + 1) (k + 1) hk = hadamardPrefix (n + 1) k (by omega) ++ [.H ⟨k, hk⟩] := rfl
    have hcirc : applyCircuit (hadamardPrefix (n + 1) (k + 1) hk) (applyGate (.X ⟨n, Nat.lt_succ_self n⟩) (basisState (n + 1) ⟨0, Nat.two_pow_pos (n + 1)⟩)) =
        applyGate (.H ⟨k, hk⟩) (applyCircuit (hadamardPrefix (n + 1) k (by omega)) (applyGate (.X ⟨n, Nat.lt_succ_self n⟩) (basisState (n + 1) ⟨0, Nat.two_pow_pos (n + 1)⟩))) := by
      rw [hhp, applyCircuit_append]; rfl
    rw [hcirc]
    have hpi := ih i
    have hpp := ih (flipBitFin i ⟨k, hk⟩)
    have hdiv_step : ∀ x : Nat, x / 2 ^ (k + 1) = (x / 2 ^ k) / 2 := by
      intro x; rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
    have hflip_div : (flipBitFin i ⟨k, hk⟩).val / 2 ^ k =
        if bitAt i.val k then i.val / 2 ^ k - 1 else i.val / 2 ^ k + 1 := by
      change flipBit i.val k / 2 ^ k = _
      unfold flipBit
      cases hb : bitAt i.val k with
      | true =>
        simp only [↓reduceIte]
        have ⟨hge, _⟩ := bitAt_sub_pow2_true hb
        have hdiv : i.val / 2 ^ k = (i.val - 2 ^ k) / 2 ^ k + 1 := by
          have h1 := Nat.add_div_right (i.val - 2 ^ k) (Nat.two_pow_pos k)
          rwa [Nat.sub_add_cancel hge] at h1
        rw [hdiv, Nat.add_sub_cancel]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact Nat.add_div_right i.val (Nat.two_pow_pos k)
    have hkn : k ≤ n := by omega
    have hnot_eq_k : k ≠ n + 1 := by omega
    simp only [hkn, ↓reduceIte, decide_eq_false hnot_eq_k, Bool.false_and, Bool.false_eq_true] at hpi hpp
    by_cases hlast : k = n
    · -- Final Hadamard on ancilla qubit `n`: turns `|x, 1⟩` into `(|x, 0⟩ - |x, 1⟩)/√2`!
      subst k
      have hdiv_hi : i.val / 2 ^ (n + 1) = 0 := Nat.div_eq_of_lt i.isLt
      have hdiv_n : i.val / 2 ^ n = if bitAt i.val n then 1 else 0 := by
        have hilt : i.val < 2 ^ n * 2 := Nat.lt_of_lt_of_eq i.isLt (Nat.pow_succ 2 n)
        have hlt2 : i.val / 2 ^ n < 2 :=
          (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos n)).mpr (by rw [Nat.mul_comm]; exact hilt)
        unfold bitAt
        cases hq : i.val / 2 ^ n with
        | zero => simp
        | succ m =>
          cases m with
          | zero => simp
          | succ m' => rw [hq] at hlt2; omega
      simp only [Nat.sub_self, Nat.pow_zero] at hpi hpp
      simp only [hdiv_hi, show ¬ (n + 1 ≤ n) by omega, ↓reduceIte, decide_true, Bool.true_and]
      unfold applyGate; dsimp only
      cases hb : bitAt i.val n with
      | false =>
        simp only [hb, Bool.false_eq_true, ↓reduceIte] at hdiv_n hflip_div hpi hpp ⊢
        rw [hdiv_n] at hpi; rw [hflip_div, hdiv_n] at hpp
        simp only [show (0 : Nat) ≠ 1 by decide, ↓reduceIte] at hpi hpp
        exact DyadicCyc.eqv_trans
          (qmul_congr (DyadicCyc.eqv_refl _) (qadd_congr hpi hpp))
          (qmul_congr (DyadicCyc.eqv_refl _) (qadd_zero_left _))
      | true =>
        simp only [hb, ↓reduceIte] at hdiv_n hflip_div hpi hpp ⊢
        rw [hdiv_n] at hpi; rw [hflip_div, hdiv_n] at hpp
        simp only [show (0 : Nat) ≠ 1 by decide, ↓reduceIte] at hpi hpp
        have hsub0 : (qsub qzero (qpowInvSqrt2 n)).eqv (qneg (qpowInvSqrt2 n)) := qadd_zero_left _
        exact DyadicCyc.eqv_trans
          (qmul_congr (DyadicCyc.eqv_refl _) (qsub_congr hpp hpi))
          (DyadicCyc.eqv_trans (qmul_congr (DyadicCyc.eqv_refl _) hsub0)
            (DyadicCyc.eqv_symm (qneg_qmul_right qinvSqrt2 (qpowInvSqrt2 n))))
    · -- Query qubit `k < n`: `2^(n - k) = 2 * 2^(n - (k + 1))` is EVEN!
      have hk1_le : k + 1 ≤ n := by omega
      have hpow_even : 2 ^ (n - k) = 2 * 2 ^ (n - (k + 1)) := by
        have : n - k = (n - (k + 1)) + 1 := by omega
        rw [this, Nat.pow_succ, Nat.mul_comm]
      have hnot_last : k + 1 ≠ n + 1 := by omega
      simp only [hk1_le, ↓reduceIte, decide_eq_false hnot_last, Bool.false_and, Bool.false_eq_true]
      unfold applyGate; dsimp only
      have hmod_bit : (i.val / 2 ^ k) % 2 = if bitAt i.val k then 1 else 0 := by
        unfold bitAt
        by_cases h1 : (i.val / 2 ^ k) % 2 = 1
        · simp [h1]
        · have h0 : (i.val / 2 ^ k) % 2 = 0 := by omega
          simp [h0]
      have hdiv2 : i.val / 2 ^ k = 2 * ((i.val / 2 ^ k) / 2) + (i.val / 2 ^ k) % 2 :=
        (Nat.div_add_mod (i.val / 2 ^ k) 2).symm
      rw [hdiv_step]
      cases hb : bitAt i.val k with
      | false =>
        simp only [hb, Bool.false_eq_true, ↓reduceIte] at hflip_div hmod_bit ⊢
        by_cases hmatch : (i.val / 2 ^ k) / 2 = 2 ^ (n - (k + 1))
        · have h1 : i.val / 2 ^ k = 2 ^ (n - k) := by omega
          have h2 : (flipBitFin i ⟨k, hk⟩).val / 2 ^ k ≠ 2 ^ (n - k) := by omega
          simp only [h1, ↓reduceIte] at hpi
          simp only [h2, ↓reduceIte] at hpp
          simp only [hmatch, ↓reduceIte]
          exact DyadicCyc.eqv_trans
            (qmul_congr (DyadicCyc.eqv_refl _) (qadd_congr hpi hpp))
            (qmul_congr (DyadicCyc.eqv_refl _) (qadd_zero_right _))
        · have h1 : i.val / 2 ^ k ≠ 2 ^ (n - k) := by omega
          have h2 : (flipBitFin i ⟨k, hk⟩).val / 2 ^ k ≠ 2 ^ (n - k) := by omega
          simp only [h1, ↓reduceIte] at hpi
          simp only [h2, ↓reduceIte] at hpp
          simp only [hmatch, ↓reduceIte]
          exact DyadicCyc.eqv_trans
            (qmul_congr (DyadicCyc.eqv_refl _) (qadd_congr hpi hpp))
            (DyadicCyc.eqv_trans (qmul_congr (DyadicCyc.eqv_refl _) (qadd_zero_left _))
              (qmul_zero_right _))
      | true =>
        simp only [hb, ↓reduceIte] at hflip_div hmod_bit ⊢
        by_cases hmatch : (i.val / 2 ^ k) / 2 = 2 ^ (n - (k + 1))
        · have h1 : i.val / 2 ^ k ≠ 2 ^ (n - k) := by omega
          have h2 : (flipBitFin i ⟨k, hk⟩).val / 2 ^ k = 2 ^ (n - k) := by omega
          simp only [h1, ↓reduceIte] at hpi
          simp only [h2, ↓reduceIte] at hpp
          simp only [hmatch, ↓reduceIte]
          have hsub0 : (qsub (qpowInvSqrt2 k) qzero).eqv (qpowInvSqrt2 k) :=
            DyadicCyc.eqv_trans (qadd_congr (DyadicCyc.eqv_refl _) (by decide : (qneg qzero).eqv qzero))
              (qadd_zero_right _)
          exact DyadicCyc.eqv_trans
            (qmul_congr (DyadicCyc.eqv_refl _) (qsub_congr hpp hpi))
            (qmul_congr (DyadicCyc.eqv_refl _) hsub0)
        · have h1 : i.val / 2 ^ k ≠ 2 ^ (n - k) := by omega
          have h2 : (flipBitFin i ⟨k, hk⟩).val / 2 ^ k ≠ 2 ^ (n - k) := by omega
          simp only [h1, ↓reduceIte] at hpi
          simp only [h2, ↓reduceIte] at hpp
          simp only [hmatch, ↓reduceIte]
          have hsub0 : (qsub qzero qzero).eqv qzero := by decide
          exact DyadicCyc.eqv_trans
            (qmul_congr (DyadicCyc.eqv_refl _) (qsub_congr hpp hpi))
            (DyadicCyc.eqv_trans (qmul_congr (DyadicCyc.eqv_refl _) hsub0)
              (qmul_zero_right _))

private theorem hadamardPrefix_at_zero_low_bits {m : Nat} (φ : QState m) :
    ∀ (k : Nat) (hk : k ≤ m) (base : Nat),
      base % 2 ^ k = 0 → (hblt : base < 2 ^ m) →
      (applyCircuit (hadamardPrefix m k hk) φ ⟨base, hblt⟩).eqv
        (qmul (qpowInvSqrt2 k)
          (sumRange (2 ^ k) (fun x => if hx : base + x < 2 ^ m then φ ⟨base + x, hx⟩ else qzero))) := by
  intro k hk
  induction k with
  | zero =>
    intro base _ hblt
    unfold hadamardPrefix applyCircuit List.foldl qpowInvSqrt2 sumRange sumList
    simp only [Nat.pow_zero, List.range_one, List.map_cons, List.map_nil, Nat.add_zero,
      hblt, ↓reduceDIte, sumList]
    exact DyadicCyc.eqv_symm (DyadicCyc.eqv_trans (qmul_one_left _) (qadd_zero_right _))
  | succ k ihk =>
    intro base hmod hblt
    have hhp : hadamardPrefix m (k + 1) hk = hadamardPrefix m k (by omega) ++ [.H ⟨k, hk⟩] := rfl
    have hcirc : applyCircuit (hadamardPrefix m (k + 1) hk) φ =
        applyGate (.H ⟨k, hk⟩) (applyCircuit (hadamardPrefix m k (by omega)) φ) := by
      rw [hhp, applyCircuit_append]; rfl
    rw [hcirc]
    have hbit0 : bitAt base k = false := by
      unfold bitAt; simp only [decide_eq_false_iff_not]
      have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
      have hdiv : 2 ^ (k + 1) ∣ base := Nat.dvd_of_mod_eq_zero hmod
      rcases hdiv with ⟨q, rfl⟩
      rw [hpow, Nat.mul_assoc, Nat.mul_div_cancel_left _ (Nat.two_pow_pos k)]
      omega
    have hmod_k : base % 2 ^ k = 0 := by
      have hdiv : 2 ^ (k + 1) ∣ base := Nat.dvd_of_mod_eq_zero hmod
      rcases hdiv with ⟨q, rfl⟩
      rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_mod_right]
    have hbase2_lt : base + 2 ^ k < 2 ^ m := by
      have hf := flipBit_lt hblt hk
      unfold flipBit at hf; simpa [hbit0] using hf
    have hbase2_mod : (base + 2 ^ k) % 2 ^ k = 0 := by
      rw [Nat.add_mod, hmod_k, Nat.mod_self]; simp
    have hflip_eq : flipBitFin ⟨base, hblt⟩ ⟨k, hk⟩ = ⟨base + 2 ^ k, hbase2_lt⟩ := by
      apply Fin.ext; unfold flipBitFin flipBit; simp [hbit0]
    unfold applyGate; dsimp only
    rw [hbit0, hflip_eq]; simp only [Bool.false_eq_true, ↓reduceIte]
    have ih1 := ihk (by omega) base hmod_k hblt
    have ih2 := ihk (by omega) (base + 2 ^ k) hbase2_mod hbase2_lt
    have hsplit : (sumRange (2 ^ (k + 1)) (fun x => if hx : base + x < 2 ^ m then φ ⟨base + x, hx⟩ else qzero)).eqv
        (qadd (sumRange (2 ^ k) (fun x => if hx : base + x < 2 ^ m then φ ⟨base + x, hx⟩ else qzero))
              (sumRange (2 ^ k) (fun x => if hx : base + 2 ^ k + x < 2 ^ m then φ ⟨base + 2 ^ k + x, hx⟩ else qzero))) := by
      unfold sumRange
      have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
      rw [hpow, list_range_add, List.map_append]
      apply DyadicCyc.eqv_trans (sumList_append _ _)
      apply qadd_congr (DyadicCyc.eqv_refl _)
      rw [List.map_map]; apply sumList_map_congr
      intro x _
      dsimp only [Function.comp_def]
      have hidx : base + (2 ^ k + x) = base + 2 ^ k + x := by omega
      simp only [hidx]; exact DyadicCyc.eqv_refl _
    apply DyadicCyc.eqv_trans (qmul_congr (DyadicCyc.eqv_refl _) (qadd_congr ih1 ih2))
    apply DyadicCyc.eqv_trans (qmul_congr (DyadicCyc.eqv_refl _) (DyadicCyc.eqv_symm (qmul_qadd_left _ _ _)))
    apply DyadicCyc.eqv_trans (DyadicCyc.eqv_symm (qmul_assoc _ _ _))
    exact qmul_congr (DyadicCyc.eqv_refl _) (DyadicCyc.eqv_symm hsplit)

private theorem djSignedSum_eq_sumRange (n : Nat) (f : Fin (2 ^ n) → Bool) (c : DyadicCyc) :
    (sumRange (2 ^ n) (fun x => if hx : x < 2 ^ n then (if f ⟨x, hx⟩ then qneg c else c) else qzero)).eqv
      (qmul ⟨djSignedSum n f, 0, 0, 0, 0⟩ c) := by
  have hfold : ∀ (xs : List (Fin (2 ^ n))) (init : Int),
      (qadd (qmul ⟨init, 0, 0, 0, 0⟩ c)
            (sumList (xs.map (fun x => if f x then qneg c else c)))).eqv
      (qmul ⟨xs.foldl (fun acc x => acc + if f x then -1 else 1) init, 0, 0, 0, 0⟩ c) := by
    intro xs
    induction xs with
    | nil =>
      intro init; simp only [List.map_nil, sumList, List.foldl_nil]; exact qadd_zero_right _
    | cons x rest ih =>
      intro init
      simp only [List.map_cons, sumList, List.foldl_cons]
      have hstep : (qadd (qmul ⟨init, 0, 0, 0, 0⟩ c) (if f x then qneg c else c)).eqv
          (qmul ⟨init + if f x then -1 else 1, 0, 0, 0, 0⟩ c) := by
        cases f x
        · simp only [Bool.false_eq_true, ↓reduceIte]
          apply DyadicCyc.eqv_trans (qadd_eqv_scaled _ _)
          unfold DyadicCyc.eqv qaddScaled qmul; dsimp only
          have hm : ((2 ^ (0 + c.k) : Nat) : Int) = ((2 ^ c.k : Nat) : Int) := by simp
          have hm2 := pow2_mul_int (0 + c.k) c.k
          refine ⟨?_, ?_, ?_, ?_⟩ <;> grind
        · simp only [↓reduceIte]
          apply DyadicCyc.eqv_trans (qadd_eqv_scaled _ _)
          unfold DyadicCyc.eqv qaddScaled qmul qneg; dsimp only
          have hm : ((2 ^ (0 + c.k) : Nat) : Int) = ((2 ^ c.k : Nat) : Int) := by simp
          have hm2 := pow2_mul_int (0 + c.k) c.k
          refine ⟨?_, ?_, ?_, ?_⟩ <;> grind
      exact DyadicCyc.eqv_trans (DyadicCyc.eqv_symm (qadd_assoc _ _ _))
        (DyadicCyc.eqv_trans (qadd_congr hstep (DyadicCyc.eqv_refl _)) (ih _))
  have hmap_eq : (List.range (2 ^ n)).map (fun x => if hx : x < 2 ^ n then (if f ⟨x, hx⟩ then qneg c else c) else qzero) =
      (List.finRange (2 ^ n)).map (fun x => if f x then qneg c else c) := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_range, List.getElem_finRange]
      have hlt : i < 2 ^ n := by simp at h1; exact h1
      simp [hlt]
  unfold sumRange djSignedSum
  rw [hmap_eq]
  have h0 := hfold (List.finRange (2 ^ n)) 0
  have hz : (qmul ⟨0, 0, 0, 0, 0⟩ c).eqv qzero := qmul_zero_left c
  exact DyadicCyc.eqv_trans (DyadicCyc.eqv_symm (qadd_zero_left _))
    (DyadicCyc.eqv_trans (qadd_congr (DyadicCyc.eqv_symm hz) (DyadicCyc.eqv_refl _)) h0)

/-- **GENERAL `n`-QUBIT DEUTSCH-JOZSA THEOREM (`deutsch_jozsa_n_qubit_exact`):**
    For **EVERY `n : Nat`** and **EVERY Boolean oracle `f : Fin (2^n) → Bool`**, a SINGLE
    oracle query in `deutschJozsaN n f` produces exact Born-rule measurement probability:
    - If `f` is **constant** (`∃ c, ∀ x, f x = c`): `Pr(0^n) = 1` with certainty;
    - If `f` is **balanced** (`∑_{x < 2^n} (-1)^{f(x)} = 0`): `Pr(0^n) = 0` with certainty! -/
theorem deutsch_jozsa_n_qubit_exact (n : Nat) (f : Fin (2 ^ n) → Bool) :
    (djIsConstant n f → (djProbAllZero n (deutschJozsaN n f)).eqv qone) ∧
    (djIsBalanced n f → (djProbAllZero n (deutschJozsaN n f)).eqv qzero) := by
  let ket0All : QState (n + 1) := basisState (n + 1) ⟨0, Nat.two_pow_pos (n + 1)⟩
  let afterPrep := applyCircuit ([.X ⟨n, Nat.lt_succ_self n⟩] ++ hadamardPrefix (n + 1) (n + 1) (Nat.le_refl _)) ket0All
  let afterOracle := applyDjOracle n f afterPrep
  -- Step 1: Exact amplitudes of `afterPrep` on all `2^(n+1)` basis states
  have hprep : ∀ i : Fin (2 ^ (n + 1)),
      (afterPrep i).eqv (if bitAt i.val n then qneg (qpowInvSqrt2 (n + 1)) else qpowInvSqrt2 (n + 1)) := by
    intro i
    have h0 := hadamardPrefix_prep_state n (n + 1) (Nat.le_refl _) i
    have hdiv : i.val / 2 ^ (n + 1) = 0 := Nat.div_eq_of_lt i.isLt
    have hnotle : ¬ (n + 1 ≤ n) := by omega
    simp only [hdiv, hnotle, ↓reduceIte, decide_true, Bool.true_and] at h0
    have heq : afterPrep = applyCircuit (hadamardPrefix (n + 1) (n + 1) (Nat.le_refl _))
        (applyGate (.X ⟨n, Nat.lt_succ_self n⟩) ket0All) := by
      unfold afterPrep; rw [applyCircuit_append]; rfl
    rw [heq]; exact h0
  -- Step 2: Phase kickback of `applyDjOracle n f`
  have horacle : ∀ i : Fin (2 ^ (n + 1)),
      let x : Fin (2 ^ n) := ⟨i.val % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩
      let baseAmp := if bitAt i.val n then qneg (qpowInvSqrt2 (n + 1)) else qpowInvSqrt2 (n + 1)
      (afterOracle i).eqv (if f x then qneg baseAmp else baseAmp) := by
    intro i
    dsimp only [afterOracle, applyDjOracle]
    cases hf : f ⟨i.val % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hprep i
    · simp only [↓reduceIte]
      have hpf := hprep (flipBitFin i ⟨n, Nat.lt_succ_self n⟩)
      have hbit : bitAt (flipBitFin i ⟨n, Nat.lt_succ_self n⟩).val n = !bitAt i.val n :=
        bitAt_flipBit_self i.val n
      rw [hbit] at hpf
      cases hb : bitAt i.val n
      · simp only [hb, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hpf ⊢
        exact hpf
      · simp only [hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpf ⊢
        exact DyadicCyc.eqv_trans hpf (DyadicCyc.eqv_symm (qneg_neg _))
  -- Step 3: Exact amplitudes of `deutschJozsaN n f` at `|0^n, 0⟩` (index `0`) and `|0^n, 1⟩` (index `2^n`)
  have hlt0 : 0 < 2 ^ (n + 1) := Nat.two_pow_pos (n + 1)
  have hlt1 : 2 ^ n < 2 ^ (n + 1) := by rw [Nat.pow_succ]; have := Nat.two_pow_pos n; omega
  have hamp0 : (deutschJozsaN n f ⟨0, hlt0⟩).eqv
      (qmul ⟨djSignedSum n f, 0, 0, 0, 0⟩ (qpowInvSqrt2 (2 * n + 1))) := by
    have hH := hadamardPrefix_at_zero_low_bits afterOracle n (Nat.le_succ n) 0 (Nat.zero_mod _) hlt0
    have hsum : (sumRange (2 ^ n) (fun x => if hx : 0 + x < 2 ^ (n + 1) then afterOracle ⟨0 + x, hx⟩ else qzero)).eqv
        (qmul ⟨djSignedSum n f, 0, 0, 0, 0⟩ (qpowInvSqrt2 (n + 1))) := by
      apply DyadicCyc.eqv_trans _ (djSignedSum_eq_sumRange n f (qpowInvSqrt2 (n + 1)))
      unfold sumRange; apply sumList_map_congr; intro x hx
      rw [List.mem_range] at hx
      have hx1 : 0 + x < 2 ^ (n + 1) := by omega
      simp only [hx, hx1, ↓reduceDIte]
      have ho := horacle ⟨0 + x, hx1⟩
      have hmod : (0 + x) % 2 ^ n = x := by rw [Nat.zero_add]; exact Nat.mod_eq_of_lt hx
      have hbit : bitAt (0 + x) n = false := by
        unfold bitAt; rw [Nat.zero_add, Nat.div_eq_of_lt hx]; rfl
      have hfin : (⟨(0 + x) % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩ : Fin (2 ^ n)) = ⟨x, hx⟩ := Fin.ext hmod
      simpa only [hfin, hbit, Bool.false_eq_true, ↓reduceIte] using ho
    have hcomb := DyadicCyc.eqv_trans hH (qmul_congr (DyadicCyc.eqv_refl _) hsum)
    have hrearr : (qmul (qpowInvSqrt2 n) (qmul ⟨djSignedSum n f, 0, 0, 0, 0⟩ (qpowInvSqrt2 (n + 1)))).eqv
        (qmul ⟨djSignedSum n f, 0, 0, 0, 0⟩ (qpowInvSqrt2 (2 * n + 1))) := by
      apply DyadicCyc.eqv_trans (DyadicCyc.eqv_symm (qmul_assoc _ _ _))
      apply DyadicCyc.eqv_trans (qmul_congr (qmul_comm _ _) (DyadicCyc.eqv_refl _))
      apply DyadicCyc.eqv_trans (qmul_assoc _ _ _)
      have hidx : n + (n + 1) = 2 * n + 1 := by omega
      rw [← hidx]
      exact qmul_congr (DyadicCyc.eqv_refl _) (qmul_qpowInvSqrt2_add n (n + 1))
    exact DyadicCyc.eqv_trans hcomb hrearr
  have hamp1 : (deutschJozsaN n f ⟨2 ^ n, hlt1⟩).eqv
      (qmul ⟨djSignedSum n f, 0, 0, 0, 0⟩ (qneg (qpowInvSqrt2 (2 * n + 1)))) := by
    have hH := hadamardPrefix_at_zero_low_bits afterOracle n (Nat.le_succ n) (2 ^ n) (Nat.mod_self _) hlt1
    have hsum : (sumRange (2 ^ n) (fun x => if hx : 2 ^ n + x < 2 ^ (n + 1) then afterOracle ⟨2 ^ n + x, hx⟩ else qzero)).eqv
        (qmul ⟨djSignedSum n f, 0, 0, 0, 0⟩ (qneg (qpowInvSqrt2 (n + 1)))) := by
      apply DyadicCyc.eqv_trans _ (djSignedSum_eq_sumRange n f (qneg (qpowInvSqrt2 (n + 1))))
      unfold sumRange; apply sumList_map_congr; intro x hx
      rw [List.mem_range] at hx
      have hx1 : 2 ^ n + x < 2 ^ (n + 1) := by rw [Nat.pow_succ]; omega
      simp only [hx, hx1, ↓reduceDIte]
      have ho := horacle ⟨2 ^ n + x, hx1⟩
      have hmod : (2 ^ n + x) % 2 ^ n = x := by rw [Nat.add_mod_left]; exact Nat.mod_eq_of_lt hx
      have hbit : bitAt (2 ^ n + x) n = true := by
        unfold bitAt; rw [Nat.add_comm, Nat.add_div_right _ (Nat.two_pow_pos n), Nat.div_eq_of_lt hx]; rfl
      have hfin : (⟨(2 ^ n + x) % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩ : Fin (2 ^ n)) = ⟨x, hx⟩ := Fin.ext hmod
      simpa only [hfin, hbit, ↓reduceIte] using ho
    have hcomb := DyadicCyc.eqv_trans hH (qmul_congr (DyadicCyc.eqv_refl _) hsum)
    have hrearr : (qmul (qpowInvSqrt2 n) (qmul ⟨djSignedSum n f, 0, 0, 0, 0⟩ (qneg (qpowInvSqrt2 (n + 1))))).eqv
        (qmul ⟨djSignedSum n f, 0, 0, 0, 0⟩ (qneg (qpowInvSqrt2 (2 * n + 1)))) := by
      apply DyadicCyc.eqv_trans (DyadicCyc.eqv_symm (qmul_assoc _ _ _))
      apply DyadicCyc.eqv_trans (qmul_congr (qmul_comm _ _) (DyadicCyc.eqv_refl _))
      apply DyadicCyc.eqv_trans (qmul_assoc _ _ _)
      apply qmul_congr (DyadicCyc.eqv_refl _)
      apply DyadicCyc.eqv_trans (DyadicCyc.eqv_symm (qneg_qmul_right _ _))
      have hidx : n + (n + 1) = 2 * n + 1 := by omega
      rw [← hidx]
      exact qneg_congr (qmul_qpowInvSqrt2_add n (n + 1))
    exact DyadicCyc.eqv_trans hcomb hrearr
  -- Step 4: Exact closed form `djProbAllZero n (deutschJozsaN n f) ≈ (djSignedSum n f)^2 / 2^(2n)`!
  have hprob : (djProbAllZero n (deutschJozsaN n f)).eqv
      ⟨djSignedSum n f * djSignedSum n f, 0, 0, 0, 2 * n⟩ := by
    have hnorm_scale : ∀ (S : Int) (v : DyadicCyc),
        (qnormSq (qmul ⟨S, 0, 0, 0, 0⟩ v)).eqv (qmul ⟨S * S, 0, 0, 0, 0⟩ (qnormSq v)) := by
      intro S v; unfold DyadicCyc.eqv qnormSq qmul; dsimp only
      have hk : 0 + v.k + (0 + v.k) = 0 + (v.k + v.k) := by omega
      rw [hk]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind
    have hterm0 : (qnormSq (deutschJozsaN n f ⟨0, hlt0⟩)).eqv
        ⟨djSignedSum n f * djSignedSum n f, 0, 0, 0, 2 * n + 1⟩ := by
      apply DyadicCyc.eqv_trans (qnormSq_congr hamp0)
      apply DyadicCyc.eqv_trans (hnorm_scale _ _)
      apply DyadicCyc.eqv_trans (qmul_congr (DyadicCyc.eqv_refl _) (qnormSq_qpowInvSqrt2 (2 * n + 1)))
      unfold DyadicCyc.eqv qmul; dsimp only; simp
    have hterm1 : (qnormSq (deutschJozsaN n f ⟨2 ^ n, hlt1⟩)).eqv
        ⟨djSignedSum n f * djSignedSum n f, 0, 0, 0, 2 * n + 1⟩ := by
      apply DyadicCyc.eqv_trans (qnormSq_congr hamp1)
      apply DyadicCyc.eqv_trans (hnorm_scale _ _)
      apply DyadicCyc.eqv_trans (qmul_congr (DyadicCyc.eqv_refl _)
        (DyadicCyc.eqv_trans (qnormSq_neg _) (qnormSq_qpowInvSqrt2 (2 * n + 1))))
      unfold DyadicCyc.eqv qmul; dsimp only; simp
    unfold djProbAllZero
    apply DyadicCyc.eqv_trans (qadd_congr hterm0 hterm1)
    apply DyadicCyc.eqv_trans (qadd_eqv_scaled _ _)
    unfold DyadicCyc.eqv qaddScaled; dsimp only
    have hp1 : ((2 ^ (2 * n + 1) : Nat) : Int) = 2 * ((2 ^ (2 * n) : Nat) : Int) := by
      rw [Nat.pow_succ, Int.natCast_mul]; omega
    have hp2 := pow2_mul_int (2 * n + 1) (2 * n + 1)
    refine ⟨?_, ?_, ?_, ?_⟩ <;> grind
  constructor
  · -- Constant oracle: `djSignedSum = ± 2^n`, so `(djSignedSum)^2 / 2^(2n) = 1`!
    rintro ⟨c, hc⟩
    have hfold_const : ∀ (xs : List (Fin (2 ^ n))) (init : Int),
        xs.foldl (fun acc x => acc + if f x then -1 else 1) init =
        init + (xs.length : Int) * (if c then -1 else 1) := by
      intro xs; induction xs with
      | nil => intro init; simp
      | cons x rest ih =>
        intro init
        simp only [List.foldl_cons, hc x, List.length_cons, ih]
        cases c <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
    have hsum_c : djSignedSum n f = ((2 ^ n : Nat) : Int) * (if c then -1 else 1) := by
      unfold djSignedSum
      rw [hfold_const, List.length_finRange, Int.zero_add]
    apply DyadicCyc.eqv_trans hprob
    rw [hsum_c]
    unfold DyadicCyc.eqv qone; dsimp only
    have hpow2 : ((2 ^ (2 * n) : Nat) : Int) = ((2 ^ n : Nat) : Int) * ((2 ^ n : Nat) : Int) := by
      have : 2 * n = n + n := by omega
      rw [this, Nat.pow_add, Int.natCast_mul]
    rw [hpow2]
    cases c <;> (simp only [↓reduceIte, Bool.false_eq_true]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind)
  · -- Balanced oracle: `djSignedSum = 0`, so `0^2 / 2^(2n) = 0`!
    intro hbal
    apply DyadicCyc.eqv_trans hprob
    rw [hbal]
    unfold DyadicCyc.eqv qzero; dsimp only; simp

/-! ## Bridge to `WrelaCore.Semantics.BudgetExpr` -/

/-- Exact Wrela gate-count budget expression for an `n`-qubit unitary circuit. -/
def quantumCircuitBudget {n : Nat} (circ : Circuit n) : WrelaCore.Semantics.BudgetExpr :=
  { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := circ.length + 1 }

theorem quantumCircuitBudget_valid {n : Nat} (circ : Circuit n) :
    (quantumCircuitBudget circ).valid := by
  unfold quantumCircuitBudget WrelaCore.Semantics.BudgetExpr.valid
  dsimp only
  omega

end WrelaTargets.Isa.Quantum
