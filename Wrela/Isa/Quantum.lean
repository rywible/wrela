/-
  Wrela.Isa.Quantum: Exact float-free unitary quantum circuit semantics over the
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

import Wrela.Semantics

namespace Wrela.Isa.Quantum

/-! ## Exact Dyadic Cyclotomic Ring `ℤ[1/2, √2, i]` -/

/-- Exact amplitude in `ℤ[1/2, √2, i]`, denoting
    `(a + b√2 + (c + d√2)i) / 2^k`. -/
structure DyadicCyc where
  a : Int
  b : Int
  c : Int
  d : Int
  k : Nat
  deriving DecidableEq, BEq, Repr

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

/-- Exact ring constants: `0`, `1`, `-1`, `i`, `1/√2 = √2 / 2`, `-1/√2`. -/
def qzero       : DyadicCyc := ⟨0, 0, 0, 0, 0⟩
def qone        : DyadicCyc := ⟨1, 0, 0, 0, 0⟩
def qnegOne     : DyadicCyc := ⟨-1, 0, 0, 0, 0⟩
def qi          : DyadicCyc := ⟨0, 0, 1, 0, 0⟩
def qinvSqrt2   : DyadicCyc := ⟨0, 1, 0, 0, 1⟩
def qnegInvSqrt2 : DyadicCyc := ⟨0, -1, 0, 0, 1⟩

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

theorem qmul_qi_two (x : DyadicCyc) : (qmul qi (qmul qi x)).eqv (qneg x) := by
  unfold DyadicCyc.eqv qmul qi qneg
  dsimp only
  have h1 := pow2_mul_int 0 x.k
  have h2 := pow2_mul_int 0 (0 + x.k)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem qmul_qi_four (x : DyadicCyc) :
    (qmul qi (qmul qi (qmul qi (qmul qi x)))).eqv x :=
  DyadicCyc.eqv_trans (qmul_qi_two _)
    (DyadicCyc.eqv_trans (qneg_congr (qmul_qi_two x)) (qneg_neg x))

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

/-! ## Exact Unitary Quantum Gates & Circuits -/

/-- Exact unitary gates over `n` qubits: `H`, `X`, `Z`, `S`, `CNOT`, `CZ`, `Toffoli`. -/
inductive QGate (n : Nat) where
  | H       (q : Fin n)
  | X       (q : Fin n)
  | Z       (q : Fin n)
  | S       (q : Fin n)
  | CNOT    (ctrl tgt : Fin n) (hne : ctrl ≠ tgt)
  | CZ      (ctrl tgt : Fin n) (hne : ctrl ≠ tgt)
  | Toffoli (c1 c2 tgt : Fin n) (h1 : c1 ≠ tgt) (h2 : c2 ≠ tgt)

/-- Quantum circuit as an ordered list of exact unitary gates. -/
abbrev Circuit (n : Nat) := List (QGate n)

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
  | .CNOT ctrl tgt _ => fun i =>
    if bitAt i.val ctrl.val then ψ (flipBitFin i tgt) else ψ i
  | .CZ ctrl tgt _ => fun i =>
    if bitAt i.val ctrl.val && bitAt i.val tgt.val then qneg (ψ i) else ψ i
  | .Toffoli c1 c2 tgt _ _ => fun i =>
    if bitAt i.val c1.val && bitAt i.val c2.val then ψ (flipBitFin i tgt) else ψ i

/-- Compose a quantum circuit left-to-right on an initial state `ψ`. -/
def applyCircuit {n : Nat} (circ : Circuit n) (ψ : QState n) : QState n :=
  circ.foldl (fun st g => applyGate g st) ψ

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
  | Toffoli c1 c2 tgt _ _ =>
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

/-! ## Gate Unitarity Theorems (`H² = I`, `X² = I`, `Z² = I`, `S⁴ = I`, `CNOT² = I`, ...) -/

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
theorem toffoli_unitary {n : Nat} (c1 c2 tgt : Fin n) (h1 : c1 ≠ tgt) (h2 : c2 ≠ tgt) (ψ : QState n) :
    QState.eqv (applyGate (.Toffoli c1 c2 tgt h1 h2) (applyGate (.Toffoli c1 c2 tgt h1 h2) ψ)) ψ := by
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

/-! ## Exact Probability Norm Preservation (`norm_preserved_unitary`) -/

/-- Sum a list of exact `DyadicCyc` values. -/
def sumList : List DyadicCyc → DyadicCyc
  | []      => qzero
  | x :: xs => qadd x (sumList xs)

/-- Sum `f 0 + f 1 + ... + f (m - 1)` in `DyadicCyc`. -/
def sumRange (m : Nat) (f : Nat → DyadicCyc) : DyadicCyc :=
  sumList ((List.range m).map f)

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
  | Toffoli c1 c2 tgt h1 h2 =>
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

/-! ## Constructive Quantum No-Cloning Theorem (`no_cloning_theorem`) -/

/-- Single-qubit states `|0⟩`, `|1⟩`, and `|+⟩ = (|0⟩ + |1⟩) / √2`. -/
def ket0 : QState 1 := basisState 1 ⟨0, by omega⟩
def ket1 : QState 1 := basisState 1 ⟨1, by omega⟩
def ketPlus : QState 1 := fun _ => qinvSqrt2

/-- Exact tensor product `|a⟩ ⊗ |b⟩` of two 1-qubit states (qubit 0 = bit 0, qubit 1 = bit 1). -/
def tensor2 (a b : QState 1) : QState 2 :=
  fun i => qmul (a ⟨i.val % 2, Nat.mod_lt _ (by omega)⟩)
                (b ⟨i.val / 2, by have := i.isLt; omega⟩)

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

/-- Constructive Quantum No-Cloning Theorem (`no_cloning_theorem`):
    No linear unitary operator `U` on 2 qubits can satisfy `U(|ψ⟩ ⊗ |0⟩) = |ψ⟩ ⊗ |ψ⟩`
    simultaneously for `|0⟩`, `|1⟩`, and `|+⟩ = (|0⟩ + |1⟩)/√2`
    (blocking linear quantum cloning cheats and grounding Wrela Core #3 `linear T`). -/
theorem no_cloning_theorem (U : QState 2 → QState 2)
    (hunitary : IsUnitaryOp U)
    (h0 : QState.eqv (U (tensor2 ket0 ket0)) (tensor2 ket0 ket0))
    (h1 : QState.eqv (U (tensor2 ket1 ket0)) (tensor2 ket1 ket1))
    (hp : QState.eqv (U (tensor2 ketPlus ket0)) (tensor2 ketPlus ketPlus)) :
    False := by
  rcases hunitary.1 with ⟨hadd, hscale, hcong⟩
  -- Step 1: by linearity of `U`,
  -- `U(|+⟩⊗|0⟩) ≈ (1/√2) U(|0⟩⊗|0⟩) + (1/√2) U(|1⟩⊗|0⟩) ≈ (1/√2)(|00⟩ + |11⟩)`.
  have hlin1 : QState.eqv (U (tensor2 ketPlus ket0))
      (stateAdd (U (stateScale qinvSqrt2 (tensor2 ket0 ket0)))
                (U (stateScale qinvSqrt2 (tensor2 ket1 ket0)))) :=
    QState.eqv_trans (hcong _ _ ketPlus_tensor_decomp) (hadd _ _)
  have hlin2 : QState.eqv (U (tensor2 ketPlus ket0))
      (stateAdd (stateScale qinvSqrt2 (tensor2 ket0 ket0))
                (stateScale qinvSqrt2 (tensor2 ket1 ket1))) := by
    intro i
    have hstep1 := hlin1 i
    have hs0 := DyadicCyc.eqv_trans (hscale qinvSqrt2 (tensor2 ket0 ket0) i)
      (qmul_congr (DyadicCyc.eqv_refl qinvSqrt2) (h0 i))
    have hs1 := DyadicCyc.eqv_trans (hscale qinvSqrt2 (tensor2 ket1 ket0) i)
      (qmul_congr (DyadicCyc.eqv_refl qinvSqrt2) (h1 i))
    exact DyadicCyc.eqv_trans hstep1 (qadd_congr hs0 hs1)
  -- Step 2: evaluate at basis index `1` (`|10⟩`), where linearity yields `0`
  -- while cloning `|+⟩⊗|+⟩` yields `(1/√2) * (1/√2) = 1/2`.
  let idx1 : Fin (2 ^ 2) := ⟨1, by omega⟩
  have h_from_lin : (U (tensor2 ketPlus ket0) idx1).eqv
      (stateAdd (stateScale qinvSqrt2 (tensor2 ket0 ket0))
                (stateScale qinvSqrt2 (tensor2 ket1 ket1)) idx1) := hlin2 idx1
  have h_from_clone : (U (tensor2 ketPlus ket0) idx1).eqv
      (tensor2 ketPlus ketPlus idx1) := hp idx1
  have hcontrad : (stateAdd (stateScale qinvSqrt2 (tensor2 ket0 ket0))
                            (stateScale qinvSqrt2 (tensor2 ket1 ket1)) idx1).eqv
                  (tensor2 ketPlus ketPlus idx1) :=
    DyadicCyc.eqv_trans (DyadicCyc.eqv_symm h_from_lin) h_from_clone
  have hneq : ¬ (stateAdd (stateScale qinvSqrt2 (tensor2 ket0 ket0))
                          (stateScale qinvSqrt2 (tensor2 ket1 ket1)) idx1).eqv
                (tensor2 ketPlus ketPlus idx1) := by
    decide
  exact hneq hcontrad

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
    | CNOT ctrl tgt _ =>
      unfold applyGate stateAdd; dsimp only
      split <;> exact DyadicCyc.eqv_refl _
    | CZ ctrl tgt _ =>
      unfold applyGate stateAdd; dsimp only
      split
      · exact qneg_qadd _ _
      · exact DyadicCyc.eqv_refl _
    | Toffoli c1 c2 tgt _ _ =>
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
    | CNOT ctrl tgt _ =>
      unfold applyGate stateScale; dsimp only
      split <;> exact DyadicCyc.eqv_refl _
    | CZ ctrl tgt _ =>
      unfold applyGate stateScale; dsimp only
      split
      · exact qneg_qmul_right c _
      · exact DyadicCyc.eqv_refl _
    | Toffoli c1 c2 tgt _ _ =>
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

/-- Corollary: no concrete 2-qubit quantum circuit `circ : Circuit 2` can clone
    `|0⟩`, `|1⟩`, and `|+⟩`. -/
theorem no_cloning_circuit (circ : Circuit 2)
    (h0 : QState.eqv (applyCircuit circ (tensor2 ket0 ket0)) (tensor2 ket0 ket0))
    (h1 : QState.eqv (applyCircuit circ (tensor2 ket1 ket0)) (tensor2 ket1 ket1))
    (hp : QState.eqv (applyCircuit circ (tensor2 ketPlus ket0)) (tensor2 ketPlus ketPlus)) :
    False :=
  no_cloning_theorem (applyCircuit circ) (applyCircuit_isUnitaryOp circ) h0 h1 hp

/-! ## Bridge to `Wrela.Semantics.BudgetExpr` -/

/-- Exact Wrela gate-count budget expression for an `n`-qubit unitary circuit. -/
def quantumCircuitBudget {n : Nat} (circ : Circuit n) : Wrela.Semantics.BudgetExpr :=
  { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := circ.length + 1 }

theorem quantumCircuitBudget_valid {n : Nat} (circ : Circuit n) :
    (quantumCircuitBudget circ).valid := by
  unfold quantumCircuitBudget Wrela.Semantics.BudgetExpr.valid
  dsimp only
  omega

end Wrela.Isa.Quantum
