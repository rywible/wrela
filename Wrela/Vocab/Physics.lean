/-
  Wrela.Vocab.Physics: Composable domain `vocab` libraries formally desugared into
  Wrela Core float-free primitives (`WRat`, `Fixed`, `RealBound`, `EffectDecl`).

  Includes:
  - `Vocab.Postgres` & `Vocab.RabbitMQ` service port/contract records
  - `Vocab.OpticsPBR`: exact rational 3D vectors (`Vec3Q`), Lambertian + specular
    energy-conserving BRDF (`brdf_energy_conserving`), discrete Kajiya Rendering Equation
    quadrature (`kajiyaRadiance`), and `Real ± eps` Monte Carlo error bounds
  - `Vocab.Acoustics`: exact 1D finite-difference wave equation (`p[t+1] = 2p[t] - p[t-1] + c^2 Δp[t]`)
    with CFL stability condition (`c ≤ 1`) and proved bounded-energy stability (`wave_cfl_stable`)
  - `Vocab.CelStyle`: exact luminance quantization bands (`celQuantize`), nearest-palette
    projection, silhouette normal-dot edge rule, temporal flicker coherence bound, and
    exact squash-and-stretch volume conservation (`scaleX * scaleY = 1`)

  Soundness discipline:
  - Total kernel-checked proofs strictly within `{propext, Quot.sound, Classical.choice}`.
  - Pure exact arithmetic with zero IEEE-754 floating-point values anywhere.
-/
import Wrela.Core.DataAndStreams

namespace Wrela.Vocab

open Wrela.Semantics
open Wrela.Core.DataAndStreams

/-! ## 1. `Vocab.Postgres` & `Vocab.RabbitMQ` Service Port & Contract Records -/

/-- Controlled-English audit badge for composable `vocab` service contracts. -/
inductive VocabBadge where
  | proved
  | assumed
  | critic
  deriving DecidableEq, BEq, Repr

namespace Postgres

/-- External Postgres port & `[ASSUMED]` operational contract record. -/
structure PortContract where
  serviceLabel        : String := "Postgres"
  badge               : VocabBadge := .assumed
  queryCmdTag         : Nat
  commitEmitTag       : Nat
  rollbackEmitTag     : Nat
  maxParams           : Nat
  parameterizedOnly   : Bool := true
  mayDeadlock         : Bool := true
  mayAmbiguousTimeout : Bool := true
  deriving DecidableEq, BEq, Repr

/-- Default Postgres port contract (`[ASSUMED]`, parameterized queries only, deadlock & timeout aware). -/
def defaultPort : PortContract :=
  { queryCmdTag     := 100
    commitEmitTag   := 101
    rollbackEmitTag := 102
    maxParams       := 3 }

/-- Desugar a `Vocab.Postgres` port into core `Wrela.Semantics.EffectDecl`s. -/
def PortContract.toEffectDecls (p : PortContract) : List EffectDecl :=
  [ { tag := p.commitEmitTag,   arity := p.maxParams }
  , { tag := p.rollbackEmitTag, arity := 1 } ]

theorem defaultPort_assumed : defaultPort.badge = .assumed := rfl
theorem defaultPort_parameterized : defaultPort.parameterizedOnly = true := rfl

end Postgres

namespace RabbitMQ

/-- External RabbitMQ port & `[ASSUMED]` at-least-once broker contract record. -/
structure PortContract where
  serviceLabel : String := "RabbitMQ"
  badge        : VocabBadge := .assumed
  deliverTag   : Nat
  ackEmitTag   : Nat
  nackEmitTag  : Nat
  atLeastOnce  : Bool := true
  mayDuplicate : Bool := true
  mayReorder   : Bool := true
  deriving DecidableEq, BEq, Repr

/-- Default RabbitMQ port contract (`[ASSUMED]`, at-least-once with duplicates and reordering). -/
def defaultPort : PortContract :=
  { deliverTag  := 200
    ackEmitTag  := 201
    nackEmitTag := 202 }

/-- Desugar a `Vocab.RabbitMQ` port into core `Wrela.Semantics.EffectDecl`s. -/
def PortContract.toEffectDecls (p : PortContract) : List EffectDecl :=
  [ { tag := p.ackEmitTag,  arity := 1 }
  , { tag := p.nackEmitTag, arity := 1 } ]

theorem defaultPort_assumed : defaultPort.badge = .assumed := rfl
theorem defaultPort_atLeastOnce : defaultPort.atLeastOnce = true ∧ defaultPort.mayDuplicate = true :=
  ⟨rfl, rfl⟩

end RabbitMQ

/-- Desugar a paired Postgres + RabbitMQ worker vocabulary into Core `EffectDecl`s. -/
def combinedWorkerEffectDecls (pg : Postgres.PortContract) (rmq : RabbitMQ.PortContract) :
    List EffectDecl :=
  pg.toEffectDecls ++ rmq.toEffectDecls

/-! ## Shared Exact `WRat` Algebra Helpers -/

section WRatHelpers

private theorem wrat_neg_add (a b : WRat) : WRat.eqv (-(a + b)) (-a + -b) := by
  show WRat.eqv (WRat.neg (WRat.add a b)) (WRat.add (WRat.neg a) (WRat.neg b))
  unfold WRat.eqv WRat.neg WRat.add
  simp only [Int.natCast_mul, Int.neg_add, Int.neg_mul]

private theorem wrat_neg_neg (a : WRat) : WRat.eqv (-(-a)) a := by
  show WRat.eqv (WRat.neg (WRat.neg a)) a
  unfold WRat.eqv WRat.neg
  simp

private theorem wrat_mul_neg (a b : WRat) : WRat.eqv (a * -b) (-(a * b)) := by
  show WRat.eqv (WRat.mul a (WRat.neg b)) (WRat.neg (WRat.mul a b))
  unfold WRat.eqv WRat.mul WRat.neg
  simp [Int.mul_neg]

private theorem wrat_neg_mul (a b : WRat) : WRat.eqv (-a * b) (-(a * b)) := by
  show WRat.eqv (WRat.mul (WRat.neg a) b) (WRat.neg (WRat.mul a b))
  unfold WRat.eqv WRat.mul WRat.neg
  simp [Int.neg_mul]

private theorem wrat_mul_sub (a b c : WRat) : WRat.eqv (a * (b - c)) (a * b - a * c) :=
  WRat.eqv_trans (WRat.mul_add_distrib a b (-c))
    (WRat.add_eqv_add (WRat.eqv_refl (a * b)) (wrat_mul_neg a c))

private theorem wrat_sub_mul (a b c : WRat) : WRat.eqv ((a - b) * c) (a * c - b * c) :=
  WRat.eqv_trans (WRat.add_mul_distrib a (-b) c)
    (WRat.add_eqv_add (WRat.eqv_refl (a * c)) (wrat_neg_mul b c))

private theorem wrat_sub_eqv_zero_iff (a b : WRat) : WRat.eqv (a - b) WRat.zero ↔ WRat.eqv a b := by
  show WRat.eqv (WRat.add a (WRat.neg b)) WRat.zero ↔ WRat.eqv a b
  unfold WRat.eqv WRat.add WRat.neg WRat.zero
  simp only [Int.natCast_mul, Int.neg_mul]
  omega

private theorem wrat_le_iff_zero_le_sub (a b : WRat) :
    WRat.le a b ↔ WRat.le WRat.zero (b - a) := by
  show WRat.le a b ↔ WRat.le WRat.zero (WRat.add b (WRat.neg a))
  unfold WRat.le WRat.add WRat.neg WRat.zero
  simp only [Int.neg_mul]
  omega

private theorem wrat_add_cancel_mid (x y z : WRat) :
    WRat.eqv ((x - y) + (y - z)) (x - z) := by
  have p1 := WRat.add_assoc x (-y) (y + -z)
  have p2 := WRat.add_eqv_add (WRat.eqv_refl x) (WRat.eqv_symm (WRat.add_assoc (-y) y (-z)))
  have p3 := WRat.add_eqv_add (WRat.eqv_refl x)
               (WRat.add_eqv_add (WRat.eqv_trans (WRat.add_comm (-y) y) (WRat.add_neg_eqv_zero y))
                                 (WRat.eqv_refl (-z)))
  have p4 := WRat.add_eqv_add (WRat.eqv_refl x) (WRat.zero_add (-z))
  exact WRat.eqv_trans p1 (WRat.eqv_trans p2 (WRat.eqv_trans p3 p4))

private theorem wrat_add_four_swap (a b c d : WRat) :
    WRat.eqv ((a + b) + (c + d)) ((a + c) + (b + d)) := by
  have p1 := WRat.add_assoc a b (c + d)
  have p2 := WRat.add_eqv_add (WRat.eqv_refl a) (WRat.eqv_symm (WRat.add_assoc b c d))
  have p3 := WRat.add_eqv_add (WRat.eqv_refl a)
               (WRat.add_eqv_add (WRat.add_comm b c) (WRat.eqv_refl d))
  have p4 := WRat.add_eqv_add (WRat.eqv_refl a) (WRat.add_assoc c b d)
  have p5 := WRat.eqv_symm (WRat.add_assoc a c (b + d))
  exact WRat.eqv_trans p1 (WRat.eqv_trans p2 (WRat.eqv_trans p3 (WRat.eqv_trans p4 p5)))

private theorem wrat_diff_sq (a b : WRat) :
    WRat.eqv ((a - b) * (a + b)) (a * a - b * b) := by
  have h1 := wrat_sub_mul a b (a + b)
  have h2 := WRat.sub_eqv_sub (WRat.mul_add_distrib a a b) (WRat.mul_add_distrib b a b)
  have h3 := WRat.eqv_trans h1 h2
  -- (a*a + a*b) - (b*a + b*b) ≈ (a*a + a*b) + (-b*a + -b*b)
  have h4 := WRat.add_eqv_add (WRat.eqv_refl (a * a + a * b)) (wrat_neg_add (b * a) (b * b))
  have hba : WRat.eqv (a * b + -(b * a)) WRat.zero :=
    WRat.eqv_trans (WRat.add_eqv_add (WRat.mul_comm a b) (WRat.eqv_refl (-(b * a))))
      (WRat.add_neg_eqv_zero (b * a))
  have hdirect : WRat.eqv ((a * a + a * b) + (-(b * a) + -(b * b))) (a * a - b * b) := by
    have s1 := WRat.add_eqv_add (WRat.eqv_refl (a * a + a * b)) (WRat.add_comm (-(b * a)) (-(b * b)))
    have s2 := wrat_add_four_swap (a * a) (a * b) (-(b * b)) (-(b * a))
    have s3 := WRat.add_eqv_add (WRat.eqv_refl (a * a + -(b * b))) hba
    have s4 := WRat.add_zero (a * a - b * b)
    exact WRat.eqv_trans s1 (WRat.eqv_trans s2 (WRat.eqv_trans s3 s4))
  exact WRat.eqv_trans h3 (WRat.eqv_trans h4 hdirect)

private theorem wrat_add_self_eqv_two_mul (x : WRat) : WRat.eqv (x + x) (WRat.ofInt 2 * x) := by
  show WRat.eqv (WRat.add x x) (WRat.mul (WRat.ofInt 2) x)
  unfold WRat.eqv WRat.add WRat.mul WRat.ofInt
  simp only [Int.natCast_mul]
  have h1 : ((1 : Nat) : Int) = 1 := rfl
  have h2 : (2 : Int) * x.num = x.num + x.num := by omega
  rw [h1, Int.one_mul, h2, Int.add_mul, Int.add_mul, Int.mul_assoc]

private theorem wrat_sq_add (a b : WRat) :
    WRat.eqv ((a + b) * (a + b)) (a * a + (WRat.ofInt 2 * (a * b) + b * b)) := by
  have h1 := WRat.add_mul_distrib a b (a + b)
  have h2 := WRat.add_eqv_add (WRat.mul_add_distrib a a b) (WRat.mul_add_distrib b a b)
  have h3 := WRat.eqv_trans h1 h2
  have h4 := WRat.add_assoc (a * a) (a * b) (b * a + b * b)
  have h5 := WRat.add_eqv_add (WRat.eqv_refl (a * a))
               (WRat.eqv_symm (WRat.add_assoc (a * b) (b * a) (b * b)))
  have h2ab : WRat.eqv (a * b + b * a) (WRat.ofInt 2 * (a * b)) :=
    WRat.eqv_trans (WRat.add_eqv_add (WRat.eqv_refl (a * b)) (WRat.mul_comm b a))
      (wrat_add_self_eqv_two_mul (a * b))
  have h6 := WRat.add_eqv_add (WRat.eqv_refl (a * a))
               (WRat.add_eqv_add h2ab (WRat.eqv_refl (b * b)))
  exact WRat.eqv_trans h3 (WRat.eqv_trans h4 (WRat.eqv_trans h5 h6))

private theorem wrat_sq_sub (a b : WRat) :
    WRat.eqv ((a - b) * (a - b)) (a * a + (-(WRat.ofInt 2 * (a * b)) + b * b)) := by
  have h1 := wrat_sq_add a (-b)
  have hnb : WRat.eqv (-b * -b) (b * b) := by
    show WRat.eqv (WRat.mul (WRat.neg b) (WRat.neg b)) (WRat.mul b b)
    unfold WRat.eqv WRat.mul WRat.neg
    simp [Int.neg_mul, Int.mul_neg]
  have h2ab : WRat.eqv (WRat.ofInt 2 * (a * -b)) (-(WRat.ofInt 2 * (a * b))) :=
    WRat.eqv_trans (WRat.mul_eqv_mul (WRat.eqv_refl (WRat.ofInt 2)) (wrat_mul_neg a b))
      (wrat_mul_neg (WRat.ofInt 2) (a * b))
  exact WRat.eqv_trans h1
    (WRat.add_eqv_add (WRat.eqv_refl (a * a)) (WRat.add_eqv_add h2ab hnb))

private theorem wrat_sq_sub_le_two_sq (a b : WRat) :
    WRat.le ((a - b) * (a - b)) (WRat.ofInt 2 * (a * a + b * b)) := by
  -- (a - b)^2 + (a + b)^2 = 2*(a^2 + b^2), and (a + b)^2 ≥ 0!
  have hsum : WRat.eqv ((a - b) * (a - b) + (a + b) * (a + b)) (WRat.ofInt 2 * (a * a + b * b)) := by
    have s1 := WRat.add_eqv_add (wrat_sq_sub a b) (wrat_sq_add a b)
    have s2 := wrat_add_four_swap (a * a) (-(WRat.ofInt 2 * (a * b)) + b * b)
                                  (a * a) (WRat.ofInt 2 * (a * b) + b * b)
    have s3mid := wrat_add_four_swap (-(WRat.ofInt 2 * (a * b))) (b * b)
                                     (WRat.ofInt 2 * (a * b)) (b * b)
    have hzero : WRat.eqv (-(WRat.ofInt 2 * (a * b)) + WRat.ofInt 2 * (a * b)) WRat.zero :=
      WRat.eqv_trans (WRat.add_comm _ _) (WRat.add_neg_eqv_zero _)
    have s4mid := WRat.eqv_trans s3mid
      (WRat.eqv_trans (WRat.add_eqv_add hzero (WRat.eqv_refl (b * b + b * b))) (WRat.zero_add _))
    have s5 := WRat.eqv_trans s1 (WRat.eqv_trans s2 (WRat.add_eqv_add (WRat.eqv_refl (a * a + a * a)) s4mid))
    have s6 := WRat.add_eqv_add (wrat_add_self_eqv_two_mul (a * a)) (wrat_add_self_eqv_two_mul (b * b))
    have s7 := WRat.eqv_symm (WRat.mul_add_distrib (WRat.ofInt 2) (a * a) (b * b))
    exact WRat.eqv_trans s5 (WRat.eqv_trans s6 s7)
  have hsq : WRat.le WRat.zero ((a + b) * (a + b)) := WRat.sq_nonneg (a + b)
  have hle := WRat.add_le_add (WRat.le_refl ((a - b) * (a - b))) hsq
  have hlhs := WRat.le_of_eqv_left (WRat.eqv_symm (WRat.add_zero ((a - b) * (a - b)))) hle
  exact WRat.le_of_eqv_right hlhs hsum

private theorem wrat_polarization_4 (a b : WRat) :
    WRat.eqv (WRat.ofInt 4 * (a * b)) ((a + b) * (a + b) - (a - b) * (a - b)) := by
  let restTerm := WRat.ofInt 2 * (a * b) + b * b + -(-(WRat.ofInt 2 * (a * b)) + b * b)
  have h1 := WRat.sub_eqv_sub (wrat_sq_add a b) (wrat_sq_sub a b)
  have h2 := WRat.add_eqv_add (WRat.eqv_refl (a * a + (WRat.ofInt 2 * (a * b) + b * b)))
               (wrat_neg_add (a * a) (-(WRat.ofInt 2 * (a * b)) + b * b))
  have h3 := wrat_add_four_swap (a * a) (WRat.ofInt 2 * (a * b) + b * b)
                                (-(a * a)) (-(-(WRat.ofInt 2 * (a * b)) + b * b))
  have h4 : WRat.eqv ((a * a + -(a * a)) + restTerm) restTerm :=
    WRat.eqv_trans (WRat.add_eqv_add (WRat.add_neg_eqv_zero (a * a)) (WRat.eqv_refl restTerm))
      (WRat.zero_add restTerm)
  have hneg2 : WRat.eqv (-(-(WRat.ofInt 2 * (a * b)) + b * b))
                        (WRat.ofInt 2 * (a * b) + -(b * b)) :=
    WRat.eqv_trans (wrat_neg_add (-(WRat.ofInt 2 * (a * b))) (b * b))
      (WRat.add_eqv_add (wrat_neg_neg (WRat.ofInt 2 * (a * b))) (WRat.eqv_refl (-(b * b))))
  have h5 := WRat.add_eqv_add (WRat.eqv_refl (WRat.ofInt 2 * (a * b) + b * b)) hneg2
  have h6 := wrat_add_four_swap (WRat.ofInt 2 * (a * b)) (b * b)
                                (WRat.ofInt 2 * (a * b)) (-(b * b))
  have h7 := WRat.eqv_trans
    (WRat.add_eqv_add (WRat.eqv_refl (WRat.ofInt 2 * (a * b) + WRat.ofInt 2 * (a * b)))
                      (WRat.add_neg_eqv_zero (b * b)))
    (WRat.add_zero (WRat.ofInt 2 * (a * b) + WRat.ofInt 2 * (a * b)))
  have h8 : WRat.eqv (WRat.ofInt 2 * (a * b) + WRat.ofInt 2 * (a * b))
                     (WRat.ofInt 4 * (a * b)) := by
    have hd := WRat.eqv_symm (WRat.add_mul_distrib (WRat.ofInt 2) (WRat.ofInt 2) (a * b))
    have h22 : WRat.eqv (WRat.ofInt 2 + WRat.ofInt 2) (WRat.ofInt 4) := by
      show WRat.eqv (WRat.add (WRat.ofInt 2) (WRat.ofInt 2)) (WRat.ofInt 4)
      unfold WRat.eqv WRat.add WRat.ofInt; decide
    exact WRat.eqv_trans hd (WRat.mul_eqv_mul h22 (WRat.eqv_refl (a * b)))
  have htot := WRat.eqv_trans h1 (WRat.eqv_trans h2 (WRat.eqv_trans h3
    (WRat.eqv_trans h4 (WRat.eqv_trans h5 (WRat.eqv_trans h6 (WRat.eqv_trans h7 h8))))))
  exact WRat.eqv_symm htot

/-- Exact finite sum `∑_{k = start}^{start + count - 1} f k` over `WRat`. -/
def wratSum : Nat → Nat → (Nat → WRat) → WRat
  | _,     0,         _ => WRat.zero
  | start, count + 1, f => f start + wratSum (start + 1) count f

private theorem wratSum_congr {s n : Nat} {f g : Nat → WRat}
    (h : ∀ k, s ≤ k → k < s + n → WRat.eqv (f k) (g k)) :
    WRat.eqv (wratSum s n f) (wratSum s n g) := by
  induction n generalizing s with
  | zero => exact WRat.eqv_refl WRat.zero
  | succ k ih =>
    unfold wratSum
    exact WRat.add_eqv_add (h s (Nat.le_refl s) (by omega))
      (ih (fun j hge hlt => h j (by omega) (by omega)))

private theorem wratSum_add (s n : Nat) (f g : Nat → WRat) :
    WRat.eqv (wratSum s n (fun k => f k + g k)) (wratSum s n f + wratSum s n g) := by
  induction n generalizing s with
  | zero => exact WRat.eqv_symm (WRat.add_zero WRat.zero)
  | succ k ih =>
    unfold wratSum
    exact WRat.eqv_trans (WRat.add_eqv_add (WRat.eqv_refl _) (ih (s + 1)))
      (wrat_add_four_swap (f s) (g s) (wratSum (s + 1) k f) (wratSum (s + 1) k g))

private theorem wratSum_neg (s n : Nat) (f : Nat → WRat) :
    WRat.eqv (wratSum s n (fun k => -f k)) (-(wratSum s n f)) := by
  induction n generalizing s with
  | zero =>
    unfold wratSum
    show WRat.eqv WRat.zero (WRat.neg WRat.zero)
    unfold WRat.eqv WRat.zero WRat.neg; rfl
  | succ k ih =>
    unfold wratSum
    exact WRat.eqv_trans (WRat.add_eqv_add (WRat.eqv_refl (-f s)) (ih (s + 1)))
      (WRat.eqv_symm (wrat_neg_add (f s) (wratSum (s + 1) k f)))

private theorem wratSum_sub (s n : Nat) (f g : Nat → WRat) :
    WRat.eqv (wratSum s n (fun k => f k - g k)) (wratSum s n f - wratSum s n g) :=
  WRat.eqv_trans (wratSum_add s n f (fun k => -g k))
    (WRat.add_eqv_add (WRat.eqv_refl _) (wratSum_neg s n g))

private theorem wratSum_mul_left (s n : Nat) (a : WRat) (f : Nat → WRat) :
    WRat.eqv (wratSum s n (fun k => a * f k)) (a * wratSum s n f) := by
  induction n generalizing s with
  | zero => exact WRat.eqv_symm (WRat.mul_zero a)
  | succ k ih =>
    unfold wratSum
    exact WRat.eqv_trans (WRat.add_eqv_add (WRat.eqv_refl (a * f s)) (ih (s + 1)))
      (WRat.eqv_symm (WRat.mul_add_distrib a (f s) (wratSum (s + 1) k f)))

private theorem wratSum_le {s n : Nat} {f g : Nat → WRat}
    (h : ∀ k, s ≤ k → k < s + n → WRat.le (f k) (g k)) :
    WRat.le (wratSum s n f) (wratSum s n g) := by
  induction n generalizing s with
  | zero => exact WRat.le_refl WRat.zero
  | succ k ih =>
    unfold wratSum
    exact WRat.add_le_add (h s (Nat.le_refl s) (by omega))
      (ih (fun j hge hlt => h j (by omega) (by omega)))

private theorem wratSum_nonneg {s n : Nat} {f : Nat → WRat}
    (h : ∀ k, s ≤ k → k < s + n → WRat.le WRat.zero (f k)) :
    WRat.le WRat.zero (wratSum s n f) := by
  induction n generalizing s with
  | zero => exact WRat.le_refl WRat.zero
  | succ k ih =>
    unfold wratSum
    have h1 := h s (Nat.le_refl s) (by omega)
    have h2 : WRat.le WRat.zero (wratSum (s + 1) k f) :=
      ih (fun j hge hlt => h j (by omega) (by omega))
    exact WRat.le_of_eqv_left (WRat.eqv_symm (WRat.add_zero WRat.zero)) (WRat.add_le_add h1 h2)

private theorem wratSum_succ_right (s n : Nat) (f : Nat → WRat) :
    WRat.eqv (wratSum s (n + 1) f) (wratSum s n f + f (s + n)) := by
  induction n generalizing s with
  | zero =>
    unfold wratSum
    exact WRat.eqv_trans (WRat.add_zero (f s)) (WRat.eqv_symm (WRat.zero_add (f (s + 0))))
  | succ k ih =>
    unfold wratSum
    have hidx : s + (k + 1) = s + 1 + k := by omega
    rw [hidx]
    have h1 := WRat.add_eqv_add (WRat.eqv_refl (f s)) (ih (s + 1))
    have h2 := WRat.eqv_symm (WRat.add_assoc (f s) (wratSum (s + 1) k f) (f (s + 1 + k)))
    exact WRat.eqv_trans h1 h2

end WRatHelpers

/-! ## 2. `Vocab.OpticsPBR`: Exact Rational Vectors, Energy-Conserving BRDF, & Kajiya Quadrature -/

namespace OpticsPBR

/-- Exact float-free rational 3D vector. -/
structure Vec3Q where
  x : WRat
  y : WRat
  z : WRat
  deriving Repr

namespace Vec3Q

def zero : Vec3Q := ⟨WRat.zero, WRat.zero, WRat.zero⟩

def add (a b : Vec3Q) : Vec3Q := ⟨a.x + b.x, a.y + b.y, a.z + b.z⟩
def sub (a b : Vec3Q) : Vec3Q := ⟨a.x - b.x, a.y - b.y, a.z - b.z⟩
def scale (k : WRat) (a : Vec3Q) : Vec3Q := ⟨k * a.x, k * a.y, k * a.z⟩
def hadamard (a b : Vec3Q) : Vec3Q := ⟨a.x * b.x, a.y * b.y, a.z * b.z⟩

def dot (a b : Vec3Q) : WRat :=
  a.x * b.x + (a.y * b.y + a.z * b.z)

def normSq (a : Vec3Q) : WRat := dot a a

def cross (a b : Vec3Q) : Vec3Q :=
  ⟨a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x⟩

theorem dot_comm (a b : Vec3Q) : WRat.eqv (dot a b) (dot b a) := by
  unfold dot
  exact WRat.add_eqv_add (WRat.mul_comm a.x b.x)
    (WRat.add_eqv_add (WRat.mul_comm a.y b.y) (WRat.mul_comm a.z b.z))

theorem normSq_nonneg (a : Vec3Q) : WRat.le WRat.zero (normSq a) := by
  unfold normSq dot
  have h1 := WRat.sq_nonneg a.x
  have h2 := WRat.sq_nonneg a.y
  have h3 := WRat.sq_nonneg a.z
  have h23 := WRat.le_of_eqv_left (WRat.eqv_symm (WRat.add_zero WRat.zero)) (WRat.add_le_add h2 h3)
  exact WRat.le_of_eqv_left (WRat.eqv_symm (WRat.add_zero WRat.zero)) (WRat.add_le_add h1 h23)

end Vec3Q

/-- Exact natural-exponent rational power `x^n`. -/
def wratPow (x : WRat) : Nat → WRat
  | 0     => WRat.one
  | n + 1 => x * wratPow x n

theorem wratPow_nonneg {x : WRat} (hx : WRat.le WRat.zero x) (n : Nat) :
    WRat.le WRat.zero (wratPow x n) := by
  induction n with
  | zero => unfold wratPow WRat.le WRat.zero WRat.one; decide
  | succ k ih =>
    unfold wratPow
    exact WRat.mul_nonneg hx ih

theorem wratPow_le_one {x : WRat} (h0 : WRat.le WRat.zero x) (h1 : WRat.le x WRat.one) (n : Nat) :
    WRat.le (wratPow x n) WRat.one := by
  induction n with
  | zero => exact WRat.le_refl WRat.one
  | succ k ih =>
    unfold wratPow
    have hm1 := WRat.mul_le_mul_of_nonneg_left h0 ih
    have hm2 := WRat.le_of_eqv_right hm1 (WRat.mul_one x)
    exact WRat.le_trans hm2 h1

/-- Physically admissible Lambertian + specular PBR material (`ρ_d ≥ 0, ρ_s ≥ 0, ρ_d + ρ_s ≤ 1`). -/
structure PBRMaterial where
  diffuseAlbedo  : WRat
  specularAlbedo : WRat
  shininess      : Nat
  diffuseNonneg  : WRat.le WRat.zero diffuseAlbedo
  specularNonneg : WRat.le WRat.zero specularAlbedo
  energyBound    : WRat.le (diffuseAlbedo + specularAlbedo) WRat.one

/-- Combined Lambertian diffuse + Blinn-Phong normalized specular cosine-weighted reflectance. -/
def brdfReflectance (mat : PBRMaterial) (cosThetaI cosThetaH : WRat) : WRat :=
  (mat.diffuseAlbedo + mat.specularAlbedo * wratPow cosThetaH mat.shininess) * cosThetaI

/-- Outgoing radiance produced by `mat` under incoming irradiance `L_in`. -/
def outgoingRadiance (mat : PBRMaterial) (cosThetaI cosThetaH L_in : WRat) : WRat :=
  brdfReflectance mat cosThetaI cosThetaH * L_in

/-- Proved PBR energy conservation theorem:
    for ANY physically admissible material (`ρ_d + ρ_s ≤ 1`), ANY cosine angles
    `0 ≤ cosThetaI, cosThetaH ≤ 1`, and ANY nonnegative incoming irradiance `L_in ≥ 0`,
    outgoing radiance is nonnegative AND strictly bounded by incoming irradiance (`L_out ≤ L_in`)! -/
theorem brdf_energy_conserving (mat : PBRMaterial) (cosThetaI cosThetaH L_in : WRat)
    (hi0 : WRat.le WRat.zero cosThetaI) (hi1 : WRat.le cosThetaI WRat.one)
    (hh0 : WRat.le WRat.zero cosThetaH) (hh1 : WRat.le cosThetaH WRat.one)
    (hLin : WRat.le WRat.zero L_in) :
    WRat.le WRat.zero (outgoingRadiance mat cosThetaI cosThetaH L_in) ∧
    WRat.le (outgoingRadiance mat cosThetaI cosThetaH L_in) L_in := by
  have hpow0 : WRat.le WRat.zero (wratPow cosThetaH mat.shininess) := wratPow_nonneg hh0 mat.shininess
  have hpow1 : WRat.le (wratPow cosThetaH mat.shininess) WRat.one := wratPow_le_one hh0 hh1 mat.shininess
  have hspec0 : WRat.le WRat.zero (mat.specularAlbedo * wratPow cosThetaH mat.shininess) :=
    WRat.mul_nonneg mat.specularNonneg hpow0
  have hspecLe : WRat.le (mat.specularAlbedo * wratPow cosThetaH mat.shininess) mat.specularAlbedo :=
    WRat.le_of_eqv_right (WRat.mul_le_mul_of_nonneg_left mat.specularNonneg hpow1)
      (WRat.mul_one mat.specularAlbedo)
  have hsum0 : WRat.le WRat.zero (mat.diffuseAlbedo + mat.specularAlbedo * wratPow cosThetaH mat.shininess) :=
    WRat.le_of_eqv_left (WRat.eqv_symm (WRat.add_zero WRat.zero))
      (WRat.add_le_add mat.diffuseNonneg hspec0)
  have hsumLe1 : WRat.le (mat.diffuseAlbedo + mat.specularAlbedo * wratPow cosThetaH mat.shininess) WRat.one :=
    WRat.le_trans (WRat.add_le_add (WRat.le_refl mat.diffuseAlbedo) hspecLe) mat.energyBound
  have href0 : WRat.le WRat.zero (brdfReflectance mat cosThetaI cosThetaH) :=
    WRat.mul_nonneg hsum0 hi0
  have hrefLe1 : WRat.le (brdfReflectance mat cosThetaI cosThetaH) WRat.one := by
    unfold brdfReflectance
    have hstep1 := WRat.mul_le_mul_of_nonneg_right hi0 hsumLe1
    have hstep2 := WRat.le_of_eqv_right hstep1 (WRat.one_mul cosThetaI)
    exact WRat.le_trans hstep2 hi1
  refine ⟨WRat.mul_nonneg href0 hLin, ?_⟩
  unfold outgoingRadiance
  exact WRat.le_of_eqv_right (WRat.mul_le_mul_of_nonneg_right hLin hrefLe1) (WRat.one_mul L_in)

/-- Single discrete hemisphere quadrature sample for Kajiya's Rendering Equation. -/
structure LightSample where
  incomingRadiance : WRat
  cosThetaI        : WRat
  cosThetaH        : WRat
  quadWeight       : WRat
  deriving Repr

/-- Discrete Kajiya Rendering Equation quadrature:
    `L_o = L_e + ∑_{s ∈ samples} w_s * f_r(s) * cos(θ_i) * L_i(s)`. -/
def kajiyaRadiance (emission : WRat) (mat : PBRMaterial) (samples : List LightSample) : WRat :=
  emission + samples.foldr
    (fun s acc => s.quadWeight * outgoingRadiance mat s.cosThetaI s.cosThetaH s.incomingRadiance + acc)
    WRat.zero

/-- Sum of quadrature weights over a sample list. -/
def totalQuadWeight (samples : List LightSample) : WRat :=
  samples.foldr (fun s acc => s.quadWeight + acc) WRat.zero

/-- Admissibility of a single light sample with upper irradiance bound `maxIrr`. -/
def ValidLightSample (maxIrr : WRat) (s : LightSample) : Prop :=
  WRat.le WRat.zero s.cosThetaI ∧ WRat.le s.cosThetaI WRat.one ∧
  WRat.le WRat.zero s.cosThetaH ∧ WRat.le s.cosThetaH WRat.one ∧
  WRat.le WRat.zero s.quadWeight ∧
  WRat.le WRat.zero s.incomingRadiance ∧ WRat.le s.incomingRadiance maxIrr

private theorem kajiyaQuadSum_le (mat : PBRMaterial) (maxIrr : WRat) (samples : List LightSample)
    (hvalid : ∀ s ∈ samples, ValidLightSample maxIrr s) :
    WRat.le
      (samples.foldr
        (fun s acc => s.quadWeight * outgoingRadiance mat s.cosThetaI s.cosThetaH s.incomingRadiance + acc)
        WRat.zero)
      (totalQuadWeight samples * maxIrr) := by
  induction samples with
  | nil =>
    simp only [List.foldr_nil, totalQuadWeight]
    exact WRat.le_of_eqv (WRat.eqv_symm (WRat.zero_mul maxIrr))
  | cons s rest ih =>
    have hs := hvalid s (List.Mem.head rest)
    have hrest := ih (fun x hx => hvalid x (List.Mem.tail s hx))
    obtain ⟨hi0, hi1, hh0, hh1, hw0, hL0, hLmax⟩ := hs
    have ⟨_, houtLe⟩ := brdf_energy_conserving mat s.cosThetaI s.cosThetaH s.incomingRadiance
                          hi0 hi1 hh0 hh1 hL0
    have hterm : WRat.le (s.quadWeight * outgoingRadiance mat s.cosThetaI s.cosThetaH s.incomingRadiance)
                         (s.quadWeight * maxIrr) :=
      WRat.mul_le_mul_of_nonneg_left hw0 (WRat.le_trans houtLe hLmax)
    simp only [List.foldr_cons, totalQuadWeight]
    have hsum := WRat.add_le_add hterm hrest
    exact WRat.le_of_eqv_right hsum
      (WRat.eqv_symm (WRat.add_mul_distrib s.quadWeight (totalQuadWeight rest) maxIrr))

/-- Proved global Kajiya Rendering Equation energy bound:
    under normalized hemisphere quadrature (`∑ w_s ≤ 1`), total radiance never exceeds
    `emission + maxIrradiance`. -/
theorem kajiyaRadiance_energy_bound (emission maxIrr : WRat) (mat : PBRMaterial)
    (samples : List LightSample)
    (hmax : WRat.le WRat.zero maxIrr)
    (hw : WRat.le (totalQuadWeight samples) WRat.one)
    (hvalid : ∀ s ∈ samples, ValidLightSample maxIrr s) :
    WRat.le (kajiyaRadiance emission mat samples) (emission + maxIrr) := by
  unfold kajiyaRadiance
  have h1 := kajiyaQuadSum_le mat maxIrr samples hvalid
  have h2 := WRat.le_of_eqv_right (WRat.mul_le_mul_of_nonneg_right hmax hw) (WRat.one_mul maxIrr)
  exact WRat.add_le_add (WRat.le_refl emission) (WRat.le_trans h1 h2)

/-- `Real ± eps` Monte Carlo radiance error bound predicate (`|estimate - exact| ≤ eps`). -/
def MonteCarloRadianceBound (estimate exactRadiance eps : WRat) : Prop :=
  RealBound estimate exactRadiance eps

/-- Exact Monte Carlo estimator averaging error preservation:
    if every sample estimate in a non-empty batch satisfies `|est_i - exact| ≤ eps`,
    then their exact rational average also satisfies `|avg - exact| ≤ eps`! -/
theorem mc_average_error_bound (estimates : List WRat) (exact eps : WRat)
    (hne : estimates.length > 0)
    (heps : WRat.le WRat.zero eps)
    (hall : ∀ e ∈ estimates, MonteCarloRadianceBound e exact eps) :
    let sumEst := estimates.foldr (· + ·) WRat.zero
    let invN : WRat := ⟨1, estimates.length, hne⟩
    MonteCarloRadianceBound (invN * sumEst) exact eps := by
  dsimp only
  let invN : WRat := ⟨1, estimates.length, hne⟩
  have hsumBound : RealBound (estimates.foldr (· + ·) WRat.zero)
                             (WRat.ofNat estimates.length * exact)
                             (WRat.ofNat estimates.length * eps) := by
    induction estimates with
    | nil => simp at hne
    | cons e rest ih =>
      have he := hall e (List.Mem.head rest)
      cases rest with
      | nil =>
        simp only [List.foldr_cons, List.foldr_nil, List.length_singleton]
        have h1 : WRat.eqv (e + WRat.zero) e := WRat.add_zero e
        have h2 : WRat.eqv (WRat.ofNat 1 * exact) exact := WRat.one_mul exact
        have h3 : WRat.eqv (WRat.ofNat 1 * eps) eps := WRat.one_mul eps
        refine ⟨WRat.le_of_eqv_right he.1 (WRat.eqv_symm h3), ?_⟩
        have hdiff := WRat.sub_eqv_sub h1 h2
        exact WRat.le_of_eqv_left (WRat.abs_eqv_of_eqv hdiff)
          (WRat.le_of_eqv_right he.2 (WRat.eqv_symm h3))
      | cons e2 rest2 =>
        have hrest := ih (by simp) (fun x hx => hall x (List.Mem.tail e hx))
        have hadd := RealBound.add he hrest
        simp only [List.foldr_cons, List.length_cons] at hadd ⊢
        have hsucc : ∀ (m : Nat) (v : WRat),
            WRat.eqv (v + WRat.ofNat m * v) (WRat.ofNat (m + 1) * v) := by
          intro m v
          have h1 := WRat.add_eqv_add (WRat.eqv_symm (WRat.one_mul v)) (WRat.eqv_refl (WRat.ofNat m * v))
          have h2 := WRat.eqv_symm (WRat.add_mul_distrib WRat.one (WRat.ofNat m) v)
          have h1m : WRat.eqv (WRat.one + WRat.ofNat m) (WRat.ofNat (m + 1)) := by
            show WRat.eqv (WRat.add WRat.one (WRat.ofNat m)) (WRat.ofNat (m + 1))
            unfold WRat.eqv WRat.add WRat.one WRat.ofNat; simp; omega
          exact WRat.eqv_trans h1 (WRat.eqv_trans h2 (WRat.mul_eqv_mul h1m (WRat.eqv_refl v)))
        refine ⟨WRat.le_of_eqv_right hadd.1 (hsucc (rest2.length + 1) eps), ?_⟩
        have hdiff := WRat.sub_eqv_sub
          (WRat.eqv_refl (e + (e2 + rest2.foldr (· + ·) WRat.zero)))
          (hsucc (rest2.length + 1) exact)
        exact WRat.le_of_eqv_left (WRat.abs_eqv_of_eqv (WRat.eqv_symm hdiff))
          (WRat.le_of_eqv_right hadd.2 (hsucc (rest2.length + 1) eps))
  have hscaled := RealBound.scale invN hsumBound
  have hinvMul : WRat.eqv (invN * WRat.ofNat estimates.length) WRat.one := by
    show WRat.eqv (WRat.mul ⟨1, estimates.length, hne⟩ (WRat.ofNat estimates.length)) WRat.one
    unfold WRat.eqv WRat.mul WRat.ofNat WRat.one; simp
  have habsInv : WRat.eqv (WRat.abs invN) invN := by
    unfold WRat.eqv WRat.abs invN; rfl
  have hexactEq : WRat.eqv (invN * (WRat.ofNat estimates.length * exact)) exact :=
    WRat.eqv_trans (WRat.eqv_symm (WRat.mul_assoc invN (WRat.ofNat estimates.length) exact))
      (WRat.eqv_trans (WRat.mul_eqv_mul hinvMul (WRat.eqv_refl exact)) (WRat.one_mul exact))
  have hepsEq : WRat.eqv (WRat.abs invN * (WRat.ofNat estimates.length * eps)) eps :=
    WRat.eqv_trans (WRat.mul_eqv_mul habsInv (WRat.eqv_refl (WRat.ofNat estimates.length * eps)))
      (WRat.eqv_trans (WRat.eqv_symm (WRat.mul_assoc invN (WRat.ofNat estimates.length) eps))
        (WRat.eqv_trans (WRat.mul_eqv_mul hinvMul (WRat.eqv_refl eps)) (WRat.one_mul eps)))
  refine ⟨heps, ?_⟩
  have hdiff := WRat.sub_eqv_sub (WRat.eqv_refl (invN * estimates.foldr (· + ·) WRat.zero)) hexactEq
  exact WRat.le_of_eqv_left (WRat.abs_eqv_of_eqv (WRat.eqv_symm hdiff))
    (WRat.le_of_eqv_right hscaled.2 hepsEq)

end OpticsPBR

/-! ## 3. `Vocab.Acoustics`: Exact 1D Finite-Difference Wave Equation & CFL Energy Stability -/

namespace Acoustics

/-- Zero Dirichlet boundary condition on a 1D acoustic domain with interior nodes `1 .. N`
    (boundary endpoints `0` and `≥ N + 1` vanish). -/
def ZeroBoundary (N : Nat) (f : Nat → WRat) : Prop :=
  WRat.eqv (f 0) WRat.zero ∧ ∀ i, i > N → WRat.eqv (f i) WRat.zero

/-- Discrete 1D spatial Laplacian `Δf[i] = f[i+1] - 2 f[i] + f[i-1]`. -/
def laplacian1D (f : Nat → WRat) (i : Nat) : WRat :=
  (f (i + 1) - f i) - (f i - f (i - 1))

/-- Exact 1D finite-difference wave equation step:
    `p[t+1][i] = 2 p[t][i] - p[t-1][i] + c^2 * Δp[t][i]` for interior `1 ≤ i ≤ N`,
    and `0` on Dirichlet boundaries. -/
def waveStep1D (N : Nat) (c : WRat) (u v : Nat → WRat) : Nat → WRat :=
  fun i =>
    if 1 ≤ i ∧ i ≤ N then
      (WRat.ofInt 2 * u i - v i) + (c * c) * laplacian1D u i
    else
      WRat.zero

/-- Fixed-point scaled parameter bundle (`Fixed scale`) lifting cleanly into exact `WRat`. -/
structure FixedWaveParams (scale : Nat) where
  gridPoints : Nat
  courant    : Fixed scale
  scalePos   : scale > 0
  cflNonneg  : 0 ≤ courant.raw
  cflLeOne   : courant.raw ≤ (scale : Int)

theorem FixedWaveParams.cfl_wrat_bounds {scale : Nat} (p : FixedWaveParams scale) :
    WRat.le WRat.zero (p.courant.toWRat p.scalePos) ∧
    WRat.le (p.courant.toWRat p.scalePos) WRat.one := by
  constructor
  · rw [WRat.zero_le_iff]; exact p.cflNonneg
  · rw [WRat.le_one_iff]; exact p.cflLeOne

theorem waveStep1D_zeroBoundary (N : Nat) (c : WRat) (u v : Nat → WRat) :
    ZeroBoundary N (waveStep1D N c u v) := by
  constructor
  · unfold waveStep1D; simp; exact WRat.eqv_refl WRat.zero
  · intro i hi
    unfold waveStep1D
    have hnot : ¬ (1 ≤ i ∧ i ≤ N) := by omega
    simp [hnot]
    exact WRat.eqv_refl WRat.zero

/-- Iterate consecutive wave time-slice pairs `(p[t], p[t-1])` starting from `(p1, p0)`. -/
def wavePairAt (N : Nat) (c : WRat) (p1 p0 : Nat → WRat) : Nat → (Nat → WRat) × (Nat → WRat)
  | 0     => (p1, p0)
  | t + 1 =>
    let (u, v) := wavePairAt N c p1 p0 t
    (waveStep1D N c u v, u)

/-- Exact discrete leapfrog wave energy functional:
    `E(u, v) = ∑_{i=1..N} (u_i - v_i)^2 + c^2 * ∑_{j=0..N} (u_{j+1} - u_j)(v_{j+1} - v_j)`. -/
def waveEnergy (N : Nat) (c : WRat) (u v : Nat → WRat) : WRat :=
  wratSum 1 N (fun i => (u i - v i) * (u i - v i)) +
  (c * c) * wratSum 0 (N + 1) (fun j => (u (j + 1) - u j) * (v (j + 1) - v j))

/-- Kinetic velocity energy `∑_{i=1..N} (u_i - v_i)^2`. -/
def waveKinetic (N : Nat) (u v : Nat → WRat) : WRat :=
  wratSum 1 N (fun i => (u i - v i) * (u i - v i))

/-- Midpoint spatial gradient energy `∑_{j=0..N} ((u_{j+1}+v_{j+1}) - (u_j+v_j))^2`. -/
def waveGradEnergy (N : Nat) (u v : Nat → WRat) : WRat :=
  wratSum 0 (N + 1) (fun j => ((u (j + 1) + v (j + 1)) - (u j + v j)) *
                               ((u (j + 1) + v (j + 1)) - (u j + v j)))

/-- Exact discrete summation-by-parts identity with boundary terms:
    `∑_{i=1..n} Δu[i] * g[i] + ∑_{j=0..n-1} (u[j+1] - u[j])(g[j+1] - g[j])`
    `≈ (u[n+1] - u[n]) * g[n] - (u[1] - u[0]) * g[0]`. -/
private theorem summation_by_parts_aux (u g : Nat → WRat) (n : Nat) :
    WRat.eqv
      (wratSum 1 n (fun i => laplacian1D u i * g i) +
       wratSum 0 n (fun j => (u (j + 1) - u j) * (g (j + 1) - g j)))
      ((u (n + 1) - u n) * g n - (u 1 - u 0) * g 0) := by
  induction n with
  | zero =>
    unfold wratSum
    exact WRat.eqv_trans (WRat.add_zero WRat.zero)
      (WRat.eqv_symm (WRat.sub_self_eqv_zero ((u 1 - u 0) * g 0)))
  | succ k ih =>
    have hS := wratSum_succ_right 1 k (fun i => laplacian1D u i * g i)
    have hT := wratSum_succ_right 0 k (fun j => (u (j + 1) - u j) * (g (j + 1) - g j))
    have hidx1 : 1 + k = k + 1 := by omega
    have hidx0 : 0 + k = k := by omega
    rw [hidx1] at hS
    rw [hidx0] at hT
    have hstep1 := WRat.add_eqv_add hS hT
    have hstep2 := wrat_add_four_swap
      (wratSum 1 k (fun i => laplacian1D u i * g i)) (laplacian1D u (k + 1) * g (k + 1))
      (wratSum 0 k (fun j => (u (j + 1) - u j) * (g (j + 1) - g j)))
      ((u (k + 1) - u k) * (g (k + 1) - g k))
    -- Simplify the newly added pair using `wrat_add_cancel_mid`!
    have hpair : WRat.eqv
        (laplacian1D u (k + 1) * g (k + 1) + (u (k + 1) - u k) * (g (k + 1) - g k))
        ((u (k + 2) - u (k + 1)) * g (k + 1) - (u (k + 1) - u k) * g k) := by
      unfold laplacian1D
      have hsubNat : k + 1 - 1 = k := by omega
      rw [hsubNat]
      have ha := wrat_sub_mul (u (k + 2) - u (k + 1)) (u (k + 1) - u k) (g (k + 1))
      have hb := wrat_mul_sub (u (k + 1) - u k) (g (k + 1)) (g k)
      exact WRat.eqv_trans (WRat.add_eqv_add ha hb)
        (wrat_add_cancel_mid ((u (k + 2) - u (k + 1)) * g (k + 1))
                             ((u (k + 1) - u k) * g (k + 1))
                             ((u (k + 1) - u k) * g k))
    have hcomb := WRat.add_eqv_add ih hpair
    have hcancel := WRat.eqv_trans (WRat.add_comm _ _)
      (wrat_add_cancel_mid ((u (k + 2) - u (k + 1)) * g (k + 1))
                           ((u (k + 1) - u k) * g k)
                           ((u 1 - u 0) * g 0))
    exact WRat.eqv_trans hstep1 (WRat.eqv_trans hstep2 (WRat.eqv_trans hcomb hcancel))

/-- Zero-boundary summation by parts:
    `∑_{i=1..N} Δu[i] * g[i] ≈ - ∑_{j=0..N} (u[j+1] - u[j])(g[j+1] - g[j])`. -/
private theorem summation_by_parts_zero (N : Nat) (u g : Nat → WRat)
    (hg0 : WRat.eqv (g 0) WRat.zero) (hgN1 : WRat.eqv (g (N + 1)) WRat.zero) :
    WRat.eqv
      (wratSum 1 N (fun i => laplacian1D u i * g i))
      (-(wratSum 0 (N + 1) (fun j => (u (j + 1) - u j) * (g (j + 1) - g j)))) := by
  have hT := wratSum_succ_right 0 N (fun j => (u (j + 1) - u j) * (g (j + 1) - g j))
  have h0N : 0 + N = N := by omega
  rw [h0N] at hT
  have haux := summation_by_parts_aux u g N
  have hsumZero : WRat.eqv
      (wratSum 1 N (fun i => laplacian1D u i * g i) +
       wratSum 0 (N + 1) (fun j => (u (j + 1) - u j) * (g (j + 1) - g j)))
      WRat.zero := by
    have s1 := WRat.add_eqv_add (WRat.eqv_refl (wratSum 1 N (fun i => laplacian1D u i * g i))) hT
    have s2 := WRat.eqv_symm (WRat.add_assoc
      (wratSum 1 N (fun i => laplacian1D u i * g i))
      (wratSum 0 N (fun j => (u (j + 1) - u j) * (g (j + 1) - g j)))
      ((u (N + 1) - u N) * (g (N + 1) - g N)))
    have s3 := WRat.add_eqv_add haux (wrat_mul_sub (u (N + 1) - u N) (g (N + 1)) (g N))
    have s4 := WRat.eqv_trans (WRat.add_comm _ _)
      (wrat_add_cancel_mid ((u (N + 1) - u N) * g (N + 1))
                           ((u (N + 1) - u N) * g N)
                           ((u 1 - u 0) * g 0))
    have hz1 : WRat.eqv ((u (N + 1) - u N) * g (N + 1)) WRat.zero :=
      WRat.eqv_trans (WRat.mul_eqv_mul (WRat.eqv_refl _) hgN1) (WRat.mul_zero _)
    have hz2 : WRat.eqv ((u 1 - u 0) * g 0) WRat.zero :=
      WRat.eqv_trans (WRat.mul_eqv_mul (WRat.eqv_refl _) hg0) (WRat.mul_zero _)
    have s5 : WRat.eqv ((u (N + 1) - u N) * g (N + 1) - (u 1 - u 0) * g 0) WRat.zero :=
      WRat.eqv_trans (WRat.sub_eqv_sub hz1 hz2) (WRat.sub_self_eqv_zero WRat.zero)
    exact WRat.eqv_trans s1 (WRat.eqv_trans s2 (WRat.eqv_trans s3 (WRat.eqv_trans s4 s5)))
  -- If A + B ≈ 0 then A ≈ -B!
  have hcancel : ∀ A B : WRat, WRat.eqv (A + B) WRat.zero → WRat.eqv A (-B) := by
    intro A B h
    have p1 := WRat.add_eqv_add h (WRat.eqv_refl (-B))
    have p2 := WRat.zero_add (-B)
    have p3 := WRat.add_assoc A B (-B)
    have p4 := WRat.eqv_trans (WRat.add_eqv_add (WRat.eqv_refl A) (WRat.add_neg_eqv_zero B))
                 (WRat.add_zero A)
    exact WRat.eqv_trans (WRat.eqv_symm p4) (WRat.eqv_trans (WRat.eqv_symm p3) (WRat.eqv_trans p1 p2))
  exact hcancel _ _ hsumZero

/-- Exact single-step discrete wave energy conservation:
    `waveEnergy N c (waveStep1D N c u v) u ≈ waveEnergy N c u v`. -/
theorem waveEnergy_conserved (N : Nat) (c : WRat) (u v : Nat → WRat)
    (hvB : ZeroBoundary N v) :
    WRat.eqv (waveEnergy N c (waveStep1D N c u v) u) (waveEnergy N c u v) := by
  let w := waveStep1D N c u v
  let g := fun i => w i - v i
  have hwB : ZeroBoundary N w := waveStep1D_zeroBoundary N c u v
  have hg0 : WRat.eqv (g 0) WRat.zero :=
    WRat.eqv_trans (WRat.sub_eqv_sub hwB.1 hvB.1) (WRat.sub_self_eqv_zero WRat.zero)
  have hgN1 : WRat.eqv (g (N + 1)) WRat.zero :=
    WRat.eqv_trans (WRat.sub_eqv_sub (hwB.2 (N + 1) (by omega)) (hvB.2 (N + 1) (by omega)))
      (WRat.sub_self_eqv_zero WRat.zero)
  -- Pointwise leapfrog identity for interior `1 ≤ i ≤ N`:
  -- `(w i - u i)^2 - (u i - v i)^2 ≈ (c*c) * (laplacian1D u i * (w i - v i))`
  have hpoint : ∀ i, 1 ≤ i → i < 1 + N →
      WRat.eqv ((w i - u i) * (w i - u i) - (u i - v i) * (u i - v i))
               ((c * c) * (laplacian1D u i * g i)) := by
    intro i hi1 hiN
    have hin : 1 ≤ i ∧ i ≤ N := ⟨hi1, by omega⟩
    have hwEq : w i = (WRat.ofInt 2 * u i - v i) + (c * c) * laplacian1D u i := by
      unfold w waveStep1D; simp [hin]
    -- `(w i - u i) - (u i - v i) ≈ (c*c) * laplacian1D u i`
    have hdiff : WRat.eqv ((w i - u i) - (u i - v i)) ((c * c) * laplacian1D u i) := by
      rw [hwEq]
      show WRat.eqv
        (WRat.add (WRat.add (WRat.add (WRat.add (WRat.mul (WRat.ofInt 2) (u i)) (WRat.neg (v i)))
                                      (WRat.mul (c * c) (laplacian1D u i)))
                            (WRat.neg (u i)))
                  (WRat.neg (WRat.add (u i) (WRat.neg (v i)))))
        (WRat.mul (c * c) (laplacian1D u i))
      -- Use algebraic rewriting cleanly!
      have h2u : WRat.eqv (WRat.ofInt 2 * u i) (u i + u i) :=
        WRat.eqv_symm (wrat_add_self_eqv_two_mul (u i))
      have h1 : WRat.eqv ((WRat.ofInt 2 * u i - v i) - u i) (u i - v i) := by
        have a1 := WRat.add_eqv_add (WRat.add_eqv_add h2u (WRat.eqv_refl (-v i))) (WRat.eqv_refl (-u i))
        have a2 := WRat.add_assoc (u i) (u i) (-v i)
        have a3 := WRat.add_eqv_add a2 (WRat.eqv_refl (-u i))
        have a4 := WRat.add_assoc (u i) (u i + -v i) (-u i)
        have a5 := WRat.add_eqv_add (WRat.eqv_refl (u i)) (WRat.add_comm (u i + -v i) (-u i))
        have a6 := WRat.add_eqv_add (WRat.eqv_refl (u i)) (WRat.eqv_symm (WRat.add_assoc (-u i) (u i) (-v i)))
        have a7 := WRat.add_eqv_add (WRat.eqv_refl (u i))
                     (WRat.eqv_trans (WRat.add_eqv_add (WRat.eqv_trans (WRat.add_comm _ _) (WRat.add_neg_eqv_zero (u i)))
                                                       (WRat.eqv_refl (-v i)))
                                     (WRat.zero_add (-v i)))
        exact WRat.eqv_trans a1 (WRat.eqv_trans a3 (WRat.eqv_trans a4 (WRat.eqv_trans a5 (WRat.eqv_trans a6 a7))))
      -- Now `((A + X) - u i) - (u i - v i) ≈ X` where `A = 2u - v`, `A - u ≈ u - v`:
      have hswap : ∀ A X B : WRat, WRat.eqv ((A + X) - B) ((A - B) + X) := by
        intro A X B
        have q1 := WRat.add_assoc A X (-B)
        have q2 := WRat.add_eqv_add (WRat.eqv_refl A) (WRat.add_comm X (-B))
        have q3 := WRat.eqv_symm (WRat.add_assoc A (-B) X)
        exact WRat.eqv_trans q1 (WRat.eqv_trans q2 q3)
      have h2 := WRat.eqv_trans (hswap (WRat.ofInt 2 * u i - v i) ((c * c) * laplacian1D u i) (u i))
                   (WRat.add_eqv_add h1 (WRat.eqv_refl _))
      have h3 := WRat.eqv_trans (WRat.add_eqv_add h2 (WRat.eqv_refl (-(u i - v i))))
                   (hswap (u i - v i) ((c * c) * laplacian1D u i) (u i - v i))
      have h4 := WRat.eqv_trans h3
                   (WRat.eqv_trans (WRat.add_eqv_add (WRat.sub_self_eqv_zero _) (WRat.eqv_refl _))
                                   (WRat.zero_add _))
      exact h4
    -- `(w i - u i) + (u i - v i) ≈ w i - v i = g i`
    have hsum : WRat.eqv ((w i - u i) + (u i - v i)) (g i) :=
      wrat_add_cancel_mid (w i) (u i) (v i)
    -- Combine via `wrat_diff_sq`:
    have hsq := WRat.eqv_symm (wrat_diff_sq (w i - u i) (u i - v i))
    have hmul := WRat.mul_eqv_mul hdiff hsum
    exact WRat.eqv_trans hsq (WRat.eqv_trans hmul (WRat.mul_assoc (c * c) (laplacian1D u i) (g i)))
  -- Sum over `i = 1 .. N`
  have hsumKin : WRat.eqv
      (wratSum 1 N (fun i => (w i - u i) * (w i - u i)) -
       wratSum 1 N (fun i => (u i - v i) * (u i - v i)))
      ((c * c) * wratSum 1 N (fun i => laplacian1D u i * g i)) :=
    WRat.eqv_trans (WRat.eqv_symm (wratSum_sub 1 N (fun i => (w i - u i) * (w i - u i))
                                                   (fun i => (u i - v i) * (u i - v i))))
      (WRat.eqv_trans (wratSum_congr hpoint)
        (wratSum_mul_left 1 N (c * c) (fun i => laplacian1D u i * g i)))
  -- Apply summation by parts to the RHS
  have hsbp := summation_by_parts_zero N u g hg0 hgN1
  -- Expand `(u(j+1)-u j)*(g(j+1)-g j) ≈ (u(j+1)-u j)*(w(j+1)-w j) - (u(j+1)-u j)*(v(j+1)-v j)`
  have hgradSplit : WRat.eqv
      (wratSum 0 (N + 1) (fun j => (u (j + 1) - u j) * (g (j + 1) - g j)))
      (wratSum 0 (N + 1) (fun j => (w (j + 1) - w j) * (u (j + 1) - u j)) -
       wratSum 0 (N + 1) (fun j => (u (j + 1) - u j) * (v (j + 1) - v j))) := by
    have hpt : ∀ j, 0 ≤ j → j < 0 + (N + 1) →
        WRat.eqv ((u (j + 1) - u j) * (g (j + 1) - g j))
                 ((w (j + 1) - w j) * (u (j + 1) - u j) - (u (j + 1) - u j) * (v (j + 1) - v j)) := by
      intro j _ _
      have hgDiff : WRat.eqv (g (j + 1) - g j) ((w (j + 1) - w j) - (v (j + 1) - v j)) := by
        unfold g
        have p1 := WRat.add_eqv_add (WRat.eqv_refl (w (j + 1) + -v (j + 1))) (wrat_neg_add (w j) (-v j))
        have p2 := WRat.add_eqv_add (WRat.eqv_refl (w (j + 1) + -v (j + 1)))
                     (WRat.add_eqv_add (WRat.eqv_refl (-w j)) (wrat_neg_neg (v j)))
        have p3 := wrat_add_four_swap (w (j + 1)) (-v (j + 1)) (-w j) (v j)
        have p4 := WRat.add_eqv_add (WRat.eqv_refl (w (j + 1) - w j))
                     (WRat.eqv_symm (WRat.eqv_trans (wrat_neg_add (v (j + 1)) (-v j))
                       (WRat.add_eqv_add (WRat.eqv_refl (-v (j + 1))) (wrat_neg_neg (v j)))))
        exact WRat.eqv_trans p1 (WRat.eqv_trans p2 (WRat.eqv_trans p3 p4))
      have hm1 := WRat.mul_eqv_mul (WRat.eqv_refl (u (j + 1) - u j)) hgDiff
      have hm2 := wrat_mul_sub (u (j + 1) - u j) (w (j + 1) - w j) (v (j + 1) - v j)
      have hm3 := WRat.sub_eqv_sub (WRat.mul_comm (u (j + 1) - u j) (w (j + 1) - w j))
                                   (WRat.eqv_refl ((u (j + 1) - u j) * (v (j + 1) - v j)))
      exact WRat.eqv_trans hm1 (WRat.eqv_trans hm2 hm3)
    exact WRat.eqv_trans (wratSum_congr hpt) (wratSum_sub 0 (N + 1) _ _)
  -- Put everything together: `(K1 - K0) ≈ -(c^2 * (P1 - P0))` implies `K1 + c^2*P1 ≈ K0 + c^2*P0`!
  have hcombine : WRat.eqv
      (wratSum 1 N (fun i => (w i - u i) * (w i - u i)) -
       wratSum 1 N (fun i => (u i - v i) * (u i - v i)))
      (-((c * c) * wratSum 0 (N + 1) (fun j => (w (j + 1) - w j) * (u (j + 1) - u j)) -
         (c * c) * wratSum 0 (N + 1) (fun j => (u (j + 1) - u j) * (v (j + 1) - v j)))) := by
    have s1 := WRat.eqv_trans hsumKin (WRat.mul_eqv_mul (WRat.eqv_refl (c * c)) hsbp)
    have s2 := wrat_mul_neg (c * c) (wratSum 0 (N + 1) (fun j => (u (j + 1) - u j) * (g (j + 1) - g j)))
    have s3 := WRat.neg_eqv_neg (WRat.eqv_trans (WRat.mul_eqv_mul (WRat.eqv_refl (c * c)) hgradSplit)
                                                (wrat_mul_sub (c * c) _ _))
    exact WRat.eqv_trans s1 (WRat.eqv_trans s2 s3)
  -- Final algebraic rearrangement: `K1 - K0 ≈ -(Q1 - Q0)` → `K1 + Q1 ≈ K0 + Q0`
  have hrearr : ∀ K1 K0 Q1 Q0 : WRat,
      WRat.eqv (K1 - K0) (-(Q1 - Q0)) → WRat.eqv (K1 + Q1) (K0 + Q0) := by
    intro K1 K0 Q1 Q0 h
    have hneg : WRat.eqv (-(Q1 - Q0)) (Q0 - Q1) :=
      WRat.eqv_trans (wrat_neg_add Q1 (-Q0))
        (WRat.eqv_trans (WRat.add_eqv_add (WRat.eqv_refl (-Q1)) (wrat_neg_neg Q0))
                        (WRat.add_comm (-Q1) Q0))
    have h1 := WRat.eqv_trans h hneg
    -- Add `K0 + Q1` to both sides
    have h2 := WRat.add_eqv_add h1 (WRat.eqv_refl (K0 + Q1))
    have hl : WRat.eqv ((K1 - K0) + (K0 + Q1)) (K1 + Q1) := by
      have p1 := WRat.add_assoc K1 (-K0) (K0 + Q1)
      have p2 := WRat.add_eqv_add (WRat.eqv_refl K1) (WRat.eqv_symm (WRat.add_assoc (-K0) K0 Q1))
      have p3 := WRat.add_eqv_add (WRat.eqv_refl K1)
                   (WRat.eqv_trans (WRat.add_eqv_add (WRat.eqv_trans (WRat.add_comm _ _) (WRat.add_neg_eqv_zero K0))
                                                     (WRat.eqv_refl Q1))
                                   (WRat.zero_add Q1))
      exact WRat.eqv_trans p1 (WRat.eqv_trans p2 p3)
    have hr : WRat.eqv ((Q0 - Q1) + (K0 + Q1)) (K0 + Q0) := by
      have p0 := WRat.add_eqv_add (WRat.eqv_refl (Q0 - Q1)) (WRat.add_comm K0 Q1)
      have p1 := WRat.add_assoc Q0 (-Q1) (Q1 + K0)
      have p2 := WRat.add_eqv_add (WRat.eqv_refl Q0) (WRat.eqv_symm (WRat.add_assoc (-Q1) Q1 K0))
      have p3 := WRat.add_eqv_add (WRat.eqv_refl Q0)
                   (WRat.eqv_trans (WRat.add_eqv_add (WRat.eqv_trans (WRat.add_comm _ _) (WRat.add_neg_eqv_zero Q1))
                                                     (WRat.eqv_refl K0))
                                   (WRat.zero_add K0))
      exact WRat.eqv_trans p0 (WRat.eqv_trans p1 (WRat.eqv_trans p2 (WRat.eqv_trans p3 (WRat.add_comm Q0 K0))))
    exact WRat.eqv_trans (WRat.eqv_symm hl) (WRat.eqv_trans h2 hr)
  exact hrearr _ _ _ _ hcombine

/-- Discrete Poincaré/Cauchy inequality for zero-boundary differences:
    `∑_{j=0..N} (d_{j+1} - d_j)^2 ≤ 4 * ∑_{i=1..N} d_i^2`. -/
private theorem diff_sq_sum_le_four_sum (N : Nat) (d : Nat → WRat)
    (hd0 : WRat.eqv (d 0) WRat.zero) (hdN1 : WRat.eqv (d (N + 1)) WRat.zero) :
    WRat.le
      (wratSum 0 (N + 1) (fun j => (d (j + 1) - d j) * (d (j + 1) - d j)))
      (WRat.ofInt 4 * wratSum 1 N (fun i => d i * d i)) := by
  have h1 : WRat.le
      (wratSum 0 (N + 1) (fun j => (d (j + 1) - d j) * (d (j + 1) - d j)))
      (wratSum 0 (N + 1) (fun j => WRat.ofInt 2 * (d (j + 1) * d (j + 1) + d j * d j))) :=
    wratSum_le (fun j _ _ => wrat_sq_sub_le_two_sq (d (j + 1)) (d j))
  have hshift : WRat.eqv
      (wratSum 0 (N + 1) (fun j => d (j + 1) * d (j + 1)))
      (wratSum 1 N (fun i => d i * d i)) := by
    have hs : ∀ s k (f : Nat → WRat), wratSum s k (fun j => f (j + 1)) = wratSum (s + 1) k f := by
      intro s k f
      induction k generalizing s with
      | zero => rfl
      | succ m ih =>
        unfold wratSum
        rw [ih (s + 1)]
    rw [hs 0 (N + 1) (fun i => d i * d i)]
    have hr := wratSum_succ_right 1 N (fun i => d i * d i)
    have hz : WRat.eqv (d (1 + N) * d (1 + N)) WRat.zero := by
      have hidx : 1 + N = N + 1 := by omega
      rw [hidx]
      exact WRat.eqv_trans (WRat.mul_eqv_mul hdN1 hdN1) (WRat.mul_zero WRat.zero)
    exact WRat.eqv_trans hr (WRat.eqv_trans (WRat.add_eqv_add (WRat.eqv_refl _) hz) (WRat.add_zero _))
  have hdrop0 : WRat.eqv
      (wratSum 0 (N + 1) (fun j => d j * d j))
      (wratSum 1 N (fun i => d i * d i)) := by
    change WRat.eqv (d 0 * d 0 + wratSum 1 N (fun i => d i * d i)) (wratSum 1 N (fun i => d i * d i))
    have hz : WRat.eqv (d 0 * d 0) WRat.zero :=
      WRat.eqv_trans (WRat.mul_eqv_mul hd0 hd0) (WRat.mul_zero WRat.zero)
    exact WRat.eqv_trans (WRat.add_eqv_add hz (WRat.eqv_refl (wratSum 1 N (fun i => d i * d i))))
      (WRat.zero_add (wratSum 1 N (fun i => d i * d i)))
  have hrhs : WRat.eqv
      (wratSum 0 (N + 1) (fun j => WRat.ofInt 2 * (d (j + 1) * d (j + 1) + d j * d j)))
      (WRat.ofInt 4 * wratSum 1 N (fun i => d i * d i)) := by
    have p1 := wratSum_mul_left 0 (N + 1) (WRat.ofInt 2) (fun j => d (j + 1) * d (j + 1) + d j * d j)
    have p2 := WRat.mul_eqv_mul (WRat.eqv_refl (WRat.ofInt 2))
                 (WRat.eqv_trans (wratSum_add 0 (N + 1) _ _) (WRat.add_eqv_add hshift hdrop0))
    have p3 : ∀ x : WRat, WRat.eqv (WRat.ofInt 2 * (x + x)) (WRat.ofInt 4 * x) := by
      intro x
      have q2 := WRat.mul_eqv_mul (WRat.eqv_refl (WRat.ofInt 2)) (wrat_add_self_eqv_two_mul x)
      have q3 := WRat.eqv_symm (WRat.mul_assoc (WRat.ofInt 2) (WRat.ofInt 2) x)
      have q22 : WRat.eqv (WRat.ofInt 2 * WRat.ofInt 2) (WRat.ofInt 4) := by
        show WRat.eqv (WRat.mul (WRat.ofInt 2) (WRat.ofInt 2)) (WRat.ofInt 4)
        unfold WRat.eqv WRat.mul WRat.ofInt; decide
      exact WRat.eqv_trans q2 (WRat.eqv_trans q3 (WRat.mul_eqv_mul q22 (WRat.eqv_refl x)))
    exact WRat.eqv_trans p1 (WRat.eqv_trans p2 (p3 _))
  exact WRat.le_of_eqv_right h1 hrhs

/-- Exact rational constant `1/4`. -/
def quarter : WRat := ⟨1, 4, by omega⟩

/-- CFL coercivity lower bound on discrete wave energy:
    under `0 ≤ c ≤ 1`,
    `(1 - c^2) * waveKinetic N u v + (1/4 * c^2) * waveGradEnergy N u v ≤ waveEnergy N c u v`
    and in particular `0 ≤ waveEnergy N c u v`! -/
theorem waveEnergy_cfl_coercive (N : Nat) (c : WRat) (u v : Nat → WRat)
    (huB : ZeroBoundary N u) (hvB : ZeroBoundary N v)
    (hc0 : WRat.le WRat.zero c) (hc1 : WRat.le c WRat.one) :
    WRat.le
      ((WRat.one - c * c) * waveKinetic N u v + (quarter * (c * c)) * waveGradEnergy N u v)
      (waveEnergy N c u v) ∧
    WRat.le WRat.zero (waveEnergy N c u v) := by
  have hc2_0 : WRat.le WRat.zero (c * c) := WRat.mul_nonneg hc0 hc0
  have hc2_1 : WRat.le (c * c) WRat.one :=
    WRat.le_trans (WRat.le_of_eqv_right (WRat.mul_le_mul_of_nonneg_left hc0 hc1) (WRat.mul_one c)) hc1
  let d := fun i => u i - v i
  have hd0 : WRat.eqv (d 0) WRat.zero :=
    WRat.eqv_trans (WRat.sub_eqv_sub huB.1 hvB.1) (WRat.sub_self_eqv_zero WRat.zero)
  have hdN1 : WRat.eqv (d (N + 1)) WRat.zero :=
    WRat.eqv_trans (WRat.sub_eqv_sub (huB.2 (N + 1) (by omega)) (hvB.2 (N + 1) (by omega)))
      (WRat.sub_self_eqv_zero WRat.zero)
  -- Polarization on the gradient cross term:
  -- `4 * ∑ (Δu)(Δv) ≈ waveGradEnergy N u v - ∑ (Δd)^2`
  have hpol : WRat.eqv
      (WRat.ofInt 4 * wratSum 0 (N + 1) (fun j => (u (j + 1) - u j) * (v (j + 1) - v j)))
      (waveGradEnergy N u v - wratSum 0 (N + 1) (fun j => (d (j + 1) - d j) * (d (j + 1) - d j))) := by
    have hpt : ∀ j, 0 ≤ j → j < 0 + (N + 1) →
        WRat.eqv (WRat.ofInt 4 * ((u (j + 1) - u j) * (v (j + 1) - v j)))
                 (((u (j + 1) + v (j + 1)) - (u j + v j)) * ((u (j + 1) + v (j + 1)) - (u j + v j)) -
                  (d (j + 1) - d j) * (d (j + 1) - d j)) := by
      intro j _ _
      have hp := wrat_polarization_4 (u (j + 1) - u j) (v (j + 1) - v j)
      have hplus : WRat.eqv ((u (j + 1) - u j) + (v (j + 1) - v j))
                            ((u (j + 1) + v (j + 1)) - (u j + v j)) :=
        WRat.eqv_trans (wrat_add_four_swap (u (j + 1)) (-u j) (v (j + 1)) (-v j))
          (WRat.add_eqv_add (WRat.eqv_refl _) (WRat.eqv_symm (wrat_neg_add (u j) (v j))))
      have hminus : WRat.eqv ((u (j + 1) - u j) - (v (j + 1) - v j)) (d (j + 1) - d j) := by
        unfold d
        have a1 := WRat.add_eqv_add (WRat.eqv_refl (u (j + 1) - u j)) (wrat_neg_add (v (j + 1)) (-v j))
        have a2 := WRat.add_eqv_add (WRat.eqv_refl (u (j + 1) - u j))
                     (WRat.add_eqv_add (WRat.eqv_refl (-v (j + 1))) (wrat_neg_neg (v j)))
        have a3 := wrat_add_four_swap (u (j + 1)) (-u j) (-v (j + 1)) (v j)
        have a4 := WRat.add_eqv_add (WRat.eqv_refl (u (j + 1) - v (j + 1)))
                     (WRat.eqv_symm (WRat.eqv_trans (wrat_neg_add (u j) (-v j))
                       (WRat.add_eqv_add (WRat.eqv_refl (-u j)) (wrat_neg_neg (v j)))))
        exact WRat.eqv_trans a1 (WRat.eqv_trans a2 (WRat.eqv_trans a3 a4))
      exact WRat.eqv_trans hp
        (WRat.sub_eqv_sub (WRat.mul_eqv_mul hplus hplus) (WRat.mul_eqv_mul hminus hminus))
    exact WRat.eqv_trans (WRat.eqv_symm (wratSum_mul_left 0 (N + 1) (WRat.ofInt 4) _))
      (WRat.eqv_trans (wratSum_congr hpt) (wratSum_sub 0 (N + 1) _ _))
  -- Now multiply `waveEnergy` by 4 and apply `diff_sq_sum_le_four_sum`:
  have h4E : WRat.eqv
      (WRat.ofInt 4 * waveEnergy N c u v)
      (WRat.ofInt 4 * waveKinetic N u v +
       ((c * c) * waveGradEnergy N u v -
        (c * c) * wratSum 0 (N + 1) (fun j => (d (j + 1) - d j) * (d (j + 1) - d j)))) := by
    unfold waveEnergy waveKinetic
    have s1 := WRat.mul_add_distrib (WRat.ofInt 4)
      (wratSum 1 N (fun i => (u i - v i) * (u i - v i)))
      ((c * c) * wratSum 0 (N + 1) (fun j => (u (j + 1) - u j) * (v (j + 1) - v j)))
    let crossSum := wratSum 0 (N + 1) (fun j => (u (j + 1) - u j) * (v (j + 1) - v j))
    have s2 : WRat.eqv
        (WRat.ofInt 4 * ((c * c) * crossSum))
        ((c * c) * (WRat.ofInt 4 * crossSum)) := by
      have q1 := WRat.eqv_symm (WRat.mul_assoc (WRat.ofInt 4) (c * c) crossSum)
      have q2 := WRat.mul_eqv_mul (WRat.mul_comm (WRat.ofInt 4) (c * c)) (WRat.eqv_refl crossSum)
      have q3 := WRat.mul_assoc (c * c) (WRat.ofInt 4) crossSum
      exact WRat.eqv_trans q1 (WRat.eqv_trans q2 q3)
    have s3 := WRat.eqv_trans s2
      (WRat.eqv_trans (WRat.mul_eqv_mul (WRat.eqv_refl (c * c)) hpol) (wrat_mul_sub (c * c) _ _))
    exact WRat.eqv_trans s1 (WRat.add_eqv_add (WRat.eqv_refl _) s3)
  have hpoinc := diff_sq_sum_le_four_sum N d hd0 hdN1
  have hpoincC2 := WRat.mul_le_mul_of_nonneg_left hc2_0 hpoinc
  -- `(c*c) * ∑ (Δd)^2 ≤ (c*c) * (4 * waveKinetic)`
  have hnegLe : WRat.le
      (-((c * c) * (WRat.ofInt 4 * waveKinetic N u v)))
      (-((c * c) * wratSum 0 (N + 1) (fun j => (d (j + 1) - d j) * (d (j + 1) - d j)))) := by
    have hneg : ∀ x y : WRat, WRat.le x y → WRat.le (-y) (-x) := by
      intro x y hxy
      show WRat.le (WRat.neg y) (WRat.neg x)
      unfold WRat.le at hxy
      unfold WRat.le WRat.neg
      simp only [Int.neg_mul]
      omega
    exact hneg _ _ hpoincC2
  have h4bound : WRat.le
      (WRat.ofInt 4 * ((WRat.one - c * c) * waveKinetic N u v + (quarter * (c * c)) * waveGradEnergy N u v))
      (WRat.ofInt 4 * waveEnergy N c u v) := by
    have hstep := WRat.add_le_add (WRat.le_refl (WRat.ofInt 4 * waveKinetic N u v))
                    (WRat.add_le_add (WRat.le_refl ((c * c) * waveGradEnergy N u v)) hnegLe)
    have hlhsEq : WRat.eqv
        (WRat.ofInt 4 * ((WRat.one - c * c) * waveKinetic N u v + (quarter * (c * c)) * waveGradEnergy N u v))
        (WRat.ofInt 4 * waveKinetic N u v +
         ((c * c) * waveGradEnergy N u v + -((c * c) * (WRat.ofInt 4 * waveKinetic N u v)))) := by
      have h4q : WRat.eqv (WRat.ofInt 4 * quarter) WRat.one := by
        show WRat.eqv (WRat.mul (WRat.ofInt 4) quarter) WRat.one
        unfold WRat.eqv WRat.mul WRat.ofInt quarter WRat.one; decide
      have term1 : WRat.eqv
          (WRat.ofInt 4 * ((WRat.one - c * c) * waveKinetic N u v))
          (WRat.ofInt 4 * waveKinetic N u v + -((c * c) * (WRat.ofInt 4 * waveKinetic N u v))) := by
        have p1 := WRat.mul_eqv_mul (WRat.eqv_refl (WRat.ofInt 4))
                     (WRat.eqv_trans (wrat_sub_mul WRat.one (c * c) (waveKinetic N u v))
                       (WRat.sub_eqv_sub (WRat.one_mul _) (WRat.eqv_refl _)))
        have p2 := wrat_mul_sub (WRat.ofInt 4) (waveKinetic N u v) ((c * c) * waveKinetic N u v)
        have p3 : WRat.eqv (WRat.ofInt 4 * ((c * c) * waveKinetic N u v))
                           ((c * c) * (WRat.ofInt 4 * waveKinetic N u v)) :=
          WRat.eqv_trans (WRat.eqv_symm (WRat.mul_assoc (WRat.ofInt 4) (c * c) _))
            (WRat.eqv_trans (WRat.mul_eqv_mul (WRat.mul_comm (WRat.ofInt 4) (c * c)) (WRat.eqv_refl _))
              (WRat.mul_assoc (c * c) (WRat.ofInt 4) _))
        exact WRat.eqv_trans p1 (WRat.eqv_trans p2 (WRat.sub_eqv_sub (WRat.eqv_refl _) p3))
      have term2 : WRat.eqv
          (WRat.ofInt 4 * ((quarter * (c * c)) * waveGradEnergy N u v))
          ((c * c) * waveGradEnergy N u v) := by
        have q1 := WRat.eqv_symm (WRat.mul_assoc (WRat.ofInt 4) (quarter * (c * c)) (waveGradEnergy N u v))
        have q2 := WRat.eqv_symm (WRat.mul_assoc (WRat.ofInt 4) quarter (c * c))
        have q3 := WRat.eqv_trans q2
          (WRat.eqv_trans (WRat.mul_eqv_mul h4q (WRat.eqv_refl (c * c))) (WRat.one_mul (c * c)))
        exact WRat.eqv_trans q1 (WRat.mul_eqv_mul q3 (WRat.eqv_refl (waveGradEnergy N u v)))
      have hdist := WRat.eqv_trans
        (WRat.mul_add_distrib (WRat.ofInt 4)
          ((WRat.one - c * c) * waveKinetic N u v)
          ((quarter * (c * c)) * waveGradEnergy N u v))
        (WRat.add_eqv_add term1 term2)
      -- `(A + -B) + C ≈ A + (C + -B)`
      have hre := WRat.eqv_trans (WRat.add_assoc (WRat.ofInt 4 * waveKinetic N u v)
                                    (-((c * c) * (WRat.ofInt 4 * waveKinetic N u v)))
                                    ((c * c) * waveGradEnergy N u v))
                    (WRat.add_eqv_add (WRat.eqv_refl (WRat.ofInt 4 * waveKinetic N u v))
                      (WRat.add_comm (-((c * c) * (WRat.ofInt 4 * waveKinetic N u v)))
                                     ((c * c) * waveGradEnergy N u v)))
      exact WRat.eqv_trans hdist hre
    exact WRat.le_of_eqv_left hlhsEq (WRat.le_of_eqv_right hstep (WRat.eqv_symm h4E))
  -- Multiply both sides by `quarter > 0` to cancel `4`!
  have hq0 : WRat.le WRat.zero quarter := by unfold WRat.le WRat.zero quarter; decide
  have hq4 : WRat.eqv (quarter * WRat.ofInt 4) WRat.one := by
    show WRat.eqv (WRat.mul quarter (WRat.ofInt 4)) WRat.one
    unfold WRat.eqv WRat.mul quarter WRat.ofInt WRat.one; decide
  have hcancel4 : ∀ x : WRat, WRat.eqv (quarter * (WRat.ofInt 4 * x)) x := fun x =>
    WRat.eqv_trans (WRat.eqv_symm (WRat.mul_assoc quarter (WRat.ofInt 4) x))
      (WRat.eqv_trans (WRat.mul_eqv_mul hq4 (WRat.eqv_refl x)) (WRat.one_mul x))
  have hmain : WRat.le
      ((WRat.one - c * c) * waveKinetic N u v + (quarter * (c * c)) * waveGradEnergy N u v)
      (waveEnergy N c u v) :=
    WRat.le_of_eqv_left (WRat.eqv_symm (hcancel4 _))
      (WRat.le_of_eqv_right (WRat.mul_le_mul_of_nonneg_left hq0 h4bound) (hcancel4 _))
  refine ⟨hmain, ?_⟩
  have hkin0 : WRat.le WRat.zero (waveKinetic N u v) :=
    wratSum_nonneg (fun i _ _ => WRat.sq_nonneg _)
  have hgrad0 : WRat.le WRat.zero (waveGradEnergy N u v) :=
    wratSum_nonneg (fun j _ _ => WRat.sq_nonneg _)
  have h1mc2 : WRat.le WRat.zero (WRat.one - c * c) := (wrat_le_iff_zero_le_sub (c * c) WRat.one).mp hc2_1
  have ht1 : WRat.le WRat.zero ((WRat.one - c * c) * waveKinetic N u v) := WRat.mul_nonneg h1mc2 hkin0
  have ht2 : WRat.le WRat.zero ((quarter * (c * c)) * waveGradEnergy N u v) :=
    WRat.mul_nonneg (WRat.mul_nonneg hq0 hc2_0) hgrad0
  have hlb0 : WRat.le WRat.zero
      ((WRat.one - c * c) * waveKinetic N u v + (quarter * (c * c)) * waveGradEnergy N u v) :=
    WRat.le_of_eqv_left (WRat.eqv_symm (WRat.add_zero WRat.zero)) (WRat.add_le_add ht1 ht2)
  exact WRat.le_trans hlb0 hmain

private theorem wavePairAt_zeroBoundary (N : Nat) (c : WRat) (p1 p0 : Nat → WRat)
    (hp1 : ZeroBoundary N p1) (hp0 : ZeroBoundary N p0) (t : Nat) :
    ZeroBoundary N (wavePairAt N c p1 p0 t).1 ∧ ZeroBoundary N (wavePairAt N c p1 p0 t).2 := by
  induction t with
  | zero => exact ⟨hp1, hp0⟩
  | succ k ih =>
    unfold wavePairAt
    exact ⟨waveStep1D_zeroBoundary N c _ _, ih.1⟩

/-- Multi-step CFL bounded-energy stability theorem for the exact 1D wave equation:
    under CFL condition `0 ≤ c ≤ 1` and zero Dirichlet boundaries, for ALL time steps `t : Nat`:
    1. Exact discrete energy conservation: `E(p[t+1], p[t]) ≈ E(p[1], p[0])`
    2. Non-negative energy: `0 ≤ E(p[t+1], p[t])`
    3. Kinetic and spatial gradient energy stay permanently bounded by initial energy `E(p[1], p[0])`:
       `(1 - c^2) * waveKinetic(t) + (1/4 * c^2) * waveGradEnergy(t) ≤ E(p[1], p[0])`! -/
theorem wave_cfl_stable (N : Nat) (c : WRat) (p1 p0 : Nat → WRat)
    (hp1 : ZeroBoundary N p1) (hp0 : ZeroBoundary N p0)
    (hc0 : WRat.le WRat.zero c) (hc1 : WRat.le c WRat.one) (t : Nat) :
    let cur := wavePairAt N c p1 p0 t
    WRat.eqv (waveEnergy N c cur.1 cur.2) (waveEnergy N c p1 p0) ∧
    WRat.le WRat.zero (waveEnergy N c cur.1 cur.2) ∧
    WRat.le
      ((WRat.one - c * c) * waveKinetic N cur.1 cur.2 +
       (quarter * (c * c)) * waveGradEnergy N cur.1 cur.2)
      (waveEnergy N c p1 p0) := by
  have hcons : ∀ k, WRat.eqv
      (waveEnergy N c (wavePairAt N c p1 p0 k).1 (wavePairAt N c p1 p0 k).2)
      (waveEnergy N c p1 p0) := by
    intro k
    induction k with
    | zero => exact WRat.eqv_refl _
    | succ m ih =>
      have hB := wavePairAt_zeroBoundary N c p1 p0 hp1 hp0 m
      unfold wavePairAt
      exact WRat.eqv_trans (waveEnergy_conserved N c _ _ hB.2) ih
  have hB := wavePairAt_zeroBoundary N c p1 p0 hp1 hp0 t
  have ⟨hcoerc, hnonneg⟩ := waveEnergy_cfl_coercive N c _ _ hB.1 hB.2 hc0 hc1
  exact ⟨hcons t, hnonneg, WRat.le_of_eqv_right hcoerc (hcons t)⟩

end Acoustics

/-! ## 4. `Vocab.CelStyle`: Quantization, Palette Projection, Silhouette Edges, Flicker, & Volume -/

namespace CelStyle

/-- Exact luminance quantization into piecewise constant cel-shading bands.
    Each entry `(thresh, level)` outputs `level` when `lum ≤ thresh`. -/
def celQuantize (bands : List (WRat × WRat)) (defaultLevel lum : WRat) : WRat :=
  match bands with
  | [] => defaultLevel
  | (thresh, level) :: rest =>
    if WRat.ble lum thresh then level else celQuantize rest defaultLevel lum

/-- Quantization output is always an exact declared band level or `defaultLevel`. -/
theorem celQuantize_in_palette (bands : List (WRat × WRat)) (defaultLevel lum : WRat) :
    celQuantize bands defaultLevel lum = defaultLevel ∨
    celQuantize bands defaultLevel lum ∈ bands.map Prod.snd := by
  induction bands with
  | nil => exact Or.inl rfl
  | cons b rest ih =>
    rcases b with ⟨th, lvl⟩
    unfold celQuantize
    by_cases h : WRat.ble lum th = true
    · simp only [h, ↓reduceIte, List.map_cons]
      exact Or.inr (List.Mem.head _)
    · simp only [h, List.map_cons]
      rcases ih with hd | hm
      · exact Or.inl hd
      · exact Or.inr (List.Mem.tail lvl hm)

/-- Predicate asserting cel-shading output levels are non-decreasing up to `defaultLevel`. -/
def MonotoneLevels : List (WRat × WRat) → WRat → Prop
  | [], _ => True
  | [(_, lvl)], defLvl => WRat.le lvl defLvl
  | (_, l1) :: (t2, l2) :: rest, defLvl =>
    WRat.le l1 l2 ∧ MonotoneLevels ((t2, l2) :: rest) defLvl

/-- Helper: every subsequent band level (and `defaultLevel`) is `≥` the head level. -/
private theorem celQuantize_ge_head (bands : List (WRat × WRat)) (defLvl lum lvl : WRat)
    (hgeDef : WRat.le lvl defLvl)
    (hgeBands : ∀ b ∈ bands, WRat.le lvl b.2) :
    WRat.le lvl (celQuantize bands defLvl lum) := by
  induction bands with
  | nil => exact hgeDef
  | cons b rest ih =>
    rcases b with ⟨th, lv⟩
    unfold celQuantize
    split
    · exact hgeBands (th, lv) (List.Mem.head rest)
    · exact ih (fun x hx => hgeBands x (List.Mem.tail _ hx))

/-- Monotonicity of cel-shading luminance quantization for non-decreasing output levels. -/
theorem celQuantize_monotone (bands : List (WRat × WRat)) (defLvl l1 l2 : WRat)
    (hmono : ∀ i j (hi : i < bands.length) (hj : j < bands.length),
      i ≤ j → WRat.le (bands[i]'hi).2 (bands[j]'hj).2)
    (hdef : ∀ b ∈ bands, WRat.le b.2 defLvl)
    (hle : WRat.le l1 l2) :
    WRat.le (celQuantize bands defLvl l1) (celQuantize bands defLvl l2) := by
  induction bands with
  | nil => exact WRat.le_refl defLvl
  | cons b rest ih =>
    rcases b with ⟨th, lv⟩
    unfold celQuantize
    by_cases h1 : WRat.ble l1 th = true
    · simp only [h1, ↓reduceIte]
      by_cases h2 : WRat.ble l2 th = true
      · simp only [h2, ↓reduceIte]
        exact WRat.le_refl lv
      · simp only [h2]
        apply celQuantize_ge_head
        · exact hdef (th, lv) (List.Mem.head rest)
        · intro x hx
          obtain ⟨idx, hidx, hxEq⟩ := List.mem_iff_getElem.mp hx
          have h0 := hmono 0 (idx + 1) (by simp) (by simp; omega) (Nat.zero_le _)
          simpa [hxEq] using h0
    · simp only [h1]
      have h2false : WRat.ble l2 th = false := by
        cases hb2 : WRat.ble l2 th with
        | false => rfl
        | true =>
          have hle2 : WRat.le l2 th := (WRat.ble_iff l2 th).mp hb2
          have hle1 : WRat.le l1 th := WRat.le_trans hle hle2
          have h1true : WRat.ble l1 th = true := (WRat.ble_iff l1 th).mpr hle1
          exact absurd h1true h1
      simp only [h2false, Bool.false_eq_true, ↓reduceIte]
      apply ih
      · intro i j hi hj hij
        exact hmono (i + 1) (j + 1) (by simp; omega) (by simp; omega) (by omega)
      · intro x hx
        exact hdef x (List.Mem.tail _ hx)

/-- Exact float-free rational RGB color. -/
structure ColorQ where
  r : WRat
  g : WRat
  b : WRat
  deriving Repr

/-- Exact squared Euclidean distance between two rational RGB colors. -/
def colorDistSq (c1 c2 : ColorQ) : WRat :=
  (c1.r - c2.r) * (c1.r - c2.r) +
  ((c1.g - c2.g) * (c1.g - c2.g) + (c1.b - c2.b) * (c1.b - c2.b))

/-- Nearest-palette color projection over a non-empty palette `p0 :: ps`. -/
def nearestPalette (target : ColorQ) (best : ColorQ) : List ColorQ → ColorQ
  | [] => best
  | p :: ps =>
    let nextBest := if WRat.ble (colorDistSq target p) (colorDistSq target best) then p else best
    nearestPalette target nextBest ps

theorem nearestPalette_mem (target best : ColorQ) (ps : List ColorQ) :
    nearestPalette target best ps ∈ best :: ps := by
  induction ps generalizing best with
  | nil => exact List.Mem.head []
  | cons p rest ih =>
    unfold nearestPalette
    dsimp only
    by_cases h : WRat.ble (colorDistSq target p) (colorDistSq target best) = true
    · simp only [h, ↓reduceIte]
      rcases List.mem_cons.mp (ih p) with heq | htl
      · rw [heq]; exact List.Mem.tail best (List.Mem.head rest)
      · exact List.Mem.tail best (List.Mem.tail p htl)
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      rcases List.mem_cons.mp (ih best) with heq | htl
      · rw [heq]; exact List.Mem.head (p :: rest)
      · exact List.Mem.tail best (List.Mem.tail p htl)

private theorem nearestPalette_le_best (target best : ColorQ) (ps : List ColorQ) :
    WRat.le (colorDistSq target (nearestPalette target best ps)) (colorDistSq target best) := by
  induction ps generalizing best with
  | nil => exact WRat.le_refl _
  | cons p rest ih =>
    unfold nearestPalette
    dsimp only
    by_cases h : WRat.ble (colorDistSq target p) (colorDistSq target best) = true
    · simp only [h, ↓reduceIte]
      exact WRat.le_trans (ih p) ((WRat.ble_iff _ _).mp h)
    · simp only [h]
      exact ih best

/-- Proved optimality of nearest-palette projection:
    the selected palette color minimizes `colorDistSq target p` across every `p ∈ p0 :: ps`! -/
theorem nearestPalette_optimal (target p0 : ColorQ) (ps : List ColorQ) :
    ∀ p ∈ p0 :: ps,
      WRat.le (colorDistSq target (nearestPalette target p0 ps)) (colorDistSq target p) := by
  induction ps generalizing p0 with
  | nil =>
    intro p hp
    simp only [List.mem_singleton] at hp
    subst hp
    exact WRat.le_refl _
  | cons q rest ih =>
    intro p hp
    unfold nearestPalette
    dsimp only
    by_cases h : WRat.ble (colorDistSq target q) (colorDistSq target p0) = true
    · simp only [h, ↓reduceIte]
      have hle := (WRat.ble_iff _ _).mp h
      cases hp with
      | head _ =>
        exact WRat.le_trans (nearestPalette_le_best target q rest) hle
      | tail _ htl =>
        exact ih q p htl
    · simp only [h]
      have hnot : ¬ WRat.le (colorDistSq target q) (colorDistSq target p0) :=
        fun hle => h ((WRat.ble_iff _ _).mpr hle)
      have hge : WRat.le (colorDistSq target p0) (colorDistSq target q) := by
        rcases WRat.le_total (colorDistSq target q) (colorDistSq target p0) with h1 | h2
        · exact absurd h1 hnot
        · exact h2
      cases hp with
      | head _ => exact nearestPalette_le_best target p0 rest
      | tail _ htl =>
        cases htl with
        | head _ => exact WRat.le_trans (nearestPalette_le_best target p0 rest) hge
        | tail _ hrest => exact ih p0 p (List.Mem.tail p0 hrest)

/-- Silhouette normal-dot edge rule: classifies a pixel as a silhouette outline when
    `|normal · viewDir| ≤ threshold`. -/
def isSilhouetteEdge (normal viewDir : OpticsPBR.Vec3Q) (threshold : WRat) : Bool :=
  WRat.ble (WRat.abs (OpticsPBR.Vec3Q.dot normal viewDir)) threshold

theorem isSilhouetteEdge_iff (normal viewDir : OpticsPBR.Vec3Q) (threshold : WRat) :
    isSilhouetteEdge normal viewDir threshold = true ↔
      WRat.le (WRat.abs (OpticsPBR.Vec3Q.dot normal viewDir)) threshold :=
  WRat.ble_iff _ _

theorem isSilhouetteEdge_symm (n v : OpticsPBR.Vec3Q) (threshold : WRat) :
    isSilhouetteEdge n v threshold = isSilhouetteEdge v n threshold := by
  have heq := WRat.abs_eqv_of_eqv (OpticsPBR.Vec3Q.dot_comm n v)
  cases h1 : isSilhouetteEdge n v threshold with
  | true =>
    have hle := (isSilhouetteEdge_iff n v threshold).mp h1
    symm
    exact (isSilhouetteEdge_iff v n threshold).mpr (WRat.le_of_eqv_left (WRat.eqv_symm heq) hle)
  | false =>
    cases h2 : isSilhouetteEdge v n threshold with
    | false => rfl
    | true =>
      have hle := (isSilhouetteEdge_iff v n threshold).mp h2
      have h1t := (isSilhouetteEdge_iff n v threshold).mpr (WRat.le_of_eqv_left heq hle)
      rw [h1] at h1t
      cases h1t

/-- Temporal flicker coherence bound: consecutive frame luminances vary by at most `maxDelta`. -/
def TemporalCoherence (frames : Nat → WRat) (maxDelta : WRat) : Prop :=
  ∀ t : Nat, RealBound (frames (t + 1)) (frames t) maxDelta

/-- Proved multi-frame temporal coherence Lipschitz bound:
    over any `k` frames, luminance drift is bounded by `k * maxDelta`. -/
theorem temporalCoherence_multi_frame (frames : Nat → WRat) (maxDelta : WRat)
    (_hmax : WRat.le WRat.zero maxDelta)
    (hcoh : TemporalCoherence frames maxDelta) (t k : Nat) :
    RealBound (frames (t + k)) (frames t) (WRat.ofNat k * maxDelta) := by
  induction k with
  | zero =>
    have h0 : WRat.eqv (WRat.ofNat 0 * maxDelta) WRat.zero := WRat.zero_mul maxDelta
    have hrefl := RealBound.refl (frames t) WRat.zero (WRat.le_refl WRat.zero)
    exact ⟨WRat.le_of_eqv_right hrefl.1 (WRat.eqv_symm h0),
           WRat.le_of_eqv_right hrefl.2 (WRat.eqv_symm h0)⟩
  | succ m ih =>
    have hstep := hcoh (t + m)
    have htr := RealBound.trans hstep ih
    have hidx : t + m + 1 = t + (m + 1) := by omega
    rw [hidx] at htr
    have hcoeff : WRat.eqv (maxDelta + WRat.ofNat m * maxDelta) (WRat.ofNat (m + 1) * maxDelta) := by
      have p1 := WRat.add_eqv_add (WRat.eqv_symm (WRat.one_mul maxDelta))
                   (WRat.eqv_refl (WRat.ofNat m * maxDelta))
      have p2 := WRat.eqv_symm (WRat.add_mul_distrib WRat.one (WRat.ofNat m) maxDelta)
      have p1m : WRat.eqv (WRat.one + WRat.ofNat m) (WRat.ofNat (m + 1)) := by
        show WRat.eqv (WRat.add WRat.one (WRat.ofNat m)) (WRat.ofNat (m + 1))
        unfold WRat.eqv WRat.add WRat.one WRat.ofNat; simp; omega
      exact WRat.eqv_trans p1 (WRat.eqv_trans p2 (WRat.mul_eqv_mul p1m (WRat.eqv_refl maxDelta)))
    exact ⟨WRat.le_of_eqv_right htr.1 hcoeff, WRat.le_of_eqv_right htr.2 hcoeff⟩

/-- Positive 2D squash-and-stretch deformation factors `(scaleX, scaleY)` in exact `WRat`. -/
structure SquashStretch where
  scaleX    : WRat
  scaleY    : WRat
  scaleXPos : WRat.lt WRat.zero scaleX
  scaleYPos : WRat.lt WRat.zero scaleY

/-- Exact 2D squash-and-stretch volume conservation (`scaleX * scaleY = 1` in `WRat`). -/
def volumeConserved (ss : SquashStretch) : Prop :=
  WRat.eqv (ss.scaleX * ss.scaleY) WRat.one

/-- Construct an exact volume-conserving squash-and-stretch transform from any positive `scaleX`. -/
def makeSquashStretch (sx : WRat) (hpos : WRat.lt WRat.zero sx) : SquashStretch :=
  have hne : sx.num ≠ 0 := by
    have hlt := (WRat.zero_lt_iff sx).mp hpos; omega
  let sy : WRat := ⟨(sx.den : Int), sx.num.natAbs, Int.natAbs_pos.mpr hne⟩
  { scaleX    := sx
    scaleY    := sy
    scaleXPos := hpos
    scaleYPos := by
      rw [WRat.zero_lt_iff]
      exact WRat.den_int_pos sx }

/-- Proved exact squash-and-stretch volume conservation: `scaleX * scaleY = 1` in `WRat`! -/
theorem squashStretch_volume_conserved (sx : WRat) (hpos : WRat.lt WRat.zero sx) :
    volumeConserved (makeSquashStretch sx hpos) := by
  unfold volumeConserved makeSquashStretch
  dsimp only
  show WRat.eqv (WRat.mul sx _) WRat.one
  unfold WRat.eqv WRat.mul WRat.one
  simp only [Int.natCast_mul, Int.one_mul]
  have hlt : 0 < sx.num := (WRat.zero_lt_iff sx).mp hpos
  have hna : (sx.num.natAbs : Int) = sx.num := by omega
  rw [hna]
  simp [Int.mul_comm]

/-- Volume conservation is closed under composing two squash-and-stretch deformations. -/
theorem squashStretch_compose_conserved (s1 s2 : SquashStretch)
    (h1 : volumeConserved s1) (h2 : volumeConserved s2) :
    WRat.eqv ((s1.scaleX * s2.scaleX) * (s1.scaleY * s2.scaleY)) WRat.one := by
  have p1 := WRat.mul_assoc s1.scaleX s2.scaleX (s1.scaleY * s2.scaleY)
  have p2 := WRat.mul_eqv_mul (WRat.eqv_refl s1.scaleX)
               (WRat.eqv_symm (WRat.mul_assoc s2.scaleX s1.scaleY s2.scaleY))
  have p3 := WRat.mul_eqv_mul (WRat.eqv_refl s1.scaleX)
               (WRat.mul_eqv_mul (WRat.mul_comm s2.scaleX s1.scaleY) (WRat.eqv_refl s2.scaleY))
  have p4 := WRat.mul_eqv_mul (WRat.eqv_refl s1.scaleX)
               (WRat.mul_assoc s1.scaleY s2.scaleX s2.scaleY)
  have p5 := WRat.eqv_symm (WRat.mul_assoc s1.scaleX s1.scaleY (s2.scaleX * s2.scaleY))
  have p6 := WRat.mul_eqv_mul h1 h2
  have p7 := WRat.mul_one WRat.one
  exact WRat.eqv_trans p1 (WRat.eqv_trans p2 (WRat.eqv_trans p3
    (WRat.eqv_trans p4 (WRat.eqv_trans p5 (WRat.eqv_trans p6 p7)))))

/-- Applying a volume-conserving squash-and-stretch transform preserves exact rectangle area `w * h`. -/
theorem squashStretch_area_preserved (ss : SquashStretch) (hvol : volumeConserved ss) (w h : WRat) :
    WRat.eqv ((ss.scaleX * w) * (ss.scaleY * h)) (w * h) := by
  have p1 := WRat.mul_assoc ss.scaleX w (ss.scaleY * h)
  have p2 := WRat.mul_eqv_mul (WRat.eqv_refl ss.scaleX) (WRat.eqv_symm (WRat.mul_assoc w ss.scaleY h))
  have p3 := WRat.mul_eqv_mul (WRat.eqv_refl ss.scaleX)
               (WRat.mul_eqv_mul (WRat.mul_comm w ss.scaleY) (WRat.eqv_refl h))
  have p4 := WRat.mul_eqv_mul (WRat.eqv_refl ss.scaleX) (WRat.mul_assoc ss.scaleY w h)
  have p5 := WRat.eqv_symm (WRat.mul_assoc ss.scaleX ss.scaleY (w * h))
  have p6 := WRat.mul_eqv_mul hvol (WRat.eqv_refl (w * h))
  have p7 := WRat.one_mul (w * h)
  exact WRat.eqv_trans p1 (WRat.eqv_trans p2 (WRat.eqv_trans p3
    (WRat.eqv_trans p4 (WRat.eqv_trans p5 (WRat.eqv_trans p6 p7)))))

end CelStyle

end Wrela.Vocab
