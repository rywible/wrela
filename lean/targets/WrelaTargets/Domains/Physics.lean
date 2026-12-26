/-
  WrelaTargets.Domains.Physics: Composable domain `vocab` libraries formally desugared into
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
import WrelaCore.Core.DataAndStreams

namespace WrelaTargets.Domains.Physics

open WrelaCore.Semantics
open WrelaCore.Core.DataAndStreams

/-! ## 1. `Vocab.Postgres` & `Vocab.RabbitMQ` Service Port & Contract Records -/

/-- Controlled-English audit badge for composable `vocab` service contracts. -/
inductive VocabBadge where
  | proved
  | assumed
  | critic
  deriving DecidableEq, BEq, Repr

namespace Postgres

/-- External Postgres port & `[ASSUMED]` operational contract record.
    Enforces `maxParams ≤ 3` matching Wrela's 3-argument `EffectRecord (arg0, arg1, arg2)`. -/
structure PortContract where
  serviceLabel        : String := "Postgres"
  badge               : VocabBadge := .assumed
  queryCmdTag         : Nat
  commitEmitTag       : Nat
  rollbackEmitTag     : Nat
  maxParams           : Nat
  maxParamsBound      : maxParams ≤ 3
  parameterizedOnly   : Bool := true
  mayDeadlock         : Bool := true
  mayAmbiguousTimeout : Bool := true

/-- Default Postgres port contract (`[ASSUMED]`, parameterized queries only, deadlock & timeout aware). -/
def defaultPort : PortContract :=
  { queryCmdTag     := 100
    commitEmitTag   := 101
    rollbackEmitTag := 102
    maxParams       := 3
    maxParamsBound  := Nat.le_refl 3 }

/-- Desugar a `Vocab.Postgres` port into core `WrelaCore.Semantics.EffectDecl`s. -/
def PortContract.toEffectDecls (p : PortContract) : List EffectDecl :=
  [ { tag := p.commitEmitTag,   arity := p.maxParams }
  , { tag := p.rollbackEmitTag, arity := 1 } ]

theorem defaultPort_assumed : defaultPort.badge = .assumed := rfl
theorem defaultPort_parameterized : defaultPort.parameterizedOnly = true := rfl

/-- Every desugared `EffectDecl` emitted by a valid Postgres `PortContract` fits strictly
    within Wrela's 3-argument `EffectRecord` (`arity ≤ 3`). -/
theorem PortContract.effectDecls_arity_le_three (p : PortContract) :
    ∀ e ∈ p.toEffectDecls, e.arity ≤ 3 := by
  intro e he
  unfold toEffectDecls at he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact p.maxParamsBound
  · dsimp only; omega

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

/-- Desugar a `Vocab.RabbitMQ` port into core `WrelaCore.Semantics.EffectDecl`s. -/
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

/-- Exact positive rational reciprocal `1 / a` for strictly positive `a > 0`. -/
private def wratInvPos (a : WRat) (hpos : WRat.lt WRat.zero a) : WRat :=
  have hne : a.num ≠ 0 := by
    have hlt := (WRat.zero_lt_iff a).mp hpos; omega
  ⟨(a.den : Int), a.num.natAbs, Int.natAbs_pos.mpr hne⟩

private theorem wratInvPos_pos (a : WRat) (hpos : WRat.lt WRat.zero a) :
    WRat.lt WRat.zero (wratInvPos a hpos) := by
  rw [WRat.zero_lt_iff]
  exact WRat.den_int_pos a

private theorem wrat_mul_invPos (a : WRat) (hpos : WRat.lt WRat.zero a) :
    WRat.eqv (a * wratInvPos a hpos) WRat.one := by
  show WRat.eqv (WRat.mul a (wratInvPos a hpos)) WRat.one
  unfold WRat.eqv WRat.mul wratInvPos WRat.one
  simp only [Int.natCast_mul, Int.one_mul]
  have hlt : 0 < a.num := (WRat.zero_lt_iff a).mp hpos
  have hna : (a.num.natAbs : Int) = a.num := by omega
  rw [hna]
  simp [Int.mul_comm]

private theorem wrat_invPos_mul (a : WRat) (hpos : WRat.lt WRat.zero a) :
    WRat.eqv (wratInvPos a hpos * a) WRat.one :=
  WRat.eqv_trans (WRat.mul_comm _ a) (wrat_mul_invPos a hpos)

private theorem wrat_lt_of_le_of_lt {a b c : WRat} (hab : WRat.le a b) (hbc : WRat.lt b c) :
    WRat.lt a c := by
  unfold WRat.le at hab
  unfold WRat.lt at hbc ⊢
  have ha : (0 : Int) < (a.den : Int) := WRat.den_int_pos a
  have hb : (0 : Int) < (b.den : Int) := WRat.den_int_pos b
  have hc : (0 : Int) < (c.den : Int) := WRat.den_int_pos c
  have h1 : a.num * (b.den : Int) * (c.den : Int) ≤ b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt hc)
  have h2 : b.num * (c.den : Int) * (a.den : Int) < c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_lt_mul_of_pos_right hbc ha
  have e1 : (a.num * (c.den : Int)) * (b.den : Int) = a.num * (b.den : Int) * (c.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (b.den : Int), ← Int.mul_assoc]
  have e2 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
  have e3 : c.num * (b.den : Int) * (a.den : Int) = (c.num * (a.den : Int)) * (b.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int), ← Int.mul_assoc]
  have hlt : (a.num * (c.den : Int)) * (b.den : Int) < (c.num * (a.den : Int)) * (b.den : Int) := by
    omega
  exact Int.lt_of_mul_lt_mul_right hlt (Int.le_of_lt hb)

private theorem wrat_le_of_lt {a b : WRat} (h : WRat.lt a b) : WRat.le a b := by
  unfold WRat.lt at h; unfold WRat.le; omega

private theorem wrat_mul_pos {a b : WRat} (ha : WRat.lt WRat.zero a) (hb : WRat.lt WRat.zero b) :
    WRat.lt WRat.zero (a * b) := by
  rw [WRat.zero_lt_iff] at *
  exact Int.mul_pos ha hb

private theorem wrat_pos_of_sq_nz (k : WRat) (hnz : k.num ≠ 0) :
    WRat.lt WRat.zero (k * k) := by
  rw [WRat.zero_lt_iff]
  show 0 < k.num * k.num
  by_cases h : 0 < k.num
  · exact Int.mul_pos h h
  · have hneg : 0 < -k.num := by omega
    have hm : 0 < (-k.num) * (-k.num) := Int.mul_pos hneg hneg
    simpa [Int.neg_mul, Int.mul_neg] using hm

private theorem wrat_mul_le_mul_iff_of_pos_left {k a b : WRat} (hk : WRat.lt WRat.zero k) :
    WRat.le (k * a) (k * b) ↔ WRat.le a b := by
  constructor
  · intro h
    have hinv := wratInvPos_pos k hk
    have h1 := WRat.mul_le_mul_of_nonneg_left (wrat_le_of_lt hinv) h
    have hl : WRat.eqv (wratInvPos k hk * (k * a)) a :=
      WRat.eqv_trans (WRat.eqv_symm (WRat.mul_assoc _ k a))
        (WRat.eqv_trans (WRat.mul_eqv_mul (wrat_invPos_mul k hk) (WRat.eqv_refl a)) (WRat.one_mul a))
    have hr : WRat.eqv (wratInvPos k hk * (k * b)) b :=
      WRat.eqv_trans (WRat.eqv_symm (WRat.mul_assoc _ k b))
        (WRat.eqv_trans (WRat.mul_eqv_mul (wrat_invPos_mul k hk) (WRat.eqv_refl b)) (WRat.one_mul b))
    exact WRat.le_of_eqv_left (WRat.eqv_symm hl) (WRat.le_of_eqv_right h1 hr)
  · intro h
    exact WRat.mul_le_mul_of_nonneg_left (wrat_le_of_lt hk) h

private theorem wrat_le_one_of_sq_le_one {x : WRat} (hsq : WRat.le (x * x) WRat.one) :
    WRat.le x WRat.one := by
  change WRat.le (WRat.mul x x) WRat.one at hsq
  unfold WRat.le WRat.mul WRat.one at hsq
  unfold WRat.le WRat.one
  simp only [Int.natCast_mul, Int.natCast_one, Int.one_mul, Int.mul_one] at hsq ⊢
  have hd : (0 : Int) < (x.den : Int) := WRat.den_int_pos x
  by_cases h : x.num ≤ (x.den : Int)
  · exact h
  · exfalso
    have hgt : (x.den : Int) < x.num := by omega
    have h1 : (x.den : Int) * (x.den : Int) < x.num * (x.den : Int) :=
      Int.mul_lt_mul_of_pos_right hgt hd
    have h2 : x.num * (x.den : Int) < x.num * x.num :=
      Int.mul_lt_mul_of_pos_left hgt (by omega)
    omega

private theorem wrat_sq_lt_one {c : WRat} (h0 : WRat.lt WRat.zero c) (h1 : WRat.lt c WRat.one) :
    WRat.lt (c * c) WRat.one := by
  rw [WRat.zero_lt_iff] at h0
  unfold WRat.lt WRat.one at h1
  show WRat.lt (WRat.mul c c) WRat.one
  unfold WRat.lt WRat.mul WRat.one
  simp only [Int.natCast_mul, Int.natCast_one, Int.one_mul, Int.mul_one] at h1 ⊢
  have hd : (0 : Int) < (c.den : Int) := WRat.den_int_pos c
  have s1 : c.num * c.num < c.num * (c.den : Int) := Int.mul_lt_mul_of_pos_left h1 h0
  have s2 : c.num * (c.den : Int) < (c.den : Int) * (c.den : Int) := Int.mul_lt_mul_of_pos_right h1 hd
  omega

private theorem wrat_zero_lt_sub_iff {a b : WRat} :
    WRat.lt WRat.zero (b - a) ↔ WRat.lt a b := by
  show WRat.lt WRat.zero (WRat.add b (WRat.neg a)) ↔ WRat.lt a b
  unfold WRat.lt WRat.zero WRat.add WRat.neg
  simp only [Int.neg_mul]
  omega

private theorem wratSum_const (s n : Nat) (c : WRat) :
    WRat.eqv (wratSum s n (fun _ => c)) (WRat.ofNat n * c) := by
  induction n generalizing s with
  | zero =>
    unfold wratSum
    exact WRat.eqv_symm (WRat.zero_mul c)
  | succ k ih =>
    unfold wratSum
    have h1 := WRat.add_eqv_add (WRat.eqv_refl c) (ih (s + 1))
    have h2 := WRat.add_eqv_add (WRat.eqv_symm (WRat.one_mul c)) (WRat.eqv_refl (WRat.ofNat k * c))
    have h3 := WRat.eqv_symm (WRat.add_mul_distrib WRat.one (WRat.ofNat k) c)
    have h1k : WRat.eqv (WRat.one + WRat.ofNat k) (WRat.ofNat (k + 1)) := by
      show WRat.eqv (WRat.add WRat.one (WRat.ofNat k)) (WRat.ofNat (k + 1))
      unfold WRat.eqv WRat.add WRat.one WRat.ofNat; simp; omega
    exact WRat.eqv_trans h1 (WRat.eqv_trans h2 (WRat.eqv_trans h3 (WRat.mul_eqv_mul h1k (WRat.eqv_refl c))))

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

/-- Unit-length predicate (`‖v‖² = 1` in exact `WRat`). -/
def isUnit (v : Vec3Q) : Prop := WRat.eqv (normSq v) WRat.one

/-- Sub-unit-length predicate (`‖v‖² ≤ 1` in exact `WRat`). -/
def isSubUnit (v : Vec3Q) : Prop := WRat.le (normSq v) WRat.one

theorem isSubUnit_of_isUnit {v : Vec3Q} (hu : isUnit v) : isSubUnit v :=
  WRat.le_of_eqv hu

theorem dot_scale_left (k : WRat) (a b : Vec3Q) :
    WRat.eqv (dot (scale k a) b) (k * dot a b) := by
  unfold dot scale
  have h1 := WRat.mul_assoc k a.x b.x
  have h2 := WRat.mul_assoc k a.y b.y
  have h3 := WRat.mul_assoc k a.z b.z
  have h23 := WRat.eqv_trans (WRat.add_eqv_add h2 h3)
                (WRat.eqv_symm (WRat.mul_add_distrib k (a.y * b.y) (a.z * b.z)))
  exact WRat.eqv_trans (WRat.add_eqv_add h1 h23)
    (WRat.eqv_symm (WRat.mul_add_distrib k (a.x * b.x) (a.y * b.y + a.z * b.z)))

theorem dot_scale_right (k : WRat) (a b : Vec3Q) :
    WRat.eqv (dot a (scale k b)) (k * dot a b) :=
  WRat.eqv_trans (dot_comm a (scale k b))
    (WRat.eqv_trans (dot_scale_left k b a) (WRat.mul_eqv_mul (WRat.eqv_refl k) (dot_comm b a)))

theorem normSq_scale (k : WRat) (a : Vec3Q) :
    WRat.eqv (normSq (scale k a)) ((k * k) * normSq a) := by
  unfold normSq
  exact WRat.eqv_trans (dot_scale_left k a (scale k a))
    (WRat.eqv_trans (WRat.mul_eqv_mul (WRat.eqv_refl k) (dot_scale_right k a a))
      (WRat.eqv_symm (WRat.mul_assoc k k (dot a a))))

/-- Exact 3D rational Cauchy-Schwarz inequality via Lagrange's sum-of-squares identity:
    `(a · b)² ≤ ‖a‖² · ‖b‖²` in `WRat`! -/
theorem cauchy_schwarz (a b : Vec3Q) :
    WRat.le (dot a b * dot a b) (normSq a * normSq b) := by
  -- Express `a` and `b` over common positive denominators `Da`, `Db` so the identity reduces to exact `Int`!
  let Da : Nat := a.x.den * (a.y.den * a.z.den)
  have hDaPos : Da > 0 := Nat.mul_pos a.x.denPos (Nat.mul_pos a.y.denPos a.z.denPos)
  let Db : Nat := b.x.den * (b.y.den * b.z.den)
  have hDbPos : Db > 0 := Nat.mul_pos b.x.denPos (Nat.mul_pos b.y.denPos b.z.denPos)
  let ax : Int := a.x.num * ((a.y.den : Int) * (a.z.den : Int))
  let ay : Int := a.y.num * ((a.x.den : Int) * (a.z.den : Int))
  let az : Int := a.z.num * ((a.x.den : Int) * (a.y.den : Int))
  let bx : Int := b.x.num * ((b.y.den : Int) * (b.z.den : Int))
  let by_ : Int := b.y.num * ((b.x.den : Int) * (b.z.den : Int))
  let bz : Int := b.z.num * ((b.x.den : Int) * (b.y.den : Int))
  have hax : WRat.eqv a.x ⟨ax, Da, hDaPos⟩ := by
    unfold WRat.eqv; dsimp only [ax, Da]; simp only [Int.natCast_mul]
    rw [Int.mul_assoc, Int.mul_comm (a.x.den : Int) ((a.y.den : Int) * (a.z.den : Int)), ← Int.mul_assoc]
  have hay : WRat.eqv a.y ⟨ay, Da, hDaPos⟩ := by
    unfold WRat.eqv; dsimp only [ay, Da]; simp only [Int.natCast_mul]
    calc a.y.num * (↑a.x.den * (↑a.y.den * ↑a.z.den))
        = a.y.num * (↑a.y.den * (↑a.x.den * ↑a.z.den)) := by
          congr 1; rw [← Int.mul_assoc, Int.mul_comm (↑a.x.den : Int) (↑a.y.den : Int), Int.mul_assoc]
      _ = a.y.num * (↑a.x.den * ↑a.z.den) * ↑a.y.den := by
          rw [Int.mul_comm (↑a.y.den : Int) ((↑a.x.den : Int) * ↑a.z.den), ← Int.mul_assoc]
  have haz : WRat.eqv a.z ⟨az, Da, hDaPos⟩ := by
    unfold WRat.eqv; dsimp only [az, Da]; simp only [Int.natCast_mul]
    calc a.z.num * (↑a.x.den * (↑a.y.den * ↑a.z.den))
        = a.z.num * ((↑a.x.den * ↑a.y.den) * ↑a.z.den) := by rw [Int.mul_assoc]
      _ = a.z.num * (↑a.x.den * ↑a.y.den) * ↑a.z.den := by rw [← Int.mul_assoc]
  have hbx : WRat.eqv b.x ⟨bx, Db, hDbPos⟩ := by
    unfold WRat.eqv; dsimp only [bx, Db]; simp only [Int.natCast_mul]
    rw [Int.mul_assoc, Int.mul_comm (b.x.den : Int) ((b.y.den : Int) * (b.z.den : Int)), ← Int.mul_assoc]
  have hby : WRat.eqv b.y ⟨by_, Db, hDbPos⟩ := by
    unfold WRat.eqv; dsimp only [by_, Db]; simp only [Int.natCast_mul]
    calc b.y.num * (↑b.x.den * (↑b.y.den * ↑b.z.den))
        = b.y.num * (↑b.y.den * (↑b.x.den * ↑b.z.den)) := by
          congr 1; rw [← Int.mul_assoc, Int.mul_comm (↑b.x.den : Int) (↑b.y.den : Int), Int.mul_assoc]
      _ = b.y.num * (↑b.x.den * ↑b.z.den) * ↑b.y.den := by
          rw [Int.mul_comm (↑b.y.den : Int) ((↑b.x.den : Int) * ↑b.z.den), ← Int.mul_assoc]
  have hbz : WRat.eqv b.z ⟨bz, Db, hDbPos⟩ := by
    unfold WRat.eqv; dsimp only [bz, Db]; simp only [Int.natCast_mul]
    calc b.z.num * (↑b.x.den * (↑b.y.den * ↑b.z.den))
        = b.z.num * ((↑b.x.den * ↑b.y.den) * ↑b.z.den) := by rw [Int.mul_assoc]
      _ = b.z.num * (↑b.x.den * ↑b.y.den) * ↑b.z.den := by rw [← Int.mul_assoc]
  have hsumSameDen : ∀ (p q : Int) (d : Nat) (hd : d > 0),
      WRat.eqv (WRat.add ⟨p, d, hd⟩ ⟨q, d, hd⟩) ⟨p + q, d, hd⟩ := by
    intro p q d hd
    unfold WRat.eqv WRat.add
    simp only [Int.natCast_mul, Int.add_mul]
    rw [Int.mul_assoc, Int.mul_assoc]
  have hdot_eqv : ∀ (u1 u2 u3 v1 v2 v3 : Int) (du dv : Nat) (hdu : du > 0) (hdv : dv > 0),
      WRat.eqv
        (dot ⟨⟨u1, du, hdu⟩, ⟨u2, du, hdu⟩, ⟨u3, du, hdu⟩⟩
             ⟨⟨v1, dv, hdv⟩, ⟨v2, dv, hdv⟩, ⟨v3, dv, hdv⟩⟩)
        ⟨u1 * v1 + (u2 * v2 + u3 * v3), du * dv, Nat.mul_pos hdu hdv⟩ := by
    intro u1 u2 u3 v1 v2 v3 du dv hdu hdv
    unfold dot
    have h23 := hsumSameDen (u2 * v2) (u3 * v3) (du * dv) (Nat.mul_pos hdu hdv)
    exact WRat.eqv_trans (WRat.add_eqv_add (WRat.eqv_refl _) h23)
      (hsumSameDen (u1 * v1) (u2 * v2 + u3 * v3) (du * dv) (Nat.mul_pos hdu hdv))
  have hdotAB : WRat.eqv (dot a b)
      ⟨ax * bx + (ay * by_ + az * bz), Da * Db, Nat.mul_pos hDaPos hDbPos⟩ := by
    have h1 : WRat.eqv (dot a b)
        (dot ⟨⟨ax, Da, hDaPos⟩, ⟨ay, Da, hDaPos⟩, ⟨az, Da, hDaPos⟩⟩
             ⟨⟨bx, Db, hDbPos⟩, ⟨by_, Db, hDbPos⟩, ⟨bz, Db, hDbPos⟩⟩) := by
      unfold dot
      exact WRat.add_eqv_add (WRat.mul_eqv_mul hax hbx)
        (WRat.add_eqv_add (WRat.mul_eqv_mul hay hby) (WRat.mul_eqv_mul haz hbz))
    exact WRat.eqv_trans h1 (hdot_eqv ax ay az bx by_ bz Da Db hDaPos hDbPos)
  have hnormA : WRat.eqv (normSq a)
      ⟨ax * ax + (ay * ay + az * az), Da * Da, Nat.mul_pos hDaPos hDaPos⟩ := by
    have h1 : WRat.eqv (normSq a)
        (dot ⟨⟨ax, Da, hDaPos⟩, ⟨ay, Da, hDaPos⟩, ⟨az, Da, hDaPos⟩⟩
             ⟨⟨ax, Da, hDaPos⟩, ⟨ay, Da, hDaPos⟩, ⟨az, Da, hDaPos⟩⟩) := by
      unfold normSq dot
      exact WRat.add_eqv_add (WRat.mul_eqv_mul hax hax)
        (WRat.add_eqv_add (WRat.mul_eqv_mul hay hay) (WRat.mul_eqv_mul haz haz))
    exact WRat.eqv_trans h1 (hdot_eqv ax ay az ax ay az Da Da hDaPos hDaPos)
  have hnormB : WRat.eqv (normSq b)
      ⟨bx * bx + (by_ * by_ + bz * bz), Db * Db, Nat.mul_pos hDbPos hDbPos⟩ := by
    have h1 : WRat.eqv (normSq b)
        (dot ⟨⟨bx, Db, hDbPos⟩, ⟨by_, Db, hDbPos⟩, ⟨bz, Db, hDbPos⟩⟩
             ⟨⟨bx, Db, hDbPos⟩, ⟨by_, Db, hDbPos⟩, ⟨bz, Db, hDbPos⟩⟩) := by
      unfold normSq dot
      exact WRat.add_eqv_add (WRat.mul_eqv_mul hbx hbx)
        (WRat.add_eqv_add (WRat.mul_eqv_mul hby hby) (WRat.mul_eqv_mul hbz hbz))
    exact WRat.eqv_trans h1 (hdot_eqv bx by_ bz bx by_ bz Db Db hDbPos hDbPos)
  -- Exact integer Lagrange identity:
  -- `(ax^2 + ay^2 + az^2)(bx^2 + by_^2 + bz^2) - (ax*bx + ay*by_ + az*bz)^2`
  -- `= (ay*bz - az*by_)^2 + (az*bx - ax*bz)^2 + (ax*by_ - ay*bx)^2 ≥ 0`
  have hint_cs : (ax * bx + (ay * by_ + az * bz)) * (ax * bx + (ay * by_ + az * bz)) ≤
      (ax * ax + (ay * ay + az * az)) * (bx * bx + (by_ * by_ + bz * bz)) := by
    have hsq : ∀ z : Int, 0 ≤ z * z := fun z => by
      by_cases h : 0 ≤ z
      · exact Int.mul_nonneg h h
      · have hn : 0 ≤ -z := by omega
        simpa [Int.neg_mul, Int.mul_neg] using Int.mul_nonneg hn hn
    have hnonneg :
        0 ≤ (ay * bz - az * by_) * (ay * bz - az * by_) +
            (az * bx - ax * bz) * (az * bx - ax * bz) +
            (ax * by_ - ay * bx) * (ax * by_ - ay * bx) := by
      have s1 := hsq (ay * bz - az * by_)
      have s2 := hsq (az * bx - ax * bz)
      have s3 := hsq (ax * by_ - ay * bx)
      omega
    have hlag :
        (ax * ax + (ay * ay + az * az)) * (bx * bx + (by_ * by_ + bz * bz)) -
        (ax * bx + (ay * by_ + az * bz)) * (ax * bx + (ay * by_ + az * bz)) =
        (ay * bz - az * by_) * (ay * bz - az * by_) +
        (az * bx - ax * bz) * (az * bx - ax * bz) +
        (ax * by_ - ay * bx) * (ax * by_ - ay * bx) := by
      have e_ab : ∀ u v : Int, (u - v) * (u - v) = u * u - 2 * (u * v) + v * v := by
        intro u v
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm v u]
        omega
      have e_p : ∀ u v : Int, (u + v) * (u + v) = u * u + 2 * (u * v) + v * v := by
        intro u v
        rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm v u]
        omega
      have m4 : ∀ p q r s : Int, (p * q) * (r * s) = (p * r) * (q * s) := by
        intro p q r s
        rw [Int.mul_assoc, ← Int.mul_assoc q, Int.mul_comm q r, Int.mul_assoc r, ← Int.mul_assoc]
      have m4' : ∀ p q r s : Int, (p * q) * (r * s) = (p * s) * (q * r) := by
        intro p q r s
        rw [Int.mul_comm r s]; exact m4 p q s r
      have c1 : (ay * bz) * (az * by_) = (ay * by_) * (az * bz) := by
        calc (ay * bz) * (az * by_) = (ay * az) * (bz * by_) := m4 ay bz az by_
          _ = (ay * by_) * (az * bz) := m4' ay az bz by_
      have c2 : (az * bx) * (ax * bz) = (ax * bx) * (az * bz) := by
        calc (az * bx) * (ax * bz) = (az * ax) * (bx * bz) := m4 az bx ax bz
          _ = (ax * az) * (bx * bz) := by rw [Int.mul_comm az ax]
          _ = (ax * bx) * (az * bz) := m4 ax az bx bz
      have c3 : (ax * by_) * (ay * bx) = (ax * bx) * (ay * by_) := by
        calc (ax * by_) * (ay * bx) = (ax * bx) * (by_ * ay) := m4' ax by_ ay bx
          _ = (ax * bx) * (ay * by_) := by rw [Int.mul_comm by_ ay]
      have d1 : (ay * ay) * (bz * bz) = (ay * bz) * (ay * bz) := m4 ay ay bz bz
      have d2 : (az * az) * (by_ * by_) = (az * by_) * (az * by_) := m4 az az by_ by_
      have d3 : (az * az) * (bx * bx) = (az * bx) * (az * bx) := m4 az az bx bx
      have d4 : (ax * ax) * (bz * bz) = (ax * bz) * (ax * bz) := m4 ax ax bz bz
      have d5 : (ax * ax) * (by_ * by_) = (ax * by_) * (ax * by_) := m4 ax ax by_ by_
      have d6 : (ay * ay) * (bx * bx) = (ay * bx) * (ay * bx) := m4 ay ay bx bx
      have d7 : (ax * ax) * (bx * bx) = (ax * bx) * (ax * bx) := m4 ax ax bx bx
      have d8 : (ay * ay) * (by_ * by_) = (ay * by_) * (ay * by_) := m4 ay ay by_ by_
      have d9 : (az * az) * (bz * bz) = (az * bz) * (az * bz) := m4 az az bz bz
      rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add,
          Int.mul_add, Int.mul_add, Int.mul_add,
          e_p (ax * bx) (ay * by_ + az * bz), e_p (ay * by_) (az * bz),
          Int.mul_add (ax * bx) (ay * by_) (az * bz),
          e_ab (ay * bz) (az * by_), e_ab (az * bx) (ax * bz), e_ab (ax * by_) (ay * bx),
          c1, c2, c3, d1, d2, d3, d4, d5, d6, d7, d8, d9]
      omega
    omega
  have hle_rat : WRat.le
      (WRat.mul ⟨ax * bx + (ay * by_ + az * bz), Da * Db, Nat.mul_pos hDaPos hDbPos⟩
                ⟨ax * bx + (ay * by_ + az * bz), Da * Db, Nat.mul_pos hDaPos hDbPos⟩)
      (WRat.mul ⟨ax * ax + (ay * ay + az * az), Da * Da, Nat.mul_pos hDaPos hDaPos⟩
                ⟨bx * bx + (by_ * by_ + bz * bz), Db * Db, Nat.mul_pos hDbPos hDbPos⟩) := by
    unfold WRat.le WRat.mul
    simp only [Int.natCast_mul]
    have hdenEq : ((Da : Int) * (Db : Int)) * ((Da : Int) * (Db : Int)) =
        ((Da : Int) * (Da : Int)) * ((Db : Int) * (Db : Int)) := by
      rw [Int.mul_assoc, ← Int.mul_assoc (Db : Int), Int.mul_comm (Db : Int) (Da : Int),
          Int.mul_assoc (Da : Int), ← Int.mul_assoc]
    rw [hdenEq]
    have hdenNN : (0 : Int) ≤ ((Da : Int) * (Da : Int)) * ((Db : Int) * (Db : Int)) := by
      have ha : (0 : Int) ≤ (Da : Int) := by omega
      have hb : (0 : Int) ≤ (Db : Int) := by omega
      exact Int.mul_nonneg (Int.mul_nonneg ha ha) (Int.mul_nonneg hb hb)
    exact Int.mul_le_mul_of_nonneg_right hint_cs hdenNN
  exact WRat.le_of_eqv_left (WRat.mul_eqv_mul hdotAB hdotAB)
    (WRat.le_of_eqv_right hle_rat (WRat.eqv_symm (WRat.mul_eqv_mul hnormA hnormB)))

/-- For any two sub-unit vectors (`‖a‖² ≤ 1, ‖b‖² ≤ 1`, in particular unit vectors),
    their exact dot product satisfies `a · b ≤ 1`. -/
theorem dot_le_one_of_subUnit {a b : Vec3Q} (ha : isSubUnit a) (hb : isSubUnit b) :
    WRat.le (dot a b) WRat.one := by
  have hcs := cauchy_schwarz a b
  have hprod : WRat.le (normSq a * normSq b) WRat.one :=
    WRat.le_trans
      (WRat.le_of_eqv_right (WRat.mul_le_mul_of_nonneg_left (normSq_nonneg a) hb)
        (WRat.mul_one (normSq a)))
      ha
  exact wrat_le_one_of_sq_le_one (WRat.le_trans hcs hprod)

end Vec3Q

/-- Clamped geometric cosine `max(0, n · d)` derived directly from `Vec3Q.dot`. -/
def clampedDot (n d : Vec3Q) : WRat :=
  WRat.max WRat.zero (Vec3Q.dot n d)

/-- `clampedDot n d` lies strictly in `[0, 1]` for any sub-unit (or unit) vectors `n, d`. -/
theorem clampedDot_bounds {n d : Vec3Q} (hn : Vec3Q.isSubUnit n) (hd : Vec3Q.isSubUnit d) :
    WRat.le WRat.zero (clampedDot n d) ∧ WRat.le (clampedDot n d) WRat.one := by
  unfold clampedDot WRat.max
  by_cases h : WRat.ble WRat.zero (Vec3Q.dot n d) = true
  · simp only [h, ↓reduceIte]
    exact ⟨(WRat.ble_iff _ _).mp h, Vec3Q.dot_le_one_of_subUnit hn hd⟩
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    exact ⟨WRat.le_refl WRat.zero, by unfold WRat.le WRat.zero WRat.one; decide⟩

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

/-- Normalized Lambertian + Blinn-Phong BRDF factor `ρ(n, wh) = ρ_d + ρ_s * max(0, n · wh)^k`
    (already normalized by `π` so cosine-weighted hemispherical quadrature sums to `≤ 1`
    without double-multiplying `cos θ_i`). -/
def brdfValue (mat : PBRMaterial) (n wh : Vec3Q) : WRat :=
  mat.diffuseAlbedo + mat.specularAlbedo * wratPow (clampedDot n wh) mat.shininess

/-- Exact `[0, 1]` bounds on `brdfValue mat n wh` for any sub-unit normal `n` and half-vector `wh`. -/
theorem brdfValue_bounds (mat : PBRMaterial) {n wh : Vec3Q}
    (hn : Vec3Q.isSubUnit n) (hwh : Vec3Q.isSubUnit wh) :
    WRat.le WRat.zero (brdfValue mat n wh) ∧ WRat.le (brdfValue mat n wh) WRat.one := by
  obtain ⟨hh0, hh1⟩ := clampedDot_bounds hn hwh
  have hpow0 := wratPow_nonneg hh0 mat.shininess
  have hpow1 := wratPow_le_one hh0 hh1 mat.shininess
  have hspec0 := WRat.mul_nonneg mat.specularNonneg hpow0
  have hspecLe := WRat.le_of_eqv_right
    (WRat.mul_le_mul_of_nonneg_left mat.specularNonneg hpow1) (WRat.mul_one mat.specularAlbedo)
  unfold brdfValue
  refine ⟨WRat.le_of_eqv_left (WRat.eqv_symm (WRat.add_zero WRat.zero))
            (WRat.add_le_add mat.diffuseNonneg hspec0),
          WRat.le_trans (WRat.add_le_add (WRat.le_refl mat.diffuseAlbedo) hspecLe) mat.energyBound⟩

/-- Geometric cosine-weighted outgoing radiance derived directly from `Vec3Q.dot`:
    `L_out(n, wi, wh, L_in) = (ρ_d + ρ_s * max(0, n · wh)^k) * max(0, n · wi) * L_in`. -/
def geometricOutgoingRadiance (mat : PBRMaterial) (n wi wh : Vec3Q) (L_in : WRat) : WRat :=
  outgoingRadiance mat (clampedDot n wi) (clampedDot n wh) L_in

/-- Proved geometric PBR energy conservation theorem directly from `Vec3Q.dot`:
    for any sub-unit (or unit) normal `n`, light direction `wi`, and half-vector `wh`,
    `0 ≤ geometricOutgoingRadiance mat n wi wh L_in ≤ L_in`. -/
theorem geometric_brdf_energy_conserving (mat : PBRMaterial) (n wi wh : Vec3Q) (L_in : WRat)
    (hn : Vec3Q.isSubUnit n) (hwi : Vec3Q.isSubUnit wi) (hwh : Vec3Q.isSubUnit wh)
    (hLin : WRat.le WRat.zero L_in) :
    WRat.le WRat.zero (geometricOutgoingRadiance mat n wi wh L_in) ∧
    WRat.le (geometricOutgoingRadiance mat n wi wh L_in) L_in := by
  obtain ⟨hi0, hi1⟩ := clampedDot_bounds hn hwi
  obtain ⟨hh0, hh1⟩ := clampedDot_bounds hn hwh
  exact brdf_energy_conserving mat (clampedDot n wi) (clampedDot n wh) L_in hi0 hi1 hh0 hh1 hLin

/-- Single discrete cosine-weighted hemisphere quadrature sample for Kajiya's Rendering Equation.
    - `lightDir`, `halfDir`: 3D directions (`Vec3Q`) whose cosines are derived via `Vec3Q.dot`
    - `cosSolidAngleWeight`: normalized cosine-weighted solid-angle quadrature weight
      `w_s = (1/π) * max(0, n · ω_i) * Δω_s` (already incorporates `cos θ_i`, so `∑ w_s ≤ 1`
      and `cos θ_i` is NEVER double-multiplied!). -/
structure LightSample where
  lightDir            : Vec3Q
  halfDir             : Vec3Q
  incomingRadiance    : WRat
  cosSolidAngleWeight : WRat
  deriving Repr

/-- Discrete Kajiya Rendering Equation quadrature using normalized cosine-weighted solid-angle
    weights `w_s` (NO double-multiplication of `cos θ_i`):
    `L_o = L_e + ∑_{s ∈ samples} w_s * ρ(n, s.halfDir) * L_i(s)`. -/
def kajiyaRadiance (emission : WRat) (mat : PBRMaterial) (normal : Vec3Q)
    (samples : List LightSample) : WRat :=
  emission + samples.foldr
    (fun s acc => s.cosSolidAngleWeight * (brdfValue mat normal s.halfDir * s.incomingRadiance) + acc)
    WRat.zero

/-- Sum of cosine-weighted solid-angle quadrature weights over a sample list. -/
def totalQuadWeight (samples : List LightSample) : WRat :=
  samples.foldr (fun s acc => s.cosSolidAngleWeight + acc) WRat.zero

/-- Admissibility of a single light sample with upper irradiance bound `maxIrr`. -/
def ValidLightSample (normal : Vec3Q) (maxIrr : WRat) (s : LightSample) : Prop :=
  Vec3Q.isSubUnit s.lightDir ∧
  Vec3Q.isSubUnit s.halfDir ∧
  WRat.le WRat.zero (Vec3Q.dot normal s.lightDir) ∧
  WRat.le WRat.zero s.cosSolidAngleWeight ∧
  WRat.le WRat.zero s.incomingRadiance ∧
  WRat.le s.incomingRadiance maxIrr

private theorem kajiyaQuadSum_le (mat : PBRMaterial) (normal : Vec3Q) (maxIrr : WRat)
    (hn : Vec3Q.isSubUnit normal) (samples : List LightSample)
    (hvalid : ∀ s ∈ samples, ValidLightSample normal maxIrr s) :
    WRat.le
      (samples.foldr
        (fun s acc => s.cosSolidAngleWeight * (brdfValue mat normal s.halfDir * s.incomingRadiance) + acc)
        WRat.zero)
      (totalQuadWeight samples * maxIrr) := by
  induction samples with
  | nil =>
    simp only [List.foldr_nil, totalQuadWeight]
    exact WRat.le_of_eqv (WRat.eqv_symm (WRat.zero_mul maxIrr))
  | cons s rest ih =>
    have hs := hvalid s (List.Mem.head rest)
    have hrest := ih (fun x hx => hvalid x (List.Mem.tail s hx))
    obtain ⟨_, hwh, _, hw0, hL0, hLmax⟩ := hs
    have ⟨_, hbrdfLe1⟩ := brdfValue_bounds mat hn hwh
    have houtLe : WRat.le (brdfValue mat normal s.halfDir * s.incomingRadiance) s.incomingRadiance :=
      WRat.le_of_eqv_right (WRat.mul_le_mul_of_nonneg_right hL0 hbrdfLe1)
        (WRat.one_mul s.incomingRadiance)
    have hterm : WRat.le (s.cosSolidAngleWeight * (brdfValue mat normal s.halfDir * s.incomingRadiance))
                         (s.cosSolidAngleWeight * maxIrr) :=
      WRat.mul_le_mul_of_nonneg_left hw0 (WRat.le_trans houtLe hLmax)
    simp only [List.foldr_cons, totalQuadWeight]
    have hsum := WRat.add_le_add hterm hrest
    exact WRat.le_of_eqv_right hsum
      (WRat.eqv_symm (WRat.add_mul_distrib s.cosSolidAngleWeight (totalQuadWeight rest) maxIrr))

/-- Proved global Kajiya Rendering Equation energy bound:
    under normalized cosine-weighted hemisphere quadrature (`∑ w_s ≤ 1`, no double-counted
    `cos θ_i`), total radiance never exceeds `emission + maxIrradiance`. -/
theorem kajiyaRadiance_energy_bound (emission maxIrr : WRat) (mat : PBRMaterial) (normal : Vec3Q)
    (samples : List LightSample)
    (hn : Vec3Q.isSubUnit normal)
    (hmax : WRat.le WRat.zero maxIrr)
    (hw : WRat.le (totalQuadWeight samples) WRat.one)
    (hvalid : ∀ s ∈ samples, ValidLightSample normal maxIrr s) :
    WRat.le (kajiyaRadiance emission mat normal samples) (emission + maxIrr) := by
  unfold kajiyaRadiance
  have h1 := kajiyaQuadSum_le mat normal maxIrr hn samples hvalid
  have h2 := WRat.le_of_eqv_right (WRat.mul_le_mul_of_nonneg_right hmax hw) (WRat.one_mul maxIrr)
  exact WRat.add_le_add (WRat.le_refl emission) (WRat.le_trans h1 h2)

/-- Pure unit-albedo Lambertian material (`ρ_d = 1, ρ_s = 0`) for the White Furnace Test. -/
def whiteLambertian : PBRMaterial :=
  { diffuseAlbedo  := WRat.one
    specularAlbedo := WRat.zero
    shininess      := 1
    diffuseNonneg  := by unfold WRat.le WRat.zero WRat.one; decide
    specularNonneg := WRat.le_refl WRat.zero
    energyBound    := WRat.le_of_eqv (WRat.add_zero WRat.one) }

/-- **White Furnace Conservation Test (`kajiyaRadiance_white_furnace`):**
    Under a uniform constant environment `L_i(s) ≈ L_0` and exact cosine-weighted hemispherical
    quadrature `∑ w_s ≈ 1`, a unit-albedo Lambertian surface (`ρ_d = 1, ρ_s = 0`) reflects
    EXACTLY `L_0` (proving `cos θ_i` is NOT double-multiplied!). -/
theorem kajiyaRadiance_white_furnace (normal : Vec3Q) (L0 : WRat)
    (samples : List LightSample)
    (hw : WRat.eqv (totalQuadWeight samples) WRat.one)
    (hconst : ∀ s ∈ samples, WRat.eqv s.incomingRadiance L0) :
    WRat.eqv (kajiyaRadiance WRat.zero whiteLambertian normal samples) L0 := by
  have hfold : ∀ (ss : List LightSample),
      (∀ s ∈ ss, WRat.eqv s.incomingRadiance L0) →
      WRat.eqv
        (ss.foldr (fun s acc =>
          s.cosSolidAngleWeight * (brdfValue whiteLambertian normal s.halfDir * s.incomingRadiance) + acc)
          WRat.zero)
        (totalQuadWeight ss * L0) := by
    intro ss
    induction ss with
    | nil =>
      intro _
      simp only [List.foldr_nil, totalQuadWeight]
      exact WRat.eqv_symm (WRat.zero_mul L0)
    | cons s rest ih =>
      intro hc
      have hs := hc s (List.Mem.head rest)
      have hrest := ih (fun x hx => hc x (List.Mem.tail s hx))
      have hbrdf : WRat.eqv (brdfValue whiteLambertian normal s.halfDir) WRat.one := by
        unfold brdfValue whiteLambertian
        exact WRat.eqv_trans (WRat.add_eqv_add (WRat.eqv_refl WRat.one) (WRat.zero_mul _))
          (WRat.add_zero WRat.one)
      have hterm : WRat.eqv
          (s.cosSolidAngleWeight * (brdfValue whiteLambertian normal s.halfDir * s.incomingRadiance))
          (s.cosSolidAngleWeight * L0) :=
        WRat.mul_eqv_mul (WRat.eqv_refl s.cosSolidAngleWeight)
          (WRat.eqv_trans (WRat.mul_eqv_mul hbrdf hs) (WRat.one_mul L0))
      simp only [List.foldr_cons, totalQuadWeight]
      exact WRat.eqv_trans (WRat.add_eqv_add hterm hrest)
        (WRat.eqv_symm (WRat.add_mul_distrib s.cosSolidAngleWeight (totalQuadWeight rest) L0))
  unfold kajiyaRadiance
  exact WRat.eqv_trans (WRat.zero_add _)
    (WRat.eqv_trans (hfold samples hconst)
      (WRat.eqv_trans (WRat.mul_eqv_mul hw (WRat.eqv_refl L0)) (WRat.one_mul L0)))

/-- Deterministic `Real ± eps` radiance error bound predicate (`|estimate - exact| ≤ eps`). -/
def MonteCarloRadianceBound (estimate exactRadiance eps : WRat) : Prop :=
  RealBound estimate exactRadiance eps

/-- Deterministic convex-combination error enclosure for uniform quadrature averaging:
    if every individual quadrature estimate in a non-empty batch already satisfies
    `|est_i - exact| ≤ eps`, then their exact rational uniform average preserves the same
    deterministic error bound `|avg - exact| ≤ eps` (convexity of the `± eps` ball).
    For genuine probabilistic `O(1/N)` variance concentration over an `EntropyTape`
    distribution, see `mc_chebyshev_concentration` below! -/
theorem quadrature_convex_enclosure (estimates : List WRat) (exact eps : WRat)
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

/-- Deprecated compatibility alias for `quadrature_convex_enclosure` (deterministic convex
    enclosure only — use `mc_chebyshev_concentration` for genuine finite-sample probabilistic
    Monte Carlo convergence!). -/
theorem mc_average_error_bound (estimates : List WRat) (exact eps : WRat)
    (hne : estimates.length > 0)
    (heps : WRat.le WRat.zero eps)
    (hall : ∀ e ∈ estimates, MonteCarloRadianceBound e exact eps) :
    let sumEst := estimates.foldr (· + ·) WRat.zero
    let invN : WRat := ⟨1, estimates.length, hne⟩
    MonteCarloRadianceBound (invN * sumEst) exact eps :=
  quadrature_convex_enclosure estimates exact eps hne heps hall

/-! ### Genuine Chebyshev Finite-Sample Monte Carlo Concentration over `EntropyTape` Distributions -/

/-- Pure deterministic infinite tape of 64-bit entropy words (matching `HyperProbReflect.EntropyTape`). -/
abbrev EntropyTape := Nat → U64

/-- Exact float-free finite probability distribution over `A` with nonnegative `WRat` weights
    summing to `1`. -/
structure TapeDist (A : Type) where
  entries       : List (A × WRat)
  weightsNonneg : ∀ p ∈ entries, WRat.le WRat.zero p.2
  sumOne        : WRat.eqv (entries.foldr (fun p acc => p.2 + acc) WRat.zero) WRat.one

/-- Point-mass (Dirac) `TapeDist`. -/
def TapeDist.pure {A : Type} (a : A) : TapeDist A where
  entries       := [(a, WRat.one)]
  weightsNonneg := by
    intro p hp
    simp only [List.mem_singleton] at hp
    subst hp
    unfold WRat.le WRat.zero WRat.one
    simp
  sumOne        := WRat.add_zero WRat.one

/-- Pushforward of a `TapeDist` along a deterministic function `f`. -/
def TapeDist.map {A B : Type} (f : A → B) (d : TapeDist A) : TapeDist B where
  entries       := d.entries.map (fun p => (f p.1, p.2))
  weightsNonneg := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact d.weightsNonneg q hq
  sumOne        := by
    have h : ∀ (es : List (A × WRat)),
        (es.map (fun p => (f p.1, p.2))).foldr (fun p acc => p.2 + acc) WRat.zero =
        es.foldr (fun p acc => p.2 + acc) WRat.zero := by
      intro es; induction es with | nil => rfl | cons q r ih => simp [ih]
    rw [h]; exact d.sumOne

/-- Exact rational expectation `E_{x ~ d}[X x]`. -/
def expectation {A : Type} (d : TapeDist A) (X : A → WRat) : WRat :=
  d.entries.foldr (fun p acc => p.2 * X p.1 + acc) WRat.zero

/-- Exact rational variance `Var_{x ~ d}[X x] = E[(X - E[X])^2]`. -/
def variance {A : Type} (d : TapeDist A) (X : A → WRat) : WRat :=
  let μ := expectation d X
  expectation d (fun a => (X a - μ) * (X a - μ))

/-- Exact rational event probability `Pr_{x ~ d}[ev x = true]`. -/
def eventProb {A : Type} (d : TapeDist A) (ev : A → Bool) : WRat :=
  d.entries.foldr (fun p acc => (if ev p.1 then p.2 else WRat.zero) + acc) WRat.zero

theorem expectation_map {A B : Type} (f : A → B) (d : TapeDist A) (X : B → WRat) :
    expectation (d.map f) X = expectation d (fun a => X (f a)) := by
  unfold expectation TapeDist.map
  dsimp only
  induction d.entries with
  | nil => rfl
  | cons p r ih => simp [ih]

theorem eventProb_map {A B : Type} (f : A → B) (d : TapeDist A) (ev : B → Bool) :
    eventProb (d.map f) ev = eventProb d (fun a => ev (f a)) := by
  unfold eventProb TapeDist.map
  dsimp only
  induction d.entries with
  | nil => rfl
  | cons p r ih => simp [ih]

private theorem foldr_wrat_add {A : Type} (es : List (A × WRat)) (f g : A × WRat → WRat) :
    WRat.eqv
      (es.foldr (fun p acc => (f p + g p) + acc) WRat.zero)
      (es.foldr (fun p acc => f p + acc) WRat.zero + es.foldr (fun p acc => g p + acc) WRat.zero) := by
  induction es with
  | nil => exact WRat.eqv_symm (WRat.add_zero WRat.zero)
  | cons p r ih =>
    simp only [List.foldr_cons]
    exact WRat.eqv_trans (WRat.add_eqv_add (WRat.eqv_refl _) ih)
      (wrat_add_four_swap (f p) (g p) _ _)

private theorem foldr_wrat_mul_left {A : Type} (es : List (A × WRat)) (c : WRat) (f : A × WRat → WRat) :
    WRat.eqv
      (es.foldr (fun p acc => c * f p + acc) WRat.zero)
      (c * es.foldr (fun p acc => f p + acc) WRat.zero) := by
  induction es with
  | nil => exact WRat.eqv_symm (WRat.mul_zero c)
  | cons p r ih =>
    simp only [List.foldr_cons]
    exact WRat.eqv_trans (WRat.add_eqv_add (WRat.eqv_refl _) ih)
      (WRat.eqv_symm (WRat.mul_add_distrib c (f p) _))

private theorem foldr_wrat_congr {A : Type} (es : List (A × WRat)) (f g : A × WRat → WRat)
    (h : ∀ p ∈ es, WRat.eqv (f p) (g p)) :
    WRat.eqv (es.foldr (fun p acc => f p + acc) WRat.zero)
             (es.foldr (fun p acc => g p + acc) WRat.zero) := by
  induction es with
  | nil => exact WRat.eqv_refl WRat.zero
  | cons p r ih =>
    simp only [List.foldr_cons]
    exact WRat.add_eqv_add (h p (List.Mem.head r)) (ih (fun q hq => h q (List.Mem.tail p hq)))

private theorem foldr_wrat_le {A : Type} (es : List (A × WRat)) (f g : A × WRat → WRat)
    (h : ∀ p ∈ es, WRat.le (f p) (g p)) :
    WRat.le (es.foldr (fun p acc => f p + acc) WRat.zero)
            (es.foldr (fun p acc => g p + acc) WRat.zero) := by
  induction es with
  | nil => exact WRat.le_refl WRat.zero
  | cons p r ih =>
    simp only [List.foldr_cons]
    exact WRat.add_le_add (h p (List.Mem.head r)) (ih (fun q hq => h q (List.Mem.tail p hq)))

private theorem foldr_wrat_append {A : Type} (xs ys : List (A × WRat)) (f : A × WRat → WRat) :
    WRat.eqv
      ((xs ++ ys).foldr (fun p acc => f p + acc) WRat.zero)
      (xs.foldr (fun p acc => f p + acc) WRat.zero + ys.foldr (fun p acc => f p + acc) WRat.zero) := by
  induction xs with
  | nil => exact WRat.eqv_symm (WRat.zero_add _)
  | cons p r ih =>
    simp only [List.cons_append, List.foldr_cons]
    exact WRat.eqv_trans (WRat.add_eqv_add (WRat.eqv_refl _) ih)
      (WRat.eqv_symm (WRat.add_assoc (f p) _ _))

theorem expectation_congr {A : Type} (d : TapeDist A) {X Y : A → WRat}
    (h : ∀ p ∈ d.entries, WRat.eqv (X p.1) (Y p.1)) :
    WRat.eqv (expectation d X) (expectation d Y) :=
  foldr_wrat_congr d.entries _ _ (fun p hp => WRat.mul_eqv_mul (WRat.eqv_refl p.2) (h p hp))

theorem expectation_const {A : Type} (d : TapeDist A) (c : WRat) :
    WRat.eqv (expectation d (fun _ => c)) c := by
  unfold expectation
  have h1 := foldr_wrat_congr d.entries (fun p => p.2 * c) (fun p => c * p.2)
    (fun p _ => WRat.mul_comm p.2 c)
  have h2 := foldr_wrat_mul_left d.entries c Prod.snd
  have h3 := WRat.mul_eqv_mul (WRat.eqv_refl c) d.sumOne
  exact WRat.eqv_trans h1 (WRat.eqv_trans h2 (WRat.eqv_trans h3 (WRat.mul_one c)))

theorem expectation_add {A : Type} (d : TapeDist A) (X Y : A → WRat) :
    WRat.eqv (expectation d (fun a => X a + Y a)) (expectation d X + expectation d Y) := by
  unfold expectation
  have h1 := foldr_wrat_congr d.entries
    (fun p => p.2 * (X p.1 + Y p.1)) (fun p => p.2 * X p.1 + p.2 * Y p.1)
    (fun p _ => WRat.mul_add_distrib p.2 (X p.1) (Y p.1))
  exact WRat.eqv_trans h1 (foldr_wrat_add d.entries (fun p => p.2 * X p.1) (fun p => p.2 * Y p.1))

theorem expectation_sub {A : Type} (d : TapeDist A) (X Y : A → WRat) :
    WRat.eqv (expectation d (fun a => X a - Y a)) (expectation d X - expectation d Y) := by
  unfold expectation
  have h1 := foldr_wrat_congr d.entries
    (fun p => p.2 * (X p.1 - Y p.1)) (fun p => p.2 * X p.1 + -(p.2 * Y p.1))
    (fun p _ => wrat_mul_sub p.2 (X p.1) (Y p.1))
  have hneg : ∀ (es : List (A × WRat)) (f : A × WRat → WRat),
      WRat.eqv (es.foldr (fun p acc => -f p + acc) WRat.zero)
               (-(es.foldr (fun p acc => f p + acc) WRat.zero)) := by
    intro es f
    induction es with
    | nil =>
      simp only [List.foldr_nil]
      show WRat.eqv WRat.zero (WRat.neg WRat.zero)
      unfold WRat.eqv WRat.zero WRat.neg; rfl
    | cons p r ih =>
      simp only [List.foldr_cons]
      exact WRat.eqv_trans (WRat.add_eqv_add (WRat.eqv_refl _) ih)
        (WRat.eqv_symm (wrat_neg_add (f p) _))
  exact WRat.eqv_trans h1
    (WRat.eqv_trans (foldr_wrat_add d.entries (fun p => p.2 * X p.1) (fun p => -(p.2 * Y p.1)))
      (WRat.add_eqv_add (WRat.eqv_refl _) (hneg d.entries (fun p => p.2 * Y p.1))))

theorem expectation_scale {A : Type} (d : TapeDist A) (c : WRat) (X : A → WRat) :
    WRat.eqv (expectation d (fun a => c * X a)) (c * expectation d X) := by
  unfold expectation
  have h1 := foldr_wrat_congr d.entries
    (fun p => p.2 * (c * X p.1)) (fun p => c * (p.2 * X p.1))
    (fun p _ => WRat.eqv_trans (WRat.eqv_symm (WRat.mul_assoc p.2 c (X p.1)))
      (WRat.eqv_trans (WRat.mul_eqv_mul (WRat.mul_comm p.2 c) (WRat.eqv_refl _))
        (WRat.mul_assoc c p.2 (X p.1))))
  exact WRat.eqv_trans h1 (foldr_wrat_mul_left d.entries c (fun p => p.2 * X p.1))

theorem expectation_centered_zero {A : Type} (d : TapeDist A) (X : A → WRat) :
    WRat.eqv (expectation d (fun a => X a - expectation d X)) WRat.zero :=
  WRat.eqv_trans (expectation_sub d X (fun _ => expectation d X))
    (WRat.eqv_trans (WRat.sub_eqv_sub (WRat.eqv_refl _) (expectation_const d (expectation d X)))
      (WRat.sub_self_eqv_zero _))

theorem variance_scale {A : Type} (d : TapeDist A) (c : WRat) (X : A → WRat) :
    WRat.eqv (variance d (fun a => c * X a)) ((c * c) * variance d X) := by
  unfold variance
  have hμ := expectation_scale d c X
  have hpt : ∀ p ∈ d.entries,
      WRat.eqv ((c * X p.1 - expectation d (fun a => c * X a)) *
                (c * X p.1 - expectation d (fun a => c * X a)))
               ((c * c) * ((X p.1 - expectation d X) * (X p.1 - expectation d X))) := by
    intro p _
    have hd : WRat.eqv (c * X p.1 - expectation d (fun a => c * X a)) (c * (X p.1 - expectation d X)) :=
      WRat.eqv_trans (WRat.sub_eqv_sub (WRat.eqv_refl _) hμ)
        (WRat.eqv_symm (wrat_mul_sub c (X p.1) (expectation d X)))
    have hsq := WRat.mul_eqv_mul hd hd
    have h4 : ∀ u v : WRat, WRat.eqv ((u * v) * (u * v)) ((u * u) * (v * v)) := fun u v =>
      WRat.eqv_trans (WRat.mul_assoc u v (u * v))
        (WRat.eqv_trans (WRat.mul_eqv_mul (WRat.eqv_refl u) (WRat.eqv_symm (WRat.mul_assoc v u v)))
          (WRat.eqv_trans (WRat.mul_eqv_mul (WRat.eqv_refl u)
                            (WRat.mul_eqv_mul (WRat.mul_comm v u) (WRat.eqv_refl v)))
            (WRat.eqv_trans (WRat.mul_eqv_mul (WRat.eqv_refl u) (WRat.mul_assoc u v v))
              (WRat.eqv_symm (WRat.mul_assoc u u (v * v))))))
    exact WRat.eqv_trans hsq (h4 c (X p.1 - expectation d X))
  exact WRat.eqv_trans (expectation_congr d hpt)
    (expectation_scale d (c * c) (fun a => (X a - expectation d X) * (X a - expectation d X)))

theorem variance_nonneg {A : Type} (d : TapeDist A) (X : A → WRat) :
    WRat.le WRat.zero (variance d X) := by
  unfold variance expectation
  have hzero : WRat.eqv (d.entries.foldr (fun _ acc => WRat.zero + acc) WRat.zero) WRat.zero := by
    induction d.entries with
    | nil => exact WRat.eqv_refl WRat.zero
    | cons _ r ih => simp only [List.foldr_cons]; exact WRat.eqv_trans (WRat.zero_add _) ih
  exact WRat.le_of_eqv_left (WRat.eqv_symm hzero)
    (foldr_wrat_le d.entries _ _ (fun p hp => WRat.mul_nonneg (d.weightsNonneg p hp) (WRat.sq_nonneg _)))

/-- **Exact Finite-Support Markov's Inequality (`wrat_markov_inequality`):**
    For any nonnegative random variable `Y ≥ 0` and strictly positive threshold `t > 0`,
    `Pr[Y ≥ t] ≤ E[Y] / t` in exact float-free `WRat`! -/
theorem wrat_markov_inequality {A : Type} (d : TapeDist A) (Y : A → WRat) (t : WRat)
    (hY : ∀ a, WRat.le WRat.zero (Y a)) (ht : WRat.lt WRat.zero t) :
    WRat.le (eventProb d (fun a => WRat.ble t (Y a))) (expectation d Y * wratInvPos t ht) := by
  have hmul : WRat.le (t * eventProb d (fun a => WRat.ble t (Y a))) (expectation d Y) := by
    unfold eventProb expectation
    have hpull := WRat.eqv_symm (foldr_wrat_mul_left d.entries t
      (fun p => if WRat.ble t (Y p.1) then p.2 else WRat.zero))
    apply WRat.le_of_eqv_left hpull
    apply foldr_wrat_le
    intro p hp
    have hw := d.weightsNonneg p hp
    by_cases h : WRat.ble t (Y p.1) = true
    · simp only [h, ↓reduceIte]
      have htle : WRat.le t (Y p.1) := (WRat.ble_iff t (Y p.1)).mp h
      exact WRat.le_of_eqv_left (WRat.mul_comm t p.2) (WRat.mul_le_mul_of_nonneg_left hw htle)
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      exact WRat.le_of_eqv_left (WRat.mul_zero t) (WRat.mul_nonneg hw (hY p.1))
  have hinvPos := wratInvPos_pos t ht
  have hs := WRat.mul_le_mul_of_nonneg_right (wrat_le_of_lt hinvPos) hmul
  have hl : WRat.eqv ((t * eventProb d (fun a => WRat.ble t (Y a))) * wratInvPos t ht)
                     (eventProb d (fun a => WRat.ble t (Y a))) :=
    WRat.eqv_trans (WRat.mul_eqv_mul (WRat.mul_comm t _) (WRat.eqv_refl _))
      (WRat.eqv_trans (WRat.mul_assoc _ t _)
        (WRat.eqv_trans (WRat.mul_eqv_mul (WRat.eqv_refl _) (wrat_mul_invPos t ht)) (WRat.mul_one _)))
  exact WRat.le_of_eqv_left (WRat.eqv_symm hl) hs

private theorem wrat_sq_abs_eqv (x : WRat) : WRat.eqv (WRat.abs x * WRat.abs x) (x * x) := by
  show WRat.eqv (WRat.mul (WRat.abs x) (WRat.abs x)) (WRat.mul x x)
  unfold WRat.eqv WRat.mul WRat.abs
  simp only [Int.ofNat_eq_natCast, Int.natCast_mul]
  have hsq : (x.num.natAbs : Int) * (x.num.natAbs : Int) = x.num * x.num := by
    by_cases h : 0 ≤ x.num
    · have ha : (x.num.natAbs : Int) = x.num := by omega
      rw [ha]
    · have ha : (x.num.natAbs : Int) = -x.num := by omega
      rw [ha, Int.neg_mul, Int.mul_neg]; simp
  rw [hsq]

private theorem eventProb_mono {A : Type} (d : TapeDist A) (e1 e2 : A → Bool)
    (himp : ∀ a, e1 a = true → e2 a = true) :
    WRat.le (eventProb d e1) (eventProb d e2) := by
  unfold eventProb
  apply foldr_wrat_le
  intro p hp
  cases h1 : e1 p.1 with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases e2 p.1 with
    | false => exact WRat.le_refl WRat.zero
    | true  => exact d.weightsNonneg p hp
  | true =>
    have h2 := himp p.1 h1
    simp only [h2, ↓reduceIte]
    exact WRat.le_refl p.2

/-- **Exact Finite-Support Chebyshev's Inequality (`wrat_chebyshev_inequality`):**
    For ANY random variable `X : A → WRat` over `d : TapeDist A` and ANY `eps > 0`,
    `Pr[|X - E[X]| ≥ eps] ≤ Var[X] / eps²` in exact float-free `WRat`! -/
theorem wrat_chebyshev_inequality {A : Type} (d : TapeDist A) (X : A → WRat) (eps : WRat)
    (heps : WRat.lt WRat.zero eps) :
    WRat.le
      (eventProb d (fun a => WRat.ble eps (WRat.abs (X a - expectation d X))))
      (variance d X * wratInvPos (eps * eps) (wrat_mul_pos heps heps)) := by
  let μ := expectation d X
  have hepsNN := wrat_le_of_lt heps
  have himp : ∀ a, WRat.ble eps (WRat.abs (X a - μ)) = true →
      WRat.ble (eps * eps) ((X a - μ) * (X a - μ)) = true := by
    intro a h
    have hle : WRat.le eps (WRat.abs (X a - μ)) := (WRat.ble_iff _ _).mp h
    have hsq1 := WRat.mul_le_mul_of_nonneg_left hepsNN hle
    have hsq2 := WRat.mul_le_mul_of_nonneg_right (WRat.abs_nonneg (X a - μ)) hle
    have hsq := WRat.le_of_eqv_right (WRat.le_trans hsq1 hsq2) (wrat_sq_abs_eqv (X a - μ))
    exact (WRat.ble_iff _ _).mpr hsq
  exact WRat.le_trans (eventProb_mono d _ _ himp)
    (wrat_markov_inequality d (fun a => (X a - μ) * (X a - μ)) (eps * eps)
      (fun a => WRat.sq_nonneg _) (wrat_mul_pos heps heps))

/-- Exact independent product distribution `d1 ⊗ d2` over `A × B`. -/
def prodDist {A B : Type} (d1 : TapeDist A) (d2 : TapeDist B) : TapeDist (A × B) where
  entries := d1.entries.flatMap (fun p1 => d2.entries.map (fun p2 => ((p1.1, p2.1), p1.2 * p2.2)))
  weightsNonneg := by
    intro p hp
    obtain ⟨p1, hp1, hp2⟩ := List.mem_flatMap.mp hp
    obtain ⟨q2, hq2, rfl⟩ := List.mem_map.mp hp2
    exact WRat.mul_nonneg (d1.weightsNonneg p1 hp1) (d2.weightsNonneg q2 hq2)
  sumOne := by
    have hinner : ∀ (es1 : List (A × WRat)),
        WRat.eqv
          ((es1.flatMap (fun p1 => d2.entries.map (fun p2 => ((p1.1, p2.1), p1.2 * p2.2)))).foldr
            (fun p acc => p.2 + acc) WRat.zero)
          ((es1.foldr (fun p acc => p.2 + acc) WRat.zero) *
           (d2.entries.foldr (fun p acc => p.2 + acc) WRat.zero)) := by
      intro es1
      induction es1 with
      | nil => exact WRat.eqv_symm (WRat.zero_mul _)
      | cons p1 r1 ih =>
        simp only [List.flatMap_cons, List.foldr_cons]
        have happ := foldr_wrat_append
          (d2.entries.map (fun p2 => ((p1.1, p2.1), p1.2 * p2.2)))
          (r1.flatMap (fun p1 => d2.entries.map (fun p2 => ((p1.1, p2.1), p1.2 * p2.2))))
          Prod.snd
        have hmap : ∀ (es2 : List (B × WRat)),
            (es2.map (fun p2 => ((p1.1, p2.1), p1.2 * p2.2))).foldr (fun p acc => p.2 + acc) WRat.zero =
            es2.foldr (fun p2 acc => p1.2 * p2.2 + acc) WRat.zero := by
          intro es2; induction es2 with | nil => rfl | cons q r ih2 => simp [ih2]
        rw [hmap] at happ
        have hmul := foldr_wrat_mul_left d2.entries p1.2 Prod.snd
        exact WRat.eqv_trans happ
          (WRat.eqv_trans (WRat.add_eqv_add hmul ih)
            (WRat.eqv_symm (WRat.add_mul_distrib p1.2 _ _)))
    exact WRat.eqv_trans (hinner d1.entries)
      (WRat.eqv_trans (WRat.mul_eqv_mul d1.sumOne d2.sumOne) (WRat.mul_one WRat.one))

/-- Exact Fubini factorization theorem for independent product expectations:
    `E_{(a,b) ~ d1 ⊗ d2}[f a * g b] ≈ E_{a ~ d1}[f a] * E_{b ~ d2}[g b]`! -/
theorem expectation_prod_mul {A B : Type} (d1 : TapeDist A) (d2 : TapeDist B)
    (f : A → WRat) (g : B → WRat) :
    WRat.eqv (expectation (prodDist d1 d2) (fun p => f p.1 * g p.2))
             (expectation d1 f * expectation d2 g) := by
  unfold expectation prodDist
  dsimp only
  have haux : ∀ (es1 : List (A × WRat)),
      WRat.eqv
        ((es1.flatMap (fun p1 => d2.entries.map (fun p2 => ((p1.1, p2.1), p1.2 * p2.2)))).foldr
          (fun p acc => p.2 * (f p.1.1 * g p.1.2) + acc) WRat.zero)
        ((es1.foldr (fun p1 acc => p1.2 * f p1.1 + acc) WRat.zero) *
         (d2.entries.foldr (fun p2 acc => p2.2 * g p2.1 + acc) WRat.zero)) := by
    intro es1
    induction es1 with
    | nil => exact WRat.eqv_symm (WRat.zero_mul _)
    | cons p1 r1 ih =>
      simp only [List.flatMap_cons, List.foldr_cons]
      have happ := foldr_wrat_append
        (d2.entries.map (fun p2 => ((p1.1, p2.1), p1.2 * p2.2)))
        (r1.flatMap (fun p1 => d2.entries.map (fun p2 => ((p1.1, p2.1), p1.2 * p2.2))))
        (fun p => p.2 * (f p.1.1 * g p.1.2))
      have hmap : ∀ (es2 : List (B × WRat)),
          (es2.map (fun p2 => ((p1.1, p2.1), p1.2 * p2.2))).foldr
            (fun p acc => p.2 * (f p.1.1 * g p.1.2) + acc) WRat.zero =
          es2.foldr (fun p2 acc => (p1.2 * p2.2) * (f p1.1 * g p2.1) + acc) WRat.zero := by
        intro es2; induction es2 with | nil => rfl | cons q r ih2 => simp [ih2]
      rw [hmap] at happ
      have hswap : ∀ a b c e : WRat, WRat.eqv ((a * b) * (c * e)) ((a * c) * (b * e)) := fun a b c e =>
        WRat.eqv_trans (WRat.mul_assoc a b (c * e))
          (WRat.eqv_trans (WRat.mul_eqv_mul (WRat.eqv_refl a) (WRat.eqv_symm (WRat.mul_assoc b c e)))
            (WRat.eqv_trans (WRat.mul_eqv_mul (WRat.eqv_refl a)
                              (WRat.mul_eqv_mul (WRat.mul_comm b c) (WRat.eqv_refl e)))
              (WRat.eqv_trans (WRat.mul_eqv_mul (WRat.eqv_refl a) (WRat.mul_assoc c b e))
                (WRat.eqv_symm (WRat.mul_assoc a c (b * e))))))
      have hcongr := foldr_wrat_congr d2.entries
        (fun p2 => (p1.2 * p2.2) * (f p1.1 * g p2.1))
        (fun p2 => (p1.2 * f p1.1) * (p2.2 * g p2.1))
        (fun p2 _ => hswap p1.2 p2.2 (f p1.1) (g p2.1))
      have hpull := foldr_wrat_mul_left d2.entries (p1.2 * f p1.1) (fun p2 => p2.2 * g p2.1)
      exact WRat.eqv_trans happ
        (WRat.eqv_trans (WRat.add_eqv_add (WRat.eqv_trans hcongr hpull) ih)
          (WRat.eqv_symm (WRat.add_mul_distrib (p1.2 * f p1.1) _ _)))
  exact haux d1.entries

theorem expectation_prod_fst {A B : Type} (d1 : TapeDist A) (d2 : TapeDist B) (f : A → WRat) :
    WRat.eqv (expectation (prodDist d1 d2) (fun p => f p.1)) (expectation d1 f) := by
  have h1 := expectation_congr (prodDist d1 d2) (X := fun p => f p.1) (Y := fun p => f p.1 * WRat.one)
    (fun p _ => WRat.eqv_symm (WRat.mul_one (f p.1.1)))
  have h2 := expectation_prod_mul d1 d2 f (fun _ => WRat.one)
  have h3 : WRat.eqv (expectation d1 f * expectation d2 (fun _ => WRat.one)) (expectation d1 f) :=
    WRat.eqv_trans (WRat.mul_eqv_mul (WRat.eqv_refl (expectation d1 f)) (expectation_const d2 WRat.one))
      (WRat.mul_one (expectation d1 f))
  exact WRat.eqv_trans h1 (WRat.eqv_trans h2 h3)

theorem expectation_prod_snd {A B : Type} (d1 : TapeDist A) (d2 : TapeDist B) (g : B → WRat) :
    WRat.eqv (expectation (prodDist d1 d2) (fun p => g p.2)) (expectation d2 g) := by
  have h1 := expectation_congr (prodDist d1 d2) (X := fun p => g p.2) (Y := fun p => WRat.one * g p.2)
    (fun p _ => WRat.eqv_symm (WRat.one_mul (g p.1.2)))
  have h2 := expectation_prod_mul d1 d2 (fun _ => WRat.one) g
  have h3 : WRat.eqv (expectation d1 (fun _ => WRat.one) * expectation d2 g) (expectation d2 g) :=
    WRat.eqv_trans (WRat.mul_eqv_mul (expectation_const d1 WRat.one) (WRat.eqv_refl (expectation d2 g)))
      (WRat.one_mul (expectation d2 g))
  exact WRat.eqv_trans h1 (WRat.eqv_trans h2 h3)

/-- **Exact Variance Additivity for Independent Draws (`variance_prod_add`):**
    Under `d1 ⊗ d2`, the covariance cross-term vanishes identically, so
    `Var[f(A) + g(B)] ≈ Var[f(A)] + Var[g(B)]`! -/
theorem variance_prod_add {A B : Type} (d1 : TapeDist A) (d2 : TapeDist B)
    (f : A → WRat) (g : B → WRat) :
    WRat.eqv (variance (prodDist d1 d2) (fun p => f p.1 + g p.2))
             (variance d1 f + variance d2 g) := by
  unfold variance
  let μ1 := expectation d1 f
  let μ2 := expectation d2 g
  have hμ : WRat.eqv (expectation (prodDist d1 d2) (fun p => f p.1 + g p.2)) (μ1 + μ2) :=
    WRat.eqv_trans (expectation_add (prodDist d1 d2) (fun p => f p.1) (fun p => g p.2))
      (WRat.add_eqv_add (expectation_prod_fst d1 d2 f) (expectation_prod_snd d1 d2 g))
  have hpt : ∀ p ∈ (prodDist d1 d2).entries,
      WRat.eqv
        (((f p.1.1 + g p.1.2) - expectation (prodDist d1 d2) (fun q => f q.1 + g q.2)) *
         ((f p.1.1 + g p.1.2) - expectation (prodDist d1 d2) (fun q => f q.1 + g q.2)))
        (((f p.1.1 - μ1) * (f p.1.1 - μ1)) +
         (WRat.ofInt 2 * ((f p.1.1 - μ1) * (g p.1.2 - μ2)) + (g p.1.2 - μ2) * (g p.1.2 - μ2))) := by
    intro p _
    have hsplit : WRat.eqv
        ((f p.1.1 + g p.1.2) - expectation (prodDist d1 d2) (fun q => f q.1 + g q.2))
        ((f p.1.1 - μ1) + (g p.1.2 - μ2)) := by
      have s1 := WRat.sub_eqv_sub (WRat.eqv_refl (f p.1.1 + g p.1.2)) hμ
      have s2 := WRat.add_eqv_add (WRat.eqv_refl (f p.1.1 + g p.1.2)) (wrat_neg_add μ1 μ2)
      have s3 := wrat_add_four_swap (f p.1.1) (g p.1.2) (-μ1) (-μ2)
      exact WRat.eqv_trans s1 (WRat.eqv_trans s2 s3)
    exact WRat.eqv_trans (WRat.mul_eqv_mul hsplit hsplit) (wrat_sq_add (f p.1.1 - μ1) (g p.1.2 - μ2))
  have h1 : WRat.eqv
      (expectation (prodDist d1 d2) (fun p =>
        ((f p.1 + g p.2) - expectation (prodDist d1 d2) (fun q => f q.1 + g q.2)) *
        ((f p.1 + g p.2) - expectation (prodDist d1 d2) (fun q => f q.1 + g q.2))))
      (expectation (prodDist d1 d2) (fun p =>
        ((f p.1 - μ1) * (f p.1 - μ1)) +
        (WRat.ofInt 2 * ((f p.1 - μ1) * (g p.2 - μ2)) + (g p.2 - μ2) * (g p.2 - μ2)))) :=
    expectation_congr (prodDist d1 d2) hpt
  have h2 := expectation_add (prodDist d1 d2)
    (fun p => (f p.1 - μ1) * (f p.1 - μ1))
    (fun p => WRat.ofInt 2 * ((f p.1 - μ1) * (g p.2 - μ2)) + (g p.2 - μ2) * (g p.2 - μ2))
  have h3 := expectation_add (prodDist d1 d2)
    (fun p => WRat.ofInt 2 * ((f p.1 - μ1) * (g p.2 - μ2)))
    (fun p => (g p.2 - μ2) * (g p.2 - μ2))
  have hcov : WRat.eqv (expectation (prodDist d1 d2) (fun p => WRat.ofInt 2 * ((f p.1 - μ1) * (g p.2 - μ2))))
      WRat.zero := by
    have s1 := expectation_scale (prodDist d1 d2) (WRat.ofInt 2) (fun p => (f p.1 - μ1) * (g p.2 - μ2))
    have s2 := expectation_prod_mul d1 d2 (fun a => f a - μ1) (fun b => g b - μ2)
    have s3 : WRat.eqv ((expectation d1 (fun a => f a - μ1)) * (expectation d2 (fun b => g b - μ2))) WRat.zero :=
      WRat.eqv_trans
        (WRat.mul_eqv_mul (expectation_centered_zero d1 f) (WRat.eqv_refl (expectation d2 (fun b => g b - μ2))))
        (WRat.zero_mul (expectation d2 (fun b => g b - μ2)))
    exact WRat.eqv_trans s1
      (WRat.eqv_trans (WRat.mul_eqv_mul (WRat.eqv_refl _) (WRat.eqv_trans s2 s3)) (WRat.mul_zero _))
  have hfst := expectation_prod_fst d1 d2 (fun a => (f a - μ1) * (f a - μ1))
  have hsnd := expectation_prod_snd d1 d2 (fun b => (g b - μ2) * (g b - μ2))
  exact WRat.eqv_trans h1
    (WRat.eqv_trans h2
      (WRat.add_eqv_add hfst
        (WRat.eqv_trans h3
          (WRat.eqv_trans (WRat.add_eqv_add hcov hsnd) (WRat.zero_add _)))))

/-- Exact `N`-fold i.i.d. product distribution over lists of `N` independent `U64` draws. -/
def iidListDist (base : TapeDist U64) : Nat → TapeDist (List U64)
  | 0     => TapeDist.pure []
  | k + 1 => TapeDist.map (fun p => p.1 :: p.2) (prodDist base (iidListDist base k))

/-- Embed a finite list of `N` independent draws into an `EntropyTape`. -/
def drawsToTape (draws : List U64) : EntropyTape :=
  fun i => draws.getD i 0#64

/-- Exact `N`-sample i.i.d. distribution over `EntropyTape` generated by `base`. -/
def iidTapeDist (base : TapeDist U64) (N : Nat) : TapeDist EntropyTape :=
  TapeDist.map drawsToTape (iidListDist base N)

/-- `N`-sample Monte Carlo empirical sum `∑_{i=0}^{N-1} est(tape i)`. -/
def mcSampleSum (est : U64 → WRat) (N : Nat) (tape : EntropyTape) : WRat :=
  wratSum 0 N (fun i => est (tape i))

/-- `N`-sample Monte Carlo empirical mean `(1 / N) * ∑_{i=0}^{N-1} est(tape i)`. -/
def mcSampleMean (est : U64 → WRat) (N : Nat) (hN : 0 < N) (tape : EntropyTape) : WRat :=
  (⟨1, N, hN⟩ : WRat) * mcSampleSum est N tape

private theorem wratSum_drawsToTape_cons (est : U64 → WRat) (k : Nat) (x : U64) (xs : List U64) :
    wratSum 0 (k + 1) (fun i => est (drawsToTape (x :: xs) i)) =
      est x + wratSum 0 k (fun i => est (drawsToTape xs i)) := by
  have hshift : ∀ s m (f : Nat → WRat), wratSum (s + 1) m f = wratSum s m (fun i => f (i + 1)) := by
    intro s m f
    induction m generalizing s with
    | zero => rfl
    | succ j ih => unfold wratSum; rw [ih (s + 1)]
  conv => lhs; unfold wratSum
  rw [hshift 0 k]
  simp [drawsToTape]

private theorem iidSum_expectation_and_variance (base : TapeDist U64) (est : U64 → WRat) (N : Nat) :
    WRat.eqv (expectation (iidTapeDist base N) (mcSampleSum est N))
             (WRat.ofNat N * expectation base est) ∧
    WRat.eqv (variance (iidTapeDist base N) (mcSampleSum est N))
             (WRat.ofNat N * variance base est) := by
  induction N with
  | zero =>
    unfold iidTapeDist iidListDist mcSampleSum wratSum
    rw [expectation_map]
    let d0 : TapeDist (List U64) := TapeDist.pure []
    have hE0 : WRat.eqv (expectation d0 (fun _ => WRat.zero)) WRat.zero :=
      expectation_const d0 WRat.zero
    have hV0 : WRat.eqv (variance (TapeDist.map drawsToTape d0) (fun _ => WRat.zero))
        WRat.zero := by
      unfold variance
      have hμ := expectation_const (TapeDist.map drawsToTape d0) WRat.zero
      have hpt : ∀ p ∈ (TapeDist.map drawsToTape d0).entries,
          WRat.eqv ((WRat.zero - expectation (TapeDist.map drawsToTape d0) (fun _ => WRat.zero)) *
                    (WRat.zero - expectation (TapeDist.map drawsToTape d0) (fun _ => WRat.zero)))
                   WRat.zero := by
        intro p _
        have hz : WRat.eqv (WRat.zero - expectation (TapeDist.map drawsToTape d0) (fun _ => WRat.zero))
            WRat.zero :=
          WRat.eqv_trans (WRat.sub_eqv_sub (WRat.eqv_refl WRat.zero) hμ) (WRat.sub_self_eqv_zero WRat.zero)
        exact WRat.eqv_trans (WRat.mul_eqv_mul hz hz) (WRat.zero_mul WRat.zero)
      exact WRat.eqv_trans (expectation_congr (TapeDist.map drawsToTape d0) hpt)
        (expectation_const (TapeDist.map drawsToTape d0) WRat.zero)
    exact ⟨WRat.eqv_trans hE0 (WRat.eqv_symm (WRat.zero_mul _)),
           WRat.eqv_trans hV0 (WRat.eqv_symm (WRat.zero_mul _))⟩
  | succ k ih =>
    have hE_eq : expectation (iidTapeDist base (k + 1)) (mcSampleSum est (k + 1)) =
        expectation (prodDist base (iidListDist base k))
          (fun p => est p.1 + mcSampleSum est k (drawsToTape p.2)) := by
      change expectation (TapeDist.map drawsToTape (TapeDist.map (fun p => p.1 :: p.2)
          (prodDist base (iidListDist base k)))) (mcSampleSum est (k + 1)) = _
      rw [expectation_map, expectation_map]
      have hfn : (fun p : U64 × List U64 => mcSampleSum est (k + 1) (drawsToTape (p.1 :: p.2))) =
          (fun p : U64 × List U64 => est p.1 + mcSampleSum est k (drawsToTape p.2)) := by
        funext p; unfold mcSampleSum; exact wratSum_drawsToTape_cons est k p.1 p.2
      rw [hfn]
    have hV_eq : variance (iidTapeDist base (k + 1)) (mcSampleSum est (k + 1)) =
        variance (prodDist base (iidListDist base k))
          (fun p => est p.1 + mcSampleSum est k (drawsToTape p.2)) := by
      unfold variance
      rw [hE_eq]
      change expectation (TapeDist.map drawsToTape (TapeDist.map (fun p => p.1 :: p.2)
          (prodDist base (iidListDist base k)))) _ = _
      rw [expectation_map, expectation_map]
      have hfn : (fun p : U64 × List U64 =>
          (mcSampleSum est (k + 1) (drawsToTape (p.1 :: p.2)) -
            expectation (prodDist base (iidListDist base k)) (fun q => est q.1 + mcSampleSum est k (drawsToTape q.2))) *
          (mcSampleSum est (k + 1) (drawsToTape (p.1 :: p.2)) -
            expectation (prodDist base (iidListDist base k)) (fun q => est q.1 + mcSampleSum est k (drawsToTape q.2)))) =
          (fun p : U64 × List U64 =>
          ((est p.1 + mcSampleSum est k (drawsToTape p.2)) -
            expectation (prodDist base (iidListDist base k)) (fun q => est q.1 + mcSampleSum est k (drawsToTape q.2))) *
          ((est p.1 + mcSampleSum est k (drawsToTape p.2)) -
            expectation (prodDist base (iidListDist base k)) (fun q => est q.1 + mcSampleSum est k (drawsToTape q.2)))) := by
        funext p; unfold mcSampleSum; rw [wratSum_drawsToTape_cons est k p.1 p.2]
      rw [hfn]
    have hsucc : ∀ v : WRat, WRat.eqv (v + WRat.ofNat k * v) (WRat.ofNat (k + 1) * v) := fun v => by
      have p1 := WRat.add_eqv_add (WRat.eqv_symm (WRat.one_mul v)) (WRat.eqv_refl (WRat.ofNat k * v))
      have p2 := WRat.eqv_symm (WRat.add_mul_distrib WRat.one (WRat.ofNat k) v)
      have p1k : WRat.eqv (WRat.one + WRat.ofNat k) (WRat.ofNat (k + 1)) := by
        show WRat.eqv (WRat.add WRat.one (WRat.ofNat k)) (WRat.ofNat (k + 1))
        unfold WRat.eqv WRat.add WRat.one WRat.ofNat; simp; omega
      exact WRat.eqv_trans p1 (WRat.eqv_trans p2 (WRat.mul_eqv_mul p1k (WRat.eqv_refl v)))
    constructor
    · rw [hE_eq]
      have h1 := expectation_add (prodDist base (iidListDist base k))
        (fun p => est p.1) (fun p => mcSampleSum est k (drawsToTape p.2))
      have h2 := expectation_prod_fst base (iidListDist base k) est
      have h3 : WRat.eqv (expectation (prodDist base (iidListDist base k))
          (fun p => mcSampleSum est k (drawsToTape p.2)))
          (expectation (iidTapeDist base k) (mcSampleSum est k)) := by
        unfold iidTapeDist
        rw [expectation_map]
        exact expectation_prod_snd base (iidListDist base k) (fun xs => mcSampleSum est k (drawsToTape xs))
      exact WRat.eqv_trans h1
        (WRat.eqv_trans (WRat.add_eqv_add h2 (WRat.eqv_trans h3 ih.1)) (hsucc _))
    · rw [hV_eq]
      have h1 := variance_prod_add base (iidListDist base k) est (fun xs => mcSampleSum est k (drawsToTape xs))
      have h2 : variance (iidListDist base k) (fun xs => mcSampleSum est k (drawsToTape xs)) =
          variance (iidTapeDist base k) (mcSampleSum est k) := by
        unfold variance iidTapeDist
        simp only [expectation_map]
      rw [h2] at h1
      exact WRat.eqv_trans h1 (WRat.eqv_trans (WRat.add_eqv_add (WRat.eqv_refl _) ih.2) (hsucc _))

/-- **Exact Unbiasedness & `1/N` Variance Reduction of `N`-Sample i.i.d. Monte Carlo Mean:**
    For ANY finite single-sample distribution `base`, ANY estimator `est : U64 → WRat`, and ANY
    sample count `N > 0`:
    1. `E[mcSampleMean est N] ≈ E[est]` (unbiased),
    2. `Var[mcSampleMean est N] ≈ (1 / N) * Var[est]` (exact `O(1/N)` variance reduction)! -/
theorem mcSampleMean_unbiased_and_variance (base : TapeDist U64) (est : U64 → WRat)
    (N : Nat) (hN : 0 < N) :
    WRat.eqv (expectation (iidTapeDist base N) (mcSampleMean est N hN)) (expectation base est) ∧
    WRat.eqv (variance (iidTapeDist base N) (mcSampleMean est N hN))
             ((⟨1, N, hN⟩ : WRat) * variance base est) := by
  let invN : WRat := ⟨1, N, hN⟩
  have hinvN : WRat.eqv (invN * WRat.ofNat N) WRat.one := by
    show WRat.eqv (WRat.mul ⟨1, N, hN⟩ (WRat.ofNat N)) WRat.one
    unfold WRat.eqv WRat.mul WRat.ofNat WRat.one; simp
  have ⟨hEsum, hVsum⟩ := iidSum_expectation_and_variance base est N
  constructor
  · have h1 := expectation_scale (iidTapeDist base N) invN (mcSampleSum est N)
    have h2 := WRat.mul_eqv_mul (WRat.eqv_refl invN) hEsum
    have h3 := WRat.eqv_symm (WRat.mul_assoc invN (WRat.ofNat N) (expectation base est))
    have h4 : WRat.eqv ((invN * WRat.ofNat N) * expectation base est) (expectation base est) :=
      WRat.eqv_trans (WRat.mul_eqv_mul hinvN (WRat.eqv_refl (expectation base est)))
        (WRat.one_mul (expectation base est))
    exact WRat.eqv_trans h1 (WRat.eqv_trans h2 (WRat.eqv_trans h3 h4))
  · have h1 := variance_scale (iidTapeDist base N) invN (mcSampleSum est N)
    have h2 := WRat.mul_eqv_mul (WRat.eqv_refl (invN * invN)) hVsum
    have h3 := WRat.eqv_symm (WRat.mul_assoc (invN * invN) (WRat.ofNat N) (variance base est))
    have hinvSqN : WRat.eqv ((invN * invN) * WRat.ofNat N) invN :=
      WRat.eqv_trans (WRat.mul_assoc invN invN (WRat.ofNat N))
        (WRat.eqv_trans (WRat.mul_eqv_mul (WRat.eqv_refl invN) hinvN) (WRat.mul_one invN))
    exact WRat.eqv_trans h1 (WRat.eqv_trans h2 (WRat.eqv_trans h3 (WRat.mul_eqv_mul hinvSqN (WRat.eqv_refl _))))

/-- **Genuine Chebyshev Finite-Sample Monte Carlo Concentration (`mc_chebyshev_concentration`):**
    For ANY finite single-sample distribution `base`, ANY estimator `est : U64 → WRat`, ANY
    sample count `N > 0`, and ANY error tolerance `eps > 0`, the probability that the `N`-sample
    i.i.d. empirical average deviates from the true mean `μ = E[est]` by at least `eps` decays
    strictly as `O(1 / (N * eps²))`:
    `Pr_{tape ~ base^{⊗N}}[ |mcSampleMean est N tape - μ| ≥ eps ] ≤ Var[est] / (N * eps²)`! -/
theorem mc_chebyshev_concentration (base : TapeDist U64) (est : U64 → WRat)
    (N : Nat) (hN : 0 < N) (eps : WRat) (heps : WRat.lt WRat.zero eps) :
    have hNPos : WRat.lt WRat.zero (WRat.ofNat N) := by
      rw [WRat.zero_lt_iff]; exact Int.natCast_pos.mpr hN
    WRat.le
      (eventProb (iidTapeDist base N)
        (fun tape => WRat.ble eps (WRat.abs (mcSampleMean est N hN tape - expectation base est))))
      (variance base est *
        wratInvPos (WRat.ofNat N * (eps * eps)) (wrat_mul_pos hNPos (wrat_mul_pos heps heps))) := by
  intro hNPos
  have ⟨hUnb, hVar⟩ := mcSampleMean_unbiased_and_variance base est N hN
  have hcheb := wrat_chebyshev_inequality (iidTapeDist base N) (mcSampleMean est N hN) eps heps
  -- Replace `expectation (iidTapeDist base N) (mcSampleMean est N hN)` with `expectation base est` via `hUnb`!
  have hEvEq : ∀ tape,
      WRat.ble eps (WRat.abs (mcSampleMean est N hN tape - expectation base est)) =
      WRat.ble eps (WRat.abs (mcSampleMean est N hN tape - expectation (iidTapeDist base N) (mcSampleMean est N hN))) := by
    intro tape
    have hdiff := WRat.abs_eqv_of_eqv (WRat.sub_eqv_sub (WRat.eqv_refl (mcSampleMean est N hN tape)) hUnb)
    apply Bool.eq_iff_iff.mpr
    rw [WRat.ble_iff, WRat.ble_iff]
    exact ⟨fun h => WRat.le_of_eqv_right h (WRat.eqv_symm hdiff),
           fun h => WRat.le_of_eqv_right h hdiff⟩
  have hEvEqProb :
      eventProb (iidTapeDist base N) (fun tape => WRat.ble eps (WRat.abs (mcSampleMean est N hN tape - expectation base est))) =
      eventProb (iidTapeDist base N) (fun tape => WRat.ble eps (WRat.abs (mcSampleMean est N hN tape - expectation (iidTapeDist base N) (mcSampleMean est N hN)))) := by
    unfold eventProb; simp only [hEvEq]
  rw [hEvEqProb]
  -- Simplify RHS: `((1/N) * Var[est]) * (1 / eps²) ≈ Var[est] * (1 / (N * eps²))`
  let invN : WRat := ⟨1, N, hN⟩
  let invEps2 := wratInvPos (eps * eps) (wrat_mul_pos heps heps)
  let invNEps2 := wratInvPos (WRat.ofNat N * (eps * eps)) (wrat_mul_pos hNPos (wrat_mul_pos heps heps))
  have hInvEq : WRat.eqv (invN * invEps2) invNEps2 := by
    have hprod1 : WRat.eqv ((WRat.ofNat N * (eps * eps)) * (invN * invEps2)) WRat.one := by
      have hswap4 : ∀ a b c e : WRat, WRat.eqv ((a * b) * (c * e)) ((a * c) * (b * e)) := fun a b c e =>
        WRat.eqv_trans (WRat.mul_assoc a b (c * e))
          (WRat.eqv_trans (WRat.mul_eqv_mul (WRat.eqv_refl a) (WRat.eqv_symm (WRat.mul_assoc b c e)))
            (WRat.eqv_trans (WRat.mul_eqv_mul (WRat.eqv_refl a)
                              (WRat.mul_eqv_mul (WRat.mul_comm b c) (WRat.eqv_refl e)))
              (WRat.eqv_trans (WRat.mul_eqv_mul (WRat.eqv_refl a) (WRat.mul_assoc c b e))
                (WRat.eqv_symm (WRat.mul_assoc a c (b * e))))))
      have hNinv : WRat.eqv (WRat.ofNat N * invN) WRat.one := by
        show WRat.eqv (WRat.mul (WRat.ofNat N) ⟨1, N, hN⟩) WRat.one
        unfold WRat.eqv WRat.mul WRat.ofNat WRat.one; simp
      exact WRat.eqv_trans (hswap4 _ _ _ _)
        (WRat.eqv_trans (WRat.mul_eqv_mul hNinv (wrat_mul_invPos (eps * eps) (wrat_mul_pos heps heps)))
          (WRat.mul_one WRat.one))
    have h1 := WRat.mul_eqv_mul (WRat.eqv_refl invNEps2) hprod1
    have hL : WRat.eqv (invNEps2 * ((WRat.ofNat N * (eps * eps)) * (invN * invEps2))) (invN * invEps2) :=
      WRat.eqv_trans (WRat.eqv_symm (WRat.mul_assoc invNEps2 (WRat.ofNat N * (eps * eps)) (invN * invEps2)))
        (WRat.eqv_trans (WRat.mul_eqv_mul (wrat_invPos_mul (WRat.ofNat N * (eps * eps))
          (wrat_mul_pos hNPos (wrat_mul_pos heps heps))) (WRat.eqv_refl (invN * invEps2)))
          (WRat.one_mul (invN * invEps2)))
    exact WRat.eqv_trans (WRat.eqv_symm hL) (WRat.eqv_trans h1 (WRat.mul_one invNEps2))
  have hrhsEq : WRat.eqv
      (variance (iidTapeDist base N) (mcSampleMean est N hN) * invEps2)
      (variance base est * invNEps2) := by
    have s1 := WRat.mul_eqv_mul hVar (WRat.eqv_refl invEps2)
    have s2 := WRat.mul_eqv_mul (WRat.mul_comm invN (variance base est)) (WRat.eqv_refl invEps2)
    have s3 := WRat.mul_assoc (variance base est) invN invEps2
    exact WRat.eqv_trans s1 (WRat.eqv_trans s2 (WRat.eqv_trans s3 (WRat.mul_eqv_mul (WRat.eqv_refl _) hInvEq)))
  exact WRat.le_of_eqv_right hcheb hrhsEq

/-! ### RGB Multi-Channel Spectral Transport (`SpectrumRGB`, `MaterialRGB`, `kajiyaRadianceRGB`) -/

/-- Exact float-free linear-light RGB spectral triple matching `specs/v4/vocab_physics.wrela`. -/
structure SpectrumRGB where
  r : WRat
  g : WRat
  b : WRat
  deriving Repr

namespace SpectrumRGB

def zero : SpectrumRGB := ⟨WRat.zero, WRat.zero, WRat.zero⟩
def one  : SpectrumRGB := ⟨WRat.one, WRat.one, WRat.one⟩

def add (a b : SpectrumRGB) : SpectrumRGB := ⟨a.r + b.r, a.g + b.g, a.b + b.b⟩
def scale (k : WRat) (a : SpectrumRGB) : SpectrumRGB := ⟨k * a.r, k * a.g, k * a.b⟩
def hadamard (a b : SpectrumRGB) : SpectrumRGB := ⟨a.r * b.r, a.g * b.g, a.b * b.b⟩

def le (a b : SpectrumRGB) : Prop := WRat.le a.r b.r ∧ WRat.le a.g b.g ∧ WRat.le a.b b.b
def eqv (a b : SpectrumRGB) : Prop := WRat.eqv a.r b.r ∧ WRat.eqv a.g b.g ∧ WRat.eqv a.b b.b

/-- Exact Rec.709 / sRGB linear luminance (`0.2126 R + 0.7152 G + 0.0722 B`). -/
def luminance (s : SpectrumRGB) : WRat :=
  (⟨2126, 10000, by decide⟩ : WRat) * s.r +
  ((⟨7152, 10000, by decide⟩ : WRat) * s.g +
   (⟨722, 10000, by decide⟩ : WRat) * s.b)

/-- Rec.709 luminance of unit white `SpectrumRGB.one` equals `1` exactly. -/
theorem luminance_one : WRat.eqv (luminance one) WRat.one := by
  decide

/-- Per-channel ordering preserves Rec.709 luminance (`a ≤ b → lum(a) ≤ lum(b)`). -/
theorem luminance_mono {a b : SpectrumRGB} (h : le a b) :
    WRat.le (luminance a) (luminance b) := by
  unfold luminance
  have hr : WRat.le WRat.zero ⟨2126, 10000, by decide⟩ := by unfold WRat.le WRat.zero; decide
  have hg : WRat.le WRat.zero ⟨7152, 10000, by decide⟩ := by unfold WRat.le WRat.zero; decide
  have hb : WRat.le WRat.zero ⟨722, 10000, by decide⟩ := by unfold WRat.le WRat.zero; decide
  exact WRat.add_le_add (WRat.mul_le_mul_of_nonneg_left hr h.1)
    (WRat.add_le_add (WRat.mul_le_mul_of_nonneg_left hg h.2.1)
                     (WRat.mul_le_mul_of_nonneg_left hb h.2.2))

end SpectrumRGB

/-- Physically admissible RGB multi-channel Lambertian + Blinn-Phong PBR material:
    every channel independently satisfies `0 ≤ ρ_d`, `0 ≤ ρ_s`, `ρ_d + ρ_s ≤ 1`. -/
structure MaterialRGB where
  diffuseAlbedo  : SpectrumRGB
  specularAlbedo : SpectrumRGB
  shininess      : Nat
  diffuseNonneg  : SpectrumRGB.le SpectrumRGB.zero diffuseAlbedo
  specularNonneg : SpectrumRGB.le SpectrumRGB.zero specularAlbedo
  energyBound    : SpectrumRGB.le (SpectrumRGB.add diffuseAlbedo specularAlbedo) SpectrumRGB.one

def MaterialRGB.chanR (m : MaterialRGB) : PBRMaterial :=
  ⟨m.diffuseAlbedo.r, m.specularAlbedo.r, m.shininess, m.diffuseNonneg.1, m.specularNonneg.1, m.energyBound.1⟩
def MaterialRGB.chanG (m : MaterialRGB) : PBRMaterial :=
  ⟨m.diffuseAlbedo.g, m.specularAlbedo.g, m.shininess, m.diffuseNonneg.2.1, m.specularNonneg.2.1, m.energyBound.2.1⟩
def MaterialRGB.chanB (m : MaterialRGB) : PBRMaterial :=
  ⟨m.diffuseAlbedo.b, m.specularAlbedo.b, m.shininess, m.diffuseNonneg.2.2, m.specularNonneg.2.2, m.energyBound.2.2⟩

/-- RGB Lambertian + specular BRDF factor per channel. -/
def brdfValueRGB (m : MaterialRGB) (n wh : Vec3Q) : SpectrumRGB :=
  ⟨brdfValue m.chanR n wh, brdfValue m.chanG n wh, brdfValue m.chanB n wh⟩

/-- Direct RGB Lambertian outgoing radiance `ρ_d ⊙ max(0, n · wi) * L_in`. -/
def lambertRadianceRGB (m : MaterialRGB) (n wi : Vec3Q) (L_in : SpectrumRGB) : SpectrumRGB :=
  SpectrumRGB.scale (clampedDot n wi) (SpectrumRGB.hadamard m.diffuseAlbedo L_in)

/-- Single RGB discrete cosine-weighted hemisphere quadrature sample. -/
structure LightSampleRGB where
  lightDir            : Vec3Q
  halfDir             : Vec3Q
  incomingRadiance    : SpectrumRGB
  cosSolidAngleWeight : WRat
  deriving Repr

def LightSampleRGB.chanR (s : LightSampleRGB) : LightSample :=
  ⟨s.lightDir, s.halfDir, s.incomingRadiance.r, s.cosSolidAngleWeight⟩
def LightSampleRGB.chanG (s : LightSampleRGB) : LightSample :=
  ⟨s.lightDir, s.halfDir, s.incomingRadiance.g, s.cosSolidAngleWeight⟩
def LightSampleRGB.chanB (s : LightSampleRGB) : LightSample :=
  ⟨s.lightDir, s.halfDir, s.incomingRadiance.b, s.cosSolidAngleWeight⟩

/-- Multi-channel RGB Kajiya Rendering Equation quadrature:
    `L_o = L_e + ∑ w_s * (ρ_RGB(n, wh) ⊙ L_i(s))`. -/
def kajiyaRadianceRGB (emission : SpectrumRGB) (m : MaterialRGB) (normal : Vec3Q)
    (samples : List LightSampleRGB) : SpectrumRGB :=
  ⟨kajiyaRadiance emission.r m.chanR normal (samples.map LightSampleRGB.chanR),
   kajiyaRadiance emission.g m.chanG normal (samples.map LightSampleRGB.chanG),
   kajiyaRadiance emission.b m.chanB normal (samples.map LightSampleRGB.chanB)⟩

def totalQuadWeightRGB (samples : List LightSampleRGB) : WRat :=
  samples.foldr (fun s acc => s.cosSolidAngleWeight + acc) WRat.zero

private theorem totalQuadWeight_map_chan (samples : List LightSampleRGB) (proj : LightSampleRGB → LightSample)
    (hw : ∀ s, (proj s).cosSolidAngleWeight = s.cosSolidAngleWeight) :
    totalQuadWeight (samples.map proj) = totalQuadWeightRGB samples := by
  induction samples with
  | nil => rfl
  | cons s rest ih =>
    simp only [List.map_cons, totalQuadWeight, totalQuadWeightRGB, List.foldr_cons, hw] at ih ⊢
    rw [ih]

/-- **Multi-Channel RGB Kajiya Energy Conservation Theorem (`kajiyaRadianceRGB_energy_bound`):**
    Every RGB channel (and Rec.709 luminance) satisfies global energy conservation
    `L_o ≤ L_e + maxIrr` under normalized cosine-weighted quadrature (`∑ w_s ≤ 1`)! -/
theorem kajiyaRadianceRGB_energy_bound (emission maxIrr : SpectrumRGB) (m : MaterialRGB)
    (normal : Vec3Q) (samples : List LightSampleRGB)
    (hn : Vec3Q.isSubUnit normal)
    (hmax : SpectrumRGB.le SpectrumRGB.zero maxIrr)
    (hw : WRat.le (totalQuadWeightRGB samples) WRat.one)
    (hvalid : ∀ s ∈ samples,
      ValidLightSample normal maxIrr.r s.chanR ∧
      ValidLightSample normal maxIrr.g s.chanG ∧
      ValidLightSample normal maxIrr.b s.chanB) :
    SpectrumRGB.le (kajiyaRadianceRGB emission m normal samples) (SpectrumRGB.add emission maxIrr) ∧
    WRat.le (SpectrumRGB.luminance (kajiyaRadianceRGB emission m normal samples))
            (SpectrumRGB.luminance (SpectrumRGB.add emission maxIrr)) := by
  have hRGB : SpectrumRGB.le (kajiyaRadianceRGB emission m normal samples) (SpectrumRGB.add emission maxIrr) := by
    refine ⟨?_, ?_, ?_⟩
    · apply kajiyaRadiance_energy_bound emission.r maxIrr.r m.chanR normal _ hn hmax.1
      · rw [totalQuadWeight_map_chan samples LightSampleRGB.chanR (fun _ => rfl)]; exact hw
      · intro s hs; obtain ⟨s0, hs0, rfl⟩ := List.mem_map.mp hs; exact (hvalid s0 hs0).1
    · apply kajiyaRadiance_energy_bound emission.g maxIrr.g m.chanG normal _ hn hmax.2.1
      · rw [totalQuadWeight_map_chan samples LightSampleRGB.chanG (fun _ => rfl)]; exact hw
      · intro s hs; obtain ⟨s0, hs0, rfl⟩ := List.mem_map.mp hs; exact (hvalid s0 hs0).2.1
    · apply kajiyaRadiance_energy_bound emission.b maxIrr.b m.chanB normal _ hn hmax.2.2
      · rw [totalQuadWeight_map_chan samples LightSampleRGB.chanB (fun _ => rfl)]; exact hw
      · intro s hs; obtain ⟨s0, hs0, rfl⟩ := List.mem_map.mp hs; exact (hvalid s0 hs0).2.2
  exact ⟨hRGB, SpectrumRGB.luminance_mono hRGB⟩

/-- Unit-albedo RGB white Lambertian material (`ρ_d = (1,1,1), ρ_s = (0,0,0)`). -/
def whiteLambertianRGB : MaterialRGB :=
  { diffuseAlbedo  := SpectrumRGB.one
    specularAlbedo := SpectrumRGB.zero
    shininess      := 1
    diffuseNonneg  := ⟨by decide, by decide, by decide⟩
    specularNonneg := ⟨WRat.le_refl _, WRat.le_refl _, WRat.le_refl _⟩
    energyBound    := ⟨WRat.le_of_eqv (WRat.add_zero WRat.one),
                       WRat.le_of_eqv (WRat.add_zero WRat.one),
                       WRat.le_of_eqv (WRat.add_zero WRat.one)⟩ }

/-- **RGB White Furnace Conservation Test (`kajiyaRadianceRGB_white_furnace`):**
    Under a uniform constant RGB environment `L0` and normalized quadrature `∑ w_s ≈ 1`,
    a unit-albedo RGB Lambertian surface reflects EXACTLY `L0` across all 3 channels! -/
theorem kajiyaRadianceRGB_white_furnace (normal : Vec3Q) (L0 : SpectrumRGB)
    (samples : List LightSampleRGB)
    (hw : WRat.eqv (totalQuadWeightRGB samples) WRat.one)
    (hconst : ∀ s ∈ samples, SpectrumRGB.eqv s.incomingRadiance L0) :
    SpectrumRGB.eqv (kajiyaRadianceRGB SpectrumRGB.zero whiteLambertianRGB normal samples) L0 := by
  refine ⟨?_, ?_, ?_⟩
  · apply kajiyaRadiance_white_furnace normal L0.r (samples.map LightSampleRGB.chanR)
    · rw [totalQuadWeight_map_chan samples LightSampleRGB.chanR (fun _ => rfl)]; exact hw
    · intro s hs; obtain ⟨s0, hs0, rfl⟩ := List.mem_map.mp hs; exact (hconst s0 hs0).1
  · apply kajiyaRadiance_white_furnace normal L0.g (samples.map LightSampleRGB.chanG)
    · rw [totalQuadWeight_map_chan samples LightSampleRGB.chanG (fun _ => rfl)]; exact hw
    · intro s hs; obtain ⟨s0, hs0, rfl⟩ := List.mem_map.mp hs; exact (hconst s0 hs0).2.1
  · apply kajiyaRadiance_white_furnace normal L0.b (samples.map LightSampleRGB.chanB)
    · rw [totalQuadWeight_map_chan samples LightSampleRGB.chanB (fun _ => rfl)]; exact hw
    · intro s hs; obtain ⟨s0, hs0, rfl⟩ := List.mem_map.mp hs; exact (hconst s0 hs0).2.2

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

/-- Fixed-point scaled parameter bundle (`Fixed scale`) satisfying strict CFL `0 < c < 1`
    (ruling out both supercritical blow-up `c > 1` and degenerate `c = 0` linear growth). -/
structure FixedWaveParams (scale : Nat) where
  gridPoints : Nat
  courant    : Fixed scale
  scalePos   : scale > 0
  cflPos     : 0 < courant.raw
  cflLtOne   : courant.raw < (scale : Int)

theorem FixedWaveParams.cfl_wrat_strict_bounds {scale : Nat} (p : FixedWaveParams scale) :
    WRat.lt WRat.zero (p.courant.toWRat p.scalePos) ∧
    WRat.lt (p.courant.toWRat p.scalePos) WRat.one := by
  constructor
  · rw [WRat.zero_lt_iff]; exact p.cflPos
  · unfold WRat.lt Fixed.toWRat WRat.one; simp; exact p.cflLtOne

theorem FixedWaveParams.cfl_wrat_bounds {scale : Nat} (p : FixedWaveParams scale) :
    WRat.le WRat.zero (p.courant.toWRat p.scalePos) ∧
    WRat.le (p.courant.toWRat p.scalePos) WRat.one :=
  ⟨wrat_le_of_lt p.cfl_wrat_strict_bounds.1, wrat_le_of_lt p.cfl_wrat_strict_bounds.2⟩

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

/-- Discrete interior `L^2` squared amplitude norm `∑_{i=1..N} p[i]^2`. -/
def waveL2NormSq (N : Nat) (p : Nat → WRat) : WRat :=
  wratSum 1 N (fun i => p i * p i)

/-- Exact finite-sum Cauchy-Schwarz inequality over `WRat`:
    `(∑_{j=0}^{k-1} g j)^2 ≤ k * ∑_{j=0}^{k-1} (g j)^2`, proved via exact sum of squares
    `(k+1)(Q + a^2) - (S + a)^2 = (k Q - S^2) + ∑_{j=0}^{k-1} (g j - a)^2 ≥ 0`. -/
private theorem wrat_cauchy_schwarz_sum (g : Nat → WRat) (k : Nat) :
    WRat.le
      (wratSum 0 k g * wratSum 0 k g)
      (WRat.ofNat k * wratSum 0 k (fun j => g j * g j)) := by
  induction k with
  | zero =>
    unfold wratSum
    exact WRat.le_of_eqv (WRat.eqv_trans (WRat.zero_mul WRat.zero) (WRat.eqv_symm (WRat.zero_mul WRat.zero)))
  | succ m ih =>
    let S := wratSum 0 m g
    let Q := wratSum 0 m (fun j => g j * g j)
    let a := g m
    have hS : WRat.eqv (wratSum 0 (m + 1) g) (S + a) := by
      simpa [S, a] using wratSum_succ_right 0 m g
    have hQ : WRat.eqv (wratSum 0 (m + 1) (fun j => g j * g j)) (Q + a * a) := by
      simpa [Q, a] using wratSum_succ_right 0 m (fun j => g j * g j)
    -- `∑_{j=0}^{m-1} (g j - a)^2 ≈ Q - 2*a*S + m*a^2`
    have hdiffSqNonneg : WRat.le WRat.zero (wratSum 0 m (fun j => (g j - a) * (g j - a))) :=
      wratSum_nonneg (fun _ _ _ => WRat.sq_nonneg _)
    have hdiffExpand : WRat.eqv
        (wratSum 0 m (fun j => (g j - a) * (g j - a)))
        (Q + (-(WRat.ofInt 2 * (S * a)) + WRat.ofNat m * (a * a))) := by
      have hpt : ∀ j, 0 ≤ j → j < 0 + m →
          WRat.eqv ((g j - a) * (g j - a))
                   (g j * g j + (-(WRat.ofInt 2 * (g j * a)) + a * a)) :=
        fun j _ _ => wrat_sq_sub (g j) a
      have s1 := wratSum_congr hpt
      have s2 := wratSum_add 0 m (fun j => g j * g j) (fun j => -(WRat.ofInt 2 * (g j * a)) + a * a)
      have s3 := wratSum_add 0 m (fun j => -(WRat.ofInt 2 * (g j * a))) (fun _ => a * a)
      have s4 := wratSum_neg 0 m (fun j => WRat.ofInt 2 * (g j * a))
      have s5 := wratSum_mul_left 0 m (WRat.ofInt 2) (fun j => g j * a)
      have s6 : WRat.eqv (wratSum 0 m (fun j => g j * a)) (S * a) := by
        have hc := wratSum_congr (s := 0) (n := m) (fun j _ _ => WRat.mul_comm (g j) a)
        exact WRat.eqv_trans hc (WRat.eqv_trans (wratSum_mul_left 0 m a g) (WRat.mul_comm a S))
      have s7 := wratSum_const 0 m (a * a)
      exact WRat.eqv_trans s1 (WRat.eqv_trans s2
        (WRat.add_eqv_add (WRat.eqv_refl Q)
          (WRat.eqv_trans s3
            (WRat.add_eqv_add
              (WRat.eqv_trans s4 (WRat.neg_eqv_neg (WRat.eqv_trans s5
                (WRat.mul_eqv_mul (WRat.eqv_refl (WRat.ofInt 2)) s6))))
              s7))))
    have hrem : WRat.le WRat.zero (Q + (-(WRat.ofInt 2 * (S * a)) + WRat.ofNat m * (a * a))) :=
      WRat.le_of_eqv_right hdiffSqNonneg hdiffExpand
    -- Add `S^2 ≤ m * Q` and `0 ≤ Q - 2*S*a + m*a^2` and `2*S*a + a^2 = 2*S*a + a^2`:
    -- Wait: `(S + a)^2 + (Q - 2*S*a + m*a^2) ≈ S^2 + Q + (m + 1)*a^2 ≤ (m + 1)*Q + (m + 1)*a^2`!
    have hadd1 := WRat.add_le_add (WRat.le_refl ((S + a) * (S + a))) hrem
    have hle1 : WRat.le ((S + a) * (S + a))
        ((S + a) * (S + a) + (Q + (-(WRat.ofInt 2 * (S * a)) + WRat.ofNat m * (a * a)))) :=
      WRat.le_of_eqv_left (WRat.eqv_symm (WRat.add_zero _)) hadd1
    have hcancel : WRat.eqv
        ((S + a) * (S + a) + (Q + (-(WRat.ofInt 2 * (S * a)) + WRat.ofNat m * (a * a))))
        ((S * S + Q) + WRat.ofNat (m + 1) * (a * a)) := by
      have p1 := WRat.add_eqv_add (wrat_sq_add S a)
                   (WRat.eqv_refl (Q + (-(WRat.ofInt 2 * (S * a)) + WRat.ofNat m * (a * a))))
      have p2 := wrat_add_four_swap (S * S) (WRat.ofInt 2 * (S * a) + a * a)
                                    Q (-(WRat.ofInt 2 * (S * a)) + WRat.ofNat m * (a * a))
      have p3 := wrat_add_four_swap (WRat.ofInt 2 * (S * a)) (a * a)
                                    (-(WRat.ofInt 2 * (S * a))) (WRat.ofNat m * (a * a))
      have hzero : WRat.eqv (WRat.ofInt 2 * (S * a) + -(WRat.ofInt 2 * (S * a))) WRat.zero :=
        WRat.add_neg_eqv_zero _
      have hm1 : WRat.eqv (a * a + WRat.ofNat m * (a * a)) (WRat.ofNat (m + 1) * (a * a)) := by
        have q1 := WRat.add_eqv_add (WRat.eqv_symm (WRat.one_mul (a * a))) (WRat.eqv_refl (WRat.ofNat m * (a * a)))
        have q2 := WRat.eqv_symm (WRat.add_mul_distrib WRat.one (WRat.ofNat m) (a * a))
        have q3 : WRat.eqv (WRat.one + WRat.ofNat m) (WRat.ofNat (m + 1)) := by
          show WRat.eqv (WRat.add WRat.one (WRat.ofNat m)) (WRat.ofNat (m + 1))
          unfold WRat.eqv WRat.add WRat.one WRat.ofNat; simp; omega
        exact WRat.eqv_trans q1 (WRat.eqv_trans q2 (WRat.mul_eqv_mul q3 (WRat.eqv_refl (a * a))))
      have p4 := WRat.eqv_trans p3
        (WRat.eqv_trans (WRat.add_eqv_add hzero hm1) (WRat.zero_add _))
      exact WRat.eqv_trans p1 (WRat.eqv_trans p2 (WRat.add_eqv_add (WRat.eqv_refl (S * S + Q)) p4))
    have hle2 : WRat.le ((S * S + Q) + WRat.ofNat (m + 1) * (a * a))
                        ((WRat.ofNat m * Q + Q) + WRat.ofNat (m + 1) * (a * a)) :=
      WRat.add_le_add (WRat.add_le_add ih (WRat.le_refl Q)) (WRat.le_refl _)
    have hrhsEq : WRat.eqv
        ((WRat.ofNat m * Q + Q) + WRat.ofNat (m + 1) * (a * a))
        (WRat.ofNat (m + 1) * (Q + a * a)) := by
      have hmQ : WRat.eqv (WRat.ofNat m * Q + Q) (WRat.ofNat (m + 1) * Q) := by
        have q1 := WRat.add_eqv_add (WRat.eqv_refl (WRat.ofNat m * Q)) (WRat.eqv_symm (WRat.one_mul Q))
        have q2 := WRat.eqv_symm (WRat.add_mul_distrib (WRat.ofNat m) WRat.one Q)
        have q3 : WRat.eqv (WRat.ofNat m + WRat.one) (WRat.ofNat (m + 1)) := by
          show WRat.eqv (WRat.add (WRat.ofNat m) WRat.one) (WRat.ofNat (m + 1))
          unfold WRat.eqv WRat.add WRat.ofNat WRat.one; simp
        exact WRat.eqv_trans q1 (WRat.eqv_trans q2 (WRat.mul_eqv_mul q3 (WRat.eqv_refl Q)))
      exact WRat.eqv_trans (WRat.add_eqv_add hmQ (WRat.eqv_refl (WRat.ofNat (m + 1) * (a * a))))
        (WRat.eqv_symm (WRat.mul_add_distrib (WRat.ofNat (m + 1)) Q (a * a)))
    have hmain := WRat.le_trans (WRat.le_of_eqv_right hle1 hcancel) (WRat.le_of_eqv_right hle2 hrhsEq)
    exact WRat.le_of_eqv_left (WRat.mul_eqv_mul hS hS)
      (WRat.le_of_eqv_right hmain (WRat.mul_eqv_mul (WRat.eqv_refl (WRat.ofNat (m + 1))) (WRat.eqv_symm hQ)))

private theorem wratSum_telescope (f : Nat → WRat) (hf0 : WRat.eqv (f 0) WRat.zero) (i : Nat) :
    WRat.eqv (f i) (wratSum 0 i (fun j => f (j + 1) - f j)) := by
  induction i with
  | zero => exact hf0
  | succ k ih =>
    have hs := wratSum_succ_right 0 k (fun j => f (j + 1) - f j)
    have h0k : 0 + k = k := Nat.zero_add k
    rw [h0k] at hs
    have hadd : WRat.eqv (f k + (f (k + 1) - f k)) (f (k + 1)) := by
      have p1 := WRat.add_comm (f k) (f (k + 1) - f k)
      have p2 := WRat.add_assoc (f (k + 1)) (-f k) (f k)
      have p3 := WRat.add_eqv_add (WRat.eqv_refl (f (k + 1)))
                   (WRat.eqv_trans (WRat.add_comm (-f k) (f k)) (WRat.add_neg_eqv_zero (f k)))
      exact WRat.eqv_trans p1 (WRat.eqv_trans p2 (WRat.eqv_trans p3 (WRat.add_zero (f (k + 1)))))
    exact WRat.eqv_trans (WRat.eqv_symm hadd)
      (WRat.eqv_trans (WRat.add_eqv_add ih (WRat.eqv_refl _)) (WRat.eqv_symm hs))

private theorem wratSum_prefix_le (g : Nat → WRat) (hnn : ∀ j, WRat.le WRat.zero (g j))
    (a b : Nat) (hab : a ≤ b) :
    WRat.le (wratSum 0 a g) (wratSum 0 b g) := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; exact WRat.le_refl _
  | succ m ih =>
    by_cases hEq : a = m + 1
    · subst hEq; exact WRat.le_refl _
    · have hprev := ih (by omega)
      have hsucc := wratSum_succ_right 0 m g
      have hle := WRat.add_le_add (WRat.le_refl (wratSum 0 m g)) (hnn (0 + m))
      have hstep := WRat.le_of_eqv_left (WRat.eqv_symm (WRat.add_zero _))
        (WRat.le_of_eqv_right hle (WRat.eqv_symm hsucc))
      exact WRat.le_trans hprev hstep

/-- **Exact 1D Discrete Poincaré Inequality (`discrete_poincare_1D`):**
    For any 1D grid function `f` vanishing at `0` (`f 0 ≈ 0`), its discrete `L^2` norm is
    strictly bounded by `N^2` times its discrete Dirichlet gradient energy:
    `∑_{i=1..N} f[i]^2 ≤ N^2 * ∑_{j=0..N} (f[j+1] - f[j])^2`. -/
theorem discrete_poincare_1D (N : Nat) (f : Nat → WRat) (hf0 : WRat.eqv (f 0) WRat.zero) :
    WRat.le (waveL2NormSq N f)
      (WRat.ofNat (N * N) *
        wratSum 0 (N + 1) (fun j => (f (j + 1) - f j) * (f (j + 1) - f j))) := by
  let gradSq := wratSum 0 (N + 1) (fun j => (f (j + 1) - f j) * (f (j + 1) - f j))
  have hgradNN : WRat.le WRat.zero gradSq := wratSum_nonneg (fun _ _ _ => WRat.sq_nonneg _)
  have hpoint : ∀ i, 1 ≤ i → i < 1 + N →
      WRat.le (f i * f i) (WRat.ofNat N * gradSq) := by
    intro i hi1 hiN
    have htel := wratSum_telescope f hf0 i
    have hcs := wrat_cauchy_schwarz_sum (fun j => f (j + 1) - f j) i
    have hpref := wratSum_prefix_le (fun j => (f (j + 1) - f j) * (f (j + 1) - f j))
      (fun j => WRat.sq_nonneg _) i (N + 1) (by omega)
    have hiNN : WRat.le WRat.zero (WRat.ofNat i) := by unfold WRat.le WRat.zero WRat.ofNat; simp
    have hiLeN : WRat.le (WRat.ofNat i) (WRat.ofNat N) := by unfold WRat.le WRat.ofNat; simp; omega
    have h1 := WRat.le_of_eqv_left (WRat.mul_eqv_mul htel htel) hcs
    have h2 := WRat.mul_le_mul_of_nonneg_left hiNN hpref
    have h3 := WRat.mul_le_mul_of_nonneg_right hgradNN hiLeN
    exact WRat.le_trans h1 (WRat.le_trans h2 h3)
  have hsum := wratSum_le hpoint
  have hconst := wratSum_const 1 N (WRat.ofNat N * gradSq)
  have hNN : WRat.eqv (WRat.ofNat N * WRat.ofNat N) (WRat.ofNat (N * N)) := by
    show WRat.eqv (WRat.mul (WRat.ofNat N) (WRat.ofNat N)) (WRat.ofNat (N * N))
    unfold WRat.eqv WRat.mul WRat.ofNat
    simp [Int.natCast_mul]
  have hrhs := WRat.eqv_trans hconst
    (WRat.eqv_trans (WRat.eqv_symm (WRat.mul_assoc (WRat.ofNat N) (WRat.ofNat N) gradSq))
      (WRat.mul_eqv_mul hNN (WRat.eqv_refl gradSq)))
  exact WRat.le_of_eqv_right hsum hrhs

/-- Exact time-independent `L^2` Poincaré amplification factor `(4 * N^2 / c^2 + 1 / (1 - c^2)) / 2`
    requiring STRICT CFL `0 < c ∧ c < 1` (well-defined because BOTH `c^2 > 0` and `1 - c^2 > 0`!). -/
def poincareL2Factor (N : Nat) (c : WRat) (hc0 : WRat.lt WRat.zero c)
    (hc1 : WRat.lt c WRat.one) : WRat :=
  let half : WRat := ⟨1, 2, by omega⟩
  let c2 := c * c
  have hc2Pos : WRat.lt WRat.zero c2 := wrat_mul_pos hc0 hc0
  let oneMinusC2 := WRat.one - c2
  have h1mc2Pos : WRat.lt WRat.zero oneMinusC2 := wrat_zero_lt_sub_iff.mpr (wrat_sq_lt_one hc0 hc1)
  half * (WRat.ofNat (4 * (N * N)) * wratInvPos c2 hc2Pos + wratInvPos oneMinusC2 h1mc2Pos)

/-- **Explicit Discrete Poincaré `L^2` Amplitude Bound (`waveL2_bounded_by_energy`):**
    Under STRICT CFL `0 < c ∧ c < 1` and zero Dirichlet boundaries, BOTH `waveL2NormSq N u` and
    `waveL2NormSq N v` are explicitly bounded by `poincareL2Factor N c hc0 hc1 * waveEnergy N c u v`! -/
theorem waveL2_bounded_by_energy (N : Nat) (c : WRat) (u v : Nat → WRat)
    (huB : ZeroBoundary N u) (hvB : ZeroBoundary N v)
    (hc0 : WRat.lt WRat.zero c) (hc1 : WRat.lt c WRat.one) :
    WRat.le (waveL2NormSq N u) (poincareL2Factor N c hc0 hc1 * waveEnergy N c u v) ∧
    WRat.le (waveL2NormSq N v) (poincareL2Factor N c hc0 hc1 * waveEnergy N c u v) := by
  have hc0Le := wrat_le_of_lt hc0
  have hc1Le := wrat_le_of_lt hc1
  have ⟨hcoerc, _⟩ := waveEnergy_cfl_coercive N c u v huB hvB hc0Le hc1Le
  let c2 := c * c
  have hc2Pos : WRat.lt WRat.zero c2 := wrat_mul_pos hc0 hc0
  let oneMinusC2 := WRat.one - c2
  have h1mc2Pos : WRat.lt WRat.zero oneMinusC2 := wrat_zero_lt_sub_iff.mpr (wrat_sq_lt_one hc0 hc1)
  have hkinNN : WRat.le WRat.zero (waveKinetic N u v) := wratSum_nonneg (fun _ _ _ => WRat.sq_nonneg _)
  have hgradNN : WRat.le WRat.zero (waveGradEnergy N u v) := wratSum_nonneg (fun _ _ _ => WRat.sq_nonneg _)
  have hqNN : WRat.le WRat.zero quarter := by unfold WRat.le WRat.zero quarter; decide
  have ht1NN : WRat.le WRat.zero (oneMinusC2 * waveKinetic N u v) :=
    WRat.mul_nonneg (wrat_le_of_lt h1mc2Pos) hkinNN
  have ht2NN : WRat.le WRat.zero ((quarter * c2) * waveGradEnergy N u v) :=
    WRat.mul_nonneg (WRat.mul_nonneg hqNN (wrat_le_of_lt hc2Pos)) hgradNN
  -- Isolate individual upper bounds on `waveKinetic` and `waveGradEnergy`:
  have hkinScaled : WRat.le (oneMinusC2 * waveKinetic N u v) (waveEnergy N c u v) := by
    have h1 := WRat.le_of_eqv_left (WRat.eqv_symm (WRat.add_zero _))
      (WRat.add_le_add (WRat.le_refl (oneMinusC2 * waveKinetic N u v)) ht2NN)
    exact WRat.le_trans h1 hcoerc
  have hgradScaled : WRat.le ((quarter * c2) * waveGradEnergy N u v) (waveEnergy N c u v) := by
    have h1 := WRat.le_of_eqv_left (WRat.eqv_symm (WRat.zero_add _))
      (WRat.add_le_add ht1NN (WRat.le_refl ((quarter * c2) * waveGradEnergy N u v)))
    exact WRat.le_trans h1 hcoerc
  have hkinLe : WRat.le (waveKinetic N u v) (wratInvPos oneMinusC2 h1mc2Pos * waveEnergy N c u v) := by
    have h1 := WRat.mul_le_mul_of_nonneg_left (wrat_le_of_lt (wratInvPos_pos oneMinusC2 h1mc2Pos)) hkinScaled
    have hl : WRat.eqv (wratInvPos oneMinusC2 h1mc2Pos * (oneMinusC2 * waveKinetic N u v)) (waveKinetic N u v) :=
      WRat.eqv_trans (WRat.eqv_symm (WRat.mul_assoc _ oneMinusC2 _))
        (WRat.eqv_trans (WRat.mul_eqv_mul (wrat_invPos_mul oneMinusC2 h1mc2Pos) (WRat.eqv_refl _)) (WRat.one_mul _))
    exact WRat.le_of_eqv_left (WRat.eqv_symm hl) h1
  have hgradLe : WRat.le (waveGradEnergy N u v)
      ((WRat.ofNat 4 * wratInvPos c2 hc2Pos) * waveEnergy N c u v) := by
    have h4NN : WRat.le WRat.zero (WRat.ofNat 4) := by unfold WRat.le WRat.zero WRat.ofNat; decide
    have hm := WRat.mul_le_mul_of_nonneg_left
      (WRat.mul_nonneg h4NN (wrat_le_of_lt (wratInvPos_pos c2 hc2Pos))) hgradScaled
    have h4q : WRat.eqv (WRat.ofNat 4 * quarter) WRat.one := by
      show WRat.eqv (WRat.mul (WRat.ofNat 4) quarter) WRat.one
      unfold WRat.eqv WRat.mul WRat.ofNat quarter WRat.one; decide
    have hcancel : WRat.eqv ((WRat.ofNat 4 * wratInvPos c2 hc2Pos) * (quarter * c2)) WRat.one := by
      have p1 := WRat.mul_assoc (WRat.ofNat 4) (wratInvPos c2 hc2Pos) (quarter * c2)
      have p2 := WRat.mul_eqv_mul (WRat.eqv_refl (WRat.ofNat 4))
                   (WRat.eqv_symm (WRat.mul_assoc (wratInvPos c2 hc2Pos) quarter c2))
      have p3 := WRat.mul_eqv_mul (WRat.eqv_refl (WRat.ofNat 4))
                   (WRat.mul_eqv_mul (WRat.mul_comm (wratInvPos c2 hc2Pos) quarter) (WRat.eqv_refl c2))
      have p4 := WRat.mul_eqv_mul (WRat.eqv_refl (WRat.ofNat 4))
                   (WRat.mul_assoc quarter (wratInvPos c2 hc2Pos) c2)
      have p5 := WRat.eqv_symm (WRat.mul_assoc (WRat.ofNat 4) quarter (wratInvPos c2 hc2Pos * c2))
      exact WRat.eqv_trans p1 (WRat.eqv_trans p2 (WRat.eqv_trans p3 (WRat.eqv_trans p4 (WRat.eqv_trans p5
        (WRat.eqv_trans (WRat.mul_eqv_mul h4q (wrat_invPos_mul c2 hc2Pos)) (WRat.mul_one WRat.one))))))
    have hl : WRat.eqv
        ((WRat.ofNat 4 * wratInvPos c2 hc2Pos) * ((quarter * c2) * waveGradEnergy N u v))
        (waveGradEnergy N u v) :=
      WRat.eqv_trans (WRat.eqv_symm (WRat.mul_assoc _ (quarter * c2) _))
        (WRat.eqv_trans (WRat.mul_eqv_mul hcancel (WRat.eqv_refl _)) (WRat.one_mul _))
    exact WRat.le_of_eqv_left (WRat.eqv_symm hl) hm
  -- Apply discrete Poincaré to `f = fun i => u i + v i`:
  have hf0 : WRat.eqv (u 0 + v 0) WRat.zero :=
    WRat.eqv_trans (WRat.add_eqv_add huB.1 hvB.1) (WRat.add_zero WRat.zero)
  have hpoinc := discrete_poincare_1D N (fun i => u i + v i) hf0
  have hN2NN : WRat.le WRat.zero (WRat.ofNat (N * N)) := by
    unfold WRat.le WRat.zero WRat.ofNat
    simp only [Int.natCast_one, Int.mul_one]
    exact Int.natCast_nonneg (N * N)
  have hsumL2 : WRat.le (waveL2NormSq N (fun i => u i + v i))
      ((WRat.ofNat (4 * (N * N)) * wratInvPos c2 hc2Pos) * waveEnergy N c u v) := by
    have h1 := WRat.le_trans hpoinc (WRat.mul_le_mul_of_nonneg_left hN2NN hgradLe)
    have h4N : WRat.eqv (WRat.ofNat (N * N) * WRat.ofNat 4) (WRat.ofNat (4 * (N * N))) := by
      show WRat.eqv (WRat.mul (WRat.ofNat (N * N)) (WRat.ofNat 4)) (WRat.ofNat (4 * (N * N)))
      unfold WRat.eqv WRat.mul WRat.ofNat; simp [Int.natCast_mul, Int.mul_comm]
    have hr : WRat.eqv
        (WRat.ofNat (N * N) * ((WRat.ofNat 4 * wratInvPos c2 hc2Pos) * waveEnergy N c u v))
        ((WRat.ofNat (4 * (N * N)) * wratInvPos c2 hc2Pos) * waveEnergy N c u v) :=
      WRat.eqv_trans (WRat.eqv_symm (WRat.mul_assoc _ _ _))
        (WRat.mul_eqv_mul
          (WRat.eqv_trans (WRat.eqv_symm (WRat.mul_assoc _ _ _))
            (WRat.mul_eqv_mul h4N (WRat.eqv_refl _)))
          (WRat.eqv_refl _))
    exact WRat.le_of_eqv_right h1 hr
  -- Exact parallelogram law: `2 * (waveL2NormSq N u + waveL2NormSq N v) ≈ waveL2NormSq N (u + v) + waveKinetic N u v`
  have hpara : WRat.eqv
      (WRat.ofInt 2 * (waveL2NormSq N u + waveL2NormSq N v))
      (waveL2NormSq N (fun i => u i + v i) + waveKinetic N u v) := by
    unfold waveL2NormSq waveKinetic
    have hpt : ∀ i, 1 ≤ i → i < 1 + N →
        WRat.eqv (WRat.ofInt 2 * (u i * u i + v i * v i))
                 ((u i + v i) * (u i + v i) + (u i - v i) * (u i - v i)) := by
      intro i _ _
      have s1 := WRat.add_eqv_add (wrat_sq_add (u i) (v i)) (wrat_sq_sub (u i) (v i))
      have s2 := wrat_add_four_swap (u i * u i) (WRat.ofInt 2 * (u i * v i) + v i * v i)
                                    (u i * u i) (-(WRat.ofInt 2 * (u i * v i)) + v i * v i)
      have s3 := wrat_add_four_swap (WRat.ofInt 2 * (u i * v i)) (v i * v i)
                                    (-(WRat.ofInt 2 * (u i * v i))) (v i * v i)
      have s4 := WRat.eqv_trans s3
        (WRat.eqv_trans (WRat.add_eqv_add (WRat.add_neg_eqv_zero _) (WRat.eqv_refl _))
          (WRat.zero_add _))
      have s5 := WRat.eqv_trans s1 (WRat.eqv_trans s2 (WRat.add_eqv_add (WRat.eqv_refl _) s4))
      have s6 := WRat.add_eqv_add (wrat_add_self_eqv_two_mul (u i * u i))
                                  (wrat_add_self_eqv_two_mul (v i * v i))
      exact WRat.eqv_symm (WRat.eqv_trans s5 (WRat.eqv_trans s6
        (WRat.eqv_symm (WRat.mul_add_distrib (WRat.ofInt 2) (u i * u i) (v i * v i)))))
    have h1 := WRat.mul_eqv_mul (WRat.eqv_refl (WRat.ofInt 2))
                 (WRat.eqv_symm (wratSum_add 1 N (fun i => u i * u i) (fun i => v i * v i)))
    have h2 := WRat.eqv_symm (wratSum_mul_left 1 N (WRat.ofInt 2) (fun i => u i * u i + v i * v i))
    exact WRat.eqv_trans h1 (WRat.eqv_trans h2 (WRat.eqv_trans (wratSum_congr hpt) (wratSum_add 1 N _ _)))
  have h2both : WRat.le
      (WRat.ofInt 2 * (waveL2NormSq N u + waveL2NormSq N v))
      ((WRat.ofNat (4 * (N * N)) * wratInvPos c2 hc2Pos + wratInvPos oneMinusC2 h1mc2Pos) *
        waveEnergy N c u v) := by
    have hadd := WRat.add_le_add hsumL2 hkinLe
    exact WRat.le_of_eqv_left hpara
      (WRat.le_of_eqv_right hadd (WRat.eqv_symm (WRat.add_mul_distrib _ _ _)))
  let half : WRat := ⟨1, 2, by omega⟩
  have hhalfNN : WRat.le WRat.zero half := by unfold WRat.le WRat.zero half; decide
  have hhalf2 : WRat.eqv (half * WRat.ofInt 2) WRat.one := by
    show WRat.eqv (WRat.mul half (WRat.ofInt 2)) WRat.one
    unfold WRat.eqv WRat.mul half WRat.ofInt WRat.one; decide
  have hboth : WRat.le (waveL2NormSq N u + waveL2NormSq N v)
      (poincareL2Factor N c hc0 hc1 * waveEnergy N c u v) := by
    have hm := WRat.mul_le_mul_of_nonneg_left hhalfNN h2both
    have hl : WRat.eqv (half * (WRat.ofInt 2 * (waveL2NormSq N u + waveL2NormSq N v)))
        (waveL2NormSq N u + waveL2NormSq N v) :=
      WRat.eqv_trans (WRat.eqv_symm (WRat.mul_assoc half (WRat.ofInt 2) _))
        (WRat.eqv_trans (WRat.mul_eqv_mul hhalf2 (WRat.eqv_refl _)) (WRat.one_mul _))
    have hr : WRat.eqv
        (half * ((WRat.ofNat (4 * (N * N)) * wratInvPos c2 hc2Pos + wratInvPos oneMinusC2 h1mc2Pos) *
          waveEnergy N c u v))
        (poincareL2Factor N c hc0 hc1 * waveEnergy N c u v) :=
      WRat.eqv_symm (WRat.mul_assoc half _ _)
    exact WRat.le_of_eqv_left (WRat.eqv_symm hl) (WRat.le_of_eqv_right hm hr)
  have huNN : WRat.le WRat.zero (waveL2NormSq N u) := wratSum_nonneg (fun _ _ _ => WRat.sq_nonneg _)
  have hvNN : WRat.le WRat.zero (waveL2NormSq N v) := wratSum_nonneg (fun _ _ _ => WRat.sq_nonneg _)
  exact ⟨WRat.le_trans (WRat.le_of_eqv_left (WRat.eqv_symm (WRat.add_zero _))
            (WRat.add_le_add (WRat.le_refl _) hvNN)) hboth,
         WRat.le_trans (WRat.le_of_eqv_left (WRat.eqv_symm (WRat.zero_add _))
            (WRat.add_le_add huNN (WRat.le_refl _))) hboth⟩

/-- Multi-step CFL bounded-energy stability theorem for the exact 1D wave equation:
    under `0 ≤ c ≤ 1` and zero Dirichlet boundaries, for ALL time steps `t : Nat`:
    1. Exact discrete energy conservation: `E(p[t+1], p[t]) ≈ E(p[1], p[0])`
    2. Non-negative energy: `0 ≤ E(p[t+1], p[t])`
    3. Kinetic and spatial gradient energy coercivity bound:
       `(1 - c^2) * waveKinetic(t) + (1/4 * c^2) * waveGradEnergy(t) ≤ E(p[1], p[0])`
    4. Under STRICT CFL `0 < c ∧ c < 1` (ruling out degenerate `c = 0` linear blow-up!),
       explicit time-independent `L^2` discrete Poincaré amplitude bound:
       `∑_{i=1..N} p[t+1][i]^2 ≤ poincareL2Factor N c * E(p[1], p[0])`! -/
theorem wave_cfl_stable (N : Nat) (c : WRat) (p1 p0 : Nat → WRat)
    (hp1 : ZeroBoundary N p1) (hp0 : ZeroBoundary N p0)
    (hc0 : WRat.le WRat.zero c) (hc1 : WRat.le c WRat.one) (t : Nat) :
    let cur := wavePairAt N c p1 p0 t
    WRat.eqv (waveEnergy N c cur.1 cur.2) (waveEnergy N c p1 p0) ∧
    WRat.le WRat.zero (waveEnergy N c cur.1 cur.2) ∧
    WRat.le
      ((WRat.one - c * c) * waveKinetic N cur.1 cur.2 +
       (quarter * (c * c)) * waveGradEnergy N cur.1 cur.2)
      (waveEnergy N c p1 p0) ∧
    (∀ (hPos : WRat.lt WRat.zero c) (hLt1 : WRat.lt c WRat.one),
      WRat.le (waveL2NormSq N cur.1) (poincareL2Factor N c hPos hLt1 * waveEnergy N c p1 p0)) := by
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
  refine ⟨hcons t, hnonneg, WRat.le_of_eqv_right hcoerc (hcons t), fun hPos hLt1 => ?_⟩
  have ⟨hl2, _⟩ := waveL2_bounded_by_energy N c _ _ hB.1 hB.2 hPos hLt1
  exact WRat.le_of_eqv_right hl2 (WRat.mul_eqv_mul (WRat.eqv_refl _) (hcons t))

/-- **Strict CFL Stability Theorem (`wave_cfl_strict_stable`, `0 < c ∧ c < 1`):**
    Requires strict `0 < c < 1` upfront, guaranteeing exact energy conservation, nonnegativity,
    strictly positive coercivity weights, AND explicit time-independent discrete Poincaré `L^2`
    amplitude bounds on BOTH `p[t+1]` and `p[t]` for every `t : Nat`! -/
theorem wave_cfl_strict_stable (N : Nat) (c : WRat) (p1 p0 : Nat → WRat)
    (hp1 : ZeroBoundary N p1) (hp0 : ZeroBoundary N p0)
    (hc0 : WRat.lt WRat.zero c) (hc1 : WRat.lt c WRat.one) (t : Nat) :
    let cur := wavePairAt N c p1 p0 t
    WRat.eqv (waveEnergy N c cur.1 cur.2) (waveEnergy N c p1 p0) ∧
    WRat.le WRat.zero (waveEnergy N c cur.1 cur.2) ∧
    WRat.le (waveL2NormSq N cur.1) (poincareL2Factor N c hc0 hc1 * waveEnergy N c p1 p0) ∧
    WRat.le (waveL2NormSq N cur.2) (poincareL2Factor N c hc0 hc1 * waveEnergy N c p1 p0) := by
  have hcons := (wave_cfl_stable N c p1 p0 hp1 hp0 (wrat_le_of_lt hc0) (wrat_le_of_lt hc1) t).1
  have hnonneg := (wave_cfl_stable N c p1 p0 hp1 hp0 (wrat_le_of_lt hc0) (wrat_le_of_lt hc1) t).2.1
  have hB := wavePairAt_zeroBoundary N c p1 p0 hp1 hp0 t
  have ⟨hl1, hl2⟩ := waveL2_bounded_by_energy N c _ _ hB.1 hB.2 hc0 hc1
  exact ⟨hcons, hnonneg,
         WRat.le_of_eqv_right hl1 (WRat.mul_eqv_mul (WRat.eqv_refl _) hcons),
         WRat.le_of_eqv_right hl2 (WRat.mul_eqv_mul (WRat.eqv_refl _) hcons)⟩

/-- **Necessity of `0 < c` (Degenerate `c = 0` Linear Blow-Up Witness):**
    When `c = 0`, `waveStep1D` degenerates to `p[t+1] = 2p[t] - p[t-1]`, causing unbounded
    linear amplitude growth `p[t+1][1] ≈ t + 1` even though `waveEnergy = 1` stays constant!
    Formally demonstrates why `0 < c ∧ c < 1` is required for `L^2` amplitude stability. -/
theorem wave_c0_linear_blowup :
    let p0 : Nat → WRat := fun _ => WRat.zero
    let p1 : Nat → WRat := fun i => if i == 1 then WRat.one else WRat.zero
    ∀ t : Nat,
      WRat.eqv ((wavePairAt 1 WRat.zero p1 p0 t).1 1) (WRat.ofNat (t + 1)) ∧
      WRat.eqv ((wavePairAt 1 WRat.zero p1 p0 t).2 1) (WRat.ofNat t) := by
  dsimp only
  intro t
  induction t with
  | zero =>
    unfold wavePairAt
    exact ⟨WRat.eqv_refl WRat.one, WRat.eqv_refl WRat.zero⟩
  | succ k ih =>
    unfold wavePairAt
    refine ⟨?_, ih.1⟩
    unfold waveStep1D
    simp only [Nat.le_refl, and_self, ↓reduceIte]
    have hz : WRat.eqv ((WRat.zero * WRat.zero) * laplacian1D (wavePairAt 1 WRat.zero
        (fun i => if i == 1 then WRat.one else WRat.zero) (fun _ => WRat.zero) k).1 1) WRat.zero :=
      WRat.eqv_trans (WRat.mul_eqv_mul (WRat.zero_mul WRat.zero) (WRat.eqv_refl _)) (WRat.zero_mul _)
    have hstep : WRat.eqv
        (WRat.ofInt 2 * (wavePairAt 1 WRat.zero
          (fun i => if i == 1 then WRat.one else WRat.zero) (fun _ => WRat.zero) k).1 1 -
         (wavePairAt 1 WRat.zero
          (fun i => if i == 1 then WRat.one else WRat.zero) (fun _ => WRat.zero) k).2 1)
        (WRat.ofNat (k + 2)) := by
      have h1 := WRat.sub_eqv_sub (WRat.mul_eqv_mul (WRat.eqv_refl (WRat.ofInt 2)) ih.1) ih.2
      have h2 : WRat.eqv (WRat.ofInt 2 * WRat.ofNat (k + 1) - WRat.ofNat k) (WRat.ofNat (k + 2)) := by
        show WRat.eqv (WRat.add (WRat.mul (WRat.ofInt 2) (WRat.ofNat (k + 1))) (WRat.neg (WRat.ofNat k)))
                      (WRat.ofNat (k + 2))
        unfold WRat.eqv WRat.add WRat.mul WRat.neg WRat.ofInt WRat.ofNat
        simp; omega
      exact WRat.eqv_trans h1 h2
    exact WRat.eqv_trans (WRat.add_eqv_add hstep hz) (WRat.add_zero _)

/-! ### Damped 1D Wave Equation & Passive Rayleigh Energy Dissipation (`damped_wave_energy_dissipates`) -/

private theorem one_add_pos_of_nonneg (gamma : WRat) (hg : WRat.le WRat.zero gamma) :
    WRat.lt WRat.zero (WRat.one + gamma) := by
  rw [WRat.zero_le_iff] at hg
  rw [WRat.zero_lt_iff]
  show 0 < (WRat.add WRat.one gamma).num
  unfold WRat.add WRat.one
  dsimp only
  have hd := gamma.denPos
  omega

/-- Exact centered-damping 1D finite-difference wave equation step (`gamma ≥ 0`):
    `(1 + gamma) * p[t+1][i] = 2 * p[t][i] - (1 - gamma) * p[t-1][i] + c^2 * Δp[t][i]`
    for interior `1 ≤ i ≤ N`, and `0` on Dirichlet boundaries.
    Specializes identically to `waveStep1D` when `gamma = 0` and guarantees unconditionally
    passive Rayleigh energy dissipation for all `gamma ≥ 0`! -/
def dampedWaveStep1D (N : Nat) (c gamma : WRat) (hg : WRat.le WRat.zero gamma)
    (u v : Nat → WRat) : Nat → WRat :=
  let inv1pg := wratInvPos (WRat.one + gamma) (one_add_pos_of_nonneg gamma hg)
  fun i =>
    if 1 ≤ i ∧ i ≤ N then
      inv1pg * ((WRat.ofInt 2 * u i - (WRat.one - gamma) * v i) + (c * c) * laplacian1D u i)
    else
      WRat.zero

theorem dampedWaveStep1D_zeroBoundary (N : Nat) (c gamma : WRat) (hg : WRat.le WRat.zero gamma)
    (u v : Nat → WRat) :
    ZeroBoundary N (dampedWaveStep1D N c gamma hg u v) := by
  constructor
  · unfold dampedWaveStep1D; simp; exact WRat.eqv_refl WRat.zero
  · intro i hi
    unfold dampedWaveStep1D
    have hnot : ¬ (1 ≤ i ∧ i ≤ N) := by omega
    simp [hnot]
    exact WRat.eqv_refl WRat.zero

/-- Iterate consecutive damped wave time-slice pairs `(p[t], p[t-1])` starting from `(p1, p0)`. -/
def dampedWavePairAt (N : Nat) (c gamma : WRat) (hg : WRat.le WRat.zero gamma)
    (p1 p0 : Nat → WRat) : Nat → (Nat → WRat) × (Nat → WRat)
  | 0     => (p1, p0)
  | t + 1 =>
    let (u, v) := dampedWavePairAt N c gamma hg p1 p0 t
    (dampedWaveStep1D N c gamma hg u v, u)

private theorem dampedWavePairAt_zeroBoundary (N : Nat) (c gamma : WRat)
    (hg : WRat.le WRat.zero gamma) (p1 p0 : Nat → WRat)
    (hp1 : ZeroBoundary N p1) (hp0 : ZeroBoundary N p0) (t : Nat) :
    ZeroBoundary N (dampedWavePairAt N c gamma hg p1 p0 t).1 ∧
    ZeroBoundary N (dampedWavePairAt N c gamma hg p1 p0 t).2 := by
  induction t with
  | zero => exact ⟨hp1, hp0⟩
  | succ k ih =>
    unfold dampedWavePairAt
    exact ⟨dampedWaveStep1D_zeroBoundary N c gamma hg _ _, ih.1⟩

/-- Exact single-step Rayleigh dissipation functional `gamma * ∑_{i=1..N} (w_i - v_i)^2`. -/
def rayleighDissipation (N : Nat) (gamma : WRat) (w v : Nat → WRat) : WRat :=
  gamma * wratSum 1 N (fun i => (w i - v i) * (w i - v i))

/-- **Exact Single-Step Discrete Rayleigh Dissipation Identity (`dampedWaveEnergy_step_exact`):**
    `waveEnergy N c w u + gamma * ∑_{i=1..N} (w_i - v_i)^2 ≈ waveEnergy N c u v`! -/
theorem dampedWaveEnergy_step_exact (N : Nat) (c gamma : WRat) (hg : WRat.le WRat.zero gamma)
    (u v : Nat → WRat) (hvB : ZeroBoundary N v) :
    let w := dampedWaveStep1D N c gamma hg u v
    WRat.eqv (waveEnergy N c w u + rayleighDissipation N gamma w v) (waveEnergy N c u v) := by
  dsimp only
  let w := dampedWaveStep1D N c gamma hg u v
  let g := fun i => w i - v i
  have hwB : ZeroBoundary N w := dampedWaveStep1D_zeroBoundary N c gamma hg u v
  have hg0 : WRat.eqv (g 0) WRat.zero :=
    WRat.eqv_trans (WRat.sub_eqv_sub hwB.1 hvB.1) (WRat.sub_self_eqv_zero WRat.zero)
  have hgN1 : WRat.eqv (g (N + 1)) WRat.zero :=
    WRat.eqv_trans (WRat.sub_eqv_sub (hwB.2 (N + 1) (by omega)) (hvB.2 (N + 1) (by omega)))
      (WRat.sub_self_eqv_zero WRat.zero)
  -- Pointwise damped leapfrog identity:
  -- `(w i - u i)^2 - (u i - v i)^2 ≈ (c^2 * Δu_i) * g_i - gamma * g_i^2`
  have hpoint : ∀ i, 1 ≤ i → i < 1 + N →
      WRat.eqv ((w i - u i) * (w i - u i) - (u i - v i) * (u i - v i))
               ((c * c) * (laplacian1D u i * g i) - gamma * (g i * g i)) := by
    intro i hi1 hiN
    have hin : 1 ≤ i ∧ i ≤ N := ⟨hi1, by omega⟩
    have h1pgPos := one_add_pos_of_nonneg gamma hg
    -- Multiply `w i` by `(1 + gamma)`: `(1 + gamma) * w i ≈ 2 u_i - (1 - gamma) v_i + c^2 Δu_i`
    have hmulW : WRat.eqv ((WRat.one + gamma) * w i)
        ((WRat.ofInt 2 * u i - (WRat.one - gamma) * v i) + (c * c) * laplacian1D u i) := by
      have hwDef : w i = wratInvPos (WRat.one + gamma) h1pgPos *
          ((WRat.ofInt 2 * u i - (WRat.one - gamma) * v i) + (c * c) * laplacian1D u i) := by
        unfold w dampedWaveStep1D; simp [hin]
      rw [hwDef]
      exact WRat.eqv_trans (WRat.eqv_symm (WRat.mul_assoc (WRat.one + gamma) _ _))
        (WRat.eqv_trans (WRat.mul_eqv_mul (wrat_mul_invPos (WRat.one + gamma) h1pgPos) (WRat.eqv_refl _))
          (WRat.one_mul _))
    -- From `(1 + gamma)*w i ≈ 2 u i - (1 - gamma)*v i + c^2 Δu i`,
    -- rearrange to `(w i - u i) - (u i - v i) ≈ c^2 Δu i - gamma * (w i - v i)`:
    have hdiff : WRat.eqv ((w i - u i) - (u i - v i))
        ((c * c) * laplacian1D u i - gamma * g i) := by
      -- Prove via direct rational identity: `((w i - u i) - (u i - v i)) + gamma * (w i - v i) ≈ c^2 Δu i`!
      have hsumLHS : WRat.eqv
          (((w i - u i) - (u i - v i)) + gamma * g i)
          (((WRat.one + gamma) * w i + (WRat.one - gamma) * v i) - WRat.ofInt 2 * u i) := by
        -- Pure linear algebra in `WRat` (checked by expanding via `eqv` over `Int`!):
        have hw1 : WRat.eqv ((WRat.one + gamma) * w i) (w i + gamma * w i) :=
          WRat.eqv_trans (WRat.add_mul_distrib WRat.one gamma (w i))
            (WRat.add_eqv_add (WRat.one_mul (w i)) (WRat.eqv_refl _))
        have hv1 : WRat.eqv ((WRat.one - gamma) * v i) (v i - gamma * v i) :=
          WRat.eqv_trans (wrat_sub_mul WRat.one gamma (v i))
            (WRat.sub_eqv_sub (WRat.one_mul (v i)) (WRat.eqv_refl _))
        have hg1 : WRat.eqv (gamma * g i) (gamma * w i - gamma * v i) :=
          wrat_mul_sub gamma (w i) (v i)
        have h2u : WRat.eqv (-(WRat.ofInt 2 * u i)) (-u i + -u i) :=
          WRat.eqv_trans (WRat.neg_eqv_neg (WRat.eqv_symm (wrat_add_self_eqv_two_mul (u i))))
            (wrat_neg_add (u i) (u i))
        have hLHS1 : WRat.eqv ((w i - u i) - (u i - v i)) ((w i + v i) + (-u i + -u i)) := by
          have a1 := WRat.add_eqv_add (WRat.eqv_refl (w i + -u i))
            (WRat.eqv_trans (wrat_neg_add (u i) (-v i))
              (WRat.add_eqv_add (WRat.eqv_refl (-u i)) (wrat_neg_neg (v i))))
          have a2 := WRat.add_eqv_add (WRat.eqv_refl (w i + -u i)) (WRat.add_comm (-u i) (v i))
          exact WRat.eqv_trans a1 (WRat.eqv_trans a2 (wrat_add_four_swap (w i) (-u i) (v i) (-u i)))
        have hLHS2 := WRat.eqv_trans (WRat.add_eqv_add hLHS1 hg1)
          (WRat.eqv_trans (WRat.add_assoc (w i + v i) (-u i + -u i) (gamma * w i - gamma * v i))
            (WRat.eqv_trans (WRat.add_eqv_add (WRat.eqv_refl _) (WRat.add_comm (-u i + -u i) (gamma * w i - gamma * v i)))
              (WRat.eqv_symm (WRat.add_assoc (w i + v i) (gamma * w i - gamma * v i) (-u i + -u i)))))
        have hRHS1 : WRat.eqv
            (((WRat.one + gamma) * w i + (WRat.one - gamma) * v i) - WRat.ofInt 2 * u i)
            (((w i + v i) + (gamma * w i - gamma * v i)) + (-u i + -u i)) :=
          WRat.add_eqv_add
            (WRat.eqv_trans (WRat.add_eqv_add hw1 hv1)
              (wrat_add_four_swap (w i) (gamma * w i) (v i) (-(gamma * v i))))
            h2u
        exact WRat.eqv_trans hLHS2 (WRat.eqv_symm hRHS1)
      have hRHS_eq : WRat.eqv
          (((WRat.one + gamma) * w i + (WRat.one - gamma) * v i) - WRat.ofInt 2 * u i)
          ((c * c) * laplacian1D u i) := by
        let A := WRat.ofInt 2 * u i
        let B := (WRat.one - gamma) * v i
        let C := (c * c) * laplacian1D u i
        have s1 := WRat.add_eqv_add (WRat.add_eqv_add hmulW (WRat.eqv_refl B)) (WRat.eqv_refl (-A))
        -- `((A - B) + C) + B + -A ≈ C`
        have s2 : WRat.eqv (((A + -B) + C) + B) (A + C) := by
          have q1 := WRat.add_assoc (A + -B) C B
          have q2 := WRat.add_eqv_add (WRat.eqv_refl (A + -B)) (WRat.add_comm C B)
          have q3 := WRat.eqv_symm (WRat.add_assoc (A + -B) B C)
          have q4 := WRat.eqv_trans (WRat.add_assoc A (-B) B)
            (WRat.eqv_trans (WRat.add_eqv_add (WRat.eqv_refl A)
              (WRat.eqv_trans (WRat.add_comm (-B) B) (WRat.add_neg_eqv_zero B))) (WRat.add_zero A))
          exact WRat.eqv_trans q1 (WRat.eqv_trans q2 (WRat.eqv_trans q3 (WRat.add_eqv_add q4 (WRat.eqv_refl C))))
        have s3 : WRat.eqv ((A + C) + -A) C := by
          have q1 := WRat.add_comm (A + C) (-A)
          have q2 := WRat.eqv_symm (WRat.add_assoc (-A) A C)
          have q3 := WRat.eqv_trans (WRat.add_comm (-A) A) (WRat.add_neg_eqv_zero A)
          exact WRat.eqv_trans q1 (WRat.eqv_trans q2 (WRat.eqv_trans (WRat.add_eqv_add q3 (WRat.eqv_refl C)) (WRat.zero_add C)))
        exact WRat.eqv_trans s1 (WRat.eqv_trans (WRat.add_eqv_add s2 (WRat.eqv_refl (-A))) s3)
      -- Now `X + Y ≈ Z → X ≈ Z - Y`
      have htot := WRat.eqv_trans hsumLHS hRHS_eq
      have hsub := WRat.add_eqv_add htot (WRat.eqv_refl (-(gamma * g i)))
      have hcancel := WRat.eqv_trans (WRat.add_assoc ((w i - u i) - (u i - v i)) (gamma * g i) (-(gamma * g i)))
        (WRat.eqv_trans (WRat.add_eqv_add (WRat.eqv_refl _) (WRat.add_neg_eqv_zero _)) (WRat.add_zero _))
      exact WRat.eqv_trans (WRat.eqv_symm hcancel) hsub
    have hsum : WRat.eqv ((w i - u i) + (u i - v i)) (g i) := wrat_add_cancel_mid (w i) (u i) (v i)
    have hsq := WRat.eqv_symm (wrat_diff_sq (w i - u i) (u i - v i))
    have hmul := WRat.mul_eqv_mul hdiff hsum
    have hdist := wrat_sub_mul ((c * c) * laplacian1D u i) (gamma * g i) (g i)
    exact WRat.eqv_trans hsq (WRat.eqv_trans hmul (WRat.eqv_trans hdist
      (WRat.sub_eqv_sub (WRat.mul_assoc (c * c) (laplacian1D u i) (g i))
                        (WRat.mul_assoc gamma (g i) (g i)))))
  -- Sum over `i = 1 .. N`
  have hsumKin : WRat.eqv
      (wratSum 1 N (fun i => (w i - u i) * (w i - u i)) -
       wratSum 1 N (fun i => (u i - v i) * (u i - v i)))
      ((c * c) * wratSum 1 N (fun i => laplacian1D u i * g i) - rayleighDissipation N gamma w v) :=
    WRat.eqv_trans (WRat.eqv_symm (wratSum_sub 1 N _ _))
      (WRat.eqv_trans (wratSum_congr hpoint)
        (WRat.eqv_trans (wratSum_sub 1 N _ _)
          (WRat.sub_eqv_sub (wratSum_mul_left 1 N (c * c) _) (wratSum_mul_left 1 N gamma _))))
  have hsbp := summation_by_parts_zero N u g hg0 hgN1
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
      exact WRat.eqv_trans (WRat.mul_eqv_mul (WRat.eqv_refl _) hgDiff)
        (WRat.eqv_trans (wrat_mul_sub (u (j + 1) - u j) _ _)
          (WRat.sub_eqv_sub (WRat.mul_comm _ _) (WRat.eqv_refl _)))
    exact WRat.eqv_trans (wratSum_congr hpt) (wratSum_sub 0 (N + 1) _ _)
  -- Combine `K1 - K0 ≈ -(Q1 - Q0) - D` → `(K1 + Q1) + D ≈ K0 + Q0`!
  have hcombine : WRat.eqv
      (wratSum 1 N (fun i => (w i - u i) * (w i - u i)) -
       wratSum 1 N (fun i => (u i - v i) * (u i - v i)))
      (-((c * c) * wratSum 0 (N + 1) (fun j => (w (j + 1) - w j) * (u (j + 1) - u j)) -
         (c * c) * wratSum 0 (N + 1) (fun j => (u (j + 1) - u j) * (v (j + 1) - v j))) -
       rayleighDissipation N gamma w v) := by
    have s1 := WRat.mul_eqv_mul (WRat.eqv_refl (c * c)) hsbp
    have s2 := wrat_mul_neg (c * c) (wratSum 0 (N + 1) (fun j => (u (j + 1) - u j) * (g (j + 1) - g j)))
    have s3 := WRat.neg_eqv_neg (WRat.eqv_trans (WRat.mul_eqv_mul (WRat.eqv_refl (c * c)) hgradSplit)
                                                (wrat_mul_sub (c * c) _ _))
    exact WRat.eqv_trans hsumKin (WRat.sub_eqv_sub (WRat.eqv_trans s1 (WRat.eqv_trans s2 s3)) (WRat.eqv_refl _))
  have hrearr : ∀ K1 K0 Q1 Q0 D : WRat,
      WRat.eqv (K1 - K0) (-(Q1 - Q0) - D) → WRat.eqv ((K1 + Q1) + D) (K0 + Q0) := by
    intro K1 K0 Q1 Q0 D h
    -- Add `K0 + Q1 + D` to both sides
    have hneg : WRat.eqv (-(Q1 - Q0)) (Q0 - Q1) :=
      WRat.eqv_trans (wrat_neg_add Q1 (-Q0))
        (WRat.eqv_trans (WRat.add_eqv_add (WRat.eqv_refl (-Q1)) (wrat_neg_neg Q0)) (WRat.add_comm (-Q1) Q0))
    have h1 := WRat.add_eqv_add (WRat.eqv_trans h (WRat.add_eqv_add hneg (WRat.eqv_refl (-D))))
                 (WRat.eqv_refl (D + (K0 + Q1)))
    have hL : WRat.eqv ((K1 - K0) + (D + (K0 + Q1))) ((K1 + Q1) + D) := by
      have p1 := WRat.add_eqv_add (WRat.eqv_refl (K1 - K0)) (WRat.add_comm D (K0 + Q1))
      have p2 := WRat.eqv_symm (WRat.add_assoc (K1 - K0) (K0 + Q1) D)
      have p3 : WRat.eqv ((K1 - K0) + (K0 + Q1)) (K1 + Q1) := by
        have q1 := WRat.add_assoc K1 (-K0) (K0 + Q1)
        have q2 := WRat.add_eqv_add (WRat.eqv_refl K1) (WRat.eqv_symm (WRat.add_assoc (-K0) K0 Q1))
        have q3 := WRat.add_eqv_add (WRat.eqv_refl K1)
                     (WRat.eqv_trans (WRat.add_eqv_add (WRat.eqv_trans (WRat.add_comm _ _) (WRat.add_neg_eqv_zero K0))
                                                       (WRat.eqv_refl Q1)) (WRat.zero_add Q1))
        exact WRat.eqv_trans q1 (WRat.eqv_trans q2 q3)
      exact WRat.eqv_trans p1 (WRat.eqv_trans p2 (WRat.add_eqv_add p3 (WRat.eqv_refl D)))
    have hR : WRat.eqv (((Q0 - Q1) + -D) + (D + (K0 + Q1))) (K0 + Q0) := by
      have p1 := WRat.add_assoc (Q0 - Q1) (-D) (D + (K0 + Q1))
      have p2 := WRat.add_eqv_add (WRat.eqv_refl (Q0 - Q1)) (WRat.eqv_symm (WRat.add_assoc (-D) D (K0 + Q1)))
      have p3 := WRat.add_eqv_add (WRat.eqv_refl (Q0 - Q1))
                   (WRat.eqv_trans (WRat.add_eqv_add (WRat.eqv_trans (WRat.add_comm _ _) (WRat.add_neg_eqv_zero D))
                                                     (WRat.eqv_refl (K0 + Q1))) (WRat.zero_add _))
      have p4 : WRat.eqv ((Q0 - Q1) + (K0 + Q1)) (K0 + Q0) := by
        have q0 := WRat.add_eqv_add (WRat.eqv_refl (Q0 - Q1)) (WRat.add_comm K0 Q1)
        have q1 := WRat.add_assoc Q0 (-Q1) (Q1 + K0)
        have q2 := WRat.add_eqv_add (WRat.eqv_refl Q0) (WRat.eqv_symm (WRat.add_assoc (-Q1) Q1 K0))
        have q3 := WRat.add_eqv_add (WRat.eqv_refl Q0)
                     (WRat.eqv_trans (WRat.add_eqv_add (WRat.eqv_trans (WRat.add_comm _ _) (WRat.add_neg_eqv_zero Q1))
                                                       (WRat.eqv_refl K0)) (WRat.zero_add K0))
        exact WRat.eqv_trans q0 (WRat.eqv_trans q1 (WRat.eqv_trans q2 (WRat.eqv_trans q3 (WRat.add_comm Q0 K0))))
      exact WRat.eqv_trans p1 (WRat.eqv_trans p2 (WRat.eqv_trans p3 p4))
    exact WRat.eqv_trans (WRat.eqv_symm hL) (WRat.eqv_trans h1 hR)
  exact hrearr _ _ _ _ _ hcombine

/-- **Passive Damped 1D Wave Energy Dissipation Theorem (`damped_wave_energy_dissipates`):**
    Under CFL `0 ≤ c ≤ 1`, nonnegative damping `gamma ≥ 0`, and zero Dirichlet boundaries,
    for EVERY time step `t : Nat`:
    1. **Single-step monotonicity**: `E(t + 1) ≤ E(t)` (exact Rayleigh drop `gamma * ∑ (w_i - v_i)^2 ≥ 0`),
    2. **Global passivity**: `0 ≤ E(t) ≤ E(0)` (zero energy creation for all `t`),
    3. **Strict CFL `L^2` stability**: whenever `0 < c < 1`, `waveL2NormSq N p[t+1] ≤ poincareL2Factor N c * E(0)`! -/
theorem damped_wave_energy_dissipates (N : Nat) (c gamma : WRat)
    (hg : WRat.le WRat.zero gamma) (p1 p0 : Nat → WRat)
    (hp1 : ZeroBoundary N p1) (hp0 : ZeroBoundary N p0)
    (hc0 : WRat.le WRat.zero c) (hc1 : WRat.le c WRat.one) (t : Nat) :
    let cur := dampedWavePairAt N c gamma hg p1 p0 t
    let nxt := dampedWavePairAt N c gamma hg p1 p0 (t + 1)
    WRat.le (waveEnergy N c nxt.1 nxt.2) (waveEnergy N c cur.1 cur.2) ∧
    WRat.le WRat.zero (waveEnergy N c cur.1 cur.2) ∧
    WRat.le (waveEnergy N c cur.1 cur.2) (waveEnergy N c p1 p0) ∧
    (∀ (hPos : WRat.lt WRat.zero c) (hLt1 : WRat.lt c WRat.one),
      WRat.le (waveL2NormSq N cur.1) (poincareL2Factor N c hPos hLt1 * waveEnergy N c p1 p0)) := by
  have hstepLe : ∀ k,
      WRat.le (waveEnergy N c (dampedWavePairAt N c gamma hg p1 p0 (k + 1)).1
                              (dampedWavePairAt N c gamma hg p1 p0 (k + 1)).2)
              (waveEnergy N c (dampedWavePairAt N c gamma hg p1 p0 k).1
                              (dampedWavePairAt N c gamma hg p1 p0 k).2) := by
    intro k
    have hB := dampedWavePairAt_zeroBoundary N c gamma hg p1 p0 hp1 hp0 k
    have hexact := dampedWaveEnergy_step_exact N c gamma hg
      (dampedWavePairAt N c gamma hg p1 p0 k).1 (dampedWavePairAt N c gamma hg p1 p0 k).2 hB.2
    have hdissNN : WRat.le WRat.zero (rayleighDissipation N gamma
      (dampedWaveStep1D N c gamma hg (dampedWavePairAt N c gamma hg p1 p0 k).1 (dampedWavePairAt N c gamma hg p1 p0 k).2)
      (dampedWavePairAt N c gamma hg p1 p0 k).2) :=
      WRat.mul_nonneg hg (wratSum_nonneg (fun _ _ _ => WRat.sq_nonneg _))
    have hle := WRat.add_le_add
      (WRat.le_refl (waveEnergy N c
        (dampedWaveStep1D N c gamma hg (dampedWavePairAt N c gamma hg p1 p0 k).1 (dampedWavePairAt N c gamma hg p1 p0 k).2)
        (dampedWavePairAt N c gamma hg p1 p0 k).1))
      hdissNN
    exact WRat.le_of_eqv_left (WRat.eqv_symm (WRat.add_zero _)) (WRat.le_of_eqv_right hle hexact)
  have hleInit : ∀ k,
      WRat.le (waveEnergy N c (dampedWavePairAt N c gamma hg p1 p0 k).1
                              (dampedWavePairAt N c gamma hg p1 p0 k).2)
              (waveEnergy N c p1 p0) := by
    intro k
    induction k with
    | zero => exact WRat.le_refl _
    | succ m ih => exact WRat.le_trans (hstepLe m) ih
  have hB := dampedWavePairAt_zeroBoundary N c gamma hg p1 p0 hp1 hp0 t
  have ⟨_, hnonneg⟩ := waveEnergy_cfl_coercive N c _ _ hB.1 hB.2 hc0 hc1
  refine ⟨hstepLe t, hnonneg, hleInit t, fun hPos hLt1 => ?_⟩
  have ⟨hl2, _⟩ := waveL2_bounded_by_energy N c _ _ hB.1 hB.2 hPos hLt1
  have hfacNN : WRat.le WRat.zero (poincareL2Factor N c hPos hLt1) := by
    unfold poincareL2Factor
    have hhalf : WRat.le WRat.zero ⟨1, 2, by omega⟩ := by unfold WRat.le WRat.zero; decide
    have h4N : WRat.le WRat.zero (WRat.ofNat (4 * (N * N))) := by
      unfold WRat.le WRat.zero WRat.ofNat
      simp only [Int.natCast_one, Int.mul_one]
      exact Int.natCast_nonneg (4 * (N * N))
    have hi1 := wrat_le_of_lt (wratInvPos_pos (c * c) (wrat_mul_pos hPos hPos))
    have hi2 := wrat_le_of_lt (wratInvPos_pos (WRat.one - c * c)
      (wrat_zero_lt_sub_iff.mpr (wrat_sq_lt_one hPos hLt1)))
    exact WRat.mul_nonneg hhalf
      (WRat.le_of_eqv_left (WRat.eqv_symm (WRat.add_zero WRat.zero))
        (WRat.add_le_add (WRat.mul_nonneg h4N hi1) hi2))
  exact WRat.le_trans hl2 (WRat.mul_le_mul_of_nonneg_left hfacNN (hleInit t))

/-- Concrete strict-dissipation witness: with `N = 1`, `c = 1/2`, `gamma = 1/2`, and a non-zero
    initial impulse `p1(1) = 1, p0(1) = 0`, wave energy strictly decreases (`E(1) < E(0)`)! -/
theorem damped_wave_strict_dissipation_witness :
    let c : WRat := ⟨1, 2, by decide⟩
    let g : WRat := ⟨1, 2, by decide⟩
    let hg : WRat.le WRat.zero g := by unfold WRat.le WRat.zero g; decide
    let p0 : Nat → WRat := fun _ => WRat.zero
    let p1 : Nat → WRat := fun i => if i == 1 then WRat.one else WRat.zero
    let nxt := dampedWavePairAt 1 c g hg p1 p0 1
    WRat.lt (waveEnergy 1 c nxt.1 nxt.2) (waveEnergy 1 c p1 p0) := by
  decide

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

private theorem monotoneLevels_head_bounds (th lv defLvl : WRat) (rest : List (WRat × WRat))
    (hmono : MonotoneLevels ((th, lv) :: rest) defLvl) :
    WRat.le lv defLvl ∧ ∀ b ∈ rest, WRat.le lv b.2 := by
  induction rest generalizing th lv with
  | nil =>
    exact ⟨hmono, fun _ h => by cases h⟩
  | cons b2 tl ih =>
    rcases b2 with ⟨t2, l2⟩
    obtain ⟨h12, hrest⟩ := hmono
    have ⟨h2def, h2all⟩ := ih t2 l2 hrest
    refine ⟨WRat.le_trans h12 h2def, fun b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl | htl
    · exact h12
    · exact WRat.le_trans h12 (h2all b htl)

private theorem monotoneLevels_tail (b : WRat × WRat) (rest : List (WRat × WRat)) (defLvl : WRat)
    (hmono : MonotoneLevels (b :: rest) defLvl) :
    MonotoneLevels rest defLvl := by
  cases rest with
  | nil => trivial
  | cons b2 tl => exact hmono.2

/-- Monotonicity of cel-shading luminance quantization directly from `MonotoneLevels bands defLvl`. -/
theorem celQuantize_monotone (bands : List (WRat × WRat)) (defLvl l1 l2 : WRat)
    (hmono : MonotoneLevels bands defLvl)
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
        have ⟨hdef, hall⟩ := monotoneLevels_head_bounds th lv defLvl rest hmono
        exact celQuantize_ge_head rest defLvl l2 lv hdef hall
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
      exact ih (monotoneLevels_tail (th, lv) rest defLvl hmono)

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

/-- Scale-invariant silhouette edge rule: classifies a pixel as a silhouette outline when
    `(normal · viewDir)^2 ≤ threshold^2 * normSq(normal) * normSq(viewDir)`
    (exact float-free equivalent of `|cos θ| ≤ |threshold|`, independent of vector lengths!). -/
def isSilhouetteEdge (normal viewDir : OpticsPBR.Vec3Q) (threshold : WRat) : Bool :=
  let d := OpticsPBR.Vec3Q.dot normal viewDir
  WRat.ble (d * d)
    ((threshold * threshold) * (OpticsPBR.Vec3Q.normSq normal * OpticsPBR.Vec3Q.normSq viewDir))

theorem isSilhouetteEdge_iff (normal viewDir : OpticsPBR.Vec3Q) (threshold : WRat) :
    isSilhouetteEdge normal viewDir threshold = true ↔
      WRat.le (OpticsPBR.Vec3Q.dot normal viewDir * OpticsPBR.Vec3Q.dot normal viewDir)
        ((threshold * threshold) * (OpticsPBR.Vec3Q.normSq normal * OpticsPBR.Vec3Q.normSq viewDir)) :=
  WRat.ble_iff _ _

theorem isSilhouetteEdge_symm (n v : OpticsPBR.Vec3Q) (threshold : WRat) :
    isSilhouetteEdge n v threshold = isSilhouetteEdge v n threshold := by
  have hd := OpticsPBR.Vec3Q.dot_comm n v
  have hd2 := WRat.mul_eqv_mul hd hd
  have hnr := WRat.mul_eqv_mul (WRat.eqv_refl (threshold * threshold))
    (WRat.mul_comm (OpticsPBR.Vec3Q.normSq n) (OpticsPBR.Vec3Q.normSq v))
  apply Bool.eq_iff_iff.mpr
  rw [isSilhouetteEdge_iff, isSilhouetteEdge_iff]
  exact ⟨fun h => WRat.le_of_eqv_left (WRat.eqv_symm hd2) (WRat.le_of_eqv_right h hnr),
         fun h => WRat.le_of_eqv_left hd2 (WRat.le_of_eqv_right h (WRat.eqv_symm hnr))⟩

/-- **Scale-Invariance Theorem (`isSilhouetteEdge_scale_invariant`):**
    Rescaling `normal` or `viewDir` by ANY non-zero rational scalars `kn, kv` leaves
    `isSilhouetteEdge` strictly invariant! -/
theorem isSilhouetteEdge_scale_invariant (n v : OpticsPBR.Vec3Q) (kn kv threshold : WRat)
    (hkn : kn.num ≠ 0) (hkv : kv.num ≠ 0) :
    isSilhouetteEdge (OpticsPBR.Vec3Q.scale kn n) (OpticsPBR.Vec3Q.scale kv v) threshold =
      isSilhouetteEdge n v threshold := by
  apply Bool.eq_iff_iff.mpr
  rw [isSilhouetteEdge_iff, isSilhouetteEdge_iff]
  let scaleFactor : WRat := (kn * kn) * (kv * kv)
  have hsfPos : WRat.lt WRat.zero scaleFactor :=
    wrat_mul_pos (wrat_pos_of_sq_nz kn hkn) (wrat_pos_of_sq_nz kv hkv)
  have hdot : WRat.eqv (OpticsPBR.Vec3Q.dot (OpticsPBR.Vec3Q.scale kn n) (OpticsPBR.Vec3Q.scale kv v))
      ((kn * kv) * OpticsPBR.Vec3Q.dot n v) :=
    WRat.eqv_trans (OpticsPBR.Vec3Q.dot_scale_left kn n (OpticsPBR.Vec3Q.scale kv v))
      (WRat.eqv_trans (WRat.mul_eqv_mul (WRat.eqv_refl kn) (OpticsPBR.Vec3Q.dot_scale_right kv n v))
        (WRat.eqv_symm (WRat.mul_assoc kn kv _)))
  have hknkv : WRat.eqv ((kn * kv) * (kn * kv)) scaleFactor := by
    dsimp only [scaleFactor]
    have p1 := WRat.mul_assoc kn kv (kn * kv)
    have p2 := WRat.mul_eqv_mul (WRat.eqv_refl kn) (WRat.eqv_symm (WRat.mul_assoc kv kn kv))
    have p3 := WRat.mul_eqv_mul (WRat.eqv_refl kn)
                 (WRat.mul_eqv_mul (WRat.mul_comm kv kn) (WRat.eqv_refl kv))
    have p4 := WRat.mul_eqv_mul (WRat.eqv_refl kn) (WRat.mul_assoc kn kv kv)
    exact WRat.eqv_trans p1 (WRat.eqv_trans p2 (WRat.eqv_trans p3 (WRat.eqv_trans p4
      (WRat.eqv_symm (WRat.mul_assoc kn kn (kv * kv))))))
  have hlhs : WRat.eqv
      (OpticsPBR.Vec3Q.dot (OpticsPBR.Vec3Q.scale kn n) (OpticsPBR.Vec3Q.scale kv v) *
       OpticsPBR.Vec3Q.dot (OpticsPBR.Vec3Q.scale kn n) (OpticsPBR.Vec3Q.scale kv v))
      (scaleFactor * (OpticsPBR.Vec3Q.dot n v * OpticsPBR.Vec3Q.dot n v)) := by
    have q1 := WRat.mul_eqv_mul hdot hdot
    have q2 := WRat.mul_assoc (kn * kv) (OpticsPBR.Vec3Q.dot n v) ((kn * kv) * OpticsPBR.Vec3Q.dot n v)
    have q3 := WRat.mul_eqv_mul (WRat.eqv_refl (kn * kv))
                 (WRat.eqv_symm (WRat.mul_assoc (OpticsPBR.Vec3Q.dot n v) (kn * kv) (OpticsPBR.Vec3Q.dot n v)))
    have q4 := WRat.mul_eqv_mul (WRat.eqv_refl (kn * kv))
                 (WRat.mul_eqv_mul (WRat.mul_comm (OpticsPBR.Vec3Q.dot n v) (kn * kv))
                   (WRat.eqv_refl (OpticsPBR.Vec3Q.dot n v)))
    have q5 := WRat.mul_eqv_mul (WRat.eqv_refl (kn * kv))
                 (WRat.mul_assoc (kn * kv) (OpticsPBR.Vec3Q.dot n v) (OpticsPBR.Vec3Q.dot n v))
    have q6 := WRat.eqv_symm (WRat.mul_assoc (kn * kv) (kn * kv)
                 (OpticsPBR.Vec3Q.dot n v * OpticsPBR.Vec3Q.dot n v))
    exact WRat.eqv_trans q1 (WRat.eqv_trans q2 (WRat.eqv_trans q3 (WRat.eqv_trans q4
      (WRat.eqv_trans q5 (WRat.eqv_trans q6
        (WRat.mul_eqv_mul hknkv (WRat.eqv_refl (OpticsPBR.Vec3Q.dot n v * OpticsPBR.Vec3Q.dot n v))))))))
  have hnormProd : WRat.eqv
      (OpticsPBR.Vec3Q.normSq (OpticsPBR.Vec3Q.scale kn n) *
       OpticsPBR.Vec3Q.normSq (OpticsPBR.Vec3Q.scale kv v))
      (scaleFactor * (OpticsPBR.Vec3Q.normSq n * OpticsPBR.Vec3Q.normSq v)) := by
    have q1 := WRat.mul_eqv_mul (OpticsPBR.Vec3Q.normSq_scale kn n) (OpticsPBR.Vec3Q.normSq_scale kv v)
    have q2 := WRat.mul_assoc (kn * kn) (OpticsPBR.Vec3Q.normSq n) ((kv * kv) * OpticsPBR.Vec3Q.normSq v)
    have q3 := WRat.mul_eqv_mul (WRat.eqv_refl (kn * kn))
                 (WRat.eqv_symm (WRat.mul_assoc (OpticsPBR.Vec3Q.normSq n) (kv * kv) (OpticsPBR.Vec3Q.normSq v)))
    have q4 := WRat.mul_eqv_mul (WRat.eqv_refl (kn * kn))
                 (WRat.mul_eqv_mul (WRat.mul_comm (OpticsPBR.Vec3Q.normSq n) (kv * kv))
                   (WRat.eqv_refl (OpticsPBR.Vec3Q.normSq v)))
    have q5 := WRat.mul_eqv_mul (WRat.eqv_refl (kn * kn))
                 (WRat.mul_assoc (kv * kv) (OpticsPBR.Vec3Q.normSq n) (OpticsPBR.Vec3Q.normSq v))
    exact WRat.eqv_trans q1 (WRat.eqv_trans q2 (WRat.eqv_trans q3 (WRat.eqv_trans q4
      (WRat.eqv_trans q5 (WRat.eqv_symm (WRat.mul_assoc (kn * kn) (kv * kv)
        (OpticsPBR.Vec3Q.normSq n * OpticsPBR.Vec3Q.normSq v)))))))
  have hrhs : WRat.eqv
      ((threshold * threshold) *
        (OpticsPBR.Vec3Q.normSq (OpticsPBR.Vec3Q.scale kn n) *
         OpticsPBR.Vec3Q.normSq (OpticsPBR.Vec3Q.scale kv v)))
      (scaleFactor * ((threshold * threshold) *
        (OpticsPBR.Vec3Q.normSq n * OpticsPBR.Vec3Q.normSq v))) := by
    have p1 := WRat.mul_eqv_mul (WRat.eqv_refl (threshold * threshold)) hnormProd
    have p2 := WRat.eqv_symm (WRat.mul_assoc (threshold * threshold) scaleFactor
                 (OpticsPBR.Vec3Q.normSq n * OpticsPBR.Vec3Q.normSq v))
    have p3 := WRat.mul_eqv_mul (WRat.mul_comm (threshold * threshold) scaleFactor)
                 (WRat.eqv_refl (OpticsPBR.Vec3Q.normSq n * OpticsPBR.Vec3Q.normSq v))
    exact WRat.eqv_trans p1 (WRat.eqv_trans p2 (WRat.eqv_trans p3
      (WRat.mul_assoc scaleFactor (threshold * threshold)
        (OpticsPBR.Vec3Q.normSq n * OpticsPBR.Vec3Q.normSq v))))
  constructor
  · intro h
    exact (wrat_mul_le_mul_iff_of_pos_left hsfPos).mp
      (WRat.le_of_eqv_left (WRat.eqv_symm hlhs) (WRat.le_of_eqv_right h hrhs))
  · intro h
    exact WRat.le_of_eqv_left hlhs
      (WRat.le_of_eqv_right ((wrat_mul_le_mul_iff_of_pos_left hsfPos).mpr h) (WRat.eqv_symm hrhs))

/-- Temporal flicker coherence bound: consecutive frame luminances vary by at most `maxDelta`. -/
def TemporalCoherence (frames : Nat → WRat) (maxDelta : WRat) : Prop :=
  ∀ t : Nat, RealBound (frames (t + 1)) (frames t) maxDelta

/-- Proved multi-frame temporal coherence Lipschitz bound:
    over any `k` frames, luminance drift is bounded by `k * maxDelta`. -/
theorem temporalCoherence_multi_frame (frames : Nat → WRat) (maxDelta : WRat)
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

/-- Positive 3D squash-and-stretch deformation factors `(scaleX, scaleY, scaleZ)` in exact `WRat`. -/
structure SquashStretch where
  scaleX    : WRat
  scaleY    : WRat
  scaleZ    : WRat
  scaleXPos : WRat.lt WRat.zero scaleX
  scaleYPos : WRat.lt WRat.zero scaleY
  scaleZPos : WRat.lt WRat.zero scaleZ

/-- Exact 3D squash-and-stretch volume conservation (`scaleX * scaleY * scaleZ = 1` in `WRat`). -/
def volumeConserved (ss : SquashStretch) : Prop :=
  WRat.eqv ((ss.scaleX * ss.scaleY) * ss.scaleZ) WRat.one

/-- Construct an exact 3D volume-conserving squash-and-stretch transform from any positive
    `scaleX` and `scaleY` by setting `scaleZ = 1 / (scaleX * scaleY)`. -/
def makeSquashStretch3D (sx sy : WRat) (hx : WRat.lt WRat.zero sx)
    (hy : WRat.lt WRat.zero sy) : SquashStretch :=
  have hxyPos : WRat.lt WRat.zero (sx * sy) := wrat_mul_pos hx hy
  { scaleX    := sx
    scaleY    := sy
    scaleZ    := wratInvPos (sx * sy) hxyPos
    scaleXPos := hx
    scaleYPos := hy
    scaleZPos := wratInvPos_pos (sx * sy) hxyPos }

/-- Proved exact 3D squash-and-stretch volume conservation: `(sx * sy) * sz = 1` in `WRat`! -/
theorem squashStretch3D_volume_conserved (sx sy : WRat) (hx : WRat.lt WRat.zero sx)
    (hy : WRat.lt WRat.zero sy) :
    volumeConserved (makeSquashStretch3D sx sy hx hy) :=
  wrat_mul_invPos (sx * sy) (wrat_mul_pos hx hy)

/-- 2D compatibility helper: constructs an exact volume-conserving squash-and-stretch
    transform from any positive `scaleX` with `scaleY = 1 / scaleX` and `scaleZ = 1`. -/
def makeSquashStretch (sx : WRat) (hpos : WRat.lt WRat.zero sx) : SquashStretch :=
  { scaleX    := sx
    scaleY    := wratInvPos sx hpos
    scaleZ    := WRat.one
    scaleXPos := hpos
    scaleYPos := wratInvPos_pos sx hpos
    scaleZPos := by unfold WRat.lt WRat.zero WRat.one; decide }

/-- Proved exact squash-and-stretch volume conservation for the 2D helper (`scaleX * scaleY * 1 = 1`). -/
theorem squashStretch_volume_conserved (sx : WRat) (hpos : WRat.lt WRat.zero sx) :
    volumeConserved (makeSquashStretch sx hpos) :=
  WRat.eqv_trans (WRat.mul_one _) (wrat_mul_invPos sx hpos)

/-- 3D volume conservation is closed under composing two squash-and-stretch deformations. -/
theorem squashStretch_compose_conserved (s1 s2 : SquashStretch)
    (h1 : volumeConserved s1) (h2 : volumeConserved s2) :
    WRat.eqv (((s1.scaleX * s2.scaleX) * (s1.scaleY * s2.scaleY)) * (s1.scaleZ * s2.scaleZ))
      WRat.one := by
  have hswap4 : ∀ a b c d : WRat, WRat.eqv ((a * b) * (c * d)) ((a * c) * (b * d)) := fun a b c d =>
    WRat.eqv_trans (WRat.mul_assoc a b (c * d))
      (WRat.eqv_trans (WRat.mul_eqv_mul (WRat.eqv_refl a) (WRat.eqv_symm (WRat.mul_assoc b c d)))
        (WRat.eqv_trans (WRat.mul_eqv_mul (WRat.eqv_refl a)
                          (WRat.mul_eqv_mul (WRat.mul_comm b c) (WRat.eqv_refl d)))
          (WRat.eqv_trans (WRat.mul_eqv_mul (WRat.eqv_refl a) (WRat.mul_assoc c b d))
            (WRat.eqv_symm (WRat.mul_assoc a c (b * d))))))
  have p1 := WRat.mul_eqv_mul (hswap4 s1.scaleX s2.scaleX s1.scaleY s2.scaleY)
               (WRat.eqv_refl (s1.scaleZ * s2.scaleZ))
  have p2 := hswap4 (s1.scaleX * s1.scaleY) (s2.scaleX * s2.scaleY) s1.scaleZ s2.scaleZ
  have p3 := WRat.eqv_trans (WRat.mul_eqv_mul h1 h2) (WRat.mul_one WRat.one)
  exact WRat.eqv_trans p1 (WRat.eqv_trans p2 p3)

/-- Applying a volume-conserving 3D squash-and-stretch transform preserves exact box volume `(w * h) * d`. -/
theorem squashStretch_volume_preserved (ss : SquashStretch) (hvol : volumeConserved ss)
    (w h d : WRat) :
    WRat.eqv (((ss.scaleX * w) * (ss.scaleY * h)) * (ss.scaleZ * d)) ((w * h) * d) := by
  have hswap4 : ∀ a b c e : WRat, WRat.eqv ((a * b) * (c * e)) ((a * c) * (b * e)) := fun a b c e =>
    WRat.eqv_trans (WRat.mul_assoc a b (c * e))
      (WRat.eqv_trans (WRat.mul_eqv_mul (WRat.eqv_refl a) (WRat.eqv_symm (WRat.mul_assoc b c e)))
        (WRat.eqv_trans (WRat.mul_eqv_mul (WRat.eqv_refl a)
                          (WRat.mul_eqv_mul (WRat.mul_comm b c) (WRat.eqv_refl e)))
          (WRat.eqv_trans (WRat.mul_eqv_mul (WRat.eqv_refl a) (WRat.mul_assoc c b e))
            (WRat.eqv_symm (WRat.mul_assoc a c (b * e))))))
  have p1 := WRat.mul_eqv_mul (hswap4 ss.scaleX w ss.scaleY h) (WRat.eqv_refl (ss.scaleZ * d))
  have p2 := hswap4 (ss.scaleX * ss.scaleY) (w * h) ss.scaleZ d
  have p3 := WRat.eqv_trans (WRat.mul_eqv_mul hvol (WRat.eqv_refl ((w * h) * d)))
               (WRat.one_mul ((w * h) * d))
  exact WRat.eqv_trans p1 (WRat.eqv_trans p2 p3)

/-- 2D area preservation corollary: for any planar transform (`scaleZ ≈ 1`), `w * h` is preserved. -/
theorem squashStretch_area_preserved (ss : SquashStretch) (hvol : volumeConserved ss)
    (hz : WRat.eqv ss.scaleZ WRat.one) (w h : WRat) :
    WRat.eqv ((ss.scaleX * w) * (ss.scaleY * h)) (w * h) := by
  have hxy : WRat.eqv (ss.scaleX * ss.scaleY) WRat.one :=
    WRat.eqv_trans (WRat.eqv_symm (WRat.mul_one _))
      (WRat.eqv_trans (WRat.mul_eqv_mul (WRat.eqv_refl _) (WRat.eqv_symm hz)) hvol)
  have p1 := WRat.mul_assoc ss.scaleX w (ss.scaleY * h)
  have p2 := WRat.mul_eqv_mul (WRat.eqv_refl ss.scaleX) (WRat.eqv_symm (WRat.mul_assoc w ss.scaleY h))
  have p3 := WRat.mul_eqv_mul (WRat.eqv_refl ss.scaleX)
               (WRat.mul_eqv_mul (WRat.mul_comm w ss.scaleY) (WRat.eqv_refl h))
  have p4 := WRat.mul_eqv_mul (WRat.eqv_refl ss.scaleX) (WRat.mul_assoc ss.scaleY w h)
  have p5 := WRat.eqv_symm (WRat.mul_assoc ss.scaleX ss.scaleY (w * h))
  have p6 := WRat.mul_eqv_mul hxy (WRat.eqv_refl (w * h))
  have p7 := WRat.one_mul (w * h)
  exact WRat.eqv_trans p1 (WRat.eqv_trans p2 (WRat.eqv_trans p3
    (WRat.eqv_trans p4 (WRat.eqv_trans p5 (WRat.eqv_trans p6 p7)))))

/-- Hysteresis band quantization matching `specs/v4/vocab_physics.wrela`:
    only switches away from `prevBand` when `lum` crosses the band threshold by more than
    half-deadband `hyst`, preventing single-LSB luminance flicker at band boundaries! -/
def quantizeBandWithHysteresis (prevHigh : Bool) (threshold hyst lum : WRat) : Bool :=
  if prevHigh then
    !(WRat.blt lum (threshold - hyst))
  else
    WRat.blt (threshold + hyst) lum

/-- **Cel-Shading Hysteresis Anti-Flicker Theorem (`cel_hysteresis_no_flicker`):**
    For any luminance inside the hysteresis deadband `[threshold - hyst, threshold + hyst]`,
    `quantizeBandWithHysteresis` strictly preserves `prevHigh` (zero boundary flicker)! -/
theorem cel_hysteresis_no_flicker (prevHigh : Bool) (threshold hyst lum : WRat)
    (hlo : WRat.le (threshold - hyst) lum)
    (hhi : WRat.le lum (threshold + hyst)) :
    quantizeBandWithHysteresis prevHigh threshold hyst lum = prevHigh := by
  unfold quantizeBandWithHysteresis
  cases prevHigh with
  | true =>
    have hnot : WRat.blt lum (threshold - hyst) = false := by
      cases hb : WRat.blt lum (threshold - hyst) with
      | false => rfl
      | true =>
        have hlt := (WRat.blt_iff _ _).mp hb
        unfold WRat.le at hlo; unfold WRat.lt at hlt; omega
    simp [hnot]
  | false =>
    have hnot : WRat.blt (threshold + hyst) lum = false := by
      cases hb : WRat.blt (threshold + hyst) lum with
      | false => rfl
      | true =>
        have hlt := (WRat.blt_iff _ _).mp hb
        unfold WRat.le at hhi; unfold WRat.lt at hlt; omega
    simp [hnot]

end CelStyle

/-! ## 5. `Vocab.Platformer2D`: Coyote Time, Jump Buffer, & Ground Hysteresis (`specs/v4/vocab_physics.wrela`) -/

namespace Platformer2D

/-- Fixed-timestep 2D platformer feel & contact parameters matching `specs/v4/vocab_physics.wrela`. -/
structure PlatformerParams where
  coyoteFrames     : Nat
  jumpBufferFrames : Nat
  coyotePos        : 0 < coyoteFrames
  jumpBufferPos    : 0 < jumpBufferFrames
  groundEnterDist  : WRat  -- enter grounded when sensor distance `≤ groundEnterDist`
  groundExitDist   : WRat  -- leave grounded only when sensor distance `> groundExitDist`
  hysteresisValid  : WRat.lt groundEnterDist groundExitDist
  jumpImpulse      : WRat
  gravity          : WRat
  maxFallSpeed     : WRat

/-- Platformer kinematic & input-feel state. -/
structure PlatformerState where
  posY            : WRat
  velY            : WRat
  grounded        : Bool
  coyoteTimer     : Nat
  jumpBufferTimer : Nat
  jumpedThisStep  : Bool
  deriving Repr

/-- Per-tick platformer sensor & player input. -/
structure PlatformerInput where
  groundDist  : WRat
  jumpPressed : Bool
  deriving Repr

/-- Ground-contact classifier with hysteresis deadband `(groundEnterDist, groundExitDist]`:
    - When already grounded, remains grounded while `groundDist ≤ groundExitDist`.
    - When airborne, becomes grounded only when `groundDist ≤ groundEnterDist`. -/
def updateGroundedHysteresis (params : PlatformerParams) (wasGrounded : Bool)
    (groundDist : WRat) : Bool :=
  if wasGrounded then
    WRat.ble groundDist params.groundExitDist
  else
    WRat.ble groundDist params.groundEnterDist

/-- **Ground Hysteresis Chatter-Immunity Theorem (`ground_hysteresis_no_chatter`):**
    For any sensor distance inside the hysteresis deadband `(groundEnterDist, groundExitDist]`,
    `updateGroundedHysteresis` strictly preserves `wasGrounded` (zero contact chatter)! -/
theorem ground_hysteresis_no_chatter (params : PlatformerParams) (wasGrounded : Bool)
    (dist : WRat)
    (hgt : WRat.lt params.groundEnterDist dist)
    (hle : WRat.le dist params.groundExitDist) :
    updateGroundedHysteresis params wasGrounded dist = wasGrounded := by
  unfold updateGroundedHysteresis
  cases wasGrounded with
  | true =>
    exact (WRat.ble_iff dist params.groundExitDist).mpr hle
  | false =>
    cases hb : WRat.ble dist params.groundEnterDist with
    | false => rfl
    | true =>
      have hle' := (WRat.ble_iff dist params.groundEnterDist).mp hb
      unfold WRat.lt at hgt; unfold WRat.le at hle'; omega

/-- Single exact-rational 2D platformer physics & feel step implementing coyote time,
    jump buffering, and ground-contact hysteresis:
    1. Updates `grounded` via hysteresis (`updateGroundedHysteresis`).
    2. Refreshes `coyoteTimer := params.coyoteFrames` when grounded, else decrements by 1.
    3. Refreshes `jumpBufferTimer := params.jumpBufferFrames` when `jumpPressed`, else decrements by 1.
    4. Fires a jump iff BOTH `0 < nextCoyote` AND `0 < nextBuffer`, consuming both timers to `0`
       and applying `velY := params.jumpImpulse` (preventing double-jump exploits!).
    5. Otherwise integrates velocity clamped to `maxFallSpeed` (or `0` when grounded). -/
def platformerStep (params : PlatformerParams) (st : PlatformerState)
    (inp : PlatformerInput) : PlatformerState :=
  let nowGrounded := updateGroundedHysteresis params st.grounded inp.groundDist
  let nextCoyote  := if nowGrounded then params.coyoteFrames else st.coyoteTimer - 1
  let nextBuffer  := if inp.jumpPressed then params.jumpBufferFrames else st.jumpBufferTimer - 1
  if 0 < nextCoyote && 0 < nextBuffer then
    { posY            := st.posY + params.jumpImpulse
      velY            := params.jumpImpulse
      grounded        := false
      coyoteTimer     := 0
      jumpBufferTimer := 0
      jumpedThisStep  := true }
  else
    let nextVel :=
      if nowGrounded then WRat.zero
      else WRat.max (st.velY - params.gravity) (-params.maxFallSpeed)
    { posY            := st.posY + nextVel
      velY            := nextVel
      grounded        := nowGrounded
      coyoteTimer     := nextCoyote
      jumpBufferTimer := nextBuffer
      jumpedThisStep  := false }

/-- **Coyote-Time Jump Theorem (`coyote_jump_succeeds`):**
    Starting from a grounded state with `coyoteFrames ≥ 2`, stepping off a ledge for 1 airborne
    frame (`groundDist > groundExitDist`) and pressing jump on that frame STILL fires a valid jump! -/
theorem coyote_jump_succeeds (params : PlatformerParams) (st : PlatformerState)
    (airDist : WRat)
    (hcoyote : 2 ≤ params.coyoteFrames)
    (hcoySt : st.coyoteTimer = params.coyoteFrames)
    (hair : WRat.lt params.groundExitDist airDist) :
    let st' := platformerStep params st { groundDist := airDist, jumpPressed := true }
    st'.jumpedThisStep = true ∧
    st'.velY = params.jumpImpulse ∧
    st'.coyoteTimer = 0 ∧
    st'.jumpBufferTimer = 0 := by
  have hgtExit : WRat.ble airDist params.groundExitDist = false := by
    cases hb : WRat.ble airDist params.groundExitDist with
    | false => rfl
    | true =>
      have hle := (WRat.ble_iff _ _).mp hb
      unfold WRat.lt at hair; unfold WRat.le at hle; omega
  have hgtEnter : WRat.ble airDist params.groundEnterDist = false := by
    cases hb : WRat.ble airDist params.groundEnterDist with
    | false => rfl
    | true =>
      have hle := (WRat.ble_iff _ _).mp hb
      have htr := wrat_lt_of_le_of_lt (wrat_le_of_lt params.hysteresisValid) hair
      unfold WRat.lt at htr; unfold WRat.le at hle; omega
  have hng : updateGroundedHysteresis params st.grounded airDist = false := by
    unfold updateGroundedHysteresis
    cases st.grounded <;> simp [hgtExit, hgtEnter]
  have hcond : (0 < st.coyoteTimer - 1 && 0 < params.jumpBufferFrames) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    have hjb := params.jumpBufferPos
    omega
  simp [platformerStep, hng, hcond]

/-- **Expired Coyote-Time Rejection Theorem (`coyote_expired_no_midair_jump`):**
    Once `coyoteTimer = 0` while airborne (`groundDist > groundExitDist`), pressing jump CANNOT
    fire a midair jump! -/
theorem coyote_expired_no_midair_jump (params : PlatformerParams) (st : PlatformerState)
    (airDist : WRat)
    (hzero : st.coyoteTimer = 0)
    (hair : WRat.lt params.groundExitDist airDist) :
    (platformerStep params st { groundDist := airDist, jumpPressed := true }).jumpedThisStep = false := by
  have hgtExit : WRat.ble airDist params.groundExitDist = false := by
    cases hb : WRat.ble airDist params.groundExitDist with
    | false => rfl
    | true =>
      have hle := (WRat.ble_iff _ _).mp hb
      unfold WRat.lt at hair; unfold WRat.le at hle; omega
  have hgtEnter : WRat.ble airDist params.groundEnterDist = false := by
    cases hb : WRat.ble airDist params.groundEnterDist with
    | false => rfl
    | true =>
      have hle := (WRat.ble_iff _ _).mp hb
      have htr := wrat_lt_of_le_of_lt (wrat_le_of_lt params.hysteresisValid) hair
      unfold WRat.lt at htr; unfold WRat.le at hle; omega
  have hng : updateGroundedHysteresis params st.grounded airDist = false := by
    unfold updateGroundedHysteresis
    cases st.grounded <;> simp [hgtExit, hgtEnter]
  simp [platformerStep, hng, hzero]

/-- **Jump-Buffer Landing Theorem (`jump_buffer_fires_on_landing`):**
    If the player pressed jump while airborne (`coyoteTimer = 0`, `jumpBufferFrames ≥ 2`),
    landing on the very next frame (`groundDist ≤ groundEnterDist`, `jumpPressed = false`)
    IMMEDIATELY triggers the buffered jump! -/
theorem jump_buffer_fires_on_landing (params : PlatformerParams) (st : PlatformerState)
    (airDist landDist : WRat)
    (hbuf : 2 ≤ params.jumpBufferFrames)
    (hzeroCoy : st.coyoteTimer = 0)
    (hair : WRat.lt params.groundExitDist airDist)
    (hland : WRat.le landDist params.groundEnterDist) :
    let st1 := platformerStep params st { groundDist := airDist, jumpPressed := true }
    let st2 := platformerStep params st1 { groundDist := landDist, jumpPressed := false }
    st1.jumpedThisStep = false ∧
    st1.jumpBufferTimer = params.jumpBufferFrames ∧
    st2.jumpedThisStep = true ∧
    st2.velY = params.jumpImpulse ∧
    st2.coyoteTimer = 0 ∧
    st2.jumpBufferTimer = 0 := by
  have hgtExit : WRat.ble airDist params.groundExitDist = false := by
    cases hb : WRat.ble airDist params.groundExitDist with
    | false => rfl
    | true =>
      have hle := (WRat.ble_iff _ _).mp hb
      unfold WRat.lt at hair; unfold WRat.le at hle; omega
  have hgtEnter : WRat.ble airDist params.groundEnterDist = false := by
    cases hb : WRat.ble airDist params.groundEnterDist with
    | false => rfl
    | true =>
      have hle := (WRat.ble_iff _ _).mp hb
      have htr := wrat_lt_of_le_of_lt (wrat_le_of_lt params.hysteresisValid) hair
      unfold WRat.lt at htr; unfold WRat.le at hle; omega
  have hng1 : updateGroundedHysteresis params st.grounded airDist = false := by
    unfold updateGroundedHysteresis
    cases st.grounded <;> simp [hgtExit, hgtEnter]
  have hlandBle : WRat.ble landDist params.groundEnterDist = true :=
    (WRat.ble_iff landDist params.groundEnterDist).mpr hland
  have hcond2 : (0 < params.coyoteFrames && 0 < params.jumpBufferFrames - 1) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨params.coyotePos, by omega⟩
  have hst1 : platformerStep params st { groundDist := airDist, jumpPressed := true } =
      { posY            := st.posY + WRat.max (st.velY - params.gravity) (-params.maxFallSpeed)
        velY            := WRat.max (st.velY - params.gravity) (-params.maxFallSpeed)
        grounded        := false
        coyoteTimer     := 0
        jumpBufferTimer := params.jumpBufferFrames
        jumpedThisStep  := false } := by
    unfold platformerStep
    dsimp only
    rw [hng1, hzeroCoy]
    simp
  dsimp only
  rw [hst1]
  have hst2 : platformerStep params
      { posY            := st.posY + WRat.max (st.velY - params.gravity) (-params.maxFallSpeed)
        velY            := WRat.max (st.velY - params.gravity) (-params.maxFallSpeed)
        grounded        := false
        coyoteTimer     := 0
        jumpBufferTimer := params.jumpBufferFrames
        jumpedThisStep  := false }
      { groundDist := landDist, jumpPressed := false } =
      { posY            := (st.posY + WRat.max (st.velY - params.gravity) (-params.maxFallSpeed)) + params.jumpImpulse
        velY            := params.jumpImpulse
        grounded        := false
        coyoteTimer     := 0
        jumpBufferTimer := 0
        jumpedThisStep  := true } := by
    unfold platformerStep
    simp only [updateGroundedHysteresis, Bool.false_eq_true, ↓reduceIte, hlandBle, hcond2]
  rw [hst2]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Double-Jump Prevention Theorem (`jump_consumes_both_timers`):**
    Whenever `platformerStep` fires a jump (`jumpedThisStep = true`), BOTH `coyoteTimer` and
    `jumpBufferTimer` are atomically zeroed and `grounded = false`! -/
theorem jump_consumes_both_timers (params : PlatformerParams) (st : PlatformerState)
    (inp : PlatformerInput)
    (hj : (platformerStep params st inp).jumpedThisStep = true) :
    (platformerStep params st inp).coyoteTimer = 0 ∧
    (platformerStep params st inp).jumpBufferTimer = 0 ∧
    (platformerStep params st inp).grounded = false := by
  unfold platformerStep at hj ⊢
  dsimp only at hj ⊢
  by_cases hcond :
      (0 < (if updateGroundedHysteresis params st.grounded inp.groundDist then params.coyoteFrames else st.coyoteTimer - 1) &&
       0 < (if inp.jumpPressed then params.jumpBufferFrames else st.jumpBufferTimer - 1)) = true
  · simp [hcond]
  · simp [hcond] at hj

end Platformer2D

end WrelaTargets.Domains.Physics
