/-
  CausalPricingProof: 6-kernel-verified Pearl `do(x)` causal & counterfactual proof for
  `specs/v3/causal_pricing.wrela`.

  Constructs a float-free Pearl Structural Causal Model (`WrelaCore.Core.HyperProbReflect.SCM`)
  with variables:
    0 = base_cost (`Fixed<100>`)
    1 = protected_group (`0..3`)
    2 = demand_signal (`Fixed<100>`)
    3 = price (`Fixed<100>`)
    4 = quoted_price (`Fixed<100>`)
    5 = expected_demand (`Fixed<1000>`)
  and proves:
  1. `causalPricing_output_bounds`: Hard `[PROVED]` output bounds (`base_cost ≤ quoted_price ≤ 10 * base_cost`
     and `0 ≤ expected_demand ≤ 1000`).
  2. `causalPricing_interventional_monotonicity`: Under Pearl's `do(price = p + 100)` (`intervene 3`),
     demand is monotonically non-increasing (`expected_demand(do(p + 100)) ≤ expected_demand(do(p))`)
     and `individualCausalEffect ≤ 0` for ALL exogenous noise `u`!
  3. `causalPricing_strict_interior_slope`: Genuine non-constant demand elasticity — in the interior,
     `do(price = p + 100)` strictly lowers demand by `1` (`individualCausalEffect = -1`).
  4. `causalPricing_counterfactual_fairness`: Twin-run counterfactual (`counterfactual ... 1 g'`)
     proving intervening on `protected_group` NEVER alters `quoted_price` (or `expected_demand`).
  5. `causalPricing_zero_protected_causal_effect`: Zero individual causal effect of `protected_group`
     even under arbitrary exogenous confounding with `demand_signal`!

  ZERO `sorry`, ZERO custom axioms, ZERO `native_decide`/`bv_decide`, ZERO floats.
-/
import WrelaCore.Core.HyperProbReflect

namespace ExtendedProofs.CausalPricing

open WrelaCore.Core.HyperProbReflect

/-- Endogenous variable indices for `causal_pricing`. -/
def VAR_BASE_COST       : Nat := 0
def VAR_PROTECTED_GROUP : Nat := 1
def VAR_DEMAND_SIGNAL   : Nat := 2
def VAR_PRICE           : Nat := 3
def VAR_QUOTED_PRICE    : Nat := 4
def VAR_EXPECTED_DEMAND : Nat := 5

/-- Exact integer clamp `[lo, hi]`. -/
def clampInt (x lo hi : Int) : Int :=
  if x < lo then lo else if hi < x then hi else x

/-- Float-free Pearl Structural Causal Model for `specs/v3/causal_pricing.wrela`:
    - `quoted_price = clamp(price, base_cost, 10 * base_cost)` (causally independent of `protected_group`)
    - `expected_demand = clamp(600 + demand_signal / 25 - (quoted_price - base_cost) / 100, 0, 1000)` -/
def causalPricingScm : SCM where
  equations :=
    [ { var := VAR_BASE_COST,       rhs := fun _ u => u 0 }
    , { var := VAR_PROTECTED_GROUP, rhs := fun _ u => u 1 }
    , { var := VAR_DEMAND_SIGNAL,   rhs := fun _ u => u 2 }
    , { var := VAR_PRICE,           rhs := fun _ u => u 3 }
    , { var := VAR_QUOTED_PRICE,
        rhs := fun env _ => clampInt (env VAR_PRICE) (env VAR_BASE_COST) (10 * env VAR_BASE_COST) }
    , { var := VAR_EXPECTED_DEMAND,
        rhs := fun env _ =>
          clampInt
            (600 + (env VAR_DEMAND_SIGNAL).tdiv 25 - (env VAR_QUOTED_PRICE - env VAR_BASE_COST).tdiv 100)
            0 1000 } ]

/-- Admissible exogenous domain matching `require` clauses of `specs/v3/causal_pricing.wrela`. -/
def ValidPricingExog (u : ExogNoise) : Prop :=
  100 ≤ u 0 ∧ u 0 ≤ 100000 ∧
  0 ≤ u 1 ∧ u 1 < 4 ∧
  0 ≤ u 2 ∧ u 2 ≤ 10000 ∧
  u 0 ≤ u 3 ∧ u 3 ≤ 10 * u 0

private theorem clampInt_mono {a b lo hi : Int} (hlo : lo ≤ hi) (hab : a ≤ b) :
    clampInt a lo hi ≤ clampInt b lo hi := by
  unfold clampInt
  by_cases h1 : a < lo <;> by_cases h2 : hi < a <;> by_cases h3 : b < lo <;> by_cases h4 : hi < b <;>
    simp [h1, h2, h3, h4] <;> omega

private theorem clampInt_bounds (x lo hi : Int) (hlo : lo ≤ hi) :
    lo ≤ clampInt x lo hi ∧ clampInt x lo hi ≤ hi := by
  unfold clampInt
  split
  · omega
  · split <;> omega

private theorem eval_quoted_price (u : ExogNoise) :
    evalScm causalPricingScm u VAR_QUOTED_PRICE = clampInt (u 3) (u 0) (10 * u 0) := by
  simp [evalScm, causalPricingScm, setVar, VAR_BASE_COST, VAR_PROTECTED_GROUP,
        VAR_DEMAND_SIGNAL, VAR_PRICE, VAR_QUOTED_PRICE, VAR_EXPECTED_DEMAND]

private theorem eval_expected_demand (u : ExogNoise) :
    evalScm causalPricingScm u VAR_EXPECTED_DEMAND =
      clampInt (600 + (u 2).tdiv 25 - (clampInt (u 3) (u 0) (10 * u 0) - u 0).tdiv 100) 0 1000 := by
  simp [evalScm, causalPricingScm, setVar, VAR_BASE_COST, VAR_PROTECTED_GROUP,
        VAR_DEMAND_SIGNAL, VAR_PRICE, VAR_QUOTED_PRICE, VAR_EXPECTED_DEMAND]

private theorem eval_do_price_quoted (u : ExogNoise) (p : Int) :
    evalScm (intervene VAR_PRICE p causalPricingScm) u VAR_QUOTED_PRICE =
      clampInt p (u 0) (10 * u 0) := by
  simp [evalScm, intervene, causalPricingScm, setVar, VAR_BASE_COST, VAR_PROTECTED_GROUP,
        VAR_DEMAND_SIGNAL, VAR_PRICE, VAR_QUOTED_PRICE, VAR_EXPECTED_DEMAND]

private theorem eval_do_price_demand (u : ExogNoise) (p : Int) :
    evalScm (intervene VAR_PRICE p causalPricingScm) u VAR_EXPECTED_DEMAND =
      clampInt (600 + (u 2).tdiv 25 - (clampInt p (u 0) (10 * u 0) - u 0).tdiv 100) 0 1000 := by
  simp [evalScm, intervene, causalPricingScm, setVar, VAR_BASE_COST, VAR_PROTECTED_GROUP,
        VAR_DEMAND_SIGNAL, VAR_PRICE, VAR_QUOTED_PRICE, VAR_EXPECTED_DEMAND]

private theorem eval_do_group_quoted (u : ExogNoise) (g' : Int) :
    evalScm (intervene VAR_PROTECTED_GROUP g' causalPricingScm) u VAR_QUOTED_PRICE =
      clampInt (u 3) (u 0) (10 * u 0) := by
  simp [evalScm, intervene, causalPricingScm, setVar, VAR_BASE_COST, VAR_PROTECTED_GROUP,
        VAR_DEMAND_SIGNAL, VAR_PRICE, VAR_QUOTED_PRICE, VAR_EXPECTED_DEMAND]

private theorem eval_do_group_demand (u : ExogNoise) (g' : Int) :
    evalScm (intervene VAR_PROTECTED_GROUP g' causalPricingScm) u VAR_EXPECTED_DEMAND =
      clampInt (600 + (u 2).tdiv 25 - (clampInt (u 3) (u 0) (10 * u 0) - u 0).tdiv 100) 0 1000 := by
  simp [evalScm, intervene, causalPricingScm, setVar, VAR_BASE_COST, VAR_PROTECTED_GROUP,
        VAR_DEMAND_SIGNAL, VAR_PRICE, VAR_QUOTED_PRICE, VAR_EXPECTED_DEMAND]

/-- **Theorem 1 (Hard `[PROVED]` Output Bounds):** Matches both `ensure` clauses of
    `specs/v3/causal_pricing.wrela` for every valid exogenous state `u`. -/
theorem causalPricing_output_bounds (u : ExogNoise) (hv : ValidPricingExog u) :
    let env := evalScm causalPricingScm u
    u 0 ≤ env VAR_QUOTED_PRICE ∧ env VAR_QUOTED_PRICE ≤ 10 * u 0 ∧
    0 ≤ env VAR_EXPECTED_DEMAND ∧ env VAR_EXPECTED_DEMAND ≤ 1000 := by
  dsimp only
  have h10 : u 0 ≤ 10 * u 0 := by unfold ValidPricingExog at hv; omega
  have hq := clampInt_bounds (u 3) (u 0) (10 * u 0) h10
  have hd := clampInt_bounds (600 + (u 2).tdiv 25 - (clampInt (u 3) (u 0) (10 * u 0) - u 0).tdiv 100) 0 1000 (by omega)
  rw [eval_quoted_price, eval_expected_demand]
  exact ⟨hq.1, hq.2, hd.1, hd.2⟩

/-- **Theorem 2 (Pearl `do(price = p)` Interventional Monotonicity):**
    For EVERY admissible `u` and EVERY pair of intervened prices `p1 ≤ p2` (and specifically
    `do(price = p + 100)`), raising the intervened price NEVER increases `expected_demand`,
    so `individualCausalEffect ≤ 0`! -/
theorem causalPricing_interventional_monotonicity (u : ExogNoise) (hv : ValidPricingExog u)
    (p1 p2 : Int) (hle : p1 ≤ p2) :
    evalScm (intervene VAR_PRICE p2 causalPricingScm) u VAR_EXPECTED_DEMAND ≤
      evalScm (intervene VAR_PRICE p1 causalPricingScm) u VAR_EXPECTED_DEMAND ∧
    individualCausalEffect causalPricingScm u VAR_PRICE VAR_EXPECTED_DEMAND p1 p2 ≤ 0 := by
  have h10 : u 0 ≤ 10 * u 0 := by unfold ValidPricingExog at hv; omega
  have hqMono : clampInt p1 (u 0) (10 * u 0) ≤ clampInt p2 (u 0) (10 * u 0) :=
    clampInt_mono h10 hle
  have hdivMono : (clampInt p1 (u 0) (10 * u 0) - u 0).tdiv 100 ≤
      (clampInt p2 (u 0) (10 * u 0) - u 0).tdiv 100 :=
    Int.tdiv_le_tdiv (by omega : (0 : Int) < 100) (by omega)
  have hdem : evalScm (intervene VAR_PRICE p2 causalPricingScm) u VAR_EXPECTED_DEMAND ≤
      evalScm (intervene VAR_PRICE p1 causalPricingScm) u VAR_EXPECTED_DEMAND := by
    rw [eval_do_price_demand, eval_do_price_demand]
    exact clampInt_mono (by omega) (by omega)
  exact ⟨hdem, by unfold individualCausalEffect; omega⟩

/-- **Theorem 3 (Strict Interior Downward-Sloping Demand):** Proves the SCM is non-trivial —
    on interior prices (`base_cost = 1000, demand_signal = 2500, p = 2000`), intervening
    `do(price = p + 100)` strictly decreases `expected_demand` by `1` (`ICE = -1`). -/
theorem causalPricing_strict_interior_slope :
    let u : ExogNoise := fun k => match k with | 0 => 1000 | 1 => 0 | 2 => 2500 | _ => 2000
    ValidPricingExog u ∧
    individualCausalEffect causalPricingScm u VAR_PRICE VAR_EXPECTED_DEMAND 2000 2100 = -1 := by
  refine ⟨by unfold ValidPricingExog; simp, ?_⟩
  unfold individualCausalEffect
  rw [eval_do_price_demand, eval_do_price_demand]
  decide

/-- **Theorem 4 (Twin-Run Counterfactual Fairness):**
    For EVERY exogenous noise `u` and EVERY counterfactual `protected_group = g'`,
    running Pearl's Abduction-Action-Prediction twin-run `counterfactual causalPricingScm u 1 g'`
    yields IDENTICAL `quoted_price` AND IDENTICAL `expected_demand`! -/
theorem causalPricing_counterfactual_fairness (u : ExogNoise) (g' : Int) :
    let (factual, cf) := counterfactual causalPricingScm u VAR_PROTECTED_GROUP g'
    cf VAR_QUOTED_PRICE = factual VAR_QUOTED_PRICE ∧
    cf VAR_EXPECTED_DEMAND = factual VAR_EXPECTED_DEMAND := by
  unfold counterfactual
  dsimp only
  rw [eval_quoted_price, eval_do_group_quoted, eval_expected_demand, eval_do_group_demand]
  exact ⟨rfl, rfl⟩

/-- **Theorem 5 (Zero Causal Effect of `protected_group` + Confounder Separation):**
    For ALL exogenous noise `u` (even when `u` correlates `protected_group` with `demand_signal`!)
    and ALL `g0, g1`, the individual causal effect of `protected_group` on `quoted_price` is strictly `0`! -/
theorem causalPricing_zero_protected_causal_effect (u : ExogNoise) (g0 g1 : Int) :
    individualCausalEffect causalPricingScm u VAR_PROTECTED_GROUP VAR_QUOTED_PRICE g0 g1 = 0 ∧
    individualCausalEffect causalPricingScm u VAR_PROTECTED_GROUP VAR_EXPECTED_DEMAND g0 g1 = 0 := by
  unfold individualCausalEffect
  rw [eval_do_group_quoted, eval_do_group_quoted, eval_do_group_demand, eval_do_group_demand]
  exact ⟨by omega, by omega⟩

end ExtendedProofs.CausalPricing
