/-
  WrelaTargets.Domains.SwitchUtility: Scoped Finite Switch-Utility Theory (AU-L2).

  Optional research work package (`AU-L2` / Design Contract H: "Two kinds of
  improvement evidence — Proved switch"). Strictly isolated in Tier 0B
  (`WrelaTargets.Domains`):
  - ZERO Foundation / release dependencies (`WrelaCore` and `F0..F5`/`R1..R4` NEVER
    import this module).
  - ZERO transitive imports of `WrelaCore.Isa.Rv64` (imports ONLY target-neutral
    `WrelaCore.Refinement.Basic`).
  - Pure total Lean 4 soundness discipline: strictly `{propext, Quot.sound, Classical.choice}`,
    zero `sorry`, custom axioms, `native_decide`, `bv_decide`, `unsafe`, `partial`,
    `implemented_by`, or floating-point operations.

  Structure:
  - Part A (Explicitly distinct from a general switch theorem):
    1. `local_dominance_compiler_pass` + AU-R1 `RefinementJudgment` bridge
       (`local_dominance_from_refinement`) + concrete algebraic peephole witness.
    2. `payback_with_transition_cost` + exact break-even horizon characterization.
    Both carry `ModelScope` with `isGeneralSwitchTheorem = false`.
  - Part B (Gödel-machine-inspired finite-horizon continuation comparison):
    Freezes a bounded search language (`SearchProgramSpec`, `ToolId`), finite
    multi-class task distribution (`TaskClassSpec`), exact integer/rational utility
    (`Int`/`Nat` on exact common denominator `scaleDen m h = taskWeightSum m * D^h`),
    observation budget, discovery stages, search/verification/transition/running costs,
    and remaining horizon `h` WITHOUT horizon reset.
    Models BOTH `utilitySwitchNow` and full `utilityContinueIncumbent` (including
    future discoveries and future switches, NEVER an idle baseline), proves
    `ProvedSwitchTheorem` (`checkSwitchPrecondition_sound`), completeness, exact
    rational correspondence, expired-horizon refusal, tie-retains-incumbent,
    continuation dominance over idle baseline, and certificate verification.
  - Part C (Frozen canonical finite state space & mandatory witnesses/counterexamples):
    1,344-triple (`48 states × 7 horizons × 4 candidates`) frozen canonical MDP with
    machine-checked Lean theorems for:
    (1) switching wins,
    (2) late switching loses,
    (3) exact tie retains incumbent,
    (4) counterexample to greedy switching (and proof that positive static payback
        does NOT imply a proved switch),
    (5) expired-horizon (`h = 0`) refusal,
    (6) negative rejections for omitted verification cost, altered reward function,
        dishonest idle baseline forced to stop searching, and horizon-reset cheat.
-/
import WrelaCore.Refinement.Basic

namespace WrelaTargets.Domains.SwitchUtility

open WrelaCore.Refinement

/-! ============================================================================
    1. Model Scope Labeling & Exact Rational Utility Comparisons (Zero Floats)
    ============================================================================ -/

/-- Explicit classification separating local dominance and static payback from a
    full finite-horizon continuation switch theorem (Design Contract H / AU-L2). -/
inductive SwitchClaimKind where
  | localDominance
  | staticPayback
  | provedFiniteHorizonSwitch
  deriving DecidableEq, Repr

/-- Machine-checkable model scope attached to every AU-L2 theorem and certificate.
    Every proof about a model is explicitly labeled with that model and its claim class. -/
structure ModelScope where
  modelId                : String
  claimKind              : SwitchClaimKind
  costUnit               : CostUnit
  maxHorizon             : Nat
  isGeneralSwitchTheorem : Bool
  scopeNote              : String
  deriving DecidableEq, Repr

/-- Exact float-free strict rational comparison `n1 / d1 > n2 / d2` (matching
    `ProvedSwitchEvidence::strictly_beats_incumbent_continuation` in `wrela-policy`). -/
def exactRatGt (n1 : Int) (d1 : Nat) (n2 : Int) (d2 : Nat) : Prop :=
  d1 > 0 ∧ d2 > 0 ∧ n1 * (d2 : Int) > n2 * (d1 : Int)

/-- Executable float-free strict rational comparison. -/
def exactRatGtB (n1 : Int) (d1 : Nat) (n2 : Int) (d2 : Nat) : Bool :=
  decide (d1 > 0) && decide (d2 > 0) && decide (n1 * (d2 : Int) > n2 * (d1 : Int))

theorem exactRatGtB_iff (n1 : Int) (d1 : Nat) (n2 : Int) (d2 : Nat) :
    exactRatGtB n1 d1 n2 d2 = true ↔ exactRatGt n1 d1 n2 d2 := by
  simp [exactRatGtB, exactRatGt, and_assoc]

theorem exactRatGt_same_den {n1 n2 : Int} {d : Nat} (hd : d > 0) :
    exactRatGt n1 d n2 d ↔ n1 > n2 := by
  unfold exactRatGt
  have hdInt : (0 : Int) < (d : Int) := Int.ofNat_lt.mpr hd
  constructor
  · intro ⟨_, _, hmul⟩
    exact Int.lt_of_mul_lt_mul_right hmul (Int.le_of_lt hdInt)
  · intro hgt
    exact ⟨hd, hd, Int.mul_lt_mul_of_pos_right hgt hdInt⟩

theorem exactRatGt_not_of_eq {n : Int} {d : Nat} : ¬ exactRatGt n d n d := by
  intro ⟨_, _, h⟩
  exact Int.lt_irrefl _ h

/-! ============================================================================
    2. Part A (1): Local Dominance for an Equivalent Compiler Pass / Checker
       (Explicitly labeled as LOCAL DOMINANCE — NOT a general switch theorem!)
    ============================================================================ -/

/-- Scope tag for Part A local dominance claims (`isGeneralSwitchTheorem = false`). -/
def localDominanceScope (u : CostUnit) : ModelScope where
  modelId                := "wrela.au.l2.local_dominance.v1"
  claimKind              := .localDominance
  costUnit               := u
  maxHorizon             := 0
  isGeneralSwitchTheorem := false
  scopeNote              := "Local per-invocation dominance only; omits transition cost and continuation search (NOT a general switch theorem)."

/-- A bounded total compiler pass or checker with nominal cost unit `u`, legal
    input domain `dom`, non-vacuity witness, and exact lower/upper cost bounds. -/
structure BoundedTool (u : CostUnit) (In Out : Type) where
  dom         : In → Prop
  nonemptyDom : ∃ x, dom x
  exec        : In → Out
  cost        : In → Nat
  costLower   : Nat
  costUpper   : Nat
  cost_bounds : ∀ x, dom x → costLower ≤ cost x ∧ cost x ≤ costUpper

/-- Exact cumulative cost of running `tool` across a workload list `xs`. -/
def totalWorkloadCost {u : CostUnit} {In Out : Type}
    (tool : BoundedTool u In Out) : List In → Nat
  | [] => 0
  | x :: rest => tool.cost x + totalWorkloadCost tool rest

/-- Certificate witnessing local dominance of `cand` over `inc` on equivalent domain. -/
structure LocalDominanceCert (u : CostUnit) (In Out : Type)
    (inc cand : BoundedTool u In Out) where
  scope          : ModelScope
  scope_local    : scope = localDominanceScope u
  dom_same       : ∀ x, inc.dom x ↔ cand.dom x
  semantic_equiv : ∀ x, inc.dom x → cand.exec x = inc.exec x
  strict_bound   : cand.costUpper < inc.costLower

/-- Part A Theorem 1 (`local_dominance_compiler_pass`):
    For an equivalent compiler pass or checker with a strictly lower exact cost bound
    (`cand.costUpper < inc.costLower`), `cand` produces identical outputs on every
    legal workload and incurs strictly lower exact total cost on every non-empty
    legal workload. Explicitly labeled `.localDominance` (`isGeneralSwitchTheorem = false`). -/
theorem local_dominance_compiler_pass {u : CostUnit} {In Out : Type}
    {inc cand : BoundedTool u In Out}
    (hdom : LocalDominanceCert u In Out inc cand) :
    hdom.scope.claimKind = .localDominance ∧
    hdom.scope.isGeneralSwitchTheorem = false ∧
    (∀ xs : List In, (∀ x ∈ xs, inc.dom x) →
      xs.map cand.exec = xs.map inc.exec) ∧
    (∀ xs : List In, xs ≠ [] → (∀ x ∈ xs, inc.dom x) →
      totalWorkloadCost cand xs < totalWorkloadCost inc xs) := by
  refine ⟨by rw [hdom.scope_local]; rfl, by rw [hdom.scope_local]; rfl, ?_, ?_⟩
  · intro xs hall
    induction xs with
    | nil => rfl
    | cons x rest ih =>
      simp only [List.map_cons]
      have hx : inc.dom x := hall x (List.mem_cons_self ..)
      have hrest : ∀ y ∈ rest, inc.dom y := fun y hy => hall y (List.mem_cons_of_mem _ hy)
      rw [hdom.semantic_equiv x hx, ih hrest]
  · intro xs hne hall
    induction xs with
    | nil => exact False.elim (hne rfl)
    | cons x rest ih =>
      simp only [totalWorkloadCost]
      have hx : inc.dom x := hall x (List.mem_cons_self ..)
      have hcx : cand.cost x ≤ cand.costUpper := (cand.cost_bounds x ((hdom.dom_same x).mp hx)).2
      have hix : inc.costLower ≤ inc.cost x := (inc.cost_bounds x hx).1
      have hstrict : cand.cost x < inc.cost x :=
        Nat.lt_of_le_of_lt hcx (Nat.lt_of_lt_of_le hdom.strict_bound hix)
      cases rest with
      | nil =>
        simp only [totalWorkloadCost, Nat.add_zero]
        exact hstrict
      | cons y ys =>
        have hrest : ∀ z ∈ y :: ys, inc.dom z := fun z hz => hall z (List.mem_cons_of_mem _ hz)
        have hltRest := ih (by intro h; cases h) hrest
        exact Nat.add_lt_add hstrict hltRest

/-- AU-R1 bridge theorem (`local_dominance_from_refinement`):
    If two concrete layers `inc` and `cand` both refine the same abstract `spec`
    via AU-R1 `RefinementJudgment` with compatible `CostAlgebra.nat u` and `cand`'s
    proved cost bound (`spec.costOf sa i + bCand.overhead`) is strictly below `inc`'s
    actual cost at every related legal state/input, then `cand` locally dominates `inc`
    on step cost without adding any Tier 0A or RV64 dependency. -/
theorem local_dominance_from_refinement
    {u : CostUnit} {Sc1 Sc2 Sa I O E Eff F D1 D2 Ack Out Env : Type}
    {profile : ContractProfile}
    (hCostReq : profile.hasCostBound = true)
    {R1 : Sc1 → Sa → Prop} {R2 : Sc2 → Sa → Prop}
    {π : ObsMap O E Eff O E Eff}
    {A : EnvAssumption Env Eff I}
    {inc : LayerSystem u Nat Sc1 I O E Eff F D1 Ack Out}
    {cand : LayerSystem u Nat Sc2 I O E Eff F D2 Ack Out}
    {spec : LayerSystem u Nat Sa I O E Eff F Sa Ack Out}
    (hAlgSpec : spec.costAlg = CostAlgebra.nat u)
    {bInc : CostBridge inc.costAlg spec.costAlg}
    {bCand : CostBridge cand.costAlg spec.costAlg}
    (hRefInc : RefinementJudgment profile R1 π A inc spec bInc)
    (hRefCand : RefinementJudgment profile R2 π A cand spec bCand)
    (hIdCand : ∀ c, bCand.translate c = c)
    (hStrictGap : ∀ sc1 sc2 sa i,
      R1 sc1 sa → R2 sc2 sa → inc.contract.inv sc1 → cand.contract.inv sc2 →
      spec.contract.inv sa → spec.contract.dom sa i →
      spec.costOf sa i + bCand.overhead < inc.costOf sc1 i) :
    ∀ env hist sc1 sc2 sa i,
      A.pred env hist i → R1 sc1 sa → R2 sc2 sa →
      inc.contract.inv sc1 → cand.contract.inv sc2 → spec.contract.inv sa →
      spec.contract.dom sa i →
      (inc.contract.accept sc1 i ↔ cand.contract.accept sc2 i) ∧
      cand.costOf sc2 i < inc.costOf sc1 i := by
  intro env hist sc1 sc2 sa i hA hR1 hR2 hInv1 hInv2 hInvA hDomA
  have hAcc1 := hRefInc.accept_preserve rfl env hist sc1 sa i hA hR1 hInv1 hInvA hDomA
  have hAcc2 := hRefCand.accept_preserve rfl env hist sc2 sa i hA hR2 hInv2 hInvA hDomA
  have hCostCand := hRefCand.cost_law hCostReq env hist sc2 sa i hA hR2 hInv2 hInvA hDomA
  rw [hIdCand] at hCostCand
  have hLe : cand.costOf sc2 i ≤ spec.costOf sa i + bCand.overhead := by
    revert hCostCand
    generalize bCand.overhead = ov
    rw [hAlgSpec]
    exact fun h => h
  exact ⟨hAcc1.trans hAcc2.symm, Nat.lt_of_le_of_lt hLe (hStrictGap sc1 sc2 sa i hR1 hR2 hInv1 hInv2 hInvA hDomA)⟩

/-- Minimal bounded expression AST for the concrete Part A compiler-pass witness. -/
inductive MiniExpr where
  | lit (n : Nat)
  | addZero (e : MiniExpr)
  | add (a b : MiniExpr)
  deriving DecidableEq, Repr

/-- Exact denotational semantics of `MiniExpr`. -/
def evalMiniExpr : MiniExpr → Nat
  | .lit n => n
  | .addZero e => evalMiniExpr e
  | .add a b => evalMiniExpr a + evalMiniExpr b

/-- Incumbent unoptimized compiler pass (identity lowering, exact cost 5). -/
def naiveCompilerPass : BoundedTool ⟨"pass_ops"⟩ MiniExpr Nat where
  dom         := fun _ => True
  nonemptyDom := ⟨.lit 0, trivial⟩
  exec        := evalMiniExpr
  cost        := fun _ => 5
  costLower   := 5
  costUpper   := 5
  cost_bounds := fun _ _ => ⟨Nat.le_refl 5, Nat.le_refl 5⟩

/-- Peephole constant-folding helper eliminating redundant `addZero` nodes. -/
def peepholeSimplify : MiniExpr → MiniExpr
  | .lit n => .lit n
  | .addZero e => peepholeSimplify e
  | .add a b => .add (peepholeSimplify a) (peepholeSimplify b)

theorem evalMiniExpr_peephole (e : MiniExpr) :
    evalMiniExpr (peepholeSimplify e) = evalMiniExpr e := by
  induction e with
  | lit n => rfl
  | addZero e ih => exact ih
  | add a b iha ihb => simp [peepholeSimplify, evalMiniExpr, iha, ihb]

/-- Candidate peephole compiler pass (semantically equivalent, exact cost 2 < 5). -/
def peepholeCompilerPass : BoundedTool ⟨"pass_ops"⟩ MiniExpr Nat where
  dom         := fun _ => True
  nonemptyDom := ⟨.lit 0, trivial⟩
  exec        := fun e => evalMiniExpr (peepholeSimplify e)
  cost        := fun _ => 2
  costLower   := 2
  costUpper   := 2
  cost_bounds := fun _ _ => ⟨Nat.le_refl 2, Nat.le_refl 2⟩

/-- Concrete certificate for `local_dominance_compiler_pass`. -/
def peepholeLocalDominanceCert :
    LocalDominanceCert ⟨"pass_ops"⟩ MiniExpr Nat naiveCompilerPass peepholeCompilerPass where
  scope          := localDominanceScope ⟨"pass_ops"⟩
  scope_local    := rfl
  dom_same       := fun _ => Iff.rfl
  semantic_equiv := fun e _ => evalMiniExpr_peephole e
  strict_bound   := by decide

/-- Concrete kernel-checked witness proving local dominance (explicitly NOT a general switch theorem). -/
theorem peephole_local_dominance_witness :
    peepholeLocalDominanceCert.scope.claimKind = .localDominance ∧
    peepholeLocalDominanceCert.scope.isGeneralSwitchTheorem = false ∧
    (∀ xs : List MiniExpr, xs.map peepholeCompilerPass.exec = xs.map naiveCompilerPass.exec) ∧
    (∀ xs : List MiniExpr, xs ≠ [] →
      totalWorkloadCost peepholeCompilerPass xs < totalWorkloadCost naiveCompilerPass xs) := by
  have ⟨h1, h2, h3, h4⟩ := local_dominance_compiler_pass peepholeLocalDominanceCert
  exact ⟨h1, h2, fun xs => h3 xs (fun _ _ => trivial), fun xs hne => h4 xs hne (fun _ _ => trivial)⟩

/-! ============================================================================
    3. Part A (2): Static Payback with Transition Cost & Workload Horizon
       (Explicitly labeled as STATIC PAYBACK — NOT a general switch theorem!)
    ============================================================================ -/

/-- Scope tag for Part A static payback claims (`isGeneralSwitchTheorem = false`). -/
def staticPaybackScope (u : CostUnit) (horizon : Nat) : ModelScope where
  modelId                := "wrela.au.l2.static_payback.v1"
  claimKind              := .staticPayback
  costUnit               := u
  maxHorizon             := horizon
  isGeneralSwitchTheorem := false
  scopeNote              := "Static payback against a frozen non-searching incumbent; omits future discoveries and switches (NOT a general switch theorem)."

/-- Static payback instance with exact integer per-task costs, verification cost,
    transition cost, and remaining workload horizon. -/
structure StaticPaybackSpec (u : CostUnit) where
  incumbentCostPerTask : Nat
  candidateCostPerTask : Nat
  verificationCost     : Nat
  transitionCost       : Nat
  workloadHorizon      : Nat
  deriving DecidableEq, Repr

/-- Exact total cost of keeping the static incumbent over `workloadHorizon` tasks. -/
def staticIncumbentTotalCost {u : CostUnit} (p : StaticPaybackSpec u) : Nat :=
  p.workloadHorizon * p.incumbentCostPerTask

/-- Exact total cost of verifying, transitioning, and running the candidate over `workloadHorizon` tasks. -/
def staticCandidateTotalCost {u : CostUnit} (p : StaticPaybackSpec u) : Nat :=
  p.verificationCost + p.transitionCost + p.workloadHorizon * p.candidateCostPerTask

/-- Exact signed net savings (`incumbentTotal - candidateTotal`) in unit `u`. -/
def staticNetSavings {u : CostUnit} (p : StaticPaybackSpec u) : Int :=
  (staticIncumbentTotalCost p : Int) - (staticCandidateTotalCost p : Int)

/-- Minimum integer workload horizon strictly exceeding the upfront verification + transition cost. -/
def staticBreakEvenHorizon {u : CostUnit} (p : StaticPaybackSpec u) : Nat :=
  if p.candidateCostPerTask < p.incumbentCostPerTask then
    (p.verificationCost + p.transitionCost) / (p.incumbentCostPerTask - p.candidateCostPerTask) + 1
  else
    0

/-- Part A Theorem 2 (`payback_with_transition_cost`):
    Under a fixed workload horizon and specified verification + transition cost,
    strict payback holds iff the per-task saving accumulated across `workloadHorizon`
    strictly exceeds `verificationCost + transitionCost`. Explicitly tagged
    `.staticPayback` (`isGeneralSwitchTheorem = false`). -/
theorem payback_with_transition_cost {u : CostUnit} (p : StaticPaybackSpec u)
    (hFaster : p.candidateCostPerTask < p.incumbentCostPerTask) :
    (staticPaybackScope u p.workloadHorizon).claimKind = .staticPayback ∧
    (staticPaybackScope u p.workloadHorizon).isGeneralSwitchTheorem = false ∧
    (p.verificationCost + p.transitionCost <
        p.workloadHorizon * (p.incumbentCostPerTask - p.candidateCostPerTask) ↔
      staticCandidateTotalCost p < staticIncumbentTotalCost p) ∧
    (staticCandidateTotalCost p < staticIncumbentTotalCost p ↔
      staticNetSavings p > 0) := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · unfold staticCandidateTotalCost staticIncumbentTotalCost
    have hmul : p.workloadHorizon * p.incumbentCostPerTask =
        p.workloadHorizon * (p.incumbentCostPerTask - p.candidateCostPerTask) +
          p.workloadHorizon * p.candidateCostPerTask := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt hFaster)]
    rw [hmul]
    omega
  · unfold staticNetSavings
    omega

/-- Exact break-even horizon characterization for static payback. -/
theorem payback_breakEven_iff {u : CostUnit} (p : StaticPaybackSpec u)
    (hFaster : p.candidateCostPerTask < p.incumbentCostPerTask) :
    p.workloadHorizon ≥ staticBreakEvenHorizon p ↔ staticNetSavings p > 0 := by
  have hDiffPos : 0 < p.incumbentCostPerTask - p.candidateCostPerTask := Nat.sub_pos_of_lt hFaster
  have hEq : staticBreakEvenHorizon p =
      (p.verificationCost + p.transitionCost) / (p.incumbentCostPerTask - p.candidateCostPerTask) + 1 := by
    simp [staticBreakEvenHorizon, hFaster]
  rw [hEq]
  have ⟨_, _, h1, h2⟩ := payback_with_transition_cost p hFaster
  rw [← h2, ← h1]
  let up := p.verificationCost + p.transitionCost
  let d := p.incumbentCostPerTask - p.candidateCostPerTask
  change p.workloadHorizon ≥ up / d + 1 ↔ up < p.workloadHorizon * d
  constructor
  · intro hge
    have hdiv : up < (up / d + 1) * d := by
      have hmod := Nat.div_add_mod up d
      have hrem : up % d < d := Nat.mod_lt up hDiffPos
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (up / d) d]
      omega
    exact Nat.lt_of_lt_of_le hdiv (Nat.mul_le_mul_right d hge)
  · intro hlt
    exact (Nat.div_lt_iff_lt_mul hDiffPos).mpr hlt

/-- Zero remaining horizon with nonzero upfront cost strictly loses static payback. -/
theorem payback_zero_horizon_loses {u : CostUnit} (p : StaticPaybackSpec u)
    (hZero : p.workloadHorizon = 0) (hUp : p.verificationCost + p.transitionCost > 0) :
    staticNetSavings p < 0 := by
  unfold staticNetSavings staticIncumbentTotalCost staticCandidateTotalCost
  rw [hZero]
  omega

/-! ============================================================================
    4. Part B: Gödel-Machine-Inspired Finite-Horizon Continuation Comparison
       (Bounded Search Language, Finite MDP, Verified DP & ProvedSwitchTheorem)
    ============================================================================ -/

/-- Finite set of bounded tool/searcher generations in the frozen search language. -/
inductive ToolId where
  | incumbentM0
  | fastGreedyM1
  | metaChampionM2
  | compactSteadyM3
  deriving DecidableEq, Repr

/-- Exhaustive enumeration of all tool generations in the bounded search language. -/
def allTools : List ToolId :=
  [.incumbentM0, .fastGreedyM1, .metaChampionM2, .compactSteadyM3]

/-- Structural search strategy mode in the bounded search language. -/
inductive SearchMode where
  | broadExplorer
  | greedyLocal
  | frozenChampion
  | specializedFast
  deriving DecidableEq, Repr

/-- Bounded search-language program descriptor pinning execution/search/checking/handoff costs. -/
structure SearchProgramSpec where
  toolId         : ToolId
  programName    : String
  searchMode     : SearchMode
  maxAstDepth    : Nat
  verifyCost     : Nat
  transitionCost : Nat
  searchStepCost : Nat
  deriving DecidableEq, Repr

/-- Finite search-frontier discovery stage reached by the searcher. -/
inductive DiscoveryStage where
  | frontierCold
  | clueObserved
  | championReady
  deriving DecidableEq, Repr

/-- Exhaustive enumeration of all discovery stages. -/
def allStages : List DiscoveryStage :=
  [.frontierCold, .clueObserved, .championReady]

/-- Observable live decision state reached at a switch boundary. -/
structure SearchState where
  activeTool     : ToolId
  obsBudget      : Nat
  discoveryStage : DiscoveryStage
  deriving DecidableEq, Repr

/-- One task class in the frozen finite task distribution (exact integer weight,
    gross reward, and per-tool execution cost). -/
structure TaskClassSpec where
  name        : String
  weight      : Nat
  grossReward : Nat
  costForTool : ToolId → Nat

/-- Frozen finite-horizon search-and-switch MDP model. Every proof and executable
    decision is explicitly bound to this exact model and its `scope`. -/
structure SwitchMdpModel where
  scope         : ModelScope
  maxObsBudget  : Nat
  tasks         : List TaskClassSpec
  discWeightSum : Nat
  programOf     : ToolId → SearchProgramSpec
  isAvailable   : DiscoveryStage → ToolId → Bool
  discoveryDist : ToolId → DiscoveryStage → List (DiscoveryStage × Nat)

/-- Total positive task-distribution weight `W_task = ∑ weight`. -/
def taskWeightSum (m : SwitchMdpModel) : Nat :=
  m.tasks.foldr (fun t acc => t.weight + acc) 0

/-- Total weight of a discrete discovery transition distribution. -/
def distWeightSum (dist : List (DiscoveryStage × Nat)) : Nat :=
  dist.foldr (fun p acc => p.2 + acc) 0

/-- Well-formedness predicate ensuring proper probability denominators and explicit
    `.provedFiniteHorizonSwitch` model scope. -/
def modelWellFormed (m : SwitchMdpModel) : Prop :=
  m.scope.claimKind = .provedFiniteHorizonSwitch ∧
  m.scope.isGeneralSwitchTheorem = true ∧
  taskWeightSum m > 0 ∧
  m.discWeightSum > 0 ∧
  ∀ t st, distWeightSum (m.discoveryDist t st) = m.discWeightSum

/-- Executable decidable well-formedness checker for `SwitchMdpModel`, gating
    `checkSwitchPrecondition` and `verifySwitchCertificate` on valid scope, positive
    denominators, and exact stochastic normalization (`distWeightSum = discWeightSum`)
    across every `(tool, stage)` pair. -/
def modelWellFormedB (m : SwitchMdpModel) : Bool :=
  (m.scope.claimKind == .provedFiniteHorizonSwitch) &&
  m.scope.isGeneralSwitchTheorem &&
  decide (taskWeightSum m > 0) &&
  decide (m.discWeightSum > 0) &&
  allTools.all (fun t =>
    allStages.all (fun st =>
      distWeightSum (m.discoveryDist t st) == m.discWeightSum))

/-- Exact soundness and completeness of `modelWellFormedB` (proved by finite case split,
    zero `native_decide`). -/
theorem modelWellFormedB_iff (m : SwitchMdpModel) :
    modelWellFormedB m = true ↔ modelWellFormed m := by
  unfold modelWellFormedB modelWellFormed allTools allStages
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_cons, List.all_nil,
    Bool.and_true, and_assoc]
  constructor
  · intro ⟨hKind, hGen, hTw, hDw,
      h00, h01, h02, h10, h11, h12, h20, h21, h22, h30, h31, h32⟩
    refine ⟨hKind, hGen, hTw, hDw, ?_⟩
    intro t st
    cases t <;> cases st
    · exact h00
    · exact h01
    · exact h02
    · exact h10
    · exact h11
    · exact h12
    · exact h20
    · exact h21
    · exact h22
    · exact h30
    · exact h31
    · exact h32
  · intro ⟨hKind, hGen, hTw, hDw, hDist⟩
    exact ⟨hKind, hGen, hTw, hDw,
      hDist .incumbentM0 .frontierCold,
      hDist .incumbentM0 .clueObserved,
      hDist .incumbentM0 .championReady,
      hDist .fastGreedyM1 .frontierCold,
      hDist .fastGreedyM1 .clueObserved,
      hDist .fastGreedyM1 .championReady,
      hDist .metaChampionM2 .frontierCold,
      hDist .metaChampionM2 .clueObserved,
      hDist .metaChampionM2 .championReady,
      hDist .compactSteadyM3 .frontierCold,
      hDist .compactSteadyM3 .clueObserved,
      hDist .compactSteadyM3 .championReady⟩

/-- Exact common rational denominator `W_task * D^h` at remaining horizon `h`. -/
def scaleDen (m : SwitchMdpModel) (h : Nat) : Nat :=
  taskWeightSum m * (m.discWeightSum ^ h)

theorem scaleDen_pos {m : SwitchMdpModel} (hwf : modelWellFormed m) (h : Nat) :
    scaleDen m h > 0 := by
  unfold scaleDen
  exact Nat.mul_pos hwf.2.2.1 (Nat.pow_pos hwf.2.2.2.1)

/-- Expected single-step net task utility of tool `t`, scaled by `taskWeightSum m`
    (exact integer with zero rounding). -/
def stepTaskNet (m : SwitchMdpModel) (t : ToolId) : Int :=
  m.tasks.foldr
    (fun tc acc => (tc.weight : Int) * ((tc.grossReward : Int) - (tc.costForTool t : Int)) + acc)
    0

/-- Upfront verification + transition cost incurred when switching from `cur` to `cand`. -/
def switchUpfrontCost (m : SwitchMdpModel) (cur cand : ToolId) : Nat :=
  let prog := m.programOf cand
  prog.verifyCost + if cand == cur then 0 else prog.transitionCost

/-- Post-switch state: installs `cand` while preserving `obsBudget` and `discoveryStage`
    (NEVER resets horizon or observation budget). -/
def postSwitchState (s : SearchState) (cand : ToolId) : SearchState :=
  { activeTool := cand, obsBudget := s.obsBudget, discoveryStage := s.discoveryStage }

/-- Exact expected continuation sum `∑ w_i * nextV(nextState_i)` over a finite discovery distribution. -/
def weightedNextSum (nextV : SearchState → Int) (tool : ToolId) (obs' : Nat) :
    List (DiscoveryStage × Nat) → Int
  | [] => 0
  | (nst, w) :: rest =>
    (w : Int) * nextV { activeTool := tool, obsBudget := obs', discoveryStage := nst } +
      weightedNextSum nextV tool obs' rest

/-- Exact value of executing 1 step with `s.activeTool` (no search this step) followed by `nextV` at `h'`. -/
def actionRunOnlyFrom (m : SwitchMdpModel) (nextV : SearchState → Int) (h' : Nat)
    (s : SearchState) : Int :=
  stepTaskNet m s.activeTool * ((m.discWeightSum ^ (h' + 1) : Nat) : Int) +
    (m.discWeightSum : Int) * nextV s

/-- Exact value of executing 1 step with `s.activeTool` PLUS 1 bounded search step (paying
    `searchStepCost` and decrementing `obsBudget`) followed by expected `nextV` at `h'`. -/
def actionSearchFrom (m : SwitchMdpModel) (nextV : SearchState → Int) (h' : Nat)
    (s : SearchState) : Int :=
  let imm : Int :=
    stepTaskNet m s.activeTool -
      (((m.programOf s.activeTool).searchStepCost * taskWeightSum m : Nat) : Int)
  imm * ((m.discWeightSum ^ (h' + 1) : Nat) : Int) +
    weightedNextSum nextV s.activeTool (s.obsBudget - 1) (m.discoveryDist s.activeTool s.discoveryStage)

/-- Exact value of switching NOW from `s.activeTool` to `cand`, charging verification +
    transition cost + `cand`'s running cost + continuation `nextV` at `h'` (NO horizon reset). -/
def actionSwitchFrom (m : SwitchMdpModel) (nextV : SearchState → Int) (h' : Nat)
    (s : SearchState) (cand : ToolId) : Int :=
  let imm : Int :=
    stepTaskNet m cand -
      (((switchUpfrontCost m s.activeTool cand * taskWeightSum m : Nat) : Int))
  imm * ((m.discWeightSum ^ (h' + 1) : Nat) : Int) +
    (m.discWeightSum : Int) * nextV (postSwitchState s cand)

/-- Best non-switch incumbent action at step `h' + 1` (either run-only or search-step
    when `obsBudget > 0`), continuing with `nextV` (which includes future discoveries
    and future switches!). -/
def continueFrom (m : SwitchMdpModel) (nextV : SearchState → Int) (h' : Nat)
    (s : SearchState) : Int :=
  let r := actionRunOnlyFrom m nextV h' s
  if s.obsBudget > 0 then max r (actionSearchFrom m nextV h' s) else r

/-- Maximize over all available non-identity candidate switches at state `s`. -/
def maxAvailSwitchFrom (m : SwitchMdpModel) (nextV : SearchState → Int) (h' : Nat)
    (s : SearchState) (acc : Int) : List ToolId → Int
  | [] => acc
  | cand :: rest =>
    let acc' :=
      if cand != s.activeTool && m.isAvailable s.discoveryStage cand then
        max acc (actionSwitchFrom m nextV h' s cand)
      else
        acc
    maxAvailSwitchFrom m nextV h' s acc' rest

/-- Single-step finite-horizon Bellman backup over `{continue, switchTo(avail cand)}`. -/
def bellmanBackup (m : SwitchMdpModel) (nextV : SearchState → Int) (h' : Nat)
    (s : SearchState) : Int :=
  maxAvailSwitchFrom m nextV h' s (continueFrom m nextV h' s) allTools

/-- Pure textbook finite-horizon Bellman optimal value function (exact `Int` scaled by `scaleDen m h`). -/
def optValue (m : SwitchMdpModel) : Nat → SearchState → Int
  | 0, _ => 0
  | h' + 1, s => bellmanBackup m (optValue m h') h' s

/-- **Branch 1 (`utilitySwitchNow`):**
    Exact scaled utility of switching NOW from `s.activeTool` to `cand` with remaining
    horizon `h`. Charges verification + transition + `cand`'s future running costs
    WITHOUT resetting horizon `h` or `obsBudget`. -/
def utilitySwitchNow (m : SwitchMdpModel) (s : SearchState) : Nat → ToolId → Int
  | 0, cand => -(((switchUpfrontCost m s.activeTool cand * taskWeightSum m : Nat) : Int))
  | h' + 1, cand => actionSwitchFrom m (optValue m h') h' s cand

/-- **Branch 2 (`utilityContinueIncumbent`):**
    Exact scaled utility of continuing with the incumbent at `(s, h)` — choosing the
    optimal incumbent step (run or search within `obsBudget`) and continuing optimally
    including all future discoveries and future switches over the remaining horizon
    (**NEVER** an idle baseline!). -/
def utilityContinueIncumbent (m : SwitchMdpModel) (s : SearchState) : Nat → Int
  | 0 => 0
  | h' + 1 => continueFrom m (optValue m h') h' s

/-- **Dishonest baseline (`utilityIdleBaseline`):**
    Forces the incumbent to stop searching and never switch for the entire remaining
    horizon `h`. Defined solely to prove continuation dominance and demonstrate
    dishonest-baseline rejection. -/
def utilityIdleBaseline (m : SwitchMdpModel) (s : SearchState) : Nat → Int
  | 0 => 0
  | h' + 1 =>
    stepTaskNet m s.activeTool * ((m.discWeightSum ^ (h' + 1) : Nat) : Int) +
      (m.discWeightSum : Int) * utilityIdleBaseline m s h'

/-- Total lifetime utility charging already-elapsed search & checking cost `elapsedCost`
    identically to both branches (scaled to `scaleDen m h`). -/
def totalLifetimeUtility (m : SwitchMdpModel) (elapsedCost : Nat) (h : Nat)
    (branchFuture : Int) : Int :=
  branchFuture - (((elapsedCost * scaleDen m h : Nat) : Int))

theorem utilityIdleBaseline_eq_closedForm (m : SwitchMdpModel) (s : SearchState) (h : Nat) :
    utilityIdleBaseline m s h =
      (h : Int) * stepTaskNet m s.activeTool * ((m.discWeightSum ^ h : Nat) : Int) := by
  induction h with
  | zero => simp [utilityIdleBaseline]
  | succ h' ih =>
    unfold utilityIdleBaseline
    rw [ih]
    have hpow : ((m.discWeightSum ^ (h' + 1) : Nat) : Int) =
        (m.discWeightSum : Int) * ((m.discWeightSum ^ h' : Nat) : Int) := by
      rw [Nat.pow_succ, Nat.mul_comm, Int.natCast_mul]
    rw [hpow, Int.natCast_succ]
    have h1 : (m.discWeightSum : Int) * ((h' : Int) * stepTaskNet m s.activeTool * ((m.discWeightSum ^ h' : Nat) : Int)) =
        (h' : Int) * stepTaskNet m s.activeTool * ((m.discWeightSum : Int) * ((m.discWeightSum ^ h' : Nat) : Int)) := by
      ac_rfl
    rw [h1, Int.add_mul, Int.one_mul, Int.add_mul, Int.add_comm]

theorem maxAvailSwitchFrom_ge_acc (m : SwitchMdpModel) (nextV : SearchState → Int)
    (h' : Nat) (s : SearchState) (acc : Int) (cs : List ToolId) :
    acc ≤ maxAvailSwitchFrom m nextV h' s acc cs := by
  induction cs generalizing acc with
  | nil => exact Int.le_refl acc
  | cons cand rest ih =>
    unfold maxAvailSwitchFrom
    split
    · exact Int.le_trans (Int.le_max_left acc _) (ih _)
    · exact ih acc

theorem optValue_ge_continue (m : SwitchMdpModel) (s : SearchState) (h : Nat) :
    utilityContinueIncumbent m s h ≤ optValue m h s := by
  cases h with
  | zero => exact Int.le_refl 0
  | succ h' =>
    exact maxAvailSwitchFrom_ge_acc m (optValue m h') h' s
      (continueFrom m (optValue m h') h' s) allTools

theorem continueFrom_ge_runOnly (m : SwitchMdpModel) (nextV : SearchState → Int)
    (h' : Nat) (s : SearchState) :
    actionRunOnlyFrom m nextV h' s ≤ continueFrom m nextV h' s := by
  unfold continueFrom
  split
  · exact Int.le_max_left _ _
  · exact Int.le_refl _

/-- General dominance theorem: true optimal continuation ALWAYS dominates the dishonest
    idle baseline (`utilityIdleBaseline ≤ optValue`) for every model, state, and horizon. -/
theorem optValue_ge_idleBaseline (m : SwitchMdpModel) (s : SearchState) (h : Nat) :
    utilityIdleBaseline m s h ≤ optValue m h s := by
  induction h with
  | zero => exact Int.le_refl 0
  | succ h' ih =>
    have hDnonneg : (0 : Int) ≤ (m.discWeightSum : Int) := Int.natCast_nonneg _
    have hMul : (m.discWeightSum : Int) * utilityIdleBaseline m s h' ≤
        (m.discWeightSum : Int) * optValue m h' s :=
      Int.mul_le_mul_of_nonneg_left ih hDnonneg
    have hRun : utilityIdleBaseline m s (h' + 1) ≤ actionRunOnlyFrom m (optValue m h') h' s := by
      unfold utilityIdleBaseline actionRunOnlyFrom
      omega
    have hCont := Int.le_trans hRun (continueFrom_ge_runOnly m (optValue m h') h' s)
    exact Int.le_trans hCont (optValue_ge_continue m s (h' + 1))

/-- General dominance theorem: `utilityContinueIncumbent` (which includes discoveries and
    future switches) is ALWAYS `≥ utilityIdleBaseline`. -/
theorem continueIncumbent_ge_idleBaseline (m : SwitchMdpModel) (s : SearchState) (h : Nat) :
    utilityIdleBaseline m s h ≤ utilityContinueIncumbent m s h := by
  cases h with
  | zero => exact Int.le_refl 0
  | succ h' =>
    have ih := optValue_ge_idleBaseline m s h'
    have hDnonneg : (0 : Int) ≤ (m.discWeightSum : Int) := Int.natCast_nonneg _
    have hMul : (m.discWeightSum : Int) * utilityIdleBaseline m s h' ≤
        (m.discWeightSum : Int) * optValue m h' s :=
      Int.mul_le_mul_of_nonneg_left ih hDnonneg
    have hRun : utilityIdleBaseline m s (h' + 1) ≤ actionRunOnlyFrom m (optValue m h') h' s := by
      unfold utilityIdleBaseline actionRunOnlyFrom
      omega
    exact Int.le_trans hRun (continueFrom_ge_runOnly m (optValue m h') h' s)

/-- Consistent charging of sunk elapsed search & checking cost preserves exact branch ordering. -/
theorem lifetimeUtility_strict_iff (m : SwitchMdpModel) (elapsedCost h : Nat) (u1 u2 : Int) :
    totalLifetimeUtility m elapsedCost h u1 > totalLifetimeUtility m elapsedCost h u2 ↔ u1 > u2 := by
  unfold totalLifetimeUtility
  omega

/-! ============================================================================
    5. Verified O(1)-Indexed Bottom-Up DP Decision Procedure (`checkSwitchPrecondition`)
    ============================================================================ -/

/-- Direct O(1)-lookup table indexed by `DiscoveryStage`. -/
structure StageTable (α : Type) where
  cold  : α
  clue  : α
  ready : α

/-- Direct O(1)-lookup table indexed by `ToolId`. -/
structure ToolTable (α : Type) where
  m0 : α
  m1 : α
  m2 : α
  m3 : α

/-- Compact direct-indexed finite DP table over `ToolId × DiscoveryStage × [0..maxObs]`. -/
abbrev StateTable := ToolTable (StageTable (List Int))

/-- Build `[f start, f (start+1), ..., f (start+rem)]` with O(k) direct cons indexing. -/
def buildObsFrom (f : Nat → Int) (start : Nat) : Nat → List Int
  | 0 => [f start]
  | rem + 1 => f start :: buildObsFrom f (start + 1) rem

theorem getD_buildObsFrom (f : Nat → Int) (start rem k : Nat) (hle : k ≤ rem) :
    (buildObsFrom f start rem).getD k 0 = f (start + k) := by
  induction rem generalizing start k with
  | zero =>
    have hk : k = 0 := Nat.eq_zero_of_le_zero hle
    subst hk
    rfl
  | succ r ih =>
    cases k with
    | zero => rfl
    | succ k' =>
      simp only [buildObsFrom, List.getD_cons_succ]
      have h := ih (start + 1) k' (Nat.le_of_succ_le_succ hle)
      rw [h, Nat.add_right_comm, Nat.add_assoc]

/-- Direct-indexed lookup into a `StateTable` (O(1) on tool & stage, O(obsBudget) ≤ 4). -/
def lookupTable (tbl : StateTable) (s : SearchState) : Int :=
  let stTbl := match s.activeTool with
    | .incumbentM0     => tbl.m0
    | .fastGreedyM1    => tbl.m1
    | .metaChampionM2  => tbl.m2
    | .compactSteadyM3 => tbl.m3
  let obsList := match s.discoveryStage with
    | .frontierCold  => stTbl.cold
    | .clueObserved  => stTbl.clue
    | .championReady => stTbl.ready
  obsList.getD s.obsBudget 0

/-- Construct a `StateTable` tabulating `f` over every `SearchState` with `obsBudget ≤ maxObs`. -/
def buildStateTable (maxObs : Nat) (f : SearchState → Int) : StateTable :=
  let mkStage (t : ToolId) : StageTable (List Int) :=
    { cold  := buildObsFrom (fun o => f { activeTool := t, obsBudget := o, discoveryStage := .frontierCold }) 0 maxObs
      clue  := buildObsFrom (fun o => f { activeTool := t, obsBudget := o, discoveryStage := .clueObserved }) 0 maxObs
      ready := buildObsFrom (fun o => f { activeTool := t, obsBudget := o, discoveryStage := .championReady }) 0 maxObs }
  { m0 := mkStage .incumbentM0
    m1 := mkStage .fastGreedyM1
    m2 := mkStage .metaChampionM2
    m3 := mkStage .compactSteadyM3 }

theorem lookupTable_build (maxObs : Nat) (f : SearchState → Int) (s : SearchState)
    (hobs : s.obsBudget ≤ maxObs) :
    lookupTable (buildStateTable maxObs f) s = f s := by
  rcases s with ⟨t, o, st⟩
  cases t <;> cases st <;>
    simpa [lookupTable, buildStateTable, Nat.zero_add] using
      getD_buildObsFrom _ 0 maxObs o hobs

/-- Bottom-up finite-horizon DP table computing `optValue m h` across all in-bounds states. -/
def optValueTable (m : SwitchMdpModel) : Nat → StateTable
  | 0 => buildStateTable m.maxObsBudget (fun _ => 0)
  | h' + 1 =>
    let prev := optValueTable m h'
    buildStateTable m.maxObsBudget (fun s => bellmanBackup m (lookupTable prev) h' s)

theorem weightedNextSum_congr {v1 v2 : SearchState → Int} {maxObs : Nat}
    (hEq : ∀ s, s.obsBudget ≤ maxObs → v1 s = v2 s)
    (tool : ToolId) {obs' : Nat} (hobs : obs' ≤ maxObs)
    (dist : List (DiscoveryStage × Nat)) :
    weightedNextSum v1 tool obs' dist = weightedNextSum v2 tool obs' dist := by
  induction dist with
  | nil => rfl
  | cons head rest ih =>
    rcases head with ⟨nst, w⟩
    simp only [weightedNextSum]
    rw [hEq { activeTool := tool, obsBudget := obs', discoveryStage := nst } hobs, ih]

theorem actionRunOnlyFrom_congr {m : SwitchMdpModel} {v1 v2 : SearchState → Int}
    (hEq : ∀ s, s.obsBudget ≤ m.maxObsBudget → v1 s = v2 s)
    (h' : Nat) {s : SearchState} (hobs : s.obsBudget ≤ m.maxObsBudget) :
    actionRunOnlyFrom m v1 h' s = actionRunOnlyFrom m v2 h' s := by
  unfold actionRunOnlyFrom
  rw [hEq s hobs]

theorem actionSearchFrom_congr {m : SwitchMdpModel} {v1 v2 : SearchState → Int}
    (hEq : ∀ s, s.obsBudget ≤ m.maxObsBudget → v1 s = v2 s)
    (h' : Nat) {s : SearchState} (hobs : s.obsBudget ≤ m.maxObsBudget) :
    actionSearchFrom m v1 h' s = actionSearchFrom m v2 h' s := by
  unfold actionSearchFrom
  rw [weightedNextSum_congr hEq s.activeTool (Nat.le_trans (Nat.sub_le s.obsBudget 1) hobs)]

theorem actionSwitchFrom_congr {m : SwitchMdpModel} {v1 v2 : SearchState → Int}
    (hEq : ∀ s, s.obsBudget ≤ m.maxObsBudget → v1 s = v2 s)
    (h' : Nat) {s : SearchState} (hobs : s.obsBudget ≤ m.maxObsBudget) (cand : ToolId) :
    actionSwitchFrom m v1 h' s cand = actionSwitchFrom m v2 h' s cand := by
  unfold actionSwitchFrom
  have hobsSw : (postSwitchState s cand).obsBudget ≤ m.maxObsBudget := hobs
  rw [hEq (postSwitchState s cand) hobsSw]

theorem continueFrom_congr {m : SwitchMdpModel} {v1 v2 : SearchState → Int}
    (hEq : ∀ s, s.obsBudget ≤ m.maxObsBudget → v1 s = v2 s)
    (h' : Nat) {s : SearchState} (hobs : s.obsBudget ≤ m.maxObsBudget) :
    continueFrom m v1 h' s = continueFrom m v2 h' s := by
  unfold continueFrom
  rw [actionRunOnlyFrom_congr hEq h' hobs, actionSearchFrom_congr hEq h' hobs]

theorem maxAvailSwitchFrom_congr {m : SwitchMdpModel} {v1 v2 : SearchState → Int}
    (hEq : ∀ s, s.obsBudget ≤ m.maxObsBudget → v1 s = v2 s)
    (h' : Nat) {s : SearchState} (hobs : s.obsBudget ≤ m.maxObsBudget)
    (acc : Int) (cs : List ToolId) :
    maxAvailSwitchFrom m v1 h' s acc cs = maxAvailSwitchFrom m v2 h' s acc cs := by
  induction cs generalizing acc with
  | nil => rfl
  | cons cand rest ih =>
    unfold maxAvailSwitchFrom
    rw [actionSwitchFrom_congr hEq h' hobs cand]
    split <;> exact ih _

/-- Exact equivalence between direct-indexed bottom-up DP table and textbook Bellman `optValue`. -/
theorem optValueTable_correct (m : SwitchMdpModel) (h : Nat) :
    ∀ s, s.obsBudget ≤ m.maxObsBudget → lookupTable (optValueTable m h) s = optValue m h s := by
  induction h with
  | zero =>
    intro s hobs
    unfold optValueTable optValue
    exact lookupTable_build m.maxObsBudget (fun _ => 0) s hobs
  | succ h' ih =>
    intro s hobs
    unfold optValueTable optValue
    rw [lookupTable_build m.maxObsBudget _ s hobs]
    unfold bellmanBackup
    rw [continueFrom_congr ih h' hobs]
    exact maxAvailSwitchFrom_congr ih h' hobs _ allTools

/-- Fast DP executable computation of `utilitySwitchNow`. -/
def utilitySwitchNowDP (m : SwitchMdpModel) (s : SearchState) : Nat → ToolId → Int
  | 0, cand => -(((switchUpfrontCost m s.activeTool cand * taskWeightSum m : Nat) : Int))
  | h' + 1, cand => actionSwitchFrom m (lookupTable (optValueTable m h')) h' s cand

/-- Fast DP executable computation of `utilityContinueIncumbent`. -/
def utilityContinueIncumbentDP (m : SwitchMdpModel) (s : SearchState) : Nat → Int
  | 0 => 0
  | h' + 1 => continueFrom m (lookupTable (optValueTable m h')) h' s

theorem utilitySwitchNowDP_eq (m : SwitchMdpModel) {s : SearchState}
    (hobs : s.obsBudget ≤ m.maxObsBudget) (h : Nat) (cand : ToolId) :
    utilitySwitchNowDP m s h cand = utilitySwitchNow m s h cand := by
  cases h with
  | zero => rfl
  | succ h' =>
    unfold utilitySwitchNowDP utilitySwitchNow
    exact actionSwitchFrom_congr (optValueTable_correct m h') h' hobs cand

theorem utilityContinueIncumbentDP_eq (m : SwitchMdpModel) {s : SearchState}
    (hobs : s.obsBudget ≤ m.maxObsBudget) (h : Nat) :
    utilityContinueIncumbentDP m s h = utilityContinueIncumbent m s h := by
  cases h with
  | zero => rfl
  | succ h' =>
    unfold utilityContinueIncumbentDP utilityContinueIncumbent
    exact continueFrom_congr (optValueTable_correct m h') h' hobs

/-- Executable activation-boundary guard checking that live state `(s, h)` lies
    inside the frozen DP domain (`s.obsBudget ≤ m.maxObsBudget` and
    `h ≤ m.scope.maxHorizon`, without resetting `h` or `obsBudget`). -/
def stateInBounds (m : SwitchMdpModel) (s : SearchState) (h : Nat) : Bool :=
  decide (s.obsBudget ≤ m.maxObsBudget) && decide (h ≤ m.scope.maxHorizon)

/-- Executable sound & complete pairwise switch decision procedure (`checkSwitchPrecondition`).
    Enforces:
    1. Full model well-formedness (`modelWellFormedB m`: `.provedFiniteHorizonSwitch` scope,
       `isGeneralSwitchTheorem = true`, `taskWeightSum m > 0`, `m.discWeightSum > 0`, and
       exact stochastic normalization `distWeightSum (m.discoveryDist t st) = m.discWeightSum`),
    2. Live state & horizon satisfy frozen bounds (`stateInBounds`),
    3. Remaining horizon is strictly positive (`h > 0`, never accepts expired horizon),
    4. Candidate is distinct from active tool and available at `s.discoveryStage`,
    5. Exact DP utility of switching now to `cand` strictly exceeds exact DP incumbent
       continuation utility (pairwise vs full incumbent continuation, strict `>`, so
       exact ties ALWAYS retain incumbent!). -/
def checkSwitchPrecondition (m : SwitchMdpModel) (s : SearchState) (h : Nat) (cand : ToolId) : Bool :=
  modelWellFormedB m &&
  stateInBounds m s h &&
  decide (h > 0) &&
  (cand != s.activeTool) &&
  m.isAvailable s.discoveryStage cand &&
  decide (utilitySwitchNowDP m s h cand > utilityContinueIncumbentDP m s h)

/-- **Flagship `ProvedSwitchTheorem` (`checkSwitchPrecondition_sound`):**
    Whenever the executable decision procedure `checkSwitchPrecondition m s h cand`
    returns `true`, the model satisfies `modelWellFormed m`, the activation state
    satisfies every model precondition, AND the true Bellman continuation comparison
    strictly holds:
      `utilitySwitchNow m s h cand > utilityContinueIncumbent m s h`. -/
theorem ProvedSwitchTheorem {m : SwitchMdpModel} {s : SearchState} {h : Nat} {cand : ToolId}
    (hcheck : checkSwitchPrecondition m s h cand = true) :
    modelWellFormed m ∧
    m.scope.claimKind = .provedFiniteHorizonSwitch ∧
    m.scope.isGeneralSwitchTheorem = true ∧
    s.obsBudget ≤ m.maxObsBudget ∧
    h ≤ m.scope.maxHorizon ∧
    h > 0 ∧
    cand ≠ s.activeTool ∧
    m.isAvailable s.discoveryStage cand = true ∧
    utilitySwitchNow m s h cand > utilityContinueIncumbent m s h := by
  simp only [checkSwitchPrecondition, stateInBounds, Bool.and_eq_true, decide_eq_true_eq,
    bne_iff_ne] at hcheck
  rcases hcheck with ⟨⟨⟨⟨⟨hWfB, hObs, hHor⟩, hPos⟩, hNe⟩, hAvail⟩, hGtDP⟩
  have hWf : modelWellFormed m := (modelWellFormedB_iff m).mp hWfB
  rw [utilitySwitchNowDP_eq m hObs h cand, utilityContinueIncumbentDP_eq m hObs h] at hGtDP
  exact ⟨hWf, hWf.1, hWf.2.1, hObs, hHor, hPos, hNe, hAvail, hGtDP⟩

/-- Exact rational corollary of `ProvedSwitchTheorem` aligned with `ProvedSwitchEvidence`.
    Derives `modelWellFormed m` (and thus `scaleDen m h > 0`) directly from `hcheck`. -/
theorem ProvedSwitchTheorem_exactRat {m : SwitchMdpModel} {s : SearchState} {h : Nat}
    {cand : ToolId} (hcheck : checkSwitchPrecondition m s h cand = true) :
    exactRatGt (utilitySwitchNow m s h cand) (scaleDen m h)
               (utilityContinueIncumbent m s h) (scaleDen m h) := by
  rcases ProvedSwitchTheorem hcheck with ⟨hWf, _, _, _, _, _, _, _, hGt⟩
  exact (exactRatGt_same_den (scaleDen_pos hWf h)).mpr hGt

/-- Completeness of `checkSwitchPrecondition` on in-bounds states under a well-formed model. -/
theorem checkSwitchPrecondition_complete {m : SwitchMdpModel} {s : SearchState} {h : Nat}
    {cand : ToolId} (hwf : modelWellFormed m)
    (hObs : s.obsBudget ≤ m.maxObsBudget) (hHor : h ≤ m.scope.maxHorizon)
    (hPos : h > 0) (hNe : cand ≠ s.activeTool)
    (hAvail : m.isAvailable s.discoveryStage cand = true)
    (hGt : utilitySwitchNow m s h cand > utilityContinueIncumbent m s h) :
    checkSwitchPrecondition m s h cand = true := by
  simp only [checkSwitchPrecondition, stateInBounds, Bool.and_eq_true, decide_eq_true_eq,
    bne_iff_ne]
  rw [utilitySwitchNowDP_eq m hObs h cand, utilityContinueIncumbentDP_eq m hObs h]
  exact ⟨⟨⟨⟨⟨(modelWellFormedB_iff m).mpr hwf, hObs, hHor⟩, hPos⟩, hNe⟩, hAvail⟩, hGt⟩

/-- Universal malformed-model refusal: any model violating `modelWellFormed` (e.g.
    sub-stochastic or super-stochastic discovery weights, zero denominators, or non-switch
    scope) is ALWAYS refused by `checkSwitchPrecondition`. -/
theorem checkSwitchPrecondition_malformed_false {m : SwitchMdpModel}
    (hBad : ¬ modelWellFormed m) (s : SearchState) (h : Nat) (cand : ToolId) :
    checkSwitchPrecondition m s h cand = false := by
  cases hwf : modelWellFormedB m with
  | false => simp [checkSwitchPrecondition, hwf]
  | true => exact False.elim (hBad ((modelWellFormedB_iff m).mp hwf))

/-- Universal expired-horizon refusal: at `h = 0`, `checkSwitchPrecondition` is ALWAYS `false`. -/
theorem checkSwitchPrecondition_zero_horizon_false (m : SwitchMdpModel) (s : SearchState)
    (cand : ToolId) : checkSwitchPrecondition m s 0 cand = false := by
  simp [checkSwitchPrecondition]

/-- Universal tie-retains-incumbent law: whenever `utilitySwitchNow = utilityContinueIncumbent`,
    `checkSwitchPrecondition` is ALWAYS `false`. -/
theorem checkSwitchPrecondition_tie_retains_incumbent {m : SwitchMdpModel} {s : SearchState}
    {h : Nat} {cand : ToolId}
    (hTie : utilitySwitchNow m s h cand = utilityContinueIncumbent m s h) :
    checkSwitchPrecondition m s h cand = false := by
  cases hc : checkSwitchPrecondition m s h cand with
  | false => rfl
  | true =>
    rcases ProvedSwitchTheorem hc with ⟨_, _, _, _, _, _, _, _, hGt⟩
    rw [hTie] at hGt
    exact False.elim (Int.lt_irrefl _ hGt)

/-- Universal self-switch refusal: switching to the already-active tool is ALWAYS `false`. -/
theorem checkSwitchPrecondition_self_false (m : SwitchMdpModel) (s : SearchState) (h : Nat) :
    checkSwitchPrecondition m s h s.activeTool = false := by
  simp [checkSwitchPrecondition]

/-- Universal unavailable-candidate refusal: undiscovered candidates are ALWAYS refused. -/
theorem checkSwitchPrecondition_unavail_false {m : SwitchMdpModel} {s : SearchState} {h : Nat}
    {cand : ToolId} (hUnavail : m.isAvailable s.discoveryStage cand = false) :
    checkSwitchPrecondition m s h cand = false := by
  simp [checkSwitchPrecondition, hUnavail]

/-- Any switch certified by `checkSwitchPrecondition` also strictly beats the idle baseline. -/
theorem provedSwitch_beats_idleBaseline {m : SwitchMdpModel} {s : SearchState} {h : Nat}
    {cand : ToolId} (hcheck : checkSwitchPrecondition m s h cand = true) :
    utilitySwitchNow m s h cand > utilityIdleBaseline m s h := by
  rcases ProvedSwitchTheorem hcheck with ⟨_, _, _, _, _, _, _, _, hGt⟩
  exact Int.lt_of_le_of_lt (continueIncumbent_ge_idleBaseline m s h) hGt

/-- Structured switch certificate binding model scope, exact rational utility values,
    charged verification & transition costs, and activation state. -/
structure SwitchCertificate where
  scope                 : ModelScope
  state                 : SearchState
  remainingHorizon      : Nat
  candidate             : ToolId
  switchUtilNum         : Int
  continueUtilNum       : Int
  utilDen               : Nat
  chargedVerifyCost     : Nat
  chargedTransitionCost : Nat
  deriving DecidableEq, Repr

/-- Emit a switch certificate computed under `m`. -/
def issueSwitchCertificate (m : SwitchMdpModel) (s : SearchState) (h : Nat)
    (cand : ToolId) : SwitchCertificate where
  scope                 := m.scope
  state                 := s
  remainingHorizon      := h
  candidate             := cand
  switchUtilNum         := utilitySwitchNowDP m s h cand
  continueUtilNum       := utilityContinueIncumbentDP m s h
  utilDen               := scaleDen m h
  chargedVerifyCost     := (m.programOf cand).verifyCost
  chargedTransitionCost := if cand == s.activeTool then 0 else (m.programOf cand).transitionCost

/-- Independent fail-closed certificate validator against the pinned `frozen` model.
    Gates on `modelWellFormedB frozen` first, then checks exact scope, verification cost,
    transition cost, exact rational denominator/numerators, and `checkSwitchPrecondition`.
    Rejects any certificate minted under an omitted verification cost, altered reward
    function, malformed stochastic distribution, wrong model scope, stale horizon, or
    dishonest baseline. -/
def verifySwitchCertificate (frozen : SwitchMdpModel) (cert : SwitchCertificate) : Bool :=
  modelWellFormedB frozen &&
  (cert.scope == frozen.scope) &&
  (cert.chargedVerifyCost == (frozen.programOf cert.candidate).verifyCost) &&
  (cert.chargedTransitionCost ==
    (if cert.candidate == cert.state.activeTool then 0 else (frozen.programOf cert.candidate).transitionCost)) &&
  (cert.utilDen == scaleDen frozen cert.remainingHorizon) &&
  (cert.switchUtilNum == utilitySwitchNowDP frozen cert.state cert.remainingHorizon cert.candidate) &&
  (cert.continueUtilNum == utilityContinueIncumbentDP frozen cert.state cert.remainingHorizon) &&
  checkSwitchPrecondition frozen cert.state cert.remainingHorizon cert.candidate

/-- Soundness of `verifySwitchCertificate` mirroring every runtime check:
    guarantees `modelWellFormed frozen`, exact scope/verification/transition/denominator/utility
    equalities against the true Bellman continuation semantics, strict utility dominance,
    and exact rational dominance on the certificate's own rational fields. -/
theorem verifySwitchCertificate_sound {frozen : SwitchMdpModel} {cert : SwitchCertificate}
    (hok : verifySwitchCertificate frozen cert = true) :
    modelWellFormed frozen ∧
    cert.scope = frozen.scope ∧
    cert.scope.claimKind = .provedFiniteHorizonSwitch ∧
    cert.chargedVerifyCost = (frozen.programOf cert.candidate).verifyCost ∧
    cert.chargedTransitionCost = (frozen.programOf cert.candidate).transitionCost ∧
    cert.utilDen = scaleDen frozen cert.remainingHorizon ∧
    cert.switchUtilNum = utilitySwitchNow frozen cert.state cert.remainingHorizon cert.candidate ∧
    cert.continueUtilNum = utilityContinueIncumbent frozen cert.state cert.remainingHorizon ∧
    utilitySwitchNow frozen cert.state cert.remainingHorizon cert.candidate >
      utilityContinueIncumbent frozen cert.state cert.remainingHorizon ∧
    exactRatGt cert.switchUtilNum cert.utilDen cert.continueUtilNum cert.utilDen := by
  simp only [verifySwitchCertificate, Bool.and_eq_true, beq_iff_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨_, hScope⟩, hVer⟩, hTrans⟩, hDen⟩, hSwDP⟩, hCoDP⟩, hPre⟩
  rcases ProvedSwitchTheorem hPre with ⟨hWf, hKind, _, hObs, _, _, hNe, _, hGt⟩
  simp [hNe] at hTrans
  rw [utilitySwitchNowDP_eq frozen hObs cert.remainingHorizon cert.candidate] at hSwDP
  rw [utilityContinueIncumbentDP_eq frozen hObs cert.remainingHorizon] at hCoDP
  have hRat : exactRatGt cert.switchUtilNum cert.utilDen cert.continueUtilNum cert.utilDen := by
    rw [hSwDP, hCoDP, hDen]
    exact (exactRatGt_same_den (scaleDen_pos hWf cert.remainingHorizon)).mpr hGt
  exact ⟨hWf, hScope, hScope ▸ hKind, hVer, hTrans, hDen, hSwDP, hCoDP, hGt, hRat⟩

/-- Self-consistency: verifying a freshly issued certificate under the same frozen model
    agrees identically with `checkSwitchPrecondition`. -/
theorem verifySwitchCertificate_issue_iff (m : SwitchMdpModel) (s : SearchState) (h : Nat)
    (cand : ToolId) :
    verifySwitchCertificate m (issueSwitchCertificate m s h cand) =
      checkSwitchPrecondition m s h cand := by
  unfold verifySwitchCertificate issueSwitchCertificate checkSwitchPrecondition
  cases modelWellFormedB m <;> simp

/-! ============================================================================
    6. Part C: Frozen Canonical Finite State Space & Mandatory Witnesses / Counterexamples
    ============================================================================ -/

/-- Frozen model scope for the canonical 1,344-triple finite search MDP (`AU-L2`). -/
def canonicalModelScope : ModelScope where
  modelId                := "wrela.au.l2.finite_search_mdp.v1"
  claimKind              := .provedFiniteHorizonSwitch
  costUnit               := ⟨"exact_utility_units"⟩
  maxHorizon             := 6
  isGeneralSwitchTheorem := true
  scopeNote              := "Frozen 4-tool, 2-class, 3-stage MDP (stateInBounds: obs<=3, h<=6, no reset); pairwise switch-vs-continuation dominance (not argmax); model-scoped."

/-- Bounded search-program catalog for `canonicalSwitchModel`. -/
def canonicalProgramOf : ToolId → SearchProgramSpec
  | .incumbentM0 =>
      { toolId := .incumbentM0, programName := "M0_broad_explorer",
        searchMode := .broadExplorer, maxAstDepth := 6,
        verifyCost := 8, transitionCost := 4, searchStepCost := 4 }
  | .fastGreedyM1 =>
      { toolId := .fastGreedyM1, programName := "M1_fast_greedy_narrow",
        searchMode := .greedyLocal, maxAstDepth := 3,
        verifyCost := 6, transitionCost := 6, searchStepCost := 4 }
  | .metaChampionM2 =>
      { toolId := .metaChampionM2, programName := "M2_meta_champion",
        searchMode := .frozenChampion, maxAstDepth := 8,
        verifyCost := 40, transitionCost := 16, searchStepCost := 4 }
  | .compactSteadyM3 =>
      { toolId := .compactSteadyM3, programName := "M3_specialized_standard",
        searchMode := .specializedFast, maxAstDepth := 4,
        verifyCost := 4, transitionCost := 4, searchStepCost := 4 }

/-- Frozen two-class task distribution (weight 3 standard + weight 1 complex, `W_task = 4`).
    Expected per-step net utility:
    - `M0`: `(3*70 + 1*110)/4 = 80`
    - `M1`: `(3*80 + 1*120)/4 = 90` (`+10/step` over `M0`, superficially faster greedy candidate)
    - `M2`: `(3*98 + 1*138)/4 = 108` (`+28/step` over `M0`, `+18/step` over `M1`)
    - `M3`: `(3*80 + 1*72)/4  = 78` (`+10/step` on standard tasks, `-38/step` on complex tasks → net `-2/step` vs `M0`!) -/
def canonicalTasks : List TaskClassSpec :=
  [ { name := "standard_contract", weight := 3, grossReward := 100,
      costForTool := fun
        | .incumbentM0 => 30
        | .fastGreedyM1 => 20
        | .metaChampionM2 => 2
        | .compactSteadyM3 => 20 },
    { name := "complex_contract", weight := 1, grossReward := 140,
      costForTool := fun
        | .incumbentM0 => 30
        | .fastGreedyM1 => 20
        | .metaChampionM2 => 2
        | .compactSteadyM3 => 68 } ]

/-- Candidate availability: `M2` is available ONLY once discovered (`championReady`). -/
def canonicalIsAvailable (st : DiscoveryStage) (cand : ToolId) : Bool :=
  match cand with
  | .metaChampionM2 => st == .championReady
  | _ => true

/-- Discovery transition distribution (`D = 10`):
    Only `incumbentM0`'s broad explorer advances the discovery frontier toward `M2`;
    greedy `fastGreedyM1` is trapped in its local optimum and cannot discover `M2`. -/
def canonicalDiscoveryDist (t : ToolId) (st : DiscoveryStage) : List (DiscoveryStage × Nat) :=
  match t, st with
  | .incumbentM0, .frontierCold => [(.clueObserved, 6), (.frontierCold, 4)]
  | .incumbentM0, .clueObserved => [(.championReady, 8), (.clueObserved, 2)]
  | .incumbentM0, .championReady => [(.championReady, 10)]
  | _, s => [(s, 10)]

/-- The canonical frozen finite switch-utility MDP model (48 states × 7 horizons × 4 candidates = 1,344 triples). -/
def canonicalSwitchModel : SwitchMdpModel where
  scope         := canonicalModelScope
  maxObsBudget  := 3
  tasks         := canonicalTasks
  discWeightSum := 10
  programOf     := canonicalProgramOf
  isAvailable   := canonicalIsAvailable
  discoveryDist := canonicalDiscoveryDist

theorem canonicalSwitchModel_wellFormed : modelWellFormed canonicalSwitchModel := by
  refine ⟨rfl, rfl, by decide, by decide, ?_⟩
  intro t st
  cases t <;> cases st <;> rfl

/-- Dishonest Model (6a): omits verification cost (`verifyCost := 0` for all tools). -/
def omittedVerifyModel : SwitchMdpModel :=
  { canonicalSwitchModel with
    scope := { canonicalModelScope with modelId := "wrela.au.l2.dishonest_omitted_verify.v1" }
    programOf := fun t => { canonicalProgramOf t with verifyCost := 0 } }

/-- Dishonest Model (6b): alters the task/reward function (drops complex tasks, inflating
    standard-specialized `M3` into a false winner). -/
def alteredRewardModel : SwitchMdpModel :=
  { canonicalSwitchModel with
    scope := { canonicalModelScope with modelId := "wrela.au.l2.dishonest_altered_reward.v1" }
    tasks :=
      [ { name := "standard_only_altered", weight := 4, grossReward := 100,
          costForTool := fun
            | .incumbentM0 => 30
            | .fastGreedyM1 => 20
            | .metaChampionM2 => 2
            | .compactSteadyM3 => 20 } ] }

/-- Dishonest Decision Rule (6c): compares `utilitySwitchNow` against an incumbent forced
    to stop searching (`utilityIdleBaseline`) instead of true `utilityContinueIncumbent`. -/
def checkIdleBaselineSwitch (m : SwitchMdpModel) (s : SearchState) (h : Nat) (cand : ToolId) : Bool :=
  stateInBounds m s h &&
  decide (h > 0) &&
  (cand != s.activeTool) &&
  m.isAvailable s.discoveryStage cand &&
  decide (utilitySwitchNowDP m s h cand > utilityIdleBaseline m s h)

/-- Dishonest Decision Value (6d): illegally resets remaining horizon to `maxHorizon` on switch. -/
def utilitySwitchWithHorizonReset (m : SwitchMdpModel) (s : SearchState) (cand : ToolId) : Int :=
  utilitySwitchNowDP m s m.scope.maxHorizon cand

/-! ### Mandatory Witnesses (1)–(6) Machine-Checked in Lean -/

/-- Witness (1): A state where switching strictly wins (`M0 → M2` at `obs=0, championReady, h=3`):
    `utilitySwitchNow = 1072000/4000 (268) > 992000/4000 (248) = utilityContinueIncumbent`. -/
theorem witness_switch_wins :
    let s : SearchState := { activeTool := .incumbentM0, obsBudget := 0, discoveryStage := .championReady }
    checkSwitchPrecondition canonicalSwitchModel s 3 .metaChampionM2 = true ∧
    utilitySwitchNow canonicalSwitchModel s 3 .metaChampionM2 >
      utilityContinueIncumbent canonicalSwitchModel s 3 ∧
    verifySwitchCertificate canonicalSwitchModel
      (issueSwitchCertificate canonicalSwitchModel s 3 .metaChampionM2) = true := by
  let s : SearchState := { activeTool := .incumbentM0, obsBudget := 0, discoveryStage := .championReady }
  have hPre : checkSwitchPrecondition canonicalSwitchModel s 3 .metaChampionM2 = true := by decide
  have hCert : verifySwitchCertificate canonicalSwitchModel
      (issueSwitchCertificate canonicalSwitchModel s 3 .metaChampionM2) = true := by
    rw [verifySwitchCertificate_issue_iff]
    exact hPre
  rcases ProvedSwitchTheorem hPre with ⟨_, _, _, _, _, _, _, _, hGt⟩
  exact ⟨hPre, hGt, hCert⟩

/-- Witness (2): Late switching loses (`M0 → M2` at `obs=0, championReady, h=1`):
    horizon too short to amortize verification (40) + transition (16) = 56 against +28/step saving:
    `utilitySwitchNow = 2080/40 (52) < 3200/40 (80) = utilityContinueIncumbent`. -/
theorem witness_late_switch_loses :
    let s : SearchState := { activeTool := .incumbentM0, obsBudget := 0, discoveryStage := .championReady }
    utilitySwitchNow canonicalSwitchModel s 1 .metaChampionM2 <
      utilityContinueIncumbent canonicalSwitchModel s 1 ∧
    checkSwitchPrecondition canonicalSwitchModel s 1 .metaChampionM2 = false := by
  let s : SearchState := { activeTool := .incumbentM0, obsBudget := 0, discoveryStage := .championReady }
  have hObs : s.obsBudget ≤ canonicalSwitchModel.maxObsBudget := by decide
  have hLtDP : utilitySwitchNowDP canonicalSwitchModel s 1 .metaChampionM2 <
      utilityContinueIncumbentDP canonicalSwitchModel s 1 := by decide
  rw [utilitySwitchNowDP_eq canonicalSwitchModel hObs 1 .metaChampionM2,
      utilityContinueIncumbentDP_eq canonicalSwitchModel hObs 1] at hLtDP
  exact ⟨hLtDP, by decide⟩

/-- Witness (3): Exact tie retains incumbent (`M0 → M2` at `obs=0, championReady, h=2`):
    `2 * 28 = 56 = 40 + 16`, so `utilitySwitchNow = 64000/400 (160) = utilityContinueIncumbent`,
    and `checkSwitchPrecondition = false`. -/
theorem witness_tie_retains_incumbent :
    let s : SearchState := { activeTool := .incumbentM0, obsBudget := 0, discoveryStage := .championReady }
    utilitySwitchNow canonicalSwitchModel s 2 .metaChampionM2 =
      utilityContinueIncumbent canonicalSwitchModel s 2 ∧
    checkSwitchPrecondition canonicalSwitchModel s 2 .metaChampionM2 = false := by
  let s : SearchState := { activeTool := .incumbentM0, obsBudget := 0, discoveryStage := .championReady }
  have hObs : s.obsBudget ≤ canonicalSwitchModel.maxObsBudget := by decide
  have hEqDP : utilitySwitchNowDP canonicalSwitchModel s 2 .metaChampionM2 =
      utilityContinueIncumbentDP canonicalSwitchModel s 2 := by decide
  rw [utilitySwitchNowDP_eq canonicalSwitchModel hObs 2 .metaChampionM2,
      utilityContinueIncumbentDP_eq canonicalSwitchModel hObs 2] at hEqDP
  exact ⟨hEqDP, checkSwitchPrecondition_tie_retains_incumbent hEqDP⟩

/-- Witness (4): Counterexample to greedy switching (`M0 → M1` at `obs=1, clueObserved, h=5`):
    `fastGreedyM1` is superficially faster per step (`stepTaskNet M1 = 360 > 320 = stepTaskNet M0`)
    and has strictly positive static payback (`+38`), YET continuing `incumbentM0` search
    (which can discover and switch to `metaChampionM2`) strictly wins:
    `utilitySwitchNow = 175200000/400000 (438.0) < 178560000/400000 (446.4) = utilityContinueIncumbent`. -/
theorem witness_greedy_switch_counterexample :
    let s : SearchState := { activeTool := .incumbentM0, obsBudget := 1, discoveryStage := .clueObserved }
    let staticSpec : StaticPaybackSpec ⟨"exact_utility_units"⟩ :=
      { incumbentCostPerTask := 30, candidateCostPerTask := 20,
        verificationCost := 6, transitionCost := 6, workloadHorizon := 5 }
    stepTaskNet canonicalSwitchModel .fastGreedyM1 > stepTaskNet canonicalSwitchModel .incumbentM0 ∧
    staticNetSavings staticSpec > 0 ∧
    utilitySwitchNow canonicalSwitchModel s 5 .fastGreedyM1 <
      utilityContinueIncumbent canonicalSwitchModel s 5 ∧
    checkSwitchPrecondition canonicalSwitchModel s 5 .fastGreedyM1 = false := by
  let s : SearchState := { activeTool := .incumbentM0, obsBudget := 1, discoveryStage := .clueObserved }
  have hObs : s.obsBudget ≤ canonicalSwitchModel.maxObsBudget := by decide
  have hLtDP : utilitySwitchNowDP canonicalSwitchModel s 5 .fastGreedyM1 <
      utilityContinueIncumbentDP canonicalSwitchModel s 5 := by decide
  rw [utilitySwitchNowDP_eq canonicalSwitchModel hObs 5 .fastGreedyM1,
      utilityContinueIncumbentDP_eq canonicalSwitchModel hObs 5] at hLtDP
  exact ⟨by decide, by decide, hLtDP, by decide⟩

/-- Witness (5): Switch refused after horizon expires (`h = 0`):
    `utilitySwitchNow = -224/4 (-56) < 0 = utilityContinueIncumbent` and `checkSwitchPrecondition = false`. -/
theorem witness_expired_horizon_refused :
    let s : SearchState := { activeTool := .incumbentM0, obsBudget := 0, discoveryStage := .championReady }
    utilitySwitchNow canonicalSwitchModel s 0 .metaChampionM2 <
      utilityContinueIncumbent canonicalSwitchModel s 0 ∧
    checkSwitchPrecondition canonicalSwitchModel s 0 .metaChampionM2 = false := by
  refine ⟨by decide, checkSwitchPrecondition_zero_horizon_false canonicalSwitchModel _ .metaChampionM2⟩

/-- Negative Rejection (6a): Omitted verification cost (`omittedVerifyModel`) falsely accepts
    a strictly losing switch (`M0 → M2` at `obs=0, championReady, h=1`), while true
    `canonicalSwitchModel` and `verifySwitchCertificate` both reject it. -/
theorem neg_omitted_verification_cost_rejected :
    let s : SearchState := { activeTool := .incumbentM0, obsBudget := 0, discoveryStage := .championReady }
    checkSwitchPrecondition omittedVerifyModel s 1 .metaChampionM2 = true ∧
    checkSwitchPrecondition canonicalSwitchModel s 1 .metaChampionM2 = false ∧
    verifySwitchCertificate canonicalSwitchModel
      (issueSwitchCertificate omittedVerifyModel s 1 .metaChampionM2) = false :=
  ⟨by decide, by decide, by decide⟩

/-- Negative Rejection (6b): Altered reward function (`alteredRewardModel`) falsely accepts
    switching to standard-specialized `M3` (`M0 → M3` at `obs=0, frontierCold, h=2`), while true
    `canonicalSwitchModel` (`59200 < 64000`) and `verifySwitchCertificate` both reject it. -/
theorem neg_altered_reward_function_rejected :
    let s : SearchState := { activeTool := .incumbentM0, obsBudget := 0, discoveryStage := .frontierCold }
    checkSwitchPrecondition alteredRewardModel s 2 .compactSteadyM3 = true ∧
    checkSwitchPrecondition canonicalSwitchModel s 2 .compactSteadyM3 = false ∧
    verifySwitchCertificate canonicalSwitchModel
      (issueSwitchCertificate alteredRewardModel s 2 .compactSteadyM3) = false :=
  ⟨by decide, by decide, by decide⟩

/-- Negative Rejection (6c): Dishonest idle baseline forced to stop searching
    (`checkIdleBaselineSwitch`) falsely accepts greedy switching (`M0 → M1` at
    `obs=1, clueObserved, h=5`: `438.0 > 400.0`), while true `checkSwitchPrecondition`
    rejects it (`438.0 < 446.4`). -/
theorem neg_dishonest_idle_baseline_rejected :
    let s : SearchState := { activeTool := .incumbentM0, obsBudget := 1, discoveryStage := .clueObserved }
    checkIdleBaselineSwitch canonicalSwitchModel s 5 .fastGreedyM1 = true ∧
    utilitySwitchNow canonicalSwitchModel s 5 .fastGreedyM1 >
      utilityIdleBaseline canonicalSwitchModel s 5 ∧
    utilitySwitchNow canonicalSwitchModel s 5 .fastGreedyM1 <
      utilityContinueIncumbent canonicalSwitchModel s 5 ∧
    checkSwitchPrecondition canonicalSwitchModel s 5 .fastGreedyM1 = false := by
  let s : SearchState := { activeTool := .incumbentM0, obsBudget := 1, discoveryStage := .clueObserved }
  have hObs : s.obsBudget ≤ canonicalSwitchModel.maxObsBudget := by decide
  have hGtIdleDP : utilitySwitchNowDP canonicalSwitchModel s 5 .fastGreedyM1 >
      utilityIdleBaseline canonicalSwitchModel s 5 := by decide
  have hLtContDP : utilitySwitchNowDP canonicalSwitchModel s 5 .fastGreedyM1 <
      utilityContinueIncumbentDP canonicalSwitchModel s 5 := by decide
  rw [utilitySwitchNowDP_eq canonicalSwitchModel hObs 5 .fastGreedyM1] at hGtIdleDP hLtContDP
  rw [utilityContinueIncumbentDP_eq canonicalSwitchModel hObs 5] at hLtContDP
  exact ⟨by decide, hGtIdleDP, hLtContDP, by decide⟩

/-- Negative Rejection (6d): Horizon-reset cheat falsely claims positive utility at an
    expired horizon (`h = 0`), while true `canonicalSwitchModel` refuses `h = 0`. -/
theorem neg_horizon_reset_rejected :
    let s : SearchState := { activeTool := .incumbentM0, obsBudget := 0, discoveryStage := .championReady }
    utilitySwitchWithHorizonReset canonicalSwitchModel s .metaChampionM2 > 0 ∧
    utilitySwitchNow canonicalSwitchModel s 0 .metaChampionM2 < 0 ∧
    checkSwitchPrecondition canonicalSwitchModel s 0 .metaChampionM2 = false :=
  ⟨by decide, by decide, by decide⟩

/-- Malformed Model (6e): sub-stochastic discovery distribution (`discoveryDist := fun _ _ => []`,
    total weight `0 ≠ 10`), violating `modelWellFormed` even with a valid `ModelScope`. -/
def malformedEmptyDistModel : SwitchMdpModel :=
  { canonicalSwitchModel with
    discoveryDist := fun _ _ => [] }

/-- Malformed Model (6f): super-stochastic discovery distribution (`distWeightSum = 20 ≠ 10`),
    violating `modelWellFormed` even with a valid `ModelScope`. -/
def malformedSuperStochasticModel : SwitchMdpModel :=
  { canonicalSwitchModel with
    discoveryDist := fun t st =>
      match t, st with
      | .incumbentM0, .frontierCold  => [(.clueObserved, 12), (.frontierCold, 8)]
      | .incumbentM0, .clueObserved  => [(.championReady, 16), (.clueObserved, 4)]
      | .incumbentM0, .championReady => [(.championReady, 20)]
      | _, s => [(s, 20)] }

/-- Negative Rejection (6e): Sub-stochastic `malformedEmptyDistModel` (`distWeightSum = 0 ≠ 10`)
    on `(M0 → M1, obs=1, clueObserved, h=5)` collapses incumbent continuation so raw DP
    satisfies `switch > continue`, yet BOTH `checkSwitchPrecondition` AND
    `verifySwitchCertificate` fail closed (`false`) via `modelWellFormedB`. -/
theorem neg_malformed_empty_dist_rejected :
    let s : SearchState := { activeTool := .incumbentM0, obsBudget := 1, discoveryStage := .clueObserved }
    ¬ modelWellFormed malformedEmptyDistModel ∧
    utilitySwitchNowDP malformedEmptyDistModel s 5 .fastGreedyM1 >
      utilityContinueIncumbentDP malformedEmptyDistModel s 5 ∧
    checkSwitchPrecondition malformedEmptyDistModel s 5 .fastGreedyM1 = false ∧
    verifySwitchCertificate malformedEmptyDistModel
      (issueSwitchCertificate malformedEmptyDistModel s 5 .fastGreedyM1) = false := by
  let s : SearchState := { activeTool := .incumbentM0, obsBudget := 1, discoveryStage := .clueObserved }
  refine ⟨?_, by decide, by decide, by decide⟩
  intro hwf
  have hZero : distWeightSum (malformedEmptyDistModel.discoveryDist .incumbentM0 .clueObserved) = 10 :=
    hwf.2.2.2.2 .incumbentM0 .clueObserved
  exact absurd hZero (by decide)

/-- Negative Rejection (6f): Super-stochastic `malformedSuperStochasticModel`
    (`distWeightSum = 20 ≠ 10`) fails closed in BOTH `checkSwitchPrecondition` AND
    `verifySwitchCertificate` via `modelWellFormedB` (even on a state where raw DP
    satisfies `switch > continue`). -/
theorem neg_malformed_super_stochastic_rejected :
    let s : SearchState := { activeTool := .incumbentM0, obsBudget := 0, discoveryStage := .championReady }
    ¬ modelWellFormed malformedSuperStochasticModel ∧
    utilitySwitchNowDP malformedSuperStochasticModel s 3 .metaChampionM2 >
      utilityContinueIncumbentDP malformedSuperStochasticModel s 3 ∧
    checkSwitchPrecondition malformedSuperStochasticModel s 3 .metaChampionM2 = false ∧
    verifySwitchCertificate malformedSuperStochasticModel
      (issueSwitchCertificate malformedSuperStochasticModel s 3 .metaChampionM2) = false := by
  let s : SearchState := { activeTool := .incumbentM0, obsBudget := 0, discoveryStage := .championReady }
  refine ⟨?_, by decide, by decide, by decide⟩
  intro hwf
  have hTwenty : distWeightSum (malformedSuperStochasticModel.discoveryDist .incumbentM0 .clueObserved) = 10 :=
    hwf.2.2.2.2 .incumbentM0 .clueObserved
  exact absurd hTwenty (by decide)

end WrelaTargets.Domains.SwitchUtility
