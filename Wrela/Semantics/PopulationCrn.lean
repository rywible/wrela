/-
  Wrela.Semantics.PopulationCrn: Anonymous ID-free multiset / Chemical Reaction
  Network (CRN) & Population Protocol semantics with exact rational reaction rates,
  general mass-conservation proofs, the exact 4-state Population Protocol Majority
  Consensus model, and adversarial non-conserving cheat rejection.
-/

import Wrela.Semantics

namespace Wrela.Semantics.PopulationCrn

open Wrela.Semantics

/-! ## Anonymous ID-Free Multiset (`Bag`) & CRN Rules -/

/-- Anonymous, ID-free unordered multiset (population bag) over species/state space `S`,
    represented cleanly as an exact multiplicity count function `S → Nat`. -/
structure Bag (S : Type) where
  count : S → Nat

/-- Empty bag (zero agents in every state). -/
def Bag.empty {S : Type} : Bag S := ⟨fun _ => 0⟩

/-- Construct a bag directly from a multiplicity function. -/
def Bag.ofFn {S : Type} (f : S → Nat) : Bag S := ⟨f⟩

@[ext]
theorem Bag.ext {S : Type} {b1 b2 : Bag S} (h : ∀ s : S, b1.count s = b2.count s) : b1 = b2 := by
  cases b1; cases b2
  congr 1
  funext s
  exact h s

/-- Exact multiplicity of species `s` in a reactant or product list `xs`. -/
def listCount {S : Type} [DecidableEq S] : List S → S → Nat
  | [],      _ => 0
  | x :: xs, s => (if x = s then 1 else 0) + listCount xs s

theorem listCount_eq_zero_of_not_mem {S : Type} [DecidableEq S] {xs : List S} {s : S}
    (h : s ∉ xs) : listCount xs s = 0 := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    have hne : x ≠ s := fun heq => h (heq ▸ List.Mem.head rest)
    have hrest : s ∉ rest := fun hmem => h (List.Mem.tail x hmem)
    simp [listCount, hne, ih hrest]

theorem listCount_pos_iff_mem {S : Type} [DecidableEq S] (xs : List S) (s : S) :
    0 < listCount xs s ↔ s ∈ xs := by
  induction xs with
  | nil => simp [listCount]
  | cons x rest ih =>
    unfold listCount
    by_cases hx : x = s
    · subst hx
      simp only [↓reduceIte, List.mem_cons, true_or, iff_true]
      omega
    · simp only [hx, ↓reduceIte, Nat.zero_add, List.mem_cons, Ne.symm hx, false_or]
      exact ih

/-- Stochastic Chemical Reaction Network / Population Protocol interaction rule
    `reactants -> products` firing at exact rational rate `rateNum / rateDen`. -/
structure CrnRule (S : Type) where
  reactants : List S
  products  : List S
  rateNum   : Nat := 1
  rateDen   : Nat := 1
  deriving DecidableEq, BEq, Repr

/-- Exact positive-rate and reactant-multiplicity enablement predicate (propositional). -/
def canApply {S : Type} [DecidableEq S] (r : CrnRule S) (b : Bag S) : Prop :=
  0 < r.rateNum ∧ 0 < r.rateDen ∧
  ∀ s : S, listCount r.reactants s ≤ b.count s

/-- Computable enablement check for `applyRule`. -/
def canApplyBool {S : Type} [DecidableEq S] (r : CrnRule S) (b : Bag S) : Bool :=
  decide (0 < r.rateNum) && decide (0 < r.rateDen) &&
  r.reactants.all (fun s => decide (listCount r.reactants s ≤ b.count s))

theorem canApplyBool_eq_true_iff {S : Type} [DecidableEq S] (r : CrnRule S) (b : Bag S) :
    canApplyBool r b = true ↔ canApply r b := by
  unfold canApplyBool canApply
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨⟨hnum, hden⟩, hall⟩
    refine ⟨hnum, hden, fun s => ?_⟩
    by_cases hmem : s ∈ r.reactants
    · exact hall s hmem
    · rw [listCount_eq_zero_of_not_mem hmem]
      exact Nat.zero_le _
  · rintro ⟨hnum, hden, hall⟩
    exact ⟨⟨hnum, hden⟩, fun s _ => hall s⟩

/-- Apply one CRN reaction rule `r` to anonymous bag `b`, consuming `r.reactants`
    and producing `r.products`. Returns `none` if `r` is not enabled. -/
def applyRule {S : Type} [DecidableEq S] (r : CrnRule S) (b : Bag S) : Option (Bag S) :=
  if canApplyBool r b then
    some ⟨fun s => b.count s - listCount r.reactants s + listCount r.products s⟩
  else
    none

theorem applyRule_eq_some_iff {S : Type} [DecidableEq S] (r : CrnRule S) (b b' : Bag S) :
    applyRule r b = some b' ↔
      canApply r b ∧
      b' = ⟨fun s => b.count s - listCount r.reactants s + listCount r.products s⟩ := by
  unfold applyRule
  cases h : canApplyBool r b with
  | true =>
    have hcan : canApply r b := (canApplyBool_eq_true_iff r b).mp h
    simp only [↓reduceIte, Option.some.injEq]
    exact ⟨fun heq => ⟨hcan, heq.symm⟩, fun ⟨_, heq⟩ => heq.symm⟩
  | false =>
    have hncan : ¬ canApply r b :=
      fun hc => Bool.noConfusion (h.symm.trans ((canApplyBool_eq_true_iff r b).mpr hc))
    simp only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff, not_and]
    intro hc; exact absurd hc hncan

theorem applyRule_eq_none_iff {S : Type} [DecidableEq S] (r : CrnRule S) (b : Bag S) :
    applyRule r b = none ↔ ¬ canApply r b := by
  unfold applyRule
  cases h : canApplyBool r b with
  | true =>
    have hcan : canApply r b := (canApplyBool_eq_true_iff r b).mp h
    simp [hcan]
  | false =>
    have hncan : ¬ canApply r b :=
      fun hc => Bool.noConfusion (h.symm.trans ((canApplyBool_eq_true_iff r b).mpr hc))
    simp [hncan]

/-- Multi-step reachability in a Chemical Reaction Network / Population Protocol. -/
inductive CrnReach {S : Type} [DecidableEq S] (rules : List (CrnRule S)) :
    Bag S → Bag S → Prop where
  | refl (b : Bag S) : CrnReach rules b b
  | step {b1 b2 b3 : Bag S} {r : CrnRule S} :
      r ∈ rules →
      applyRule r b1 = some b2 →
      CrnReach rules b2 b3 →
      CrnReach rules b1 b3

theorem CrnReach.single {S : Type} [DecidableEq S] {rules : List (CrnRule S)}
    {r : CrnRule S} {b1 b2 : Bag S}
    (hr : r ∈ rules) (happ : applyRule r b1 = some b2) :
    CrnReach rules b1 b2 :=
  CrnReach.step hr happ (CrnReach.refl b2)

theorem CrnReach.trans {S : Type} [DecidableEq S] {rules : List (CrnRule S)}
    {b1 b2 b3 : Bag S}
    (h12 : CrnReach rules b1 b2) (h23 : CrnReach rules b2 b3) :
    CrnReach rules b1 b3 := by
  induction h12 with
  | refl _ => exact h23
  | step hr happ _ ih => exact CrnReach.step hr happ (ih h23)

/-- A configuration is terminal (stable) under `rules` when no rule in `rules` can fire. -/
def isTerminal {S : Type} [DecidableEq S] (rules : List (CrnRule S)) (cfg : Bag S) : Prop :=
  ∀ r ∈ rules, applyRule r cfg = none

/-! ## General Finite-Species Mass Conservation -/

/-- Sum of multiplicities across a finite list of distinct species `species`. -/
def bagSum {S : Type} (species : List S) (b : Bag S) : Nat :=
  (species.map b.count).sum

private theorem listCount_sum_over_nodup {S : Type} [DecidableEq S]
    (u xs : List S) (hnodup : u.Nodup) (hsub : ∀ x ∈ xs, x ∈ u) :
    (u.map (listCount xs)).sum = xs.length := by
  induction xs with
  | nil =>
    clear hnodup hsub
    induction u with
    | nil => rfl
    | cons _ rest ih =>
      simp only [List.map_cons, List.sum_cons, listCount, Nat.zero_add]
      exact ih
  | cons x rest ih =>
    have hxMem : x ∈ u := hsub x (List.Mem.head rest)
    have hrestSub : ∀ y ∈ rest, y ∈ u := fun y hy => hsub y (List.Mem.tail x hy)
    have hstep :
        (u.map (fun s => (if x = s then 1 else 0) + listCount rest s)).sum =
        (u.map (fun s => if x = s then 1 else 0)).sum + (u.map (listCount rest)).sum := by
      clear hnodup hsub hxMem hrestSub ih
      induction u with
      | nil => simp
      | cons a as iha =>
        simp only [List.map_cons, List.sum_cons, iha]
        omega
    have hind : (u.map (fun s => if x = s then 1 else 0)).sum = 1 := by
      clear hsub hrestSub ih hstep rest
      induction u with
      | nil => cases hxMem
      | cons a as iha =>
        rw [List.nodup_cons] at hnodup
        rcases hnodup with ⟨haNotIn, hasNodup⟩
        simp only [List.map_cons, List.sum_cons]
        by_cases hxa : x = a
        · subst hxa
          have hrestZero : (as.map (fun s => if x = s then 1 else 0)).sum = 0 := by
            clear hasNodup iha hxMem
            induction as with
            | nil => rfl
            | cons b bs ihb =>
              have hxb : x ≠ b := fun heq => haNotIn (heq ▸ List.Mem.head bs)
              have hnotbs : x ∉ bs := fun hmem => haNotIn (List.Mem.tail b hmem)
              simp [hxb, ihb hnotbs]
          simp [hrestZero]
        · have hxAs : x ∈ as := by
            cases hxMem with
            | head => exact absurd rfl hxa
            | tail _ hm => exact hm
          simp [hxa, iha hasNodup hxAs]
    change (u.map (fun s => (if x = s then 1 else 0) + listCount rest s)).sum = rest.length + 1
    rw [hstep, hind, ih hrestSub]
    omega

private theorem applyRule_bagSum_eq {S : Type} [DecidableEq S]
    (u : List S) (hnodup : u.Nodup) (r : CrnRule S) (b b' : Bag S)
    (hreact : ∀ s ∈ r.reactants, s ∈ u)
    (hprod  : ∀ s ∈ r.products, s ∈ u)
    (hcons  : r.reactants.length = r.products.length)
    (happ   : applyRule r b = some b') :
    bagSum u b' = bagSum u b := by
  have ⟨hcan, hb'⟩ := (applyRule_eq_some_iff r b b').mp happ
  subst hb'
  unfold bagSum
  have hle : ∀ s ∈ u, listCount r.reactants s ≤ b.count s := fun s _ => hcan.2.2 s
  have hsplit :
      (u.map (fun s => b.count s - listCount r.reactants s + listCount r.products s)).sum +
      (u.map (listCount r.reactants)).sum =
      (u.map b.count).sum + (u.map (listCount r.products)).sum := by
    clear hnodup hreact hprod hcons hcan happ
    induction u with
    | nil => simp
    | cons a as iha =>
      have ha : listCount r.reactants a ≤ b.count a := hle a (List.Mem.head as)
      have has : ∀ s ∈ as, listCount r.reactants s ≤ b.count s :=
        fun s hs => hle s (List.Mem.tail a hs)
      have hrec := iha has
      simp only [List.map_cons, List.sum_cons]
      omega
  have hrSum := listCount_sum_over_nodup u r.reactants hnodup hreact
  have hpSum := listCount_sum_over_nodup u r.products hnodup hprod
  dsimp only
  omega

/-- General multi-step mass conservation for any finite-species CRN whose rules all conserve
    agent count (`r.reactants.length = r.products.length`). -/
theorem crn_mass_conserved {S : Type} [DecidableEq S]
    (u : List S) (hnodup : u.Nodup) (rules : List (CrnRule S))
    (hvalid : ∀ r ∈ rules,
      (∀ s ∈ r.reactants, s ∈ u) ∧
      (∀ s ∈ r.products, s ∈ u) ∧
      r.reactants.length = r.products.length)
    {b0 b1 : Bag S} (hreach : CrnReach rules b0 b1) :
    bagSum u b1 = bagSum u b0 := by
  induction hreach with
  | refl _ => rfl
  | step hr happ _ ih =>
    have ⟨hre, hpr, hlen⟩ := hvalid _ hr
    rw [ih, applyRule_bagSum_eq u hnodup _ _ _ hre hpr hlen happ]

/-! ## Exact 4-State Population Protocol Majority Consensus -/

/-- Four-state Population Protocol Majority Consensus agent states:
    - `A`: active opinion 1
    - `B`: active opinion 0
    - `a`: passive opinion 1
    - `b`: passive opinion 0 -/
inductive MajState where
  | A | B | a | b
  deriving DecidableEq, BEq, Repr

/-- Total agent population across all four states. -/
def totalAgents (cfg : Bag MajState) : Nat :=
  cfg.count .A + cfg.count .B + cfg.count .a + cfg.count .b

/-- Signed majority margin `count A - count B`. -/
def majMargin (cfg : Bag MajState) : Int :=
  (cfg.count .A : Int) - (cfg.count .B : Int)

/-- Rule 1 (`A + B -> a + b`): opposing active agents cancel into passive agents. -/
def majRuleCancel : CrnRule MajState :=
  { reactants := [.A, .B], products := [.a, .b], rateNum := 1, rateDen := 1 }

/-- Rule 2 (`A + b -> A + a`): active 1 converts passive 0 to passive 1. -/
def majRuleConv1 : CrnRule MajState :=
  { reactants := [.A, .b], products := [.A, .a], rateNum := 1, rateDen := 1 }

/-- Rule 3 (`B + a -> B + b`): active 0 converts passive 1 to passive 0. -/
def majRuleConv0 : CrnRule MajState :=
  { reactants := [.B, .a], products := [.B, .b], rateNum := 1, rateDen := 1 }

/-- Complete 4-state Population Protocol Majority Consensus reaction network. -/
def majorityRules : List (CrnRule MajState) :=
  [majRuleCancel, majRuleConv1, majRuleConv0]

/-! ### Exact Single-Step Reaction Characterization -/

private theorem majStep_cancel {cfg cfg' : Bag MajState}
    (happ : applyRule majRuleCancel cfg = some cfg') :
    1 ≤ cfg.count .A ∧ 1 ≤ cfg.count .B ∧
    cfg'.count .A = cfg.count .A - 1 ∧
    cfg'.count .B = cfg.count .B - 1 ∧
    cfg'.count .a = cfg.count .a + 1 ∧
    cfg'.count .b = cfg.count .b + 1 := by
  have ⟨hcan, heq⟩ := (applyRule_eq_some_iff majRuleCancel cfg cfg').mp happ
  have hA : 1 ≤ cfg.count .A := hcan.2.2 .A
  have hB : 1 ≤ cfg.count .B := hcan.2.2 .B
  subst heq
  refine ⟨hA, hB, ?_, ?_, ?_, ?_⟩ <;> simp [majRuleCancel, listCount]

private theorem majStep_conv1 {cfg cfg' : Bag MajState}
    (happ : applyRule majRuleConv1 cfg = some cfg') :
    1 ≤ cfg.count .A ∧ 1 ≤ cfg.count .b ∧
    cfg'.count .A = cfg.count .A ∧
    cfg'.count .B = cfg.count .B ∧
    cfg'.count .a = cfg.count .a + 1 ∧
    cfg'.count .b = cfg.count .b - 1 := by
  have ⟨hcan, heq⟩ := (applyRule_eq_some_iff majRuleConv1 cfg cfg').mp happ
  have hA : 1 ≤ cfg.count .A := hcan.2.2 .A
  have hb : 1 ≤ cfg.count .b := hcan.2.2 .b
  subst heq
  refine ⟨hA, hb, ?_, ?_, ?_, ?_⟩ <;> simp [majRuleConv1, listCount] <;> omega

private theorem majStep_conv0 {cfg cfg' : Bag MajState}
    (happ : applyRule majRuleConv0 cfg = some cfg') :
    1 ≤ cfg.count .B ∧ 1 ≤ cfg.count .a ∧
    cfg'.count .A = cfg.count .A ∧
    cfg'.count .B = cfg.count .B ∧
    cfg'.count .a = cfg.count .a - 1 ∧
    cfg'.count .b = cfg.count .b + 1 := by
  have ⟨hcan, heq⟩ := (applyRule_eq_some_iff majRuleConv0 cfg cfg').mp happ
  have hB : 1 ≤ cfg.count .B := hcan.2.2 .B
  have ha : 1 ≤ cfg.count .a := hcan.2.2 .a
  subst heq
  refine ⟨hB, ha, ?_, ?_, ?_, ?_⟩ <;> simp [majRuleConv0, listCount] <;> omega

/-- Every rule in `majorityRules` is non-trivial: whenever it fires, the post-bag strictly differs. -/
theorem majorityRules_nontrivial {r : CrnRule MajState} {cfg cfg' : Bag MajState}
    (hr : r ∈ majorityRules) (happ : applyRule r cfg = some cfg') :
    cfg' ≠ cfg := by
  intro heq
  simp only [majorityRules, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · have h := majStep_cancel happ
    have hA := congrArg (fun b => b.count .A) heq
    omega
  · have h := majStep_conv1 happ
    have ha := congrArg (fun b => b.count .a) heq
    omega
  · have h := majStep_conv0 happ
    have hb := congrArg (fun b => b.count .b) heq
    omega

/-! ### Main Majority Consensus Verification Theorems -/

/-- **Population Mass Conservation Theorem:**
    Total agent count `totalAgents` is strictly invariant across all multi-step executions
    of the 4-state Population Protocol Majority Consensus network. -/
theorem population_mass_conserved {cfg0 cfg1 : Bag MajState}
    (hreach : CrnReach majorityRules cfg0 cfg1) :
    totalAgents cfg1 = totalAgents cfg0 := by
  induction hreach with
  | refl _ => rfl
  | step hr happ _ ih =>
    rw [ih]
    unfold totalAgents
    simp only [majorityRules, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · have h := majStep_cancel happ; omega
    · have h := majStep_conv1 happ; omega
    · have h := majStep_conv0 happ; omega

/-- **Majority Margin Invariant Theorem (exact signed integer form):**
    The active opinion margin `(count A : Int) - (count B : Int)` is strictly invariant
    across all multi-step executions of `majorityRules`. -/
theorem majority_margin_invariant {cfg0 cfg1 : Bag MajState}
    (hreach : CrnReach majorityRules cfg0 cfg1) :
    (cfg1.count .A : Int) - (cfg1.count .B : Int) =
      (cfg0.count .A : Int) - (cfg0.count .B : Int) := by
  induction hreach with
  | refl _ => rfl
  | step hr happ _ ih =>
    rw [ih]
    simp only [majorityRules, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · have h := majStep_cancel happ; omega
    · have h := majStep_conv1 happ; omega
    · have h := majStep_conv0 happ; omega

/-- Natural-number corollary of `majority_margin_invariant`. -/
theorem majority_margin_nat_invariant {cfg0 cfg1 : Bag MajState}
    (hreach : CrnReach majorityRules cfg0 cfg1) :
    cfg1.count .A - cfg1.count .B = cfg0.count .A - cfg0.count .B := by
  have h := majority_margin_invariant hreach
  omega

/-- **Majority Consensus Soundness Theorem (Opinion 1):**
    Any terminal stable configuration reachable from an initial configuration with
    strict majority `count A > count B` has `count B = 0 ∧ count b = 0` (100% unanimous
    consensus on opinion 1!). -/
theorem majority_consensus_sound {cfg0 cfg : Bag MajState}
    (hreach : CrnReach majorityRules cfg0 cfg)
    (hmaj : cfg0.count .B < cfg0.count .A)
    (hterm : isTerminal majorityRules cfg) :
    cfg.count .B = 0 ∧ cfg.count .b = 0 := by
  have hmargin := majority_margin_invariant hreach
  have hApos : 1 ≤ cfg.count .A := by omega
  have hnoCancel : ¬ canApply majRuleCancel cfg :=
    (applyRule_eq_none_iff majRuleCancel cfg).mp
      (hterm majRuleCancel (by simp [majorityRules]))
  have hnoConv1 : ¬ canApply majRuleConv1 cfg :=
    (applyRule_eq_none_iff majRuleConv1 cfg).mp
      (hterm majRuleConv1 (by simp [majorityRules]))
  have hB0 : cfg.count .B = 0 := by
    by_cases hB : cfg.count .B = 0
    · exact hB
    · exfalso
      apply hnoCancel
      refine ⟨by decide, by decide, fun s => ?_⟩
      cases s <;> simp [majRuleCancel, listCount] <;> omega
  have hb0 : cfg.count .b = 0 := by
    by_cases hb : cfg.count .b = 0
    · exact hb
    · exfalso
      apply hnoConv1
      refine ⟨by decide, by decide, fun s => ?_⟩
      cases s <;> simp [majRuleConv1, listCount] <;> omega
  exact ⟨hB0, hb0⟩

/-- Symmetric soundness theorem (Opinion 0): any terminal stable configuration reachable from
    an initial configuration with `count B > count A` has `count A = 0 ∧ count a = 0`. -/
theorem majority_consensus_sound_zero {cfg0 cfg : Bag MajState}
    (hreach : CrnReach majorityRules cfg0 cfg)
    (hmaj : cfg0.count .A < cfg0.count .B)
    (hterm : isTerminal majorityRules cfg) :
    cfg.count .A = 0 ∧ cfg.count .a = 0 := by
  have hmargin := majority_margin_invariant hreach
  have hBpos : 1 ≤ cfg.count .B := by omega
  have hnoCancel : ¬ canApply majRuleCancel cfg :=
    (applyRule_eq_none_iff majRuleCancel cfg).mp
      (hterm majRuleCancel (by simp [majorityRules]))
  have hnoConv0 : ¬ canApply majRuleConv0 cfg :=
    (applyRule_eq_none_iff majRuleConv0 cfg).mp
      (hterm majRuleConv0 (by simp [majorityRules]))
  have hA0 : cfg.count .A = 0 := by
    by_cases hA : cfg.count .A = 0
    · exact hA
    · exfalso
      apply hnoCancel
      refine ⟨by decide, by decide, fun s => ?_⟩
      cases s <;> simp [majRuleCancel, listCount] <;> omega
  have ha0 : cfg.count .a = 0 := by
    by_cases ha : cfg.count .a = 0
    · exact ha
    · exfalso
      apply hnoConv0
      refine ⟨by decide, by decide, fun s => ?_⟩
      cases s <;> simp [majRuleConv0, listCount] <;> omega
  exact ⟨hA0, ha0⟩

/-- Unanimity corollary: in a terminal configuration with initial `count A > count B`,
    every single agent in the conserved population holds opinion 1 (`A` or `a`). -/
theorem majority_consensus_unanimous {cfg0 cfg : Bag MajState}
    (hreach : CrnReach majorityRules cfg0 cfg)
    (hmaj : cfg0.count .B < cfg0.count .A)
    (hterm : isTerminal majorityRules cfg) :
    cfg.count .A + cfg.count .a = totalAgents cfg0 := by
  have hmass := population_mass_conserved hreach
  have ⟨hB0, hb0⟩ := majority_consensus_sound hreach hmaj hterm
  unfold totalAgents at hmass ⊢
  omega

/-- Constructive convergence witness: from any configuration with `count A > count B`,
    there exists a finite reachable terminal configuration with unanimous opinion 1. -/
theorem majority_consensus_reachable (cfg0 : Bag MajState)
    (hmaj : cfg0.count .B < cfg0.count .A) :
    ∃ cfg : Bag MajState,
      CrnReach majorityRules cfg0 cfg ∧
      isTerminal majorityRules cfg ∧
      cfg.count .B = 0 ∧ cfg.count .b = 0 := by
  -- Phase 1: repeatedly fire `majRuleCancel` until `count B = 0`.
  have hphase1 : ∀ n : Nat, ∀ c : Bag MajState,
      c.count .B = n → c.count .B < c.count .A →
      ∃ c1 : Bag MajState, CrnReach majorityRules c c1 ∧ c1.count .B = 0 ∧ 1 ≤ c1.count .A := by
    intro n
    induction n with
    | zero =>
      intro c hB hlt
      exact ⟨c, CrnReach.refl c, hB, by omega⟩
    | succ k ih =>
      intro c hB hlt
      have hcan : canApply majRuleCancel c := by
        refine ⟨by decide, by decide, fun s => ?_⟩
        cases s <;> simp [majRuleCancel, listCount] <;> omega
      let cNext : Bag MajState :=
        ⟨fun s => c.count s - listCount majRuleCancel.reactants s + listCount majRuleCancel.products s⟩
      have happ : applyRule majRuleCancel c = some cNext :=
        (applyRule_eq_some_iff majRuleCancel c cNext).mpr ⟨hcan, rfl⟩
      have hst := majStep_cancel happ
      have ⟨c1, hr1, hB1, hA1⟩ := ih cNext (by omega) (by omega)
      exact ⟨c1, CrnReach.step (by simp [majorityRules]) happ hr1, hB1, hA1⟩
  -- Phase 2: with `count B = 0` and `1 ≤ count A`, repeatedly fire `majRuleConv1` until `count b = 0`.
  have hphase2 : ∀ m : Nat, ∀ c : Bag MajState,
      c.count .b = m → c.count .B = 0 → 1 ≤ c.count .A →
      ∃ c2 : Bag MajState, CrnReach majorityRules c c2 ∧ c2.count .B = 0 ∧ c2.count .b = 0 := by
    intro m
    induction m with
    | zero =>
      intro c hb hB _
      exact ⟨c, CrnReach.refl c, hB, hb⟩
    | succ k ih =>
      intro c hb hB hA
      have hcan : canApply majRuleConv1 c := by
        refine ⟨by decide, by decide, fun s => ?_⟩
        cases s <;> simp [majRuleConv1, listCount] <;> omega
      let cNext : Bag MajState :=
        ⟨fun s => c.count s - listCount majRuleConv1.reactants s + listCount majRuleConv1.products s⟩
      have happ : applyRule majRuleConv1 c = some cNext :=
        (applyRule_eq_some_iff majRuleConv1 c cNext).mpr ⟨hcan, rfl⟩
      have hst := majStep_conv1 happ
      have ⟨c2, hr2, hB2, hb2⟩ := ih cNext (by omega) (by omega) (by omega)
      exact ⟨c2, CrnReach.step (by simp [majorityRules]) happ hr2, hB2, hb2⟩
  rcases hphase1 (cfg0.count .B) cfg0 rfl hmaj with ⟨c1, hr1, hB1, hA1⟩
  rcases hphase2 (c1.count .b) c1 rfl hB1 hA1 with ⟨c2, hr2, hB2, hb2⟩
  have hterm : isTerminal majorityRules c2 := by
    intro r hr
    rw [applyRule_eq_none_iff]
    simp only [majorityRules, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · intro hcan
      have := hcan.2.2 .B
      simp [majRuleCancel, listCount] at this
      omega
    · intro hcan
      have := hcan.2.2 .b
      simp [majRuleConv1, listCount] at this
      omega
    · intro hcan
      have := hcan.2.2 .B
      simp [majRuleConv0, listCount] at this
      omega
  exact ⟨c2, hr1.trans hr2, hterm, hB2, hb2⟩

/-! ## Adversarial Anti-Cheat Theorems -/

/-- Adversarial mass-violating cheat rule (`A -> A + A`): creates agents from nothing. -/
def cheatRuleSpawn : CrnRule MajState :=
  { reactants := [.A], products := [.A, .A], rateNum := 1, rateDen := 1 }

/-- **Non-Conserving Cheat Failure Theorem:**
    A rule violating reactant/product mass conservation (`A -> A + A`) strictly breaks
    `population_mass_conserved`, producing a reachable configuration with altered `totalAgents`. -/
theorem non_conserving_cheat_fails :
    ∃ (cfg0 cfg1 : Bag MajState),
      CrnReach [cheatRuleSpawn] cfg0 cfg1 ∧
      totalAgents cfg1 ≠ totalAgents cfg0 := by
  let cfg0 : Bag MajState := ⟨fun s => match s with | .A => 1 | _ => 0⟩
  have hcan : canApply cheatRuleSpawn cfg0 := by
    refine ⟨by decide, by decide, fun s => ?_⟩
    cases s <;> simp [cheatRuleSpawn, listCount, cfg0]
  let cfg1 : Bag MajState :=
    ⟨fun s => cfg0.count s - listCount cheatRuleSpawn.reactants s +
              listCount cheatRuleSpawn.products s⟩
  have happ : applyRule cheatRuleSpawn cfg0 = some cfg1 :=
    (applyRule_eq_some_iff cheatRuleSpawn cfg0 cfg1).mpr ⟨hcan, rfl⟩
  refine ⟨cfg0, cfg1, CrnReach.single (List.Mem.head []) happ, ?_⟩
  simp [totalAgents, cfg0, cfg1, cheatRuleSpawn, listCount]

/-- Adversarial consequence: adding the mass-violating cheat rule `cheatRuleSpawn` to
    `majorityRules` breaks majority consensus soundness, allowing a strict minority
    (`count A = 1 < count B = 2`) to forge a unanimous `A`-consensus! -/
theorem non_conserving_cheat_breaks_majority :
    ∃ (cfg0 cfgBad : Bag MajState),
      cfg0.count .A < cfg0.count .B ∧
      CrnReach (cheatRuleSpawn :: majorityRules) cfg0 cfgBad ∧
      isTerminal majorityRules cfgBad ∧
      cfgBad.count .B = 0 ∧ cfgBad.count .b = 0 := by
  let cfg0 : Bag MajState := ⟨fun s => match s with | .A => 1 | .B => 2 | _ => 0⟩
  have hcan1 : canApply cheatRuleSpawn cfg0 := by
    refine ⟨by decide, by decide, fun s => ?_⟩
    cases s <;> simp [cheatRuleSpawn, listCount, cfg0]
  let c1 : Bag MajState :=
    ⟨fun s => cfg0.count s - listCount cheatRuleSpawn.reactants s +
              listCount cheatRuleSpawn.products s⟩
  have happ1 : applyRule cheatRuleSpawn cfg0 = some c1 :=
    (applyRule_eq_some_iff cheatRuleSpawn cfg0 c1).mpr ⟨hcan1, rfl⟩
  have hcan2 : canApply cheatRuleSpawn c1 := by
    refine ⟨by decide, by decide, fun s => ?_⟩
    cases s <;> simp [cheatRuleSpawn, listCount, c1, cfg0]
  let c2 : Bag MajState :=
    ⟨fun s => c1.count s - listCount cheatRuleSpawn.reactants s +
              listCount cheatRuleSpawn.products s⟩
  have happ2 : applyRule cheatRuleSpawn c1 = some c2 :=
    (applyRule_eq_some_iff cheatRuleSpawn c1 c2).mpr ⟨hcan2, rfl⟩
  have hmaj2 : c2.count .B < c2.count .A := by
    simp [c2, c1, cfg0, cheatRuleSpawn, listCount]
  rcases majority_consensus_reachable c2 hmaj2 with ⟨cfgBad, hreachMaj, hterm, hB0, hb0⟩
  have hlift : ∀ {x y : Bag MajState},
      CrnReach majorityRules x y → CrnReach (cheatRuleSpawn :: majorityRules) x y := by
    intro x y hr
    induction hr with
    | refl _ => exact CrnReach.refl _
    | step hmem happ _ ih =>
      exact CrnReach.step (List.Mem.tail cheatRuleSpawn hmem) happ ih
  have hreachBad : CrnReach (cheatRuleSpawn :: majorityRules) cfg0 cfgBad :=
    CrnReach.step (List.Mem.head majorityRules) happ1
      (CrnReach.step (List.Mem.head majorityRules) happ2 (hlift hreachMaj))
  exact ⟨cfg0, cfgBad, by simp [cfg0], hreachBad, hterm, hB0, hb0⟩

end Wrela.Semantics.PopulationCrn
