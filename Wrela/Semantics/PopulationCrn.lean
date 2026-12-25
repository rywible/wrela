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

/-! ## General Weighted Stoichiometric Conservation -/

/-- Weighted stoichiometric mass `∑_{s ∈ species} w(s) · b.count(s)` across a finite list of species. -/
def bagWeight {S : Type} (w : S → Nat) (species : List S) (b : Bag S) : Nat :=
  (species.map (fun s => w s * b.count s)).sum

/-- Unweighted sum of multiplicities across a finite list of distinct species `species`. -/
def bagSum {S : Type} (species : List S) (b : Bag S) : Nat :=
  (species.map b.count).sum

theorem bagSum_eq_bagWeight_one {S : Type} (species : List S) (b : Bag S) :
    bagSum species b = bagWeight (fun _ => 1) species b := by
  unfold bagSum bagWeight
  induction species with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.map_cons, List.sum_cons, Nat.one_mul, ih]

private theorem listCount_weight_sum_over_nodup {S : Type} [DecidableEq S]
    (w : S → Nat) (u xs : List S) (hnodup : u.Nodup) (hsub : ∀ x ∈ xs, x ∈ u) :
    (u.map (fun s => w s * listCount xs s)).sum = (xs.map w).sum := by
  induction xs with
  | nil =>
    clear hnodup hsub
    induction u with
    | nil => rfl
    | cons _ rest ih =>
      simp only [List.map_cons, List.sum_cons, listCount, Nat.mul_zero, Nat.zero_add]
      exact ih
  | cons x rest ih =>
    have hxMem : x ∈ u := hsub x (List.Mem.head rest)
    have hrestSub : ∀ y ∈ rest, y ∈ u := fun y hy => hsub y (List.Mem.tail x hy)
    have hstep :
        (u.map (fun s => w s * ((if x = s then 1 else 0) + listCount rest s))).sum =
        (u.map (fun s => if x = s then w s else 0)).sum +
        (u.map (fun s => w s * listCount rest s)).sum := by
      clear hnodup hsub hxMem hrestSub ih
      induction u with
      | nil => simp
      | cons a as iha =>
        simp only [List.map_cons, List.sum_cons, iha]
        by_cases hxa : x = a
        · simp [hxa, Nat.mul_add]
          omega
        · simp [hxa]
          omega
    have hind : (u.map (fun s => if x = s then w s else 0)).sum = w x := by
      clear hsub hrestSub ih hstep rest
      induction u with
      | nil => cases hxMem
      | cons a as iha =>
        rw [List.nodup_cons] at hnodup
        rcases hnodup with ⟨haNotIn, hasNodup⟩
        simp only [List.map_cons, List.sum_cons]
        by_cases hxa : x = a
        · subst hxa
          have hrestZero : (as.map (fun s => if x = s then w s else 0)).sum = 0 := by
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
    change (u.map (fun s => w s * ((if x = s then 1 else 0) + listCount rest s))).sum =
      w x + (rest.map w).sum
    rw [hstep, hind, ih hrestSub]

private theorem applyRule_bagWeight_eq {S : Type} [DecidableEq S]
    (w : S → Nat) (u : List S) (hnodup : u.Nodup) (r : CrnRule S) (b b' : Bag S)
    (hreact : ∀ s ∈ r.reactants, s ∈ u)
    (hprod  : ∀ s ∈ r.products, s ∈ u)
    (hcons  : (r.reactants.map w).sum = (r.products.map w).sum)
    (happ   : applyRule r b = some b') :
    bagWeight w u b' = bagWeight w u b := by
  have ⟨hcan, hb'⟩ := (applyRule_eq_some_iff r b b').mp happ
  subst hb'
  unfold bagWeight
  have hle : ∀ s ∈ u, listCount r.reactants s ≤ b.count s := fun s _ => hcan.2.2 s
  have hsplit :
      (u.map (fun s => w s * (b.count s - listCount r.reactants s + listCount r.products s))).sum +
      (u.map (fun s => w s * listCount r.reactants s)).sum =
      (u.map (fun s => w s * b.count s)).sum +
      (u.map (fun s => w s * listCount r.products s)).sum := by
    clear hnodup hreact hprod hcons hcan happ
    induction u with
    | nil => simp
    | cons a as iha =>
      have ha : listCount r.reactants a ≤ b.count a := hle a (List.Mem.head as)
      have has : ∀ s ∈ as, listCount r.reactants s ≤ b.count s :=
        fun s hs => hle s (List.Mem.tail a hs)
      have hrec := iha has
      simp only [List.map_cons, List.sum_cons]
      have hwa : w a * (b.count a - listCount r.reactants a + listCount r.products a) +
                 w a * listCount r.reactants a =
                 w a * b.count a + w a * listCount r.products a := by
        rw [Nat.mul_add, Nat.add_assoc, Nat.add_comm (w a * listCount r.products a),
            ← Nat.add_assoc, ← Nat.mul_add, Nat.sub_add_cancel ha]
      omega
  have hrSum := listCount_weight_sum_over_nodup w u r.reactants hnodup hreact
  have hpSum := listCount_weight_sum_over_nodup w u r.products hnodup hprod
  dsimp only
  omega

/-- **General Weighted Stoichiometric Conservation Theorem (`crn_weighted_mass_conserved`):**
    For ANY species weight function `w : S → Nat` (e.g., atomic mass, charge, or unit count)
    and ANY finite-species CRN whose rules satisfy `(r.reactants.map w).sum = (r.products.map w).sum`,
    weighted total mass `bagWeight w u b` is strictly conserved across all multi-step executions. -/
theorem crn_weighted_mass_conserved {S : Type} [DecidableEq S]
    (w : S → Nat) (u : List S) (hnodup : u.Nodup) (rules : List (CrnRule S))
    (hvalid : ∀ r ∈ rules,
      (∀ s ∈ r.reactants, s ∈ u) ∧
      (∀ s ∈ r.products, s ∈ u) ∧
      (r.reactants.map w).sum = (r.products.map w).sum)
    {b0 b1 : Bag S} (hreach : CrnReach rules b0 b1) :
    bagWeight w u b1 = bagWeight w u b0 := by
  induction hreach with
  | refl _ => rfl
  | step hr happ _ ih =>
    have ⟨hre, hpr, hwt⟩ := hvalid _ hr
    rw [ih, applyRule_bagWeight_eq w u hnodup _ _ _ hre hpr hwt happ]

/-- Unit-weight corollary (`crn_mass_conserved`): particle count `bagSum u b` is strictly
    conserved whenever every rule satisfies `r.reactants.length = r.products.length`. -/
theorem crn_mass_conserved {S : Type} [DecidableEq S]
    (u : List S) (hnodup : u.Nodup) (rules : List (CrnRule S))
    (hvalid : ∀ r ∈ rules,
      (∀ s ∈ r.reactants, s ∈ u) ∧
      (∀ s ∈ r.products, s ∈ u) ∧
      r.reactants.length = r.products.length)
    {b0 b1 : Bag S} (hreach : CrnReach rules b0 b1) :
    bagSum u b1 = bagSum u b0 := by
  have hsum1 : ∀ xs : List S, (xs.map (fun _ => 1)).sum = xs.length := by
    intro xs; induction xs with
    | nil => rfl
    | cons _ rest ih => simp [ih]; omega
  rw [bagSum_eq_bagWeight_one, bagSum_eq_bagWeight_one]
  apply crn_weighted_mass_conserved (fun _ => 1) u hnodup rules _ hreach
  intro r hr
  have ⟨hre, hpr, hlen⟩ := hvalid r hr
  refine ⟨hre, hpr, ?_⟩
  rw [hsum1, hsum1, hlen]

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

/-! ## Strong Fairness (`FairTrace`) & Fair Convergence (Eliminating `(A, B, a, b)` Livelock) -/

/-- An infinite CRN execution trace `trace : Nat → Bag S`: at every step `t`, either an
    enabled rule in `rules` fires, or `trace t` is terminal and stutters in place. -/
def IsCrnTrace {S : Type} [DecidableEq S] (rules : List (CrnRule S))
    (trace : Nat → Bag S) : Prop :=
  ∀ t : Nat,
    (∃ r ∈ rules, applyRule r (trace t) = some (trace (t + 1))) ∨
    (isTerminal rules (trace t) ∧ trace (t + 1) = trace t)

/-- Strong fairness predicate (`FairTrace`):
    every rule `r ∈ rules` that is enabled infinitely often along `trace`
    must fire infinitely often along `trace`. -/
def FairTrace {S : Type} [DecidableEq S] (rules : List (CrnRule S))
    (trace : Nat → Bag S) : Prop :=
  IsCrnTrace rules trace ∧
  ∀ r ∈ rules,
    (∀ k : Nat, ∃ t, k ≤ t ∧ canApply r (trace t)) →
    (∀ k : Nat, ∃ t, k ≤ t ∧ applyRule r (trace t) = some (trace (t + 1)))

/-- Every state along an `IsCrnTrace` is reachable from `trace 0`. -/
theorem isCrnTrace_reach {S : Type} [DecidableEq S] {rules : List (CrnRule S)}
    {trace : Nat → Bag S} (htr : IsCrnTrace rules trace) :
    ∀ t : Nat, CrnReach rules (trace 0) (trace t)
  | 0 => CrnReach.refl (trace 0)
  | t + 1 => by
    have hprev := isCrnTrace_reach htr t
    rcases htr t with ⟨r, hr, happ⟩ | ⟨_, heq⟩
    · exact hprev.trans (CrnReach.single hr happ)
    · rw [heq]; exact hprev

/-- Once an `IsCrnTrace` reaches a terminal configuration at time `T`, it remains fixed
    at that terminal configuration forever (`∀ t ≥ T, trace t = trace T`). -/
theorem isCrnTrace_terminal_stays {S : Type} [DecidableEq S] {rules : List (CrnRule S)}
    {trace : Nat → Bag S} (htr : IsCrnTrace rules trace)
    {T : Nat} (hterm : isTerminal rules (trace T)) :
    ∀ t : Nat, T ≤ t → trace t = trace T := by
  intro t hle
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction d with
  | zero => simp
  | succ k ih =>
    have hprev : trace (T + k) = trace T := ih (by omega)
    have hstep := htr (T + k)
    rw [hprev] at hstep
    rcases hstep with ⟨r, hr, happ⟩ | ⟨_, heq⟩
    · have hnone := hterm r hr
      rw [hnone] at happ; cases happ
    · simpa [Nat.add_assoc] using heq

private theorem majority_trace_B_noninc {trace : Nat → Bag MajState}
    (htr : IsCrnTrace majorityRules trace) :
    ∀ k t : Nat, k ≤ t → (trace t).count .B ≤ (trace k).count .B := by
  intro k t hle
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction d with
  | zero => exact Nat.le_refl _
  | succ m ih =>
    have hprev := ih (by omega)
    have hstep_le : (trace (k + m + 1)).count .B ≤ (trace (k + m)).count .B := by
      rcases htr (k + m) with ⟨r, hr, happ⟩ | ⟨_, heq⟩
      · simp only [majorityRules, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · have h := majStep_cancel happ; omega
        · have h := majStep_conv1 happ; omega
        · have h := majStep_conv0 happ; omega
      · rw [heq]; exact Nat.le_refl _
    have : k + (m + 1) = k + m + 1 := by omega
    rw [this]; omega

private theorem majority_trace_b_noninc_of_B_zero {trace : Nat → Bag MajState}
    (htr : IsCrnTrace majorityRules trace) {T1 : Nat} (hB0 : (trace T1).count .B = 0) :
    ∀ k t : Nat, T1 ≤ k → k ≤ t → (trace t).count .b ≤ (trace k).count .b := by
  intro k t hT1 hle
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction d with
  | zero => exact Nat.le_refl _
  | succ m ih =>
    have hprev := ih (by omega)
    have hBkm : (trace (k + m)).count .B = 0 := by
      have hleB := majority_trace_B_noninc htr T1 (k + m) (by omega)
      omega
    have hstep_le : (trace (k + m + 1)).count .b ≤ (trace (k + m)).count .b := by
      rcases htr (k + m) with ⟨r, hr, happ⟩ | ⟨_, heq⟩
      · simp only [majorityRules, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · have h := majStep_cancel happ; omega
        · have h := majStep_conv1 happ; omega
        · have h := majStep_conv0 happ; omega
      · rw [heq]; exact Nat.le_refl _
    have : k + (m + 1) = k + m + 1 := by omega
    rw [this]; omega

/-- **Fair Convergence Theorem for 4-State Population Protocol Majority Consensus:**
    Under strong fairness (`FairTrace majorityRules trace`), EVERY infinite execution
    starting from ANY configuration `cfg0` with `cfg0.count .B < cfg0.count .A`
    eventually reaches a permanent terminal consensus state (`count B = 0 ∧ count b = 0`,
    100% unanimous opinion 1), completely eliminating the `(A, B, a, b)` livelock! -/
theorem majority_fair_convergence {cfg0 : Bag MajState} {trace : Nat → Bag MajState}
    (hinit : trace 0 = cfg0)
    (hmaj : cfg0.count .B < cfg0.count .A)
    (hfair : FairTrace majorityRules trace) :
    ∃ T : Nat, ∀ t : Nat, T ≤ t →
      isTerminal majorityRules (trace t) ∧
      (trace t).count .B = 0 ∧
      (trace t).count .b = 0 ∧
      (trace t).count .A + (trace t).count .a = totalAgents cfg0 := by
  rcases hfair with ⟨htr, hstrong⟩
  have hApos : ∀ t : Nat, 1 ≤ (trace t).count .A := by
    intro t
    have hreach := isCrnTrace_reach htr t
    rw [hinit] at hreach
    have hm := majority_margin_invariant hreach
    omega
  -- Phase 1: Strong fairness on `majRuleCancel` drives `count B` down to `0`.
  have hphase1 : ∀ m : Nat, ∀ k : Nat, (trace k).count .B ≤ m →
      ∃ T1 : Nat, k ≤ T1 ∧ (trace T1).count .B = 0 := by
    intro m
    induction m with
    | zero =>
      intro k hle
      exact ⟨k, Nat.le_refl k, by omega⟩
    | succ m' ih =>
      intro k hle
      by_cases hzero : ∃ T1 : Nat, k ≤ T1 ∧ (trace T1).count .B = 0
      · exact hzero
      · have hBpos : ∀ t : Nat, k ≤ t → 1 ≤ (trace t).count .B := by
          intro t hkt
          by_cases hz : (trace t).count .B = 0
          · exact absurd ⟨t, hkt, hz⟩ hzero
          · omega
        have hio : ∀ j : Nat, ∃ t : Nat, j ≤ t ∧ canApply majRuleCancel (trace t) := by
          intro j
          refine ⟨max j k, Nat.le_max_left j k, by decide, by decide, fun s => ?_⟩
          have hA := hApos (max j k)
          have hB := hBpos (max j k) (Nat.le_max_right j k)
          cases s <;> simp [majRuleCancel, listCount] <;> omega
        rcases hstrong majRuleCancel (by simp [majorityRules]) hio k with ⟨t, hkt, hfire⟩
        have hst := majStep_cancel hfire
        have hBt : (trace t).count .B ≤ m' + 1 :=
          Nat.le_trans (majority_trace_B_noninc htr k t hkt) hle
        have hBnext : (trace (t + 1)).count .B ≤ m' := by omega
        rcases ih (t + 1) hBnext with ⟨T1, hT1, hBT1⟩
        exact ⟨T1, by omega, hBT1⟩
  rcases hphase1 ((trace 0).count .B) 0 (Nat.le_refl _) with ⟨T1, _, hBT1⟩
  have hBzeroAfter : ∀ t : Nat, T1 ≤ t → (trace t).count .B = 0 := by
    intro t hle
    have := majority_trace_B_noninc htr T1 t hle
    omega
  -- Phase 2: With `count B = 0` permanently, strong fairness on `majRuleConv1` drives `count b` to `0`.
  have hphase2 : ∀ m : Nat, ∀ k : Nat, T1 ≤ k → (trace k).count .b ≤ m →
      ∃ T2 : Nat, k ≤ T2 ∧ (trace T2).count .b = 0 := by
    intro m
    induction m with
    | zero =>
      intro k _ hle
      exact ⟨k, Nat.le_refl k, by omega⟩
    | succ m' ih =>
      intro k hkT1 hle
      by_cases hzero : ∃ T2 : Nat, k ≤ T2 ∧ (trace T2).count .b = 0
      · exact hzero
      · have hbpos : ∀ t : Nat, k ≤ t → 1 ≤ (trace t).count .b := by
          intro t hkt
          by_cases hz : (trace t).count .b = 0
          · exact absurd ⟨t, hkt, hz⟩ hzero
          · omega
        have hio : ∀ j : Nat, ∃ t : Nat, j ≤ t ∧ canApply majRuleConv1 (trace t) := by
          intro j
          refine ⟨max j k, Nat.le_max_left j k, by decide, by decide, fun s => ?_⟩
          have hA := hApos (max j k)
          have hb := hbpos (max j k) (Nat.le_max_right j k)
          cases s <;> simp [majRuleConv1, listCount] <;> omega
        rcases hstrong majRuleConv1 (by simp [majorityRules]) hio k with ⟨t, hkt, hfire⟩
        have hst := majStep_conv1 hfire
        have hbt : (trace t).count .b ≤ m' + 1 :=
          Nat.le_trans (majority_trace_b_noninc_of_B_zero htr hBT1 k t hkT1 hkt) hle
        have hbnext : (trace (t + 1)).count .b ≤ m' := by omega
        rcases ih (t + 1) (by omega) hbnext with ⟨T2, hT2, hbT2⟩
        exact ⟨T2, by omega, hbT2⟩
  rcases hphase2 ((trace T1).count .b) T1 (Nat.le_refl T1) (Nat.le_refl _) with ⟨T2, hT12, hbT2⟩
  have hBT2 : (trace T2).count .B = 0 := hBzeroAfter T2 hT12
  have htermT2 : isTerminal majorityRules (trace T2) := by
    intro r hr
    rw [applyRule_eq_none_iff]
    simp only [majorityRules, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · intro hcan; have := hcan.2.2 .B; simp [majRuleCancel, listCount] at this; omega
    · intro hcan; have := hcan.2.2 .b; simp [majRuleConv1, listCount] at this; omega
    · intro hcan; have := hcan.2.2 .B; simp [majRuleConv0, listCount] at this; omega
  have hreachT2 : CrnReach majorityRules cfg0 (trace T2) := by
    have hr := isCrnTrace_reach htr T2; rwa [hinit] at hr
  have hunanT2 : (trace T2).count .A + (trace T2).count .a = totalAgents cfg0 :=
    majority_consensus_unanimous hreachT2 hmaj htermT2
  refine ⟨T2, fun t ht => ?_⟩
  have heq := isCrnTrace_terminal_stays htr htermT2 t ht
  rw [heq]
  exact ⟨htermT2, hBT2, hbT2, hunanT2⟩

/-- Explicit active-only initial population corollary (`cfg0.count .a = 0 ∧ cfg0.count .b = 0 ∧ count A > count B`):
    under `FairTrace`, every active-only majority execution converges to permanent unanimous consensus. -/
theorem majority_fair_convergence_active_only {cfg0 : Bag MajState} {trace : Nat → Bag MajState}
    (hinit : trace 0 = cfg0)
    (_ha0 : cfg0.count .a = 0)
    (_hb0 : cfg0.count .b = 0)
    (hmaj : cfg0.count .B < cfg0.count .A)
    (hfair : FairTrace majorityRules trace) :
    ∃ T : Nat, ∀ t : Nat, T ≤ t →
      isTerminal majorityRules (trace t) ∧
      (trace t).count .B = 0 ∧
      (trace t).count .b = 0 ∧
      (trace t).count .A + (trace t).count .a = cfg0.count .A + cfg0.count .B := by
  rcases majority_fair_convergence hinit hmaj hfair with ⟨T, hconv⟩
  refine ⟨T, fun t ht => ?_⟩
  rcases hconv t ht with ⟨hterm, hB, hb, hunan⟩
  unfold totalAgents at hunan
  exact ⟨hterm, hB, hb, by omega⟩

/-- Adversarial necessity of `FairTrace`: WITHOUT fairness, an active-only initial configuration
    `{A: 3, B: 2, a: 0, b: 0}` admits a valid infinite `IsCrnTrace` that livelocks forever
    oscillating between `{A: 2, B: 1, a: 1, b: 1}` and `{A: 2, B: 1, a: 2, b: 0}`
    and NEVER reaches a terminal consensus state! -/
theorem unfair_majority_livelock_exists :
    ∃ (cfg0 : Bag MajState) (trace : Nat → Bag MajState),
      trace 0 = cfg0 ∧
      cfg0.count .a = 0 ∧ cfg0.count .b = 0 ∧ cfg0.count .B < cfg0.count .A ∧
      IsCrnTrace majorityRules trace ∧
      ∀ t : Nat, ¬ isTerminal majorityRules (trace t) := by
  let c0 : Bag MajState := ⟨fun s => match s with | .A => 3 | .B => 2 | .a => 0 | .b => 0⟩
  let c1 : Bag MajState := ⟨fun s => match s with | .A => 2 | .B => 1 | .a => 1 | .b => 1⟩
  let c2 : Bag MajState := ⟨fun s => match s with | .A => 2 | .B => 1 | .a => 2 | .b => 0⟩
  let tr : Nat → Bag MajState := fun t =>
    match t with
    | 0 => c0
    | k + 1 => if k % 2 = 0 then c1 else c2
  have h01 : applyRule majRuleCancel c0 = some c1 := by
    rw [applyRule_eq_some_iff]
    refine ⟨⟨by decide, by decide, fun s => by cases s <;> simp [c0, majRuleCancel, listCount]⟩, ?_⟩
    apply Bag.ext; intro s; cases s <;> simp [c0, c1, majRuleCancel, listCount]
  have h12 : applyRule majRuleConv1 c1 = some c2 := by
    rw [applyRule_eq_some_iff]
    refine ⟨⟨by decide, by decide, fun s => by cases s <;> simp [c1, majRuleConv1, listCount]⟩, ?_⟩
    apply Bag.ext; intro s; cases s <;> simp [c1, c2, majRuleConv1, listCount]
  have h21 : applyRule majRuleConv0 c2 = some c1 := by
    rw [applyRule_eq_some_iff]
    refine ⟨⟨by decide, by decide, fun s => by cases s <;> simp [c2, majRuleConv0, listCount]⟩, ?_⟩
    apply Bag.ext; intro s; cases s <;> simp [c1, c2, majRuleConv0, listCount]
  refine ⟨c0, tr, rfl, rfl, rfl, by decide, ?_, ?_⟩
  · intro t
    cases t with
    | zero =>
      exact Or.inl ⟨majRuleCancel, by simp [majorityRules], h01⟩
    | succ k =>
      dsimp only [tr]
      by_cases hmod : k % 2 = 0
      · have hmod1 : (k + 1) % 2 ≠ 0 := by omega
        simp only [hmod, hmod1, ↓reduceIte]
        exact Or.inl ⟨majRuleConv1, by simp [majorityRules], h12⟩
      · have hmod1 : (k + 1) % 2 = 0 := by omega
        simp only [hmod, hmod1, ↓reduceIte]
        exact Or.inl ⟨majRuleConv0, by simp [majorityRules], h21⟩
  · intro t hterm
    have hnone := hterm majRuleCancel (by simp [majorityRules])
    rw [applyRule_eq_none_iff] at hnone
    apply hnone
    cases t with
    | zero =>
      exact ⟨by decide, by decide, fun s => by cases s <;> simp [tr, c0, majRuleCancel, listCount]⟩
    | succ k =>
      dsimp only [tr]
      split
      · exact ⟨by decide, by decide, fun s => by cases s <;> simp [c1, majRuleCancel, listCount]⟩
      · exact ⟨by decide, by decide, fun s => by cases s <;> simp [c2, majRuleCancel, listCount]⟩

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
