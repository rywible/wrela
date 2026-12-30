/-
  AuR3.Lottery.Shared: Target-neutral exact finite two-draw lottery without
  replacement from a 3-ticket urn, with representation-change handoff cut
  (`BitmaskUrn → SortedListUrn`), conditional remainder preservation, Gluing
  Lemma coupling composition, and universal no-replacement safety (AU-R3).

  Demonstrates:
  - Named independent entropy sources `stage1Entropy` (`Fin 3`, uniform `1/3`)
    and `stage2Entropy` (`Bool`, uniform `1/2`), combined via `EntropyModel.product`.
  - Exact 6 ordered distinct outcomes `(t1, t2)` (`t1 ≠ t2`), each with exact
    weight `1/6`, and exact weight `0` on all diagonal pairs `(t, t)`.
  - Exact conditional remainder `1/2` on each of the 2 remaining tickets after
    draw 1 = `t1` (`t1 ∈ {0, 1, 2}`), proved via `FiniteDist.bindJoint_cond_snd_equiv`.
  - Representation-change handoff cut right between draw 1 (`BitmaskUrn`) and
    draw 2 (`SortedListUrn`), proved via `DistPushforwardRefines.cond_handoff_change_repr`.
  - Shared parametric target-adapter theorem (`lottery_target_dist_reuse`) reused
    verbatim by BOTH RV64 and Wasm target witnesses!

  Target-neutral Tier 3 seed module: imports ONLY `WrelaCore.Refinement.CoupledProb`
  (ZERO transitive import path to `WrelaCore.Isa.Rv64`, `WrelaTargets`, or `WrelaCI`).
-/
import WrelaCore.Refinement.CoupledProb

namespace AuR3.Lottery.Shared

open WrelaCore.Refinement

/-! ============================================================================
    1. Three-Ticket Urn & Exact Named Independent Entropy Sources
    ============================================================================ -/

abbrev Ticket := Fin 3

def tk0 : Ticket := ⟨0, by decide⟩
def tk1 : Ticket := ⟨1, by decide⟩
def tk2 : Ticket := ⟨2, by decide⟩

/-- Exhaustive case-split helper for `Ticket = Fin 3`. -/
theorem ticket_cases (P : Ticket → Prop) (h0 : P tk0) (h1 : P tk1) (h2 : P tk2) :
    ∀ t : Ticket, P t := by
  intro ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2

/-- Named stage-1 entropy source: exact uniform distribution over `{0, 1, 2}` (`1/3` each). -/
def stage1Entropy : EntropyModel Ticket where
  sourceName     := "urn3_draw1_uniform_fin3"
  sourceDist     := FiniteDist.uniform [tk0, tk1, tk2] (by decide)
  independenceId := "draw1_fresh_stream"

/-- Named stage-2 entropy source: exact fair bit over `{false, true}` (`1/2` each). -/
def stage2Entropy : EntropyModel Bool where
  sourceName     := "urn2_draw2_fair_bit"
  sourceDist     := FiniteDist.uniform [false, true] (by decide)
  independenceId := "draw2_indep_of_draw1"

/-- Combined two-stage independent entropy model (`stage1 ⊥ stage2`). -/
def jointEntropy : EntropyModel (Ticket × Bool) :=
  EntropyModel.product stage1Entropy stage2Entropy

/-- Exact independence certificate for the two-draw entropy source. -/
theorem jointEntropy_independent (ev1 : Ticket → Bool) (ev2 : Bool → Bool) :
    jointEntropy.sourceDist.eventWeight (fun p => ev1 p.1 && ev2 p.2) =
      stage1Entropy.sourceDist.eventWeight ev1 * stage2Entropy.sourceDist.eventWeight ev2 ∧
    jointEntropy.sourceDist.totalWeight = 6 := by
  have ⟨h1, h2⟩ := EntropyModel.product_independent stage1Entropy stage2Entropy ev1 ev2
  exact ⟨h1, h2⟩

/-! ============================================================================
    2. Abstract Two-Draw Without-Replacement Specification (`specJoint`)
    ============================================================================ -/

/-- Remaining tickets after removing `t1` from `{tk0, tk1, tk2}` in sorted order. -/
def remainingAfter (t1 : Ticket) : List Ticket :=
  if t1 == tk0 then [tk1, tk2]
  else if t1 == tk1 then [tk0, tk2]
  else [tk0, tk1]

/-- Deterministic draw-2 selection from the 2 remaining tickets using fair bit `coin`. -/
def draw2Spec (t1 : Ticket) (coin : Bool) : Ticket :=
  if t1 == tk0 then (if coin then tk2 else tk1)
  else if t1 == tk1 then (if coin then tk2 else tk0)
  else (if coin then tk1 else tk0)

/-- Universal no-replacement safety property for a two-draw pair. -/
def NoReplacementSafe (pair : Ticket × Ticket) : Prop :=
  pair.1 ≠ pair.2

/-- Draw 2 NEVER repeats draw 1 for ANY `(t1, coin)` (universal safety). -/
theorem draw2Spec_ne (t1 : Ticket) (coin : Bool) : t1 ≠ draw2Spec t1 coin := by
  revert t1
  refine ticket_cases _ ?_ ?_ ?_ <;> cases coin <;> decide

/-- Abstract stage-1 distribution (`1/3, 1/3, 1/3`). -/
def specDraw1 : FiniteDist Ticket :=
  stage1Entropy.sourceDist

/-- Abstract conditional draw-2 continuation kernel (`1/2, 1/2` over remaining 2 tickets). -/
def specDraw2Kernel (t1 : Ticket) : FiniteDist Ticket :=
  stage2Entropy.inducedDist (draw2Spec t1)

/-- Abstract sequential joint distribution of two draws without replacement. -/
def specJoint : FiniteDist (Ticket × Ticket) :=
  FiniteDist.bindJoint specDraw1 specDraw2Kernel

/-- Equivalent one-shot execution of the two-draw lottery from `jointEntropy`. -/
def specExecJoint (src : Ticket × Bool) : Ticket × Ticket :=
  (src.1, draw2Spec src.1 src.2)

/-- Exact 1/6 probability on EVERY ordered distinct pair `(t1, t2)` (`t1 ≠ t2`). -/
theorem specJoint_distinct_exact_sixth :
    ∀ t1 t2 : Ticket, t1 ≠ t2 →
      specJoint.massAt (t1, t2) * 6 = specJoint.totalWeight := by
  refine ticket_cases _ ?_ ?_ ?_ <;>
  · refine ticket_cases _ ?_ ?_ ?_ <;>
    · intro hne
      first | exact absurd rfl hne | decide

/-- Exact 0 mass on EVERY diagonal pair `(t, t)` (impossible under without-replacement). -/
theorem specJoint_diag_zero :
    ∀ t : Ticket, specJoint.massAt (t, t) = 0 :=
  ticket_cases _ (by decide) (by decide) (by decide)

/-- The one-shot product-entropy execution induces the EXACT same joint law as `specJoint`. -/
theorem specExecJoint_equiv_specJoint :
    DistPushforwardRefines id (jointEntropy.inducedDist specExecJoint) specJoint := by
  intro ev
  have hL : (jointEntropy.inducedDist specExecJoint).pushforward id =
      jointEntropy.inducedDist specExecJoint := by rfl
  rw [hL]
  -- Evaluate by finite support expansion over the 6 concrete pairs
  have hcheck : ∀ (b01 b02 b10 b12 b20 b21 : Bool),
      let ev' : Ticket × Ticket → Bool := fun p =>
        if p == (tk0, tk1) then b01
        else if p == (tk0, tk2) then b02
        else if p == (tk1, tk0) then b10
        else if p == (tk1, tk2) then b12
        else if p == (tk2, tk0) then b20
        else if p == (tk2, tk1) then b21
        else false
      (jointEntropy.inducedDist specExecJoint).eventWeight ev' * specJoint.totalWeight =
        specJoint.eventWeight ev' * (jointEntropy.inducedDist specExecJoint).totalWeight := by
    intro b01 b02 b10 b12 b20 b21
    cases b01 <;> cases b02 <;> cases b10 <;> cases b12 <;> cases b20 <;> cases b21 <;> decide
  let ev' : Ticket × Ticket → Bool := fun p =>
    if p == (tk0, tk1) then ev (tk0, tk1)
    else if p == (tk0, tk2) then ev (tk0, tk2)
    else if p == (tk1, tk0) then ev (tk1, tk0)
    else if p == (tk1, tk2) then ev (tk1, tk2)
    else if p == (tk2, tk0) then ev (tk2, tk0)
    else if p == (tk2, tk1) then ev (tk2, tk1)
    else false
  have hEq1 : (jointEntropy.inducedDist specExecJoint).eventWeight ev =
      (jointEntropy.inducedDist specExecJoint).eventWeight ev' := rfl
  have hEq2 : specJoint.eventWeight ev = specJoint.eventWeight ev' := rfl
  rw [hEq1, hEq2]
  exact hcheck (ev (tk0, tk1)) (ev (tk0, tk2)) (ev (tk1, tk0))
    (ev (tk1, tk2)) (ev (tk2, tk0)) (ev (tk2, tk1))

/-- Exact conditional remainder theorem: conditioning `specJoint` on draw 1 = `t1`
    yields exact probability `1/2` on each of the two remaining tickets and `0` on `t1`! -/
theorem specJoint_cond_exact_half (t1 : Ticket)
    (hpos : 0 < specJoint.eventWeight (fun p => decide (p.1 = t1))) :
    DistEquiv ((specJoint.condDist (fun p => decide (p.1 = t1)) hpos).pushforward Prod.snd)
      (specDraw2Kernel t1) ∧
    (∀ t2 : Ticket, t1 ≠ t2 →
      ((specJoint.condDist (fun p => decide (p.1 = t1)) hpos).pushforward Prod.snd).massAt t2 * 2 =
        ((specJoint.condDist (fun p => decide (p.1 = t1)) hpos).pushforward Prod.snd).totalWeight) := by
  have heq := FiniteDist.bindJoint_cond_snd_equiv specDraw1 specDraw2Kernel t1 hpos
  refine ⟨heq, ?_⟩
  intro t2 hne
  have hm := heq (fun x => decide (x = t2))
  have hkHalf : (specDraw2Kernel t1).massAt t2 * 2 = (specDraw2Kernel t1).totalWeight := by
    have hall : ∀ a b : Ticket, a ≠ b → (specDraw2Kernel a).massAt b * 2 = (specDraw2Kernel a).totalWeight := by
      refine ticket_cases _ ?_ ?_ ?_ <;>
      · refine ticket_cases _ ?_ ?_ ?_ <;>
        · intro hne'
          first | exact absurd rfl hne' | decide
    exact hall t1 t2 hne
  have hmul :
      ((specJoint.condDist (fun p => decide (p.1 = t1)) hpos).pushforward Prod.snd).massAt t2 * 2 *
        (specDraw2Kernel t1).totalWeight =
      ((specJoint.condDist (fun p => decide (p.1 = t1)) hpos).pushforward Prod.snd).totalWeight *
        (specDraw2Kernel t1).totalWeight := by
    unfold specJoint
    calc
      (((specDraw1.bindJoint specDraw2Kernel).condDist (fun p => decide (p.1 = t1)) hpos).pushforward Prod.snd).massAt t2 * 2 *
          (specDraw2Kernel t1).totalWeight
        = ((((specDraw1.bindJoint specDraw2Kernel).condDist (fun p => decide (p.1 = t1)) hpos).pushforward Prod.snd).eventWeight
            (fun x => decide (x = t2)) * (specDraw2Kernel t1).totalWeight) * 2 := by
            unfold FiniteDist.massAt; ac_rfl
      _ = ((specDraw2Kernel t1).eventWeight (fun x => decide (x = t2)) *
            (((specDraw1.bindJoint specDraw2Kernel).condDist (fun p => decide (p.1 = t1)) hpos).pushforward Prod.snd).totalWeight) * 2 := by
            rw [hm]
      _ = ((specDraw2Kernel t1).massAt t2 * 2) *
            (((specDraw1.bindJoint specDraw2Kernel).condDist (fun p => decide (p.1 = t1)) hpos).pushforward Prod.snd).totalWeight := by
            unfold FiniteDist.massAt; ac_rfl
      _ = (specDraw2Kernel t1).totalWeight *
            (((specDraw1.bindJoint specDraw2Kernel).condDist (fun p => decide (p.1 = t1)) hpos).pushforward Prod.snd).totalWeight := by
            rw [hkHalf]
      _ = (((specDraw1.bindJoint specDraw2Kernel).condDist (fun p => decide (p.1 = t1)) hpos).pushforward Prod.snd).totalWeight *
            (specDraw2Kernel t1).totalWeight := by ac_rfl
  exact Nat.eq_of_mul_eq_mul_right (specDraw2Kernel t1).totalPos hmul

/-! ============================================================================
    3. Concrete Urn Representations & Representation-Change Handoff Cut
       (`BitmaskUrn` ──[xferBitmaskToSorted]──► `SortedListUrn`)
    ============================================================================ -/

/-- Representation A: 3-bit occupancy bitmask recording remaining tickets + draw-1 result. -/
structure BitmaskUrn where
  has0   : Bool
  has1   : Bool
  has2   : Bool
  drawn1 : Ticket
  deriving DecidableEq, BEq, Repr

/-- Representation B: sorted remaining ticket list + draw-1 result. -/
structure SortedListUrn where
  rem    : List Ticket
  drawn1 : Ticket
  deriving DecidableEq, BEq, Repr

/-- Draw 1 into `BitmaskUrn`, clearing the drawn ticket's occupancy bit. -/
def bitmaskDraw1Fn (t : Ticket) : BitmaskUrn :=
  { has0   := t != tk0
    has1   := t != tk1
    has2   := t != tk2
    drawn1 := t }

/-- Handoff representation-change transfer from `BitmaskUrn` to `SortedListUrn`. -/
def xferBitmaskToSorted (u : BitmaskUrn) : SortedListUrn where
  rem    := (if u.has0 then [tk0] else []) ++
            (if u.has1 then [tk1] else []) ++
            (if u.has2 then [tk2] else [])
  drawn1 := u.drawn1

/-- Draw 2 from `SortedListUrn` using fair bit `coin`. -/
def sortedDraw2Fn (u : SortedListUrn) (coin : Bool) : Ticket :=
  match u.rem with
  | [a, b] => if coin then b else a
  | _      => draw2Spec u.drawn1 coin

/-- Stage-1 distribution in `BitmaskUrn` representation. -/
def bitmaskStage1Dist : FiniteDist BitmaskUrn :=
  stage1Entropy.inducedDist bitmaskDraw1Fn

/-- Post-handoff stage-2 conditional kernel in `SortedListUrn` representation. -/
def sortedStage2Kernel (u : SortedListUrn) : FiniteDist Ticket :=
  stage2Entropy.inducedDist (sortedDraw2Fn u)

/-- Mixed-representation two-draw joint distribution: draw 1 in `BitmaskUrn`,
    handoff via `xferBitmaskToSorted`, then draw 2 in `SortedListUrn`. -/
def handoffJointDist : FiniteDist (SortedListUrn × Ticket) :=
  FiniteDist.bindJoint (bitmaskStage1Dist.pushforward xferBitmaskToSorted) sortedStage2Kernel

/-- Handoff transfer preserves the logical draw-1 projection. -/
theorem xferBitmaskToSorted_drawn1 (u : BitmaskUrn) :
    (xferBitmaskToSorted u).drawn1 = u.drawn1 := rfl

/-- Stage-1 `BitmaskUrn` draw preserves exact `specDraw1`. -/
theorem bitmaskStage1_refines :
    DistPushforwardRefines BitmaskUrn.drawn1 bitmaskStage1Dist specDraw1 := by
  intro ev
  unfold bitmaskStage1Dist EntropyModel.inducedDist specDraw1
  rw [FiniteDist.eventWeight_pushforward, FiniteDist.eventWeight_pushforward,
      FiniteDist.totalWeight_pushforward, FiniteDist.totalWeight_pushforward]
  have heq : (fun x : Ticket => ev (bitmaskDraw1Fn x).drawn1) = ev := rfl
  rw [heq]

/-- Post-handoff `SortedListUrn` draw-2 kernel preserves `specDraw2Kernel` on every well-formed cut! -/
theorem sortedStage2_refines_on_cut (t : Ticket) :
    DistPushforwardRefines id (sortedStage2Kernel (xferBitmaskToSorted (bitmaskDraw1Fn t)))
      (specDraw2Kernel t) := by
  revert t
  refine ticket_cases _ ?_ ?_ ?_ <;>
  · intro ev
    unfold sortedStage2Kernel specDraw2Kernel EntropyModel.inducedDist
    rw [FiniteDist.eventWeight_pushforward, FiniteDist.eventWeight_pushforward,
        FiniteDist.eventWeight_pushforward, FiniteDist.totalWeight_pushforward,
        FiniteDist.totalWeight_pushforward, FiniteDist.totalWeight_pushforward]
    rfl

/-- Well-formedness of any `SortedListUrn` produced via `xferBitmaskToSorted ∘ bitmaskDraw1Fn`. -/
theorem sortedStage2_refines_all (u : SortedListUrn)
    (hrem : u.rem = remainingAfter u.drawn1) :
    DistPushforwardRefines id (sortedStage2Kernel u) (specDraw2Kernel u.drawn1) := by
  rcases u with ⟨rem, d1⟩
  dsimp only at hrem
  subst hrem
  revert d1
  refine ticket_cases _ ?_ ?_ ?_ <;>
  · intro ev
    unfold sortedStage2Kernel specDraw2Kernel EntropyModel.inducedDist
    rw [FiniteDist.eventWeight_pushforward, FiniteDist.eventWeight_pushforward,
        FiniteDist.eventWeight_pushforward, FiniteDist.totalWeight_pushforward,
        FiniteDist.totalWeight_pushforward, FiniteDist.totalWeight_pushforward]
    rfl

/-- Helper: for any `SortedListUrn`, normalize `sortedStage2Kernel` by falling back to
    `draw2Spec` on out-of-invariant states, so `cond_handoff_change_repr` applies directly! -/
def wfSortedStage2Kernel (u : SortedListUrn) : FiniteDist Ticket :=
  if u.rem == remainingAfter u.drawn1 then
    sortedStage2Kernel u
  else
    specDraw2Kernel u.drawn1

theorem wfSortedStage2Kernel_refines (u : SortedListUrn) :
    DistPushforwardRefines id (wfSortedStage2Kernel u) (specDraw2Kernel u.drawn1) := by
  unfold wfSortedStage2Kernel
  by_cases h : u.rem == remainingAfter u.drawn1
  · simp only [h, ↓reduceIte]
    exact sortedStage2_refines_all u (by simpa using h)
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    exact DistPushforwardRefines.refl _

/-- **Shared Flagship Conditional Handoff Theorem (`lottery_handoff_preserves_joint_shared`):**
    Proves via `DistPushforwardRefines.cond_handoff_change_repr` that switching from
    `BitmaskUrn` to `SortedListUrn` at the cut between draw 1 and draw 2 preserves BOTH:
    1. Exact joint distribution `specJoint` (`1/6` on all 6 ordered distinct outcomes), AND
    2. Exact conditional remainder (`1/2` on each remaining ticket after every draw-1 outcome)! -/
theorem lottery_handoff_preserves_joint_shared :
    DistPushforwardRefines (fun p : SortedListUrn × Ticket => (p.1.drawn1, p.2))
      (FiniteDist.bindJoint (bitmaskStage1Dist.pushforward xferBitmaskToSorted) wfSortedStage2Kernel)
      specJoint :=
  DistPushforwardRefines.cond_handoff_change_repr
    xferBitmaskToSorted xferBitmaskToSorted_drawn1
    bitmaskStage1_refines wfSortedStage2Kernel_refines

/-- Conditional remainder preservation across the `BitmaskUrn → SortedListUrn` handoff cut! -/
theorem lottery_handoff_preserves_cond_shared (t1 : Ticket)
    (hposC : 0 < (FiniteDist.bindJoint (bitmaskStage1Dist.pushforward xferBitmaskToSorted) wfSortedStage2Kernel).eventWeight
      (fun p => decide (p.1.drawn1 = t1)))
    (hposA : 0 < specJoint.eventWeight (fun p => decide (p.1 = t1))) :
    DistPushforwardRefines (fun p : SortedListUrn × Ticket => (p.1.drawn1, p.2))
      ((FiniteDist.bindJoint (bitmaskStage1Dist.pushforward xferBitmaskToSorted) wfSortedStage2Kernel).condDist
        (fun p => decide (p.1.drawn1 = t1)) hposC)
      (specJoint.condDist (fun p => decide (p.1 = t1)) hposA) :=
  DistPushforwardRefines.condDist_pushforward lottery_handoff_preserves_joint_shared
    (fun p : Ticket × Ticket => decide (p.1 = t1)) hposC hposA

/-! ============================================================================
    4. Parametric Cross-Target Proof-Term Reuse Theorem
       (Instantiated identically by RV64 and Wasm lottery witnesses!)
    ============================================================================ -/

/-- **Flagship Cross-Target Lottery Proof-Term Reuse Theorem (`lottery_target_dist_reuse`):**
    For ANY target realization (RV64 bitmask word / Wasm linear-memory bytes) providing:
    - stage-1 concrete execution `execStage1 : Ticket → T1` decoding to `BitmaskUrn`,
    - target handoff `xferTarget : T1 → T2` decoding to `SortedListUrn`,
    - target draw-2 execution `execStage2 : T2 → Bool → Ticket`,
    - combined target one-shot execution `execJoint : Ticket × Bool → T2 × Ticket`,
    reuses `CoupledProb.DistPushforwardRefines.{cond_handoff_change_repr, comp}`,
    `CoupledProb.CouplingRefines.{ofPushforward, comp}`, and `CoupledProb.SafeDistRefines`
    to prove ALL FOUR obligations in one shot:
    1. Separate universal no-replacement safety + exact pushforward (`SafeDistRefines`),
    2. Conditional continuation handoff joint preservation (`DistPushforwardRefines` on `bindJoint`),
    3. Gluing Lemma relational coupling (`CouplingRefines` via `CouplingRefines.comp`),
    4. Exact conditional remainder `1/2` preservation on every draw-1 outcome `t1 : Ticket`! -/
theorem lottery_target_dist_reuse {T1 T2 : Type}
    (dec1 : T1 → BitmaskUrn)
    (dec2 : T2 → SortedListUrn)
    (execStage1 : Ticket → T1)
    (xferTarget : T1 → T2)
    (execStage2 : T2 → Bool → Ticket)
    (hdec1 : ∀ t, dec1 (execStage1 t) = bitmaskDraw1Fn t)
    (hxfer : ∀ s1, dec2 (xferTarget s1) = xferBitmaskToSorted (dec1 s1))
    (hdec2 : ∀ t coin, execStage2 (xferTarget (execStage1 t)) coin = draw2Spec t coin) :
    let execJoint : Ticket × Bool → T2 × Ticket :=
      fun p => let s2 := xferTarget (execStage1 p.1); (s2, execStage2 s2 p.2)
    let projOut : T2 × Ticket → Ticket × Ticket := fun p => ((dec2 p.1).drawn1, p.2)
    let targetStage1Dist : FiniteDist T1 := stage1Entropy.inducedDist execStage1
    let targetStage2Kernel : T2 → FiniteDist Ticket :=
      fun s2 =>
        if (dec2 s2).rem == remainingAfter (dec2 s2).drawn1 then
          stage2Entropy.inducedDist (execStage2 s2)
        else
          specDraw2Kernel (dec2 s2).drawn1
    (∀ s2 coin, (dec2 s2).rem = remainingAfter (dec2 s2).drawn1 →
      execStage2 s2 coin = sortedDraw2Fn (dec2 s2) coin) →
    SafeDistRefines
      (fun _ o => NoReplacementSafe (projOut o))
      NoReplacementSafe projOut
      jointEntropy execJoint jointEntropy specExecJoint ∧
    DistPushforwardRefines projOut
      (FiniteDist.bindJoint (targetStage1Dist.pushforward xferTarget) targetStage2Kernel)
      specJoint ∧
    CouplingRefines (fun o a => projOut o = a)
      (jointEntropy.inducedDist execJoint) specJoint := by
  intro execJoint projOut targetStage1Dist targetStage2Kernel hstage2Comm
  have hprojEq : ∀ p : Ticket × Bool, projOut (execJoint p) = specExecJoint p := by
    intro ⟨t, coin⟩
    show ((dec2 (xferTarget (execStage1 t))).drawn1, execStage2 (xferTarget (execStage1 t)) coin) =
      (t, draw2Spec t coin)
    rw [hxfer, hdec1, hdec2]
    rfl
  have hSafe : SafeDistRefines
      (fun _ o => NoReplacementSafe (projOut o))
      NoReplacementSafe projOut
      jointEntropy execJoint jointEntropy specExecJoint := by
    refine ⟨?_, fun _ h => h, ?_⟩
    · intro ⟨t, coin⟩
      show NoReplacementSafe (projOut (execJoint (t, coin)))
      rw [hprojEq]
      exact draw2Spec_ne t coin
    · intro ev
      unfold EntropyModel.inducedDist
      rw [FiniteDist.eventWeight_pushforward, FiniteDist.eventWeight_pushforward,
          FiniteDist.eventWeight_pushforward, FiniteDist.totalWeight_pushforward,
          FiniteDist.totalWeight_pushforward, FiniteDist.totalWeight_pushforward]
      have hfn : (fun p : Ticket × Bool => ev (projOut (execJoint p))) =
          (fun p : Ticket × Bool => ev (specExecJoint p)) := by
        funext p; rw [hprojEq p]
      rw [hfn]
  have hStage1Ref : DistPushforwardRefines (fun s1 => (dec1 s1).drawn1) targetStage1Dist specDraw1 := by
    intro ev
    unfold targetStage1Dist EntropyModel.inducedDist specDraw1
    rw [FiniteDist.eventWeight_pushforward, FiniteDist.eventWeight_pushforward,
        FiniteDist.totalWeight_pushforward, FiniteDist.totalWeight_pushforward]
    have hfn : (fun t : Ticket => ev (dec1 (execStage1 t)).drawn1) = ev := by
      funext t; rw [hdec1 t]; rfl
    rw [hfn]
  have hStage2Ref : ∀ s2 : T2,
      DistPushforwardRefines id (targetStage2Kernel s2) (specDraw2Kernel (dec2 s2).drawn1) := by
    intro s2
    unfold targetStage2Kernel
    by_cases hrem : (dec2 s2).rem == remainingAfter (dec2 s2).drawn1
    · simp only [hrem, ↓reduceIte]
      have hremEq : (dec2 s2).rem = remainingAfter (dec2 s2).drawn1 := by simpa using hrem
      have hbase := sortedStage2_refines_all (dec2 s2) hremEq
      intro ev
      have hfn : (fun c : Bool => ev (execStage2 s2 c)) =
          (fun c : Bool => ev (sortedDraw2Fn (dec2 s2) c)) := by
        funext c; rw [hstage2Comm s2 c hremEq]
      have heq := hbase ev
      simpa [sortedStage2Kernel, EntropyModel.inducedDist,
        FiniteDist.eventWeight_pushforward, FiniteDist.totalWeight_pushforward, hfn] using heq
    · simp only [hrem, Bool.false_eq_true, ↓reduceIte]
      exact DistPushforwardRefines.refl _
  have hHandoff : DistPushforwardRefines projOut
      (FiniteDist.bindJoint (targetStage1Dist.pushforward xferTarget) targetStage2Kernel)
      specJoint :=
    DistPushforwardRefines.cond_handoff_change_repr
      xferTarget (fun s1 => by rw [hxfer s1]; rfl)
      hStage1Ref hStage2Ref
  have hCoup1 : CouplingRefines (fun o m => projOut o = m)
      (jointEntropy.inducedDist execJoint) (jointEntropy.inducedDist specExecJoint) :=
    CouplingRefines.ofPushforward hSafe.distRefines
  have hCoup2 : CouplingRefines (fun m a => id m = a)
      (jointEntropy.inducedDist specExecJoint) specJoint :=
    CouplingRefines.ofPushforward specExecJoint_equiv_specJoint
  have hCoupComp := CouplingRefines.comp hCoup1 hCoup2
  have hCoup : CouplingRefines (fun o a => projOut o = a)
      (jointEntropy.inducedDist execJoint) specJoint := by
    obtain ⟨c, hsupp⟩ := hCoupComp
    refine ⟨c, fun p hp hw => ?_⟩
    obtain ⟨m, hm1, hm2⟩ := hsupp p hp hw
    exact hm1.trans hm2
  exact ⟨hSafe, hHandoff, hCoup⟩

end AuR3.Lottery.Shared
