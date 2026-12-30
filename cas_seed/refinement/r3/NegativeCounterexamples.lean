/-
  AuR3.Negatives: All mandatory machine-checked negative counterexamples for AU-R3.

  Proves real `¬ ...` theorems against the actual Tier 0A `PairedRunNI`,
  `PairedRunRefines`, `DistPushforwardRefines`, `CouplingRefines`, and
  `SafeDistRefines` definitions:
  1. `neg_same_winner_diff_branch_cost` (+ `pos_leakyBranch_functionally_refines`):
     A sealed-bid auction whose functional simulation holds and emits the EXACT SAME
     winner (`bid0=100, bid1=10` vs `bid0=100, bid1=90`), yet takes a secret-dependent
     protected branch cost (`timing := if bid1 ≥ 50 then 9 else 5`) → fails
     `PairedRunNI` AND fails `∀ R mapRel, ¬ PairedRunRefines ...`!
  2. `neg_early_release`:
     An auction that releases the current leading bidder during `.bidding` (before
     the authorized `.closed` commit/release boundary) → fails `PairedRunNI` AND
     fails `∀ R mapRel, ¬ PairedRunRefines ...`!
  3. `neg_same_support_wrong_weights` AND `neg_independent_resampling_wrong_joint`:
     (3a) A 6-outcome lottery with IDENTICAL support to `specJoint` (`∀ p, inSupport ↔`)
          yet biased weights `[2,1,1,1,2,1]/8` → fails `DistPushforwardRefines` AND
          fails `CouplingRefines Eq`!
     (3b) Independent resampling (`FiniteDist.prod specDraw1 specDraw1`) preserving exact
          `1/3` marginals on BOTH draws, yet failing exact joint distribution (`1/9 ≠ 1/6`),
          failing conditional remainder after draw 1 (`1/3 ≠ 0` on repeated ticket), AND
          violating universal no-replacement safety!
  4. `neg_dist_without_universal_safety`:
     An off-support zero-weight bad seed violates universal no-replacement safety
     while `DistPushforwardRefines` holds → fails `SafeDistRefines`!

  Target-neutral Tier 3 module: ZERO transitive imports of `WrelaCore.Isa.Rv64`,
  `WrelaCore.Core.HyperProbReflect`, `WrelaTargets`, or `WrelaCI`.
-/
import WrelaCore.Refinement.CoupledProb
import AuctionShared
import LotteryShared

namespace AuR3.Negatives

open WrelaCore.Core.RelationalContract
open WrelaCore.Refinement
open AuR3.Auction.Shared
open AuR3.Lottery.Shared

/-! ============================================================================
    MANDATORY NEGATIVE #1:
    Same-Winner Trace with Different Protected Branch Cost
    (Functional simulation holds, identical winner emitted, yet timing leaks
     secret losing bid → fails `PairedRunNI` and `PairedRunRefines`!)
    ============================================================================ -/

/-- Leaky sealed-bid auction: functionally identical to `auctionSpec` (emits the
    EXACT same winner and effects), yet leaks whether secret `bid1 ≥ 50` through
    protected branch timing (`9` cycles vs `5` cycles) on `.closeAuction`! -/
def leakyBranchAuction : PairedRunSystem
    SpecAuctionState AuctionCmd AuctionOut AuctionErr AuctionEff
    (ObsChannels AuctionOut Nat Nat Bool Unit)
    AuctionPhase AuctionPubCmd (Outcome AuctionOut AuctionErr) (List AuctionEff)
    (ObsChannels AuctionOut Nat Nat Bool Unit) Bool where
  contract  := auctionSpecContract
  run       := fun st cmd =>
    let (st', out, effs) := specStepFn st cmd
    let pubVal : AuctionOut :=
      match out with
      | .ok v     => v
      | .reject _ => .statusOpen
    let leakyTiming : Nat :=
      match st.phase, cmd with
      | .bidding, .closeAuction => if decide (50 ≤ st.bid1) then 9 else 5
      | _, _                    => 2
    some (st', out, effs,
      { pubOut    := pubVal
        timing    := leakyTiming
        varLen    := 8
        selection := decide (50 ≤ st.bid1)
        recovery  := () })
  run_sound := fun st cmd st' out effs obs _ _ h => by
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, _⟩ := h
    rfl
  pubState  := SpecAuctionState.phase
  pubIn     := pubCmdOf
  pubOut    := id
  pubEffs   := id
  pubObs    := id
  pol       := auctionReleasePolicy

/-- Positive control: `leakyBranchAuction` satisfies full functional `RefinementJudgment {}`
    onto `auctionSpec` AND emits the exact same winner on `(100, 10)` vs `(100, 90)`! -/
theorem pos_leakyBranch_functionally_refines :
    RefinementJudgment {} Eq (ObsMap.id AuctionOut AuctionErr AuctionEff)
      (EnvAssumption.trivial () .closeAuction)
      (LayerSystem.ofContract leakyBranchAuction.contract)
      (LayerSystem.ofContract auctionSpec.contract)
      (CostBridge.id CostAlgebra.unitTrivial) ∧
    (specStepFn { phase := .bidding, bid0 := 100, bid1 := 10 } .closeAuction).2.1 =
    (specStepFn { phase := .bidding, bid0 := 100, bid1 := 90 } .closeAuction).2.1 :=
  ⟨RefinementJudgment.refl_functional () .closeAuction auctionSpecContract, rfl⟩

/-- **Mandatory Negative Theorem #1a (`neg_same_winner_diff_branch_cost`):**
    Even though both runs `(bid0=100, bid1=10)` and `(bid0=100, bid1=90)` emit the
    exact same authorized winner (`winner false`, i.e., bidder 0), their protected branch
    timing differs (`5 ≠ 9`), strictly refuting `PairedRunNI leakyBranchAuction`! -/
theorem neg_same_winner_diff_branch_cost :
    ¬ PairedRunNI leakyBranchAuction := by
  let s1 : SpecAuctionState := { phase := .bidding, bid0 := 100, bid1 := 10 }
  let s2 : SpecAuctionState := { phase := .bidding, bid0 := 100, bid1 := 90 }
  have hrel : leakyBranchAuction.pol.EffectiveEq
      s1 .closeAuction (.ok (.winner false))
      s2 .closeAuction (.ok (.winner false)) :=
    ReleasePolicy.effectiveEq_of_auth leakyBranchAuction.pol
      (by simp [leakyBranchAuction, auctionReleasePolicy, s1])
      (by simp [leakyBranchAuction, auctionReleasePolicy, s2])
      (by decide)
  exact PairedRunNI.refute_timing_leak (sys := leakyBranchAuction)
    (s1 := s1) (s2 := s2) (i1 := .closeAuction) (i2 := .closeAuction)
    rfl trivial trivial trivial trivial rfl rfl rfl rfl hrel (by decide)

/-- **Mandatory Negative Theorem #1b (`neg_same_winner_diff_branch_cost_refines`):**
    NO state relation `R` and NO release map `mapRel` can establish `PairedRunRefines`
    from `leakyBranchAuction` to `auctionSpec`! -/
theorem neg_same_winner_diff_branch_cost_refines :
    ∀ (R : SpecAuctionState → SpecAuctionState → Prop) (mapRel : Bool → Bool),
      ¬ PairedRunRefines R (ObsMap.id AuctionOut AuctionErr AuctionEff) mapRel
          leakyBranchAuction auctionSpec :=
  fun _ _ href => neg_same_winner_diff_branch_cost (href.preserves_ni auctionSpec_ni)

/-! ============================================================================
    MANDATORY NEGATIVE #2:
    Early Release Before Authorized Commit/Release Boundary
    (Emits current leading bidder during `.bidding` when `pol.authorized` is False!)
    ============================================================================ -/

/-- Broken transition function that leaks the current leading bidder on `.queryStatus`
    while the auction is still in `.bidding` (before `.closeAuction`!). -/
def earlyReleaseStepFn (st : SpecAuctionState) (cmd : AuctionCmd) :
    SpecAuctionState × Outcome AuctionOut AuctionErr × List AuctionEff :=
  match st.phase, cmd with
  | .bidding, .queryStatus =>
    -- BUG: early release of current leader before authorized close boundary!
    (st, .ok (.winner (winnerOf st.bid0 st.bid1)), [])
  | _, _ => specStepFn st cmd

def earlyReleaseContract : TransitionContract SpecAuctionState AuctionCmd AuctionOut AuctionErr AuctionEff where
  init   := auctionSpecContract.init
  dom    := fun _ _ => True
  accept := auctionSpecContract.accept
  step   := fun st cmd st' out effs => earlyReleaseStepFn st cmd = (st', out, effs)
  inv    := fun _ => True

/-- Early-release auction system under the exact same `auctionReleasePolicy`
    (which does NOT authorize any release during `.bidding` on `.queryStatus`). -/
def earlyReleaseAuction : PairedRunSystem
    SpecAuctionState AuctionCmd AuctionOut AuctionErr AuctionEff
    (ObsChannels AuctionOut Nat Nat Unit Unit)
    AuctionPhase AuctionPubCmd (Outcome AuctionOut AuctionErr) (List AuctionEff)
    (ObsChannels AuctionOut Nat Nat Unit Unit) Bool where
  contract  := earlyReleaseContract
  run       := fun st cmd =>
    let (st', out, effs) := earlyReleaseStepFn st cmd
    let pubVal : AuctionOut :=
      match out with
      | .ok v     => v
      | .reject _ => .statusOpen
    some (st', out, effs, { pubOut := pubVal, timing := 2, varLen := 8, selection := (), recovery := () })
  run_sound := fun st cmd st' out effs obs _ _ h => by
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, _⟩ := h
    rfl
  pubState  := SpecAuctionState.phase
  pubIn     := pubCmdOf
  pubOut    := id
  pubEffs   := id
  pubObs    := id
  pol       := auctionReleasePolicy

/-- **Mandatory Negative Theorem #2a (`neg_early_release`):**
    Querying an open `.bidding` auction with `(100, 10)` vs `(10, 100)` has NO
    authorized release (`¬ pol.authorized`), yet emits `.ok (.winner false)` vs
    `.ok (.winner true)`, strictly refuting `PairedRunNI earlyReleaseAuction`! -/
theorem neg_early_release :
    ¬ PairedRunNI earlyReleaseAuction := by
  let s1 : SpecAuctionState := { phase := .bidding, bid0 := 100, bid1 := 10 }
  let s2 : SpecAuctionState := { phase := .bidding, bid0 := 10, bid1 := 100 }
  have hun1 : ¬ earlyReleaseAuction.pol.authorized s1 .queryStatus (.ok (.winner false)) := by
    simp [earlyReleaseAuction, auctionReleasePolicy, s1]
  have hun2 : ¬ earlyReleaseAuction.pol.authorized s2 .queryStatus (.ok (.winner true)) := by
    simp [earlyReleaseAuction, auctionReleasePolicy, s2]
  exact PairedRunNI.refute_early_release (sys := earlyReleaseAuction)
    (s1 := s1) (s2 := s2) (i1 := .queryStatus) (i2 := .queryStatus)
    trivial trivial trivial trivial rfl rfl rfl rfl hun1 hun2
    (Or.inl (by decide))

/-- **Mandatory Negative Theorem #2b (`neg_early_release_refines`):**
    NO state relation `R` and NO release map `mapRel` can establish `PairedRunRefines`
    from `earlyReleaseAuction` to `auctionSpec`! -/
theorem neg_early_release_refines :
    ∀ (R : SpecAuctionState → SpecAuctionState → Prop) (mapRel : Bool → Bool),
      ¬ PairedRunRefines R (ObsMap.id AuctionOut AuctionErr AuctionEff) mapRel
          earlyReleaseAuction auctionSpec :=
  fun _ _ href => neg_early_release (href.preserves_ni auctionSpec_ni)

/-! ============================================================================
    MANDATORY NEGATIVE #3:
    Distribution with Correct Support but Wrong Weights
    AND Independent Resampling Preserving Marginals Only
    ============================================================================ -/

/-- Biased 6-outcome lottery distribution with the EXACT SAME 6-element support as
    `specJoint`, yet biased weights `[2, 1, 1, 1, 2, 1] / 8` (giving `2/8 = 1/4 ≠ 1/6`
    on `(tk0, tk1)`). -/
def biasedSupportLottery : FiniteDist (Ticket × Ticket) where
  entries :=
    [ ((tk0, tk1), 2), ((tk0, tk2), 1)
    , ((tk1, tk0), 1), ((tk1, tk2), 1)
    , ((tk2, tk0), 2), ((tk2, tk1), 1) ]
  totalPos := by decide

/-- Support-equality witness: `biasedSupportLottery` and `specJoint` have the EXACT same
    positive support on ALL 9 pairs in `Ticket × Ticket`! -/
theorem biasedSupportLottery_same_support :
    ∀ p : Ticket × Ticket, biasedSupportLottery.inSupport p ↔ specJoint.inSupport p := by
  intro ⟨t1, t2⟩
  revert t1 t2
  refine ticket_cases _ ?_ ?_ ?_ <;>
  · refine ticket_cases _ ?_ ?_ ?_ <;>
    · unfold FiniteDist.inSupport FiniteDist.massAt FiniteDist.eventWeight
      decide

/-- **Mandatory Negative Theorem #3a (`neg_same_support_wrong_weights`):**
    Identical support (`biasedSupportLottery_same_support`) does NOT satisfy exact
    finite-measure preservation: BOTH `DistPushforwardRefines id` AND `CouplingRefines Eq`
    are strictly refuted! -/
theorem neg_same_support_wrong_weights :
    (∀ p : Ticket × Ticket, biasedSupportLottery.inSupport p ↔ specJoint.inSupport p) ∧
    ¬ DistPushforwardRefines id biasedSupportLottery specJoint ∧
    ¬ CouplingRefines Eq biasedSupportLottery specJoint := by
  have hnotDist : ¬ DistPushforwardRefines id biasedSupportLottery specJoint := by
    intro hd
    have h01 := hd (fun p => decide (p = (tk0, tk1)))
    have hfalse : ¬ ((biasedSupportLottery.pushforward id).eventWeight (fun p => decide (p = (tk0, tk1))) *
        specJoint.totalWeight =
        specJoint.eventWeight (fun p => decide (p = (tk0, tk1))) *
        (biasedSupportLottery.pushforward id).totalWeight) := by decide
    exact hfalse h01
  have hnotCoup : ¬ CouplingRefines Eq biasedSupportLottery specJoint := by
    intro hc
    exact hnotDist (CouplingRefines.toPushforward (f := id) hc)
  exact ⟨biasedSupportLottery_same_support, hnotDist, hnotCoup⟩

/-- Independent resampling after draw 1 (`specDraw1 ⊗ specDraw1`): preserves exact `1/3`
    marginals on BOTH draw 1 AND draw 2, yet destroys the without-replacement conditional
    continuation (`Pr[draw2 = tk0 | draw1 = tk0] = 1/3 ≠ 0`) and joint law (`1/9 ≠ 1/6`)! -/
def indepResampleLottery : FiniteDist (Ticket × Ticket) :=
  FiniteDist.prod specDraw1 specDraw1

/-- **Mandatory Negative Theorem #3b (`neg_independent_resampling_wrong_joint`):**
    Independent resampling preserves BOTH marginals (`DistEquiv` to `specDraw1`), yet
    strictly fails `DistPushforwardRefines id _ specJoint` AND fails conditional remainder
    preservation after draw 1 = `tk0`! -/
theorem neg_independent_resampling_wrong_joint :
    DistEquiv (indepResampleLottery.pushforward Prod.fst) specDraw1 ∧
    DistEquiv (indepResampleLottery.pushforward Prod.snd) specDraw1 ∧
    ¬ DistPushforwardRefines id indepResampleLottery specJoint ∧
    ¬ (∀ hpos, DistEquiv
        ((indepResampleLottery.condDist (fun p => decide (p.1 = tk0)) hpos).pushforward Prod.snd)
        (specDraw2Kernel tk0)) := by
  refine ⟨FiniteDist.prod_fst_equiv specDraw1 specDraw1,
          FiniteDist.prod_snd_equiv specDraw1 specDraw1, ?_, ?_⟩
  · intro hd
    have h00 := hd (fun p => decide (p = (tk0, tk0)))
    have hfalse : ¬ ((indepResampleLottery.pushforward id).eventWeight (fun p => decide (p = (tk0, tk0))) *
        specJoint.totalWeight =
        specJoint.eventWeight (fun p => decide (p = (tk0, tk0))) *
        (indepResampleLottery.pushforward id).totalWeight) := by decide
    exact hfalse h00
  · intro hcond
    have hpos : 0 < indepResampleLottery.eventWeight (fun p => decide (p.1 = tk0)) := by decide
    have h0 := hcond hpos (fun t => decide (t = tk0))
    rw [FiniteDist.eventWeight_pushforward, FiniteDist.totalWeight_pushforward,
        FiniteDist.totalWeight_condDist, FiniteDist.eventWeight_condDist] at h0
    have hfalse : ¬ (indepResampleLottery.eventWeight (fun x => decide (x.1 = tk0) && decide (x.2 = tk0)) *
        (specDraw2Kernel tk0).totalWeight =
        (specDraw2Kernel tk0).eventWeight (fun t => decide (t = tk0)) *
        indepResampleLottery.eventWeight (fun p => decide (p.1 = tk0))) := by
      decide
    exact hfalse h0

/-! ============================================================================
    MANDATORY NEGATIVE #4:
    Distributional Refinement Never Weakens Universal Worst-Case Safety
    ============================================================================ -/

/-- Extended source adding an off-support (`weight = 0`) adversarial seed `none` that
    returns a duplicate pair `(tk0, tk0)` violating `NoReplacementSafe`! -/
def zeroMassAdvEntropy : EntropyModel (Option (Ticket × Bool)) where
  sourceName     := "joint_with_zero_weight_adversarial_seed"
  sourceDist     :=
    { entries  := (none, 0) :: jointEntropy.sourceDist.entries.map (fun p => (some p.1, p.2))
      totalPos := by decide }
  independenceId := "zero_mass_test"

def unsafeOffSupportExec : Option (Ticket × Bool) → Ticket × Ticket
  | some p => specExecJoint p
  | none   => (tk0, tk0)

/-- **Mandatory Negative Theorem #4 (`neg_dist_without_universal_safety`):**
    `unsafeOffSupportExec` pushes `zeroMassAdvEntropy` forward to the EXACT `specJoint`
    distribution (since `none` has weight `0`), yet fails universal no-replacement safety
    on `none`, strictly refuting `SafeDistRefines`! -/
theorem neg_dist_without_universal_safety :
    DistPushforwardRefines id (zeroMassAdvEntropy.inducedDist unsafeOffSupportExec)
      (jointEntropy.inducedDist specExecJoint) ∧
    ¬ SafeDistRefines (fun _ o => NoReplacementSafe o) NoReplacementSafe id
        zeroMassAdvEntropy unsafeOffSupportExec jointEntropy specExecJoint := by
  constructor
  · intro ev
    unfold zeroMassAdvEntropy EntropyModel.inducedDist
    rw [FiniteDist.eventWeight_pushforward, FiniteDist.totalWeight_pushforward]
    unfold FiniteDist.pushforward FiniteDist.eventWeight FiniteDist.totalWeight
    dsimp only
    simp only [List.map_cons, List.filter_cons, List.map_map, Function.comp_def,
      unsafeOffSupportExec, id_eq]
    cases ev (tk0, tk0) <;> (simp [weightSumNat]; rfl)
  · intro hsafe
    have hbad := hsafe.universalSafety none
    exact hbad rfl

end AuR3.Negatives
