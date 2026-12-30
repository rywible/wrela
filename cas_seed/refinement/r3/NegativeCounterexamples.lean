/-
  AuR3.Negatives: All mandatory machine-checked negative counterexamples for AU-R3.

  Proves real `¬ ...` theorems against the actual Tier 0A `PairedRunNI`,
  `PairedRunRefines`, `DistPushforwardRefines`, `CouplingRefines`, and
  `SafeDistRefines` definitions:
  1. `neg_same_winner_diff_branch_cost` (+ `pos_leakyBranch_functionally_refines`):
     A sealed-bid auction whose functional simulation holds and emits the EXACT SAME
     winner (`bid0=100, bid1=10` vs `bid0=100, bid1=90`), yet takes a secret-dependent
     protected branch cost (`timing := if bid1 ≥ 50 then 9 else 5`) → fails
     `PairedRunNI` AND fails `∀ R π mapRel, ¬ PairedRunRefines ...`!
  2. `neg_early_release`:
     An auction that releases the current leading bidder during `.bidding` (before
     the authorized `.closed` commit/release boundary) → fails `PairedRunNI` AND
     fails `∀ R π mapRel, ¬ PairedRunRefines ...`!
  3. `neg_exploitCloseLeak_refines` (+ `pos_exploitCloseLeak_ni_and_leak`):
     A widened-release exploit (`RelC := Bool × Bool`, `pol.release` leaking
     `decide (50 ≤ st.bid1)`, `mapRel := Prod.fst` commuting with `auctionSpec`)
     whose concrete `PairedRunNI` holds yet CANNOT satisfy `PairedRunRefines`
     (for ANY `R`, `π`, `mapRel`) thanks to `PairedRunRefines.mapRel_inj`!
  4. `neg_exploitWidePubIn_refines` (+ `pos_exploitWidePubIn_ni_and_leak`):
     A widened-public-input exploit (`pubIn := id` leaking `secretAmount` via
     `timing`/`varLen` on `.submitBid`) whose concrete `PairedRunNI` holds yet
     CANNOT satisfy `PairedRunRefines` (for ANY `R`, `π`, `mapRel`) thanks to
     `PairedRunRefines.pub_in_back`!
  5. `neg_same_support_wrong_weights` AND `neg_independent_resampling_wrong_joint`:
     (5a) A 6-outcome lottery with IDENTICAL support to `specJoint` (`∀ p, inSupport ↔`)
          yet biased weights `[2,1,1,1,2,1]/8` → fails `∀ proj, ¬ DistPushforwardRefines proj`
          AND fails `∀ proj, ¬ CouplingRefines (fun a b => proj a = b)`!
     (5b) Independent resampling (`FiniteDist.prod specDraw1 specDraw1`) preserving exact
          `1/3` marginals on BOTH draws, yet failing `∀ proj, ¬ DistPushforwardRefines proj`,
          `∀ proj, ¬ CouplingRefines (fun a b => proj a = b)`, AND failing conditional
          remainder after draw 1 (`1/3 ≠ 0` on repeated ticket)!
  6. `neg_dist_without_universal_safety`:
     An off-support zero-weight bad seed violates universal no-replacement safety
     while `DistPushforwardRefines` holds → fails `∀ safeC, ¬ SafeDistRefines safeC ...`!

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
     secret losing bid → fails `PairedRunNI` and `∀ R π mapRel, ¬ PairedRunRefines`!)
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
    NO state relation `R`, NO observation map `π`, and NO release map `mapRel` can
    establish `PairedRunRefines` from `leakyBranchAuction` to `auctionSpec`! -/
theorem neg_same_winner_diff_branch_cost_refines :
    ∀ (R : SpecAuctionState → SpecAuctionState → Prop)
      (π : ObsMap AuctionOut AuctionErr AuctionEff AuctionOut AuctionErr AuctionEff)
      (mapRel : Bool → Bool),
      ¬ PairedRunRefines R π mapRel leakyBranchAuction auctionSpec :=
  fun _ _ _ href => neg_same_winner_diff_branch_cost (href.preserves_ni auctionSpec_ni)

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
    NO state relation `R`, NO observation map `π`, and NO release map `mapRel` can
    establish `PairedRunRefines` from `earlyReleaseAuction` to `auctionSpec`! -/
theorem neg_early_release_refines :
    ∀ (R : SpecAuctionState → SpecAuctionState → Prop)
      (π : ObsMap AuctionOut AuctionErr AuctionEff AuctionOut AuctionErr AuctionEff)
      (mapRel : Bool → Bool),
      ¬ PairedRunRefines R π mapRel earlyReleaseAuction auctionSpec :=
  fun _ _ _ href => neg_early_release (href.preserves_ni auctionSpec_ni)

/-! ============================================================================
    MANDATORY NEGATIVE #3:
    Non-Widening Release Translation (`mapRel_inj`) Blocks Release Smuggling
    (`exploitCloseLeak` widens `RelC := Bool × Bool` to leak `decide (50 ≤ st.bid1)`
     and collapses via `mapRel := Prod.fst` → strictly rejected for ALL `R, π, mapRel`!)
    ============================================================================ -/

/-- Widened release policy smuggling an extra secret bit `decide (50 ≤ st.bid1)`
    alongside the authorized winner on close/query (`RelC := Bool × Bool`). -/
def exploitCloseReleasePolicy :
    ReleasePolicy SpecAuctionState AuctionCmd AuctionOut AuctionErr (Bool × Bool) where
  name := "exploit_widened_close_release"
  authorized := auctionReleasePolicy.authorized
  release := fun st cmd out =>
    match out with
    | .reject _ => none
    | .ok _ =>
      match st.phase, cmd with
      | .bidding, .closeAuction => some (winnerOf st.bid0 st.bid1, decide (50 ≤ st.bid1))
      | .closed, .queryStatus   => some (winnerOf st.bid0 st.bid1, decide (50 ≤ st.bid1))
      | _, _                    => none
  auth_requires_ok := auctionReleasePolicy.auth_requires_ok

/-- Adversarial auction implementation using the same `auctionSpecContract` and
    `pubObs := id`, leaking `decide (50 ≤ st.bid1)` via protected branch timing on
    `.closeAuction` while smuggling that exact leaked bit into its widened concrete
    release channel `RelC := Bool × Bool`! -/
def exploitCloseLeak : PairedRunSystem
    SpecAuctionState AuctionCmd AuctionOut AuctionErr AuctionEff
    (ObsChannels AuctionOut Nat Nat Bool Unit)
    AuctionPhase AuctionPubCmd (Outcome AuctionOut AuctionErr) (List AuctionEff)
    (ObsChannels AuctionOut Nat Nat Bool Unit) (Bool × Bool) where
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
    let leakySel : Bool :=
      match st.phase, cmd with
      | .bidding, .closeAuction => decide (50 ≤ st.bid1)
      | _, _                    => false
    some (st', out, effs,
      { pubOut    := pubVal
        timing    := leakyTiming
        varLen    := 8
        selection := leakySel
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
  pol       := exploitCloseReleasePolicy

/-- Positive control showing WHY `mapRel_inj` is essential for Tier 0A soundness:
    1. `exploitCloseLeak` satisfies its OWN widened `PairedRunNI` (fooling local NI),
    2. `Option.map Prod.fst` commutes identically with `auctionSpec.pol.release`, AND
    3. `exploitCloseLeak` leaks `decide (50 ≤ st.bid1)` via timing (`5 ≠ 9`) on two
       runs with the EXACT same abstract winner! -/
theorem pos_exploitCloseLeak_ni_and_leak :
    PairedRunNI exploitCloseLeak ∧
    (∀ st cmd out, exploitCloseLeak.pol.authorized st cmd out →
      Option.map Prod.fst (exploitCloseLeak.pol.release st cmd out) =
        auctionSpec.pol.release st cmd out) ∧
    (let s1 : SpecAuctionState := { phase := .bidding, bid0 := 100, bid1 := 10 }
     let s2 : SpecAuctionState := { phase := .bidding, bid0 := 100, bid1 := 90 }
     (exploitCloseLeak.run s1 .closeAuction).map (fun r => r.2.2.2.timing) ≠
     (exploitCloseLeak.run s2 .closeAuction).map (fun r => r.2.2.2.timing)) := by
  refine ⟨?_, ?_, by decide⟩
  · intro s1 s2 i1 i2 _ _ _ _ hps hpi
    refine ⟨Iff.rfl, ?_⟩
    intro s1' o1 e1 obs1 s2' o2 e2 obs2 hr1 hr2
    simp only [exploitCloseLeak, Option.some.injEq, Prod.mk.injEq] at hr1 hr2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hr1
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hr2
    have hPairEq : ∀ {a1 a2 : SpecAuctionState} {c1 c2 : AuctionCmd} {o1' o2' : Outcome AuctionOut AuctionErr},
        exploitCloseReleasePolicy.authorized a1 c1 o1' →
        exploitCloseReleasePolicy.authorized a2 c2 o2' →
        exploitCloseReleasePolicy.EffectiveEq a1 c1 o1' a2 c2 o2' →
        winnerOf a1.bid0 a1.bid1 = winnerOf a2.bid0 a2.bid1 ∧
        decide (50 ≤ a1.bid1) = decide (50 ≤ a2.bid1) := by
      intro a1 a2 c1 c2 o1' o2' ha1 ha2 heff
      obtain ⟨r, hp1, hp2⟩ := heff
      have h1 : r = exploitCloseReleasePolicy.release a1 c1 o1' :=
        hp1.elim (fun x => x.2) (fun x => False.elim (x.1 ha1))
      have h2 : r = exploitCloseReleasePolicy.release a2 c2 o2' :=
        hp2.elim (fun x => x.2) (fun x => False.elim (x.1 ha2))
      have hreq := h1.symm.trans h2
      rcases ha1 with ⟨hok1, hc1⟩; rcases ha2 with ⟨hok2, hc2⟩
      cases o1' with
      | reject _ => cases hok1
      | ok _ =>
        cases o2' with
        | reject _ => cases hok2
        | ok _ =>
          rcases hc1 with ⟨p1, k1⟩ | ⟨p1, k1⟩ <;> rcases hc2 with ⟨p2, k2⟩ | ⟨p2, k2⟩ <;>
          simp only [exploitCloseReleasePolicy, p1, k1, p2, k2, Option.some.injEq, Prod.mk.injEq] at hreq <;>
          exact hreq
    cases hp1 : s1.phase <;> cases hp2 : s2.phase
    · cases i1 with
      | submitBid b1 a1 =>
        cases i2 with
        | submitBid b2 a2 =>
          have hb : b1 = b2 := by simpa [exploitCloseLeak, pubCmdOf] using hpi
          subst hb; cases b1 <;> simp [specStepFn, hp1, hp2, exploitCloseLeak, exploitCloseReleasePolicy, auctionReleasePolicy]
        | closeAuction => simp [exploitCloseLeak, pubCmdOf] at hpi
        | queryStatus  => simp [exploitCloseLeak, pubCmdOf] at hpi
      | closeAuction =>
        cases i2 with
        | closeAuction =>
          refine ⟨by simp [specStepFn, hp1, hp2],
                  by simp [specStepFn, hp1, hp2, exploitCloseLeak, exploitCloseReleasePolicy, auctionReleasePolicy], ?_⟩
          intro heff
          have ⟨hw, hbit⟩ := hPairEq
            (by simp [specStepFn, hp1, exploitCloseReleasePolicy, auctionReleasePolicy])
            (by simp [specStepFn, hp2, exploitCloseReleasePolicy, auctionReleasePolicy]) heff
          simp [specStepFn, hp1, hp2, exploitCloseLeak, hw, hbit]
        | submitBid _ _ => simp [exploitCloseLeak, pubCmdOf] at hpi
        | queryStatus   => simp [exploitCloseLeak, pubCmdOf] at hpi
      | queryStatus =>
        cases i2 with
        | queryStatus => simp [specStepFn, hp1, hp2, exploitCloseLeak, exploitCloseReleasePolicy, auctionReleasePolicy]
        | submitBid _ _ => simp [exploitCloseLeak, pubCmdOf] at hpi
        | closeAuction  => simp [exploitCloseLeak, pubCmdOf] at hpi
    · simp [exploitCloseLeak, hp1, hp2] at hps
    · simp [exploitCloseLeak, hp1, hp2] at hps
    · cases i1 with
      | submitBid _ _ =>
        cases i2 with
        | submitBid _ _ => simp [specStepFn, hp1, hp2, exploitCloseLeak, exploitCloseReleasePolicy, auctionReleasePolicy]
        | closeAuction  => simp [exploitCloseLeak, pubCmdOf] at hpi
        | queryStatus   => simp [exploitCloseLeak, pubCmdOf] at hpi
      | closeAuction =>
        cases i2 with
        | closeAuction  => simp [specStepFn, hp1, hp2, exploitCloseLeak, exploitCloseReleasePolicy, auctionReleasePolicy]
        | submitBid _ _ => simp [exploitCloseLeak, pubCmdOf] at hpi
        | queryStatus   => simp [exploitCloseLeak, pubCmdOf] at hpi
      | queryStatus =>
        cases i2 with
        | queryStatus =>
          refine ⟨by simp [specStepFn, hp1, hp2],
                  by simp [specStepFn, hp1, hp2, exploitCloseLeak, exploitCloseReleasePolicy, auctionReleasePolicy], ?_⟩
          intro heff
          have ⟨hw, _⟩ := hPairEq
            (by simp [specStepFn, hp1, exploitCloseReleasePolicy, auctionReleasePolicy])
            (by simp [specStepFn, hp2, exploitCloseReleasePolicy, auctionReleasePolicy]) heff
          simp [specStepFn, hp1, hp2, exploitCloseLeak, hw]
        | submitBid _ _ => simp [exploitCloseLeak, pubCmdOf] at hpi
        | closeAuction  => simp [exploitCloseLeak, pubCmdOf] at hpi
  · intro st cmd out hauth
    cases out with
    | reject _ => cases hauth.1
    | ok _ =>
      rcases st with ⟨ph, b0, b1⟩
      cases ph <;> cases cmd <;> rfl

/-- **Mandatory Negative Theorem #3 (`neg_exploitCloseLeak_refines`):**
    Because `PairedRunRefines.mapRel_inj` enforces injective (non-widening) release
    translation, NO state relation `R`, NO observation map `π`, and NO release map
    `mapRel` (not `Prod.fst`, nor any other function) can establish `PairedRunRefines`
    from `exploitCloseLeak` to `auctionSpec`!
    Proof tracks the two concrete states `(bid0=100, bid1=10)` and `(bid0=100, bid1=90)`
    through `run_sim` + `release_comm` + `mapRel_inj`! -/
theorem neg_exploitCloseLeak_refines :
    ∀ (R : SpecAuctionState → SpecAuctionState → Prop)
      (π : ObsMap AuctionOut AuctionErr AuctionEff AuctionOut AuctionErr AuctionEff)
      (mapRel : Bool × Bool → Bool),
      ¬ PairedRunRefines R π mapRel exploitCloseLeak auctionSpec := by
  intro R π mapRel href
  let s1 : SpecAuctionState := { phase := .bidding, bid0 := 100, bid1 := 10 }
  let s2 : SpecAuctionState := { phase := .bidding, bid0 := 100, bid1 := 90 }
  obtain ⟨sa1, haInv1, hr1⟩ := href.inv_cover s1 trivial
  obtain ⟨sa2, haInv2, hr2⟩ := href.inv_cover s2 trivial
  obtain ⟨sa1', obsA1, hrunA1, _⟩ :=
    (href.run_sim s1 sa1 .closeAuction hr1 trivial haInv1 trivial).2
      { phase := .closed, bid0 := 100, bid1 := 10 } (.ok (.winner false))
      [.winnerPublished false]
      { pubOut := .winner false, timing := 5, varLen := 8, selection := false, recovery := () }
      rfl
  obtain ⟨sa2', obsA2, hrunA2, _⟩ :=
    (href.run_sim s2 sa2 .closeAuction hr2 trivial haInv2 trivial).2
      { phase := .closed, bid0 := 100, bid1 := 90 } (.ok (.winner false))
      [.winnerPublished false]
      { pubOut := .winner false, timing := 9, varLen := 8, selection := true, recovery := () }
      rfl
  have hspec1 : sa1.phase = .bidding ∧ AuctionOut.winner (winnerOf sa1.bid0 sa1.bid1) = π.mapOk (.winner false) := by
    cases hp : sa1.phase
    · simp only [auctionSpec, specStepFn, hp, ObsMap.mapOutcome, Option.some.injEq, Prod.mk.injEq,
        Outcome.ok.injEq] at hrunA1
      exact ⟨rfl, hrunA1.2.1⟩
    · simp [auctionSpec, specStepFn, hp, ObsMap.mapOutcome] at hrunA1
  have hspec2 : sa2.phase = .bidding ∧ AuctionOut.winner (winnerOf sa2.bid0 sa2.bid1) = π.mapOk (.winner false) := by
    cases hp : sa2.phase
    · simp only [auctionSpec, specStepFn, hp, ObsMap.mapOutcome, Option.some.injEq, Prod.mk.injEq,
        Outcome.ok.injEq] at hrunA2
      exact ⟨rfl, hrunA2.2.1⟩
    · simp [auctionSpec, specStepFn, hp, ObsMap.mapOutcome] at hrunA2
  have hwinEq : winnerOf sa1.bid0 sa1.bid1 = winnerOf sa2.bid0 sa2.bid1 := by
    have h := hspec1.2.trans hspec2.2.symm
    exact AuctionOut.winner.inj h
  have hcomm1 := href.release_comm s1 sa1 .closeAuction (.ok (.winner false)) hr1
    (by simp [exploitCloseLeak, exploitCloseReleasePolicy, auctionReleasePolicy, s1])
  have hcomm2 := href.release_comm s2 sa2 .closeAuction (.ok (.winner false)) hr2
    (by simp [exploitCloseLeak, exploitCloseReleasePolicy, auctionReleasePolicy, s2])
  have hrel1 : some (mapRel (false, false)) = some (winnerOf sa1.bid0 sa1.bid1) := by
    simpa [exploitCloseLeak, exploitCloseReleasePolicy, auctionSpec, auctionReleasePolicy,
      ObsMap.mapOutcome, s1, winnerOf, hspec1.1] using hcomm1
  have hrel2 : some (mapRel (false, true)) = some (winnerOf sa2.bid0 sa2.bid1) := by
    simpa [exploitCloseLeak, exploitCloseReleasePolicy, auctionSpec, auctionReleasePolicy,
      ObsMap.mapOutcome, s2, winnerOf, hspec2.1] using hcomm2
  have hmapEq : mapRel (false, false) = mapRel (false, true) := by
    have h1 := Option.some.inj hrel1
    have h2 := Option.some.inj hrel2
    exact h1.trans (hwinEq.trans h2.symm)
  have hcontra := href.mapRel_inj (false, false) (false, true) hmapEq
  cases hcontra

/-! ============================================================================
    MANDATORY NEGATIVE #4:
    Non-Widening Public-Input Classification (`pub_in_back`) Blocks Input Leakage
    (`exploitWidePubIn` sets `pubIn := id` to classify `secretAmount` as public and
     leaks `secretAmount` via `timing`/`varLen` on `.submitBid` → strictly rejected
     for ALL `R, π, mapRel`!)
    ============================================================================ -/

/-- Adversarial auction implementation that classifies the ENTIRE `AuctionCmd`
    (including `secretAmount`!) as public via `pubIn := id`, leaking `secretAmount`
    through both `timing` (`amt + 3`) and `varLen` (`amt + 8`) on `.submitBid`! -/
def exploitWidePubIn : PairedRunSystem
    SpecAuctionState AuctionCmd AuctionOut AuctionErr AuctionEff
    (ObsChannels AuctionOut Nat Nat Unit Unit)
    AuctionPhase AuctionCmd (Outcome AuctionOut AuctionErr) (List AuctionEff)
    (ObsChannels AuctionOut Nat Nat Unit Unit) Bool where
  contract  := auctionSpecContract
  run       := fun st cmd =>
    let (st', out, effs) := specStepFn st cmd
    let pubVal : AuctionOut :=
      match out with
      | .ok v     => v
      | .reject _ => .statusOpen
    let leakyTiming : Nat :=
      match cmd with
      | .submitBid _ amt => amt + 3
      | _                => 2
    let leakyVarLen : Nat :=
      match cmd with
      | .submitBid _ amt => amt + 8
      | _                => 8
    some (st', out, effs,
      { pubOut    := pubVal
        timing    := leakyTiming
        varLen    := leakyVarLen
        selection := ()
        recovery  := () })
  run_sound := fun st cmd st' out effs obs _ _ h => by
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, _⟩ := h
    rfl
  pubState  := SpecAuctionState.phase
  pubIn     := id
  pubOut    := id
  pubEffs   := id
  pubObs    := id
  pol       := auctionReleasePolicy

/-- Positive control showing WHY `pub_in_back` is essential for Tier 0A soundness:
    1. `exploitWidePubIn` satisfies its OWN widened `PairedRunNI` (since `pubIn := id`
       forces `i1 = i2`, vacuously masking `.submitBid` secret amounts!),
    2. `pub_in_fwd` (`i1 = i2 → pubCmdOf i1 = pubCmdOf i2`) holds trivially, AND
    3. `exploitWidePubIn` leaks `secretAmount` in BOTH `timing` (`13 ≠ 93`) and
       `varLen` (`18 ≠ 98`) on two commands with the EXACT same `auctionSpec.pubIn`! -/
theorem pos_exploitWidePubIn_ni_and_leak :
    PairedRunNI exploitWidePubIn ∧
    (∀ i1 i2, exploitWidePubIn.pubIn i1 = exploitWidePubIn.pubIn i2 →
      auctionSpec.pubIn i1 = auctionSpec.pubIn i2) ∧
    (let s0 : SpecAuctionState := { phase := .bidding, bid0 := 0, bid1 := 0 }
     (exploitWidePubIn.run s0 (.submitBid false 10)).map (fun r => (r.2.2.2.timing, r.2.2.2.varLen)) ≠
     (exploitWidePubIn.run s0 (.submitBid false 90)).map (fun r => (r.2.2.2.timing, r.2.2.2.varLen))) := by
  refine ⟨?_, fun _ _ h => congrArg pubCmdOf h, by decide⟩
  intro s1 s2 i1 i2 _ _ _ _ hps hpi
  have hiEq : i1 = i2 := hpi
  subst hiEq
  have hspec := auctionSpec_ni s1 s2 i1 i1 trivial trivial trivial trivial hps rfl
  refine ⟨Iff.rfl, ?_⟩
  intro s1' o1 e1 obs1 s2' o2 e2 obs2 hr1 hr2
  simp only [exploitWidePubIn, Option.some.injEq, Prod.mk.injEq] at hr1 hr2
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hr1
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hr2
  have ⟨hok, hauth, hrelImp⟩ := hspec.2
    (specStepFn s1 i1).1 (specStepFn s1 i1).2.1 (specStepFn s1 i1).2.2
    { pubOut := match (specStepFn s1 i1).2.1 with | .ok v => v | .reject _ => .statusOpen,
      timing := (), varLen := (), selection := (), recovery := () }
    (specStepFn s2 i1).1 (specStepFn s2 i1).2.1 (specStepFn s2 i1).2.2
    { pubOut := match (specStepFn s2 i1).2.1 with | .ok v => v | .reject _ => .statusOpen,
      timing := (), varLen := (), selection := (), recovery := () }
    rfl rfl
  refine ⟨hok, hauth, fun heff => ?_⟩
  obtain ⟨hps', hpo', hpe', hpobs'⟩ := hrelImp heff
  have hpoVal := congrArg ObsChannels.pubOut hpobs'
  exact ⟨hps', hpo', hpe', by simp only [exploitWidePubIn, id_eq]; congr 1⟩

/-- **Mandatory Negative Theorem #4 (`neg_exploitWidePubIn_refines`):**
    Because `PairedRunRefines.pub_in_back` enforces non-widening public-input
    classification, NO state relation `R`, NO observation map `π`, and NO release map
    `mapRel` can establish `PairedRunRefines` from `exploitWidePubIn` to `auctionSpec`! -/
theorem neg_exploitWidePubIn_refines :
    ∀ (R : SpecAuctionState → SpecAuctionState → Prop)
      (π : ObsMap AuctionOut AuctionErr AuctionEff AuctionOut AuctionErr AuctionEff)
      (mapRel : Bool → Bool),
      ¬ PairedRunRefines R π mapRel exploitWidePubIn auctionSpec := by
  intro _ _ _ href
  have h := href.pub_in_back (.submitBid false 10) (.submitBid false 90) rfl
  cases h

/-! ============================================================================
    MANDATORY NEGATIVE #5:
    Distribution with Correct Support but Wrong Weights
    AND Independent Resampling Preserving Marginals Only
    (Universally quantified over ALL projections `proj : Ticket × Ticket → Ticket × Ticket`!)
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

/-- **Mandatory Negative Theorem #5a (`neg_same_support_wrong_weights`):**
    Identical support (`biasedSupportLottery_same_support`) does NOT satisfy exact
    finite-measure preservation: for EVERY projection `proj : Ticket × Ticket → Ticket × Ticket`,
    BOTH `DistPushforwardRefines proj` AND `CouplingRefines (fun a b => proj a = b)`
    are strictly refuted (`6 * k = 8` has no `Nat` solution)! -/
theorem neg_same_support_wrong_weights :
    (∀ p : Ticket × Ticket, biasedSupportLottery.inSupport p ↔ specJoint.inSupport p) ∧
    (∀ proj : Ticket × Ticket → Ticket × Ticket,
      ¬ DistPushforwardRefines proj biasedSupportLottery specJoint) ∧
    (∀ proj : Ticket × Ticket → Ticket × Ticket,
      ¬ CouplingRefines (fun a b => proj a = b) biasedSupportLottery specJoint) := by
  have hnotDist : ∀ proj : Ticket × Ticket → Ticket × Ticket,
      ¬ DistPushforwardRefines proj biasedSupportLottery specJoint := by
    intro proj hd
    have h01 := hd (fun p => decide (p = (tk0, tk1)))
    rw [FiniteDist.totalWeight_pushforward] at h01
    have htot1 : biasedSupportLottery.totalWeight = 8 := by decide
    have h6 : specJoint.eventWeight (fun p => decide (p = (tk0, tk1))) * 6 = specJoint.totalWeight :=
      specJoint_distinct_exact_sixth tk0 tk1 (by decide)
    have hpos : 0 < specJoint.eventWeight (fun p => decide (p = (tk0, tk1))) := by
      have htp : 0 < specJoint.totalWeight := specJoint.totalPos
      omega
    have hmul : (biasedSupportLottery.pushforward proj).eventWeight (fun p => decide (p = (tk0, tk1))) * 6 *
        specJoint.eventWeight (fun p => decide (p = (tk0, tk1))) =
        8 * specJoint.eventWeight (fun p => decide (p = (tk0, tk1))) := by
      calc
        _ = (biasedSupportLottery.pushforward proj).eventWeight (fun p => decide (p = (tk0, tk1))) *
              (specJoint.eventWeight (fun p => decide (p = (tk0, tk1))) * 6) := by ac_rfl
        _ = (biasedSupportLottery.pushforward proj).eventWeight (fun p => decide (p = (tk0, tk1))) *
              specJoint.totalWeight := by rw [h6]
        _ = specJoint.eventWeight (fun p => decide (p = (tk0, tk1))) * biasedSupportLottery.totalWeight := h01
        _ = 8 * specJoint.eventWeight (fun p => decide (p = (tk0, tk1))) := by rw [htot1]; ac_rfl
    have h6k := Nat.eq_of_mul_eq_mul_right hpos hmul
    omega
  have hnotCoup : ∀ proj : Ticket × Ticket → Ticket × Ticket,
      ¬ CouplingRefines (fun a b => proj a = b) biasedSupportLottery specJoint :=
    fun proj hc => hnotDist proj (CouplingRefines.toPushforward (f := proj) hc)
  exact ⟨biasedSupportLottery_same_support, hnotDist, hnotCoup⟩

/-- Independent resampling after draw 1 (`specDraw1 ⊗ specDraw1`): preserves exact `1/3`
    marginals on BOTH draw 1 AND draw 2, yet destroys the without-replacement conditional
    continuation (`Pr[draw2 = tk0 | draw1 = tk0] = 1/3 ≠ 0`) and joint law (`1/9 ≠ 1/6`)! -/
def indepResampleLottery : FiniteDist (Ticket × Ticket) :=
  FiniteDist.prod specDraw1 specDraw1

/-- **Mandatory Negative Theorem #5b (`neg_independent_resampling_wrong_joint`):**
    Independent resampling preserves BOTH marginals (`DistEquiv` to `specDraw1`), yet
    strictly fails `∀ proj, ¬ DistPushforwardRefines proj _ specJoint` (`6 * k = 9`
    has no `Nat` solution), `∀ proj, ¬ CouplingRefines (fun a b => proj a = b)`, AND
    fails conditional remainder preservation after draw 1 = `tk0`! -/
theorem neg_independent_resampling_wrong_joint :
    DistEquiv (indepResampleLottery.pushforward Prod.fst) specDraw1 ∧
    DistEquiv (indepResampleLottery.pushforward Prod.snd) specDraw1 ∧
    (∀ proj : Ticket × Ticket → Ticket × Ticket,
      ¬ DistPushforwardRefines proj indepResampleLottery specJoint) ∧
    (∀ proj : Ticket × Ticket → Ticket × Ticket,
      ¬ CouplingRefines (fun a b => proj a = b) indepResampleLottery specJoint) ∧
    ¬ (∀ hpos, DistEquiv
        ((indepResampleLottery.condDist (fun p => decide (p.1 = tk0)) hpos).pushforward Prod.snd)
        (specDraw2Kernel tk0)) := by
  have hnotDist : ∀ proj : Ticket × Ticket → Ticket × Ticket,
      ¬ DistPushforwardRefines proj indepResampleLottery specJoint := by
    intro proj hd
    have h01 := hd (fun p => decide (p = (tk0, tk1)))
    rw [FiniteDist.totalWeight_pushforward] at h01
    have htot1 : indepResampleLottery.totalWeight = 9 := by decide
    have h6 : specJoint.eventWeight (fun p => decide (p = (tk0, tk1))) * 6 = specJoint.totalWeight :=
      specJoint_distinct_exact_sixth tk0 tk1 (by decide)
    have hpos : 0 < specJoint.eventWeight (fun p => decide (p = (tk0, tk1))) := by
      have htp : 0 < specJoint.totalWeight := specJoint.totalPos
      omega
    have hmul : (indepResampleLottery.pushforward proj).eventWeight (fun p => decide (p = (tk0, tk1))) * 6 *
        specJoint.eventWeight (fun p => decide (p = (tk0, tk1))) =
        9 * specJoint.eventWeight (fun p => decide (p = (tk0, tk1))) := by
      calc
        _ = (indepResampleLottery.pushforward proj).eventWeight (fun p => decide (p = (tk0, tk1))) *
              (specJoint.eventWeight (fun p => decide (p = (tk0, tk1))) * 6) := by ac_rfl
        _ = (indepResampleLottery.pushforward proj).eventWeight (fun p => decide (p = (tk0, tk1))) *
              specJoint.totalWeight := by rw [h6]
        _ = specJoint.eventWeight (fun p => decide (p = (tk0, tk1))) * indepResampleLottery.totalWeight := h01
        _ = 9 * specJoint.eventWeight (fun p => decide (p = (tk0, tk1))) := by rw [htot1]; ac_rfl
    have h6k := Nat.eq_of_mul_eq_mul_right hpos hmul
    omega
  refine ⟨FiniteDist.prod_fst_equiv specDraw1 specDraw1,
          FiniteDist.prod_snd_equiv specDraw1 specDraw1,
          hnotDist,
          fun proj hc => hnotDist proj (CouplingRefines.toPushforward (f := proj) hc), ?_⟩
  intro hcond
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
    MANDATORY NEGATIVE #6:
    Distributional Refinement Never Weakens Universal Worst-Case Safety
    (Universally quantified over ALL concrete safety predicates `safeC`!)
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

/-- **Mandatory Negative Theorem #6 (`neg_dist_without_universal_safety`):**
    `unsafeOffSupportExec` pushes `zeroMassAdvEntropy` forward to the EXACT `specJoint`
    distribution (since `none` has weight `0`), yet fails universal no-replacement safety
    on `none`, strictly refuting `SafeDistRefines safeC` for EVERY concrete safety
    predicate `safeC`! -/
theorem neg_dist_without_universal_safety :
    DistPushforwardRefines id (zeroMassAdvEntropy.inducedDist unsafeOffSupportExec)
      (jointEntropy.inducedDist specExecJoint) ∧
    (∀ safeC : Option (Ticket × Bool) → Ticket × Ticket → Prop,
      ¬ SafeDistRefines safeC NoReplacementSafe id
          zeroMassAdvEntropy unsafeOffSupportExec jointEntropy specExecJoint) := by
  constructor
  · intro ev
    unfold zeroMassAdvEntropy EntropyModel.inducedDist
    rw [FiniteDist.eventWeight_pushforward, FiniteDist.totalWeight_pushforward]
    unfold FiniteDist.pushforward FiniteDist.eventWeight FiniteDist.totalWeight
    dsimp only
    simp only [List.map_cons, List.filter_cons, List.map_map, Function.comp_def,
      unsafeOffSupportExec, id_eq]
    cases ev (tk0, tk0) <;> (simp [weightSumNat]; rfl)
  · intro safeC hsafe
    exact hsafe.preserves_universal_safety none rfl

end AuR3.Negatives
