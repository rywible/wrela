/-
  AuR3.Auction.Shared: Target-neutral sealed-bid auction with authorized winner
  release and reusable paired-run refinement proof terms (AU-R3).

  Demonstrates:
  - Sealed-bid auction contract (`auctionSpec`) with secret bids `(bid0, bid1)`,
    public phase (`bidding` | `closed`), and explicit `ReleasePolicy` authorizing
    ONLY the winning bidder ID (`winnerOf bid0 bid1`) upon/after close — never
    releasing bids during `.bidding` and never releasing losing bid values.
  - Shared target-neutral representation & branchless algorithm layer (`auctionAlg`)
    proved to refine `auctionSpec` via `PairedRunRefines.change_repr`.
  - Shared parametric target-adapter theorem (`auction_target_pairedRun_reuse`)
    that composes ANY constant-time target realization (RV64, Wasm, etc.) with
    `auctionAlg → auctionSpec` via `PairedRunRefines.comp` and derives target
    `PairedRunNI` via `PairedRunRefines.preserves_ni`.

  Target-neutral Tier 3 seed module: imports ONLY `WrelaCore.Refinement.CoupledProb`
  (ZERO transitive import path to `WrelaCore.Isa.Rv64`, `WrelaTargets`, or `WrelaCI`).
-/
import WrelaCore.Refinement.CoupledProb

namespace AuR3.Auction.Shared

open WrelaCore.Core.RelationalContract
open WrelaCore.Refinement

/-! ============================================================================
    1. Sealed-Bid Auction Domain & Authorized Winner Release Policy
    ============================================================================ -/

/-- Public lifecycle phase of the sealed-bid auction. -/
inductive AuctionPhase where
  | bidding
  | closed
  deriving DecidableEq, BEq, Repr

/-- Commands accepted by the sealed-bid auction.
    `submitBid` carries a public bidder slot (`Bool`) and a SECRET bid amount (`Nat`). -/
inductive AuctionCmd where
  | submitBid (bidder : Bool) (secretAmount : Nat)
  | closeAuction
  | queryStatus
  deriving DecidableEq, BEq, Repr

/-- Public command tag visible to an attacker (hides `secretAmount`). -/
inductive AuctionPubCmd where
  | submitBid (bidder : Bool)
  | closeAuction
  | queryStatus
  deriving DecidableEq, BEq, Repr

def pubCmdOf : AuctionCmd → AuctionPubCmd
  | .submitBid b _ => .submitBid b
  | .closeAuction  => .closeAuction
  | .queryStatus   => .queryStatus

/-- Public auction outcomes. -/
inductive AuctionOut where
  | bidAccepted (bidder : Bool)
  | winner (w : Bool)
  | statusOpen
  deriving DecidableEq, BEq, Repr

/-- Bounded auction errors. -/
inductive AuctionErr where
  | auctionAlreadyClosed
  deriving DecidableEq, BEq, Repr

/-- Publicly observable auction effects. -/
inductive AuctionEff where
  | bidRecorded (bidder : Bool)
  | winnerPublished (w : Bool)
  deriving DecidableEq, BEq, Repr

/-- Deterministic winner rule (tie breaks to bidder `false`, i.e., bidder 0). -/
def winnerOf (bid0 bid1 : Nat) : Bool :=
  decide (bid0 < bid1)

/-- Abstract sealed-bid auction state: public `phase` + SECRET bids `(bid0, bid1)`. -/
structure SpecAuctionState where
  phase : AuctionPhase
  bid0  : Nat
  bid1  : Nat
  deriving DecidableEq, BEq, Repr

/-- Deterministic abstract transition function. -/
def specStepFn (st : SpecAuctionState) (cmd : AuctionCmd) :
    SpecAuctionState × Outcome AuctionOut AuctionErr × List AuctionEff :=
  match st.phase, cmd with
  | .bidding, .submitBid false amt =>
    ({ st with bid0 := amt }, .ok (.bidAccepted false), [.bidRecorded false])
  | .bidding, .submitBid true amt =>
    ({ st with bid1 := amt }, .ok (.bidAccepted true), [.bidRecorded true])
  | .bidding, .closeAuction =>
    let w := winnerOf st.bid0 st.bid1
    ({ st with phase := .closed }, .ok (.winner w), [.winnerPublished w])
  | .bidding, .queryStatus =>
    (st, .ok .statusOpen, [])
  | .closed, .submitBid _ _ =>
    (st, .reject .auctionAlreadyClosed, [])
  | .closed, .closeAuction =>
    (st, .reject .auctionAlreadyClosed, [])
  | .closed, .queryStatus =>
    let w := winnerOf st.bid0 st.bid1
    (st, .ok (.winner w), [])

/-- Abstract auction transition contract. -/
def auctionSpecContract : TransitionContract SpecAuctionState AuctionCmd AuctionOut AuctionErr AuctionEff where
  init   := fun st => st.phase = .bidding ∧ st.bid0 = 0 ∧ st.bid1 = 0
  dom    := fun _ _ => True
  accept := fun st cmd =>
    match st.phase, cmd with
    | .bidding, _          => True
    | .closed, .queryStatus => True
    | .closed, _           => False
  step   := fun st cmd st' out effs => specStepFn st cmd = (st', out, effs)
  inv    := fun _ => True

/-- Explicit authorized declassification policy for the sealed-bid auction:
    - Authorized ONLY when closing an open auction OR querying an already-closed auction
      (with `.ok` outcome).
    - Releases ONLY the winning bidder ID `winnerOf st.bid0 st.bid1` — NEVER releases bids
      during `.bidding` and NEVER releases losing bid amounts! -/
def auctionReleasePolicy : ReleasePolicy SpecAuctionState AuctionCmd AuctionOut AuctionErr Bool where
  name := "auction_authorized_winner_on_close"
  authorized := fun st cmd out =>
    out.isOk = true ∧
    ((st.phase = .bidding ∧ cmd = .closeAuction) ∨
     (st.phase = .closed ∧ cmd = .queryStatus))
  release := fun st cmd out =>
    match out with
    | .reject _ => none
    | .ok _ =>
      match st.phase, cmd with
      | .bidding, .closeAuction => some (winnerOf st.bid0 st.bid1)
      | .closed, .queryStatus   => some (winnerOf st.bid0 st.bid1)
      | _, _                    => none
  auth_requires_ok := fun _ _ _ h => h.1

/-- Abstract sealed-bid auction `PairedRunSystem` with unit side-channel model. -/
def auctionSpec : PairedRunSystem
    SpecAuctionState AuctionCmd AuctionOut AuctionErr AuctionEff
    (ObsChannels AuctionOut Unit Unit Unit Unit)
    AuctionPhase AuctionPubCmd (Outcome AuctionOut AuctionErr) (List AuctionEff)
    (ObsChannels AuctionOut Unit Unit Unit Unit) Bool where
  contract  := auctionSpecContract
  run       := fun st cmd =>
    let (st', out, effs) := specStepFn st cmd
    let pubVal : AuctionOut :=
      match out with
      | .ok v     => v
      | .reject _ => .statusOpen
    some (st', out, effs, { pubOut := pubVal, timing := (), varLen := (), selection := (), recovery := () })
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

/-- Helper extracting equality of winners from `auctionReleasePolicy.EffectiveEq` on authorized runs. -/
private theorem winner_eq_of_effectiveEq {s1 s2 : SpecAuctionState} {c1 c2 : AuctionCmd}
    {o1 o2 : Outcome AuctionOut AuctionErr}
    (hauth1 : auctionReleasePolicy.authorized s1 c1 o1)
    (hauth2 : auctionReleasePolicy.authorized s2 c2 o2)
    (heff : auctionReleasePolicy.EffectiveEq s1 c1 o1 s2 c2 o2) :
    winnerOf s1.bid0 s1.bid1 = winnerOf s2.bid0 s2.bid1 := by
  obtain ⟨r, hp1, hp2⟩ := heff
  have hr1 : r = auctionReleasePolicy.release s1 c1 o1 := by
    rcases hp1 with ⟨_, h⟩ | ⟨hna, _⟩
    · exact h
    · exact False.elim (hna hauth1)
  have hr2 : r = auctionReleasePolicy.release s2 c2 o2 := by
    rcases hp2 with ⟨_, h⟩ | ⟨hna, _⟩
    · exact h
    · exact False.elim (hna hauth2)
  have hreq : auctionReleasePolicy.release s1 c1 o1 = auctionReleasePolicy.release s2 c2 o2 :=
    hr1.symm.trans hr2
  rcases hauth1 with ⟨hok1, hcase1⟩
  rcases hauth2 with ⟨hok2, hcase2⟩
  cases o1 with
  | reject _ => cases hok1
  | ok v1 =>
    cases o2 with
    | reject _ => cases hok2
    | ok v2 =>
      rcases hcase1 with ⟨hp1', hc1'⟩ | ⟨hp1', hc1'⟩ <;>
      rcases hcase2 with ⟨hp2', hc2'⟩ | ⟨hp2', hc2'⟩ <;>
      simp only [auctionReleasePolicy, hp1', hc1', hp2', hc2', Option.some.injEq] at hreq <;>
      exact hreq

/-- Machine-checked noninterference theorem for the abstract sealed-bid auction:
    publicly equivalent runs (same phase and public command) with equal authorized
    winner release produce identical public state, outputs, effects, and observations. -/
theorem auctionSpec_ni : PairedRunNI auctionSpec := by
  intro s1 s2 i1 i2 _ _ _ _ hps hpi
  refine ⟨Iff.rfl, ?_⟩
  intro s1' o1 e1 obs1 s2' o2 e2 obs2 hr1 hr2
  simp only [auctionSpec, Option.some.injEq, Prod.mk.injEq] at hr1 hr2
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hr1
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hr2
  cases hp1 : s1.phase <;> cases hp2 : s2.phase
  · -- both bidding
    cases i1 with
    | submitBid b1 a1 =>
      cases i2 with
      | submitBid b2 a2 =>
        have hb : b1 = b2 := by simpa [auctionSpec, pubCmdOf] using hpi
        subst hb
        cases b1 <;>
          simp [specStepFn, hp1, hp2, auctionSpec, auctionReleasePolicy]
      | closeAuction => simp [auctionSpec, pubCmdOf] at hpi
      | queryStatus  => simp [auctionSpec, pubCmdOf] at hpi
    | closeAuction =>
      cases i2 with
      | closeAuction =>
        refine ⟨by simp [specStepFn, hp1, hp2],
                by simp [specStepFn, hp1, hp2, auctionSpec, auctionReleasePolicy], ?_⟩
        intro heff
        have ha1 : auctionReleasePolicy.authorized s1 .closeAuction (specStepFn s1 .closeAuction).2.1 := by
          simp [specStepFn, hp1, auctionReleasePolicy]
        have ha2 : auctionReleasePolicy.authorized s2 .closeAuction (specStepFn s2 .closeAuction).2.1 := by
          simp [specStepFn, hp2, auctionReleasePolicy]
        have hw := winner_eq_of_effectiveEq ha1 ha2 heff
        simp [specStepFn, hp1, hp2, auctionSpec, hw]
      | submitBid _ _ => simp [auctionSpec, pubCmdOf] at hpi
      | queryStatus   => simp [auctionSpec, pubCmdOf] at hpi
    | queryStatus =>
      cases i2 with
      | queryStatus =>
        simp [specStepFn, hp1, hp2, auctionSpec, auctionReleasePolicy]
      | submitBid _ _ => simp [auctionSpec, pubCmdOf] at hpi
      | closeAuction  => simp [auctionSpec, pubCmdOf] at hpi
  · -- phase mismatch impossible
    simp [auctionSpec, hp1, hp2] at hps
  · -- phase mismatch impossible
    simp [auctionSpec, hp1, hp2] at hps
  · -- both closed
    cases i1 with
    | submitBid b1 a1 =>
      cases i2 with
      | submitBid b2 a2 =>
        simp [specStepFn, hp1, hp2, auctionSpec, auctionReleasePolicy]
      | closeAuction => simp [auctionSpec, pubCmdOf] at hpi
      | queryStatus  => simp [auctionSpec, pubCmdOf] at hpi
    | closeAuction =>
      cases i2 with
      | closeAuction =>
        simp [specStepFn, hp1, hp2, auctionSpec, auctionReleasePolicy]
      | submitBid _ _ => simp [auctionSpec, pubCmdOf] at hpi
      | queryStatus   => simp [auctionSpec, pubCmdOf] at hpi
    | queryStatus =>
      cases i2 with
      | queryStatus =>
        refine ⟨by simp [specStepFn, hp1, hp2],
                by simp [specStepFn, hp1, hp2, auctionSpec, auctionReleasePolicy], ?_⟩
        intro heff
        have ha1 : auctionReleasePolicy.authorized s1 .queryStatus (specStepFn s1 .queryStatus).2.1 := by
          simp [specStepFn, hp1, auctionReleasePolicy]
        have ha2 : auctionReleasePolicy.authorized s2 .queryStatus (specStepFn s2 .queryStatus).2.1 := by
          simp [specStepFn, hp2, auctionReleasePolicy]
        have hw := winner_eq_of_effectiveEq ha1 ha2 heff
        simp [specStepFn, hp1, hp2, auctionSpec, hw]
      | submitBid _ _ => simp [auctionSpec, pubCmdOf] at hpi
      | closeAuction  => simp [auctionSpec, pubCmdOf] at hpi

/-! ============================================================================
    2. Shared Target-Neutral Constant-Time Algorithm Layer (`auctionAlg`)
    ============================================================================ -/

/-- Packed canonical intermediate representation for the sealed-bid auction:
    `phaseFlag = 0` encodes `.bidding`, `phaseFlag = 1` encodes `.closed`;
    `secretBids` stores `(bid0, bid1)` in a fixed 2-slot sealed vault. -/
structure AlgAuctionState where
  phaseFlag  : Nat
  secretBids : Nat × Nat
  deriving DecidableEq, BEq, Repr

/-- Decode canonical algorithm representation to abstract `SpecAuctionState`. -/
def algToSpec (st : AlgAuctionState) : SpecAuctionState where
  phase := if st.phaseFlag == 0 then .bidding else .closed
  bid0  := st.secretBids.1
  bid1  := st.secretBids.2

/-- Constant-time branchless canonical algorithm step (fixed abstract step schedule). -/
def algStepFn (st : AlgAuctionState) (cmd : AuctionCmd) :
    AlgAuctionState × Outcome AuctionOut AuctionErr × List AuctionEff :=
  if st.phaseFlag == 0 then
    match cmd with
    | .submitBid false amt =>
      ({ st with secretBids := (amt, st.secretBids.2) }, .ok (.bidAccepted false), [.bidRecorded false])
    | .submitBid true amt =>
      ({ st with secretBids := (st.secretBids.1, amt) }, .ok (.bidAccepted true), [.bidRecorded true])
    | .closeAuction =>
      let w := winnerOf st.secretBids.1 st.secretBids.2
      ({ st with phaseFlag := 1 }, .ok (.winner w), [.winnerPublished w])
    | .queryStatus =>
      (st, .ok .statusOpen, [])
  else
    match cmd with
    | .queryStatus =>
      let w := winnerOf st.secretBids.1 st.secretBids.2
      (st, .ok (.winner w), [])
    | _ =>
      (st, .reject .auctionAlreadyClosed, [])

/-- Public constant-time abstract step count per `(phaseFlag, pubCmd)` — strictly
    independent of `secretBids`. -/
def algStepCost (phaseFlag : Nat) (pc : AuctionPubCmd) : Nat :=
  match phaseFlag == 0, pc with
  | true,  .submitBid _  => 3
  | true,  .closeAuction => 5
  | true,  .queryStatus  => 2
  | false, .queryStatus  => 4
  | false, _             => 2

def algContract : TransitionContract AlgAuctionState AuctionCmd AuctionOut AuctionErr AuctionEff where
  init   := fun st => st.phaseFlag = 0 ∧ st.secretBids = (0, 0)
  dom    := fun _ _ => True
  accept := fun st cmd =>
    if st.phaseFlag == 0 then True
    else match cmd with | .queryStatus => True | _ => False
  step   := fun st cmd st' out effs => algStepFn st cmd = (st', out, effs)
  inv    := fun st => st.phaseFlag ≤ 1

theorem algContract_invPreserved : InvPreserved algContract := by
  refine ⟨fun st hi => by simp [algContract, hi.1], ?_⟩
  intro st cmd st' out effs hinv _ hstep
  unfold algContract at hstep hinv ⊢
  dsimp only at hstep hinv ⊢
  by_cases hp : st.phaseFlag == 0
  · cases cmd with
    | submitBid b a =>
      cases b <;> simp [algStepFn, hp] at hstep <;> obtain ⟨rfl, _, _⟩ := hstep <;> exact hinv
    | closeAuction =>
      simp [algStepFn, hp] at hstep
      obtain ⟨rfl, _, _⟩ := hstep
      exact Nat.le_refl 1
    | queryStatus =>
      simp [algStepFn, hp] at hstep
      obtain ⟨rfl, _, _⟩ := hstep
      exact hinv
  · cases cmd with
    | submitBid _ _ => simp [algStepFn, hp] at hstep; obtain ⟨rfl, _, _⟩ := hstep; exact hinv
    | closeAuction  => simp [algStepFn, hp] at hstep; obtain ⟨rfl, _, _⟩ := hstep; exact hinv
    | queryStatus   => simp [algStepFn, hp] at hstep; obtain ⟨rfl, _, _⟩ := hstep; exact hinv

def algReleasePolicy : ReleasePolicy AlgAuctionState AuctionCmd AuctionOut AuctionErr Bool where
  name := "alg_auction_authorized_winner_on_close"
  authorized := fun st cmd out => auctionReleasePolicy.authorized (algToSpec st) cmd out
  release := fun st cmd out => auctionReleasePolicy.release (algToSpec st) cmd out
  auth_requires_ok := fun st cmd out h => auctionReleasePolicy.auth_requires_ok (algToSpec st) cmd out h

/-- Shared target-neutral algorithm `PairedRunSystem` with constant-time `ObsChannels`. -/
def auctionAlg : PairedRunSystem
    AlgAuctionState AuctionCmd AuctionOut AuctionErr AuctionEff
    (ObsChannels AuctionOut Nat Nat Bool Bool)
    AuctionPhase AuctionPubCmd (Outcome AuctionOut AuctionErr) (List AuctionEff)
    (ObsChannels AuctionOut Nat Nat Bool Bool) Bool where
  contract  := algContract
  run       := fun st cmd =>
    let (st', out, effs) := algStepFn st cmd
    let pubVal : AuctionOut :=
      match out with
      | .ok v     => v
      | .reject _ => .statusOpen
    some (st', out, effs,
      { pubOut    := pubVal
        timing    := algStepCost st.phaseFlag (pubCmdOf cmd)
        varLen    := 8
        selection := st.phaseFlag == 0
        recovery  := true })
  run_sound := fun st cmd st' out effs obs _ _ h => by
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, _⟩ := h
    rfl
  pubState  := fun st => (algToSpec st).phase
  pubIn     := pubCmdOf
  pubOut    := id
  pubEffs   := id
  pubObs    := id
  pol       := algReleasePolicy

private theorem algStepFn_commutes (st : AlgAuctionState) (cmd : AuctionCmd) :
    let rA := algStepFn st cmd
    let rS := specStepFn (algToSpec st) cmd
    algToSpec rA.1 = rS.1 ∧ rA.2.1 = rS.2.1 ∧ rA.2.2 = rS.2.2 := by
  by_cases hp : st.phaseFlag == 0
  · cases cmd with
    | submitBid b a =>
      cases b <;> simp [algStepFn, specStepFn, algToSpec, hp]
    | closeAuction =>
      simp [algStepFn, specStepFn, algToSpec, hp]
    | queryStatus =>
      simp [algStepFn, specStepFn, algToSpec, hp]
  · have hpf : (st.phaseFlag == 0) = false := Bool.eq_false_iff.mpr hp
    cases cmd with
    | submitBid _ _ => simp [algStepFn, specStepFn, algToSpec, hpf]
    | closeAuction  => simp [algStepFn, specStepFn, algToSpec, hpf]
    | queryStatus   => simp [algStepFn, specStepFn, algToSpec, hpf]

/-- Shared target-neutral proof term: `auctionAlg` refines `auctionSpec` via
    `PairedRunRefines.change_repr` (reused verbatim by BOTH RV64 and Wasm targets!). -/
theorem auctionAlg_refines_spec :
    PairedRunRefines (fun sc sa => algToSpec sc = sa)
      (ObsMap.id AuctionOut AuctionErr AuctionEff) id auctionAlg auctionSpec := by
  refine PairedRunRefines.change_repr algToSpec (ObsMap.id AuctionOut AuctionErr AuctionEff) id
    auctionAlg auctionSpec ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro sc ⟨hf, hb⟩
    simp [auctionSpec, auctionSpecContract, algToSpec, hf, hb]
  · intro _ _; trivial
  · intro _ _ _; exact Iff.rfl
  · intro sc cmd _ _
    by_cases h0 : sc.phaseFlag = 0
    · simp [auctionAlg, algContract, auctionSpec, auctionSpecContract, algToSpec, h0]
    · cases cmd <;> simp [auctionAlg, algContract, auctionSpec, auctionSpecContract, algToSpec, h0]
  · intro sc cmd sc' out effs _ _ hstep
    have hc := algStepFn_commutes sc cmd
    simp only [auctionAlg, algContract] at hstep
    simp only [auctionSpec, auctionSpecContract, ObsMap.id_mapOutcome, ObsMap.id_projectEffs]
    have h1 : sc' = (algStepFn sc cmd).1 := by rw [hstep]
    have h2 : out = (algStepFn sc cmd).2.1 := by rw [hstep]
    have h3 : effs = (algStepFn sc cmd).2.2 := by rw [hstep]
    rw [h1, h2, h3, hc.1, hc.2.1, hc.2.2]
  · intro _ _; exact Iff.rfl
  · intro _ _; exact Iff.rfl
  · intro _ _ h; simpa [auctionAlg, auctionSpec, ObsMap.id_mapOutcome] using h
  · intro _ _ h; simpa [auctionAlg, auctionSpec, ObsMap.id_projectEffs] using h
  · intro sc cmd o; simp [auctionAlg, auctionSpec, algReleasePolicy, ObsMap.id_mapOutcome]
  · intro sc cmd o _; simp [auctionAlg, auctionSpec, algReleasePolicy, ObsMap.id_mapOutcome]
  · intro _ _ h; exact h
  · intro sc cmd _ _
    refine ⟨Iff.rfl, ?_⟩
    intro sc' o eff obs hr
    have hc := algStepFn_commutes sc cmd
    simp only [auctionAlg, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl, rfl, _⟩ := hr
    simp only [auctionSpec, ObsMap.id_mapOutcome, ObsMap.id_projectEffs, Option.some.injEq, Prod.mk.injEq]
    exact ⟨_, hc.1.symm, hc.2.1.symm, hc.2.2.symm, rfl⟩
  · intro sc1 sc2 i1 i2 sc1' sc2' o1 o2 e1 e2 obsC1 obsC2 obsA1 obsA2 _ _ _ _ hps hpi _ _
      hrc1 hrc2 hra1 hra2 hobsA
    have hflagEq : (sc1.phaseFlag == 0) = (sc2.phaseFlag == 0) := by
      simp only [auctionAlg, algToSpec] at hps
      cases h1 : (sc1.phaseFlag == 0) <;> cases h2 : (sc2.phaseFlag == 0) <;>
        simp [h1, h2] at hps ⊢
    simp only [auctionAlg, Option.some.injEq, Prod.mk.injEq] at hrc1 hrc2
    simp only [auctionSpec, ObsMap.id_mapOutcome, ObsMap.id_projectEffs, Option.some.injEq, Prod.mk.injEq] at hra1 hra2
    obtain ⟨_, _, _, rfl⟩ := hrc1
    obtain ⟨_, _, _, rfl⟩ := hrc2
    obtain ⟨_, _, _, rfl⟩ := hra1
    obtain ⟨_, _, _, rfl⟩ := hra2
    have hpubOutEq :
        (match (specStepFn (algToSpec sc1) i1).2.1 with | .ok v => v | .reject _ => .statusOpen) =
        (match (specStepFn (algToSpec sc2) i2).2.1 with | .ok v => v | .reject _ => .statusOpen) :=
      congrArg ObsChannels.pubOut hobsA
    have hc1 := algStepFn_commutes sc1 i1
    have hc2 := algStepFn_commutes sc2 i2
    have hpubC :
        (match (algStepFn sc1 i1).2.1 with | .ok v => v | .reject _ => .statusOpen) =
        (match (algStepFn sc2 i2).2.1 with | .ok v => v | .reject _ => .statusOpen) := by
      simpa [hc1.2.1, hc2.2.1] using hpubOutEq
    have htimEq : algStepCost sc1.phaseFlag (pubCmdOf i1) = algStepCost sc2.phaseFlag (pubCmdOf i2) := by
      dsimp only [auctionAlg] at hpi
      unfold algStepCost
      rw [hflagEq, hpi]
    simp [auctionAlg, hpubC, htimEq, hflagEq]

/-- Shared `PairedRunNI` for the target-neutral algorithm layer. -/
theorem auctionAlg_ni : PairedRunNI auctionAlg :=
  auctionAlg_refines_spec.preserves_ni auctionSpec_ni

/-! ============================================================================
    3. Parametric Cross-Target Proof-Term Reuse Theorem
       (Instantiated identically by RV64 and Wasm target witnesses!)
    ============================================================================ -/

/-- Target-neutral constant-time observation schedule parameterized by target channel
    types `(Tim, Len, Sel, Rec)` depending ONLY on public `(phase, pubCmd)`. -/
structure TargetObsSchedule (Tim Len Sel Rec : Type) where
  timingOf    : AuctionPhase → AuctionPubCmd → Tim
  varLenOf    : AuctionPhase → AuctionPubCmd → Len
  selectionOf : AuctionPhase → AuctionPubCmd → Sel
  recoveryOf  : AuctionPhase → AuctionPubCmd → Rec

/-- Construct a target-specific `PairedRunSystem` from ANY target state representation
    `TargetState`, decoder `decode : TargetState → AlgAuctionState`, target transition
    `stepTarget`, and constant-time `TargetObsSchedule`. -/
def mkTargetAuctionSystem {TargetState Tim Len Sel Rec : Type}
    (initTarget : TargetState → Prop)
    (invTarget : TargetState → Prop)
    (decode : TargetState → AlgAuctionState)
    (stepTarget : TargetState → AuctionCmd → TargetState × Outcome AuctionOut AuctionErr × List AuctionEff)
    (sched : TargetObsSchedule Tim Len Sel Rec) :
    PairedRunSystem TargetState AuctionCmd AuctionOut AuctionErr AuctionEff
      (ObsChannels AuctionOut Tim Len Sel Rec)
      AuctionPhase AuctionPubCmd (Outcome AuctionOut AuctionErr) (List AuctionEff)
      (ObsChannels AuctionOut Tim Len Sel Rec) Bool where
  contract :=
    { init   := initTarget
      dom    := fun _ _ => True
      accept := fun st cmd => algContract.accept (decode st) cmd
      step   := fun st cmd st' out effs => stepTarget st cmd = (st', out, effs)
      inv    := invTarget }
  run := fun st cmd =>
    let (st', out, effs) := stepTarget st cmd
    let ph := (algToSpec (decode st)).phase
    let pc := pubCmdOf cmd
    let pubVal : AuctionOut :=
      match out with
      | .ok v     => v
      | .reject _ => .statusOpen
    some (st', out, effs,
      { pubOut    := pubVal
        timing    := sched.timingOf ph pc
        varLen    := sched.varLenOf ph pc
        selection := sched.selectionOf ph pc
        recovery  := sched.recoveryOf ph pc })
  run_sound := fun st cmd st' out effs obs _ _ h => by
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, _⟩ := h
    rfl
  pubState := fun st => (algToSpec (decode st)).phase
  pubIn    := pubCmdOf
  pubOut   := id
  pubEffs  := id
  pubObs   := id
  pol :=
    { name             := "target_auction_authorized_winner_on_close"
      authorized       := fun st cmd out => algReleasePolicy.authorized (decode st) cmd out
      release          := fun st cmd out => algReleasePolicy.release (decode st) cmd out
      auth_requires_ok := fun st cmd out h => algReleasePolicy.auth_requires_ok (decode st) cmd out h }

/-- **Flagship Shared Cross-Target Proof-Term Reuse Theorem (`auction_target_pairedRun_reuse`):**
    For ANY target machine (RV64, Wasm, etc.) whose state representation decodes to
    `AlgAuctionState` and whose observation schedule depends only on public `(phase, pubCmd)`,
    automatically composes the 3-step chain `Target → Alg → Spec` via `PairedRunRefines.comp`
    and discharges target `PairedRunNI` via `PairedRunRefines.preserves_ni`! -/
theorem auction_target_pairedRun_reuse {TargetState Tim Len Sel Rec : Type}
    (initTarget : TargetState → Prop)
    (invTarget : TargetState → Prop)
    (decode : TargetState → AlgAuctionState)
    (stepTarget : TargetState → AuctionCmd → TargetState × Outcome AuctionOut AuctionErr × List AuctionEff)
    (sched : TargetObsSchedule Tim Len Sel Rec)
    (hinit : ∀ st, initTarget st → algContract.init (decode st))
    (hinv  : ∀ st, invTarget st → algContract.inv (decode st))
    (hcomm : ∀ st cmd,
      let rT := stepTarget st cmd
      let rA := algStepFn (decode st) cmd
      decode rT.1 = rA.1 ∧ rT.2.1 = rA.2.1 ∧ rT.2.2 = rA.2.2) :
    let targetSys := mkTargetAuctionSystem initTarget invTarget decode stepTarget sched
    PairedRunRefines
      (relCompInv algContract.inv (fun sc sm => decode sc = sm) (fun sm sa => algToSpec sm = sa))
      ((ObsMap.id AuctionOut AuctionErr AuctionEff).comp (ObsMap.id AuctionOut AuctionErr AuctionEff))
      (id ∘ id)
      targetSys auctionSpec ∧
    PairedRunNI targetSys := by
  intro targetSys
  have hStep1 : PairedRunRefines (fun sc sm => decode sc = sm)
      (ObsMap.id AuctionOut AuctionErr AuctionEff) id targetSys auctionAlg := by
    refine PairedRunRefines.change_repr decode (ObsMap.id AuctionOut AuctionErr AuctionEff) id
      targetSys auctionAlg hinit hinv (fun _ _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl)
      ?_ (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
      (fun _ _ h => by simpa [targetSys, mkTargetAuctionSystem, auctionAlg, ObsMap.id_mapOutcome] using h)
      (fun _ _ h => by simpa [targetSys, mkTargetAuctionSystem, auctionAlg, ObsMap.id_projectEffs] using h)
      (fun _ _ _ => by simp [targetSys, mkTargetAuctionSystem, auctionAlg, ObsMap.id_mapOutcome])
      (fun st cmd o _ => by
        simp [targetSys, mkTargetAuctionSystem, auctionAlg, ObsMap.id_mapOutcome])
      (fun _ _ h => h)
      ?_ ?_
    · intro st cmd st' out effs _ _ hstep
      have hc := hcomm st cmd
      simp only [targetSys, mkTargetAuctionSystem] at hstep
      simp only [auctionAlg, algContract, ObsMap.id_mapOutcome, ObsMap.id_projectEffs]
      have h1 : st' = (stepTarget st cmd).1 := by rw [hstep]
      have h2 : out = (stepTarget st cmd).2.1 := by rw [hstep]
      have h3 : effs = (stepTarget st cmd).2.2 := by rw [hstep]
      rw [h1, h2, h3, hc.1, hc.2.1, hc.2.2]
    · intro st cmd _ _
      refine ⟨Iff.rfl, ?_⟩
      intro st' o eff obs hr
      have hc := hcomm st cmd
      simp only [targetSys, mkTargetAuctionSystem, Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl, rfl, _⟩ := hr
      simp only [auctionAlg, ObsMap.id_mapOutcome, ObsMap.id_projectEffs, Option.some.injEq, Prod.mk.injEq]
      exact ⟨_, hc.1.symm, hc.2.1.symm, hc.2.2.symm, rfl⟩
    · intro st1 st2 i1 i2 st1' st2' o1 o2 e1 e2 obsC1 obsC2 obsA1 obsA2 _ _ _ _ hps hpi _ _
        hrc1 hrc2 hra1 hra2 hobsA
      simp only [targetSys, mkTargetAuctionSystem, Option.some.injEq, Prod.mk.injEq] at hrc1 hrc2
      simp only [auctionAlg, ObsMap.id_mapOutcome, ObsMap.id_projectEffs, Option.some.injEq, Prod.mk.injEq] at hra1 hra2
      obtain ⟨_, _, _, rfl⟩ := hrc1
      obtain ⟨_, _, _, rfl⟩ := hrc2
      obtain ⟨_, _, _, rfl⟩ := hra1
      obtain ⟨_, _, _, rfl⟩ := hra2
      have hpubOutEq :
          (match (algStepFn (decode st1) i1).2.1 with | .ok v => v | .reject _ => .statusOpen) =
          (match (algStepFn (decode st2) i2).2.1 with | .ok v => v | .reject _ => .statusOpen) :=
        congrArg ObsChannels.pubOut hobsA
      have hc1 := hcomm st1 i1
      have hc2 := hcomm st2 i2
      have hpubC :
          (match (stepTarget st1 i1).2.1 with | .ok v => v | .reject _ => .statusOpen) =
          (match (stepTarget st2 i2).2.1 with | .ok v => v | .reject _ => .statusOpen) := by
        simpa [hc1.2.1, hc2.2.1] using hpubOutEq
      simp only [targetSys, mkTargetAuctionSystem] at hps hpi ⊢
      rw [hpubC, hps, hpi]
  have hComp := PairedRunRefines.comp algContract_invPreserved hStep1 auctionAlg_refines_spec
  exact ⟨hComp, hComp.preserves_ni auctionSpec_ni⟩

end AuR3.Auction.Shared
