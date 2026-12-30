/-
  WrelaTargets.Domains.Handoff.MixedHistory:
  Mixed-history live-replacement laws for Design Contract E (AU-H3).

  Establishes and machine-checks four pillars building directly on:
  - `WrelaTargets.Domains.Handoff.Judgment` (AU-H1)
  - `WrelaCore.Refinement.{Basic, Composition, Histories, CoupledProb}` (AU-R1/R2/R3)
  - `WrelaTargets.Domains.Interactions` (AU-I1)

  Four core theorem families:
  1. Prefix/continuation handoff rule & composition over successive eligible cuts:
     preserves ALL inherited authority grants, exact remaining lease ticks/deadlines,
     pending calls, outbox cursor/pending/dedup obligations, Interaction profile
     retention/expiry laws, and fenced owner epoch monotonicity — NOT merely data conversion.
  2. Progress under unbounded replacement attempts (`ServiceWindowProgress` &
     `wf_replacement_progress`): bounded quiescence + minimum service window
     (`0 < minServiceWindow`, lexicographic well-founded rank via `prod_lex_wf`)
     prevents an adversarial infinite stream of authorized switch proposals from
     perpetually deferring ANY accepted request (for all `target : Nat`), while
     an indefinitely preempting switch policy (`minServiceWindow = 0` / no window)
     starves forever and admits no well-founded progress measure.
  3. Paired-run secrecy across mixed histories (`MixedPairedRunNI` & multi-step
     `MixedPairedTraceNI`): switch selection policies MUST respect
     `PublicSwitchInvariant` (bridged to AU-H1's `MixedHistoryLaws.publicSwitchInvariance`),
     preserving termination, release authorization, and all 5 `ObsChannels`
     (public output, timing/branch cost, variable length, selection, recovery) across
     single and successive cuts — proving ordinary state equality is insufficient and
     secret-conditioned switching leaks even when both realizations satisfy `PairedRunNI`.
  4. Conditional-distribution preservation across mixed histories
     (`MixedCondDistPreservation`): using exact float-free
     `FiniteDist`, `bindJoint`, `condDist`, `DistPushforwardRefines`, `CouplingRefines`,
     and `SafeDistRefines`, proves mid-experiment handoff at ANY cut position
     (`beforeStage1`, `afterStage1`, `afterStage2`) and across successive cuts preserves
     BOTH exact conditional continuation distributions AND exact full joint distributions
     plus universal worst-case safety, while refuting biased restarts and resampling.

  Trust & isolation invariants:
  - Tier 0B domain module under `WrelaTargets.Domains.Handoff`.
  - ZERO transitive imports from `WrelaCore.Isa.Rv64`, `WrelaCore.Core.HyperProbReflect`,
    or `WrelaCI`.
  - Strictly standard Lean foundations (`propext`, `Quot.sound`, `Classical.choice`).
  - Zero `sorry`, custom axioms, `native_decide`, `bv_decide`, `unsafe`, `partial`,
    `implemented_by`, or IEEE-754 floats.
-/
import WrelaTargets.Domains.Handoff.Judgment
import WrelaCore.Refinement.Basic
import WrelaCore.Refinement.Composition
import WrelaCore.Refinement.Histories
import WrelaCore.Refinement.CoupledProb
import WrelaTargets.Domains.Interactions

namespace WrelaTargets.Domains.Handoff.MixedHistory

open WrelaCore.Core.RelationalContract
open WrelaCore.Refinement
open WrelaTargets.Domains.Handoff.Judgment
open WrelaTargets.Domains.Interactions

/-! ============================================================================
    SECTION 1: Inherited Obligations, Grants, Deadlines, Outbox & Interactions
    ============================================================================ -/

/-- Symmetry of `ObligationsPreserved`. -/
theorem obligationsPreserved_symm {oA oB : ObligationState}
    (h : ObligationsPreserved oA oB) : ObligationsPreserved oB oA :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.1.symm,
   h.2.2.2.2.1.symm, h.2.2.2.2.2.1.symm, h.2.2.2.2.2.2.symm⟩

/-- Transitivity of `ObligationsPreserved` across successive cuts. -/
theorem obligationsPreserved_trans {o1 o2 o3 : ObligationState}
    (h12 : ObligationsPreserved o1 o2) (h23 : ObligationsPreserved o2 o3) :
    ObligationsPreserved o1 o3 :=
  ⟨h23.1.trans h12.1, h23.2.1.trans h12.2.1, h23.2.2.1.trans h12.2.2.1,
   h23.2.2.2.1.trans h12.2.2.2.1, h23.2.2.2.2.1.trans h12.2.2.2.2.1,
   h23.2.2.2.2.2.1.trans h12.2.2.2.2.2.1, h23.2.2.2.2.2.2.trans h12.2.2.2.2.2.2⟩

/-- Exact preservation of every active lease obligation (exact list equality preserving
    multiplicity, remaining ticks, total ticks, elapsed ticks, epoch, and holder — strictly
    forbidding deadline reset or multiplicity swaps). -/
def LeaseRemainingPreserved (oA oB : ObligationState) : Prop :=
  oB.leases = oA.leases

/-- Exact authorization check for an inherited capability grant at `(ownerEpoch, clockEpoch)`:
    the grant must be present (not revoked) and its `epochBound` must cover both epochs. -/
def GrantAuthorized (obls : ObligationState) (ownerEpoch clockEpoch : Nat)
    (grantId : Nat) (cap : String) : Prop :=
  ∃ g ∈ obls.grants,
    g.grantId = grantId ∧
    g.capabilityTag = cap ∧
    ownerEpoch ≤ g.epochBound ∧
    clockEpoch ≤ g.epochBound

/-- Exact preservation of all pending calls, durable outbox cursor/entries, deduplication
    identities, and clock/entropy policy across a cut. -/
def OutboxAndCallsPreserved (oA oB : ObligationState) : Prop :=
  oB.pendingCalls = oA.pendingCalls ∧
  oB.outboxCursor = oA.outboxCursor ∧
  oB.outboxPending = oA.outboxPending ∧
  oB.dedupIds = oA.dedupIds ∧
  oB.clockEntropy = oA.clockEntropy

/-- `ObligationsPreserved` implies exact lease remaining-tick preservation, exact grant
    set preservation, and exact pending-call/outbox/dedup preservation. -/
theorem obligationsPreserved_extracts_all {oA oB : ObligationState}
    (h : ObligationsPreserved oA oB) :
    LeaseRemainingPreserved oA oB ∧
    OutboxAndCallsPreserved oA oB ∧
    (∀ ownerEpoch clockEpoch gid cap,
      GrantAuthorized oB ownerEpoch clockEpoch gid cap ↔
      GrantAuthorized oA ownerEpoch clockEpoch gid cap) := by
  have hLeases : oB.leases = oA.leases := h.2.2.2.2.2.1
  have hGrants : oB.grants = oA.grants := h.2.2.2.2.1
  refine ⟨hLeases,
          ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.2⟩, ?_⟩
  intro ownerEpoch clockEpoch gid cap
  simp [GrantAuthorized, hGrants]

/-- Monotonic owner epoch advancement NEVER widens authority: any capability authorized
    at the new post-handoff owner epoch under preserved obligations was already authorized
    at the pre-handoff owner epoch, and any grant whose `epochBound < owB.ownerEpoch` is
    automatically invalidated (refusing stale pre-epoch capabilities). -/
theorem owner_advance_narrows_grants {oA oB : ObligationState}
    {owA owB : OwnerBinding} {clockEpoch gid : Nat} {cap : String}
    (hObl : ObligationsPreserved oA oB)
    (hMono : OwnerMonotone owA owB) :
    (GrantAuthorized oB owB.ownerEpoch clockEpoch gid cap →
      GrantAuthorized oA owA.ownerEpoch clockEpoch gid cap) ∧
    ((∀ g ∈ oA.grants, g.grantId = gid → g.epochBound < owB.ownerEpoch) →
      ¬ GrantAuthorized oB owB.ownerEpoch clockEpoch gid cap) := by
  have hEpochLe : owA.ownerEpoch ≤ owB.ownerEpoch := by
    rcases hMono.2.1 with hlt | ⟨heq, _⟩
    · exact Nat.le_of_lt hlt
    · exact Nat.le_of_eq heq
  have hGrants : oB.grants = oA.grants := hObl.2.2.2.2.1
  constructor
  · rintro ⟨g, hmem, hgid, hcap, hown, hclk⟩
    rw [hGrants] at hmem
    exact ⟨g, hmem, hgid, hcap, Nat.le_trans hEpochLe hown, hclk⟩
  · intro hexp ⟨g, hmem, hgid, _, hown, _⟩
    rw [hGrants] at hmem
    have hlt := hexp g hmem hgid
    omega

/-- Direct bridge to `WrelaTargets.Domains.Interactions`:
    any pending durable effect bound to a handoff cut stays `.retainedActive` under
    `evaluatePostCommitExpiry` across ALL clock observations, and any expiring effect
    evaluates identically against `expiringWithinWindow` when `clockEpoch` is preserved. -/
theorem handoff_preserves_interaction_expiry_laws
    {oA oB : ObligationState} (hObl : ObligationsPreserved oA oB)
    (obs : Observation) (e : EffectIntent) (comp : Option Nat) :
    (e.law.profileKind = .durable →
      evaluatePostCommitExpiry obs e comp = .retainedActive e) ∧
    (oB.clockEntropy.clockEpoch = oA.clockEntropy.clockEpoch ∧
      (obs.clockEpoch = oA.clockEntropy.clockEpoch →
        expiringWithinWindow { obs with clockEpoch := oB.clockEntropy.clockEpoch } e =
        expiringWithinWindow obs e)) := by
  have hClk : oB.clockEntropy.clockEpoch = oA.clockEntropy.clockEpoch :=
    congrArg ClockEntropyPolicy.clockEpoch hObl.2.2.2.2.2.2
  refine ⟨fun hdur => post_commit_expiry_never_deletes_durable obs e comp hdur, hClk, ?_⟩
  intro hEq
  have hObsEq : ({ obs with clockEpoch := oB.clockEntropy.clockEpoch } : Observation) = obs := by
    cases obs
    simp only [hClk, ← hEq]
  rw [hObsEq]

/-- Universal refutation of deadline reset: if an eligible reachable cut `kA` transfers
    to `kB` whose lease list differs from `kA.obligations.leases` (e.g., resetting elapsed
    ticks `4 → 0` to inflate remaining ticks `1 → 5`), `Replaceable` is strictly FALSE. -/
theorem refute_deadline_reset {PubA PrivA PubB PrivB In Obs : Type}
    {contract : HistoryContract In Obs}
    {A : Realization PubA PrivA In Obs}
    {B : Realization PubB PrivB In Obs}
    {boundary : HandoffBoundary PubA PrivA PubB PrivB In Obs}
    {h : List (TraceEvent In Obs)} {kA : LiveCut PubA PrivA} {kB : LiveCut PubB PrivB}
    (hCov : CoveredHistory A h kA)
    (hElig : boundary.eligible kA)
    (hTrans : boundary.transfer kA kB)
    (hNe : kB.obligations.leases ≠ kA.obligations.leases) :
    ¬ Replaceable contract A B boundary := by
  intro hRep
  have hPres := (hRep.transferPreserves h kA kB hCov hElig hTrans).2.1
  exact hNe hPres.2.2.2.2.2.1

/-- Universal refutation of stale/forged capability resurrection across handoff:
    if an eligible reachable cut `kA` transfers to `kB` with an altered grant list
    (e.g., resurrecting a revoked grant or inflating `epochBound`), `Replaceable` is FALSE. -/
theorem refute_stale_grant_forgery {PubA PrivA PubB PrivB In Obs : Type}
    {contract : HistoryContract In Obs}
    {A : Realization PubA PrivA In Obs}
    {B : Realization PubB PrivB In Obs}
    {boundary : HandoffBoundary PubA PrivA PubB PrivB In Obs}
    {h : List (TraceEvent In Obs)} {kA : LiveCut PubA PrivA} {kB : LiveCut PubB PrivB}
    (hCov : CoveredHistory A h kA)
    (hElig : boundary.eligible kA)
    (hTrans : boundary.transfer kA kB)
    (hNe : kB.obligations.grants ≠ kA.obligations.grants) :
    ¬ Replaceable contract A B boundary := by
  intro hRep
  have hPres := (hRep.transferPreserves h kA kB hCov hElig hTrans).2.1
  exact hNe hPres.2.2.2.2.1

/-! ============================================================================
    SECTION 2: Prefix/Continuation Handoff Rule & Successive-Cut Composition
    ============================================================================ -/

/-- A realization preserves its invariant across every `step` and `crash`. -/
def StepPreservesInv {Pub Priv In Obs : Type} (R : Realization Pub Priv In Obs) : Prop :=
  (∀ k, R.init k → R.inv k) ∧
  (∀ k1 i k2 o, R.inv k1 → R.step k1 i k2 o → R.inv k2) ∧
  (∀ k1 k2 o, R.inv k1 → R.crash k1 k2 o → R.inv k2)

theorem runFrom_preserves_inv {Pub Priv In Obs : Type} {R : Realization Pub Priv In Obs}
    (hPres : StepPreservesInv R) {k0 k1 : LiveCut Pub Priv} {tr : List (TraceEvent In Obs)}
    (hInv0 : R.inv k0) (hRun : RunFrom R k0 tr k1) : R.inv k1 := by
  induction hRun with
  | nil => exact hInv0
  | step hs _ ih => exact ih (hPres.2.1 _ _ _ _ hInv0 hs)
  | crash hc _ ih => exact ih (hPres.2.2 _ _ _ hInv0 hc)

/-- A realization maintains fenced monotonic ownership across its own transitions. -/
def OwnerPreservingSteps {Pub Priv In Obs : Type} (R : Realization Pub Priv In Obs) : Prop :=
  (∀ k, R.inv k → k.owner.fenced = true) ∧
  (∀ k1 i k2 o, R.inv k1 → R.step k1 i k2 o → OwnerMonotone k1.owner k2.owner) ∧
  (∀ k1 k2 o, R.inv k1 → R.crash k1 k2 o → OwnerMonotone k1.owner k2.owner)

theorem runFrom_ownerMonotone {Pub Priv In Obs : Type} {R : Realization Pub Priv In Obs}
    (hInvP : StepPreservesInv R) (hOwnP : OwnerPreservingSteps R)
    {k0 k1 : LiveCut Pub Priv} {tr : List (TraceEvent In Obs)}
    (hInv0 : R.inv k0) (hRun : RunFrom R k0 tr k1) :
    OwnerMonotone k0.owner k1.owner := by
  induction hRun with
  | nil => exact ownerMonotone_refl _ (hOwnP.1 _ hInv0)
  | step hs _ ih =>
    exact ownerMonotone_trans (hOwnP.2.1 _ _ _ _ hInv0 hs) (ih (hInvP.2.1 _ _ _ _ hInv0 hs))
  | crash hc _ ih =>
    exact ownerMonotone_trans (hOwnP.2.2 _ _ _ hInv0 hc) (ih (hInvP.2.2 _ _ _ hInv0 hc))

/-- Witness of a single-cut mixed execution: prefix `h1` on `A` ending at eligible cut `kA`,
    transfer `kA → kB`, and continuation `h2` on `B` ending at `kB'`. -/
structure MixedExec1 {PubA PrivA PubB PrivB In Obs : Type}
    (A : Realization PubA PrivA In Obs)
    (B : Realization PubB PrivB In Obs)
    (bAB : HandoffBoundary PubA PrivA PubB PrivB In Obs)
    (h1 h2 : List (TraceEvent In Obs))
    (kA : LiveCut PubA PrivA) (kB kB' : LiveCut PubB PrivB) : Prop where
  prefixCovered : CoveredHistory A h1 kA
  cutEligible   : bAB.eligible kA
  transferred   : bAB.transfer kA kB
  contRun       : RunFrom B kB h2 kB'

/-- **Theorem 1 (Prefix/Continuation Handoff Rule):**
    Under `Replaceable contract A B bAB`, every single-cut mixed execution produces a
    legal composite history `h1 ++ h2` (and legal prefix `h1`), preserves ALL obligations
    (leases, grants, pending calls, outbox/dedup, clock/entropy policy), and enforces
    fenced monotonic owner progression. -/
theorem prefix_continuation_handoff_sound {PubA PrivA PubB PrivB In Obs : Type}
    {contract : HistoryContract In Obs}
    {A : Realization PubA PrivA In Obs}
    {B : Realization PubB PrivB In Obs}
    {bAB : HandoffBoundary PubA PrivA PubB PrivB In Obs}
    {h1 h2 : List (TraceEvent In Obs)}
    {kA : LiveCut PubA PrivA} {kB kB' : LiveCut PubB PrivB}
    (hRep : Replaceable contract A B bAB)
    (hExec : MixedExec1 A B bAB h1 h2 kA kB kB') :
    contract.legalHistory (h1 ++ h2) ∧
    contract.legalHistory h1 ∧
    ObligationsPreserved kA.obligations kB.obligations ∧
    LeaseRemainingPreserved kA.obligations kB.obligations ∧
    OutboxAndCallsPreserved kA.obligations kB.obligations ∧
    OwnerMonotone kA.owner kB.owner := by
  have hLegMap := hRep.continuationSound h1 kA kB h2 kB'
    hExec.prefixCovered hExec.cutEligible hExec.transferred hExec.contRun
  have hMapEq : h2.map bAB.obsProject = h2 := by
    have hFn : bAB.obsProject = id := funext hRep.obsProjectFaithful
    rw [hFn, List.map_id]
  rw [hMapEq] at hLegMap
  have hPres := hRep.transferPreserves h1 kA kB hExec.prefixCovered hExec.cutEligible hExec.transferred
  have hExt := obligationsPreserved_extracts_all hPres.2.1
  exact ⟨hLegMap, contract.prefixClosed h1 h2 hLegMap,
         hPres.2.1, hExt.1, hExt.2.1, hPres.2.2.2⟩

/-- History-prefix-aware composable handoff judgment `CutComposable` extending AU-H1's
    `Replaceable`: tracks a history-cut compatibility invariant `histCompat` so cuts
    reached after an earlier handoff compose seamlessly across arbitrary cut chains. -/
structure CutComposable {PubA PrivA PubB PrivB In Obs : Type}
    (contract : HistoryContract In Obs)
    (histCompatA : List (TraceEvent In Obs) → LiveCut PubA PrivA → Prop)
    (histCompatB : List (TraceEvent In Obs) → LiveCut PubB PrivB → Prop)
    (A : Realization PubA PrivA In Obs)
    (B : Realization PubB PrivB In Obs)
    (bAB : HandoffBoundary PubA PrivA PubB PrivB In Obs) : Prop where
  replaceable               : Replaceable contract A B bAB
  coveredImpliesCompat      : ∀ h kA, CoveredHistory A h kA → histCompatA h kA
  compatImpliesInv          : ∀ h kA, histCompatA h kA → A.inv kA
  transferEstablishesCompat : ∀ h kA kB,
    histCompatA h kA → bAB.eligible kA → bAB.transfer kA kB →
    B.inv kB ∧ histCompatB h kB ∧
    ObligationsPreserved kA.obligations kB.obligations ∧
    OwnerMonotone kA.owner kB.owner
  transferExistsFromCompat  : ∀ h kA,
    histCompatA h kA → bAB.eligible kA →
    ∃ kB, bAB.transfer kA kB ∧ B.inv kB ∧ histCompatB h kB ∧
      ObligationsPreserved kA.obligations kB.obligations ∧
      OwnerMonotone kA.owner kB.owner
  compatContinuationSound   : ∀ h kA kB tr kB',
    histCompatA h kA → bAB.eligible kA → bAB.transfer kA kB →
    RunFrom B kB tr kB' →
    contract.legalHistory (h ++ tr.map bAB.obsProject)
  compatCrashSound          : ∀ h kA kRec obs tr kA',
    histCompatA h kA → bAB.eligible kA → bAB.preCommitCrash kA kRec obs →
    RunFrom A kRec tr kA' →
    contract.legalHistory (h ++ (.crash obs :: tr).map bAB.obsProject)

/-- History-compatibility preservation along `RunFrom R`. -/
def RunPreservesCompat {Pub Priv In Obs : Type}
    (histCompat : List (TraceEvent In Obs) → LiveCut Pub Priv → Prop)
    (R : Realization Pub Priv In Obs) : Prop :=
  ∀ h k1 tr k2, histCompat h k1 → RunFrom R k1 tr k2 → histCompat (h ++ tr) k2

/-- Witness of a two-cut mixed execution `A ──[k1]──► B ──[k2]──► C`:
    prefix `h1` on `A` to eligible cut `kA1`, transfer to `kB1`, middle run `h2` on `B`
    to eligible cut `kB2`, transfer to `kC2`, and suffix `h3` on `C` to `kC3`. -/
structure MixedExec2 {PubA PrivA PubB PrivB PubC PrivC In Obs : Type}
    (A : Realization PubA PrivA In Obs)
    (B : Realization PubB PrivB In Obs)
    (C : Realization PubC PrivC In Obs)
    (bAB : HandoffBoundary PubA PrivA PubB PrivB In Obs)
    (bBC : HandoffBoundary PubB PrivB PubC PrivC In Obs)
    (h1 h2 h3 : List (TraceEvent In Obs))
    (kA1 : LiveCut PubA PrivA)
    (kB1 kB2 : LiveCut PubB PrivB)
    (kC2 kC3 : LiveCut PubC PrivC) : Prop where
  prefixCovered : CoveredHistory A h1 kA1
  cut1Eligible  : bAB.eligible kA1
  transfer1     : bAB.transfer kA1 kB1
  midRun        : RunFrom B kB1 h2 kB2
  cut2Eligible  : bBC.eligible kB2
  transfer2     : bBC.transfer kB2 kC2
  suffixRun     : RunFrom C kC2 h3 kC3

/-- **Theorem 2 (Successive-Cut Composition `A ──[k1]──► B ──[k2]──► C`):**
    Composing two successive eligible cuts preserves:
    1. Full composite history legality `contract.legalHistory (h1 ++ h2 ++ h3)` (plus every prefix),
    2. Full obligation preservation (grants, leases, pending calls, outbox/dedup) at BOTH cuts,
    3. End-to-end fenced monotonic owner epoch progression `OwnerMonotone kA1.owner kC2.owner`,
    4. Pre-commit crash recovery legality at cut 2 (and cut 1 via `hAB.replaceable`). -/
theorem compose_successive_cuts
    {PubA PrivA PubB PrivB PubC PrivC In Obs : Type}
    {contract : HistoryContract In Obs}
    {compatA : List (TraceEvent In Obs) → LiveCut PubA PrivA → Prop}
    {compatB : List (TraceEvent In Obs) → LiveCut PubB PrivB → Prop}
    {compatC : List (TraceEvent In Obs) → LiveCut PubC PrivC → Prop}
    {A : Realization PubA PrivA In Obs}
    {B : Realization PubB PrivB In Obs}
    {C : Realization PubC PrivC In Obs}
    {bAB : HandoffBoundary PubA PrivA PubB PrivB In Obs}
    {bBC : HandoffBoundary PubB PrivB PubC PrivC In Obs}
    {h1 h2 h3 : List (TraceEvent In Obs)}
    {kA1 : LiveCut PubA PrivA} {kB1 kB2 : LiveCut PubB PrivB} {kC2 kC3 : LiveCut PubC PrivC}
    (hAB : CutComposable contract compatA compatB A B bAB)
    (hBC : CutComposable contract compatB compatC B C bBC)
    (hBCompatRun : RunPreservesCompat compatB B)
    (hBInv : StepPreservesInv B)
    (hBOwn : OwnerPreservingSteps B)
    (hExec : MixedExec2 A B C bAB bBC h1 h2 h3 kA1 kB1 kB2 kC2 kC3) :
    contract.legalHistory (h1 ++ h2 ++ h3) ∧
    contract.legalHistory (h1 ++ h2) ∧
    contract.legalHistory h1 ∧
    ObligationsPreserved kA1.obligations kB1.obligations ∧
    ObligationsPreserved kB2.obligations kC2.obligations ∧
    OwnerMonotone kA1.owner kC2.owner ∧
    (∀ kRec obs tr kB',
      bBC.preCommitCrash kB2 kRec obs → RunFrom B kRec tr kB' →
      contract.legalHistory ((h1 ++ h2) ++ (.crash obs :: tr))) := by
  have hcA1 : compatA h1 kA1 := hAB.coveredImpliesCompat h1 kA1 hExec.prefixCovered
  obtain ⟨hInvB1, hcB1, hObl1, hOwn1⟩ :=
    hAB.transferEstablishesCompat h1 kA1 kB1 hcA1 hExec.cut1Eligible hExec.transfer1
  have hcB2 : compatB (h1 ++ h2) kB2 := hBCompatRun h1 kB1 h2 kB2 hcB1 hExec.midRun
  obtain ⟨_, _, hObl2, hOwn2⟩ :=
    hBC.transferEstablishesCompat (h1 ++ h2) kB2 kC2 hcB2 hExec.cut2Eligible hExec.transfer2
  have hLeg3Map := hBC.compatContinuationSound (h1 ++ h2) kB2 kC2 h3 kC3
    hcB2 hExec.cut2Eligible hExec.transfer2 hExec.suffixRun
  have hMap3 : h3.map bBC.obsProject = h3 := by
    have hFn : bBC.obsProject = id := funext hBC.replaceable.obsProjectFaithful
    rw [hFn, List.map_id]
  rw [hMap3] at hLeg3Map
  have hLeg12 : contract.legalHistory (h1 ++ h2) := contract.prefixClosed (h1 ++ h2) h3 hLeg3Map
  have hLeg1 : contract.legalHistory h1 := contract.prefixClosed h1 h2 hLeg12
  have hOwnMid : OwnerMonotone kB1.owner kB2.owner :=
    runFrom_ownerMonotone hBInv hBOwn hInvB1 hExec.midRun
  have hOwnEnd : OwnerMonotone kA1.owner kC2.owner :=
    ownerMonotone_trans (ownerMonotone_trans hOwn1 hOwnMid) hOwn2
  refine ⟨hLeg3Map, hLeg12, hLeg1, hObl1, hObl2, hOwnEnd, ?_⟩
  intro kRec obs tr kB' hCrash hRunRec
  have hCrashMap := hBC.compatCrashSound (h1 ++ h2) kB2 kRec obs tr kB' hcB2 hExec.cut2Eligible hCrash hRunRec
  have hMapC : (.crash obs :: tr).map bBC.obsProject = .crash obs :: tr := by
    have hFn : bBC.obsProject = id := funext hBC.replaceable.obsProjectFaithful
    rw [hFn, List.map_id]
  rwa [hMapC] at hCrashMap

/-- Monotone security/stricter-requirement rank on `CutClass`:
    ensures composite boundaries NEVER downgrade stricter classes (`.reprChanging`,
    `.outstandingEffect`, `.leaseConcurrent`, `.probabilisticSecret`, `.distributed`)
    to weaker classes (`.stateless`, `.quiescent`, `.checkpoint`). -/
def cutClassRank : CutClass → Nat
  | .stateless           => 0
  | .quiescent           => 1
  | .checkpoint          => 2
  | .reprChanging        => 3
  | .outstandingEffect   => 4
  | .leaseConcurrent     => 5
  | .probabilisticSecret => 6
  | .distributed         => 7

/-- Conservative semilattice join on `CutClass` (commutative, associative, idempotent). -/
def joinCutClass (c1 c2 : CutClass) : CutClass :=
  if cutClassRank c1 ≤ cutClassRank c2 then c2 else c1

/-- Monotone rank on `TransferMode`: ensures composite boundaries NEVER launder
    non-`.codeOnly` modes (`.direct`, `.canonical`, `.incremental`) down to `.codeOnly`. -/
def transferModeRank : TransferMode → Nat
  | .codeOnly    => 0
  | .direct      => 1
  | .canonical   => 2
  | .incremental => 3

/-- Conservative semilattice join on `TransferMode` (commutative, associative, idempotent). -/
def joinTransferMode (m1 m2 : TransferMode) : TransferMode :=
  if transferModeRank m1 ≤ transferModeRank m2 then m2 else m1

/-- If `joinCutClass c1 c2 = .probabilisticSecret`, then at least one component cut class
    was `.probabilisticSecret`. -/
theorem joinCutClass_eq_probabilisticSecret {c1 c2 : CutClass}
    (h : joinCutClass c1 c2 = .probabilisticSecret) :
    c1 = .probabilisticSecret ∨ c2 = .probabilisticSecret := by
  cases c1 <;> cases c2 <;> simp [joinCutClass, cutClassRank] at h ⊢

/-- Conservative boundary join preserves `(cutClassSupport cls mode).isSupported = true`
    while forbidding any downgrade to `.codeOnly` or weaker `CutClass`. -/
theorem cutClassSupport_join {c1 c2 : CutClass} {m1 m2 : TransferMode}
    (h1 : (cutClassSupport c1 m1).isSupported = true)
    (h2 : (cutClassSupport c2 m2).isSupported = true) :
    (cutClassSupport (joinCutClass c1 c2) (joinTransferMode m1 m2)).isSupported = true := by
  have hNotDist : joinCutClass c1 c2 ≠ .distributed := by
    cases c1 <;> cases c2 <;>
      simp [cutClassSupport, CutSupportStatus.isSupported] at h1 h2 <;>
      simp [joinCutClass, cutClassRank]
  cases hm : joinTransferMode m1 m2 with
  | codeOnly =>
    have hm1 : m1 = .codeOnly := by
      cases m1 <;> cases m2 <;> simp [joinTransferMode, transferModeRank] at hm ⊢
    have hm2 : m2 = .codeOnly := by
      cases m1 <;> cases m2 <;> simp [joinTransferMode, transferModeRank] at hm ⊢
    subst hm1; subst hm2
    cases c1 <;> cases c2 <;>
      simp [cutClassSupport, CutSupportStatus.isSupported] at h1 h2 <;>
      simp [joinCutClass, cutClassRank, cutClassSupport, CutSupportStatus.isSupported]
  | direct =>
    cases hc : joinCutClass c1 c2 <;> first | exact absurd hc hNotDist | rfl
  | canonical =>
    cases hc : joinCutClass c1 c2 <;> first | exact absurd hc hNotDist | rfl
  | incremental =>
    cases hc : joinCutClass c1 c2 <;> first | exact absurd hc hNotDist | rfl

/-- Direct composite boundary for back-to-back handoff `A → B → C`.
    Conservatively joins `cutClass`, `transferMode`, `requireNoSecretBias`, and
    `requireCondDistLaw` so stricter security flags and non-`.codeOnly` / stricter
    cut-class obligations on EITHER stage can NEVER be stripped or downgraded. -/
def composeBoundaries {PubA PrivA PubB PrivB PubC PrivC In Obs : Type}
    (bAB : HandoffBoundary PubA PrivA PubB PrivB In Obs)
    (bBC : HandoffBoundary PubB PrivB PubC PrivC In Obs) :
    HandoffBoundary PubA PrivA PubC PrivC In Obs where
  cutClass            := joinCutClass bAB.cutClass bBC.cutClass
  transferMode        := joinTransferMode bAB.transferMode bBC.transferMode
  requireNoSecretBias := bAB.requireNoSecretBias || bBC.requireNoSecretBias
  requireCondDistLaw  := bAB.requireCondDistLaw || bBC.requireCondDistLaw
  eligible            := fun kA => bAB.eligible kA ∧ ∀ kB, bAB.transfer kA kB → bBC.eligible kB
  transfer            := fun kA kC => ∃ kB, bAB.transfer kA kB ∧ bBC.transfer kB kC
  preCommitCrash      := bAB.preCommitCrash
  obsProject          := fun e => bBC.obsProject (bAB.obsProject e)
  obligationPreserved := fun kA kC => ObligationsPreserved kA.obligations kC.obligations
  ownerMonotone       := OwnerMonotone

/-- Full compositional closure (`CutComposable.comp`): composes `CutComposable A B` and
    `CutComposable B C` into `CutComposable A C` (and therefore `Replaceable A C`), enabling
    inductive composition over arbitrary finite chains of successive cuts while preserving
    the union of security flags and conservatively joined cut class / transfer mode! -/
theorem CutComposable.comp
    {PubA PrivA PubB PrivB PubC PrivC In Obs : Type}
    {contract : HistoryContract In Obs}
    {compatA : List (TraceEvent In Obs) → LiveCut PubA PrivA → Prop}
    {compatB : List (TraceEvent In Obs) → LiveCut PubB PrivB → Prop}
    {compatC : List (TraceEvent In Obs) → LiveCut PubC PrivC → Prop}
    {A : Realization PubA PrivA In Obs}
    {B : Realization PubB PrivB In Obs}
    {C : Realization PubC PrivC In Obs}
    {bAB : HandoffBoundary PubA PrivA PubB PrivB In Obs}
    {bBC : HandoffBoundary PubB PrivB PubC PrivC In Obs}
    (hAB : CutComposable contract compatA compatB A B bAB)
    (hBC : CutComposable contract compatB compatC B C bBC)
    (hNonVac : ∃ h kA, CoveredHistory A h kA ∧ (composeBoundaries bAB bBC).eligible kA)
    (hNoBias : (bAB.requireNoSecretBias || bBC.requireNoSecretBias) = true →
      ∀ h1 h2 k1 k2, CoveredHistory A h1 k1 → CoveredHistory A h2 k2 →
        k1.publicView = k2.publicView →
        ((composeBoundaries bAB bBC).eligible k1 ↔ (composeBoundaries bAB bBC).eligible k2)) :
    CutComposable contract compatA compatC A C (composeBoundaries bAB bBC) := by
  have hFn1 : bAB.obsProject = id := funext hAB.replaceable.obsProjectFaithful
  have hFn2 : bBC.obsProject = id := funext hBC.replaceable.obsProjectFaithful
  have hRep : Replaceable contract A C (composeBoundaries bAB bBC) :=
    { modeSupported            :=
        cutClassSupport_join hAB.replaceable.modeSupported hBC.replaceable.modeSupported
      schemaNonEmpty           := ⟨hAB.replaceable.schemaNonEmpty.1, hBC.replaceable.schemaNonEmpty.2⟩
      obligationPreservedSound := fun _ _ h => h
      ownerMonotoneSound       := fun _ _ h => h
      preCommitCrashCovers     := hAB.replaceable.preCommitCrashCovers
      obsProjectFaithful       := fun e => by
        dsimp [composeBoundaries]
        rw [hAB.replaceable.obsProjectFaithful, hBC.replaceable.obsProjectFaithful]
      probabilisticPolicyEnforced := fun hProb => by
        dsimp [composeBoundaries] at hProb ⊢
        rcases joinCutClass_eq_probabilisticSecret hProb with h1 | h2
        · obtain ⟨hb, hc⟩ := hAB.replaceable.probabilisticPolicyEnforced h1
          simp [hb, hc]
        · obtain ⟨hb, hc⟩ := hBC.replaceable.probabilisticPolicyEnforced h2
          simp [hb, hc]
      noSecretBiasSound        := hNoBias
      nonVacuousCut            := hNonVac
      transferSound := by
        intro h kA hCov ⟨hElig1, hElig2All⟩
        have hcA := hAB.coveredImpliesCompat h kA hCov
        obtain ⟨kB, hT1, _, hcB, hObl1, hOwn1⟩ := hAB.transferExistsFromCompat h kA hcA hElig1
        obtain ⟨kC, hT2, hInvC, _, hObl2, hOwn2⟩ :=
          hBC.transferExistsFromCompat h kB hcB (hElig2All kB hT1)
        have hObl := obligationsPreserved_trans hObl1 hObl2
        have hOwn := ownerMonotone_trans hOwn1 hOwn2
        exact ⟨kC, ⟨kB, hT1, hT2⟩, hInvC, hObl, hObl, hOwn, hOwn⟩
      transferPreserves := by
        intro h kA kC hCov ⟨hElig1, hElig2All⟩ ⟨kB, hT1, hT2⟩
        have hcA := hAB.coveredImpliesCompat h kA hCov
        obtain ⟨_, hcB, hObl1, hOwn1⟩ := hAB.transferEstablishesCompat h kA kB hcA hElig1 hT1
        obtain ⟨_, _, hObl2, hOwn2⟩ := hBC.transferEstablishesCompat h kB kC hcB (hElig2All kB hT1) hT2
        have hObl := obligationsPreserved_trans hObl1 hObl2
        have hOwn := ownerMonotone_trans hOwn1 hOwn2
        exact ⟨hObl, hObl, hOwn, hOwn⟩
      continuationSound := by
        intro h kA kC tr kC' hCov ⟨hElig1, hElig2All⟩ ⟨kB, hT1, hT2⟩ hRunC
        have hcA := hAB.coveredImpliesCompat h kA hCov
        obtain ⟨_, hcB, _, _⟩ := hAB.transferEstablishesCompat h kA kB hcA hElig1 hT1
        have hLeg := hBC.compatContinuationSound h kB kC tr kC' hcB (hElig2All kB hT1) hT2 hRunC
        simpa [composeBoundaries, hFn1, hFn2] using hLeg
      handoffCrashSound := by
        intro h kA kRec obs tr kA' hCov ⟨hElig1, _⟩ hCrash hRunA
        have hLeg := hAB.replaceable.handoffCrashSound h kA kRec obs tr kA' hCov hElig1 hCrash hRunA
        simpa [composeBoundaries, hFn1, hFn2] using hLeg }
  refine
    { replaceable := hRep
      coveredImpliesCompat := hAB.coveredImpliesCompat
      compatImpliesInv := hAB.compatImpliesInv
      transferEstablishesCompat := ?_
      transferExistsFromCompat := ?_
      compatContinuationSound := ?_
      compatCrashSound := ?_ }
  · intro h kA kC hcA ⟨hElig1, hElig2All⟩ ⟨kB, hT1, hT2⟩
    obtain ⟨_, hcB, hObl1, hOwn1⟩ := hAB.transferEstablishesCompat h kA kB hcA hElig1 hT1
    obtain ⟨hInvC, hcC, hObl2, hOwn2⟩ :=
      hBC.transferEstablishesCompat h kB kC hcB (hElig2All kB hT1) hT2
    exact ⟨hInvC, hcC, obligationsPreserved_trans hObl1 hObl2, ownerMonotone_trans hOwn1 hOwn2⟩
  · intro h kA hcA ⟨hElig1, hElig2All⟩
    obtain ⟨kB, hT1, _, hcB, hObl1, hOwn1⟩ := hAB.transferExistsFromCompat h kA hcA hElig1
    obtain ⟨kC, hT2, hInvC, hcC, hObl2, hOwn2⟩ :=
      hBC.transferExistsFromCompat h kB hcB (hElig2All kB hT1)
    exact ⟨kC, ⟨kB, hT1, hT2⟩, hInvC, hcC,
           obligationsPreserved_trans hObl1 hObl2, ownerMonotone_trans hOwn1 hOwn2⟩
  · intro h kA kC tr kC' hcA ⟨hElig1, hElig2All⟩ ⟨kB, hT1, hT2⟩ hRunC
    obtain ⟨_, hcB, _, _⟩ := hAB.transferEstablishesCompat h kA kB hcA hElig1 hT1
    have hLeg := hBC.compatContinuationSound h kB kC tr kC' hcB (hElig2All kB hT1) hT2 hRunC
    simpa [composeBoundaries, hFn1, hFn2] using hLeg
  · intro h kA kRec obs tr kA' hcA ⟨hElig1, _⟩ hCrash hRunA
    have hLeg := hAB.compatCrashSound h kA kRec obs tr kA' hcA hElig1 hCrash hRunA
    simpa [composeBoundaries, hFn1, hFn2] using hLeg

/-- Bridge from AU-H1's `LogicalCutClass` factorization (`ExportSound`, `ImportSound`,
    `Compatible`, `MixedHistoryLaws`) directly into `CutComposable` for linear `N + N` reuse. -/
theorem factorized_cutComposable
    {PubA PrivA PubB PrivB Summary In Obs : Type}
    (contract : HistoryContract In Obs)
    (A : Realization PubA PrivA In Obs)
    (C : LogicalCutClass Summary In Obs)
    (B : Realization PubB PrivB In Obs)
    (policy : SwitchPolicy Summary In Obs)
    (exportRelA : LiveCut PubA PrivA → Summary → Prop)
    (importRelB : Summary → ObligationState → OwnerBinding → LiveCut PubB PrivB → Prop)
    (preCommitCrash : LiveCut PubA PrivA → LiveCut PubA PrivA → Obs → Prop)
    (obsProject : TraceEvent In Obs → TraceEvent In Obs)
    (hExp : ExportSound A C exportRelA)
    (hImp : ImportSound C B importRelB)
    (hComp : Compatible A C B policy exportRelA importRelB)
    (hNonVac : ∃ h kA, CoveredHistory A h kA ∧ Covered kA C exportRelA policy)
    (hMixed : MixedHistoryLaws contract A C B policy exportRelA preCommitCrash obsProject)
    (compatB : List (TraceEvent In Obs) → LiveCut PubB PrivB → Prop)
    (hCompatBOfImport : ∀ h kA sym owner' kB,
      CoveredHistory A h kA → exportRelA kA sym →
      policy.publicSwitchGuard sym kA.obligations = true →
      owner'.fenced = true → OwnerMonotone kA.owner owner' →
      importRelB sym kA.obligations owner' kB →
      kB.obligations = kA.obligations → OwnerMonotone owner' kB.owner →
      B.inv kB → compatB h kB)
    (hImportInv : ∀ sym obls owner' kB,
      C.summaryValid sym obls → owner'.fenced = true →
      importRelB sym obls owner' kB → B.inv kB) :
    CutComposable contract (CoveredHistory A) compatB A B
      (factoredBoundary C policy exportRelA importRelB preCommitCrash obsProject) := by
  have hRep := factorization_implies_replaceable contract A C B policy
    exportRelA importRelB preCommitCrash obsProject hExp hImp hComp hNonVac hMixed
  refine
    { replaceable := hRep
      coveredImpliesCompat := fun _ _ h => h
      compatImpliesInv := fun h kA hc => hExp.invReachable h kA hc
      transferEstablishesCompat := ?_
      transferExistsFromCompat := ?_
      compatContinuationSound := hRep.continuationSound
      compatCrashSound := hRep.handoffCrashSound }
  · intro h kA kB hc _ hTrans
    obtain ⟨sym, owner', hER, hGuard, hf', hM1, hIR, hOblEq, hM2⟩ := hTrans
    have hVal := hComp.exportInImportDomain kA sym hER
    have hInvB := hImportInv sym kA.obligations owner' kB hVal hf' hIR
    have hOblP : ObligationsPreserved kA.obligations kB.obligations := by
      simpa [hOblEq] using obligationsPreserved_refl kA.obligations
    have hOwnM := ownerMonotone_trans hM1 hM2
    exact ⟨hInvB, hCompatBOfImport h kA sym owner' kB hc hER hGuard hf' hM1 hIR hOblEq hM2 hInvB,
           hOblP, hOwnM⟩
  · intro h kA hc hCov
    obtain ⟨kB, hTrans, hInvB, _, hOblP, _, hOwnM⟩ := hRep.transferSound h kA hc hCov
    obtain ⟨sym, owner', hER, hGuard, hf', hM1, hIR, hOblEq, hM2⟩ := hTrans
    exact ⟨kB, ⟨sym, owner', hER, hGuard, hf', hM1, hIR, hOblEq, hM2⟩, hInvB,
           hCompatBOfImport h kA sym owner' kB hc hER hGuard hf' hM1 hIR hOblEq hM2 hInvB,
           hOblP, hOwnM⟩

/-- Direct bridge to `WrelaCore.Refinement.Histories`:
    projecting any well-formed concurrent mixed history `h1 ++ h2` across an `ObsMap π`
    preserves `WellFormedHistory`, real-time precedence `precedes`, and crash-cut committed
    pending obligations verbatim! -/
theorem mixed_concurrent_history_project_preserves_laws
    {I OC EC EffC OA EA EffA : Type}
    (π : ObsMap OC EC EffC OA EA EffA)
    (h1 h2 : History I (Outcome OC EC))
    (hw : WellFormedHistory (h1 ++ h2)) :
    WellFormedHistory (projectHistory π (h1 ++ h2)) ∧
    projectHistory π (h1 ++ h2) = projectHistory π h1 ++ projectHistory π h2 ∧
    (∀ c1 c2, precedes (projectHistory π (h1 ++ h2)) c1 c2 ↔ precedes (h1 ++ h2) c1 c2) ∧
    committedPendingIds (projectHistory π (h1 ++ h2)) = committedPendingIds (h1 ++ h2) := by
  refine ⟨wellFormed_projectHistory π hw, ?_, fun c1 c2 => precedes_projectHistory_iff π (h1 ++ h2) c1 c2,
          committedPendingIds_mapHistory id π.mapOutcome (h1 ++ h2)⟩
  simp [projectHistory, mapHistory, List.map_append]

/-! ============================================================================
    SECTION 3: Progress Under Unbounded Replacement Attempts
    ============================================================================ -/

/-- Explicit scheduler fairness assumption for replacement progress (reusing
    `WrelaCore.Refinement.SchedAction` and strictly separated from safety):
    non-stall scheduling opportunities recur infinitely often. -/
structure HandoffFairness where
  sched         : Nat → SchedAction
  fair_progress : ∀ t, ∃ t', t ≤ t' ∧ sched t' ≠ .stall

/-- Replacement-aware runtime controller state over an unbounded request stream:
    - `servedCount`           : total accepted client requests completed
    - `inSwitch`              : currently draining/executing an authorized replacement
    - `drainRemaining`        : bounded quiescence steps remaining (`≤ maxDrainSteps`)
    - `windowServedRemaining` : mandatory client requests that MUST be served in the
                                minimum service window before another switch may start -/
structure ReplacementCtrlState where
  servedCount           : Nat
  inSwitch              : Bool
  drainRemaining        : Nat
  windowServedRemaining : Nat
  deriving DecidableEq, BEq, Repr

/-- Bounded-quiescence + minimum service window arbitration policy (`0 < minServiceWindow`).
    Every completed replacement switch arms a mandatory minimum service window of
    `minServiceWindow ≥ 1` accepted requests that CANNOT be preempted by new switch proposals. -/
structure ServiceWindowPolicy where
  maxDrainSteps    : Nat
  minServiceWindow : Nat
  windowPos        : 0 < minServiceWindow
  deriving DecidableEq, Repr

/-- Helper finding the earliest non-stall tick at or after `u`. -/
private theorem earliest_non_stall (sched : Nat → SchedAction) :
    ∀ d u, sched (u + d) ≠ .stall →
      ∃ t', u ≤ t' ∧ sched t' ≠ .stall ∧ ∀ m, u ≤ m → m < t' → sched m = .stall
  | 0, u, hu => ⟨u, Nat.le_refl u, by simpa using hu, fun _ h1 h2 => by omega⟩
  | d + 1, u, hu => by
    by_cases hnow : sched u ≠ .stall
    · exact ⟨u, Nat.le_refl u, hnow, fun _ h1 h2 => by omega⟩
    · have hstall : sched u = .stall := Classical.byContradiction hnow
      have hu' : sched ((u + 1) + d) ≠ .stall := by
        have hidx : (u + 1) + d = u + (d + 1) := by omega
        rwa [hidx]
      obtain ⟨t', hle', hne', hmin'⟩ := earliest_non_stall sched d (u + 1) hu'
      refine ⟨t', by omega, hne', fun m hm1 hm2 => ?_⟩
      rcases Nat.eq_or_lt_of_le hm1 with rfl | hlt
      · exact hstall
      · exact hmin' m hlt hm2

/-- **General Well-Founded Replacement Progress Theorem (`wf_replacement_progress`):**
    For ANY replacement controller stepping via `stepFn` on active (non-stall) scheduler
    ticks and stuttering on `.stall`, if a well-founded progress measure `(α, lt, wf)`
    strictly decreases on every active step where `done = false`, then under explicit
    `HandoffFairness` EVERY trace — under ANY adversarial infinite stream of switch
    proposals `proposals : Nat → Bool` — reaches `done = true` in finite time! -/
theorem wf_replacement_progress {S α : Type}
    (done : S → Bool)
    (inv : S → Prop)
    (stepFn : Bool → S → S)
    (lt : α → α → Prop) (wf : WellFounded lt) (rank : S → α)
    (hInv : ∀ prop s, inv s → inv (stepFn prop s))
    (hDec : ∀ prop s, inv s → done s = false →
      done (stepFn prop s) = true ∨ lt (rank (stepFn prop s)) (rank s))
    (proposals : Nat → Bool)
    (fair : HandoffFairness)
    (s0 : S) (hInv0 : inv s0) :
    let run : Nat → S := Nat.rec s0 (fun t st =>
      if fair.sched t = .stall then st else stepFn (proposals t) st)
    ∃ tDone, done (run tDone) = true := by
  intro run
  have hInvAll : ∀ t, inv (run t) := by
    intro t
    induction t with
    | zero => exact hInv0
    | succ t ih =>
      dsimp only [run]
      split
      · exact ih
      · exact hInv (proposals t) (run t) ih
  suffices ∀ (a : α) (t : Nat), rank (run t) = a → ∃ tDone, done (run tDone) = true from
    this (rank (run 0)) 0 rfl
  intro a
  refine wf.induction (C := fun x => ∀ t, rank (run t) = x → ∃ tDone, done (run tDone) = true) a ?_
  intro x ih t hrank
  cases hD : done (run t) with
  | true => exact ⟨t, hD⟩
  | false =>
    obtain ⟨tMax, hleMax, hneMax⟩ := fair.fair_progress t
    have hSum : fair.sched (t + (tMax - t)) ≠ .stall := by
      have hidx : t + (tMax - t) = tMax := by omega
      rwa [hidx]
    obtain ⟨t', hle', hne', hmin'⟩ := earliest_non_stall fair.sched (tMax - t) t hSum
    have hStay : ∀ k, t + k ≤ t' → run (t + k) = run t := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k' ihk =>
        intro hle
        have hStall : fair.sched (t + k') = .stall := hmin' (t + k') (by omega) (by omega)
        have hStepEq : run (t + k' + 1) = run (t + k') := by
          change (if fair.sched (t + k') = .stall then run (t + k') else stepFn (proposals (t + k')) (run (t + k'))) = _
          simp [hStall]
        exact hStepEq.trans (ihk (by omega))
    have hRunT' : run t' = run t := by
      have h := hStay (t' - t) (by omega)
      have hidx : t + (t' - t) = t' := by omega
      rwa [hidx] at h
    have hNextEq : run (t' + 1) = stepFn (proposals t') (run t') := by
      change (if fair.sched t' = .stall then run t' else stepFn (proposals t') (run t')) = _
      simp [hne']
    have hInvT' : inv (run t') := hInvAll t'
    have hD' : done (run t') = false := hRunT'.symm ▸ hD
    rcases hDec (proposals t') (run t') hInvT' hD' with hDone | hLt
    · exact ⟨t' + 1, hNextEq.symm ▸ hDone⟩
    · have hLtX : lt (rank (run (t' + 1))) x := by
        rw [hNextEq, ← hrank, ← hRunT']
        exact hLt
      exact ih (rank (run (t' + 1))) hLtX (t' + 1) rfl

/-- Bounded-quiescence + minimum service window controller transition:
    1. If draining a switch (`inSwitch = true`), decrement `drainRemaining` until `0`;
       at `0`, commit the switch and ARM `windowServedRemaining := pol.minServiceWindow`.
    2. If inside a mandatory service window (`windowServedRemaining > 0`), ALWAYS serve
       an accepted request (`servedCount + 1`, `windowServedRemaining - 1`), ignoring
       preemptive switch proposals until the service window completes.
    3. Otherwise, if `proposal = true`, begin a bounded switch (`drainRemaining := pol.maxDrainSteps`);
       if `proposal = false`, immediately serve an accepted request (`servedCount + 1`). -/
def serviceWindowStep (pol : ServiceWindowPolicy) (proposal : Bool)
    (st : ReplacementCtrlState) : ReplacementCtrlState :=
  if st.inSwitch then
    if st.drainRemaining > 0 then
      { st with drainRemaining := st.drainRemaining - 1 }
    else
      { st with inSwitch := false, windowServedRemaining := pol.minServiceWindow }
  else if st.windowServedRemaining > 0 then
    { st with servedCount := st.servedCount + 1, windowServedRemaining := st.windowServedRemaining - 1 }
  else if proposal then
    { st with inSwitch := true, drainRemaining := pol.maxDrainSteps }
  else
    { st with servedCount := st.servedCount + 1 }

/-- Lexicographic well-founded progress measure `(target - servedCount, phaseRank)`
    ordered by `Prod.Lex (· < ·) (· < ·)` via `WrelaCore.Refinement.prod_lex_wf`. -/
def serviceWindowRank (pol : ServiceWindowPolicy) (target : Nat)
    (st : ReplacementCtrlState) : Nat × Nat :=
  let phaseRank :=
    if st.inSwitch then st.drainRemaining + 2
    else if st.windowServedRemaining > 0 then 1
    else pol.maxDrainSteps + 3
  (target - st.servedCount, phaseRank)

/-- Unbounded-workload progress under adversarial infinite replacement streams:
    for EVERY target request index `target : Nat`, EVERY adversarial proposal stream
    `proposals : Nat → Bool`, and EVERY fair schedule `fair : HandoffFairness`,
    the controller completes at least `target` accepted requests in finite time! -/
def ServiceWindowProgress (stepFn : Bool → ReplacementCtrlState → ReplacementCtrlState)
    (s0 : ReplacementCtrlState) : Prop :=
  ∀ (target : Nat) (proposals : Nat → Bool) (fair : HandoffFairness),
    let run : Nat → ReplacementCtrlState := Nat.rec s0 (fun t st =>
      if fair.sched t = .stall then st else stepFn (proposals t) st)
    ∃ tServe, target ≤ (run tServe).servedCount

/-- **Theorem 3 (`serviceWindow_guarantees_progress`):**
    Under ANY `ServiceWindowPolicy` (`0 < pol.minServiceWindow`), NO adversarial infinite
    stream of authorized switch proposals can perpetually defer ANY accepted request
    (`∀ target : Nat`) under explicit `HandoffFairness`! -/
theorem serviceWindow_guarantees_progress (pol : ServiceWindowPolicy)
    (s0 : ReplacementCtrlState) :
    ServiceWindowProgress (serviceWindowStep pol) s0 := by
  intro target proposals fair
  have hRes := wf_replacement_progress
    (done := fun st => decide (target ≤ st.servedCount))
    (inv := fun _ => True)
    (stepFn := serviceWindowStep pol)
    (lt := Prod.Lex (· < ·) (· < ·))
    (wf := prod_lex_wf Nat.lt_wfRel.wf Nat.lt_wfRel.wf)
    (rank := serviceWindowRank pol target)
    (fun _ _ _ => trivial) ?_ proposals fair s0 trivial
  · obtain ⟨tServe, hDone⟩ := hRes
    exact ⟨tServe, of_decide_eq_true hDone⟩
  · intro prop st _ hNotDone
    have hLtTarget : st.servedCount < target := by
      have hNotLe : ¬ (target ≤ st.servedCount) := of_decide_eq_false hNotDone
      omega
    unfold serviceWindowStep
    cases hIn : st.inSwitch with
    | true =>
      simp only [↓reduceIte]
      cases hDr : st.drainRemaining with
      | zero =>
        simp only [Nat.lt_irrefl, ↓reduceIte]
        right
        unfold serviceWindowRank
        simp only [hIn, hDr, Bool.false_eq_true, ↓reduceIte, pol.windowPos]
        exact Prod.Lex.right (target - st.servedCount) (by omega)
      | succ d =>
        simp only [Nat.zero_lt_succ, ↓reduceIte, Nat.add_sub_cancel]
        right
        unfold serviceWindowRank
        simp only [hIn, hDr, ↓reduceIte]
        exact Prod.Lex.right (target - st.servedCount) (by omega)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hWin : st.windowServedRemaining with
      | succ w =>
        simp only [Nat.zero_lt_succ, ↓reduceIte, Nat.add_sub_cancel]
        right
        unfold serviceWindowRank
        dsimp only
        exact Prod.Lex.left _ _ (by omega)
      | zero =>
        simp only [Nat.lt_irrefl, ↓reduceIte]
        cases prop with
        | true =>
          simp only [↓reduceIte]
          right
          unfold serviceWindowRank
          simp only [hIn, hWin, Nat.lt_irrefl, Bool.false_eq_true, ↓reduceIte]
          exact Prod.Lex.right (target - st.servedCount) (by omega)
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          right
          unfold serviceWindowRank
          dsimp only
          exact Prod.Lex.left _ _ (by omega)

/-- Safety-vs-Liveness separation for replacement progress:
    even under `ServiceWindowPolicy`, an always-stalling unfair scheduler (`fun _ => .stall`)
    never advances `servedCount`! -/
theorem serviceWindow_unfair_stall_no_progress (pol : ServiceWindowPolicy)
    (proposals : Nat → Bool) (s0 : ReplacementCtrlState) :
    let run : Nat → ReplacementCtrlState := Nat.rec s0 (fun t st =>
      if SchedAction.stall = .stall then st else serviceWindowStep pol (proposals t) st)
    ∀ t, (run t).servedCount = s0.servedCount := by
  intro run t
  induction t with
  | zero => rfl
  | succ t ih =>
    change (if SchedAction.stall = .stall then run t else serviceWindowStep pol (proposals t) (run t)).servedCount = _
    simpa using ih

/-- Indefinitely preempting switch policy (`minServiceWindow = 0` / no service window):
    whenever a switch proposal arrives (`proposal = true`), it starts/restarts a switch
    and preempts client service without ever arming a mandatory service window. -/
def preemptiveNoWindowStep (maxDrainSteps : Nat) (proposal : Bool)
    (st : ReplacementCtrlState) : ReplacementCtrlState :=
  if proposal then
    { st with inSwitch := true, drainRemaining := maxDrainSteps }
  else if st.inSwitch then
    if st.drainRemaining > 0 then
      { st with drainRemaining := st.drainRemaining - 1 }
    else
      { st with inSwitch := false }
  else
    { st with servedCount := st.servedCount + 1 }

/-- **Negative Rejection Theorem #5 (`preemptive_policy_starves_and_no_wf_rank`):**
    Against the adversarial infinite stream `advProposals := fun _ => true`, the
    indefinitely preempting switch policy (lacking a minimum service window):
    1. Leaves `servedCount = s0.servedCount` at EVERY tick `t : Nat` even under a 100%
       fair non-stalling scheduler (`fun _ => .dispatchCall`),
    2. Strictly refutes `ServiceWindowProgress` for `target := s0.servedCount + 1`,
    3. Admits NO well-founded progress measure `(α, lt, wf, rank)` on `preemptiveNoWindowStep`! -/
theorem preemptive_policy_starves_and_no_wf_rank (maxDrainSteps : Nat)
    (s0 : ReplacementCtrlState) :
    let fairNoStall : HandoffFairness :=
      { sched := fun _ => .dispatchCall, fair_progress := fun t => ⟨t, Nat.le_refl t, by decide⟩ }
    let advProposals : Nat → Bool := fun _ => true
    let run : Nat → ReplacementCtrlState := Nat.rec s0 (fun t st =>
      if fairNoStall.sched t = .stall then st else preemptiveNoWindowStep maxDrainSteps (advProposals t) st)
    (∀ t, (run t).servedCount = s0.servedCount) ∧
    ¬ ServiceWindowProgress (preemptiveNoWindowStep maxDrainSteps) s0 ∧
    ¬ (∃ (α : Type) (lt : α → α → Prop) (rank : ReplacementCtrlState → α),
        WellFounded lt ∧
        ∀ st, st.servedCount = s0.servedCount →
          s0.servedCount < (preemptiveNoWindowStep maxDrainSteps true st).servedCount ∨
          lt (rank (preemptiveNoWindowStep maxDrainSteps true st)) (rank st)) := by
  intro fairNoStall advProposals run
  have hNever : ∀ t, (run t).servedCount = s0.servedCount := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      change (if SchedAction.dispatchCall = .stall then run t
        else preemptiveNoWindowStep maxDrainSteps true (run t)).servedCount = s0.servedCount
      simp [preemptiveNoWindowStep, ih]
  refine ⟨hNever, ?_, ?_⟩
  · intro hProg
    obtain ⟨tServe, hGe⟩ := hProg (s0.servedCount + 1) advProposals fairNoStall
    have hGe' : s0.servedCount + 1 ≤ (run tServe).servedCount := hGe
    have hEq := hNever tServe
    omega
  · rintro ⟨α, lt, rank, wf, hDec⟩
    let sLoop : ReplacementCtrlState :=
      { servedCount := s0.servedCount, inSwitch := true,
        drainRemaining := maxDrainSteps, windowServedRemaining := 0 }
    have hFixed : preemptiveNoWindowStep maxDrainSteps true sLoop = sLoop := by
      simp [preemptiveNoWindowStep, sLoop]
    have hSelf : lt (rank sLoop) (rank sLoop) := by
      rcases hDec sLoop rfl with hInc | hLt
      · rw [hFixed] at hInc
        dsimp only [sLoop] at hInc
        omega
      · rwa [hFixed] at hLt
    have hirr : ∀ x : α, ¬ lt x x := fun x =>
      wf.induction (C := fun y => ¬ lt y y) x (fun y ih hyy => ih y hyy hyy)
    exact hirr (rank sLoop) hSelf

/-! ============================================================================
    SECTION 4: Paired-Run Secrecy Across Mixed Histories (`MixedPairedRunNI`)
    ============================================================================ -/

/-- A switch selection policy respects public observations iff two states with identical
    public projections ALWAYS produce the exact same switch decision. -/
def PublicSwitchInvariant {S PS : Type} (pubState : S → PS) (shouldSwitch : S → Bool) : Prop :=
  ∀ s1 s2, pubState s1 = pubState s2 → shouldSwitch s1 = shouldSwitch s2

/-- Direct bridge from AU-H1's `MixedHistoryLaws.publicSwitchInvariance` to
    `PublicSwitchInvariant`: any deterministic export + `MixedHistoryLaws` guarantees
    that the live switch guard depends strictly on `LiveCut.publicView`! -/
theorem publicSwitchInvariant_of_mixedHistoryLaws
    {PubA PrivA PubB PrivB Summary In Obs : Type}
    {contract : HistoryContract In Obs}
    {A : Realization PubA PrivA In Obs}
    {C : LogicalCutClass Summary In Obs}
    {B : Realization PubB PrivB In Obs}
    {policy : SwitchPolicy Summary In Obs}
    {exportFn : LiveCut PubA PrivA → Summary}
    {preCommitCrash : LiveCut PubA PrivA → LiveCut PubA PrivA → Obs → Prop}
    {obsProject : TraceEvent In Obs → TraceEvent In Obs}
    (hMixed : MixedHistoryLaws contract A C B policy
      (fun k sym => exportFn k = sym) preCommitCrash obsProject) :
    PublicSwitchInvariant (LiveCut.publicView (Pub := PubA) (Priv := PrivA))
      (fun k => policy.publicSwitchGuard (exportFn k) k.obligations) := by
  intro k1 k2 hPub
  exact hMixed.publicSwitchInvariance k1 k2 (exportFn k1) (exportFn k2) hPub rfl rfl

/-- Multi-channel observation emitted at a handoff boundary, reusing
    `WrelaCore.Refinement.ObsChannels` (public output, timing/pause cost,
    checkpoint length, switch selection decision, recovery marker). -/
abbrev HandoffObsChannels (Tim Len Rec : Type) := ObsChannels Unit Tim Len Bool Rec

/-- Transfer secrecy contract (`HandoffTransferNI`) connecting two `PairedRunSystem`s
    across a representation-changing transfer `xfer : SA → SB` and multi-channel
    cutover observation `handoffObs`:
    - Preserves invariants and domain on `B`.
    - Publicly equivalent source states transfer to publicly equivalent destination states.
    - Cutover `ObsChannels` depend strictly on public state & public switch bit.
    - Public input equivalence transfers from `A` to `B`.
    - Enforces release-policy non-widening across `xfer` (`xfer_auth_iff`,
      `xfer_rel_nonwidening`), preventing destination policy widening or early leaks.
    - Enforces AU-R3-style public output/effect reflection (`xfer_pubOut_back`,
      `xfer_pubEffs_back`), preventing blind destination projections from hiding leaks. -/
structure HandoffTransferNI
    {SA SB I O E Eff ObsA ObsB PS PI POA POB PEffA PEffB PObsA PObsB RelA RelB TimH LenH RecH : Type}
    (sysA : PairedRunSystem SA I O E Eff ObsA PS PI POA PEffA PObsA RelA)
    (sysB : PairedRunSystem SB I O E Eff ObsB PS PI POB PEffB PObsB RelB)
    (xfer : SA → SB)
    (handoffObs : SA → Bool → HandoffObsChannels TimH LenH RecH) : Prop where
  xfer_inv             : ∀ sA, sysA.contract.inv sA → sysB.contract.inv (xfer sA)
  xfer_dom             : ∀ sA i, sysA.contract.inv sA → sysA.contract.dom sA i → sysB.contract.dom (xfer sA) i
  xfer_pubState        : ∀ s1 s2, sysA.pubState s1 = sysA.pubState s2 →
    sysB.pubState (xfer s1) = sysB.pubState (xfer s2)
  xfer_obs_pub         : ∀ s1 s2 sw, sysA.pubState s1 = sysA.pubState s2 →
    handoffObs s1 sw = handoffObs s2 sw
  handoff_sel_eq       : ∀ s sw, (handoffObs s sw).selection = sw
  xfer_pubIn           : ∀ i1 i2, sysA.pubIn i1 = sysA.pubIn i2 → sysB.pubIn i1 = sysB.pubIn i2
  xfer_auth_iff        : ∀ sA i o, sysA.contract.inv sA →
    (sysB.pol.authorized (xfer sA) i o ↔ sysA.pol.authorized sA i o)
  xfer_rel_nonwidening : ∀ s1 s2 i1 i2 o1 o2,
    sysA.contract.inv s1 → sysA.contract.inv s2 →
    sysA.pol.EffectiveEq s1 i1 o1 s2 i2 o2 →
    sysB.pol.EffectiveEq (xfer s1) i1 o1 (xfer s2) i2 o2
  xfer_pubOut_back     : ∀ o1 o2, sysB.pubOut o1 = sysB.pubOut o2 → sysA.pubOut o1 = sysA.pubOut o2
  xfer_pubEffs_back    : ∀ e1 e2, sysB.pubEffs e1 = sysB.pubEffs e2 → sysA.pubEffs e1 = sysA.pubEffs e2

/-- Public observation trace of a single-cut mixed paired-run execution:
    prefix outcome/effects/obs in `A`, handoff cutover `ObsChannels`, and
    continuation outcome/effects/obs projected under BOTH source `sysA` public views
    (`postPubOut`, `postPubEffs`) and active destination public views
    (`postDstPubOut`, `postDstPubEffs`) so a blind `sysB.pubOut`/`sysB.pubEffs`
    can NEVER hide concrete leaks! -/
structure MixedPairedTrace
    (PS POA POB PEffA PEffB PObsA PObsB TimH LenH RecH : Type) where
  preOk          : Bool
  prePubState    : PS
  prePubOut      : POA
  prePubEffs     : PEffA
  prePubObs      : PObsA
  cutObs         : HandoffObsChannels TimH LenH RecH
  postOk         : Bool
  postPubState   : PS
  postPubOut     : POA
  postPubEffs    : PEffA
  postDstPubOut  : Sum POA POB
  postDstPubEffs : Sum PEffA PEffB
  postPubObs     : Sum PObsA PObsB
  deriving DecidableEq, BEq, Repr

/-- Evaluate a two-phase mixed run (`iPre` on `A`, then switch decision `shouldSwitch` +
    optional `xfer`, then `iPost` on `B` if switched else `A`), returning both the
    intermediate/continuation outcomes and the full multi-channel `MixedPairedTrace`. -/
def evalMixedPaired
    {SA SB I O E Eff ObsA ObsB PS PI POA POB PEffA PEffB PObsA PObsB RelA RelB TimH LenH RecH : Type}
    (sysA : PairedRunSystem SA I O E Eff ObsA PS PI POA PEffA PObsA RelA)
    (sysB : PairedRunSystem SB I O E Eff ObsB PS PI POB PEffB PObsB RelB)
    (shouldSwitch : SA → Bool)
    (xfer : SA → SB)
    (handoffObs : SA → Bool → HandoffObsChannels TimH LenH RecH)
    (s0 : SA) (iPre iPost : I) :
    Option (SA × Outcome O E × Bool × Outcome O E ×
      MixedPairedTrace PS POA POB PEffA PEffB PObsA PObsB TimH LenH RecH) :=
  match sysA.run s0 iPre with
  | none => none
  | some (sMid, oPre, effPre, obsPre) =>
    let sw := shouldSwitch sMid
    let cObs := handoffObs sMid sw
    if sw then
      match sysB.run (xfer sMid) iPost with
      | none => none
      | some (sFinB, oPost, effPost, obsPostB) =>
        some (sMid, oPre, true, oPost,
          { preOk := oPre.isOk
            prePubState := sysA.pubState sMid
            prePubOut := sysA.pubOut oPre
            prePubEffs := sysA.pubEffs effPre
            prePubObs := sysA.pubObs obsPre
            cutObs := cObs
            postOk := oPost.isOk
            postPubState := sysB.pubState sFinB
            postPubOut := sysA.pubOut oPost
            postPubEffs := sysA.pubEffs effPost
            postDstPubOut := .inr (sysB.pubOut oPost)
            postDstPubEffs := .inr (sysB.pubEffs effPost)
            postPubObs := .inr (sysB.pubObs obsPostB) })
    else
      match sysA.run sMid iPost with
      | none => none
      | some (sFinA, oPost, effPost, obsPostA) =>
        some (sMid, oPre, false, oPost,
          { preOk := oPre.isOk
            prePubState := sysA.pubState sMid
            prePubOut := sysA.pubOut oPre
            prePubEffs := sysA.pubEffs effPre
            prePubObs := sysA.pubObs obsPre
            cutObs := cObs
            postOk := oPost.isOk
            postPubState := sysA.pubState sFinA
            postPubOut := sysA.pubOut oPost
            postPubEffs := sysA.pubEffs effPost
            postDstPubOut := .inl (sysA.pubOut oPost)
            postDstPubEffs := .inl (sysA.pubEffs effPost)
            postPubObs := .inl (sysA.pubObs obsPostA) })

/-- **Termination- and Authorization-Sensitive Paired-Run Secrecy Across Mixed Histories (`MixedPairedRunNI`):**
    For every pair of publicly equivalent initial states `(s1, s2)` and publicly
    equivalent `(prefix, continuation)` inputs:
    1. Prefix termination agrees (`isSome ↔ isSome`).
    2. Whenever prefix runs terminate — UNCONDITIONALLY of whether `iPost` terminates —
       prefix acceptance polarity and release authorization agree, AND under prefix
       `sysA.pol.EffectiveEq`:
       - prefix public post-state, output, effects, and all 5 `ObsChannels` agree,
       - switch decision agrees (`shouldSwitch sMid1 = shouldSwitch sMid2`),
       - cutover `ObsChannels` agree (`handoffObs sMid1 ... = handoffObs sMid2 ...`),
       - post-handoff termination agrees (`evalMixedPaired ... isSome ↔ isSome`).
    3. Whenever both full mixed runs terminate under prefix `sysA.pol.EffectiveEq`:
       - switch decision, cutover `ObsChannels`, prefix/post-cut acceptance polarities agree,
       - post-cut release authorization agrees against **`sysA.pol`** (forbidding policy
         widening or early release across handoff),
       - whenever post-cut **`sysA.pol.EffectiveEq`** holds, the entire multi-channel
         `MixedPairedTrace` (including BOTH `sysA.pubOut`/`sysA.pubEffs` AND destination
         `pubOut`/`pubEffs`/`pubObs`) is identical! -/
def MixedPairedRunNI
    {SA SB I O E Eff ObsA ObsB PS PI POA POB PEffA PEffB PObsA PObsB RelA RelB TimH LenH RecH : Type}
    (sysA : PairedRunSystem SA I O E Eff ObsA PS PI POA PEffA PObsA RelA)
    (sysB : PairedRunSystem SB I O E Eff ObsB PS PI POB PEffB PObsB RelB)
    (shouldSwitch : SA → Bool)
    (xfer : SA → SB)
    (handoffObs : SA → Bool → HandoffObsChannels TimH LenH RecH) : Prop :=
  ∀ s1 s2 iPre1 iPre2 iPost1 iPost2,
    sysA.contract.inv s1 → sysA.contract.inv s2 →
    sysA.contract.dom s1 iPre1 → sysA.contract.dom s2 iPre2 →
    (∀ sMid1 oPre1 effPre1 obsPre1, sysA.run s1 iPre1 = some (sMid1, oPre1, effPre1, obsPre1) →
      sysA.contract.inv sMid1 ∧ sysA.contract.dom sMid1 iPost1) →
    (∀ sMid2 oPre2 effPre2 obsPre2, sysA.run s2 iPre2 = some (sMid2, oPre2, effPre2, obsPre2) →
      sysA.contract.inv sMid2 ∧ sysA.contract.dom sMid2 iPost2) →
    sysA.pubState s1 = sysA.pubState s2 →
    sysA.pubIn iPre1 = sysA.pubIn iPre2 →
    sysA.pubIn iPost1 = sysA.pubIn iPost2 →
    ((sysA.run s1 iPre1).isSome ↔ (sysA.run s2 iPre2).isSome) ∧
    (∀ sMid1 oPre1 ePre1 obPre1 sMid2 oPre2 ePre2 obPre2,
      sysA.run s1 iPre1 = some (sMid1, oPre1, ePre1, obPre1) →
      sysA.run s2 iPre2 = some (sMid2, oPre2, ePre2, obPre2) →
      oPre1.isOk = oPre2.isOk ∧
      (sysA.pol.authorized s1 iPre1 oPre1 ↔ sysA.pol.authorized s2 iPre2 oPre2) ∧
      (sysA.pol.EffectiveEq s1 iPre1 oPre1 s2 iPre2 oPre2 →
        sysA.pubState sMid1 = sysA.pubState sMid2 ∧
        sysA.pubOut oPre1 = sysA.pubOut oPre2 ∧
        sysA.pubEffs ePre1 = sysA.pubEffs ePre2 ∧
        sysA.pubObs obPre1 = sysA.pubObs obPre2 ∧
        shouldSwitch sMid1 = shouldSwitch sMid2 ∧
        handoffObs sMid1 (shouldSwitch sMid1) = handoffObs sMid2 (shouldSwitch sMid2) ∧
        ((evalMixedPaired sysA sysB shouldSwitch xfer handoffObs s1 iPre1 iPost1).isSome ↔
         (evalMixedPaired sysA sysB shouldSwitch xfer handoffObs s2 iPre2 iPost2).isSome))) ∧
    ∀ sMid1 oPre1 sw1 oPost1 tr1 sMid2 oPre2 sw2 oPost2 tr2,
      evalMixedPaired sysA sysB shouldSwitch xfer handoffObs s1 iPre1 iPost1 =
        some (sMid1, oPre1, sw1, oPost1, tr1) →
      evalMixedPaired sysA sysB shouldSwitch xfer handoffObs s2 iPre2 iPost2 =
        some (sMid2, oPre2, sw2, oPost2, tr2) →
      sysA.pol.EffectiveEq s1 iPre1 oPre1 s2 iPre2 oPre2 →
      sw1 = sw2 ∧
      tr1.cutObs = tr2.cutObs ∧
      tr1.preOk = tr2.preOk ∧
      tr1.postOk = tr2.postOk ∧
      ((sw1 = true →
          (sysB.pol.authorized (xfer sMid1) iPost1 oPost1 ↔
           sysA.pol.authorized sMid1 iPost1 oPost1) ∧
          (sysB.pol.authorized (xfer sMid2) iPost2 oPost2 ↔
           sysA.pol.authorized sMid2 iPost2 oPost2) ∧
          (sysA.pol.authorized sMid1 iPost1 oPost1 ↔
           sysA.pol.authorized sMid2 iPost2 oPost2) ∧
          (sysA.pol.EffectiveEq sMid1 iPost1 oPost1 sMid2 iPost2 oPost2 → tr1 = tr2)) ∧
       (sw1 = false →
          (sysA.pol.authorized sMid1 iPost1 oPost1 ↔
           sysA.pol.authorized sMid2 iPost2 oPost2) ∧
          (sysA.pol.EffectiveEq sMid1 iPost1 oPost1 sMid2 iPost2 oPost2 → tr1 = tr2)))

/-- **Theorem 4 (`mixed_paired_run_ni`):**
    If `sysA` and `sysB` individually satisfy `PairedRunNI`, `shouldSwitch` satisfies
    `PublicSwitchInvariant`, and `(xfer, handoffObs)` satisfies `HandoffTransferNI`,
    then the mixed execution satisfies full termination- and authorization-sensitive
    multi-channel `MixedPairedRunNI`! -/
theorem mixed_paired_run_ni
    {SA SB I O E Eff ObsA ObsB PS PI POA POB PEffA PEffB PObsA PObsB RelA RelB TimH LenH RecH : Type}
    {sysA : PairedRunSystem SA I O E Eff ObsA PS PI POA PEffA PObsA RelA}
    {sysB : PairedRunSystem SB I O E Eff ObsB PS PI POB PEffB PObsB RelB}
    {shouldSwitch : SA → Bool}
    {xfer : SA → SB}
    {handoffObs : SA → Bool → HandoffObsChannels TimH LenH RecH}
    (hNIA : PairedRunNI sysA)
    (hNIB : PairedRunNI sysB)
    (hPubSw : PublicSwitchInvariant sysA.pubState shouldSwitch)
    (hXfer : HandoffTransferNI sysA sysB xfer handoffObs) :
    MixedPairedRunNI sysA sysB shouldSwitch xfer handoffObs := by
  intro s1 s2 iPre1 iPre2 iPost1 iPost2 hInv1 hInv2 hDom1 hDom2 hMidOk1 hMidOk2
    hPubS hPubPre hPubPost
  have hPreBase := hNIA s1 s2 iPre1 iPre2 hInv1 hInv2 hDom1 hDom2 hPubS hPubPre
  refine ⟨hPreBase.1, ?_, ?_⟩
  · intro m1 op1 ep1 ob1 m2 op2 ep2 ob2 hR1 hR2
    have hPair := hPreBase.2 m1 op1 ep1 ob1 m2 op2 ep2 ob2 hR1 hR2
    refine ⟨hPair.1, hPair.2.1, fun hRelPre => ?_⟩
    obtain ⟨hPrePubS, hPrePubO, hPrePubE, hPrePubObs⟩ := hPair.2.2 hRelPre
    have hSwEq : shouldSwitch m1 = shouldSwitch m2 := hPubSw m1 m2 hPrePubS
    have hCutObs : handoffObs m1 (shouldSwitch m1) = handoffObs m2 (shouldSwitch m2) := by
      rw [hSwEq]
      exact hXfer.xfer_obs_pub m1 m2 (shouldSwitch m2) hPrePubS
    have ⟨hMidInv1, hMidDom1⟩ := hMidOk1 m1 op1 ep1 ob1 hR1
    have ⟨hMidInv2, hMidDom2⟩ := hMidOk2 m2 op2 ep2 ob2 hR2
    refine ⟨hPrePubS, hPrePubO, hPrePubE, hPrePubObs, hSwEq, hCutObs, ?_⟩
    unfold evalMixedPaired
    rw [hR1, hR2]
    dsimp only
    rw [← hSwEq]
    cases shouldSwitch m1 with
    | true =>
      have hTermB := (hNIB (xfer m1) (xfer m2) iPost1 iPost2
        (hXfer.xfer_inv m1 hMidInv1) (hXfer.xfer_inv m2 hMidInv2)
        (hXfer.xfer_dom m1 iPost1 hMidInv1 hMidDom1)
        (hXfer.xfer_dom m2 iPost2 hMidInv2 hMidDom2)
        (hXfer.xfer_pubState m1 m2 hPrePubS)
        (hXfer.xfer_pubIn iPost1 iPost2 hPubPost)).1
      cases hB1 : sysB.run (xfer m1) iPost1 <;> cases hB2 : sysB.run (xfer m2) iPost2 <;>
        simp [hB1, hB2] at hTermB ⊢
    | false =>
      have hTermA := (hNIA m1 m2 iPost1 iPost2 hMidInv1 hMidInv2 hMidDom1 hMidDom2 hPrePubS hPubPost).1
      cases hA1 : sysA.run m1 iPost1 <;> cases hA2 : sysA.run m2 iPost2 <;>
        simp [hA1, hA2] at hTermA ⊢
  · intro sMid1 oPre1 sw1 oPost1 tr1 sMid2 oPre2 sw2 oPost2 tr2 hEv1 hEv2 hRelPre
    unfold evalMixedPaired at hEv1 hEv2
    cases hR1 : sysA.run s1 iPre1 with
    | none => rw [hR1] at hEv1; cases hEv1
    | some p1 =>
      rcases p1 with ⟨m1, op1, ep1, ob1⟩
      rw [hR1] at hEv1
      cases hR2 : sysA.run s2 iPre2 with
      | none => rw [hR2] at hEv2; cases hEv2
      | some p2 =>
        rcases p2 with ⟨m2, op2, ep2, ob2⟩
        rw [hR2] at hEv2
        dsimp only at hEv1 hEv2
        have hPrePair := hPreBase.2 m1 op1 ep1 ob1 m2 op2 ep2 ob2 hR1 hR2
        have hop1 : op1 = oPre1 := by
          cases hs1 : shouldSwitch m1 with
          | true =>
            rw [hs1] at hEv1
            simp only [↓reduceIte] at hEv1
            cases hB1 : sysB.run (xfer m1) iPost1 with
            | none => rw [hB1] at hEv1; cases hEv1
            | some _ => rw [hB1] at hEv1; simp only [Option.some.injEq, Prod.mk.injEq] at hEv1; exact hEv1.2.1
          | false =>
            rw [hs1] at hEv1
            simp only [Bool.false_eq_true, ↓reduceIte] at hEv1
            cases hA1 : sysA.run m1 iPost1 with
            | none => rw [hA1] at hEv1; cases hEv1
            | some _ => rw [hA1] at hEv1; simp only [Option.some.injEq, Prod.mk.injEq] at hEv1; exact hEv1.2.1
        have hop2 : op2 = oPre2 := by
          cases hs2 : shouldSwitch m2 with
          | true =>
            rw [hs2] at hEv2
            simp only [↓reduceIte] at hEv2
            cases hB2 : sysB.run (xfer m2) iPost2 with
            | none => rw [hB2] at hEv2; cases hEv2
            | some _ => rw [hB2] at hEv2; simp only [Option.some.injEq, Prod.mk.injEq] at hEv2; exact hEv2.2.1
          | false =>
            rw [hs2] at hEv2
            simp only [Bool.false_eq_true, ↓reduceIte] at hEv2
            cases hA2 : sysA.run m2 iPost2 with
            | none => rw [hA2] at hEv2; cases hEv2
            | some _ => rw [hA2] at hEv2; simp only [Option.some.injEq, Prod.mk.injEq] at hEv2; exact hEv2.2.1
        have hRelPre' : sysA.pol.EffectiveEq s1 iPre1 op1 s2 iPre2 op2 := by rwa [hop1, hop2]
        obtain ⟨hPrePubS, hPrePubO, hPrePubE, hPrePubObs⟩ := hPrePair.2.2 hRelPre'
        have hSwEq : shouldSwitch m1 = shouldSwitch m2 := hPubSw m1 m2 hPrePubS
        have ⟨hMidInv1, hMidDom1⟩ := hMidOk1 m1 op1 ep1 ob1 hR1
        have ⟨hMidInv2, hMidDom2⟩ := hMidOk2 m2 op2 ep2 ob2 hR2
        cases hSw1 : shouldSwitch m1 with
        | true =>
          have hSw2 : shouldSwitch m2 = true := hSwEq.symm.trans hSw1
          rw [hSw1] at hEv1; rw [hSw2] at hEv2
          simp only [↓reduceIte] at hEv1 hEv2
          cases hB1 : sysB.run (xfer m1) iPost1 with
          | none => rw [hB1] at hEv1; cases hEv1
          | some q1 =>
            rcases q1 with ⟨f1, oo1, ef1, obB1⟩
            rw [hB1] at hEv1
            cases hB2 : sysB.run (xfer m2) iPost2 with
            | none => rw [hB2] at hEv2; cases hEv2
            | some q2 =>
              rcases q2 with ⟨f2, oo2, ef2, obB2⟩
              rw [hB2] at hEv2
              simp only [Option.some.injEq, Prod.mk.injEq] at hEv1 hEv2
              obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hEv1
              obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hEv2
              have hCutObs : handoffObs m1 true = handoffObs m2 true :=
                hXfer.xfer_obs_pub m1 m2 true hPrePubS
              have hPostPair :=
                (hNIB (xfer m1) (xfer m2) iPost1 iPost2
                  (hXfer.xfer_inv m1 hMidInv1) (hXfer.xfer_inv m2 hMidInv2)
                  (hXfer.xfer_dom m1 iPost1 hMidInv1 hMidDom1)
                  (hXfer.xfer_dom m2 iPost2 hMidInv2 hMidDom2)
                  (hXfer.xfer_pubState m1 m2 hPrePubS)
                  (hXfer.xfer_pubIn iPost1 iPost2 hPubPost)).2
                  f1 oo1 ef1 obB1 f2 oo2 ef2 obB2 hB1 hB2
              have hAuth1 := hXfer.xfer_auth_iff m1 iPost1 oo1 hMidInv1
              have hAuth2 := hXfer.xfer_auth_iff m2 iPost2 oo2 hMidInv2
              refine ⟨rfl, hCutObs, hPrePair.1, hPostPair.1, ?_, fun h => by cases h⟩
              intro _
              refine ⟨hAuth1, hAuth2, hAuth1.symm.trans (hPostPair.2.1.trans hAuth2), fun hRelPostA => ?_⟩
              have hRelPostB := hXfer.xfer_rel_nonwidening m1 m2 iPost1 iPost2 oo1 oo2 hMidInv1 hMidInv2 hRelPostA
              obtain ⟨hPostPubS, hPostPubO, hPostPubE, hPostPubObs⟩ := hPostPair.2.2 hRelPostB
              have hSrcPubO := hXfer.xfer_pubOut_back oo1 oo2 hPostPubO
              have hSrcPubE := hXfer.xfer_pubEffs_back ef1 ef2 hPostPubE
              simp only [hPrePair.1, hPrePubS, hPrePubO, hPrePubE, hPrePubObs, hCutObs,
                hPostPair.1, hPostPubS, hSrcPubO, hSrcPubE, hPostPubO, hPostPubE, hPostPubObs]
        | false =>
          have hSw2 : shouldSwitch m2 = false := hSwEq.symm.trans hSw1
          rw [hSw1] at hEv1; rw [hSw2] at hEv2
          simp only [Bool.false_eq_true, ↓reduceIte] at hEv1 hEv2
          cases hA1 : sysA.run m1 iPost1 with
          | none => rw [hA1] at hEv1; cases hEv1
          | some q1 =>
            rcases q1 with ⟨f1, oo1, ef1, obA1⟩
            rw [hA1] at hEv1
            cases hA2 : sysA.run m2 iPost2 with
            | none => rw [hA2] at hEv2; cases hEv2
            | some q2 =>
              rcases q2 with ⟨f2, oo2, ef2, obA2⟩
              rw [hA2] at hEv2
              simp only [Option.some.injEq, Prod.mk.injEq] at hEv1 hEv2
              obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hEv1
              obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hEv2
              have hCutObs : handoffObs m1 false = handoffObs m2 false :=
                hXfer.xfer_obs_pub m1 m2 false hPrePubS
              have hPostPair :=
                (hNIA m1 m2 iPost1 iPost2 hMidInv1 hMidInv2 hMidDom1 hMidDom2 hPrePubS hPubPost).2
                  f1 oo1 ef1 obA1 f2 oo2 ef2 obA2 hA1 hA2
              refine ⟨rfl, hCutObs, hPrePair.1, hPostPair.1, (fun h => by cases h), ?_⟩
              intro _
              refine ⟨hPostPair.2.1, fun hRelPost => ?_⟩
              obtain ⟨hPostPubS, hPostPubO, hPostPubE, hPostPubObs⟩ := hPostPair.2.2 hRelPost
              simp only [hPrePair.1, hPrePubS, hPrePubO, hPrePubE, hPrePubObs, hCutObs,
                hPostPair.1, hPostPubS, hPostPubO, hPostPubE, hPostPubObs]

/-- Inductive multi-step paired execution relation on a `PairedRunSystem` tracking
    step-by-step authorized release equivalence (`sys.pol.EffectiveEq`) along arbitrary
    command sequences (supporting arbitrary declassifying release policies!). -/
inductive PairedSteps {S I O E Eff Obs PS PI PO PEff PObs Rel : Type}
    (sys : PairedRunSystem S I O E Eff Obs PS PI PO PEff PObs Rel) :
    S → S → List I → List I → S → S →
    List (Bool × PS × PO × PEff × PObs) → List (Bool × PS × PO × PEff × PObs) → Prop where
  | nil {s1 s2 : S} :
      sys.contract.inv s1 → sys.contract.inv s2 →
      PairedSteps sys s1 s2 [] [] s1 s2 [] []
  | cons {s1 s2 s1' s2' s1Fin s2Fin : S} {i1 i2 : I} {r1 r2 : List I}
      {o1 o2 : Outcome O E} {e1 e2 : List Eff} {ob1 ob2 : Obs}
      {tr1 tr2 : List (Bool × PS × PO × PEff × PObs)} :
      sys.contract.inv s1 → sys.contract.inv s2 →
      sys.contract.dom s1 i1 → sys.contract.dom s2 i2 →
      sys.run s1 i1 = some (s1', o1, e1, ob1) →
      sys.run s2 i2 = some (s2', o2, e2, ob2) →
      sys.pol.EffectiveEq s1 i1 o1 s2 i2 o2 →
      PairedSteps sys s1' s2' r1 r2 s1Fin s2Fin tr1 tr2 →
      PairedSteps sys s1 s2 (i1 :: r1) (i2 :: r2) s1Fin s2Fin
        ((o1.isOk, sys.pubState s1', sys.pubOut o1, sys.pubEffs e1, sys.pubObs ob1) :: tr1)
        ((o2.isOk, sys.pubState s2', sys.pubOut o2, sys.pubEffs e2, sys.pubObs ob2) :: tr2)

/-- Multi-step NI lemma: under `PairedRunNI sys`, any pair of multi-step executions on
    publicly equivalent command sequences with step-wise permitted release equivalence
    produces byte-identical multi-step public traces and publicly equivalent final states! -/
theorem pairedSteps_ni {S I O E Eff Obs PS PI PO PEff PObs Rel : Type}
    {sys : PairedRunSystem S I O E Eff Obs PS PI PO PEff PObs Rel}
    (hNI : PairedRunNI sys)
    {s1 s2 s1Fin s2Fin : S} {cs1 cs2 : List I}
    {tr1 tr2 : List (Bool × PS × PO × PEff × PObs)}
    (hPubS : sys.pubState s1 = sys.pubState s2)
    (hPubCs : cs1.map sys.pubIn = cs2.map sys.pubIn)
    (hP : PairedSteps sys s1 s2 cs1 cs2 s1Fin s2Fin tr1 tr2) :
    sys.pubState s1Fin = sys.pubState s2Fin ∧ tr1 = tr2 := by
  induction hP with
  | nil _ _ => exact ⟨hPubS, rfl⟩
  | @cons sa sb sa' sb' saFin sbFin i1 i2 r1 r2 o1 o2 e1 e2 ob1 ob2 tr1' tr2'
      hInv1 hInv2 hDom1 hDom2 hRun1 hRun2 hRel _ ih =>
    simp only [List.map_cons, List.cons.injEq] at hPubCs
    have hPair := (hNI sa sb i1 i2 hInv1 hInv2 hDom1 hDom2 hPubS hPubCs.1).2
      sa' o1 e1 ob1 sb' o2 e2 ob2 hRun1 hRun2
    obtain ⟨hPubS', hPubO, hPubE, hPubObs⟩ := hPair.2.2 hRel
    obtain ⟨hFinEq, hTrEq⟩ := ih hPubS' hPubCs.2
    exact ⟨hFinEq, by simp [hPair.1, hPubS', hPubO, hPubE, hPubObs, hTrEq]⟩

private theorem pairedSteps_end_inv {S I O E Eff Obs PS PI PO PEff PObs Rel : Type}
    {sys : PairedRunSystem S I O E Eff Obs PS PI PO PEff PObs Rel}
    {s1 s2 s1Fin s2Fin : S} {cs1 cs2 : List I}
    {tr1 tr2 : List (Bool × PS × PO × PEff × PObs)}
    (hP : PairedSteps sys s1 s2 cs1 cs2 s1Fin s2Fin tr1 tr2) :
    sys.contract.inv s1Fin ∧ sys.contract.inv s2Fin := by
  induction hP with
  | nil hi1 hi2 => exact ⟨hi1, hi2⟩
  | cons _ _ _ _ _ _ _ _ ih => exact ih

/-- Multi-step mixed-history NI across an arbitrary prefix `preCmds` in `A`, an active
    public-only switch (`shouldSwitch m1 = true`) + transfer `xfer` into `B`, and an
    arbitrary continuation `postCmds` in `B` — enforcing non-widening release authorization
    and source-level public output/effect reflection at the cut boundary! -/
theorem mixed_multiStep_paired_ni
    {SA SB I O E Eff ObsA ObsB PS PI POA POB PEffA PEffB PObsA PObsB RelA RelB TimH LenH RecH : Type}
    {sysA : PairedRunSystem SA I O E Eff ObsA PS PI POA PEffA PObsA RelA}
    {sysB : PairedRunSystem SB I O E Eff ObsB PS PI POB PEffB PObsB RelB}
    {shouldSwitch : SA → Bool}
    {xfer : SA → SB}
    {handoffObs : SA → Bool → HandoffObsChannels TimH LenH RecH}
    (hNIA : PairedRunNI sysA)
    (hNIB : PairedRunNI sysB)
    (hPubSw : PublicSwitchInvariant sysA.pubState shouldSwitch)
    (hXfer : HandoffTransferNI sysA sysB xfer handoffObs)
    {s1 s2 m1 m2 : SA} {f1 f2 : SB}
    {pre1 pre2 post1 post2 : List I}
    {trPre1 trPre2 : List (Bool × PS × POA × PEffA × PObsA)}
    {trPost1 trPost2 : List (Bool × PS × POB × PEffB × PObsB)}
    (hPub0 : sysA.pubState s1 = sysA.pubState s2)
    (hPubPre : pre1.map sysA.pubIn = pre2.map sysA.pubIn)
    (hPubPost : post1.map sysA.pubIn = post2.map sysA.pubIn)
    (hPre : PairedSteps sysA s1 s2 pre1 pre2 m1 m2 trPre1 trPre2)
    (hSw : shouldSwitch m1 = true)
    (hPost : PairedSteps sysB (xfer m1) (xfer m2) post1 post2 f1 f2 trPost1 trPost2) :
    shouldSwitch m1 = true ∧
    shouldSwitch m2 = true ∧
    handoffObs m1 true = handoffObs m2 true ∧
    trPre1 = trPre2 ∧
    trPost1 = trPost2 ∧
    sysB.pubState f1 = sysB.pubState f2 ∧
    (∀ i1 i2 f1' o1 e1 ob1 f2' o2 e2 ob2,
      sysA.contract.dom m1 i1 → sysA.contract.dom m2 i2 →
      sysA.pubIn i1 = sysA.pubIn i2 →
      sysB.run (xfer m1) i1 = some (f1', o1, e1, ob1) →
      sysB.run (xfer m2) i2 = some (f2', o2, e2, ob2) →
      (sysB.pol.authorized (xfer m1) i1 o1 ↔ sysA.pol.authorized m1 i1 o1) ∧
      (sysB.pol.authorized (xfer m2) i2 o2 ↔ sysA.pol.authorized m2 i2 o2) ∧
      (sysA.pol.authorized m1 i1 o1 ↔ sysA.pol.authorized m2 i2 o2) ∧
      (sysA.pol.EffectiveEq m1 i1 o1 m2 i2 o2 →
        sysB.pol.EffectiveEq (xfer m1) i1 o1 (xfer m2) i2 o2 ∧
        sysA.pubOut o1 = sysA.pubOut o2 ∧
        sysA.pubEffs e1 = sysA.pubEffs e2 ∧
        sysB.pubState f1' = sysB.pubState f2' ∧
        sysB.pubObs ob1 = sysB.pubObs ob2)) := by
  obtain ⟨hInvM1, hInvM2⟩ := pairedSteps_end_inv hPre
  obtain ⟨hPubMid, hTrPre⟩ := pairedSteps_ni hNIA hPub0 hPubPre hPre
  have hSwEq : shouldSwitch m1 = shouldSwitch m2 := hPubSw m1 m2 hPubMid
  have hSw2 : shouldSwitch m2 = true := hSwEq.symm.trans hSw
  have hCutObs : handoffObs m1 true = handoffObs m2 true :=
    hXfer.xfer_obs_pub m1 m2 true hPubMid
  have hPubPostB : post1.map sysB.pubIn = post2.map sysB.pubIn := by
    clear hPre hPost
    induction post1 generalizing post2 with
    | nil => cases post2 with | nil => rfl | cons _ _ => simp at hPubPost
    | cons a ra ih =>
      cases post2 with
      | nil => simp at hPubPost
      | cons b rb =>
        simp only [List.map_cons, List.cons.injEq] at hPubPost ⊢
        exact ⟨hXfer.xfer_pubIn a b hPubPost.1, ih hPubPost.2⟩
  obtain ⟨hPubFin, hTrPost⟩ :=
    pairedSteps_ni hNIB (hXfer.xfer_pubState m1 m2 hPubMid) hPubPostB hPost
  refine ⟨hSw, hSw2, hCutObs, hTrPre, hTrPost, hPubFin, ?_⟩
  intro i1 i2 f1' o1 e1 ob1 f2' o2 e2 ob2 hDom1 hDom2 hPubI hRun1 hRun2
  have hPostPair :=
    (hNIB (xfer m1) (xfer m2) i1 i2
      (hXfer.xfer_inv m1 hInvM1) (hXfer.xfer_inv m2 hInvM2)
      (hXfer.xfer_dom m1 i1 hInvM1 hDom1) (hXfer.xfer_dom m2 i2 hInvM2 hDom2)
      (hXfer.xfer_pubState m1 m2 hPubMid) (hXfer.xfer_pubIn i1 i2 hPubI)).2
      f1' o1 e1 ob1 f2' o2 e2 ob2 hRun1 hRun2
  have hAuth1 := hXfer.xfer_auth_iff m1 i1 o1 hInvM1
  have hAuth2 := hXfer.xfer_auth_iff m2 i2 o2 hInvM2
  refine ⟨hAuth1, hAuth2, hAuth1.symm.trans (hPostPair.2.1.trans hAuth2), fun hRelA => ?_⟩
  have hRelB := hXfer.xfer_rel_nonwidening m1 m2 i1 i2 o1 o2 hInvM1 hInvM2 hRelA
  obtain ⟨hPS', hPO', hPE', hPObs'⟩ := hPostPair.2.2 hRelB
  exact ⟨hRelB, hXfer.xfer_pubOut_back o1 o2 hPO', hXfer.xfer_pubEffs_back e1 e2 hPE', hPS', hPObs'⟩

/-- Successive-cut transfer composition (`A → B → C`) for `HandoffTransferNI`. -/
theorem handoffTransferNI_comp
    {SA SB SC I O E Eff ObsA ObsB ObsC PS PI POA POB POC PEffA PEffB PEffC PObsA PObsB PObsC RelA RelB RelC TimH LenH RecH : Type}
    {sysA : PairedRunSystem SA I O E Eff ObsA PS PI POA PEffA PObsA RelA}
    {sysB : PairedRunSystem SB I O E Eff ObsB PS PI POB PEffB PObsB RelB}
    {sysC : PairedRunSystem SC I O E Eff ObsC PS PI POC PEffC PObsC RelC}
    {xfer1 : SA → SB} {xfer2 : SB → SC}
    {handoffObs1 : SA → Bool → HandoffObsChannels TimH LenH RecH}
    {handoffObs2 : SB → Bool → HandoffObsChannels TimH LenH RecH}
    (h1 : HandoffTransferNI sysA sysB xfer1 handoffObs1)
    (h2 : HandoffTransferNI sysB sysC xfer2 handoffObs2) :
    HandoffTransferNI sysA sysC (xfer2 ∘ xfer1) handoffObs1 where
  xfer_inv             := fun sA hi => h2.xfer_inv (xfer1 sA) (h1.xfer_inv sA hi)
  xfer_dom             := fun sA i hi hd =>
    h2.xfer_dom (xfer1 sA) i (h1.xfer_inv sA hi) (h1.xfer_dom sA i hi hd)
  xfer_pubState        := fun s1 s2 hp => h2.xfer_pubState (xfer1 s1) (xfer1 s2) (h1.xfer_pubState s1 s2 hp)
  xfer_obs_pub         := h1.xfer_obs_pub
  handoff_sel_eq       := h1.handoff_sel_eq
  xfer_pubIn           := fun i1 i2 hp => h2.xfer_pubIn i1 i2 (h1.xfer_pubIn i1 i2 hp)
  xfer_auth_iff        := fun sA i o hi =>
    (h2.xfer_auth_iff (xfer1 sA) i o (h1.xfer_inv sA hi)).trans (h1.xfer_auth_iff sA i o hi)
  xfer_rel_nonwidening := fun s1 s2 i1 i2 o1 o2 hi1 hi2 heff =>
    h2.xfer_rel_nonwidening (xfer1 s1) (xfer1 s2) i1 i2 o1 o2
      (h1.xfer_inv s1 hi1) (h1.xfer_inv s2 hi2)
      (h1.xfer_rel_nonwidening s1 s2 i1 i2 o1 o2 hi1 hi2 heff)
  xfer_pubOut_back     := fun o1 o2 h => h1.xfer_pubOut_back o1 o2 (h2.xfer_pubOut_back o1 o2 h)
  xfer_pubEffs_back    := fun e1 e2 h => h1.xfer_pubEffs_back e1 e2 (h2.xfer_pubEffs_back e1 e2 h)

/-- **Negative Rejection Theorem #3 (`refute_secret_conditioned_switch`):**
    If two publicly equivalent reachable runs reach mid-states `(sMid1, sMid2)` where
    `shouldSwitch sMid1 ≠ shouldSwitch sMid2`, then `MixedPairedRunNI` is STRICTLY FALSE
    (leaking secret through `sw` and `cutObs.selection`) — EVEN when `sysA` and `sysB`
    individually satisfy `PairedRunNI` and `xfer = id`! -/
theorem refute_secret_conditioned_switch
    {SA SB I O E Eff ObsA ObsB PS PI POA POB PEffA PEffB PObsA PObsB RelA RelB TimH LenH RecH : Type}
    {sysA : PairedRunSystem SA I O E Eff ObsA PS PI POA PEffA PObsA RelA}
    {sysB : PairedRunSystem SB I O E Eff ObsB PS PI POB PEffB PObsB RelB}
    {shouldSwitch : SA → Bool}
    {xfer : SA → SB}
    {handoffObs : SA → Bool → HandoffObsChannels TimH LenH RecH}
    {s1 s2 sMid1 sMid2 : SA} {iPre1 iPre2 iPost1 iPost2 : I}
    {oPre1 oPre2 oPost1 oPost2 : Outcome O E} {sw1 sw2 : Bool}
    {tr1 tr2 : MixedPairedTrace PS POA POB PEffA PEffB PObsA PObsB TimH LenH RecH}
    (hInv1 : sysA.contract.inv s1) (hInv2 : sysA.contract.inv s2)
    (hDom1 : sysA.contract.dom s1 iPre1) (hDom2 : sysA.contract.dom s2 iPre2)
    (hMidOk1 : ∀ m op ep ob, sysA.run s1 iPre1 = some (m, op, ep, ob) →
      sysA.contract.inv m ∧ sysA.contract.dom m iPost1)
    (hMidOk2 : ∀ m op ep ob, sysA.run s2 iPre2 = some (m, op, ep, ob) →
      sysA.contract.inv m ∧ sysA.contract.dom m iPost2)
    (hPubS : sysA.pubState s1 = sysA.pubState s2)
    (hPubPre : sysA.pubIn iPre1 = sysA.pubIn iPre2)
    (hPubPost : sysA.pubIn iPost1 = sysA.pubIn iPost2)
    (hEv1 : evalMixedPaired sysA sysB shouldSwitch xfer handoffObs s1 iPre1 iPost1 =
      some (sMid1, oPre1, sw1, oPost1, tr1))
    (hEv2 : evalMixedPaired sysA sysB shouldSwitch xfer handoffObs s2 iPre2 iPost2 =
      some (sMid2, oPre2, sw2, oPost2, tr2))
    (hRelPre : sysA.pol.EffectiveEq s1 iPre1 oPre1 s2 iPre2 oPre2)
    (hSwNe : sw1 ≠ sw2) :
    ¬ MixedPairedRunNI sysA sysB shouldSwitch xfer handoffObs := by
  intro hNI
  have hRes := (hNI s1 s2 iPre1 iPre2 iPost1 iPost2 hInv1 hInv2 hDom1 hDom2 hMidOk1 hMidOk2
    hPubS hPubPre hPubPost).2.2 sMid1 oPre1 sw1 oPost1 tr1 sMid2 oPre2 sw2 oPost2 tr2
    hEv1 hEv2 hRelPre
  exact hSwNe hRes.1

/-- Fundamental separation theorem: ordinary state equality (`sysA = sysB`, `xfer = id`)
    plus individual `PairedRunNI` does NOT imply `MixedPairedRunNI` when the switch
    selector reads private state! -/
theorem ordinary_state_equality_insufficient_for_mixed_ni :
    let c : TransitionContract Bool Unit Unit Unit Empty :=
      { init := fun _ => True, dom := fun _ _ => True, accept := fun _ _ => True
        step := fun s _ s' out effs => s' = s ∧ out = .ok () ∧ effs = [], inv := fun _ => True }
    let sys : PairedRunSystem Bool Unit Unit Unit Empty
        (ObsChannels Unit Nat Nat Unit Unit) Unit Unit Unit Unit
        (ObsChannels Unit Nat Nat Unit Unit) Unit :=
      { contract := c
        run := fun s _ => some (s, .ok (), [],
          { pubOut := (), timing := 1, varLen := 8, selection := (), recovery := () })
        run_sound := fun _ _ _ _ _ _ _ _ h => by
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl, _⟩ := h; exact ⟨rfl, rfl, rfl⟩
        pubState := fun _ => (), pubIn := fun _ => (), pubOut := fun _ => (),
        pubEffs := fun _ => (), pubObs := id,
        pol := ReleasePolicy.noRelease Bool Unit Unit Unit Unit }
    let secretSwitch : Bool → Bool := id
    let cutObs : Bool → Bool → HandoffObsChannels Nat Nat Unit :=
      fun _ sw => { pubOut := (), timing := if sw then 10 else 0, varLen := 8, selection := sw, recovery := () }
    PairedRunNI sys ∧
    ¬ PublicSwitchInvariant sys.pubState secretSwitch ∧
    ¬ MixedPairedRunNI sys sys secretSwitch id cutObs := by
  intro c sys secretSwitch cutObs
  refine ⟨?_, ?_, ?_⟩
  · intro s1 s2 _ _ _ _ _ _ _ _
    refine ⟨Iff.rfl, fun _ _ _ _ _ _ _ _ h1 h2 => ?_⟩
    simp only [sys, Option.some.injEq, Prod.mk.injEq] at h1 h2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h1
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h2
    exact ⟨rfl, Iff.rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩
  · intro hPub
    have h := hPub true false rfl
    cases h
  · exact refute_secret_conditioned_switch (sysA := sys) (sysB := sys)
      (shouldSwitch := secretSwitch) (xfer := id) (handoffObs := cutObs)
      (s1 := true) (s2 := false) (iPre1 := ()) (iPre2 := ()) (iPost1 := ()) (iPost2 := ())
      trivial trivial trivial trivial
      (fun _ _ _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ _ _ => ⟨trivial, trivial⟩)
      rfl rfl rfl rfl rfl
      (ReleasePolicy.effectiveEq_of_unauth sys.pol (fun h => h) (fun h => h))
      (by decide)

/-! ============================================================================
    SECTION 5: Conditional-Distribution Preservation Across Mixed Histories
    ============================================================================ -/

/-- All cut positions for a two-stage stochastic experiment (e.g., two-draw lottery):
    before stage 1, mid-experiment after stage 1, or after stage 2. -/
inductive TwoStageCutPos where
  | beforeStage1
  | afterStage1
  | afterStage2
  deriving DecidableEq, BEq, Repr

/-- Target-neutral two-stage stochastic realization abstracting to `(Sa1, Sa2)`. -/
structure StochasticRealization (Sc1 Sc2 Sa1 Sa2 : Type) where
  stage1Dist   : FiniteDist Sc1
  stage2Kernel : Sc1 → FiniteDist Sc2
  proj1        : Sc1 → Sa1
  proj2        : Sc2 → Sa2

/-- Two-stage stochastic handoff from source `src` to destination `dst`, equipping
    representation transfers at cut 1 (`xfer1`) and cut 2 (`xfer2`). -/
structure StochasticHandoff (Sc1A Sc2A Sc1B Sc2B Sa1 Sa2 : Type) where
  src          : StochasticRealization Sc1A Sc2A Sa1 Sa2
  dst          : StochasticRealization Sc1B Sc2B Sa1 Sa2
  xfer1        : Sc1A → Sc1B
  xfer2        : Sc1A × Sc2A → Sc1B × Sc2B
  xfer1_comm   : ∀ c1, dst.proj1 (xfer1 c1) = src.proj1 c1
  xfer2_comm   : ∀ p, (dst.proj1 (xfer2 p).1, dst.proj2 (xfer2 p).2) = (src.proj1 p.1, src.proj2 p.2)

/-- Exact mixed joint distribution produced by executing `sh` and handing off at `cut`. -/
def StochasticHandoff.mixedDistAtCut {Sc1A Sc2A Sc1B Sc2B Sa1 Sa2 : Type}
    (sh : StochasticHandoff Sc1A Sc2A Sc1B Sc2B Sa1 Sa2) :
    TwoStageCutPos → FiniteDist (Sc1B × Sc2B)
  | .beforeStage1 => FiniteDist.bindJoint sh.dst.stage1Dist sh.dst.stage2Kernel
  | .afterStage1  => FiniteDist.bindJoint (sh.src.stage1Dist.pushforward sh.xfer1) sh.dst.stage2Kernel
  | .afterStage2  => (FiniteDist.bindJoint sh.src.stage1Dist sh.src.stage2Kernel).pushforward sh.xfer2

/-- Joint abstract projection on destination outcomes. -/
def StochasticHandoff.dstProj {Sc1A Sc2A Sc1B Sc2B Sa1 Sa2 : Type}
    (sh : StochasticHandoff Sc1A Sc2A Sc1B Sc2B Sa1 Sa2) (p : Sc1B × Sc2B) : Sa1 × Sa2 :=
  (sh.dst.proj1 p.1, sh.dst.proj2 p.2)

/-- **Conditional-Distribution Preservation Across Mixed Histories (`MixedCondDistPreservation`):**
    At EVERY cut position `cut ∈ {beforeStage1, afterStage1, afterStage2}`:
    1. Exact full joint distribution pushforward refinement onto `bindJoint d1Spec k2Spec`,
    2. Exact relational coupling (`CouplingRefines`) onto `bindJoint d1Spec k2Spec`,
    3. Exact conditional continuation distribution preservation: for EVERY positive-mass
       first-stage outcome `a1`, conditioning the mixed distribution at `cut` on `proj1 = a1`
       and projecting onto stage 2 equals `k2Spec a1` identically! -/
def MixedCondDistPreservation {Sc1A Sc2A Sc1B Sc2B Sa1 Sa2 : Type} [DecidableEq Sa1]
    (sh : StochasticHandoff Sc1A Sc2A Sc1B Sc2B Sa1 Sa2)
    (d1Spec : FiniteDist Sa1) (k2Spec : Sa1 → FiniteDist Sa2) : Prop :=
  let specJoint := FiniteDist.bindJoint d1Spec k2Spec
  ∀ cut : TwoStageCutPos,
    let dMix := sh.mixedDistAtCut cut
    DistPushforwardRefines sh.dstProj dMix specJoint ∧
    CouplingRefines (fun c a => sh.dstProj c = a) dMix specJoint ∧
    ∀ (a1 : Sa1)
      (hposMix : 0 < dMix.eventWeight (fun p => decide (sh.dst.proj1 p.1 = a1))),
      DistEquiv
        ((dMix.condDist (fun p => decide (sh.dst.proj1 p.1 = a1)) hposMix).pushforward
          (fun p => sh.dst.proj2 p.2))
        (k2Spec a1)

/-- Helper: whenever `DistPushforwardRefines sh.dstProj dMix (bindJoint d1Spec k2Spec)`,
    conditioning `dMix` on `proj1 = a1` and projecting onto stage 2 recovers `k2Spec a1`! -/
theorem cond_continuation_of_joint_pushforward {Sc1B Sc2B Sa1 Sa2 : Type} [DecidableEq Sa1]
    {proj1 : Sc1B → Sa1} {proj2 : Sc2B → Sa2}
    {dMix : FiniteDist (Sc1B × Sc2B)}
    {d1Spec : FiniteDist Sa1} {k2Spec : Sa1 → FiniteDist Sa2}
    (hJoint : DistPushforwardRefines (fun p : Sc1B × Sc2B => (proj1 p.1, proj2 p.2))
      dMix (FiniteDist.bindJoint d1Spec k2Spec))
    (a1 : Sa1)
    (hposMix : 0 < dMix.eventWeight (fun p => decide (proj1 p.1 = a1))) :
    DistEquiv
      ((dMix.condDist (fun p => decide (proj1 p.1 = a1)) hposMix).pushforward (fun p => proj2 p.2))
      (k2Spec a1) := by
  let specJoint := FiniteDist.bindJoint d1Spec k2Spec
  have hposSpec : 0 < specJoint.eventWeight (fun q => decide (q.1 = a1)) := by
    have hEq := hJoint (fun q => decide (q.1 = a1))
    rw [FiniteDist.eventWeight_pushforward, FiniteDist.totalWeight_pushforward] at hEq
    have hMul : 0 < specJoint.eventWeight (fun q => decide (q.1 = a1)) * dMix.totalWeight := by
      rw [← hEq]
      exact Nat.mul_pos hposMix specJoint.totalPos
    exact Nat.pos_of_mul_pos_right hMul
  have hCond := DistPushforwardRefines.condDist_pushforward hJoint
    (fun q => decide (q.1 = a1)) hposMix hposSpec
  have hSnd1 := DistEquiv.pushforward_congr Prod.snd hCond
  have hSnd2 := FiniteDist.bindJoint_cond_snd_equiv d1Spec k2Spec a1 hposSpec
  have hTrans := DistEquiv.trans hSnd1 hSnd2
  intro ev2
  have h := hTrans ev2
  simpa [FiniteDist.eventWeight_pushforward, FiniteDist.totalWeight_pushforward] using h

private def liftEntries {α : Type} {P : α → Prop} :
    (xs : List (α × Nat)) → (∀ p ∈ xs, P p.1) → List ({ x : α // P x } × Nat)
  | [], _ => []
  | (a, w) :: rest, h =>
    (⟨a, h (a, w) (List.mem_cons_self ..)⟩, w) ::
      liftEntries rest (fun q hq => h q (List.mem_cons_of_mem _ hq))

private theorem liftEntries_map_fst {α β : Type} {P : α → Prop} (f : α → β)
    (xs : List (α × Nat)) (h : ∀ p ∈ xs, P p.1) :
    (liftEntries xs h).map (fun p => (f p.1.1, p.2)) = xs.map (fun p => (f p.1, p.2)) := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨a, w⟩
    simp [liftEntries, ih]

private theorem weightSumNat_liftEntries {α : Type} {P : α → Prop}
    (xs : List (α × Nat)) (h : ∀ p ∈ xs, P p.1) :
    weightSumNat (liftEntries xs h) = weightSumNat xs := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨a, w⟩
    simp [liftEntries, weightSumNat, ih]

private theorem denomProd_liftEntries {α β : Type} {P : α → Prop}
    (k : α → FiniteDist β) (xs : List (α × Nat)) (h : ∀ p ∈ xs, P p.1) :
    FiniteDist.denomProd (fun x : { a // P a } => k x.1) (liftEntries xs h) =
      FiniteDist.denomProd k xs := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨a, w⟩
    simp [liftEntries, FiniteDist.denomProd, ih]

private theorem bindJointEntries_liftEntries {α β : Type} {P : α → Prop}
    (k : α → FiniteDist β) (xs : List (α × Nat)) (h : ∀ p ∈ xs, P p.1) :
    (FiniteDist.bindJointEntries (fun x : { a // P a } => k x.1) (liftEntries xs h)).map
        (fun p => ((p.1.1.1, p.1.2), p.2)) =
      FiniteDist.bindJointEntries k xs := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨a, w⟩
    simp only [liftEntries, FiniteDist.bindJointEntries, List.map_append, List.map_map,
      Function.comp_def, denomProd_liftEntries]
    congr 1
    have hcomm :
        (FiniteDist.bindJointEntries (fun x : { a // P a } => k x.1)
          (liftEntries rest (fun q hq => h q (List.mem_cons_of_mem _ hq)))).map
          (fun x => ((x.1.1.1, x.1.2), x.2 * (k a).totalWeight)) =
        ((FiniteDist.bindJointEntries (fun x : { a // P a } => k x.1)
          (liftEntries rest (fun q hq => h q (List.mem_cons_of_mem _ hq)))).map
          (fun x => ((x.1.1.1, x.1.2), x.2))).map (fun r => (r.1, r.2 * (k a).totalWeight)) := by
      simp [List.map_map, Function.comp_def]
    rw [hcomm, ih (fun q hq => h q (List.mem_cons_of_mem _ hq))]

/-- Invariant-restricted conditional continuation handoff theorem:
    requires `kC c1` to refine `kA (f1 c1)` ONLY on reachable stage-1 states satisfying
    `inv c1` (eliminating any need for artificial fallback branches on ill-formed states). -/
theorem cond_handoff_preserves_joint_inv {Sc1 Sc2 Sa1 Sa2 : Type}
    {f1 : Sc1 → Sa1} {f2 : Sc2 → Sa2}
    {d1C : FiniteDist Sc1} {d1A : FiniteDist Sa1}
    {kC : Sc1 → FiniteDist Sc2} {kA : Sa1 → FiniteDist Sa2}
    (inv : Sc1 → Prop)
    (hSupp : ∀ p ∈ d1C.entries, inv p.1)
    (h1 : DistPushforwardRefines f1 d1C d1A)
    (h2 : ∀ c1, inv c1 → DistPushforwardRefines f2 (kC c1) (kA (f1 c1))) :
    DistPushforwardRefines (fun p : Sc1 × Sc2 => (f1 p.1, f2 p.2))
      (FiniteDist.bindJoint d1C kC) (FiniteDist.bindJoint d1A kA) := by
  let d1Sub : FiniteDist { c1 : Sc1 // inv c1 } :=
    ⟨liftEntries d1C.entries hSupp, by rw [weightSumNat_liftEntries]; exact d1C.totalPos⟩
  have h1Sub : DistPushforwardRefines (fun x : { c1 : Sc1 // inv c1 } => f1 x.1) d1Sub d1A := by
    intro ev
    have heq := h1 ev
    unfold FiniteDist.pushforward FiniteDist.eventWeight FiniteDist.totalWeight at heq ⊢
    dsimp only [d1Sub] at heq ⊢
    rw [liftEntries_map_fst]
    exact heq
  have hSubJoint := DistPushforwardRefines.cond_handoff_preserves_joint
    (f1 := fun x : { c1 : Sc1 // inv c1 } => f1 x.1) (f2 := f2)
    (kC := fun x : { c1 : Sc1 // inv c1 } => kC x.1) h1Sub (fun x => h2 x.1 x.2)
  intro ev
  have heq := hSubJoint ev
  have hEnt : ((FiniteDist.bindJoint d1Sub (fun x => kC x.1)).pushforward
        (fun p => (f1 p.1.1, f2 p.2))).entries =
      ((FiniteDist.bindJoint d1C kC).pushforward (fun p => (f1 p.1, f2 p.2))).entries := by
    unfold FiniteDist.pushforward FiniteDist.bindJoint
    dsimp only [d1Sub]
    rw [← bindJointEntries_liftEntries kC d1C.entries hSupp]
    simp [List.map_map, Function.comp_def]
  unfold FiniteDist.eventWeight FiniteDist.totalWeight at heq ⊢
  rwa [hEnt] at heq

/-- **Theorem 5 (`mixed_cond_dist_preservation_all_cuts`):**
    Parameterized by reachable stage-1 invariants `(invA, invB)` preserved by `sh.xfer1`:
    if both `src` and `dst` preserve stage-1 and conditional stage-2 distributions on
    reachable states relative to `(d1Spec, k2Spec)`, then handing off at ANY cut position
    (`beforeStage1`, `afterStage1`, `afterStage2`) preserves BOTH exact conditional
    continuation distributions AND exact full joint distributions (and couplings) —
    requiring ZERO fallback behavior on unreachable/ill-formed states! -/
theorem mixed_cond_dist_preservation_all_cuts
    {Sc1A Sc2A Sc1B Sc2B Sa1 Sa2 : Type} [DecidableEq Sa1]
    (sh : StochasticHandoff Sc1A Sc2A Sc1B Sc2B Sa1 Sa2)
    (d1Spec : FiniteDist Sa1) (k2Spec : Sa1 → FiniteDist Sa2)
    (invA : Sc1A → Prop) (invB : Sc1B → Prop)
    (hSrcInv : ∀ p ∈ sh.src.stage1Dist.entries, invA p.1)
    (hDstInv : ∀ p ∈ sh.dst.stage1Dist.entries, invB p.1)
    (hXferInv : ∀ c1, invA c1 → invB (sh.xfer1 c1))
    (hSrc1 : DistPushforwardRefines sh.src.proj1 sh.src.stage1Dist d1Spec)
    (hSrc2 : ∀ c1, invA c1 → DistPushforwardRefines sh.src.proj2 (sh.src.stage2Kernel c1)
      (k2Spec (sh.src.proj1 c1)))
    (hDst1 : DistPushforwardRefines sh.dst.proj1 sh.dst.stage1Dist d1Spec)
    (hDst2 : ∀ c1, invB c1 → DistPushforwardRefines sh.dst.proj2 (sh.dst.stage2Kernel c1)
      (k2Spec (sh.dst.proj1 c1))) :
    MixedCondDistPreservation sh d1Spec k2Spec := by
  intro cut
  have hJoint : DistPushforwardRefines sh.dstProj (sh.mixedDistAtCut cut)
      (FiniteDist.bindJoint d1Spec k2Spec) := by
    cases cut with
    | beforeStage1 =>
      exact cond_handoff_preserves_joint_inv invB hDstInv hDst1 hDst2
    | afterStage1 =>
      have hPushInv : ∀ p ∈ (sh.src.stage1Dist.pushforward sh.xfer1).entries, invB p.1 := by
        intro p hp
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        exact hXferInv q.1 (hSrcInv q hq)
      have hPush1 : DistPushforwardRefines sh.dst.proj1
          (sh.src.stage1Dist.pushforward sh.xfer1) d1Spec := by
        apply DistPushforwardRefines.change_repr
        intro ev
        have heq := hSrc1 ev
        simpa [Function.comp_def, sh.xfer1_comm,
          FiniteDist.eventWeight_pushforward, FiniteDist.totalWeight_pushforward] using heq
      exact cond_handoff_preserves_joint_inv invB hPushInv hPush1 hDst2
    | afterStage2 =>
      have hSrcJoint := cond_handoff_preserves_joint_inv invA hSrcInv hSrc1 hSrc2
      apply DistPushforwardRefines.change_repr
      intro ev
      have heq := hSrcJoint ev
      simpa [StochasticHandoff.dstProj, sh.xfer2_comm, Function.comp_def,
        FiniteDist.eventWeight_pushforward, FiniteDist.totalWeight_pushforward] using heq
  exact ⟨hJoint, CouplingRefines.ofPushforward hJoint,
         cond_continuation_of_joint_pushforward hJoint⟩

/-- **Successive-Cut Stochastic Composition (`mixed_cond_dist_compose_two_cuts`):**
    Handing off at cut 1 (`A → B` via `xfer1AB`) and then handing off again after stage 2
    (`B → C` via `xfer2BC`) preserves the exact joint distribution, exact relational
    coupling (via Gluing Lemma `CouplingRefines.comp`), AND every exact conditional remainder! -/
theorem mixed_cond_dist_compose_two_cuts
    {Sc1A Sc2A Sc1B Sc2B Sc1C Sc2C Sa1 Sa2 : Type} [DecidableEq Sa1]
    (shAB : StochasticHandoff Sc1A Sc2A Sc1B Sc2B Sa1 Sa2)
    (shBC : StochasticHandoff Sc1B Sc2B Sc1C Sc2C Sa1 Sa2)
    (hMidEq : shBC.src = shAB.dst)
    (d1Spec : FiniteDist Sa1) (k2Spec : Sa1 → FiniteDist Sa2)
    (hPresAB : MixedCondDistPreservation shAB d1Spec k2Spec) :
    let dMix2 := (shAB.mixedDistAtCut .afterStage1).pushforward shBC.xfer2
    DistPushforwardRefines shBC.dstProj dMix2 (FiniteDist.bindJoint d1Spec k2Spec) ∧
    CouplingRefines (fun c a => shBC.dstProj c = a) dMix2 (FiniteDist.bindJoint d1Spec k2Spec) ∧
    ∀ (a1 : Sa1)
      (hpos : 0 < dMix2.eventWeight (fun p => decide (shBC.dst.proj1 p.1 = a1))),
      DistEquiv
        ((dMix2.condDist (fun p => decide (shBC.dst.proj1 p.1 = a1)) hpos).pushforward
          (fun p => shBC.dst.proj2 p.2))
        (k2Spec a1) := by
  intro dMix2
  have hAB1 := (hPresAB .afterStage1).1
  have hCoupAB := (hPresAB .afterStage1).2.1
  have hJoint2 : DistPushforwardRefines shBC.dstProj dMix2 (FiniteDist.bindJoint d1Spec k2Spec) := by
    apply DistPushforwardRefines.change_repr
    intro ev
    have heq := hAB1 ev
    have hComm : ∀ p, shBC.dstProj (shBC.xfer2 p) = shAB.dstProj p := by
      intro p
      have hc := shBC.xfer2_comm p
      simpa [StochasticHandoff.dstProj, hMidEq] using hc
    simpa [hComm, Function.comp_def, FiniteDist.eventWeight_pushforward,
      FiniteDist.totalWeight_pushforward] using heq
  have hCoupLift : CouplingRefines (fun c b => shBC.dstProj c = shAB.dstProj b)
      dMix2 (shAB.mixedDistAtCut .afterStage1) := by
    refine ⟨⟨(shAB.mixedDistAtCut .afterStage1).pushforward (fun b => (shBC.xfer2 b, b)), ?_, ?_⟩, ?_⟩
    · intro ev
      simp [dMix2, FiniteDist.eventWeight_pushforward, FiniteDist.totalWeight_pushforward]
    · intro ev
      simp [FiniteDist.eventWeight_pushforward, FiniteDist.totalWeight_pushforward]
    · intro p hmem _
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hmem
      have hc := shBC.xfer2_comm q.1
      simpa [StochasticHandoff.dstProj, hMidEq] using hc
  have hGlued := CouplingRefines.comp hCoupLift hCoupAB
  have hCoup2 : CouplingRefines (fun c a => shBC.dstProj c = a) dMix2 (FiniteDist.bindJoint d1Spec k2Spec) := by
    obtain ⟨c, hsupp⟩ := hGlued
    exact ⟨c, fun p hp hw => let ⟨m, h1, h2⟩ := hsupp p hp hw; h1.trans h2⟩
  exact ⟨hJoint2, hCoup2, cond_continuation_of_joint_pushforward hJoint2⟩

/-- Combined universal worst-case safety + exact conditional-distribution preservation across
    a representation-changing mid-experiment handoff cut (`SafeDistRefines`). -/
theorem mixed_handoff_preserves_safeDist
    {Src1 Src2 Out1A Out1B Out2 Sa1 Sa2 : Type}
    {safeA : Sa1 × Sa2 → Prop}
    {em1 : EntropyModel Src1} {em2 : EntropyModel Src2}
    {exec1 : Src1 → Out1A} {xfer : Out1A → Out1B}
    {exec2 : Out1B → Src2 → Out2}
    {proj1 : Out1B → Sa1} {proj2 : Out2 → Sa2}
    {execSpec : Src1 × Src2 → Sa1 × Sa2}
    (hSafe : ∀ s1 s2, safeA (proj1 (xfer (exec1 s1)), proj2 (exec2 (xfer (exec1 s1)) s2)))
    (hDist : DistPushforwardRefines (fun p : Out1B × Out2 => (proj1 p.1, proj2 p.2))
      ((EntropyModel.product em1 em2).inducedDist (fun s => (xfer (exec1 s.1), exec2 (xfer (exec1 s.1)) s.2)))
      ((EntropyModel.product em1 em2).inducedDist execSpec)) :
    SafeDistRefines
      (fun _ p => safeA (proj1 p.1, proj2 p.2))
      safeA
      (fun p => (proj1 p.1, proj2 p.2))
      (EntropyModel.product em1 em2)
      (fun s => (xfer (exec1 s.1), exec2 (xfer (exec1 s.1)) s.2))
      (EntropyModel.product em1 em2)
      execSpec where
  universalSafety := fun s => hSafe s.1 s.2
  safetyReflects  := fun _ h => h
  distRefines     := hDist

/-- **Negative Rejection Theorem #4 (`refute_biased_restart`):**
    If a handoff distribution `dBad` violates the exact conditional continuation weight
    for some positive-mass stage-1 outcome `a1` and stage-2 event `ev2` (e.g., restarting
    draw 1 / resampling with replacement or biasing draw 2), then `dBad` strictly fails
    `DistPushforwardRefines` AND `CouplingRefines` onto `bindJoint d1Spec k2Spec`! -/
theorem refute_biased_restart
    {Sc1B Sc2B Sa1 Sa2 : Type} [DecidableEq Sa1]
    {proj1 : Sc1B → Sa1} {proj2 : Sc2B → Sa2}
    {dBad : FiniteDist (Sc1B × Sc2B)}
    {d1Spec : FiniteDist Sa1} {k2Spec : Sa1 → FiniteDist Sa2}
    (a1 : Sa1) (ev2 : Sa2 → Bool)
    (hposBad : 0 < dBad.eventWeight (fun p => decide (proj1 p.1 = a1)))
    (hDisagree :
      ((dBad.condDist (fun p => decide (proj1 p.1 = a1)) hposBad).pushforward
        (fun p => proj2 p.2)).eventWeight ev2 * (k2Spec a1).totalWeight ≠
      (k2Spec a1).eventWeight ev2 *
      ((dBad.condDist (fun p => decide (proj1 p.1 = a1)) hposBad).pushforward
        (fun p => proj2 p.2)).totalWeight) :
    ¬ DistPushforwardRefines (fun p : Sc1B × Sc2B => (proj1 p.1, proj2 p.2))
        dBad (FiniteDist.bindJoint d1Spec k2Spec) ∧
    ¬ CouplingRefines (fun c a => (proj1 c.1, proj2 c.2) = a)
        dBad (FiniteDist.bindJoint d1Spec k2Spec) := by
  have hNotDist : ¬ DistPushforwardRefines (fun p : Sc1B × Sc2B => (proj1 p.1, proj2 p.2))
      dBad (FiniteDist.bindJoint d1Spec k2Spec) := by
    intro hDist
    have hCond := cond_continuation_of_joint_pushforward hDist a1 hposBad
    exact hDisagree (hCond ev2)
  exact ⟨hNotDist, fun hCoup => hNotDist (CouplingRefines.toPushforward hCoup)⟩

end WrelaTargets.Domains.Handoff.MixedHistory
