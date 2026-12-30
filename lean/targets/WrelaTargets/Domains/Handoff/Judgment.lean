/-
  WrelaTargets.Domains.Handoff.Judgment:
  Directional live-replacement judgment `Replaceable(A, B, boundary)`,
  cut-class factorization interface for linear `N + N` proof reuse (Design Contract E / AU-H1),
  explicit 8-class cut support matrix, and bounded secret-free cut eligibility rules.

  Trust & isolation invariants:
  - Tier 0B domain module under `WrelaTargets.Domains.Handoff`.
  - Zero transitive imports from `WrelaCore.Isa.Rv64` (imports only target-neutral
    `WrelaCore.Core.RelationalContract`).
  - Strictly standard Lean foundations (`propext`, `Quot.sound`, `Classical.choice`).
  - Pure total definitions, zero floating-point arithmetic.
-/
import WrelaCore.Core.RelationalContract

namespace WrelaTargets.Domains.Handoff.Judgment

open WrelaCore.Core.RelationalContract

/-! ============================================================================
    1. Eight Cut Classifications, Four Transfer Modes, and Explicit Support Matrix
    ============================================================================ -/

/-- The eight handoff cut classifications specified by AU-H1. -/
inductive CutClass where
  | stateless
  | quiescent
  | checkpoint
  | reprChanging
  | outstandingEffect
  | leaseConcurrent
  | probabilisticSecret
  | distributed
  deriving DecidableEq, BEq, Repr

/-- The four live-transfer execution modes specified in Design Contract E. -/
inductive TransferMode where
  | codeOnly
  | direct
  | canonical
  | incremental
  deriving DecidableEq, BEq, Repr

/-- Explicit support classification for `(CutClass, TransferMode)` pairs.
    Unsupported combinations MUST carry an explicit refusal reason rather than
    being silently weakened or coerced. -/
inductive CutSupportStatus where
  | supported
  | unsupportedWithReason (reason : String)
  deriving DecidableEq, BEq, Repr

def CutSupportStatus.isSupported : CutSupportStatus → Bool
  | .supported => true
  | .unsupportedWithReason _ => false

/-- Closed support matrix across all 8 cut classifications and 4 transfer modes.
    - `distributed` consensus cuts are explicitly unsupported across all modes.
    - `codeOnly` identity rebinding is unsupported whenever state representation,
      outstanding obligations, lease clocks, or paired-run/conditional distributions
      require an explicit transfer proof. -/
def cutClassSupport (cls : CutClass) (mode : TransferMode) : CutSupportStatus :=
  match cls, mode with
  | .distributed, _ =>
      .unsupportedWithReason
        "distributed consensus cuts are outside single-owner F4 handoff scope"
  | .reprChanging, .codeOnly =>
      .unsupportedWithReason
        "representation-changing cuts cannot use code-only identity transfer"
  | .outstandingEffect, .codeOnly =>
      .unsupportedWithReason
        "outstanding-effect cuts require explicit outbox and dedup obligation transfer"
  | .leaseConcurrent, .codeOnly =>
      .unsupportedWithReason
        "lease/concurrent cuts require explicit remaining-tick and epoch fence transfer"
  | .probabilisticSecret, .codeOnly =>
      .unsupportedWithReason
        "probabilistic/secret cuts require paired-run and conditional-distribution transfer"
  | _, _ => .supported

theorem distributed_always_unsupported (mode : TransferMode) :
    (cutClassSupport .distributed mode).isSupported = false := by
  cases mode <;> rfl

theorem reprChanging_codeOnly_unsupported :
    (cutClassSupport .reprChanging .codeOnly).isSupported = false := rfl

/-! ============================================================================
    2. Public Theorem Identity vs. Private Instance State & Live Obligations
    ============================================================================ -/

/-- Public, content-addressed theorem and realization identity.
    Strictly separated from live private instance state so changing instance
    secrets never alters theorem identity. -/
structure RealizationBinding where
  realizationDigest   : String
  admissionRootDigest : String
  schemaDigest        : String
  theoremId           : String
  deriving DecidableEq, BEq, Repr

/-- Authoritative single-owner fencing, epoch, sequence, and snapshot version. -/
structure OwnerBinding where
  ownerEpoch      : Nat
  ownerSeq        : Nat
  snapshotVersion : Nat
  fenced          : Bool
  deriving DecidableEq, BEq, Repr

/-- An in-flight client invocation awaiting a correlated response. -/
structure PendingCall where
  callId         : Nat
  correlationKey : Nat
  deriving DecidableEq, BEq, Repr

/-- A committed durable outbox effect obligation with stable deduplication identity. -/
structure OutboxObligation where
  effectId   : Nat
  dedupKey   : Nat
  dispatched : Bool
  acked      : Bool
  deriving DecidableEq, BEq, Repr

/-- An active capability/authority grant scoped to an epoch bound. -/
structure AuthorityGrant where
  grantId       : Nat
  capabilityTag : String
  epochBound    : Nat
  deriving DecidableEq, BEq, Repr

/-- A bounded active lease with exact total and elapsed ticks (no deadline reset!). -/
structure LeaseObligation where
  leaseId      : Nat
  holderId     : Nat
  leaseEpoch   : Nat
  totalTicks   : Nat
  elapsedTicks : Nat
  deriving DecidableEq, BEq, Repr

def LeaseObligation.remainingTicks (l : LeaseObligation) : Nat :=
  l.totalTicks - l.elapsedTicks

/-- Clock and entropy policy bound across a handoff cut. -/
structure ClockEntropyPolicy where
  clockPolicyDigest                    : String
  entropyPolicyDigest                  : String
  clockEpoch                           : Nat
  requireStrictDeadlinePreservation    : Bool
  requireConditionalEntropyPreservation : Bool
  deriving DecidableEq, BEq, Repr

/-- Complete live obligation bundle carried at a reachable cut. -/
structure ObligationState where
  pendingCalls            : List PendingCall
  outboxCursor            : Nat
  outboxPending           : List OutboxObligation
  dedupIds                : List Nat
  grants                  : List AuthorityGrant
  leases                  : List LeaseObligation
  clockEntropy            : ClockEntropyPolicy
  declaredObligationKinds : List String
  deriving DecidableEq, BEq, Repr

/-- Protected instance-state container separating an opaque public commitment
    (`secretBlobDigest`) from raw private instance state (`privateState`). -/
structure PrivateStateHandle (Priv : Type) where
  secretBlobDigest : Option String
  privateState     : Priv
  deriving DecidableEq, BEq, Repr

/-- A concrete reachable cut of a running realization, binding public snapshot,
    isolated private state handle, live obligations, owner fence, cut class, and schema. -/
structure LiveCut (Pub Priv : Type) where
  publicSnapshot : Pub
  privateHandle  : PrivateStateHandle Priv
  obligations    : ObligationState
  owner          : OwnerBinding
  cutClass       : CutClass
  schemaDigest   : String
  deriving DecidableEq, BEq, Repr

/-- Secret-free public cut view: drops `privateState` completely while retaining
    only the opaque `secretBlobDigest` commitment and public cut metadata. -/
structure PublicCutView (Pub : Type) where
  publicSnapshot   : Pub
  secretBlobDigest : Option String
  obligations      : ObligationState
  owner            : OwnerBinding
  cutClass         : CutClass
  schemaDigest     : String
  deriving DecidableEq, BEq, Repr

def LiveCut.publicView {Pub Priv : Type} (k : LiveCut Pub Priv) : PublicCutView Pub where
  publicSnapshot   := k.publicSnapshot
  secretBlobDigest := k.privateHandle.secretBlobDigest
  obligations      := k.obligations
  owner            := k.owner
  cutClass         := k.cutClass
  schemaDigest     := k.schemaDigest

theorem publicView_independent_of_private_state {Pub Priv : Type}
    (k : LiveCut Pub Priv) (priv' : Priv) :
    ({ k with privateHandle := { k.privateHandle with privateState := priv' } }).publicView =
      k.publicView := rfl

/-! ============================================================================
    3. Realizations, Covered Histories, Crashes, and Directional `Replaceable`
    ============================================================================ -/

/-- Visible trace event: either an ordinary step `(i, o)` or a crash/recovery
    observation `o` (including crashes occurring during handoff). -/
inductive TraceEvent (In Obs : Type) where
  | step  (input : In) (obs : Obs)
  | crash (obs : Obs)
  deriving DecidableEq, BEq, Repr

/-- A concrete system realization whose theorem/proof identity (`binding`) is
    strictly decoupled from live instance cuts (`LiveCut Pub Priv`). -/
structure Realization (Pub Priv In Obs : Type) where
  binding : RealizationBinding
  init    : LiveCut Pub Priv → Prop
  step    : LiveCut Pub Priv → In → LiveCut Pub Priv → Obs → Prop
  crash   : LiveCut Pub Priv → LiveCut Pub Priv → Obs → Prop
  inv     : LiveCut Pub Priv → Prop

theorem theorem_identity_independent_of_private_state {Pub Priv In Obs : Type}
    (R : Realization Pub Priv In Obs) (k : LiveCut Pub Priv) (priv' : Priv) :
    let _k' : LiveCut Pub Priv :=
      { k with privateHandle := { k.privateHandle with privateState := priv' } }
    R.binding.theoremId = R.binding.theoremId ∧
    _k'.publicView = k.publicView :=
  ⟨rfl, rfl⟩

/-- Inductive finite execution of realization `R` starting from cut `k0` and ending at `k1`,
    permitting both ordinary transitions and crashes. -/
inductive RunFrom {Pub Priv In Obs : Type} (R : Realization Pub Priv In Obs) :
    LiveCut Pub Priv → List (TraceEvent In Obs) → LiveCut Pub Priv → Prop where
  | nil (k : LiveCut Pub Priv) : RunFrom R k [] k
  | step {k0 k1 k2 : LiveCut Pub Priv} {i : In} {o : Obs} {tr : List (TraceEvent In Obs)} :
      R.step k0 i k1 o → RunFrom R k1 tr k2 → RunFrom R k0 (.step i o :: tr) k2
  | crash {k0 k1 k2 : LiveCut Pub Priv} {o : Obs} {tr : List (TraceEvent In Obs)} :
      R.crash k0 k1 o → RunFrom R k1 tr k2 → RunFrom R k0 (.crash o :: tr) k2

theorem runFrom_append {Pub Priv In Obs : Type} {R : Realization Pub Priv In Obs}
    {k0 k1 k2 : LiveCut Pub Priv} {h1 h2 : List (TraceEvent In Obs)}
    (hr1 : RunFrom R k0 h1 k1) (hr2 : RunFrom R k1 h2 k2) :
    RunFrom R k0 (h1 ++ h2) k2 := by
  induction hr1 with
  | nil => exact hr2
  | step hs _ ih => exact RunFrom.step hs (ih hr2)
  | crash hc _ ih => exact RunFrom.crash hc (ih hr2)

/-- History prefix `h` is a covered reachable execution of `R` ending at cut `k`. -/
def CoveredHistory {Pub Priv In Obs : Type}
    (R : Realization Pub Priv In Obs) (h : List (TraceEvent In Obs))
    (k : LiveCut Pub Priv) : Prop :=
  ∃ k0, R.init k0 ∧ RunFrom R k0 h k

/-- Prefix-closed behavioral history contract governing legal prefix + continuation traces. -/
structure HistoryContract (In Obs : Type) where
  legalHistory : List (TraceEvent In Obs) → Prop
  prefixClosed : ∀ h1 h2, legalHistory (h1 ++ h2) → legalHistory h1

/-- Exact logical preservation of every outstanding obligation across a cut transfer
    (pending calls, outbox cursor/entries, deduplication state, authority grants,
    exact remaining lease ticks, and clock/entropy policy). -/
def ObligationsPreserved (oA oB : ObligationState) : Prop :=
  oB.pendingCalls = oA.pendingCalls ∧
  oB.outboxCursor = oA.outboxCursor ∧
  oB.outboxPending = oA.outboxPending ∧
  oB.dedupIds = oA.dedupIds ∧
  oB.grants = oA.grants ∧
  oB.leases = oA.leases ∧
  oB.clockEntropy = oA.clockEntropy

theorem obligationsPreserved_refl (o : ObligationState) : ObligationsPreserved o o :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Fenced monotonic single-owner progression across handoff. -/
def OwnerMonotone (oA oB : OwnerBinding) : Prop :=
  oB.fenced = true ∧
  (oA.ownerEpoch < oB.ownerEpoch ∨
    (oA.ownerEpoch = oB.ownerEpoch ∧ oA.ownerSeq ≤ oB.ownerSeq)) ∧
  oA.snapshotVersion ≤ oB.snapshotVersion

theorem ownerMonotone_refl (o : OwnerBinding) (hf : o.fenced = true) :
    OwnerMonotone o o :=
  ⟨hf, Or.inr ⟨rfl, Nat.le_refl _⟩, Nat.le_refl _⟩

theorem ownerMonotone_trans {o1 o2 o3 : OwnerBinding}
    (h12 : OwnerMonotone o1 o2) (h23 : OwnerMonotone o2 o3) :
    OwnerMonotone o1 o3 := by
  refine ⟨h23.1, ?_, Nat.le_trans h12.2.2 h23.2.2⟩
  rcases h12.2.1 with hlt12 | ⟨heq12, hle12⟩
  · rcases h23.2.1 with hlt23 | ⟨heq23, _⟩
    · exact Or.inl (Nat.lt_trans hlt12 hlt23)
    · exact Or.inl (heq23 ▸ hlt12)
  · rcases h23.2.1 with hlt23 | ⟨heq23, hle23⟩
    · exact Or.inl (heq12 ▸ hlt23)
    · exact Or.inr ⟨heq12.trans heq23, Nat.le_trans hle12 hle23⟩

/-- Directional handoff boundary from source realization `A` to target realization `B`. -/
structure HandoffBoundary (PubA PrivA PubB PrivB In Obs : Type) where
  cutClass            : CutClass
  transferMode        : TransferMode
  requireNoSecretBias : Bool := false
  requireCondDistLaw  : Bool := false
  eligible            : LiveCut PubA PrivA → Prop
  transfer            : LiveCut PubA PrivA → LiveCut PubB PrivB → Prop
  preCommitCrash      : LiveCut PubA PrivA → LiveCut PubA PrivA → Obs → Prop
  obsProject          : TraceEvent In Obs → TraceEvent In Obs
  obligationPreserved : LiveCut PubA PrivA → LiveCut PubB PrivB → Prop
  ownerMonotone       : OwnerBinding → OwnerBinding → Prop

/-- Core directional live-replacement judgment `Replaceable(A, B, boundary)`.
    Captures Design Contract E:
    - Rejects unsupported `(cutClass, transferMode)` combinations (e.g. `distributed`).
    - Rejects empty/unknown schemas (fail-closed).
    - Enforces `ObligationsPreserved` and `OwnerMonotone` directly (preventing vacuous
      boundary predicates), requires `preCommitCrash` to cover `A.crash`, requires
      observation-faithful `obsProject`, and enforces secret/conditional-distribution
      policy requirements on `probabilisticSecret` cuts.
    - Requires a non-vacuous reachable eligible cut.
    - For every covered history prefix `h` ending at reachable eligible cut `kA` of `A`:
      1. `transfer(kA)` produces a valid `kB` of `B` preserving obligations and fenced ownership,
         and every transferred `kB` preserves obligations and monotonic ownership.
      2. Every continuation of `B` from `kB` (including post-handoff crashes) projects to a
         legal continuation of `h` under `contract`.
      3. Every crash during handoff prior to ownership commit recovers legally under `contract`. -/
structure Replaceable {PubA PrivA PubB PrivB In Obs : Type}
    (contract : HistoryContract In Obs)
    (A : Realization PubA PrivA In Obs)
    (B : Realization PubB PrivB In Obs)
    (boundary : HandoffBoundary PubA PrivA PubB PrivB In Obs) : Prop where
  modeSupported :
    (cutClassSupport boundary.cutClass boundary.transferMode).isSupported = true
  schemaNonEmpty :
    A.binding.schemaDigest ≠ "" ∧ B.binding.schemaDigest ≠ ""
  obligationPreservedSound :
    ∀ kA kB, boundary.obligationPreserved kA kB →
      ObligationsPreserved kA.obligations kB.obligations
  ownerMonotoneSound :
    ∀ oA oB, boundary.ownerMonotone oA oB → OwnerMonotone oA oB
  preCommitCrashCovers :
    ∀ k1 k2 obs, A.crash k1 k2 obs → boundary.preCommitCrash k1 k2 obs
  obsProjectFaithful :
    ∀ e, boundary.obsProject e = e
  probabilisticPolicyEnforced :
    boundary.cutClass = .probabilisticSecret →
      boundary.requireNoSecretBias = true ∧ boundary.requireCondDistLaw = true
  noSecretBiasSound :
    boundary.requireNoSecretBias = true →
      ∀ h1 h2 (k1 k2 : LiveCut PubA PrivA),
        CoveredHistory A h1 k1 → CoveredHistory A h2 k2 →
        k1.publicView = k2.publicView →
        (boundary.eligible k1 ↔ boundary.eligible k2)
  nonVacuousCut :
    ∃ h kA, CoveredHistory A h kA ∧ boundary.eligible kA
  transferSound :
    ∀ h kA, CoveredHistory A h kA → boundary.eligible kA →
      ∃ kB, boundary.transfer kA kB ∧
            B.inv kB ∧
            boundary.obligationPreserved kA kB ∧
            ObligationsPreserved kA.obligations kB.obligations ∧
            boundary.ownerMonotone kA.owner kB.owner ∧
            OwnerMonotone kA.owner kB.owner
  transferPreserves :
    ∀ h kA kB, CoveredHistory A h kA → boundary.eligible kA → boundary.transfer kA kB →
      boundary.obligationPreserved kA kB ∧
      ObligationsPreserved kA.obligations kB.obligations ∧
      boundary.ownerMonotone kA.owner kB.owner ∧
      OwnerMonotone kA.owner kB.owner
  continuationSound :
    ∀ h kA kB tr kB',
      CoveredHistory A h kA →
      boundary.eligible kA →
      boundary.transfer kA kB →
      RunFrom B kB tr kB' →
      contract.legalHistory (h ++ tr.map boundary.obsProject)
  handoffCrashSound :
    ∀ h kA kRec obs tr kA',
      CoveredHistory A h kA →
      boundary.eligible kA →
      boundary.preCommitCrash kA kRec obs →
      RunFrom A kRec tr kA' →
      contract.legalHistory (h ++ (.crash obs :: tr).map boundary.obsProject)

theorem replaceable_refuses_distributed {PubA PrivA PubB PrivB In Obs : Type}
    (contract : HistoryContract In Obs)
    (A : Realization PubA PrivA In Obs)
    (B : Realization PubB PrivB In Obs)
    (boundary : HandoffBoundary PubA PrivA PubB PrivB In Obs)
    (hdist : boundary.cutClass = .distributed) :
    ¬ Replaceable contract A B boundary := by
  intro hrep
  have hsup := hrep.modeSupported
  rw [hdist, distributed_always_unsupported] at hsup
  cases hsup

/-! ============================================================================
    4. Cut-Class Factorization Interface (Linear `N + N` Reuse for AU-H2 & AU-H3)
    ============================================================================ -/

/-- Reusable logical cut class `C` (Design Contract E):
    fixes the shared sufficient history summary type, cut classification,
    behavioral epoch, legal summary invariant, and abstract continuation law. -/
structure LogicalCutClass (Summary In Obs : Type) where
  classId         : String
  cutClass        : CutClass
  behavioralEpoch : Nat
  summaryValid    : Summary → ObligationState → Prop
  logicalCont     : List (TraceEvent In Obs) → Summary → ObligationState →
                      List (TraceEvent In Obs) → Prop

/-- Explicit switch/transfer policy bound into the handoff theorem.
    `publicSwitchGuard` takes only public summary and obligation state (never private state). -/
structure SwitchPolicy (Summary In Obs : Type) where
  policyId            : String
  transferMode        : TransferMode
  publicSwitchGuard   : Summary → ObligationState → Bool
  requireNoSecretBias : Bool
  requireCondDistLaw  : Bool
  maxDrainSteps       : Nat

/-- Per-source realization witness (`ExportSound A C`): at most `N` proofs for `N`
    realizations in class `C`, independent of destination realization `B`. -/
structure ExportSound {PubA PrivA Summary In Obs : Type}
    (A : Realization PubA PrivA In Obs)
    (C : LogicalCutClass Summary In Obs)
    (exportRel : LiveCut PubA PrivA → Summary → Prop) : Prop where
  schemaValid : A.binding.schemaDigest ≠ ""
  invReachable : ∀ h kA, CoveredHistory A h kA → A.inv kA
  exportTotal : ∀ h kA, CoveredHistory A h kA → A.inv kA →
    kA.cutClass = C.cutClass →
    ∃ sym, exportRel kA sym

/-- Per-destination realization witness (`ImportSound C B`): at most `N` proofs for `N`
    realizations in class `C`, independent of source realization `A`. -/
structure ImportSound {PubB PrivB Summary In Obs : Type}
    (C : LogicalCutClass Summary In Obs)
    (B : Realization PubB PrivB In Obs)
    (importRel : Summary → ObligationState → OwnerBinding → LiveCut PubB PrivB → Prop) : Prop where
  schemaValid : B.binding.schemaDigest ≠ ""
  importTotal : ∀ sym obls owner,
    C.summaryValid sym obls →
    owner.fenced = true →
    ∃ kB, importRel sym obls owner kB ∧
          B.inv kB ∧
          kB.obligations = obls ∧
          OwnerMonotone owner kB.owner
  importPreservesCont : ∀ h sym obls owner kB tr kB',
    C.summaryValid sym obls →
    owner.fenced = true →
    importRel sym obls owner kB →
    RunFrom B kB tr kB' →
    C.logicalCont h sym obls tr

/-- Pair-specific compatibility check (`Compatible A C B policy`): checks transfer mode
    support, export-to-import domain containment, owner-epoch advancement, and class policy
    requirements without re-proving per-pair refinement. -/
structure Compatible {PubA PrivA PubB PrivB Summary In Obs : Type}
    (A : Realization PubA PrivA In Obs)
    (C : LogicalCutClass Summary In Obs)
    (B : Realization PubB PrivB In Obs)
    (policy : SwitchPolicy Summary In Obs)
    (exportRel : LiveCut PubA PrivA → Summary → Prop)
    (importRel : Summary → ObligationState → OwnerBinding → LiveCut PubB PrivB → Prop) : Prop where
  modeSupported : (cutClassSupport C.cutClass policy.transferMode).isSupported = true
  exportInImportDomain : ∀ kA sym,
    exportRel kA sym → C.summaryValid sym kA.obligations
  ownerBumpValid : ∀ owner, ∃ owner', owner'.fenced = true ∧ OwnerMonotone owner owner'
  policyMatchesClass :
    (C.cutClass = .probabilisticSecret →
      policy.requireNoSecretBias = true ∧ policy.requireCondDistLaw = true)

/-- Live-cut coverage check (`Covered k C`): verifies that live cut `k` belongs to class `C`,
    carries a non-empty schema, and every exported summary of `k` passes the public switch guard.
    Export existence and summary validity are discharged by `ExportSound.exportTotal` and
    `Compatible.exportInImportDomain` during factorization composition. -/
def Covered {PubA PrivA Summary In Obs : Type}
    (k : LiveCut PubA PrivA)
    (C : LogicalCutClass Summary In Obs)
    (exportRel : LiveCut PubA PrivA → Summary → Prop)
    (policy : SwitchPolicy Summary In Obs) : Prop :=
  k.cutClass = C.cutClass ∧
  k.schemaDigest ≠ "" ∧
  (∀ sym, exportRel k sym → policy.publicSwitchGuard sym k.obligations = true)

/-- Mixed-history laws interface (`MixedHistoryLaws contract A C B policy`) discharged by
    AU-H3 for temporal, paired-run secrecy, and conditional-distribution handoffs. -/
structure MixedHistoryLaws {PubA PrivA PubB PrivB Summary In Obs : Type}
    (contract : HistoryContract In Obs)
    (A : Realization PubA PrivA In Obs)
    (C : LogicalCutClass Summary In Obs)
    (B : Realization PubB PrivB In Obs)
    (policy : SwitchPolicy Summary In Obs)
    (exportRel : LiveCut PubA PrivA → Summary → Prop)
    (preCommitCrash : LiveCut PubA PrivA → LiveCut PubA PrivA → Obs → Prop)
    (obsProject : TraceEvent In Obs → TraceEvent In Obs) : Prop where
  preCommitCrashCovers : ∀ k1 k2 obs, A.crash k1 k2 obs → preCommitCrash k1 k2 obs
  obsProjectFaithful : ∀ e, obsProject e = e
  continuationLegal : ∀ h kA sym tr,
    CoveredHistory A h kA →
    exportRel kA sym →
    policy.publicSwitchGuard sym kA.obligations = true →
    C.logicalCont h sym kA.obligations tr →
    contract.legalHistory (h ++ tr.map obsProject)
  preCommitCrashLegal : ∀ h kA kRec obs tr kA',
    CoveredHistory A h kA →
    Covered kA C exportRel policy →
    preCommitCrash kA kRec obs →
    RunFrom A kRec tr kA' →
    contract.legalHistory (h ++ (.crash obs :: tr).map obsProject)
  publicSwitchInvariance : ∀ (k1 k2 : LiveCut PubA PrivA) sym1 sym2,
    k1.publicView = k2.publicView →
    exportRel k1 sym1 → exportRel k2 sym2 →
    policy.publicSwitchGuard sym1 k1.obligations = policy.publicSwitchGuard sym2 k2.obligations

/-- Composed cut-class transfer relation factoring `A → B` through logical cut class `C`. -/
def factoredTransfer {PubA PrivA PubB PrivB Summary In Obs : Type}
    (policy : SwitchPolicy Summary In Obs)
    (exportRel : LiveCut PubA PrivA → Summary → Prop)
    (importRel : Summary → ObligationState → OwnerBinding → LiveCut PubB PrivB → Prop)
    (kA : LiveCut PubA PrivA) (kB : LiveCut PubB PrivB) : Prop :=
  ∃ sym owner',
    exportRel kA sym ∧
    policy.publicSwitchGuard sym kA.obligations = true ∧
    owner'.fenced = true ∧
    OwnerMonotone kA.owner owner' ∧
    importRel sym kA.obligations owner' kB ∧
    kB.obligations = kA.obligations ∧
    OwnerMonotone owner' kB.owner

/-- Boundary assembled from the five cut-class factorization components. -/
def factoredBoundary {PubA PrivA PubB PrivB Summary In Obs : Type}
    (C : LogicalCutClass Summary In Obs)
    (policy : SwitchPolicy Summary In Obs)
    (exportRel : LiveCut PubA PrivA → Summary → Prop)
    (importRel : Summary → ObligationState → OwnerBinding → LiveCut PubB PrivB → Prop)
    (preCommitCrash : LiveCut PubA PrivA → LiveCut PubA PrivA → Obs → Prop)
    (obsProject : TraceEvent In Obs → TraceEvent In Obs) :
    HandoffBoundary PubA PrivA PubB PrivB In Obs where
  cutClass            := C.cutClass
  transferMode        := policy.transferMode
  requireNoSecretBias := policy.requireNoSecretBias
  requireCondDistLaw  := policy.requireCondDistLaw
  eligible            := fun kA => Covered kA C exportRel policy
  transfer            := factoredTransfer policy exportRel importRel
  preCommitCrash      := preCommitCrash
  obsProject          := obsProject
  obligationPreserved := fun kA kB => ObligationsPreserved kA.obligations kB.obligations
  ownerMonotone       := OwnerMonotone

/-- Soundness of the cut-class factorization interface:
    `ExportSound(A, C) ∧ ImportSound(C, B) ∧ Compatible(A, C, B, policy)
     ∧ NonVacuousCovered ∧ MixedHistoryLaws(A, C, B, policy)
     ⇒ Replaceable(A, B, factoredBoundary ...)`.
    Directly enables AU-H2's linear `N + N` composition theorem and AU-H3's mixed-history proofs. -/
theorem factorization_implies_replaceable {PubA PrivA PubB PrivB Summary In Obs : Type}
    (contract : HistoryContract In Obs)
    (A : Realization PubA PrivA In Obs)
    (C : LogicalCutClass Summary In Obs)
    (B : Realization PubB PrivB In Obs)
    (policy : SwitchPolicy Summary In Obs)
    (exportRel : LiveCut PubA PrivA → Summary → Prop)
    (importRel : Summary → ObligationState → OwnerBinding → LiveCut PubB PrivB → Prop)
    (preCommitCrash : LiveCut PubA PrivA → LiveCut PubA PrivA → Obs → Prop)
    (obsProject : TraceEvent In Obs → TraceEvent In Obs)
    (hExp : ExportSound A C exportRel)
    (hImp : ImportSound C B importRel)
    (hComp : Compatible A C B policy exportRel importRel)
    (hNonVac : ∃ h kA, CoveredHistory A h kA ∧ Covered kA C exportRel policy)
    (hMixed : MixedHistoryLaws contract A C B policy exportRel preCommitCrash obsProject) :
    Replaceable contract A B
      (factoredBoundary C policy exportRel importRel preCommitCrash obsProject) := by
  refine
    { modeSupported := hComp.modeSupported
      schemaNonEmpty := ⟨hExp.schemaValid, hImp.schemaValid⟩
      obligationPreservedSound := fun _ _ h => h
      ownerMonotoneSound := fun _ _ h => h
      preCommitCrashCovers := hMixed.preCommitCrashCovers
      obsProjectFaithful := hMixed.obsProjectFaithful
      probabilisticPolicyEnforced := hComp.policyMatchesClass
      noSecretBiasSound := ?_
      nonVacuousCut := hNonVac
      transferSound := ?_
      transferPreserves := ?_
      continuationSound := ?_
      handoffCrashSound := ?_ }
  · intro _ h1 h2 k1 k2 hHist1 hHist2 hPub
    have hClsEq : k1.cutClass = k2.cutClass := congrArg PublicCutView.cutClass hPub
    have hSchEq : k1.schemaDigest = k2.schemaDigest := congrArg PublicCutView.schemaDigest hPub
    constructor
    · intro ⟨hCls1, hSch1, hGuard1⟩
      refine ⟨hClsEq.symm.trans hCls1, hSchEq ▸ hSch1, fun sym2 hER2 => ?_⟩
      obtain ⟨sym1, hER1⟩ := hExp.exportTotal h1 k1 hHist1 (hExp.invReachable h1 k1 hHist1) hCls1
      rw [← hMixed.publicSwitchInvariance k1 k2 sym1 sym2 hPub hER1 hER2]
      exact hGuard1 sym1 hER1
    · intro ⟨hCls2, hSch2, hGuard2⟩
      refine ⟨hClsEq.trans hCls2, hSchEq.symm ▸ hSch2, fun sym1 hER1 => ?_⟩
      obtain ⟨sym2, hER2⟩ := hExp.exportTotal h2 k2 hHist2 (hExp.invReachable h2 k2 hHist2) hCls2
      rw [hMixed.publicSwitchInvariance k1 k2 sym1 sym2 hPub hER1 hER2]
      exact hGuard2 sym2 hER2
  · intro h kA hHist ⟨hCls, _, hGuardAll⟩
    obtain ⟨sym, hER⟩ := hExp.exportTotal h kA hHist (hExp.invReachable h kA hHist) hCls
    have hValid : C.summaryValid sym kA.obligations := hComp.exportInImportDomain kA sym hER
    have hGuard : policy.publicSwitchGuard sym kA.obligations = true := hGuardAll sym hER
    obtain ⟨owner', hfenced', hMono1⟩ := hComp.ownerBumpValid kA.owner
    obtain ⟨kB, hIR, hInvB, hOblEq, hMono2⟩ :=
      hImp.importTotal sym kA.obligations owner' hValid hfenced'
    have hOblPres : ObligationsPreserved kA.obligations kB.obligations := by
      simpa [hOblEq] using obligationsPreserved_refl kA.obligations
    have hMono : OwnerMonotone kA.owner kB.owner := ownerMonotone_trans hMono1 hMono2
    refine ⟨kB, ⟨sym, owner', hER, hGuard, hfenced', hMono1, hIR, hOblEq, hMono2⟩,
            hInvB, hOblPres, hOblPres, hMono, hMono⟩
  · intro _ kA kB _ _ hTrans
    obtain ⟨_, owner', _, _, _, hMono1, _, hOblEq, hMono2⟩ := hTrans
    have hOblPres : ObligationsPreserved kA.obligations kB.obligations := by
      simpa [hOblEq] using obligationsPreserved_refl kA.obligations
    have hMono : OwnerMonotone kA.owner kB.owner := ownerMonotone_trans hMono1 hMono2
    exact ⟨hOblPres, hOblPres, hMono, hMono⟩
  · intro h kA kB tr kB' hHist _ hTrans hRun
    obtain ⟨sym, owner', hER, hGuard, hfenced', _, hIR, _, _⟩ := hTrans
    have hValid : C.summaryValid sym kA.obligations := hComp.exportInImportDomain kA sym hER
    have hLog := hImp.importPreservesCont h sym kA.obligations owner' kB tr kB' hValid hfenced' hIR hRun
    exact hMixed.continuationLegal h kA sym tr hHist hER hGuard hLog
  · intro h kA kRec obs tr kA' hHist hCov hCrash hRun
    exact hMixed.preCommitCrashLegal h kA kRec obs tr kA' hHist hCov hCrash hRun

/-! ============================================================================
    5. Concrete Theorem (a): Reflexivity under Trivial Identity Transfer
    ============================================================================ -/

/-- Trivial identity handoff boundary on a single realization `A`. -/
def trivialBoundary {Pub Priv In Obs : Type}
    (A : Realization Pub Priv In Obs)
    (cls : CutClass) (mode : TransferMode) :
    HandoffBoundary Pub Priv Pub Priv In Obs where
  cutClass            := cls
  transferMode        := mode
  requireNoSecretBias := cls == .probabilisticSecret
  requireCondDistLaw  := cls == .probabilisticSecret
  eligible            := fun k => k.owner.fenced = true
  transfer            := fun k1 k2 => k2 = k1
  preCommitCrash      := A.crash
  obsProject          := id
  obligationPreserved := fun k1 k2 => ObligationsPreserved k1.obligations k2.obligations
  ownerMonotone       := OwnerMonotone

/-- Theorem (a): Reflexivity — every sound realization `A` with a supported `(cls, mode)`,
    non-empty schema, reachable invariant, and an inhabited fenced cut is `Replaceable`
    by itself under trivial identity transfer. -/
theorem replaceable_refl {Pub Priv In Obs : Type}
    (contract : HistoryContract In Obs)
    (A : Realization Pub Priv In Obs)
    (cls : CutClass) (mode : TransferMode)
    (hSup : (cutClassSupport cls mode).isSupported = true)
    (hSchema : A.binding.schemaDigest ≠ "")
    (hInv : ∀ h k, CoveredHistory A h k → A.inv k)
    (hLegal : ∀ h k, CoveredHistory A h k → contract.legalHistory h)
    (hInhab : ∃ h0 k0, CoveredHistory A h0 k0 ∧ k0.owner.fenced = true) :
    Replaceable contract A A (trivialBoundary A cls mode) := by
  refine
    { modeSupported := hSup
      schemaNonEmpty := ⟨hSchema, hSchema⟩
      obligationPreservedSound := fun _ _ h => h
      ownerMonotoneSound := fun _ _ h => h
      preCommitCrashCovers := fun _ _ _ h => h
      obsProjectFaithful := fun _ => rfl
      probabilisticPolicyEnforced := fun h => by
        dsimp [trivialBoundary] at h ⊢
        rw [h]
        exact ⟨rfl, rfl⟩
      noSecretBiasSound := fun _ _ _ k1 k2 _ _ hPub => by
        have hOwn : k1.owner = k2.owner := congrArg PublicCutView.owner hPub
        simp [trivialBoundary, hOwn]
      nonVacuousCut := hInhab
      transferSound := ?_
      transferPreserves := ?_
      continuationSound := ?_
      handoffCrashSound := ?_ }
  · intro h kA hCov hfenced
    exact ⟨kA, rfl, hInv h kA hCov, obligationsPreserved_refl kA.obligations,
           obligationsPreserved_refl kA.obligations, ownerMonotone_refl kA.owner hfenced,
           ownerMonotone_refl kA.owner hfenced⟩
  · intro _ kA kB _ hfenced hEq
    dsimp [trivialBoundary] at hEq ⊢
    rw [hEq]
    exact ⟨obligationsPreserved_refl kA.obligations, obligationsPreserved_refl kA.obligations,
           ownerMonotone_refl kA.owner hfenced, ownerMonotone_refl kA.owner hfenced⟩
  · intro h kA kB tr kB' hCov _ hEq hRun
    subst hEq
    obtain ⟨k0, hInit, hRun0⟩ := hCov
    have hFull : CoveredHistory A (h ++ tr) kB' := ⟨k0, hInit, runFrom_append hRun0 hRun⟩
    simpa [trivialBoundary] using hLegal (h ++ tr) kB' hFull
  · intro h kA kRec obs tr kA' hCov _ hCrash hRun
    obtain ⟨k0, hInit, hRun0⟩ := hCov
    have hFull : CoveredHistory A (h ++ (.crash obs :: tr)) kA' :=
      ⟨k0, hInit, runFrom_append hRun0 (RunFrom.crash hCrash hRun)⟩
    simpa [trivialBoundary] using hLegal (h ++ (.crash obs :: tr)) kA' hFull

/-! ============================================================================
    6. Concrete Theorem (b): Directional Non-Symmetry Witness
    ============================================================================ -/

/-- History contract requiring mode-consistency: every observation in a trace
    must equal the first observation (once mode `1` has been observed, a continuation
    emitting mode `0` is illegal). -/
def obsOfEvent (e : TraceEvent Unit Nat) : Nat :=
  match e with
  | .step _ o => o
  | .crash o => o

def allSameObs : List (TraceEvent Unit Nat) → Prop
  | [] => True
  | e :: rest => ∀ e', e' ∈ rest → obsOfEvent e' = obsOfEvent e

theorem allSameObs_prefix {h1 h2 : List (TraceEvent Unit Nat)}
    (h : allSameObs (h1 ++ h2)) : allSameObs h1 := by
  cases h1 with
  | nil => trivial
  | cons e rest =>
    intro e' hmem
    exact h e' (List.mem_append_left h2 hmem)

def modeConsistentContract : HistoryContract Unit Nat where
  legalHistory := allSameObs
  prefixClosed := fun _ _ h => allSameObs_prefix h

def emptyObligations : ObligationState where
  pendingCalls            := []
  outboxCursor            := 0
  outboxPending           := []
  dedupIds                := []
  grants                  := []
  leases                  := []
  clockEntropy            :=
    { clockPolicyDigest := "clk_v1"
      entropyPolicyDigest := "ent_v1"
      clockEpoch := 1
      requireStrictDeadlinePreservation := true
      requireConditionalEntropyPreservation := false }
  declaredObligationKinds := []

/-- Narrow realization `A`: supports only mode `0` (`publicSnapshot = 0`). -/
def narrowModeRealization : Realization Nat Unit Unit Nat where
  binding :=
    { realizationDigest := "real_narrow_v1"
      admissionRootDigest := "root_narrow_v1"
      schemaDigest := "schema_mode_narrow_v1"
      theoremId := "thm_mode_narrow_v1" }
  init := fun k => k.publicSnapshot = 0 ∧ k.owner.fenced = true
  step := fun k1 _ k2 o => k1.publicSnapshot = 0 ∧ k2 = k1 ∧ o = 0
  crash := fun k1 k2 o => k1.publicSnapshot = 0 ∧ k2 = k1 ∧ o = 0
  inv := fun k => k.publicSnapshot = 0 ∧ k.owner.fenced = true

/-- Wide realization `B`: supports both mode `0` and mode `1` (`publicSnapshot ≤ 1`). -/
def wideModeRealization : Realization Nat Unit Unit Nat where
  binding :=
    { realizationDigest := "real_wide_v2"
      admissionRootDigest := "root_wide_v2"
      schemaDigest := "schema_mode_wide_v2"
      theoremId := "thm_mode_wide_v2" }
  init := fun k => k.publicSnapshot ≤ 1 ∧ k.owner.fenced = true
  step := fun k1 _ k2 o => k1.publicSnapshot ≤ 1 ∧ k2 = k1 ∧ o = k1.publicSnapshot
  crash := fun k1 k2 o => k1.publicSnapshot ≤ 1 ∧ k2 = k1 ∧ o = k1.publicSnapshot
  inv := fun k => k.publicSnapshot ≤ 1 ∧ k.owner.fenced = true

def modeCut (m : Nat) : LiveCut Nat Unit where
  publicSnapshot := m
  privateHandle  := { secretBlobDigest := none, privateState := () }
  obligations    := emptyObligations
  owner          := { ownerEpoch := 1, ownerSeq := 0, snapshotVersion := 1, fenced := true }
  cutClass       := .checkpoint
  schemaDigest   := "schema_mode_wide_v2"

theorem narrow_run_all_zero {k0 k1 : LiveCut Nat Unit} {tr : List (TraceEvent Unit Nat)}
    (h0 : k0.publicSnapshot = 0) (hr : RunFrom narrowModeRealization k0 tr k1) :
    k1.publicSnapshot = 0 ∧ ∀ e, e ∈ tr → obsOfEvent e = 0 := by
  induction hr with
  | nil => exact ⟨h0, fun _ hm => by cases hm⟩
  | step hs _ ih =>
    rcases hs with ⟨_, rfl, rfl⟩
    obtain ⟨hk1, hall⟩ := ih h0
    refine ⟨hk1, fun e hm => ?_⟩
    cases hm with
    | head => rfl
    | tail _ hm' => exact hall e hm'
  | crash hc _ ih =>
    rcases hc with ⟨_, rfl, rfl⟩
    obtain ⟨hk1, hall⟩ := ih h0
    refine ⟨hk1, fun e hm => ?_⟩
    cases hm with
    | head => rfl
    | tail _ hm' => exact hall e hm'

theorem wide_run_preserves_mode {k0 k1 : LiveCut Nat Unit} {tr : List (TraceEvent Unit Nat)}
    (hr : RunFrom wideModeRealization k0 tr k1) :
    k1.publicSnapshot = k0.publicSnapshot ∧
    ∀ e, e ∈ tr → obsOfEvent e = k0.publicSnapshot := by
  induction hr with
  | nil => exact ⟨rfl, fun _ hm => by cases hm⟩
  | step hs _ ih =>
    rcases hs with ⟨_, rfl, rfl⟩
    obtain ⟨hk1, hall⟩ := ih
    refine ⟨hk1, fun e hm => ?_⟩
    cases hm with
    | head => rfl
    | tail _ hm' => exact hall e hm'
  | crash hc _ ih =>
    rcases hc with ⟨_, rfl, rfl⟩
    obtain ⟨hk1, hall⟩ := ih
    refine ⟨hk1, fun e hm => ?_⟩
    cases hm with
    | head => rfl
    | tail _ hm' => exact hall e hm'

def narrowToWideBoundary : HandoffBoundary Nat Unit Nat Unit Unit Nat where
  cutClass            := .checkpoint
  transferMode        := .canonical
  eligible            := fun k => k.publicSnapshot = 0 ∧ k.owner.fenced = true
  transfer            := fun kA kB => kB = kA
  preCommitCrash      := narrowModeRealization.crash
  obsProject          := id
  obligationPreserved := fun kA kB => ObligationsPreserved kA.obligations kB.obligations
  ownerMonotone       := OwnerMonotone

theorem narrow_to_wide_replaceable :
    Replaceable modeConsistentContract narrowModeRealization wideModeRealization
      narrowToWideBoundary := by
  refine
    { modeSupported := rfl
      schemaNonEmpty := ⟨by decide, by decide⟩
      obligationPreservedSound := fun _ _ h => h
      ownerMonotoneSound := fun _ _ h => h
      preCommitCrashCovers := fun _ _ _ h => h
      obsProjectFaithful := fun _ => rfl
      probabilisticPolicyEnforced := fun h => by cases h
      noSecretBiasSound := fun h => by cases h
      nonVacuousCut := ⟨[], modeCut 0, ⟨modeCut 0, ⟨rfl, rfl⟩, RunFrom.nil _⟩, ⟨rfl, rfl⟩⟩
      transferSound := ?_
      transferPreserves := ?_
      continuationSound := ?_
      handoffCrashSound := ?_ }
  · intro _ kA _ ⟨h0, hf⟩
    exact ⟨kA, rfl, ⟨by omega, hf⟩, obligationsPreserved_refl kA.obligations,
           obligationsPreserved_refl kA.obligations, ownerMonotone_refl kA.owner hf,
           ownerMonotone_refl kA.owner hf⟩
  · intro _ kA kB _ ⟨_, hf⟩ hEq
    dsimp [narrowToWideBoundary] at hEq ⊢
    rw [hEq]
    exact ⟨obligationsPreserved_refl kA.obligations, obligationsPreserved_refl kA.obligations,
           ownerMonotone_refl kA.owner hf, ownerMonotone_refl kA.owner hf⟩
  · intro h kA kB tr kB' ⟨k0, ⟨h0, _⟩, hRunA⟩ _ hEq hRunB
    subst hEq
    have ⟨hkA0, hAllA⟩ := narrow_run_all_zero h0 hRunA
    have ⟨_, hAllB⟩ := wide_run_preserves_mode hRunB
    have hAllZero : ∀ e, e ∈ h ++ tr → obsOfEvent e = 0 := by
      intro e hm
      rcases List.mem_append.mp hm with hmA | hmB
      · exact hAllA e hmA
      · rw [hAllB e hmB, hkA0]
    have hMap : tr.map id = tr := List.map_id tr
    rw [show narrowToWideBoundary.obsProject = id from rfl, hMap]
    cases hFull : h ++ tr with
    | nil => trivial
    | cons e0 rest =>
      intro e' hm'
      have he0 : obsOfEvent e0 = 0 := hAllZero e0 (hFull ▸ List.Mem.head rest)
      have he' : obsOfEvent e' = 0 := hAllZero e' (hFull ▸ List.Mem.tail e0 hm')
      rw [he0, he']
  · intro h kA kRec obs tr kA' ⟨k0, ⟨h0, _⟩, hRunA⟩ _ hCrash hRunRec
    have hFullRun := runFrom_append hRunA (RunFrom.crash hCrash hRunRec)
    have ⟨_, hAllZero⟩ := narrow_run_all_zero h0 hFullRun
    have hMap : (.crash obs :: tr).map id = .crash obs :: tr := List.map_id _
    rw [show narrowToWideBoundary.obsProject = id from rfl, hMap]
    cases hFull : h ++ (.crash obs :: tr) with
    | nil => trivial
    | cons e0 rest =>
      intro e' hm'
      have he0 : obsOfEvent e0 = 0 := hAllZero e0 (hFull ▸ List.Mem.head rest)
      have he' : obsOfEvent e' = 0 := hAllZero e' (hFull ▸ List.Mem.tail e0 hm')
      rw [he0, he']

/-- Theorem (b): Directional Non-Symmetry — `Replaceable(A, B)` holds for `narrow → wide`,
    yet NO reverse boundary `bBA` covering `B`'s reachable mode-1 cut can satisfy
    `Replaceable(B, A, bBA)` (observation faithfulness is enforced directly by `Replaceable`). -/
theorem replaceable_not_symmetric :
    Replaceable modeConsistentContract narrowModeRealization wideModeRealization
      narrowToWideBoundary ∧
    (∀ bBA : HandoffBoundary Nat Unit Nat Unit Unit Nat,
      bBA.eligible (modeCut 1) →
      ¬ Replaceable modeConsistentContract wideModeRealization narrowModeRealization bBA) := by
  refine ⟨narrow_to_wide_replaceable, ?_⟩
  intro bBA hElig hRep
  have hStep1 : wideModeRealization.step (modeCut 1) () (modeCut 1) 1 :=
    ⟨by decide, rfl, rfl⟩
  have hCov1 : CoveredHistory wideModeRealization [.step () 1] (modeCut 1) :=
    ⟨modeCut 1, ⟨by decide, rfl⟩, RunFrom.step hStep1 (RunFrom.nil _)⟩
  obtain ⟨kA, hTrans, hInvA, _, _, _, _⟩ := hRep.transferSound [.step () 1] (modeCut 1) hCov1 hElig
  have hStepA : narrowModeRealization.step kA () kA 0 := ⟨hInvA.1, rfl, rfl⟩
  have hRunA : RunFrom narrowModeRealization kA [.step () 0] kA :=
    RunFrom.step hStepA (RunFrom.nil _)
  have hLeg := hRep.continuationSound [.step () 1] (modeCut 1) kA [.step () 0] kA
    hCov1 hElig hTrans hRunA
  have hProj0 : bBA.obsProject (.step () 0) = .step () 0 := hRep.obsProjectFaithful (.step () 0)
  simp only [List.map, hProj0] at hLeg
  have hEq : obsOfEvent (.step () 0) = obsOfEvent (.step () 1) :=
    hLeg (.step () 0) (List.Mem.head [])
  cases hEq

/-! ============================================================================
    7. Bounded Executable Cut Eligibility & Theorem (c): Equal-Snapshot Divergence
    ============================================================================ -/

/-- Explicit fail-closed refusal reasons emitted by `decideCutEligibility`. -/
inductive HandoffRefusalReason where
  | unsupportedCutClass (reason : String)
  | unknownOrEmptySchema
  | unfencedOwner
  | epochRegression
  | missingRequiredObligation (kind : String)
  | missingSecretCommitment
  | missingLeaseDeadline
  | expiredLeaseOrDeadline
  | pendingObligationsExceedDrain
  deriving DecidableEq, BEq, Repr

/-- Replayable three-way handoff decision matching Tier 1 `HandoffDecision`. -/
inductive HandoffDecision where
  | eligible
  | drainRequired (maxSteps : Nat)
  | refused (reason : HandoffRefusalReason)
  deriving DecidableEq, BEq, Repr

/-- Bounded cut-validation policy: closed schema registry, required obligation tags,
    epoch floor, drain budget, and minimum remaining lease ticks. -/
structure CutPolicyBounds where
  knownSchemas           : List String
  requiredObligations    : List String
  minOwnerEpoch          : Nat
  allowPendingDrain      : Bool
  maxDrainSteps          : Nat
  minRemainingLeaseTicks : Nat
  deriving DecidableEq, BEq, Repr

def findMissingObligation (required present : List String) : Option String :=
  required.find? (fun req => !(present.contains req))

def countUnackedOutbox (entries : List OutboxObligation) : Nat :=
  entries.foldl (fun acc e => if e.acked then acc else acc + 1) 0

def hasExpiredOrLowLease (leases : List LeaseObligation) (minRem : Nat) : Bool :=
  leases.any (fun l => decide (l.remainingTicks = 0 ∨ l.remainingTicks < minRem))

/-- Bounded, pure, secret-free cut decision procedure operating strictly on `PublicCutView`.
    Fail-closed on unsupported classes, unknown/empty schemas, unfenced owners,
    omitted required obligations, expired leases, or excess pending work. -/
def decideCutEligibility {Pub : Type}
    (view : PublicCutView Pub)
    (mode : TransferMode)
    (policy : CutPolicyBounds) : HandoffDecision :=
  match cutClassSupport view.cutClass mode with
  | .unsupportedWithReason reason => .refused (.unsupportedCutClass reason)
  | .supported =>
    if view.schemaDigest == "" || !(policy.knownSchemas.contains view.schemaDigest) then
      .refused .unknownOrEmptySchema
    else if !view.owner.fenced then
      .refused .unfencedOwner
    else if view.owner.ownerEpoch < policy.minOwnerEpoch then
      .refused .epochRegression
    else
      match findMissingObligation policy.requiredObligations view.obligations.declaredObligationKinds with
      | some missing => .refused (.missingRequiredObligation missing)
      | none =>
        let pendingTotal :=
          view.obligations.pendingCalls.length +
          countUnackedOutbox view.obligations.outboxPending
        let declared := view.obligations.declaredObligationKinds
        let needOutbox := view.cutClass == .outstandingEffect || pendingTotal > 0
        let needLease :=
          view.cutClass == .leaseConcurrent ||
          declared.contains "lease_deadline" ||
          policy.requiredObligations.contains "lease_deadline" ||
          !view.obligations.leases.isEmpty
        let needSecret :=
          view.cutClass == .probabilisticSecret ||
          declared.contains "secret_blob_hash" ||
          policy.requiredObligations.contains "secret_blob_hash" ||
          view.secretBlobDigest.isSome
        if mode == .codeOnly && (needOutbox || needLease || needSecret) then
          .refused (.unsupportedCutClass "obligations require explicit transfer proof")
        else if needOutbox && !(declared.contains "pending_outbox") then
          .refused (.missingRequiredObligation "pending_outbox")
        else if needSecret && (match view.secretBlobDigest with | some s => s == "" | none => true) then
          .refused .missingSecretCommitment
        else if needLease && view.obligations.leases.isEmpty then
          .refused .missingLeaseDeadline
        else if hasExpiredOrLowLease view.obligations.leases policy.minRemainingLeaseTicks then
          .refused .expiredLeaseOrDeadline
        else if pendingTotal == 0 then
          .eligible
        else if policy.allowPendingDrain && pendingTotal ≤ policy.maxDrainSteps then
          .drainRequired pendingTotal
        else
          .refused .pendingObligationsExceedDrain

theorem distributed_cut_decision_refused {Pub : Type}
    (view : PublicCutView Pub) (mode : TransferMode) (policy : CutPolicyBounds)
    (hdist : view.cutClass = .distributed) :
    ∃ r, decideCutEligibility view mode policy = .refused (.unsupportedCutClass r) := by
  unfold decideCutEligibility
  rw [hdist]
  cases mode <;> exact ⟨_, rfl⟩

theorem unknown_schema_refused {Pub : Type}
    (view : PublicCutView Pub) (mode : TransferMode) (policy : CutPolicyBounds)
    (hSup : cutClassSupport view.cutClass mode = .supported)
    (hUnk : view.schemaDigest = "" ∨ policy.knownSchemas.contains view.schemaDigest = false) :
    decideCutEligibility view mode policy = .refused .unknownOrEmptySchema := by
  unfold decideCutEligibility
  rw [hSup]
  rcases hUnk with hEmp | hNotIn
  · rw [hEmp]; simp
  · rw [hNotIn]; simp

theorem missing_required_obligation_refused {Pub : Type}
    (view : PublicCutView Pub) (mode : TransferMode) (policy : CutPolicyBounds)
    (missing : String)
    (hSup : cutClassSupport view.cutClass mode = .supported)
    (hSchNonEmpty : (view.schemaDigest == "") = false)
    (hSchKnown : policy.knownSchemas.contains view.schemaDigest = true)
    (hFenced : view.owner.fenced = true)
    (hEpoch : ¬ (view.owner.ownerEpoch < policy.minOwnerEpoch))
    (hMiss : findMissingObligation policy.requiredObligations
               view.obligations.declaredObligationKinds = some missing) :
    decideCutEligibility view mode policy = .refused (.missingRequiredObligation missing) := by
  unfold decideCutEligibility
  rw [hSup, hSchNonEmpty, hSchKnown, hFenced, hMiss]
  simp [hEpoch]

/-! ### Concrete Equal-Snapshot Divergence Witnesses (Theorem c) -/

/-- Equal public snapshots for funded booking `(bal0, bal1, bal2, bal3)` with vs. without
    an unacknowledged pending payment receipt yield strictly different handoff decisions. -/
def bookingSnapshot : List Nat := [750, 1250, 1000, 1000]

def bookingPolicy : CutPolicyBounds where
  knownSchemas           := ["schema_funded_booking_v1"]
  requiredObligations    := ["pending_outbox", "dedup_cursor"]
  minOwnerEpoch          := 1
  allowPendingDrain      := true
  maxDrainSteps          := 4
  minRemainingLeaseTicks := 1

def bookingCutClean : PublicCutView (List Nat) where
  publicSnapshot   := bookingSnapshot
  secretBlobDigest := none
  obligations      :=
    { emptyObligations with
      outboxCursor := 1
      outboxPending := []
      declaredObligationKinds := ["pending_outbox", "dedup_cursor"] }
  owner            := { ownerEpoch := 1, ownerSeq := 1, snapshotVersion := 1, fenced := true }
  cutClass         := .quiescent
  schemaDigest     := "schema_funded_booking_v1"

def bookingCutPendingReceipt : PublicCutView (List Nat) where
  publicSnapshot   := bookingSnapshot
  secretBlobDigest := none
  obligations      :=
    { emptyObligations with
      outboxCursor := 1
      outboxPending := [{ effectId := 1, dedupKey := 101, dispatched := false, acked := false }]
      declaredObligationKinds := ["pending_outbox", "dedup_cursor"] }
  owner            := { ownerEpoch := 1, ownerSeq := 1, snapshotVersion := 1, fenced := true }
  cutClass         := .outstandingEffect
  schemaDigest     := "schema_funded_booking_v1"

/-- Theorem (c1): Two cuts with IDENTICAL public snapshots (`bookingSnapshot`) but different
    pending outbox effects produce strictly different handoff decisions (`eligible` vs
    `drainRequired 1`). -/
theorem equal_snapshot_diff_pending_effects_distinct_decision :
    bookingCutClean.publicSnapshot = bookingCutPendingReceipt.publicSnapshot ∧
    decideCutEligibility bookingCutClean .canonical bookingPolicy = .eligible ∧
    decideCutEligibility bookingCutPendingReceipt .canonical bookingPolicy = .drainRequired 1 ∧
    decideCutEligibility bookingCutClean .canonical bookingPolicy ≠
      decideCutEligibility bookingCutPendingReceipt .canonical bookingPolicy := by
  refine ⟨rfl, rfl, rfl, by decide⟩

/-- Equal public snapshots for a 5-tick lease `(holder=7, epoch=1, expiry=5)` at tick 4
    (1 tick remaining) vs. tick 5 (0 ticks remaining) yield strictly different handoff decisions. -/
def leaseSnapshot : List Nat := [7, 1, 5]

def leasePolicy : CutPolicyBounds where
  knownSchemas           := ["schema_lease_5tick_v1"]
  requiredObligations    := ["lease_deadline"]
  minOwnerEpoch          := 1
  allowPendingDrain      := false
  maxDrainSteps          := 0
  minRemainingLeaseTicks := 1

def leaseCutTick4 : PublicCutView (List Nat) where
  publicSnapshot   := leaseSnapshot
  secretBlobDigest := none
  obligations      :=
    { emptyObligations with
      leases := [{ leaseId := 1, holderId := 7, leaseEpoch := 1, totalTicks := 5, elapsedTicks := 4 }]
      declaredObligationKinds := ["lease_deadline"] }
  owner            := { ownerEpoch := 1, ownerSeq := 4, snapshotVersion := 4, fenced := true }
  cutClass         := .leaseConcurrent
  schemaDigest     := "schema_lease_5tick_v1"

def leaseCutTick5 : PublicCutView (List Nat) where
  publicSnapshot   := leaseSnapshot
  secretBlobDigest := none
  obligations      :=
    { emptyObligations with
      leases := [{ leaseId := 1, holderId := 7, leaseEpoch := 1, totalTicks := 5, elapsedTicks := 5 }]
      declaredObligationKinds := ["lease_deadline"] }
  owner            := { ownerEpoch := 1, ownerSeq := 5, snapshotVersion := 5, fenced := true }
  cutClass         := .leaseConcurrent
  schemaDigest     := "schema_lease_5tick_v1"

/-- Theorem (c2): Two 5-tick lease cuts with IDENTICAL public snapshots (`leaseSnapshot`)
    but different elapsed ticks (4 of 5 vs 5 of 5) produce strictly different handoff
    decisions (`eligible` vs `refused .expiredLeaseOrDeadline`). -/
theorem equal_snapshot_diff_elapsed_ticks_distinct_decision :
    leaseCutTick4.publicSnapshot = leaseCutTick5.publicSnapshot ∧
    decideCutEligibility leaseCutTick4 .canonical leasePolicy = .eligible ∧
    decideCutEligibility leaseCutTick5 .canonical leasePolicy = .refused .expiredLeaseOrDeadline ∧
    decideCutEligibility leaseCutTick4 .canonical leasePolicy ≠
      decideCutEligibility leaseCutTick5 .canonical leasePolicy := by
  refine ⟨rfl, rfl, rfl, by decide⟩

end WrelaTargets.Domains.Handoff.Judgment
