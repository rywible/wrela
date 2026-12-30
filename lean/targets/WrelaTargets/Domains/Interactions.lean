/-
  WrelaTargets.Domains.Interactions: Closed 4-Profile Interaction Semantics,
  Unified `Observe -> Transition -> Commit -> Interact` Boundary, Mixed-Decision
  Laws, and Projection to the G4 Durable Contract (AU-I1, Design Contract D).

  Provides:
  1. Closed 4-profile registry (`ProfileKind`: `durable`, `supersedable`,
     `bestEffort`, `expiring`) with zero arbitrary user callbacks/hooks and
     explicit typed fields for all ten Contract D axes: authority, obligation
     status, publish point, payload bounds, ordering, acknowledgement, temporal
     deadline semantics, failure/recovery rule, permitted loss, and visibility.
  2. Strict separation between `ObservableProfileLaw` (behavioral semantics) and
     `DeploymentBinding` (endpoint, label, buffer capacity, physical SLA).
  3. Cross-profile consistency and substitution compatibility checks rejecting
     contradictory deadline+recovery rules, lossy substitutes for required
     durable receipts, capability-free adapter writes, and secret disclosure
     widening.
  4. Unified `Observe -> Transition -> Commit -> Interact` boundary and the
     mixed-decision rule (`evalMixedTransition`) proving:
     - every required effect is validated before commit authority is granted;
     - all required durable work commits strictly before outward interaction;
     - optional/best-effort observations never abort or authorize a transition;
     - atomic rejection emits zero outward effects and preserves pre-state;
     - cross-port order and allowed omissions are preserved;
     - post-commit expiry follows declared expiry/compensation rules and never
       silently deletes a durable obligation.
  5. Projection of the `durable` profile onto `WrelaCore.Core.RelationalContract`
     (`TransitionContract`, `WellFormedContract`, `RejectPreservesLaw`) and the
     target-neutral 5-field `DurableSystemSpec` (exact isomorphism of G4's
     `WrelaCore.Core.Refinement.DurableSystem`, bridged in `WrelaCI` without
     importing `WrelaCore.Isa.Rv64` into Tier 0B!).
  6. Concrete positive and negative theorems covering mixed booking receipt +
     optional sample, contradictory deadline/recovery, lossy substitution,
     optional non-abortion, capability-free writes, and secret isolation.

  Soundness discipline:
  - Tier 0B (`WrelaTargets`) plugin: ZERO imports from `WrelaCore.Isa.Rv64`
    (0 direct and 0 transitive RV64 imports!).
  - Strictly standard Lean foundations (`propext`, `Quot.sound`, `Classical.choice`).
  - Zero `sorry`, zero custom `axiom`, zero `native_decide` / `bv_decide`,
    zero `unsafe` / `partial` / `implemented_by`, zero IEEE-754 floats.
-/
import WrelaCore.Core.RelationalContract

namespace WrelaTargets.Domains.Interactions

open WrelaCore.Core.RelationalContract

/-! ============================================================================
    1. Closed 4-Profile Registry & Typed Semantic Axes (Contract D)
    ============================================================================ -/

/-- Closed 4-profile interaction registry. The trusted runtime admits ONLY these
    four checked profiles — zero dynamic user hooks or policy callbacks. -/
inductive ProfileKind where
  | durable
  | supersedable
  | bestEffort
  | expiring
  deriving DecidableEq, Repr

/-- Who holds decision authority at the interaction boundary. -/
inductive AuthorityRule where
  | singleOwnerFenced
  | generationOwner
  | nonAuthoritativeObserver
  | epochBoundReceiver
  deriving DecidableEq, Repr

/-- Whether an effect is mandatory for transaction authority or purely optional. -/
inductive ObligationStatus where
  | required
  | optional
  deriving DecidableEq, Repr

/-- Exact publish boundary at which an effect becomes externally observable. -/
inductive PublishPoint where
  | afterDurableCommit
  | afterCompleteValidation
  | afterDecisionNonBlocking
  | atAuthoritativeBoundary
  deriving DecidableEq, Repr

/-- Payload size, initialization, and queue bounds for a port. -/
structure PayloadBounds where
  maxBytes          : Nat
  fixedInitialized  : Bool
  boundedQueueDepth : Nat
  deriving DecidableEq, Repr

/-- Cross-message ordering law for a port. -/
inductive OrderSemantics where
  | strictSeqOrdered
  | latestGenerationWins
  | unorderedBounded
  | monotonicOwnerSeq
  deriving DecidableEq, Repr

/-- Receiver acknowledgement and ambiguity correlation semantics. -/
inductive AckSemantics where
  | correlatedReceiverAck
  | generationReplacedOrPresented
  | noneDropAccounted
  | receiverDecisionAck
  deriving DecidableEq, Repr

/-- Temporal / expiry semantics for an interaction port. -/
inductive DeadlineSemantics where
  | noExpiry
  | supersedeBeforePresent
  | dropOnPressure
  | epochValidityWindow (inclusive : Bool) (maxSkewTicks : Nat)
  deriving DecidableEq, Repr

/-- Failure and recovery semantics for an interaction port. -/
inductive RecoveryRule where
  | persistAndReplayIdempotent
  | discardPartialRetainLastComplete
  | dropAndCount
  | rejectStaleOrCompensate
  deriving DecidableEq, Repr

/-- Permitted omission / loss law under backpressure, superseding, or expiry. -/
inductive LossSemantics where
  | zeroLoss
  | supersedeUnpresentedOnly
  | boundedDropWithAccounting
  | expireWithSafeResponse
  deriving DecidableEq, Repr

/-- Public vs. secret visibility boundary (disjoint ABI & `0600` secret storage). -/
inductive VisibilityClass where
  | publicOnly
  | redactedPublic
  | scopedSecretIsolated
  deriving DecidableEq, Repr

/-- Complete observable semantic law of a port. Any change to any field here
    changes behavioral semantics and MUST produce a new behavior identity. -/
structure ObservableProfileLaw where
  profileKind               : ProfileKind
  authority                 : AuthorityRule
  status                    : ObligationStatus
  publishPoint              : PublishPoint
  payload                   : PayloadBounds
  order                     : OrderSemantics
  ack                       : AckSemantics
  deadline                  : DeadlineSemantics
  recovery                  : RecoveryRule
  loss                      : LossSemantics
  visibility                : VisibilityClass
  requiresCapability        : Bool
  blocksPrimaryOnPressure   : Bool
  preservesDuplicateAmbiguity : Bool
  deriving DecidableEq, Repr

/-- Non-semantic deployment binding: endpoint, human label, buffer capacity, and
    physical SLA settings that NEVER alter observable behavioral semantics. -/
structure DeploymentBinding where
  label            : String
  endpoint         : String
  bufferCapacity   : Nat
  physicalSlaTicks : Nat
  deriving DecidableEq, Repr

/-- Complete port descriptor separating semantic law from deployment binding. -/
structure PortDescriptor where
  portId : Nat
  law    : ObservableProfileLaw
  deploy : DeploymentBinding
  deriving DecidableEq, Repr

/-- Canonical closed-registry semantic law for each of the four profiles. -/
def canonicalLaw : ProfileKind → ObservableProfileLaw
  | .durable =>
    { profileKind                 := .durable
      authority                   := .singleOwnerFenced
      status                      := .required
      publishPoint                := .afterDurableCommit
      payload                     := { maxBytes := 4096, fixedInitialized := true, boundedQueueDepth := 256 }
      order                       := .strictSeqOrdered
      ack                         := .correlatedReceiverAck
      deadline                    := .noExpiry
      recovery                    := .persistAndReplayIdempotent
      loss                        := .zeroLoss
      visibility                  := .redactedPublic
      requiresCapability          := true
      blocksPrimaryOnPressure     := false
      preservesDuplicateAmbiguity := true }
  | .supersedable =>
    { profileKind                 := .supersedable
      authority                   := .generationOwner
      status                      := .required
      publishPoint                := .afterCompleteValidation
      payload                     := { maxBytes := 65536, fixedInitialized := true, boundedQueueDepth := 4 }
      order                       := .latestGenerationWins
      ack                         := .generationReplacedOrPresented
      deadline                    := .supersedeBeforePresent
      recovery                    := .discardPartialRetainLastComplete
      loss                        := .supersedeUnpresentedOnly
      visibility                  := .publicOnly
      requiresCapability          := true
      blocksPrimaryOnPressure     := false
      preservesDuplicateAmbiguity := false }
  | .bestEffort =>
    { profileKind                 := .bestEffort
      authority                   := .nonAuthoritativeObserver
      status                      := .optional
      publishPoint                := .afterDecisionNonBlocking
      payload                     := { maxBytes := 1024, fixedInitialized := false, boundedQueueDepth := 64 }
      order                       := .unorderedBounded
      ack                         := .noneDropAccounted
      deadline                    := .dropOnPressure
      recovery                    := .dropAndCount
      loss                        := .boundedDropWithAccounting
      visibility                  := .publicOnly
      requiresCapability          := true
      blocksPrimaryOnPressure     := false
      preservesDuplicateAmbiguity := false }
  | .expiring =>
    { profileKind                 := .expiring
      authority                   := .epochBoundReceiver
      status                      := .required
      publishPoint                := .atAuthoritativeBoundary
      payload                     := { maxBytes := 1024, fixedInitialized := true, boundedQueueDepth := 64 }
      order                       := .monotonicOwnerSeq
      ack                         := .receiverDecisionAck
      deadline                    := .epochValidityWindow true 16
      recovery                    := .rejectStaleOrCompensate
      loss                        := .expireWithSafeResponse
      visibility                  := .publicOnly
      requiresCapability          := true
      blocksPrimaryOnPressure     := false
      preservesDuplicateAmbiguity := true }

/-! ============================================================================
    2. Profile Law Consistency, Deployment Separation & Substitution Rules
    ============================================================================ -/

/-- Whether a deadline rule carries an explicit clock-epoch validity window. -/
def DeadlineSemantics.isEpochWindow : DeadlineSemantics → Bool
  | .epochValidityWindow _ _ => true
  | _                        => false

/-- Decidable semantic consistency check for an `ObservableProfileLaw`.
    Rejects:
    - capability-free adapter writes (`requiresCapability = false`),
    - zero payload/queue bounds,
    - contradictory deadline + recovery combinations (e.g., epoch-window expiry
      paired with idempotent replay after restart, or durable obligation with expiry),
    - lossy required receipts,
    - blocking or secret-widening best-effort ports. -/
def lawConsistent (l : ObservableProfileLaw) : Bool :=
  l.requiresCapability &&
  decide (0 < l.payload.maxBytes) &&
  decide (0 < l.payload.boundedQueueDepth) &&
  match l.profileKind with
  | .durable =>
    (l.authority == .singleOwnerFenced) &&
    (l.status == .required) &&
    (l.publishPoint == .afterDurableCommit) &&
    (l.order == .strictSeqOrdered) &&
    (l.ack == .correlatedReceiverAck) &&
    (l.deadline == .noExpiry) &&
    (l.recovery == .persistAndReplayIdempotent) &&
    (l.loss == .zeroLoss) &&
    l.preservesDuplicateAmbiguity
  | .supersedable =>
    (l.authority == .generationOwner) &&
    (l.publishPoint == .afterCompleteValidation) &&
    l.payload.fixedInitialized &&
    (l.order == .latestGenerationWins) &&
    (l.ack == .generationReplacedOrPresented) &&
    (l.deadline == .supersedeBeforePresent) &&
    (l.recovery == .discardPartialRetainLastComplete) &&
    (l.loss == .supersedeUnpresentedOnly) &&
    (l.visibility != .scopedSecretIsolated)
  | .bestEffort =>
    (l.authority == .nonAuthoritativeObserver) &&
    (l.status == .optional) &&
    (l.publishPoint == .afterDecisionNonBlocking) &&
    (l.order == .unorderedBounded) &&
    (l.ack == .noneDropAccounted) &&
    (l.deadline == .dropOnPressure) &&
    (l.recovery == .dropAndCount) &&
    (l.loss == .boundedDropWithAccounting) &&
    (l.visibility == .publicOnly) &&
    (!l.blocksPrimaryOnPressure)
  | .expiring =>
    (l.authority == .epochBoundReceiver) &&
    (l.status == .required) &&
    (l.publishPoint == .atAuthoritativeBoundary) &&
    l.payload.fixedInitialized &&
    (l.order == .monotonicOwnerSeq) &&
    (l.ack == .receiverDecisionAck) &&
    l.deadline.isEpochWindow &&
    (l.recovery == .rejectStaleOrCompensate) &&
    (l.loss == .expireWithSafeResponse) &&
    l.preservesDuplicateAmbiguity

/-- Behavioral semantic equivalence between two port descriptors: depends ONLY
    on `ObservableProfileLaw`, never on `DeploymentBinding`. -/
def SemanticallyEquivalent (p1 p2 : PortDescriptor) : Prop :=
  p1.law = p2.law

/-- Update only deployment settings (`label`, `endpoint`, `bufferCapacity`,
    `physicalSlaTicks`) without modifying the observable law. -/
def PortDescriptor.withDeployment (p : PortDescriptor) (d : DeploymentBinding) : PortDescriptor :=
  { p with deploy := d }

/-- Cross-profile slot substitution compatibility: checks whether `candidate`
    legally satisfies a contract slot expecting `contractReq`.
    Forbids substituting a lossy/optional profile for a required durable receipt,
    relaxing capability checks, widening secret visibility, or mismatching
    ordering/ack/deadline/recovery/pressure/ambiguity/queue-depth laws. -/
def portSlotCompatible (contractReq candidate : ObservableProfileLaw) : Bool :=
  lawConsistent contractReq &&
  lawConsistent candidate &&
  (contractReq.profileKind == candidate.profileKind) &&
  (contractReq.status == candidate.status) &&
  (contractReq.authority == candidate.authority) &&
  (contractReq.publishPoint == candidate.publishPoint) &&
  (contractReq.order == candidate.order) &&
  (contractReq.ack == candidate.ack) &&
  (contractReq.deadline == candidate.deadline) &&
  (contractReq.recovery == candidate.recovery) &&
  (contractReq.loss == candidate.loss) &&
  (contractReq.visibility == candidate.visibility) &&
  (contractReq.payload.fixedInitialized == candidate.payload.fixedInitialized) &&
  decide (contractReq.payload.maxBytes ≤ candidate.payload.maxBytes) &&
  (contractReq.payload.boundedQueueDepth == candidate.payload.boundedQueueDepth) &&
  (contractReq.blocksPrimaryOnPressure == candidate.blocksPrimaryOnPressure) &&
  (contractReq.preservesDuplicateAmbiguity == candidate.preservesDuplicateAmbiguity) &&
  candidate.requiresCapability

/-- Every canonical profile in the closed 4-profile registry is consistent. -/
theorem canonicalLaw_consistent (k : ProfileKind) :
    lawConsistent (canonicalLaw k) = true := by
  cases k <;> rfl

/-- Updating deployment settings (`label`, `endpoint`, `bufferCapacity`,
    `physicalSlaTicks`) preserves behavioral semantics and law consistency. -/
theorem deployment_edit_preserves_semantics (p : PortDescriptor) (d : DeploymentBinding) :
    SemanticallyEquivalent p (p.withDeployment d) ∧
    lawConsistent (p.withDeployment d).law = lawConsistent p.law :=
  ⟨rfl, rfl⟩

/-- Changing any observable law field strictly changes behavioral semantics. -/
theorem observable_law_edit_changes_semantics (p1 p2 : PortDescriptor) (hne : p1.law ≠ p2.law) :
    ¬ SemanticallyEquivalent p1 p2 :=
  hne

/-- Reflexivity of `portSlotCompatible` for any consistent profile law. -/
theorem portSlotCompatible_refl (l : ObservableProfileLaw) (h : lawConsistent l = true) :
    portSlotCompatible l l = true := by
  have hcap : l.requiresCapability = true := by
    unfold lawConsistent at h
    cases hc : l.requiresCapability
    · rw [hc] at h; simp at h
    · rfl
  simp [portSlotCompatible, h, hcap]

/-- Any consistent law MUST require an explicit capability check (no capability-free
    adapter writes). -/
theorem lawConsistent_requires_capability {l : ObservableProfileLaw}
    (h : lawConsistent l = true) : l.requiresCapability = true := by
  unfold lawConsistent at h
  cases hc : l.requiresCapability
  · rw [hc] at h; simp at h
  · rfl

/-- Any consistent `durable` law enforces zero loss, no silent expiry, idempotent
    replay recovery, and post-commit publication. -/
theorem durable_law_properties {l : ObservableProfileLaw}
    (hkind : l.profileKind = .durable) (h : lawConsistent l = true) :
    l.status = .required ∧
    l.publishPoint = .afterDurableCommit ∧
    l.deadline = .noExpiry ∧
    l.recovery = .persistAndReplayIdempotent ∧
    l.loss = .zeroLoss ∧
    l.requiresCapability = true := by
  unfold lawConsistent at h
  rw [hkind] at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨hcap, _⟩, _⟩, ⟨⟨⟨⟨⟨⟨⟨⟨_, hst⟩, hpub⟩, _⟩, _⟩, hdl⟩, hrec⟩, hloss⟩, _⟩⟩
  exact ⟨hst, hpub, hdl, hrec, hloss, hcap⟩

/-- Any consistent `bestEffort` law is strictly optional, non-authoritative,
    non-blocking, drop-accounted, and public-only. -/
theorem bestEffort_law_properties {l : ObservableProfileLaw}
    (hkind : l.profileKind = .bestEffort) (h : lawConsistent l = true) :
    l.status = .optional ∧
    l.authority = .nonAuthoritativeObserver ∧
    l.blocksPrimaryOnPressure = false ∧
    l.loss = .boundedDropWithAccounting ∧
    l.visibility = .publicOnly := by
  unfold lawConsistent at h
  rw [hkind] at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  rcases h with ⟨_, ⟨⟨⟨⟨⟨⟨⟨⟨⟨hauth, hst⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hloss⟩, hvis⟩, hnb⟩⟩
  exact ⟨hst, hauth, hnb, hloss, hvis⟩

/-- Any consistent `expiring` law binds an epoch validity window with
    `rejectStaleOrCompensate` recovery (never `persistAndReplayIdempotent`). -/
theorem expiring_law_properties {l : ObservableProfileLaw}
    (hkind : l.profileKind = .expiring) (h : lawConsistent l = true) :
    l.deadline.isEpochWindow = true ∧
    l.recovery = .rejectStaleOrCompensate ∧
    l.recovery ≠ .persistAndReplayIdempotent ∧
    l.loss = .expireWithSafeResponse := by
  unfold lawConsistent at h
  rw [hkind] at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨_, ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, hwin⟩, hrec⟩, hloss⟩, _⟩⟩
  refine ⟨hwin, hrec, ?_, hloss⟩
  rw [hrec]
  intro hcontra
  cases hcontra

/-! ============================================================================
    3. Unified Boundary `Observe -> Transition -> Commit -> Interact`
       & Mixed-Decision Rule
    ============================================================================ -/

/-- The four ordered phases of the unified Wrela interaction boundary. -/
inductive BoundaryPhase where
  | observe
  | transition
  | commit
  | interact
  deriving DecidableEq, Repr

/-- Authoritative observation captured at the `Observe` phase. -/
structure Observation where
  ownerEpoch     : Nat
  clockEpoch     : Nat
  clockTick      : Nat
  authorityValid : Bool
  deriving DecidableEq, Repr

/-- A single proposed outward effect in a mixed transition. -/
structure EffectIntent where
  effectId          : Nat
  portId            : Nat
  law               : ObservableProfileLaw
  payloadBytes      : Nat
  initialized       : Bool
  capabilityGranted : Bool
  epoch             : Nat
  seq               : Nat
  deadlineTick      : Option Nat
  secretPresent     : Bool
  deriving DecidableEq, Repr

/-- Exact deadline admissibility check for an expiring command at `obs`. -/
def expiringWithinWindow (obs : Observation) (e : EffectIntent) : Bool :=
  match e.law.deadline with
  | .epochValidityWindow inclusive _ =>
    obs.authorityValid &&
    (e.epoch == obs.clockEpoch) &&
    match e.deadlineTick with
    | none => false
    | some dl => if inclusive then decide (obs.clockTick ≤ dl) else decide (obs.clockTick < dl)
  | _ => false

/-- Visibility isolation check: a secret-bearing payload may ONLY traverse a
    `scopedSecretIsolated` port, NEVER a `publicOnly` or `redactedPublic` port. -/
def visibilityAllowed (e : EffectIntent) : Bool :=
  if e.secretPresent then e.law.visibility == .scopedSecretIsolated else true

/-- Pre-commit validation predicate for a required effect. Every required effect
    in a mixed transition MUST pass this check before commit authority is granted. -/
def validRequiredEffect (obs : Observation) (e : EffectIntent) : Bool :=
  lawConsistent e.law &&
  (e.law.status == .required) &&
  e.capabilityGranted &&
  decide (e.payloadBytes ≤ e.law.payload.maxBytes) &&
  (!e.law.payload.fixedInitialized || e.initialized) &&
  visibilityAllowed e &&
  match e.law.profileKind with
  | .expiring => expiringWithinWindow obs e
  | _         => true

/-- Emission eligibility predicate for an optional (`bestEffort` or optional
    `supersedable`) effect after commit. Failure here NEVER aborts the transition;
    it causes an accounted drop. Enforces `fixedInitialized` so an uninitialized
    partial `supersedable` frame is NEVER emitted even when `status = .optional`. -/
def validOptionalEffect (optionalSinkReady : Bool) (e : EffectIntent) : Bool :=
  optionalSinkReady &&
  lawConsistent e.law &&
  (e.law.status == .optional) &&
  e.capabilityGranted &&
  decide (e.payloadBytes ≤ e.law.payload.maxBytes) &&
  (!e.law.payload.fixedInitialized || e.initialized) &&
  visibilityAllowed e

/-- Predicate identifying required vs. optional effects in a mixed decision.
    Any `durable` or `expiring` effect is unconditionally routed as required even
    if its `status` field was tampered to `.optional`, so it fails `lawConsistent`
    in `validRequiredEffect` and triggers atomic rejection rather than silent drop. -/
def isRequiredEffect (e : EffectIntent) : Bool :=
  e.law.status == .required || e.law.profileKind == .durable || e.law.profileKind == .expiring

/-- Pre-commit failure reasons for atomic rejection. -/
inductive PreCommitReject (E : Type) where
  | business (err : E)
  | invalidRequiredEffect
  deriving DecidableEq, Repr

/-- Complete recorded outcome of evaluating one `Observe -> Transition -> Commit -> Interact`
    mixed decision. -/
structure MixedDecision (S O E : Type) where
  preState             : S
  obs                  : Observation
  postState            : S
  outcome              : Outcome O (PreCommitReject E)
  committed            : Bool
  commitSeq            : Nat
  emittedEffects       : List EffectIntent
  droppedOptionalCount : Nat
  trace                : List BoundaryPhase
  deriving DecidableEq, Repr

/-- Filter emitted effects in exact original cross-port order: every required
    effect is retained (having passed pre-commit validation); optional effects
    are emitted iff `validOptionalEffect optionalSinkReady e = true`. -/
def selectEmittedEffects (optionalSinkReady : Bool) (effs : List EffectIntent) :
    List EffectIntent :=
  effs.filter (fun e => isRequiredEffect e || validOptionalEffect optionalSinkReady e)

/-- Exact count of optional effects omitted / dropped under `optionalSinkReady`. -/
def countDroppedOptional (optionalSinkReady : Bool) (effs : List EffectIntent) : Nat :=
  (effs.filter (fun e => !isRequiredEffect e && !validOptionalEffect optionalSinkReady e)).length

/-- Unified mixed-decision evaluator enforcing `Observe -> Transition -> Commit -> Interact`:
    1. Business rejection -> atomic reject (`postState = preState`, `committed = false`,
       `emittedEffects = []`, `trace = [.observe, .transition]`).
    2. Pre-commit validation of EVERY required effect -> if any required effect fails,
       atomic reject with zero outward effects and unchanged state.
    3. Commit all required work atomically BEFORE interaction (`committed = true`,
       `commitSeq = prevSeq + 1`).
    4. Interact preserving cross-port order and allowed optional omissions with
       explicit drop accounting (`trace = [.observe, .transition, .commit, .interact]`). -/
def evalMixedTransition {S O E : Type}
    (preState : S)
    (prevSeq : Nat)
    (obs : Observation)
    (candidatePostState : S)
    (candidateOutcome : Outcome O E)
    (proposedEffects : List EffectIntent)
    (optionalSinkReady : Bool) : MixedDecision S O E :=
  match candidateOutcome with
  | .reject err =>
    { preState             := preState
      obs                  := obs
      postState            := preState
      outcome              := .reject (.business err)
      committed            := false
      commitSeq            := prevSeq
      emittedEffects       := []
      droppedOptionalCount := 0
      trace                := [.observe, .transition] }
  | .ok val =>
    let reqs := proposedEffects.filter isRequiredEffect
    if reqs.all (validRequiredEffect obs) then
      { preState             := preState
        obs                  := obs
        postState            := candidatePostState
        outcome              := .ok val
        committed            := true
        commitSeq            := prevSeq + 1
        emittedEffects       := selectEmittedEffects optionalSinkReady proposedEffects
        droppedOptionalCount := countDroppedOptional optionalSinkReady proposedEffects
        trace                := [.observe, .transition, .commit, .interact] }
    else
      { preState             := preState
        obs                  := obs
        postState            := preState
        outcome              := .reject .invalidRequiredEffect
        committed            := false
        commitSeq            := prevSeq
        emittedEffects       := []
        droppedOptionalCount := 0
        trace                := [.observe, .transition] }

/-! ============================================================================
    4. Mixed-Decision Soundness Theorems
    ============================================================================ -/

private theorem filter_sublist {α : Type} (p : α → Bool) (xs : List α) :
    List.Sublist (xs.filter p) xs := by
  induction xs with
  | nil => exact List.Sublist.slnil
  | cons x rest ih =>
    simp only [List.filter]
    cases p x with
    | true  => exact List.Sublist.cons_cons x ih
    | false => exact List.Sublist.cons x ih

private theorem selectEmitted_filter_required (optionalSinkReady : Bool)
    (effs : List EffectIntent) :
    (selectEmittedEffects optionalSinkReady effs).filter isRequiredEffect =
      effs.filter isRequiredEffect := by
  induction effs with
  | nil => rfl
  | cons e rest ih =>
    unfold selectEmittedEffects at ih ⊢
    simp only [List.filter]
    cases hreq : isRequiredEffect e with
    | true =>
      simp only [Bool.true_or, List.filter, hreq, ih]
    | false =>
      simp only [Bool.false_or]
      cases validOptionalEffect optionalSinkReady e with
      | true  => simp only [List.filter, hreq, ih]
      | false => exact ih

/-- Mixed-Decision Law 1 (Pre-commit authority gate): whenever `evalMixedTransition`
    commits, EVERY required effect in `proposedEffects` satisfied `validRequiredEffect`. -/
theorem mixed_all_required_validated_before_commit {S O E : Type}
    (preState candidatePostState : S) (prevSeq : Nat) (obs : Observation)
    (candidateOutcome : Outcome O E) (proposedEffects : List EffectIntent)
    (optionalSinkReady : Bool)
    (hcomm : (evalMixedTransition preState prevSeq obs candidatePostState
      candidateOutcome proposedEffects optionalSinkReady).committed = true) :
    ∀ e ∈ proposedEffects, isRequiredEffect e = true → validRequiredEffect obs e = true := by
  cases candidateOutcome with
  | reject err =>
    simp [evalMixedTransition] at hcomm
  | ok val =>
    unfold evalMixedTransition at hcomm
    dsimp only at hcomm
    cases hall : (proposedEffects.filter isRequiredEffect).all (validRequiredEffect obs) with
    | false =>
      rw [hall] at hcomm
      simp at hcomm
    | true =>
      intro e hmem hreq
      have hmemFilt : e ∈ proposedEffects.filter isRequiredEffect :=
        List.mem_filter.mpr ⟨hmem, hreq⟩
      exact List.all_eq_true.mp hall e hmemFilt

/-- Mixed-Decision Law 2 (Commit strictly before interact): whenever a mixed
    decision emits any outward effect, it has committed and its trace is strictly
    `[.observe, .transition, .commit, .interact]`. -/
theorem mixed_commit_before_interact {S O E : Type}
    (preState candidatePostState : S) (prevSeq : Nat) (obs : Observation)
    (candidateOutcome : Outcome O E) (proposedEffects : List EffectIntent)
    (optionalSinkReady : Bool)
    (hnonempty : (evalMixedTransition preState prevSeq obs candidatePostState
      candidateOutcome proposedEffects optionalSinkReady).emittedEffects ≠ []) :
    let d := evalMixedTransition preState prevSeq obs candidatePostState
      candidateOutcome proposedEffects optionalSinkReady
    d.committed = true ∧
    d.commitSeq = prevSeq + 1 ∧
    d.trace = [.observe, .transition, .commit, .interact] := by
  cases candidateOutcome with
  | reject err =>
    simp [evalMixedTransition] at hnonempty
  | ok val =>
    unfold evalMixedTransition at hnonempty ⊢
    dsimp only at hnonempty ⊢
    cases hall : (proposedEffects.filter isRequiredEffect).all (validRequiredEffect obs) with
    | false =>
      rw [hall] at hnonempty
      simp at hnonempty
    | true =>
      exact ⟨rfl, rfl, rfl⟩

/-- Mixed-Decision Law 3 (Atomic rejection): any rejection (business reject OR
    pre-commit required-effect failure) preserves `preState`, leaves `committed = false`,
    leaves `commitSeq = prevSeq`, and emits ZERO outward effects. -/
theorem mixed_atomic_rejection_preserves_state_and_zero_effects {S O E : Type}
    (preState candidatePostState : S) (prevSeq : Nat) (obs : Observation)
    (candidateOutcome : Outcome O E) (proposedEffects : List EffectIntent)
    (optionalSinkReady : Bool)
    (hrej : (evalMixedTransition preState prevSeq obs candidatePostState
      candidateOutcome proposedEffects optionalSinkReady).outcome.isReject = true) :
    let d := evalMixedTransition preState prevSeq obs candidatePostState
      candidateOutcome proposedEffects optionalSinkReady
    d.postState = preState ∧
    d.committed = false ∧
    d.commitSeq = prevSeq ∧
    d.emittedEffects = [] := by
  cases candidateOutcome with
  | reject err =>
    simp [evalMixedTransition]
  | ok val =>
    unfold evalMixedTransition at hrej ⊢
    dsimp only at hrej ⊢
    cases hall : (proposedEffects.filter isRequiredEffect).all (validRequiredEffect obs) with
    | true =>
      rw [hall] at hrej
      simp [Outcome.isReject] at hrej
    | false =>
      exact ⟨rfl, rfl, rfl, rfl⟩

/-- Mixed-Decision Law 4 (Optional effects NEVER abort or authorize a transaction):
    toggling `optionalSinkReady` or appending arbitrary optional effects never changes
    `committed`, `postState`, `outcome`, `commitSeq`, or the ordered sequence of
    emitted required effects. -/
theorem mixed_optional_never_aborts_or_authorizes {S O E : Type}
    (preState candidatePostState : S) (prevSeq : Nat) (obs : Observation)
    (candidateOutcome : Outcome O E) (proposedEffects extraOptionals : List EffectIntent)
    (hopt : ∀ e ∈ extraOptionals, isRequiredEffect e = false)
    (ready1 ready2 : Bool) :
    let d1 := evalMixedTransition preState prevSeq obs candidatePostState
      candidateOutcome proposedEffects ready1
    let d2 := evalMixedTransition preState prevSeq obs candidatePostState
      candidateOutcome (proposedEffects ++ extraOptionals) ready2
    d1.committed = d2.committed ∧
    d1.postState = d2.postState ∧
    d1.outcome = d2.outcome ∧
    d1.commitSeq = d2.commitSeq ∧
    d1.emittedEffects.filter isRequiredEffect = d2.emittedEffects.filter isRequiredEffect := by
  have hfiltExtra : extraOptionals.filter isRequiredEffect = [] := by
    induction extraOptionals with
    | nil => rfl
    | cons x rest ih =>
      simp only [List.filter, hopt x (List.Mem.head _)]
      exact ih (fun y hy => hopt y (List.Mem.tail _ hy))
  have hfiltEq : (proposedEffects ++ extraOptionals).filter isRequiredEffect =
      proposedEffects.filter isRequiredEffect := by
    rw [List.filter_append, hfiltExtra, List.append_nil]
  cases candidateOutcome with
  | reject err =>
    simp [evalMixedTransition]
  | ok val =>
    unfold evalMixedTransition
    dsimp only
    rw [hfiltEq]
    cases (proposedEffects.filter isRequiredEffect).all (validRequiredEffect obs) with
    | false => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | true =>
      refine ⟨rfl, rfl, rfl, rfl, ?_⟩
      simp only [↓reduceIte]
      rw [selectEmitted_filter_required, selectEmitted_filter_required, hfiltEq]

/-- Mixed-Decision Law 5 (Cross-port order & zero required omission): on commit,
    `emittedEffects` is a sublist of `proposedEffects` preserving exact cross-port
    order and retaining EVERY required effect verbatim. -/
theorem mixed_preserves_cross_port_order {S O E : Type}
    (preState candidatePostState : S) (prevSeq : Nat) (obs : Observation)
    (candidateOutcome : Outcome O E) (proposedEffects : List EffectIntent)
    (optionalSinkReady : Bool)
    (hcomm : (evalMixedTransition preState prevSeq obs candidatePostState
      candidateOutcome proposedEffects optionalSinkReady).committed = true) :
    let d := evalMixedTransition preState prevSeq obs candidatePostState
      candidateOutcome proposedEffects optionalSinkReady
    List.Sublist d.emittedEffects proposedEffects ∧
    d.emittedEffects.filter isRequiredEffect = proposedEffects.filter isRequiredEffect := by
  cases candidateOutcome with
  | reject err =>
    simp [evalMixedTransition] at hcomm
  | ok val =>
    unfold evalMixedTransition at hcomm ⊢
    dsimp only at hcomm ⊢
    cases hall : (proposedEffects.filter isRequiredEffect).all (validRequiredEffect obs) with
    | false =>
      rw [hall] at hcomm
      simp at hcomm
    | true =>
      exact ⟨filter_sublist _ proposedEffects,
             selectEmitted_filter_required optionalSinkReady proposedEffects⟩

/-! ============================================================================
    5. Post-Commit Expiry & Compensation Rule
    ============================================================================ -/

/-- Explicit disposition when a committed effect is evaluated against a later
    clock observation. -/
inductive PostCommitExpiryDisposition where
  | retainedActive (effect : EffectIntent)
  | expiredCompensated (effectId compensationCode : Nat)
  | expiredRejectedStale (effectId : Nat)
  deriving DecidableEq, Repr

/-- Post-commit expiry evaluation law:
    - A `durable` obligation NEVER silently expires or disappears; it stays
      `.retainedActive` across all future clock observations.
    - An `expiring` command past its validity window transitions explicitly to
      `.expiredCompensated` (if a compensation code is declared) or
      `.expiredRejectedStale`, NEVER silently dropped without disposition. -/
def evaluatePostCommitExpiry (obs : Observation) (e : EffectIntent)
    (compensationCode : Option Nat) : PostCommitExpiryDisposition :=
  match e.law.profileKind with
  | .durable => .retainedActive e
  | .expiring =>
    if expiringWithinWindow obs e then
      .retainedActive e
    else
      match compensationCode with
      | some code => .expiredCompensated e.effectId code
      | none      => .expiredRejectedStale e.effectId
  | .supersedable => .retainedActive e
  | .bestEffort   => .retainedActive e

/-- Durable obligations are NEVER silently deleted or expired after commit. -/
theorem post_commit_expiry_never_deletes_durable
    (obs : Observation) (e : EffectIntent) (comp : Option Nat)
    (hdur : e.law.profileKind = .durable) :
    evaluatePostCommitExpiry obs e comp = .retainedActive e := by
  unfold evaluatePostCommitExpiry
  rw [hdur]

/-- An expiring command past its deadline follows the declared expiry or
    compensation rule and is never kept active. -/
theorem post_commit_expiry_enforces_expiring_rule
    (obs : Observation) (e : EffectIntent) (comp : Option Nat)
    (hexp : e.law.profileKind = .expiring)
    (hstale : expiringWithinWindow obs e = false) :
    match comp with
    | some code => evaluatePostCommitExpiry obs e (some code) = .expiredCompensated e.effectId code
    | none      => evaluatePostCommitExpiry obs e none = .expiredRejectedStale e.effectId := by
  cases comp with
  | some code => simp [evaluatePostCommitExpiry, hexp, hstale]
  | none      => simp [evaluatePostCommitExpiry, hexp, hstale]

/-! ============================================================================
    6. Projection from `Durable` Profile to G4 Durable Contract
    ============================================================================ -/

/-- Target-neutral 5-field durable persistence & crash-recovery contract record,
    field-for-field isomorphic to `WrelaCore.Core.Refinement.DurableSystem`
    without pulling `WrelaCore.Isa.Rv64` into Tier 0B. -/
structure DurableSystemSpec (S Durable Ack Outbox : Type) where
  durableOf : S → Durable
  ackOf     : S → Ack
  outboxOf  : S → Outbox
  crashCut  : S → Durable → Prop
  recover   : Durable → S

/-- Runtime state of a single-owner durable profile machine separating durable
    state/outbox/acks from volatile ephemeral scratchpad state. -/
structure DurableProfileState (AppS : Type) where
  appState   : AppS
  durableSeq : Nat
  ackedSeqs  : List Nat
  outbox     : List EffectIntent
  volatile   : Nat
  deriving DecidableEq, Repr

/-- Persisted durable snapshot (strictly excludes `volatile`). -/
structure DurableSnapshot (AppS : Type) where
  appState   : AppS
  durableSeq : Nat
  ackedSeqs  : List Nat
  outbox     : List EffectIntent
  deriving DecidableEq, Repr

/-- Durable state invariant: every queued outbox effect satisfies the consistent
    `durable` profile law and capability requirement. -/
def DurableProfileState.wellFormed {AppS : Type} (appInv : AppS → Prop)
    (st : DurableProfileState AppS) : Prop :=
  appInv st.appState ∧
  ∀ e ∈ st.outbox,
    e.law.profileKind = .durable ∧
    lawConsistent e.law = true ∧
    e.capabilityGranted = true

/-- Input bundle to a durable profile step. -/
structure DurableStepInput (AppS O E : Type) where
  obs             : Observation
  nextAppState    : AppS
  businessOutcome : Outcome O E
  proposedEffects : List EffectIntent
  deriving DecidableEq, Repr

/-- Project a `Durable` profile step evaluator into a `WrelaCore.Core.RelationalContract`
    `TransitionContract`. -/
def durableProfileContract {AppS O E : Type}
    (initApp : AppS → Prop) (appInv : AppS → Prop) :
    TransitionContract (DurableProfileState AppS) (DurableStepInput AppS O E)
      O (PreCommitReject E) EffectIntent where
  init := fun st =>
    initApp st.appState ∧ st.durableSeq = 0 ∧ st.ackedSeqs = [] ∧ st.outbox = []
  dom := fun _ inp =>
    (∀ e ∈ inp.proposedEffects, e.law.profileKind = .durable) ∧
    (inp.businessOutcome.isOk = true → appInv inp.nextAppState)
  accept := fun _ inp =>
    inp.businessOutcome.isOk = true ∧
    (inp.proposedEffects.filter isRequiredEffect).all (validRequiredEffect inp.obs) = true
  step := fun st inp st' out effs =>
    let d := evalMixedTransition st.appState st.durableSeq inp.obs
      inp.nextAppState inp.businessOutcome inp.proposedEffects false
    out = d.outcome ∧
    effs = d.emittedEffects ∧
    (if d.committed then
      st' = { appState   := d.postState
              durableSeq := d.commitSeq
              ackedSeqs  := st.ackedSeqs ++ [d.commitSeq]
              outbox     := st.outbox ++ d.emittedEffects
              volatile   := st.volatile }
     else
      st' = st)
  inv := DurableProfileState.wellFormed appInv

/-- Projection of the `Durable` profile onto the 5-field G4 `DurableSystemSpec`. -/
def durableProfileSystemSpec (AppS : Type) :
    DurableSystemSpec (DurableProfileState AppS) (DurableSnapshot AppS)
      (List Nat) (List EffectIntent) where
  durableOf := fun st =>
    { appState := st.appState, durableSeq := st.durableSeq,
      ackedSeqs := st.ackedSeqs, outbox := st.outbox }
  ackOf     := fun st => st.ackedSeqs
  outboxOf  := fun st => st.outbox
  crashCut  := fun st snap =>
    snap = { appState := st.appState, durableSeq := st.durableSeq,
             ackedSeqs := st.ackedSeqs, outbox := st.outbox }
  recover   := fun snap =>
    { appState := snap.appState, durableSeq := snap.durableSeq,
      ackedSeqs := snap.ackedSeqs, outbox := snap.outbox, volatile := 0 }

/-- Invariant preservation for the projected `Durable` profile contract. -/
theorem durableProfileContract_invPreserved {AppS O E : Type}
    {initApp appInv : AppS → Prop}
    (hinitInv : ∀ s, initApp s → appInv s) :
    InvPreserved (durableProfileContract (O := O) (E := E) initApp appInv) := by
  constructor
  · intro st ⟨hi, _, _, hout⟩
    refine ⟨hinitInv st.appState hi, ?_⟩
    intro e hm
    rw [hout] at hm
    cases hm
  · intro st inp st' out effs ⟨happInv, houtInv⟩ ⟨hdurAll, hnextInv⟩ ⟨houtEq, heffsEq, hstEq⟩
    cases hbo : inp.businessOutcome with
    | reject err =>
      simp only [evalMixedTransition, hbo, Bool.false_eq_true, ↓reduceIte] at hstEq
      rw [hstEq]
      exact ⟨happInv, houtInv⟩
    | ok val =>
      simp only [evalMixedTransition, hbo] at hstEq
      cases hall : (inp.proposedEffects.filter isRequiredEffect).all (validRequiredEffect inp.obs) with
      | false =>
        simp only [hall, Bool.false_eq_true, ↓reduceIte] at hstEq
        rw [hstEq]
        exact ⟨happInv, houtInv⟩
      | true =>
        simp only [hall, ↓reduceIte] at hstEq
        rw [hstEq]
        refine ⟨hnextInv (by simp [hbo]), ?_⟩
        intro e hm
        rcases List.mem_append.mp hm with hmOld | hmNew
        · exact houtInv e hmOld
        · have hmemSel := List.mem_filter.mp hmNew
          have hmemProp := hmemSel.1
          have hkind : e.law.profileKind = .durable := hdurAll e hmemProp
          have hor := hmemSel.2
          have hreq : isRequiredEffect e = true := by
            cases hr : isRequiredEffect e with
            | true => rfl
            | false =>
              rw [hr] at hor
              simp only [Bool.false_or, validOptionalEffect, Bool.false_and] at hor
              cases hor
          have hval := List.all_eq_true.mp hall e (List.mem_filter.mpr ⟨hmemProp, hreq⟩)
          unfold validRequiredEffect at hval
          simp only [Bool.and_eq_true] at hval
          exact ⟨hkind, hval.1.1.1.1.1.1, hval.1.1.1.1.2⟩

/-- Atomic rejection theorem for the projected `Durable` profile contract:
    every rejection leaves state intact and emits zero effects (`RejectPreservesLaw`). -/
theorem durableProfileContract_rejectPreserves {AppS O E : Type}
    (initApp appInv : AppS → Prop) :
    RejectPreservesLaw (durableProfileContract (O := O) (E := E) initApp appInv) := by
  intro st inp st' e effs _ _ ⟨houtEq, heffsEq, hstEq⟩
  cases hbo : inp.businessOutcome with
  | reject err =>
    simp only [evalMixedTransition, hbo, Bool.false_eq_true, ↓reduceIte] at heffsEq hstEq
    exact ⟨hstEq, heffsEq⟩
  | ok val =>
    simp only [evalMixedTransition, hbo] at houtEq heffsEq hstEq
    cases hall : (inp.proposedEffects.filter isRequiredEffect).all (validRequiredEffect inp.obs) with
    | true =>
      simp only [hall] at houtEq
      cases houtEq
    | false =>
      simp only [hall, Bool.false_eq_true, ↓reduceIte] at heffsEq hstEq
      exact ⟨hstEq, heffsEq⟩

/-- Two-sided `AcceptIffLaw` for the projected `Durable` profile contract. -/
theorem durableProfileContract_acceptIff {AppS O E : Type}
    (initApp appInv : AppS → Prop) :
    AcceptIffLaw (durableProfileContract (O := O) (E := E) initApp appInv) := by
  intro st inp st' out effs _ _ ⟨houtEq, _, _⟩
  cases hbo : inp.businessOutcome with
  | reject err =>
    simp only [evalMixedTransition, hbo] at houtEq
    rw [houtEq]
    simp [durableProfileContract, hbo]
  | ok val =>
    simp only [evalMixedTransition, hbo] at houtEq
    cases hall : (inp.proposedEffects.filter isRequiredEffect).all (validRequiredEffect inp.obs) with
    | true =>
      simp only [hall, ↓reduceIte] at houtEq
      rw [houtEq]
      simp only [Outcome.isOk_ok, durableProfileContract, hbo, hall, and_self]
    | false =>
      simp only [hall, Bool.false_eq_true, ↓reduceIte] at houtEq
      rw [houtEq]
      simp only [Outcome.isOk_reject, durableProfileContract, hbo, hall, Bool.false_eq_true, and_false]

/-- Domain totality (`TotalOnDomain`) for the projected `Durable` profile contract. -/
theorem durableProfileContract_totalOnDomain {AppS O E : Type}
    (initApp appInv : AppS → Prop) :
    TotalOnDomain (durableProfileContract (O := O) (E := E) initApp appInv) := by
  intro st inp _ _
  let d := evalMixedTransition st.appState st.durableSeq inp.obs
    inp.nextAppState inp.businessOutcome inp.proposedEffects false
  refine ⟨if d.committed then
      { appState := d.postState, durableSeq := d.commitSeq,
        ackedSeqs := st.ackedSeqs ++ [d.commitSeq],
        outbox := st.outbox ++ d.emittedEffects, volatile := st.volatile }
    else st, d.outcome, d.emittedEffects, rfl, rfl, ?_⟩
  split <;> rfl

/-- Crash-recovery projection laws connecting `durableProfileSystemSpec` to G4
    `DurableSystem` / `CrashRecoveryRefines.refl`:
    1. Every valid state admits its clean durable crash cut (non-vacuity).
    2. Every legal crash cut recovers into a valid `DurableProfileState.wellFormed` state.
    3. Recovery preserves exact `ackOf` and exact `outboxOf` with zero lost work. -/
theorem durableProfileSystemSpec_recovery_laws {AppS : Type} (appInv : AppS → Prop) :
    let ds := durableProfileSystemSpec AppS
    (∀ st, DurableProfileState.wellFormed appInv st → ds.crashCut st (ds.durableOf st)) ∧
    (∀ st snap, DurableProfileState.wellFormed appInv st → ds.crashCut st snap →
      DurableProfileState.wellFormed appInv (ds.recover snap)) ∧
    (∀ st snap, DurableProfileState.wellFormed appInv st → ds.crashCut st snap →
      ds.ackOf (ds.recover snap) = ds.ackOf st ∧
      ds.outboxOf (ds.recover snap) = ds.outboxOf st) := by
  refine ⟨fun _ _ => rfl, ?_, ?_⟩
  · intro st snap ⟨ha, ho⟩ hcut
    subst hcut
    exact ⟨ha, ho⟩
  · intro st snap _ hcut
    subst hcut
    exact ⟨rfl, rfl⟩

/-! ============================================================================
    7. Concrete Positive & Negative Theorems (AU-I1 Acceptance Witnesses)
    ============================================================================ -/

/-- Sample observation at epoch 1, tick 100 with valid authority. -/
def sampleObs : Observation :=
  { ownerEpoch := 1, clockEpoch := 1, clockTick := 100, authorityValid := true }

/-- Required durable booking receipt effect intent. -/
def bookingReceiptIntent : EffectIntent :=
  { effectId          := 1001
    portId            := 1
    law               := canonicalLaw .durable
    payloadBytes      := 128
    initialized       := true
    capabilityGranted := true
    epoch             := 1
    seq               := 1
    deadlineTick      := none
    secretPresent     := false }

/-- Optional best-effort public telemetry sample intent. -/
def optionalSampleIntent : EffectIntent :=
  { effectId          := 2001
    portId            := 2
    law               := canonicalLaw .bestEffort
    payloadBytes      := 64
    initialized       := true
    capabilityGranted := true
    epoch             := 1
    seq               := 1
    deadlineTick      := none
    secretPresent     := false }

/-- Positive witness: a single mixed transition emitting a required durable
    booking receipt AND an optional best-effort public sample succeeds under both
    ready and saturated optional sinks without losing the durable receipt. -/
theorem pos_mixed_booking_receipt_and_optional_sample :
    let dReady := evalMixedTransition (S := Nat) (O := Nat) (E := Nat)
      10 0 sampleObs 20 (.ok 1) [bookingReceiptIntent, optionalSampleIntent] true
    let dSaturated := evalMixedTransition (S := Nat) (O := Nat) (E := Nat)
      10 0 sampleObs 20 (.ok 1) [bookingReceiptIntent, optionalSampleIntent] false
    dReady.committed = true ∧
    dReady.postState = 20 ∧
    dReady.emittedEffects = [bookingReceiptIntent, optionalSampleIntent] ∧
    dReady.droppedOptionalCount = 0 ∧
    dReady.trace = [.observe, .transition, .commit, .interact] ∧
    dSaturated.committed = true ∧
    dSaturated.postState = 20 ∧
    dSaturated.emittedEffects = [bookingReceiptIntent] ∧
    dSaturated.droppedOptionalCount = 1 ∧
    dSaturated.trace = [.observe, .transition, .commit, .interact] := by
  decide

/-- Negative Theorem 1: contradictory deadline (`epochValidityWindow`) + recovery
    (`persistAndReplayIdempotent`) rules are unconditionally rejected — both on a
    `durable` profile given an expiry window AND on an `expiring` profile given
    idempotent replay recovery! -/
theorem neg_contradictory_deadline_and_recovery_rejected :
    let badDurable : ObservableProfileLaw :=
      { canonicalLaw .durable with deadline := .epochValidityWindow true 5 }
    let badExpiring : ObservableProfileLaw :=
      { canonicalLaw .expiring with recovery := .persistAndReplayIdempotent }
    lawConsistent badDurable = false ∧
    lawConsistent badExpiring = false ∧
    (∀ l : ObservableProfileLaw,
      l.deadline.isEpochWindow = true →
      l.recovery = .persistAndReplayIdempotent →
      lawConsistent l = false) := by
  refine ⟨by decide, by decide, ?_⟩
  intro l hwin hrec
  cases hk : l.profileKind with
  | durable =>
    cases hd : l.deadline with
    | epochValidityWindow _ _ =>
      simp [lawConsistent, hk, hd]
    | noExpiry => rw [hd] at hwin; cases hwin
    | supersedeBeforePresent => rw [hd] at hwin; cases hwin
    | dropOnPressure => rw [hd] at hwin; cases hwin
  | supersedable =>
    simp [lawConsistent, hk, hrec]
  | bestEffort =>
    simp [lawConsistent, hk, hrec]
  | expiring =>
    simp [lawConsistent, hk, hrec]

/-- Negative Theorem 2: substituting a lossy (`bestEffort`) profile for a slot
    requiring a `durable` receipt is strictly rejected. -/
theorem neg_lossy_substitute_for_required_durable_rejected :
    portSlotCompatible (canonicalLaw .durable) (canonicalLaw .bestEffort) = false ∧
    (∀ req cand : ObservableProfileLaw,
      req.profileKind = .durable →
      cand.loss = .boundedDropWithAccounting →
      portSlotCompatible req cand = false) := by
  refine ⟨by decide, ?_⟩
  intro req cand hdur hloss
  unfold portSlotCompatible
  cases hrc : lawConsistent req with
  | false => rfl
  | true =>
    have hprops := durable_law_properties hdur hrc
    rw [hprops.2.2.2.2.1, hloss]
    simp

/-- Negative Theorem 3: an optional sample CANNOT abort a committed transition
    (whether the optional sink is saturated, lacks capability, exceeds payload
    bounds, or carries forbidden secret bytes). -/
theorem neg_optional_sample_cannot_abort_committed_transition :
    let badOptional : EffectIntent :=
      { optionalSampleIntent with
          capabilityGranted := false
          payloadBytes := 999999
          secretPresent := true }
    let d := evalMixedTransition (S := Nat) (O := Nat) (E := Nat)
      10 0 sampleObs 20 (.ok 1) [bookingReceiptIntent, badOptional] true
    d.committed = true ∧
    d.postState = 20 ∧
    d.outcome = .ok 1 ∧
    d.emittedEffects = [bookingReceiptIntent] ∧
    d.droppedOptionalCount = 1 := by
  decide

/-- Negative Theorem 4: capability-free adapter writes are rejected both at
    profile-law validation AND at the mixed-decision pre-commit boundary (atomic
    rejection with zero emitted effects and unchanged state). -/
theorem neg_capability_free_adapter_write_rejected :
    let capFreeLaw : ObservableProfileLaw :=
      { canonicalLaw .durable with requiresCapability := false }
    let unauthReceipt : EffectIntent :=
      { bookingReceiptIntent with capabilityGranted := false }
    let d := evalMixedTransition (S := Nat) (O := Nat) (E := Nat)
      10 0 sampleObs 20 (.ok 1) [unauthReceipt, optionalSampleIntent] true
    lawConsistent capFreeLaw = false ∧
    d.committed = false ∧
    d.postState = 10 ∧
    d.outcome = .reject .invalidRequiredEffect ∧
    d.emittedEffects = [] := by
  decide

/-- Negative Theorem 5: secret-widening best-effort ports and expired/wrong-epoch
    expiring commands are rejected cleanly. -/
theorem neg_secret_widening_and_stale_expiring_rejected :
    let leakyBestEffort : ObservableProfileLaw :=
      { canonicalLaw .bestEffort with visibility := .scopedSecretIsolated }
    let staleExpiring : EffectIntent :=
      { effectId := 3001, portId := 3, law := canonicalLaw .expiring,
        payloadBytes := 64, initialized := true, capabilityGranted := true,
        epoch := 1, seq := 1, deadlineTick := some 99, secretPresent := false }
    let dStale := evalMixedTransition (S := Nat) (O := Nat) (E := Nat)
      10 0 sampleObs 20 (.ok 1) [staleExpiring] true
    lawConsistent leakyBestEffort = false ∧
    dStale.committed = false ∧
    dStale.postState = 10 ∧
    dStale.emittedEffects = [] ∧
    evaluatePostCommitExpiry sampleObs staleExpiring none = .expiredRejectedStale 3001 := by
  decide

/-- Negative Theorem 6 (`cex1`): an uninitialized partial `supersedable` frame
    with `status := .optional` (whose law itself is `lawConsistent`) is NEVER
    emitted by `validOptionalEffect`; it is accounted as dropped with
    `emittedEffects = []`. -/
theorem neg_optional_partial_supersedable_frame_dropped :
    let optSupLaw : ObservableProfileLaw :=
      { canonicalLaw .supersedable with status := .optional }
    let cexOptionalPartialFrame : EffectIntent :=
      { effectId := 5002, portId := 5, law := optSupLaw,
        payloadBytes := 256, initialized := false, capabilityGranted := true,
        epoch := 1, seq := 1, deadlineTick := none, secretPresent := false }
    let d := evalMixedTransition (S := Nat) (O := Nat) (E := Nat)
      10 0 sampleObs 20 (.ok 1) [cexOptionalPartialFrame] true
    lawConsistent optSupLaw = true ∧
    validOptionalEffect true cexOptionalPartialFrame = false ∧
    d.committed = true ∧
    d.emittedEffects = [] ∧
    d.droppedOptionalCount = 1 := by
  decide

/-- Negative Theorem 7 (`cex2`): tampering a `durable` or `expiring` effect's
    `status` to `.optional` NEVER causes silent omission; `isRequiredEffect`
    routes it into `validRequiredEffect`, triggering atomic rejection with
    preserved pre-state and `emittedEffects = []`. -/
theorem neg_mislabeled_durable_and_expiring_atomically_rejected :
    let cexMislabeledDurable : EffectIntent :=
      { bookingReceiptIntent with law := { canonicalLaw .durable with status := .optional } }
    let cexMislabeledExpiring : EffectIntent :=
      { effectId := 3002, portId := 3,
        law := { canonicalLaw .expiring with status := .optional },
        payloadBytes := 64, initialized := true, capabilityGranted := true,
        epoch := 1, seq := 1, deadlineTick := some 100, secretPresent := false }
    let dDur := evalMixedTransition (S := Nat) (O := Nat) (E := Nat)
      10 5 sampleObs 20 (.ok 1) [cexMislabeledDurable] true
    let dExp := evalMixedTransition (S := Nat) (O := Nat) (E := Nat)
      10 5 sampleObs 20 (.ok 1) [cexMislabeledExpiring] true
    isRequiredEffect cexMislabeledDurable = true ∧
    dDur.committed = false ∧
    dDur.postState = 10 ∧
    dDur.commitSeq = 5 ∧
    dDur.outcome = .reject .invalidRequiredEffect ∧
    dDur.emittedEffects = [] ∧
    isRequiredEffect cexMislabeledExpiring = true ∧
    dExp.committed = false ∧
    dExp.postState = 10 ∧
    dExp.commitSeq = 5 ∧
    dExp.outcome = .reject .invalidRequiredEffect ∧
    dExp.emittedEffects = [] := by
  decide

end WrelaTargets.Domains.Interactions
