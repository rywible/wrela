/-
  WrelaTargets.Domains.InteractionExpiring: Formal Semantics of Expiring
  Leased Commands, Authoritative Receipt-Boundary Validation, Clock
  Discontinuity Latching, Duplicate Suppression, and Device Enforcement
  Capability Binding (AU-I4, Design Contract D).

  Provides:
  1. Canonical expiring command envelope (`ExpiringCommand`) binding
     `(ownerId, epoch, requestId, sequence, capability, clockOrigin,
       issuedTick, deadline, inclusive, maxSkewTicks, payloadDigest,
       compensationCode)` to the authoritative receiver boundary.
  2. Authoritative receiver clock model (`observeClock`, `restartReceiver`,
     `revalidateWithEpochWitness`) enforcing:
     - exact inclusive (`≤`) vs exclusive (`<`) deadline boundaries;
     - bounded sender-ahead clock skew (`issuedTick ≤ receiptTick + maxSkewTicks`);
     - strict clock-origin and monotonic epoch matching (rejecting unrelated
       clock origins and cross-epoch comparisons);
     - clock discontinuity detection (stalled / regressed / epoch-jumped /
       unrelated-origin) latching `authorityValid := false` until fresh
       monotonic `EpochWitness` evidence arrives;
     - bounded dedup ring + monotonic sequence floor preventing double
       execution across lost ACKs, delayed duplicates, and receiver restarts;
     - explicit `SafeResponse` (`rejectStale`, `compensate`,
       `holdUntilFreshEpoch`) — never silently executing an expired or
       discontinuous command.
  3. Device enforcement capability binding (`ReceiverCapabilityProfile`,
     `OpenAssumption`, `BindingPolicy`, `BindingDecision`,
     `evaluateReceiverBinding`): any device enforcement gap NEVER yields
     `.fullyEnforced` — it either emits explicit named `OpenAssumption`s or
     returns `.refuse`.
  4. Machine-checked theorems proving receipt-boundary authority over
     enqueue-time validity, exact boundary inclusivity, discontinuity
     persistence until fresh epoch witness, duplicate suppression across
     restart, unrelated clock-origin rejection, skew rejection, and device
     capability gap disclosure/refusal.

  Soundness discipline:
  - Tier 0B (`WrelaTargets`) plugin importing ONLY `WrelaTargets.Domains.Interactions`
    (0 direct and 0 transitive imports of `WrelaCore.Isa.Rv64`!).
  - Strictly standard Lean foundations (`propext`, `Quot.sound`, `Classical.choice`).
  - Zero `sorry`, zero custom `axiom`, zero `native_decide` / `bv_decide`,
    zero `unsafe` / `partial` / `implemented_by`, zero IEEE-754 floats.
-/
import WrelaTargets.Domains.Interactions

namespace WrelaTargets.Domains.InteractionExpiring

open WrelaTargets.Domains.Interactions

/-! ============================================================================
    1. Core Expiring Command, Clock Sample, Discontinuity & Safe Response Types
    ============================================================================ -/

/-- Classification of authoritative receiver clock discontinuity requiring
    fresh monotonic epoch evidence before accepting commands again. -/
inductive DiscontinuityKind where
  | none
  | stalledClock
  | regressedClock
  | epochJumped (oldEpoch newEpoch : Nat)
  | unrelatedOrigin (expectedOrigin observedOrigin : Nat)
  deriving DecidableEq, Repr

/-- Explicit rejection reason at the authoritative receiver boundary. -/
inductive RejectReason where
  | clockDiscontinuity (kind : DiscontinuityKind)
  | authoritySuspended
  | ownerMismatch
  | capabilityDenied
  | unrelatedClockOrigin
  | epochMismatch
  | expiredAtReceipt
  | skewExceeded
  | staleSequence
  | duplicateCommand
  | invalidWindow
  deriving DecidableEq, Repr

/-- Proved safe response emitted whenever an expiring command is not accepted.
    Never silently executes an expired, replayed, or discontinuous command. -/
inductive SafeResponse where
  | rejectStale (requestId sequence : Nat) (reason : RejectReason)
  | compensate (requestId sequence compensationCode : Nat) (reason : RejectReason)
  | holdUntilFreshEpoch (requestId : Nat) (kind : DiscontinuityKind)
  deriving DecidableEq, Repr

/-- Outcome of authoritative receipt-boundary validation. -/
inductive CommandDecision where
  | accepted (requestId sequence receiptTick : Nat)
  | rejected (response : SafeResponse)
  deriving DecidableEq, Repr

/-- Canonical expiring command envelope bound to the authoritative receiver's
    owner, epoch, request, sequence, capability, deadline window, skew bound,
    and clock origin. -/
structure ExpiringCommand where
  ownerId          : Nat
  epoch            : Nat
  requestId        : Nat
  sequence         : Nat
  capability       : Nat
  clockOrigin      : Nat
  issuedTick       : Nat
  deadline         : Nat
  inclusive        : Bool
  maxSkewTicks     : Nat
  payloadDigest    : Nat
  compensationCode : Option Nat := none
  deriving DecidableEq, Repr

/-- Clock observation tagged with its clock origin and monotonic epoch. -/
structure ReceiverClockSample where
  clockOrigin : Nat
  epoch       : Nat
  tick        : Nat
  deriving DecidableEq, Repr

/-- Fresh monotonic epoch witness required to clear a clock discontinuity
    and restore receiver time-based authority. -/
structure EpochWitness where
  clockOrigin    : Nat
  newEpoch       : Nat
  initialTick    : Nat
  quorumAttested : Bool
  monotoneProof  : Bool
  drainCompleted : Bool
  deriving DecidableEq, Repr

/-- Persistent authoritative receiver state enforcing monotonic epochs,
    discontinuity latching, receiver-enforced skew cap, monotonic sequence
    floor, and bounded dedup ring. -/
structure ReceiverState where
  ownerId             : Nat
  allowedCapability   : Nat
  clockOrigin         : Nat
  epoch               : Nat
  lastAuthorizedEpoch : Nat
  maxObservedEpoch    : Nat
  lastTick            : Nat
  stallCount          : Nat
  maxStallTicks       : Nat
  maxSkewTicks        : Nat
  authorityValid      : Bool
  discontinuity       : DiscontinuityKind
  lastExecutedSeq     : Nat
  dedupKeys           : List (Nat × Nat)
  dedupLimit          : Nat
  executedCount       : Nat
  deriving DecidableEq, Repr

/-- Construct an initialized authorized receiver state (`epoch > 0`) with
    authoritative receiver `maxSkewTicks` (default `16`, matching `canonicalLaw .expiring`). -/
def ReceiverState.init (ownerId allowedCapability clockOrigin epoch initialTick
    maxStallTicks dedupLimit : Nat) (maxSkewTicks : Nat := 16) : ReceiverState :=
  let valid := decide (0 < epoch)
  { ownerId             := ownerId
    allowedCapability   := allowedCapability
    clockOrigin         := clockOrigin
    epoch               := epoch
    lastAuthorizedEpoch := if valid then epoch else 0
    maxObservedEpoch    := epoch
    lastTick            := initialTick
    stallCount          := 0
    maxStallTicks       := maxStallTicks
    maxSkewTicks        := maxSkewTicks
    authorityValid      := valid
    discontinuity       := .none
    lastExecutedSeq     := 0
    dedupKeys           := []
    dedupLimit          := dedupLimit
    executedCount       := 0 }

/-! ============================================================================
    2. Clock Observation, Discontinuity Latching, Restart & Receipt Validation
    ============================================================================ -/

/-- Exact deadline admissibility check: `tick ≤ deadline` iff `inclusive = true`,
    `tick < deadline` iff `inclusive = false`. -/
def withinDeadline (tick deadline : Nat) (inclusive : Bool) : Bool :=
  if inclusive then decide (tick ≤ deadline) else decide (tick < deadline)

/-- Record `(requestId, sequence)` into a bounded FIFO dedup ring of size `limit`. -/
def recordDedup (limit : Nat) (keys : List (Nat × Nat)) (entry : Nat × Nat) :
    List (Nat × Nat) :=
  if limit == 0 then
    []
  else
    let appended := keys ++ [entry]
    if appended.length ≤ limit then
      appended
    else
      appended.drop (appended.length - limit)

/-- Construct the explicit `SafeResponse` for a rejected command. -/
def makeSafeResponse (cmd : ExpiringCommand) (reason : RejectReason) : SafeResponse :=
  match reason with
  | .clockDiscontinuity kind => .holdUntilFreshEpoch cmd.requestId kind
  | _ =>
    match cmd.compensationCode with
    | some code => .compensate cmd.requestId cmd.sequence code reason
    | none      => .rejectStale cmd.requestId cmd.sequence reason

/-- Observe a new clock sample at the authoritative receiver.
    - Unrelated clock origin -> latch `.unrelatedOrigin` & suspend authority.
    - Epoch 0 or epoch rollback (`sample.epoch < maxObservedEpoch` or `< epoch`) ->
      latch `.regressedClock` & suspend authority.
    - Forward epoch jump (`sample.epoch > epoch`) -> advance `epoch`/`maxObservedEpoch`,
      latch `.epochJumped` & suspend authority until fresh `EpochWitness`.
    - Same-epoch tick regression (`sample.tick < lastTick`) -> latch `.regressedClock`
      & suspend authority.
    - Same-epoch identical tick (`sample.tick == lastTick`) -> increment `stallCount`;
      if `stallCount + 1 > maxStallTicks`, latch `.stalledClock` & suspend authority.
    - Same-epoch advancing tick -> advance `lastTick` and reset `stallCount`, NEVER
      clearing an already-latched discontinuity or restoring suspended authority. -/
def observeClock (st : ReceiverState) (sample : ReceiverClockSample) : ReceiverState :=
  if sample.clockOrigin != st.clockOrigin then
    { st with
        authorityValid := false
        discontinuity  := .unrelatedOrigin st.clockOrigin sample.clockOrigin }
  else if sample.epoch == 0 || sample.epoch < st.maxObservedEpoch || sample.epoch < st.epoch then
    { st with
        authorityValid := false
        discontinuity  := .regressedClock }
  else if sample.epoch > st.epoch then
    { st with
        epoch            := sample.epoch
        maxObservedEpoch := sample.epoch
        lastTick         := sample.tick
        stallCount       := 0
        authorityValid   := false
        discontinuity    := .epochJumped st.epoch sample.epoch }
  else if sample.tick < st.lastTick then
    { st with
        authorityValid := false
        discontinuity  := .regressedClock }
  else if sample.tick == st.lastTick then
    if st.stallCount + 1 > st.maxStallTicks then
      { st with
          stallCount     := st.stallCount + 1
          authorityValid := false
          discontinuity  := .stalledClock }
    else
      { st with stallCount := st.stallCount + 1 }
  else
    { st with
        lastTick   := sample.tick
        stallCount := 0 }

/-- Apply a chronological sequence of clock samples without epoch revalidation. -/
def applyClockSamples (st : ReceiverState) : List ReceiverClockSample → ReceiverState
  | []        => st
  | s :: rest => applyClockSamples (observeClock st s) rest

/-- Re-establish authoritative time-based authority after a clock discontinuity
    ONLY when presented with fresh, strictly monotonic, attested epoch evidence
    for the same clock origin (`newEpoch > lastAuthorizedEpoch`, and
    `newEpoch > maxObservedEpoch` whenever the discontinuity is a fault
    (`regressedClock`, `stalledClock`, or `unrelatedOrigin`), allowing
    `newEpoch ≥ maxObservedEpoch` ONLY for `epochJumped` or `none`).
    Preserves `dedupKeys`, `lastExecutedSeq`, and `executedCount`. -/
def revalidateWithEpochWitness (st : ReceiverState) (w : EpochWitness) :
    Option ReceiverState :=
  let maxEpochOk : Bool :=
    match st.discontinuity with
    | .none | .epochJumped _ _ => decide (st.maxObservedEpoch ≤ w.newEpoch)
    | .stalledClock | .regressedClock | .unrelatedOrigin _ _ =>
        decide (st.maxObservedEpoch < w.newEpoch)
  if (w.clockOrigin == st.clockOrigin) &&
     decide (0 < w.newEpoch) &&
     decide (st.lastAuthorizedEpoch < w.newEpoch) &&
     maxEpochOk &&
     w.quorumAttested &&
     w.monotoneProof &&
     w.drainCompleted then
    some { st with
             epoch               := w.newEpoch
             lastAuthorizedEpoch := w.newEpoch
             maxObservedEpoch    := w.newEpoch
             lastTick            := w.initialTick
             stallCount          := 0
             authorityValid      := true
             discontinuity       := .none }
  else
    none

/-- Receiver restart from persisted authoritative state: resuming at the exact
    persisted `(clockOrigin, epoch, lastTick)` preserves persisted authority,
    discontinuity latch, dedup ring, and sequence floor; any tick/epoch/origin
    change routes through `observeClock`. -/
def restartReceiver (persisted : ReceiverState) (resumeSample : ReceiverClockSample) :
    ReceiverState :=
  if (resumeSample.clockOrigin == persisted.clockOrigin) &&
     (resumeSample.epoch == persisted.epoch) &&
     (resumeSample.tick == persisted.lastTick) then
    persisted
  else
    observeClock persisted resumeSample

/-- Enqueue-time validity check performed by a sender/adapter BEFORE transit.
    Strictly advisory: NEVER establishes receipt-time authority. -/
def enqueueValid (enqueueSample : ReceiverClockSample) (cmd : ExpiringCommand) : Bool :=
  (enqueueSample.clockOrigin == cmd.clockOrigin) &&
  (enqueueSample.epoch == cmd.epoch) &&
  withinDeadline cmd.issuedTick cmd.deadline cmd.inclusive &&
  decide (cmd.issuedTick ≤ enqueueSample.tick + cmd.maxSkewTicks) &&
  withinDeadline enqueueSample.tick cmd.deadline cmd.inclusive

/-- Pure receipt-boundary rejection check returning `some reason` iff `cmd` MUST
    be rejected at `st`, or `none` iff every authoritative check passes. -/
def checkCommandRejection (st : ReceiverState) (cmd : ExpiringCommand) :
    Option RejectReason :=
  if st.discontinuity != .none then
    some (.clockDiscontinuity st.discontinuity)
  else if !st.authorityValid || st.epoch == 0 ||
          st.epoch != st.lastAuthorizedEpoch || st.epoch != st.maxObservedEpoch then
    some .authoritySuspended
  else if cmd.clockOrigin != st.clockOrigin then
    some .unrelatedClockOrigin
  else if cmd.ownerId != st.ownerId then
    some .ownerMismatch
  else if cmd.capability != st.allowedCapability then
    some .capabilityDenied
  else if cmd.epoch != st.epoch then
    some .epochMismatch
  else if !withinDeadline cmd.issuedTick cmd.deadline cmd.inclusive then
    some .invalidWindow
  else if st.dedupKeys.any (fun p => p.1 == cmd.requestId) then
    some .duplicateCommand
  else if cmd.sequence ≤ st.lastExecutedSeq then
    some .staleSequence
  else if cmd.maxSkewTicks > st.maxSkewTicks ||
          cmd.issuedTick > st.lastTick + min cmd.maxSkewTicks st.maxSkewTicks then
    some .skewExceeded
  else if !withinDeadline st.lastTick cmd.deadline cmd.inclusive then
    some .expiredAtReceipt
  else
    none

/-- Authoritative receipt-boundary validation and execution for an expiring command.
    Validates discontinuity latch, authority invariants, clock origin, owner,
    capability, epoch, window sanity, duplicate suppression, monotonic sequence
    floor, bounded skew, and exact receipt-time deadline BEFORE executing. -/
def receiveCommand (st : ReceiverState) (cmd : ExpiringCommand) :
    ReceiverState × CommandDecision :=
  match checkCommandRejection st cmd with
  | some reason => (st, .rejected (makeSafeResponse cmd reason))
  | none =>
    let st' : ReceiverState :=
      { st with
          lastExecutedSeq := cmd.sequence
          dedupKeys       := recordDedup st.dedupLimit st.dedupKeys (cmd.requestId, cmd.sequence)
          executedCount   := st.executedCount + 1 }
    (st', .accepted cmd.requestId cmd.sequence st.lastTick)

/-- Project an `ExpiringCommand`'s deadline policy onto `Interactions.ObservableProfileLaw`. -/
def expiringLawForCommand (cmd : ExpiringCommand) : ObservableProfileLaw :=
  { canonicalLaw .expiring with
      deadline := .epochValidityWindow cmd.inclusive cmd.maxSkewTicks }

/-! ============================================================================
    3. Device Enforcement Capability Binding & Open Assumptions
    ============================================================================ -/

/-- Required receipt-boundary checks an expiring-command target device must enforce. -/
inductive EnforcementCheck where
  | ownerCheck
  | epochCheck
  | sequenceDedupCheck
  | capabilityCheck
  | clockOriginCheck
  | receiptDeadlineCheck
  | discontinuityLatchCheck
  deriving DecidableEq, Repr

/-- Capability profile declared for a concrete receiving endpoint/device. -/
structure ReceiverCapabilityProfile where
  enforcesOwner              : Bool
  enforcesEpoch              : Bool
  enforcesSequenceDedup      : Bool
  enforcesCapability         : Bool
  enforcesClockOrigin        : Bool
  enforcesReceiptDeadline    : Bool
  enforcesDiscontinuityLatch : Bool
  deriving DecidableEq, Repr

/-- Capability profile for a receiver enforcing every required receipt check. -/
def ReceiverCapabilityProfile.full : ReceiverCapabilityProfile :=
  { enforcesOwner              := true
    enforcesEpoch              := true
    enforcesSequenceDedup      := true
    enforcesCapability         := true
    enforcesClockOrigin        := true
    enforcesReceiptDeadline    := true
    enforcesDiscontinuityLatch := true }

/-- Explicit residual open assumption emitted when a device lacks an enforcement
    check and the deployment policy explicitly allows declared assumptions. -/
structure OpenAssumption where
  missingCheck   : EnforcementCheck
  assumptionName : String
  deriving DecidableEq, Repr

/-- Binding policy governing devices with incomplete receipt-boundary enforcement. -/
inductive BindingPolicy where
  | strictRefuseGaps
  | allowDeclaredOpenAssumptions
  deriving DecidableEq, Repr

/-- Result of checking a device's enforcement capabilities against Contract D's
    expiring-command obligations. Never silently reports `.fullyEnforced` when
    any check is missing. -/
inductive BindingDecision where
  | fullyEnforced
  | boundWithOpenAssumptions (assumptions : List OpenAssumption)
  | refuse (missingChecks : List EnforcementCheck)
  deriving DecidableEq, Repr

/-- Canonical named assumption for each missing enforcement check. -/
def checkAssumptionName : EnforcementCheck → String
  | .ownerCheck              => "external_receiver_owner_binding"
  | .epochCheck              => "external_receiver_monotonic_epoch_check"
  | .sequenceDedupCheck      => "external_receiver_sequence_dedup_suppression"
  | .capabilityCheck         => "external_receiver_capability_gate"
  | .clockOriginCheck        => "external_receiver_clock_origin_isolation"
  | .receiptDeadlineCheck    => "external_receiver_deadline_at_receipt"
  | .discontinuityLatchCheck => "external_receiver_clock_discontinuity_latch"

/-- Deterministic list of all required checks missing from `caps`. -/
def missingEnforcementChecks (caps : ReceiverCapabilityProfile) : List EnforcementCheck :=
  (if caps.enforcesOwner then [] else [.ownerCheck]) ++
  (if caps.enforcesEpoch then [] else [.epochCheck]) ++
  (if caps.enforcesSequenceDedup then [] else [.sequenceDedupCheck]) ++
  (if caps.enforcesCapability then [] else [.capabilityCheck]) ++
  (if caps.enforcesClockOrigin then [] else [.clockOriginCheck]) ++
  (if caps.enforcesReceiptDeadline then [] else [.receiptDeadlineCheck]) ++
  (if caps.enforcesDiscontinuityLatch then [] else [.discontinuityLatchCheck])

/-- Named `OpenAssumption` records corresponding 1-to-1 to missing checks. -/
def openAssumptionsForProfile (caps : ReceiverCapabilityProfile) : List OpenAssumption :=
  (missingEnforcementChecks caps).map (fun c =>
    { missingCheck := c, assumptionName := checkAssumptionName c })

/-- Check device enforcement capabilities under `policy`:
    - All 7 checks supported -> `.fullyEnforced`.
    - Any missing check under `.strictRefuseGaps` -> `.refuse missing`.
    - Any missing check under `.allowDeclaredOpenAssumptions` ->
      `.boundWithOpenAssumptions (openAssumptionsForProfile caps)`. -/
def evaluateReceiverBinding (policy : BindingPolicy) (caps : ReceiverCapabilityProfile) :
    BindingDecision :=
  let missing := missingEnforcementChecks caps
  if missing.isEmpty then
    .fullyEnforced
  else
    match policy with
    | .strictRefuseGaps             => .refuse missing
    | .allowDeclaredOpenAssumptions => .boundWithOpenAssumptions (openAssumptionsForProfile caps)

/-! ============================================================================
    4. Soundness Theorems (AU-I4 Acceptance Proofs)
    ============================================================================ -/

/-- Every `ExpiringCommand`'s projected law satisfies `Interactions.lawConsistent`. -/
theorem expiringLawForCommand_consistent (cmd : ExpiringCommand) :
    lawConsistent (expiringLawForCommand cmd) = true := by
  cases cmd.inclusive <;> rfl

/-- Exact boundary inclusivity law: at `tick == deadline`, `withinDeadline` equals
    `inclusive` (`true` when inclusive, `false` when exclusive). -/
theorem withinDeadline_at_exact_boundary (dl : Nat) (inclusive : Bool) :
    withinDeadline dl dl inclusive = inclusive := by
  cases inclusive <;> simp [withinDeadline]

/-- Any rejected command leaves the receiver state and `executedCount` strictly
    unchanged (zero silent execution of expired, stale, or discontinuous commands). -/
theorem receiveCommand_rejected_preserves_state (st st' : ReceiverState)
    (cmd : ExpiringCommand) (resp : SafeResponse)
    (h : receiveCommand st cmd = (st', .rejected resp)) :
    st' = st ∧ st'.executedCount = st.executedCount := by
  unfold receiveCommand at h
  cases hchk : checkCommandRejection st cmd with
  | none =>
    rw [hchk] at h
    simp only [Prod.mk.injEq, reduceCtorEq, and_false] at h
  | some reason =>
    rw [hchk] at h
    simp only [Prod.mk.injEq] at h
    exact ⟨h.1.symm, by rw [h.1]⟩

/-- Helper: `recordDedup` with `limit > 0` always contains the newly appended entry
    and maintains `length ≤ limit`. -/
theorem recordDedup_mem_and_bounded (limit : Nat) (keys : List (Nat × Nat))
    (entry : Nat × Nat) (hpos : 0 < limit) :
    entry ∈ recordDedup limit keys entry ∧
    (recordDedup limit keys entry).length ≤ limit := by
  unfold recordDedup
  have hnz : (limit == 0) = false := by simp; omega
  simp only [hnz, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i hle
    exact ⟨List.mem_append_right keys (List.Mem.head _), hle⟩
  · rename_i hgt
    have hlenApp : (keys ++ [entry]).length = keys.length + 1 := by simp
    have hbound : ((keys ++ [entry]).drop ((keys ++ [entry]).length - limit)).length ≤ limit := by
      simp only [List.length_drop]
      omega
    refine ⟨?_, hbound⟩
    have hidx : keys.length - ((keys ++ [entry]).length - limit) <
        ((keys ++ [entry]).drop ((keys ++ [entry]).length - limit)).length := by
      simp only [List.length_drop]
      omega
    have hmem : ((keys ++ [entry]).drop ((keys ++ [entry]).length - limit))[
        keys.length - ((keys ++ [entry]).length - limit)]'hidx ∈
        (keys ++ [entry]).drop ((keys ++ [entry]).length - limit) :=
      List.getElem_mem hidx
    have heq : ((keys ++ [entry]).drop ((keys ++ [entry]).length - limit))[
        keys.length - ((keys ++ [entry]).length - limit)]'hidx = entry := by
      rw [List.getElem_drop]
      have hposIdx : (keys ++ [entry]).length - limit +
          (keys.length - ((keys ++ [entry]).length - limit)) = keys.length := by omega
      have hget : (keys ++ [entry])[
          (keys ++ [entry]).length - limit + (keys.length - ((keys ++ [entry]).length - limit))]'(by omega) =
          (keys ++ [entry])[keys.length]'(by omega) := by
        congr 1
      rw [hget]
      simp
    exact List.mem_iff_getElem.mpr ⟨keys.length - ((keys ++ [entry]).length - limit), hidx, heq⟩

/-- Every condition that holds whenever `checkCommandRejection` accepts (`= none`). -/
theorem checkCommandRejection_eq_none {st : ReceiverState} {cmd : ExpiringCommand}
    (h : checkCommandRejection st cmd = none) :
    st.discontinuity = .none ∧
    st.authorityValid = true ∧
    0 < st.epoch ∧
    st.epoch = st.lastAuthorizedEpoch ∧
    st.epoch = st.maxObservedEpoch ∧
    cmd.clockOrigin = st.clockOrigin ∧
    cmd.ownerId = st.ownerId ∧
    cmd.capability = st.allowedCapability ∧
    cmd.epoch = st.epoch ∧
    withinDeadline cmd.issuedTick cmd.deadline cmd.inclusive = true ∧
    st.dedupKeys.any (fun p => p.1 == cmd.requestId) = false ∧
    st.lastExecutedSeq < cmd.sequence ∧
    cmd.maxSkewTicks ≤ st.maxSkewTicks ∧
    cmd.issuedTick ≤ st.lastTick + min cmd.maxSkewTicks st.maxSkewTicks ∧
    withinDeadline st.lastTick cmd.deadline cmd.inclusive = true := by
  unfold checkCommandRejection at h
  by_cases h1 : (st.discontinuity != .none) = true
  · simp only [h1, ↓reduceIte] at h; cases h
  simp only [h1] at h
  by_cases h2 : (!st.authorityValid || st.epoch == 0 ||
                 st.epoch != st.lastAuthorizedEpoch || st.epoch != st.maxObservedEpoch) = true
  · simp only [h2, ↓reduceIte] at h; cases h
  simp only [h2] at h
  by_cases h3 : (cmd.clockOrigin != st.clockOrigin) = true
  · simp only [h3, ↓reduceIte] at h; cases h
  simp only [h3] at h
  by_cases h4 : (cmd.ownerId != st.ownerId) = true
  · simp only [h4, ↓reduceIte] at h; cases h
  simp only [h4] at h
  by_cases h5 : (cmd.capability != st.allowedCapability) = true
  · simp only [h5, ↓reduceIte] at h; cases h
  simp only [h5] at h
  by_cases h6 : (cmd.epoch != st.epoch) = true
  · simp only [h6, ↓reduceIte] at h; cases h
  simp only [h6] at h
  by_cases h7 : (!withinDeadline cmd.issuedTick cmd.deadline cmd.inclusive) = true
  · simp only [h7, ↓reduceIte] at h; cases h
  simp only [h7] at h
  by_cases h8 : st.dedupKeys.any (fun p => p.1 == cmd.requestId) = true
  · simp only [h8, ↓reduceIte] at h; cases h
  simp only [h8] at h
  by_cases h9 : cmd.sequence ≤ st.lastExecutedSeq
  · simp only [h9, ↓reduceIte] at h; cases h
  simp only [h9, ↓reduceIte] at h
  by_cases h10 : (decide (cmd.maxSkewTicks > st.maxSkewTicks) ||
                  decide (cmd.issuedTick > st.lastTick + min cmd.maxSkewTicks st.maxSkewTicks)) = true
  · simp only [h10, ↓reduceIte] at h; cases h
  simp only [h10] at h
  by_cases h11 : (!withinDeadline st.lastTick cmd.deadline cmd.inclusive) = true
  · simp only [h11, ↓reduceIte] at h; cases h
  have hd : st.discontinuity = .none := bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr h1)
  have h2f : (!st.authorityValid || st.epoch == 0 ||
              st.epoch != st.lastAuthorizedEpoch || st.epoch != st.maxObservedEpoch) = false :=
    Bool.eq_false_iff.mpr h2
  simp only [Bool.or_eq_false_iff, Bool.not_eq_false', beq_eq_false_iff_ne, bne_eq_false_iff_eq] at h2f
  rcases h2f with ⟨⟨⟨hauth, hne0⟩, heauth⟩, hemax⟩
  have horig : cmd.clockOrigin = st.clockOrigin := bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr h3)
  have hown : cmd.ownerId = st.ownerId := bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr h4)
  have hcap : cmd.capability = st.allowedCapability := bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr h5)
  have hep : cmd.epoch = st.epoch := bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr h6)
  have hndup : st.dedupKeys.any (fun p => p.1 == cmd.requestId) = false :=
    Bool.eq_false_iff.mpr h8
  have h10f : (decide (cmd.maxSkewTicks > st.maxSkewTicks) ||
               decide (cmd.issuedTick > st.lastTick + min cmd.maxSkewTicks st.maxSkewTicks)) = false :=
    Bool.eq_false_iff.mpr h10
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at h10f
  rcases h10f with ⟨hskewCap, hskewTick⟩
  have hwin : withinDeadline cmd.issuedTick cmd.deadline cmd.inclusive = true := by
    cases hw : withinDeadline cmd.issuedTick cmd.deadline cmd.inclusive
    · exfalso; exact h7 (by simp [hw])
    · rfl
  have hdl : withinDeadline st.lastTick cmd.deadline cmd.inclusive = true := by
    cases hw : withinDeadline st.lastTick cmd.deadline cmd.inclusive
    · exfalso; exact h11 (by simp [hw])
    · rfl
  exact ⟨hd, hauth, Nat.pos_of_ne_zero hne0, heauth, hemax, horig, hown, hcap, hep,
         hwin, hndup, by omega, by omega, by omega, hdl⟩

/-- Any accepted command advances `lastExecutedSeq` to `cmd.sequence`, increments
    `executedCount` by 1, and records `(cmd.requestId, cmd.sequence)` in `dedupKeys`
    when `dedupLimit > 0`. -/
theorem receiveCommand_accepted_effects (st st' : ReceiverState) (cmd : ExpiringCommand)
    (req seq tick : Nat)
    (hacc : receiveCommand st cmd = (st', .accepted req seq tick)) :
    req = cmd.requestId ∧
    seq = cmd.sequence ∧
    tick = st.lastTick ∧
    st'.lastExecutedSeq = cmd.sequence ∧
    st'.executedCount = st.executedCount + 1 ∧
    st'.dedupKeys = recordDedup st.dedupLimit st.dedupKeys (cmd.requestId, cmd.sequence) ∧
    st'.clockOrigin = st.clockOrigin ∧
    st'.epoch = st.epoch ∧
    st'.lastAuthorizedEpoch = st.lastAuthorizedEpoch ∧
    st'.maxObservedEpoch = st.maxObservedEpoch ∧
    st'.lastTick = st.lastTick ∧
    st'.authorityValid = true ∧
    st'.discontinuity = .none ∧
    withinDeadline st.lastTick cmd.deadline cmd.inclusive = true ∧
    (0 < st.dedupLimit → (cmd.requestId, cmd.sequence) ∈ st'.dedupKeys) := by
  unfold receiveCommand at hacc
  cases hchk : checkCommandRejection st cmd with
  | some reason =>
    rw [hchk] at hacc
    simp only [Prod.mk.injEq, reduceCtorEq, and_false] at hacc
  | none =>
    rw [hchk] at hacc
    simp only [Prod.mk.injEq, CommandDecision.accepted.injEq] at hacc
    rcases hacc with ⟨rfl, rfl, rfl, rfl⟩
    have hc := checkCommandRejection_eq_none hchk
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            hc.2.1, hc.1, hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2, ?_⟩
    intro hpos
    exact (recordDedup_mem_and_bounded st.dedupLimit st.dedupKeys
      (cmd.requestId, cmd.sequence) hpos).1

/-- **Theorem 1 (Exact Inclusive vs. Exclusive Deadline Boundary):**
    When an authorized receiver is at `st.lastTick = cmd.deadline` and all
    non-deadline checks pass, `receiveCommand` accepts iff `cmd.inclusive = true`
    and rejects with `makeSafeResponse cmd .expiredAtReceipt` iff `cmd.inclusive = false`. -/
theorem exact_deadline_boundary_inclusive_vs_exclusive
    (st : ReceiverState) (cmd : ExpiringCommand)
    (hdisc : st.discontinuity = .none)
    (hauth : st.authorityValid = true)
    (hepos : 0 < st.epoch)
    (heauth : st.epoch = st.lastAuthorizedEpoch)
    (hemax : st.epoch = st.maxObservedEpoch)
    (horig : cmd.clockOrigin = st.clockOrigin)
    (hown : cmd.ownerId = st.ownerId)
    (hcap : cmd.capability = st.allowedCapability)
    (hepoch : cmd.epoch = st.epoch)
    (hwin : withinDeadline cmd.issuedTick cmd.deadline cmd.inclusive = true)
    (hndup : st.dedupKeys.any (fun p => p.1 == cmd.requestId) = false)
    (hseq : st.lastExecutedSeq < cmd.sequence)
    (hskewPolicy : cmd.maxSkewTicks ≤ st.maxSkewTicks)
    (hskew : cmd.issuedTick ≤ st.lastTick + min cmd.maxSkewTicks st.maxSkewTicks)
    (hatDl : st.lastTick = cmd.deadline) :
    (cmd.inclusive = true →
      (receiveCommand st cmd).2 = .accepted cmd.requestId cmd.sequence st.lastTick) ∧
    (cmd.inclusive = false →
      receiveCommand st cmd = (st, .rejected (makeSafeResponse cmd .expiredAtReceipt))) := by
  have hez : (st.epoch == 0) = false := by simp; omega
  have hnotle : ¬ (cmd.sequence ≤ st.lastExecutedSeq) := by omega
  have hnotgtPol : ¬ (cmd.maxSkewTicks > st.maxSkewTicks) := by omega
  have hnotgt : ¬ (cmd.issuedTick > cmd.deadline + min cmd.maxSkewTicks st.maxSkewTicks) := by omega
  have hne1 : (st.epoch != st.lastAuthorizedEpoch) = false := by simp [heauth]
  have hne2 : (st.epoch != st.maxObservedEpoch) = false := by simp [hemax]
  constructor
  · intro hinc
    have hchk : checkCommandRejection st cmd = none := by
      unfold checkCommandRejection
      rw [hwin]
      simp only [hdisc, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
                 hauth, Bool.not_true, hez, hne1, hne2, Bool.or_self,
                 horig, hown, hcap, hepoch, hndup, hnotle, hatDl, hnotgtPol, hnotgt,
                 decide_false, hinc, withinDeadline, Nat.le_refl, decide_true]
    simp [receiveCommand, hchk]
  · intro hexcl
    have hchk : checkCommandRejection st cmd = some .expiredAtReceipt := by
      unfold checkCommandRejection
      rw [hwin]
      simp only [hdisc, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
                 hauth, Bool.not_true, hez, hne1, hne2, Bool.or_self,
                 horig, hown, hcap, hepoch, hndup, hnotle, hatDl, hnotgtPol, hnotgt,
                 decide_false, hexcl, withinDeadline, Nat.lt_irrefl, Bool.not_false]
    simp [receiveCommand, hchk]

/-- **Theorem 2a (Receipt-Boundary Authority — Expiry After Enqueue):**
    Even if `enqueueValid enqueueSample cmd = true`, if the authoritative receiver's
    clock advances past the deadline before receipt (`!withinDeadline st.lastTick
    cmd.deadline cmd.inclusive`), `receiveCommand` rejects `cmd` and NEVER executes it. -/
theorem receipt_boundary_authority_expired_after_enqueue
    (enqueueSample : ReceiverClockSample) (st : ReceiverState) (cmd : ExpiringCommand)
    (_henq : enqueueValid enqueueSample cmd = true)
    (hexp : withinDeadline st.lastTick cmd.deadline cmd.inclusive = false) :
    ∃ resp, receiveCommand st cmd = (st, .rejected resp) ∧
            (receiveCommand st cmd).1.executedCount = st.executedCount := by
  cases hchk : checkCommandRejection st cmd with
  | some r =>
    exact ⟨makeSafeResponse cmd r, by simp [receiveCommand, hchk], by simp [receiveCommand, hchk]⟩
  | none =>
    have hdl := (checkCommandRejection_eq_none hchk).2.2.2.2.2.2.2.2.2.2.2.2.2.2
    rw [hexp] at hdl
    cases hdl

/-- **Theorem 2b (Receipt-Boundary Authority — Epoch Change After Enqueue):**
    Even if `enqueueValid enqueueSample cmd = true`, once the authoritative receiver
    advances to a newer epoch (`cmd.epoch ≠ st.epoch`) — even after valid epoch
    revalidation — `receiveCommand` rejects `cmd` and NEVER executes it. -/
theorem receipt_boundary_authority_epoch_change_after_enqueue
    (enqueueSample : ReceiverClockSample) (st : ReceiverState) (cmd : ExpiringCommand)
    (_henq : enqueueValid enqueueSample cmd = true)
    (hne : cmd.epoch ≠ st.epoch) :
    ∃ resp, receiveCommand st cmd = (st, .rejected resp) ∧
            (receiveCommand st cmd).1.executedCount = st.executedCount := by
  cases hchk : checkCommandRejection st cmd with
  | some r =>
    exact ⟨makeSafeResponse cmd r, by simp [receiveCommand, hchk], by simp [receiveCommand, hchk]⟩
  | none =>
    exact absurd (checkCommandRejection_eq_none hchk).2.2.2.2.2.2.2.2.1 hne

/-- **Theorem 3 (Clock Discontinuity Detection Laws):**
    Unrelated origin, same-epoch tick regression, epoch rollback, stall past
    `maxStallTicks`, and forward epoch jumps ALL suspend authority and latch an
    explicit `DiscontinuityKind ≠ .none`. -/
theorem observeClock_unrelated_origin_latches
    (st : ReceiverState) (sample : ReceiverClockSample)
    (hne : sample.clockOrigin ≠ st.clockOrigin) :
    let st' := observeClock st sample
    st'.authorityValid = false ∧
    st'.discontinuity = .unrelatedOrigin st.clockOrigin sample.clockOrigin := by
  have hbne : (sample.clockOrigin != st.clockOrigin) = true := bne_iff_ne.mpr hne
  simp [observeClock, hbne]

theorem observeClock_regression_latches
    (st : ReceiverState) (sample : ReceiverClockSample)
    (horig : sample.clockOrigin = st.clockOrigin)
    (hepos : 0 < sample.epoch)
    (heq : sample.epoch = st.epoch)
    (hfloor : st.maxObservedEpoch ≤ st.epoch)
    (hreg : sample.tick < st.lastTick) :
    let st' := observeClock st sample
    st'.authorityValid = false ∧ st'.discontinuity = .regressedClock := by
  have hnz : (sample.epoch == 0) = false := by simp; omega
  have hnr1 : ¬ (sample.epoch < st.maxObservedEpoch) := by omega
  have hnr2 : ¬ (sample.epoch < st.epoch) := by omega
  have hngt : ¬ (sample.epoch > st.epoch) := by omega
  simp [observeClock, horig, hnz, hnr1, hnr2, hngt, hreg]

theorem observeClock_epoch_rollback_latches
    (st : ReceiverState) (sample : ReceiverClockSample)
    (horig : sample.clockOrigin = st.clockOrigin)
    (hroll : sample.epoch < st.maxObservedEpoch ∨ sample.epoch < st.epoch) :
    let st' := observeClock st sample
    st'.authorityValid = false ∧ st'.discontinuity = .regressedClock := by
  have hcond : (sample.epoch == 0 || decide (sample.epoch < st.maxObservedEpoch) ||
                decide (sample.epoch < st.epoch)) = true := by
    cases hroll with
    | inl h => simp [h]
    | inr h => simp [h]
  simp [observeClock, horig, hcond]

theorem observeClock_stall_exceeding_limit_latches
    (st : ReceiverState) (sample : ReceiverClockSample)
    (horig : sample.clockOrigin = st.clockOrigin)
    (hepos : 0 < sample.epoch)
    (heq : sample.epoch = st.epoch)
    (hfloor : st.maxObservedEpoch ≤ st.epoch)
    (hteq : sample.tick = st.lastTick)
    (hst : st.maxStallTicks ≤ st.stallCount) :
    let st' := observeClock st sample
    st'.authorityValid = false ∧ st'.discontinuity = .stalledClock := by
  have hnz : (sample.epoch == 0) = false := by simp; omega
  have hnr1 : ¬ (sample.epoch < st.maxObservedEpoch) := by omega
  have hnr2 : ¬ (sample.epoch < st.epoch) := by omega
  have hngt : ¬ (sample.epoch > st.epoch) := by omega
  have hstgt : st.stallCount + 1 > st.maxStallTicks := by omega
  simp [observeClock, horig, hnz, hnr1, hnr2, hngt, hteq, hstgt]

theorem observeClock_epoch_jump_latches
    (st : ReceiverState) (sample : ReceiverClockSample)
    (horig : sample.clockOrigin = st.clockOrigin)
    (hgt : st.epoch < sample.epoch)
    (hfloor : st.maxObservedEpoch ≤ sample.epoch) :
    let st' := observeClock st sample
    st'.authorityValid = false ∧
    st'.epoch = sample.epoch ∧
    st'.maxObservedEpoch = sample.epoch ∧
    st'.discontinuity = .epochJumped st.epoch sample.epoch := by
  have hnz : (sample.epoch == 0) = false := by simp; omega
  have hnr1 : ¬ (sample.epoch < st.maxObservedEpoch) := by omega
  have hnr2 : ¬ (sample.epoch < st.epoch) := by omega
  simp [observeClock, horig, hnz, hnr1, hnr2, hgt]

/-- **Theorem 4 (Discontinuity Latch Persistence Across Ticks & Restart):**
    Once a discontinuity is latched (`st.discontinuity ≠ .none ∧ st.authorityValid = false`),
    NO `observeClock` call, NO sequence of `applyClockSamples`, and NO `restartReceiver`
    can clear the discontinuity or restore `authorityValid = true` without an explicit
    fresh `EpochWitness`. -/
theorem observeClock_preserves_discontinuity (st : ReceiverState)
    (sample : ReceiverClockSample)
    (hdisc : st.discontinuity ≠ .none) (hauth : st.authorityValid = false) :
    (observeClock st sample).discontinuity ≠ .none ∧
    (observeClock st sample).authorityValid = false := by
  unfold observeClock
  split
  · exact ⟨(fun h => by cases h), rfl⟩
  · split
    · exact ⟨(fun h => by cases h), rfl⟩
    · split
      · exact ⟨(fun h => by cases h), rfl⟩
      · split
        · exact ⟨(fun h => by cases h), rfl⟩
        · split
          · split
            · exact ⟨(fun h => by cases h), rfl⟩
            · exact ⟨hdisc, hauth⟩
          · exact ⟨hdisc, hauth⟩

theorem applyClockSamples_preserves_discontinuity (st : ReceiverState)
    (samples : List ReceiverClockSample)
    (hdisc : st.discontinuity ≠ .none) (hauth : st.authorityValid = false) :
    (applyClockSamples st samples).discontinuity ≠ .none ∧
    (applyClockSamples st samples).authorityValid = false := by
  induction samples generalizing st with
  | nil => exact ⟨hdisc, hauth⟩
  | cons s rest ih =>
    unfold applyClockSamples
    have hstep := observeClock_preserves_discontinuity st s hdisc hauth
    exact ih (observeClock st s) hstep.1 hstep.2

theorem restartReceiver_preserves_discontinuity (st : ReceiverState)
    (resumeSample : ReceiverClockSample)
    (hdisc : st.discontinuity ≠ .none) (hauth : st.authorityValid = false) :
    (restartReceiver st resumeSample).discontinuity ≠ .none ∧
    (restartReceiver st resumeSample).authorityValid = false := by
  unfold restartReceiver
  split
  · exact ⟨hdisc, hauth⟩
  · exact observeClock_preserves_discontinuity st resumeSample hdisc hauth

/-- While a discontinuity is latched, `receiveCommand` ALWAYS emits
    `.holdUntilFreshEpoch` and forbids accepting any command (including after
    any number of clock samples or restarts). -/
theorem discontinuity_forbids_commands_until_epoch_witness
    (st : ReceiverState) (cmd : ExpiringCommand)
    (hdisc : st.discontinuity ≠ .none) :
    receiveCommand st cmd =
      (st, .rejected (.holdUntilFreshEpoch cmd.requestId st.discontinuity)) := by
  have hbne : (st.discontinuity != .none) = true := bne_iff_ne.mpr hdisc
  have hchk : checkCommandRejection st cmd = some (.clockDiscontinuity st.discontinuity) := by
    unfold checkCommandRejection
    simp only [hbne, ↓reduceIte]
  simp [receiveCommand, hchk, makeSafeResponse]

/-- Fresh monotonic `EpochWitness` revalidation strictly advances `lastAuthorizedEpoch`,
    strictly advances `maxObservedEpoch` after any clock fault (`regressedClock`,
    `stalledClock`, or `unrelatedOrigin`), restores `authorityValid = true` and
    `discontinuity = .none`, and preserves `dedupKeys`, `lastExecutedSeq`, and
    `executedCount`. -/
theorem revalidateWithEpochWitness_sound (st st' : ReceiverState) (w : EpochWitness)
    (h : revalidateWithEpochWitness st w = some st') :
    w.clockOrigin = st.clockOrigin ∧
    0 < st'.epoch ∧
    st.lastAuthorizedEpoch < st'.epoch ∧
    st.maxObservedEpoch ≤ st'.epoch ∧
    ((st.discontinuity = .regressedClock ∨
      st.discontinuity = .stalledClock ∨
      ∃ exp obs, st.discontinuity = .unrelatedOrigin exp obs) →
      st.maxObservedEpoch < st'.epoch) ∧
    st'.lastAuthorizedEpoch = st'.epoch ∧
    st'.maxObservedEpoch = st'.epoch ∧
    st'.authorityValid = true ∧
    st'.discontinuity = .none ∧
    st'.dedupKeys = st.dedupKeys ∧
    st'.lastExecutedSeq = st.lastExecutedSeq ∧
    st'.executedCount = st.executedCount := by
  unfold revalidateWithEpochWitness at h
  dsimp only at h
  cases hd : st.discontinuity <;> simp only [hd] at h <;> split at h <;> try cases h
  · rename_i hcond
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨⟨horig, hpos⟩, hgt⟩, hle⟩, _⟩, _⟩, _⟩
    exact ⟨horig, hpos, hgt, hle, fun hf => by
      rcases hf with hr | hs | ⟨_, _, hu⟩
      · simp at hr
      · simp at hs
      · simp at hu,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rename_i hcond
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨⟨horig, hpos⟩, hgt⟩, hlt⟩, _⟩, _⟩, _⟩
    exact ⟨horig, hpos, hgt, Nat.le_of_lt hlt, fun _ => hlt,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rename_i hcond
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨⟨horig, hpos⟩, hgt⟩, hlt⟩, _⟩, _⟩, _⟩
    exact ⟨horig, hpos, hgt, Nat.le_of_lt hlt, fun _ => hlt,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rename_i _ _ hcond
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨⟨horig, hpos⟩, hgt⟩, hle⟩, _⟩, _⟩, _⟩
    exact ⟨horig, hpos, hgt, hle, fun hf => by
      rcases hf with hr | hs | ⟨_, _, hu⟩
      · simp at hr
      · simp at hs
      · simp at hu,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rename_i _ _ hcond
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨⟨horig, hpos⟩, hgt⟩, hlt⟩, _⟩, _⟩, _⟩
    exact ⟨horig, hpos, hgt, Nat.le_of_lt hlt, fun _ => hlt,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem revalidateWithEpochWitness_rejects_non_monotone (st : ReceiverState)
    (w : EpochWitness) (hle : w.newEpoch ≤ st.lastAuthorizedEpoch) :
    revalidateWithEpochWitness st w = none := by
  unfold revalidateWithEpochWitness
  have hnot : ¬ (st.lastAuthorizedEpoch < w.newEpoch) := by omega
  simp [hnot]

/-- A clock fault (`regressedClock`, `stalledClock`, or `unrelatedOrigin`) inside an
    unvalidated jumped epoch CANNOT be bypassed by witnessing `newEpoch == maxObservedEpoch`;
    only a strictly newer epoch (`newEpoch > maxObservedEpoch`) is accepted. -/
theorem revalidateWithEpochWitness_rejects_same_epoch_after_fault
    (st : ReceiverState) (w : EpochWitness)
    (hfault : st.discontinuity = .regressedClock ∨
              st.discontinuity = .stalledClock ∨
              ∃ exp obs, st.discontinuity = .unrelatedOrigin exp obs)
    (hle : w.newEpoch ≤ st.maxObservedEpoch) :
    revalidateWithEpochWitness st w = none := by
  unfold revalidateWithEpochWitness
  have hnot : ¬ (st.maxObservedEpoch < w.newEpoch) := by omega
  rcases hfault with hr | hs | ⟨exp, obs, hu⟩
  · simp [hr, hnot]
  · simp [hs, hnot]
  · simp [hu, hnot]

/-- **Theorem 5a (Authoritative Receiver Skew Cap):**
    A command may tighten `cmd.maxSkewTicks` below the receiver's `st.maxSkewTicks`,
    NEVER widen it; widening (`cmd.maxSkewTicks > st.maxSkewTicks`) or exceeding the
    effective skew bound is strictly rejected with zero execution. -/
theorem skew_policy_widening_or_excess_rejected
    (st : ReceiverState) (cmd : ExpiringCommand)
    (hskew : cmd.maxSkewTicks > st.maxSkewTicks ∨
             cmd.issuedTick > st.lastTick + min cmd.maxSkewTicks st.maxSkewTicks) :
    ∃ resp, receiveCommand st cmd = (st, .rejected resp) ∧
            (receiveCommand st cmd).1.executedCount = st.executedCount := by
  cases hchk : checkCommandRejection st cmd with
  | some r =>
    exact ⟨makeSafeResponse cmd r, by simp [receiveCommand, hchk], by simp [receiveCommand, hchk]⟩
  | none =>
    have hc := checkCommandRejection_eq_none hchk
    have hcap := hc.2.2.2.2.2.2.2.2.2.2.2.2.1
    have htick := hc.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    omega

/-- **Theorem 5 (Unrelated Clock Origin Rejection):**
    Comparing or executing a command tagged with a different `clockOrigin` on an
    authorized receiver is strictly rejected with `.unrelatedClockOrigin`. -/
theorem unrelated_clock_origin_rejected (st : ReceiverState) (cmd : ExpiringCommand)
    (hdisc : st.discontinuity = .none)
    (hauth : st.authorityValid = true)
    (hepos : 0 < st.epoch)
    (heauth : st.epoch = st.lastAuthorizedEpoch)
    (hemax : st.epoch = st.maxObservedEpoch)
    (hne : cmd.clockOrigin ≠ st.clockOrigin) :
    receiveCommand st cmd = (st, .rejected (makeSafeResponse cmd .unrelatedClockOrigin)) := by
  have hez : (st.epoch == 0) = false := by simp; omega
  have hne1 : (st.epoch != st.lastAuthorizedEpoch) = false := by simp [heauth]
  have hne2 : (st.epoch != st.maxObservedEpoch) = false := by simp [hemax]
  have hbne : (cmd.clockOrigin != st.clockOrigin) = true := bne_iff_ne.mpr hne
  have hchk : checkCommandRejection st cmd = some .unrelatedClockOrigin := by
    unfold checkCommandRejection
    simp only [hdisc, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
               hauth, Bool.not_true, hez, hne1, hne2, Bool.or_self, hbne]
  simp [receiveCommand, hchk]

/-- **Theorem 6 (Delayed Duplicate Replay Suppressed Without Double Execution):**
    Once `cmd` is accepted (advancing `lastExecutedSeq` to `cmd.sequence` and
    inserting `(cmd.requestId, cmd.sequence)` into `dedupKeys`), ANY subsequent
    replay matching `requestId` (even with a bumped `sequence`!) OR at/below
    `lastExecutedSeq` — immediately, after clock advancement, after `restartReceiver`,
    or after epoch revalidation — is strictly rejected with zero double execution! -/
theorem duplicate_replay_always_rejected (st : ReceiverState) (cmd : ExpiringCommand)
    (hsup : st.dedupKeys.any (fun p => p.1 == cmd.requestId) = true ∨
            cmd.sequence ≤ st.lastExecutedSeq) :
    ∃ resp, receiveCommand st cmd = (st, .rejected resp) ∧
            (receiveCommand st cmd).1.executedCount = st.executedCount := by
  cases hchk : checkCommandRejection st cmd with
  | some r =>
    exact ⟨makeSafeResponse cmd r, by simp [receiveCommand, hchk], by simp [receiveCommand, hchk]⟩
  | none =>
    have hc := checkCommandRejection_eq_none hchk
    cases hsup with
    | inl hdup =>
      have hnd := hc.2.2.2.2.2.2.2.2.2.2.1
      rw [hdup] at hnd
      cases hnd
    | inr hseq =>
      have hlt := hc.2.2.2.2.2.2.2.2.2.2.2.1
      omega

/-- A bumped-sequence retry carrying the same `requestId` while still in `dedupKeys`
    is strictly rejected with unchanged `executedCount`, even when `cmd2.sequence > st1.lastExecutedSeq`. -/
theorem bumped_sequence_duplicate_request_rejected
    (st st1 : ReceiverState) (cmd1 cmd2 : ExpiringCommand)
    (req seq tick : Nat)
    (hpos : 0 < st.dedupLimit)
    (hacc : receiveCommand st cmd1 = (st1, .accepted req seq tick))
    (hsameReq : cmd2.requestId = cmd1.requestId) :
    ∃ resp, receiveCommand st1 cmd2 = (st1, .rejected resp) ∧
            (receiveCommand st1 cmd2).1.executedCount = st1.executedCount := by
  have heff := receiveCommand_accepted_effects st st1 cmd1 req seq tick hacc
  have hmem : (cmd1.requestId, cmd1.sequence) ∈ st1.dedupKeys :=
    heff.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hpos
  have hany : st1.dedupKeys.any (fun p => p.1 == cmd2.requestId) = true :=
    List.any_eq_true.mpr ⟨(cmd1.requestId, cmd1.sequence), hmem, by simp [hsameReq]⟩
  exact duplicate_replay_always_rejected st1 cmd2 (Or.inl hany)

/-- Preservation of `dedupKeys` and `lastExecutedSeq` across `observeClock` and
    `restartReceiver`, guaranteeing delayed duplicate suppression across restart. -/
theorem observeClock_preserves_dedup_and_seq (st : ReceiverState)
    (sample : ReceiverClockSample) :
    (observeClock st sample).dedupKeys = st.dedupKeys ∧
    (observeClock st sample).lastExecutedSeq = st.lastExecutedSeq ∧
    (observeClock st sample).executedCount = st.executedCount := by
  unfold observeClock
  split
  · exact ⟨rfl, rfl, rfl⟩
  · split
    · exact ⟨rfl, rfl, rfl⟩
    · split
      · exact ⟨rfl, rfl, rfl⟩
      · split
        · exact ⟨rfl, rfl, rfl⟩
        · split
          · split <;> exact ⟨rfl, rfl, rfl⟩
          · exact ⟨rfl, rfl, rfl⟩

theorem restartReceiver_preserves_dedup_and_seq (st : ReceiverState)
    (resumeSample : ReceiverClockSample) :
    (restartReceiver st resumeSample).dedupKeys = st.dedupKeys ∧
    (restartReceiver st resumeSample).lastExecutedSeq = st.lastExecutedSeq ∧
    (restartReceiver st resumeSample).executedCount = st.executedCount := by
  unfold restartReceiver
  split
  · exact ⟨rfl, rfl, rfl⟩
  · exact observeClock_preserves_dedup_and_seq st resumeSample

/-- End-to-end duplicate-after-execution-and-restart theorem: after `cmd` is
    accepted, restarting the receiver at ANY `resumeSample` and replaying `cmd`
    is strictly rejected with unchanged `executedCount`. -/
theorem delayed_duplicate_after_restart_suppressed
    (st st1 : ReceiverState) (cmd : ExpiringCommand)
    (req seq tick : Nat) (resumeSample : ReceiverClockSample)
    (hacc : receiveCommand st cmd = (st1, .accepted req seq tick)) :
    let stRestart := restartReceiver st1 resumeSample
    ∃ resp, receiveCommand stRestart cmd = (stRestart, .rejected resp) ∧
            (receiveCommand stRestart cmd).1.executedCount = st1.executedCount := by
  have heff := receiveCommand_accepted_effects st st1 cmd req seq tick hacc
  have hpres := restartReceiver_preserves_dedup_and_seq st1 resumeSample
  have hle : cmd.sequence ≤ (restartReceiver st1 resumeSample).lastExecutedSeq := by
    rw [hpres.2.1, heff.2.2.2.1]
    exact Nat.le_refl _
  have hrej := duplicate_replay_always_rejected (restartReceiver st1 resumeSample) cmd (Or.inr hle)
  rcases hrej with ⟨resp, hdec, hcnt⟩
  refine ⟨resp, hdec, ?_⟩
  rw [hcnt, hpres.2.2]

/-- **Theorem 7 (Device Enforcement Capability Binding Laws):**
    - `ReceiverCapabilityProfile.full` yields `.fullyEnforced` under any policy.
    - `evaluateReceiverBinding policy caps = .fullyEnforced` iff `missingEnforcementChecks caps = []`.
    - Any undeclared enforcement gap (`chk ∈ missingEnforcementChecks caps`) NEVER
      yields `.fullyEnforced`: under `.strictRefuseGaps` it returns `.refuse` naming
      `chk`, and under `.allowDeclaredOpenAssumptions` it returns
      `.boundWithOpenAssumptions` with an explicit named `OpenAssumption` for `chk`. -/
theorem full_profile_fullyEnforced (policy : BindingPolicy) :
    evaluateReceiverBinding policy ReceiverCapabilityProfile.full = .fullyEnforced := by
  cases policy <;> rfl

theorem evaluateReceiverBinding_fullyEnforced_iff (policy : BindingPolicy)
    (caps : ReceiverCapabilityProfile) :
    evaluateReceiverBinding policy caps = .fullyEnforced ↔
    missingEnforcementChecks caps = [] := by
  unfold evaluateReceiverBinding
  cases hm : missingEnforcementChecks caps with
  | nil => simp
  | cons c cs =>
    cases policy <;> simp

theorem undeclared_device_gap_emits_open_assumption_or_refusal
    (caps : ReceiverCapabilityProfile) (chk : EnforcementCheck)
    (hmiss : chk ∈ missingEnforcementChecks caps) :
    (∀ p, evaluateReceiverBinding p caps ≠ .fullyEnforced) ∧
    evaluateReceiverBinding .strictRefuseGaps caps = .refuse (missingEnforcementChecks caps) ∧
    (evaluateReceiverBinding .allowDeclaredOpenAssumptions caps =
       .boundWithOpenAssumptions (openAssumptionsForProfile caps) ∧
     ∃ a ∈ openAssumptionsForProfile caps,
       a.missingCheck = chk ∧ a.assumptionName = checkAssumptionName chk) := by
  have hne : missingEnforcementChecks caps ≠ [] := by
    intro hemp
    rw [hemp] at hmiss
    cases hmiss
  have hisEmpty : (missingEnforcementChecks caps).isEmpty = false := by
    cases hm : missingEnforcementChecks caps with
    | nil => exact absurd hm hne
    | cons _ _ => rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hfull
    exact hne ((evaluateReceiverBinding_fullyEnforced_iff p caps).mp hfull)
  · unfold evaluateReceiverBinding
    simp [hisEmpty]
  · unfold evaluateReceiverBinding
    simp [hisEmpty]
  · refine ⟨{ missingCheck := chk, assumptionName := checkAssumptionName chk }, ?_, rfl, rfl⟩
    unfold openAssumptionsForProfile
    exact List.mem_map_of_mem hmiss

end WrelaTargets.Domains.InteractionExpiring
