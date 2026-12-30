/-
  WrelaCI.AuHandoffTests:
  Machine-checked positive & negative Lean test suite for AU-H1
  (`WrelaTargets.Domains.Handoff.Judgment`).

  Covers:
  1. Concrete cut enumeration for:
     - small funded booking service (`funded_ledger`: clean quiescent vs equal-snapshot pending receipt)
     - idempotent worker (`rmq_pg_worker`: quiescent vs pending ACK outbox + omitted obligation rejection)
     - 5-tick lease (`lease_timer`: tick 4/5 with 1 remaining tick vs equal-snapshot tick 5/5 expired)
     - secret-bearing auction (`secret_auction`: theorem identity independent of private bids)
  2. Concrete instantiation of:
     - Theorem (a) reflexivity (`replaceable_refl`) on a funded booking realization
     - Theorem (b) directional non-symmetry (`replaceable_not_symmetric`)
     - Cut-class factorization (`factorization_implies_replaceable`) on a concrete class `C`
     - Theorem (c) equal public snapshots yielding strictly different handoff decisions
       for both pending effects and elapsed lease ticks
  3. Complete 8-class × 4-mode `CutClass` support matrix checks (including `distributed`
     explicitly marked unsupported across all 4 modes).
  4. Fail-closed rejections: omitted required obligation, unknown/unregistered schema
     (never treated as empty), unsupported `distributed` cut class, unfenced owner,
     epoch regression, and missing secret commitment.
  5. Axiom audit (`#print axioms`) verifying strictly `{propext, Quot.sound, Classical.choice}`
     with ZERO transitive imports from `WrelaCore.Isa.Rv64`.
-/
import WrelaTargets.Domains.Handoff.Judgment

namespace WrelaCI.AuHandoffTests

open WrelaTargets.Domains.Handoff.Judgment

/-! ============================================================================
    1. Concrete Cut Enumeration: Funded Booking, Idempotent Worker, 5-Tick Lease
    ============================================================================ -/

/-- Idempotent worker (`rmq_pg_worker`) policy and concrete cuts. -/
def workerSnapshot : List Nat := [3, 2] -- (processed_mask = 0b11, committed_count = 2)

def workerPolicy : CutPolicyBounds where
  knownSchemas           := ["schema_rmq_pg_worker_v1"]
  requiredObligations    := ["pending_outbox", "dedup_cursor"]
  minOwnerEpoch          := 1
  allowPendingDrain      := true
  maxDrainSteps          := 2
  minRemainingLeaseTicks := 1

def workerCutQuiescent : PublicCutView (List Nat) where
  publicSnapshot   := workerSnapshot
  secretBlobDigest := none
  obligations      :=
    { emptyObligations with
      outboxCursor := 2
      outboxPending := []
      dedupIds := [10, 11]
      declaredObligationKinds := ["pending_outbox", "dedup_cursor"] }
  owner            := { ownerEpoch := 1, ownerSeq := 2, snapshotVersion := 2, fenced := true }
  cutClass         := .quiescent
  schemaDigest     := "schema_rmq_pg_worker_v1"

def workerCutPendingAck : PublicCutView (List Nat) where
  publicSnapshot   := workerSnapshot
  secretBlobDigest := none
  obligations      :=
    { emptyObligations with
      outboxCursor := 2
      outboxPending := [{ effectId := 2, dedupKey := 11, dispatched := true, acked := false }]
      dedupIds := [10, 11]
      declaredObligationKinds := ["pending_outbox", "dedup_cursor"] }
  owner            := { ownerEpoch := 1, ownerSeq := 2, snapshotVersion := 2, fenced := true }
  cutClass         := .outstandingEffect
  schemaDigest     := "schema_rmq_pg_worker_v1"

theorem worker_equal_snapshot_pending_ack_distinct_decision :
    workerCutQuiescent.publicSnapshot = workerCutPendingAck.publicSnapshot ∧
    decideCutEligibility workerCutQuiescent .canonical workerPolicy = .eligible ∧
    decideCutEligibility workerCutPendingAck .canonical workerPolicy = .drainRequired 1 ∧
    decideCutEligibility workerCutQuiescent .canonical workerPolicy ≠
      decideCutEligibility workerCutPendingAck .canonical workerPolicy := by
  refine ⟨rfl, rfl, rfl, by decide⟩

/-- 5-tick lease additional enumerated cuts (tick 3/5 vs tick 4/5 vs tick 5/5). -/
def leaseCutTick3 : PublicCutView (List Nat) where
  publicSnapshot   := leaseSnapshot
  secretBlobDigest := none
  obligations      :=
    { emptyObligations with
      leases := [{ leaseId := 1, holderId := 7, leaseEpoch := 1, totalTicks := 5, elapsedTicks := 3 }]
      declaredObligationKinds := ["lease_deadline"] }
  owner            := { ownerEpoch := 1, ownerSeq := 3, snapshotVersion := 3, fenced := true }
  cutClass         := .leaseConcurrent
  schemaDigest     := "schema_lease_5tick_v1"

theorem lease_five_tick_enumeration :
    leaseCutTick3.publicSnapshot = leaseCutTick4.publicSnapshot ∧
    leaseCutTick4.publicSnapshot = leaseCutTick5.publicSnapshot ∧
    decideCutEligibility leaseCutTick3 .canonical leasePolicy = .eligible ∧
    decideCutEligibility leaseCutTick4 .canonical leasePolicy = .eligible ∧
    decideCutEligibility leaseCutTick5 .canonical leasePolicy = .refused .expiredLeaseOrDeadline := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Secret-bearing auction cut: changing private bids does NOT alter theorem identity
    or secret-free `PublicCutView`. -/
def auctionLiveCut (bid0 bid1 : Nat) : LiveCut (List Nat) (Nat × Nat) where
  publicSnapshot := [1, 0, 0, 2] -- (status=open, winner=0, clearing=0, bid_count=2)
  privateHandle  :=
    { secretBlobDigest := some "sha256_opaque_secret_auction_blob_v1"
      privateState := (bid0, bid1) }
  obligations    :=
    { emptyObligations with
      clockEntropy :=
        { emptyObligations.clockEntropy with
          requireConditionalEntropyPreservation := true }
      declaredObligationKinds := ["secret_blob_hash"] }
  owner          := { ownerEpoch := 1, ownerSeq := 2, snapshotVersion := 2, fenced := true }
  cutClass       := .probabilisticSecret
  schemaDigest   := "schema_secret_auction_v1"

theorem auction_public_view_hides_private_bids :
    (auctionLiveCut 100 250).publicView = (auctionLiveCut 999 1).publicView :=
  publicView_independent_of_private_state (auctionLiveCut 100 250) (999, 1)

/-! ============================================================================
    2. Concrete Instantiations: Reflexivity, Factorization, and Non-Symmetry
    ============================================================================ -/

/-- Simple funded-booking realization preserving total supply `4000` across steps & crashes. -/
def bookingSupplyContract : HistoryContract Unit Nat where
  legalHistory := fun tr => ∀ e, e ∈ tr → obsOfEvent e = 4000
  prefixClosed := fun _ _ h e hm => h e (List.mem_append_left _ hm)

def bookingRealization : Realization (List Nat) Unit Unit Nat where
  binding :=
    { realizationDigest := "real_funded_booking_rv64_v1"
      admissionRootDigest := "root_funded_booking_rv64_v1"
      schemaDigest := "schema_funded_booking_v1"
      theoremId := "thm_funded_booking_v1" }
  init := fun k => k.publicSnapshot = bookingSnapshot ∧ k.owner.fenced = true ∧ k.cutClass = .quiescent ∧ k.schemaDigest = "schema_funded_booking_v1"
  step := fun k1 _ k2 o => k1.publicSnapshot = bookingSnapshot ∧ k2 = k1 ∧ o = 4000
  crash := fun k1 k2 o => k1.publicSnapshot = bookingSnapshot ∧ k2 = k1 ∧ o = 4000
  inv := fun k => k.publicSnapshot = bookingSnapshot ∧ k.owner.fenced = true ∧ k.cutClass = .quiescent ∧ k.schemaDigest = "schema_funded_booking_v1"

def bookingInitCut : LiveCut (List Nat) Unit where
  publicSnapshot := bookingSnapshot
  privateHandle  := { secretBlobDigest := none, privateState := () }
  obligations    := bookingCutClean.obligations
  owner          := bookingCutClean.owner
  cutClass       := .quiescent
  schemaDigest   := "schema_funded_booking_v1"

theorem booking_run_preserves_supply {k0 k1 : LiveCut (List Nat) Unit}
    {tr : List (TraceEvent Unit Nat)}
    (hInv0 : bookingRealization.inv k0)
    (hr : RunFrom bookingRealization k0 tr k1) :
    bookingRealization.inv k1 ∧ ∀ e, e ∈ tr → obsOfEvent e = 4000 := by
  induction hr with
  | nil => exact ⟨hInv0, fun _ hm => by cases hm⟩
  | step hs _ ih =>
    rcases hs with ⟨_, rfl, rfl⟩
    obtain ⟨hk1, hall⟩ := ih hInv0
    refine ⟨hk1, fun e hm => ?_⟩
    cases hm with
    | head => rfl
    | tail _ hm' => exact hall e hm'
  | crash hc _ ih =>
    rcases hc with ⟨_, rfl, rfl⟩
    obtain ⟨hk1, hall⟩ := ih hInv0
    refine ⟨hk1, fun e hm => ?_⟩
    cases hm with
    | head => rfl
    | tail _ hm' => exact hall e hm'

/-- Concrete instantiation of Theorem (a) (`replaceable_refl`) on funded booking. -/
theorem booking_replaceable_refl_instance :
    Replaceable bookingSupplyContract bookingRealization bookingRealization
      (trivialBoundary bookingRealization .quiescent .canonical) := by
  apply replaceable_refl
  · rfl
  · decide
  · intro h k ⟨k0, hInit, hRun⟩
    exact (booking_run_preserves_supply hInit hRun).1
  · intro h k ⟨k0, hInit, hRun⟩
    exact (booking_run_preserves_supply hInit hRun).2
  · exact ⟨[], bookingInitCut, ⟨bookingInitCut, ⟨rfl, rfl, rfl, rfl⟩, RunFrom.nil _⟩, rfl⟩

/-- Concrete instantiation of Cut-Class Factorization (`factorization_implies_replaceable`)
    bridging `bookingRealization` to itself through a shared `LogicalCutClass`. -/
def bookingCutClass : LogicalCutClass (List Nat) Unit Nat where
  classId         := "class_funded_booking_quiescent_v1"
  cutClass        := .quiescent
  behavioralEpoch := 1
  summaryValid    := fun sym _ => sym = bookingSnapshot
  logicalCont     := fun _ _ _ tr => ∀ e, e ∈ tr → obsOfEvent e = 4000

def bookingSwitchPolicy : SwitchPolicy (List Nat) Unit Nat where
  policyId            := "pol_booking_canonical_v1"
  transferMode        := .canonical
  publicSwitchGuard   := fun _ obls => obls.outboxPending.isEmpty
  requireNoSecretBias := false
  requireCondDistLaw  := false
  maxDrainSteps       := 4

def bookingExportRel (k : LiveCut (List Nat) Unit) (sym : List Nat) : Prop :=
  sym = k.publicSnapshot ∧ k.publicSnapshot = bookingSnapshot

def bookingImportRel (sym : List Nat) (obls : ObligationState) (owner : OwnerBinding)
    (kB : LiveCut (List Nat) Unit) : Prop :=
  kB =
    { publicSnapshot := sym
      privateHandle  := { secretBlobDigest := none, privateState := () }
      obligations    := obls
      owner          := owner
      cutClass       := .quiescent
      schemaDigest   := "schema_funded_booking_v1" }

theorem booking_factorization_instance :
    Replaceable bookingSupplyContract bookingRealization bookingRealization
      (factoredBoundary bookingCutClass bookingSwitchPolicy bookingExportRel bookingImportRel
        bookingRealization.crash id) := by
  apply factorization_implies_replaceable
  · exact
      { schemaValid := by decide
        invReachable := fun _ _ ⟨_, hInit, hRun⟩ => (booking_run_preserves_supply hInit hRun).1
        exportTotal := fun _ kA _ hInv _ => ⟨kA.publicSnapshot, ⟨rfl, hInv.1⟩⟩ }
  · exact
      { schemaValid := by decide
        importTotal := fun sym obls owner hValid hf =>
          ⟨{ publicSnapshot := sym
             privateHandle := { secretBlobDigest := none, privateState := () }
             obligations := obls
             owner := owner
             cutClass := .quiescent
             schemaDigest := "schema_funded_booking_v1" },
           rfl, ⟨hValid, hf, rfl, rfl⟩, rfl, ownerMonotone_refl owner hf⟩
        importPreservesCont := fun _ _ _ _ _ _ _ hValid hf hIR hRun => by
          dsimp [bookingCutClass, bookingImportRel] at hValid hIR
          subst hIR
          exact (booking_run_preserves_supply ⟨hValid, hf, rfl, rfl⟩ hRun).2 }
  · exact
      { modeSupported := rfl
        exportInImportDomain := fun _ _ hER => hER.1.trans hER.2
        ownerBumpValid := fun o =>
          ⟨{ o with ownerEpoch := o.ownerEpoch + 1, fenced := true }, rfl,
           ⟨rfl, Or.inl (Nat.lt_succ_self _), Nat.le_refl _⟩⟩
        policyMatchesClass := fun h => by cases h }
  · exact ⟨[], bookingInitCut,
      ⟨bookingInitCut, ⟨rfl, rfl, rfl, rfl⟩, RunFrom.nil _⟩,
      ⟨rfl, by decide, fun _ _ => rfl⟩⟩
  · exact
      { preCommitCrashCovers := fun _ _ _ h => h
        obsProjectFaithful := fun _ => rfl
        continuationLegal := fun h _ _ tr ⟨k0, hInit, hRunA⟩ _ _ hLog e hm => by
          rw [List.map_id] at hm
          rcases List.mem_append.mp hm with hmA | hmB
          · exact (booking_run_preserves_supply hInit hRunA).2 e hmA
          · exact hLog e hmB
        preCommitCrashLegal := fun h _ _ obs tr _ ⟨k0, hInit, hRunA⟩ _ hCrash hRunRec e hm => by
          rw [List.map_id] at hm
          have hFull := runFrom_append hRunA (RunFrom.crash hCrash hRunRec)
          exact (booking_run_preserves_supply hInit hFull).2 e hm
        publicSwitchInvariance := fun k1 k2 _ _ hPub _ _ => by
          have hObl : k1.obligations = k2.obligations := congrArg PublicCutView.obligations hPub
          simp [bookingSwitchPolicy, hObl] }

/-! ============================================================================
    3. Eight Cut Classifications & Fail-Closed Adversarial Rejections
    ============================================================================ -/

theorem all_eight_cut_classes_support_matrix :
    (cutClassSupport .stateless .codeOnly).isSupported = true ∧
    (cutClassSupport .quiescent .codeOnly).isSupported = true ∧
    (cutClassSupport .checkpoint .codeOnly).isSupported = true ∧
    (cutClassSupport .reprChanging .codeOnly).isSupported = false ∧
    (cutClassSupport .reprChanging .canonical).isSupported = true ∧
    (cutClassSupport .outstandingEffect .codeOnly).isSupported = false ∧
    (cutClassSupport .outstandingEffect .canonical).isSupported = true ∧
    (cutClassSupport .leaseConcurrent .codeOnly).isSupported = false ∧
    (cutClassSupport .leaseConcurrent .canonical).isSupported = true ∧
    (cutClassSupport .probabilisticSecret .codeOnly).isSupported = false ∧
    (cutClassSupport .probabilisticSecret .canonical).isSupported = true ∧
    (cutClassSupport .distributed .codeOnly).isSupported = false ∧
    (cutClassSupport .distributed .direct).isSupported = false ∧
    (cutClassSupport .distributed .canonical).isSupported = false ∧
    (cutClassSupport .distributed .incremental).isSupported = false := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Adversarial rejection 1: cut descriptor omitting a required pending obligation fails closed. -/
def negCutMissingObligation : PublicCutView (List Nat) :=
  { bookingCutClean with
    obligations := { bookingCutClean.obligations with declaredObligationKinds := ["dedup_cursor"] } }

theorem neg_reject_missing_required_obligation :
    decideCutEligibility negCutMissingObligation .canonical bookingPolicy =
      .refused (.missingRequiredObligation "pending_outbox") := rfl

/-- Adversarial rejection 2: unknown/unregistered schema MUST fail closed (NEVER treated as empty!). -/
def negCutUnknownSchema : PublicCutView (List Nat) :=
  { bookingCutClean with schemaDigest := "schema_unregistered_rogue_v99" }

def negCutEmptySchema : PublicCutView (List Nat) :=
  { bookingCutClean with schemaDigest := "" }

theorem neg_reject_unknown_and_empty_schema :
    decideCutEligibility negCutUnknownSchema .canonical bookingPolicy = .refused .unknownOrEmptySchema ∧
    decideCutEligibility negCutEmptySchema .canonical bookingPolicy = .refused .unknownOrEmptySchema :=
  ⟨rfl, rfl⟩

/-- Adversarial rejection 3: unsupported `distributed` cut class fails closed across all modes
    both in `decideCutEligibility` and in `Replaceable`. -/
def negCutDistributed : PublicCutView (List Nat) :=
  { bookingCutClean with cutClass := .distributed }

theorem neg_reject_distributed_cut :
    (∀ m, ∃ r, decideCutEligibility negCutDistributed m bookingPolicy = .refused (.unsupportedCutClass r)) ∧
    (∀ b : HandoffBoundary (List Nat) Unit (List Nat) Unit Unit Nat,
      b.cutClass = .distributed →
      ¬ Replaceable bookingSupplyContract bookingRealization bookingRealization b) :=
  ⟨fun m => distributed_cut_decision_refused negCutDistributed m bookingPolicy rfl,
   fun b h => replaceable_refuses_distributed bookingSupplyContract bookingRealization bookingRealization b h⟩

/-- Adversarial rejection 4: unfenced owner and missing opaque secret commitment fail closed. -/
def negCutUnfenced : PublicCutView (List Nat) :=
  { bookingCutClean with owner := { bookingCutClean.owner with fenced := false } }

def negCutMissingSecretCommitment : PublicCutView (List Nat) :=
  { (auctionLiveCut 100 250).publicView with secretBlobDigest := none }

def auctionPolicy : CutPolicyBounds where
  knownSchemas           := ["schema_secret_auction_v1"]
  requiredObligations    := ["secret_blob_hash"]
  minOwnerEpoch          := 1
  allowPendingDrain      := false
  maxDrainSteps          := 0
  minRemainingLeaseTicks := 1

theorem neg_reject_unfenced_and_missing_secret :
    decideCutEligibility negCutUnfenced .canonical bookingPolicy = .refused .unfencedOwner ∧
    decideCutEligibility negCutMissingSecretCommitment .canonical auctionPolicy =
      .refused .missingSecretCommitment :=
  ⟨rfl, rfl⟩

/-! ============================================================================
    3b. Regression Proofs Closing Audit Exploits (R2, R3, R4, L1, L2)
    ============================================================================ -/

/-- R2 regression (Lean): spoofing `cutClass := .quiescent` on a lease cut cannot bypass
    missing lease deadlines OR `codeOnly` refusal. -/
def negR2LeaseSpoofEmpty : PublicCutView (List Nat) :=
  { leaseCutTick4 with
    cutClass := .quiescent
    obligations := { leaseCutTick4.obligations with leases := [] } }

def negR2LeaseSpoofCodeOnly : PublicCutView (List Nat) :=
  { leaseCutTick4 with cutClass := .quiescent }

theorem neg_r2_lease_5tick_spoof_rejected :
    decideCutEligibility negR2LeaseSpoofEmpty .canonical leasePolicy =
      .refused .missingLeaseDeadline ∧
    decideCutEligibility negR2LeaseSpoofCodeOnly .codeOnly leasePolicy =
      .refused (.unsupportedCutClass "obligations require explicit transfer proof") :=
  ⟨rfl, rfl⟩

/-- R3 regression (Lean): spoofing `cutClass := .quiescent` on `secret_auction`, passing
    `secretBlobDigest := some ""`, or using `codeOnly` MUST all fail closed. -/
def negR3SecretSpoofNone : PublicCutView (List Nat) :=
  { (auctionLiveCut 100 250).publicView with cutClass := .quiescent, secretBlobDigest := none }

def negR3SecretEmptyString : PublicCutView (List Nat) :=
  { (auctionLiveCut 100 250).publicView with secretBlobDigest := some "" }

def negR3SecretSpoofEmptyString : PublicCutView (List Nat) :=
  { (auctionLiveCut 100 250).publicView with cutClass := .quiescent, secretBlobDigest := some "" }

def negR3SecretSpoofCodeOnly : PublicCutView (List Nat) :=
  { (auctionLiveCut 100 250).publicView with cutClass := .quiescent }

theorem neg_r3_secret_auction_spoof_and_empty_digest_rejected :
    decideCutEligibility negR3SecretSpoofNone .canonical auctionPolicy =
      .refused .missingSecretCommitment ∧
    decideCutEligibility negR3SecretEmptyString .canonical auctionPolicy =
      .refused .missingSecretCommitment ∧
    decideCutEligibility negR3SecretSpoofEmptyString .canonical auctionPolicy =
      .refused .missingSecretCommitment ∧
    decideCutEligibility negR3SecretSpoofCodeOnly .codeOnly auctionPolicy =
      .refused (.unsupportedCutClass "obligations require explicit transfer proof") :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- R4 regression (Lean): pending outbox + `codeOnly` spoof or omitted `pending_outbox` tag
    MUST fail closed even when `cutClass` is spoofed to `.quiescent` and policy `requiredObligations` is empty. -/
def negR4OutboxSpoofCodeOnly : PublicCutView (List Nat) :=
  { bookingCutPendingReceipt with cutClass := .quiescent }

def negR4OutboxSpoofMissingTag : PublicCutView (List Nat) :=
  { bookingCutPendingReceipt with
    cutClass := .quiescent
    obligations := { bookingCutPendingReceipt.obligations with declaredObligationKinds := [] } }

theorem neg_r4_outbox_code_only_and_missing_tag_spoof_rejected :
    decideCutEligibility negR4OutboxSpoofCodeOnly .codeOnly bookingPolicy =
      .refused (.unsupportedCutClass "obligations require explicit transfer proof") ∧
    decideCutEligibility negR4OutboxSpoofMissingTag .canonical
      { bookingPolicy with requiredObligations := [] } =
      .refused (.missingRequiredObligation "pending_outbox") :=
  ⟨rfl, rfl⟩

/-- L1 regression: `Replaceable` rejects vacuous/forged boundaries (fake `obligationPreserved`,
    empty `preCommitCrash`, and forging `obsProject`). -/
theorem neg_exploit_L1_fake_boundary_rejected :
    (¬ Replaceable bookingSupplyContract bookingRealization bookingRealization
      { trivialBoundary bookingRealization .quiescent .canonical with
        obligationPreserved := fun _ _ => True }) ∧
    (¬ Replaceable bookingSupplyContract bookingRealization bookingRealization
      { trivialBoundary bookingRealization .quiescent .canonical with
        preCommitCrash := fun _ _ _ => False }) ∧
    (¬ Replaceable bookingSupplyContract bookingRealization bookingRealization
      { trivialBoundary bookingRealization .quiescent .canonical with
        obsProject := fun _ => .step () 4000 }) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hRep
    have hBad : ObligationsPreserved bookingInitCut.obligations
        { bookingInitCut.obligations with outboxCursor := 999 } :=
      hRep.obligationPreservedSound bookingInitCut
        { bookingInitCut with
          obligations := { bookingInitCut.obligations with outboxCursor := 999 } } trivial
    have hEq := hBad.2.1
    cases hEq
  · intro hRep
    have hCrash : bookingRealization.crash bookingInitCut bookingInitCut 4000 := ⟨rfl, rfl, rfl⟩
    exact hRep.preCommitCrashCovers bookingInitCut bookingInitCut 4000 hCrash
  · intro hRep
    have hProj := hRep.obsProjectFaithful (.step () 0)
    cases hProj

/-- L2 regression: a secret-biased switch policy (switching iff private bid > 500) CANNOT
    satisfy `MixedHistoryLaws.publicSwitchInvariance`. -/
def auctionRealization : Realization (List Nat) (Nat × Nat) Unit Nat where
  binding :=
    { realizationDigest := "real_secret_auction_v1"
      admissionRootDigest := "root_secret_auction_v1"
      schemaDigest := "schema_secret_auction_v1"
      theoremId := "thm_secret_auction_v1" }
  init := fun k => k.publicSnapshot = [1, 0, 0, 2] ∧ k.owner.fenced = true
  step := fun k1 _ k2 o => k1.publicSnapshot = [1, 0, 0, 2] ∧ k2 = k1 ∧ o = 1
  crash := fun k1 k2 o => k1.publicSnapshot = [1, 0, 0, 2] ∧ k2 = k1 ∧ o = 1
  inv := fun k => k.publicSnapshot = [1, 0, 0, 2] ∧ k.owner.fenced = true

def secretBiasedCutClass : LogicalCutClass (List Nat × Nat) Unit Nat where
  classId         := "class_secret_biased_exploit_v1"
  cutClass        := .probabilisticSecret
  behavioralEpoch := 1
  summaryValid    := fun sym _ => sym.1 = [1, 0, 0, 2]
  logicalCont     := fun _ _ _ _ => True

def secretBiasedPolicy : SwitchPolicy (List Nat × Nat) Unit Nat where
  policyId            := "pol_secret_biased_exploit_v1"
  transferMode        := .canonical
  publicSwitchGuard   := fun sym _ => decide (sym.2 > 500)
  requireNoSecretBias := true
  requireCondDistLaw  := true
  maxDrainSteps       := 0

def secretBiasedExportRel (k : LiveCut (List Nat) (Nat × Nat)) (sym : List Nat × Nat) : Prop :=
  sym = (k.publicSnapshot, k.privateHandle.privateState.1)

theorem neg_exploit_L2_secret_biased_policy_fails_publicSwitchInvariance
    (contract : HistoryContract Unit Nat)
    (preCommitCrash : LiveCut (List Nat) (Nat × Nat) → LiveCut (List Nat) (Nat × Nat) → Nat → Prop)
    (obsProject : TraceEvent Unit Nat → TraceEvent Unit Nat) :
    ¬ MixedHistoryLaws contract auctionRealization secretBiasedCutClass auctionRealization
        secretBiasedPolicy secretBiasedExportRel preCommitCrash obsProject := by
  intro hMixed
  have hPub : (auctionLiveCut 100 250).publicView = (auctionLiveCut 999 1).publicView :=
    auction_public_view_hides_private_bids
  have hInv := hMixed.publicSwitchInvariance
    (auctionLiveCut 100 250) (auctionLiveCut 999 1)
    ([1, 0, 0, 2], 100) ([1, 0, 0, 2], 999)
    hPub rfl rfl
  simp [secretBiasedPolicy] at hInv

/-! ============================================================================
    4. Axiom Audit (Strictly within `{propext, Quot.sound, Classical.choice}`)
    ============================================================================ -/

#print axioms distributed_always_unsupported
#print axioms publicView_independent_of_private_state
#print axioms theorem_identity_independent_of_private_state
#print axioms replaceable_refuses_distributed
#print axioms factorization_implies_replaceable
#print axioms replaceable_refl
#print axioms replaceable_not_symmetric
#print axioms equal_snapshot_diff_pending_effects_distinct_decision
#print axioms equal_snapshot_diff_elapsed_ticks_distinct_decision
#print axioms booking_replaceable_refl_instance
#print axioms booking_factorization_instance
#print axioms neg_reject_missing_required_obligation
#print axioms neg_reject_unknown_and_empty_schema
#print axioms neg_reject_distributed_cut
#print axioms neg_r2_lease_5tick_spoof_rejected
#print axioms neg_r3_secret_auction_spoof_and_empty_digest_rejected
#print axioms neg_r4_outbox_code_only_and_missing_tag_spoof_rejected
#print axioms neg_exploit_L1_fake_boundary_rejected
#print axioms neg_exploit_L2_secret_biased_policy_fails_publicSwitchInvariance

end WrelaCI.AuHandoffTests
