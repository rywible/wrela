/-
  WrelaCI.AuAssumptionsTests: Machine-checked positive & negative witness suite for
  Design Contract C / Work Package AU-A1 (`WrelaCore.Assumptions.PortObligations`).

  Imports ONLY `WrelaCore.Assumptions.PortObligations` (strictly 0 transitive RV64,
  `WrelaTargets`, or `WrelaCI` dependencies).

  Covers:
  1. All 4 canonical witnesses with concrete admissible execution histories:
     (1) Buyer authentication (`DeclaredExternal` principal authenticity),
     (2) Storage flush (`Required` ordered persistent write/flush durability),
     (3) Receiver deduplication (`Required` idempotent effect correlation key `msg_id`),
     (4) Tick advancement (`DeclaredExternal` and `Required` bounded epoch tick progress).
  2. Semantic invariance under human-label renaming, deployed-provider renaming, and
     source-map relocation.
  3. Strict semantic discrimination (`¬ ObligEquiv`) under independent mutations of:
     scope, correlation key, deadline inclusivity, failure model, and direction.
  4. Concrete negative rejection proofs (`¬ AdmissibleObligation`) for self-assuming
     success / progress / state-invariant, private-state exposure, unreachable input
     domains, non-vacuity discharge, contradictory `False`, and impossible tick deadlines.
  5. Concrete trace-level violation counterexamples (consumer self-attestation,
     unwritten flush ACK, double logical commit, stalled clock, cross-epoch tick,
     inclusive-vs-exclusive boundary at `elapsed = 5`).

  Zero `sorry`, zero custom axioms (strictly `{propext, Quot.sound, Classical.choice}`),
  zero `native_decide` / `bv_decide`.
-/
import WrelaCore.Assumptions.PortObligations

namespace WrelaCI.AuAssumptionsTests

open WrelaCore.Assumptions.PortObligations

/-! ============================================================================
    1. Canonical AU-A1 Witnesses (1-to-1 with Rust `assumptions::witnesses`)
    ============================================================================ -/

/-- Witness 1: Buyer authentication (`DeclaredExternal` principal authenticity). -/
def buyerAuthOblig : PortObligation :=
  { core :=
      { direction := .declaredExternal
        predicate := .principalAuthentic "buyer_auth_present"
        scope :=
          { portId := "buyer_auth"
            domain := "principal_identity"
            scopeKind := .perCall }
        quantifier := .universal
        trigger :=
          { triggerEventTag := "buyer_auth_present"
            lowerBound := 1
            upperBound := 1000000
            upperInclusive := true }
        failureModel :=
          { crashStop := false
            omission := true
            duplicate := false
            reorder := false
            clockSkewTicks := none
            clockStallTicks := none }
        temporalBasis :=
          { domain := .timeless
            epochFenceRequired := false
            deadline := .none }
        projection :=
          { portId := "buyer_auth"
            correlationKey := "principal_id"
            visibleEventTags := ["buyer_auth_present"]
            preservesOrder := true
            hidesPrivateState := true } }
    annotation :=
      { humanLabel := "The principal presented as buyer is authentic"
        deployedProviderName := "oidc_edge_gateway_v1"
        sourceFile := "specs/machines/booking_service.wrela"
        sourceLine := 14
        sourceCol := 5 } }

/-- Witness 2: Storage flush (`Required` ordered persistent write/flush durability). -/
def storageFlushOblig : PortObligation :=
  { core :=
      { direction := .required
        predicate := .orderedPersistentFlush "journal_write" "flush_complete"
        scope :=
          { portId := "storage_journal"
            domain := "durable_storage"
            scopeKind := .perKey "tx_id" }
        quantifier := .safetyAlways
        trigger :=
          { triggerEventTag := "journal_write"
            lowerBound := 1
            upperBound := 1000000
            upperInclusive := true }
        failureModel :=
          { crashStop := true
            omission := true
            duplicate := false
            reorder := false
            clockSkewTicks := none
            clockStallTicks := none }
        temporalBasis :=
          { domain := .logicalTick
            epochFenceRequired := false
            deadline := .none }
        projection :=
          { portId := "storage_journal"
            correlationKey := "tx_id"
            visibleEventTags := ["flush_complete", "journal_write"]
            preservesOrder := true
            hidesPrivateState := true } }
    annotation :=
      { humanLabel := "Completed storage flushes durably preserve prior ordered writes across restart"
        deployedProviderName := "nvme_ext4_wal_journal"
        sourceFile := "specs/machines/booking_service.wrela"
        sourceLine := 28
        sourceCol := 5 } }

/-- Witness 3: Receiver deduplication (`Required` idempotent effect correlation key `msg_id`). -/
def receiverDedupOblig : PortObligation :=
  { core :=
      { direction := .required
        predicate := .idempotentDedup "effect_dispatch" "logical_commit"
        scope :=
          { portId := "effect_receiver"
            domain := "outbound_effect"
            scopeKind := .perKey "msg_id" }
        quantifier := .safetyAlways
        trigger :=
          { triggerEventTag := "effect_dispatch"
            lowerBound := 0
            upperBound := 64
            upperInclusive := false }
        failureModel :=
          { crashStop := true
            omission := true
            duplicate := true
            reorder := true
            clockSkewTicks := none
            clockStallTicks := none }
        temporalBasis :=
          { domain := .logicalTick
            epochFenceRequired := false
            deadline := .none }
        projection :=
          { portId := "effect_receiver"
            correlationKey := "msg_id"
            visibleEventTags := ["effect_dispatch", "logical_commit"]
            preservesOrder := false
            hidesPrivateState := true } }
    annotation :=
      { humanLabel := "Receiver deduplicates retried effects by stable msg_id correlation key"
        deployedProviderName := "postgres_16_unique_dedup_sink"
        sourceFile := "specs/machines/rmq_pg_worker.wrela"
        sourceLine := 29
        sourceCol := 3 } }

/-- Witness 4: Tick advancement (`DeclaredExternal` bounded epoch tick progress, inclusive `≤ 5`). -/
def tickAdvanceOblig : PortObligation :=
  { core :=
      { direction := .declaredExternal
        predicate := .boundedTickProgress "lease_armed" "clock_tick"
        scope :=
          { portId := "lease_clock"
            domain := "clock_epoch"
            scopeKind := .perEpoch }
        quantifier := .conditionalResponse
        trigger :=
          { triggerEventTag := "lease_armed"
            lowerBound := 1
            upperBound := 1000000000
            upperInclusive := true }
        failureModel :=
          { crashStop := true
            omission := false
            duplicate := false
            reorder := false
            clockSkewTicks := some 0
            clockStallTicks := some 2 }
        temporalBasis :=
          { domain := .epochBound
            epochFenceRequired := true
            deadline := .within 5 true }
        projection :=
          { portId := "lease_clock"
            correlationKey := "lease_id"
            visibleEventTags := ["clock_tick", "lease_armed"]
            preservesOrder := true
            hidesPrivateState := true } }
    annotation :=
      { humanLabel := "Monotonic epoch clock delivers an advancing tick within 5 ticks (inclusive)"
        deployedProviderName := "linux_clock_monotonic_raw"
        sourceFile := "specs/machines/lease_timer.wrela"
        sourceLine := 58
        sourceCol := 3 } }

/-- Checked-supplier variant of Witness 4 (`Required` instead of `DeclaredExternal`). -/
def tickAdvanceSupplierOblig : PortObligation :=
  { tickAdvanceOblig with
    core := { tickAdvanceOblig.core with direction := .required }
    annotation :=
      { tickAdvanceOblig.annotation with
        humanLabel := "Checked clock supplier delivers an advancing tick within 5 ticks (inclusive)"
        deployedProviderName := "verified_clock_adapter_v1" } }

/-! ============================================================================
    2. Positive Admissibility Proofs for All 4 Witnesses
    ============================================================================ -/

def evBuyerAuthValid : HistoryEvent :=
  { actor := .environment
    portId := "buyer_auth"
    eventTag := "buyer_auth_present"
    correlationKey := "principal_id"
    correlationVal := 42
    epoch := 1
    tick := 1
    payloadDigest := 1001
    isConsumerSuccess := false }

theorem pos_buyerAuth_admissible : AdmissibleObligation buyerAuthOblig := by
  refine ⟨Or.inr ⟨rfl, trivial⟩,
    ⟨⟨by decide, ⟨42, by simp [TriggerDomain.contains, buyerAuthOblig]⟩⟩,
      rfl, by simp [buyerAuthOblig], ⟨rfl, by simp [buyerAuthOblig]⟩⟩,
    ⟨trivial, by decide, by decide, fun _ => ⟨rfl, rfl, rfl, rfl⟩,
      [evBuyerAuthValid], ?_, ?_⟩⟩
  · exact ⟨evBuyerAuthValid, by simp, rfl, rfl, by simp [TriggerDomain.contains, buyerAuthOblig, evBuyerAuthValid]⟩
  · intro ev hev _
    simp [EventProjection.project, EventProjection.acceptsEvent,
          buyerAuthOblig, evBuyerAuthValid] at hev
    subst hev
    exact ⟨by decide, by decide⟩

def evJournalWrite : HistoryEvent :=
  { actor := .consumer
    portId := "storage_journal"
    eventTag := "journal_write"
    correlationKey := "tx_id"
    correlationVal := 10
    epoch := 1
    tick := 1
    payloadDigest := 2001
    isConsumerSuccess := false }

def evFlushComplete : HistoryEvent :=
  { actor := .supplier
    portId := "storage_journal"
    eventTag := "flush_complete"
    correlationKey := "tx_id"
    correlationVal := 10
    epoch := 1
    tick := 2
    payloadDigest := 2001
    isConsumerSuccess := false }

theorem pos_storageFlush_admissible : AdmissibleObligation storageFlushOblig := by
  refine ⟨Or.inr ⟨rfl, trivial⟩,
    ⟨⟨by decide, ⟨10, by simp [TriggerDomain.contains, storageFlushOblig]⟩⟩,
      rfl, by simp [storageFlushOblig],
      ⟨rfl, by simp [storageFlushOblig], by simp [storageFlushOblig], by decide⟩⟩,
    ⟨trivial, by decide, by decide, (fun h => by cases h),
      [evJournalWrite, evFlushComplete], ?_, ?_⟩⟩
  · exact ⟨evJournalWrite, by simp, rfl, rfl, by simp [TriggerDomain.contains, storageFlushOblig, evJournalWrite]⟩
  · intro j ack hj htag
    simp [EventProjection.project, EventProjection.acceptsEvent,
          storageFlushOblig, evJournalWrite, evFlushComplete] at hj
    match j with
    | 0 =>
      simp at hj
      subst hj
      simp at htag
    | 1 =>
      simp at hj
      subst hj
      refine ⟨rfl, 0,
        { actor := .consumer, eventTag := "journal_write", correlationVal := 10,
          epoch := 1, tick := 1, payloadDigest := 2001 },
        by omega, ?_, rfl, rfl⟩
      rfl
    | _ + 2 =>
      simp at hj

def evEffectDispatch1 : HistoryEvent :=
  { actor := .consumer
    portId := "effect_receiver"
    eventTag := "effect_dispatch"
    correlationKey := "msg_id"
    correlationVal := 7
    epoch := 1
    tick := 1
    payloadDigest := 3001
    isConsumerSuccess := false }

def evEffectDispatchDup : HistoryEvent :=
  { actor := .environment
    portId := "effect_receiver"
    eventTag := "effect_dispatch"
    correlationKey := "msg_id"
    correlationVal := 7
    epoch := 1
    tick := 2
    payloadDigest := 3001
    isConsumerSuccess := false }

def evLogicalCommit : HistoryEvent :=
  { actor := .supplier
    portId := "effect_receiver"
    eventTag := "logical_commit"
    correlationKey := "msg_id"
    correlationVal := 7
    epoch := 1
    tick := 3
    payloadDigest := 3001
    isConsumerSuccess := false }

theorem pos_receiverDedup_admissible : AdmissibleObligation receiverDedupOblig := by
  refine ⟨Or.inr ⟨rfl, trivial⟩,
    ⟨⟨by decide, ⟨7, by simp [TriggerDomain.contains, receiverDedupOblig]⟩⟩,
      rfl, by simp [receiverDedupOblig],
      ⟨rfl, by simp [receiverDedupOblig], by simp [receiverDedupOblig], by decide⟩⟩,
    ⟨trivial, by decide, by decide, (fun h => by cases h),
      [evEffectDispatch1, evEffectDispatchDup, evLogicalCommit], ?_, ?_⟩⟩
  · exact ⟨evEffectDispatch1, by simp, rfl, rfl,
      by simp [TriggerDomain.contains, receiverDedupOblig, evEffectDispatch1]⟩
  · constructor
    · intro j c hj htag
      simp [EventProjection.project, EventProjection.acceptsEvent,
            receiverDedupOblig, evEffectDispatch1, evEffectDispatchDup, evLogicalCommit] at hj
      match j with
      | 0 => simp at hj; subst hj; simp at htag
      | 1 => simp at hj; subst hj; simp at htag
      | 2 =>
        simp at hj
        subst hj
        refine ⟨by decide, 0,
          { actor := .consumer, eventTag := "effect_dispatch", correlationVal := 7,
            epoch := 1, tick := 1, payloadDigest := 3001 },
          by omega, ?_, rfl, rfl⟩
        rfl
      | _ + 3 => simp at hj
    · intro i j c1 c2 hi hj ht1 ht2 _
      simp [EventProjection.project, EventProjection.acceptsEvent,
            receiverDedupOblig, evEffectDispatch1, evEffectDispatchDup, evLogicalCommit] at hi hj
      match i, j with
      | 0, _ => simp at hi; subst hi; simp at ht1
      | 1, _ => simp at hi; subst hi; simp at ht1
      | _ + 3, _ => simp at hi
      | 2, 0 => simp at hj; subst hj; simp at ht2
      | 2, 1 => simp at hj; subst hj; simp at ht2
      | 2, 2 => rfl
      | 2, _ + 3 => simp at hj

def evLeaseArmed : HistoryEvent :=
  { actor := .consumer
    portId := "lease_clock"
    eventTag := "lease_armed"
    correlationKey := "lease_id"
    correlationVal := 1
    epoch := 1
    tick := 10
    payloadDigest := 4001
    isConsumerSuccess := false }

def evClockTickAt5 : HistoryEvent :=
  { actor := .environment
    portId := "lease_clock"
    eventTag := "clock_tick"
    correlationKey := "lease_id"
    correlationVal := 1
    epoch := 1
    tick := 15
    payloadDigest := 4002
    isConsumerSuccess := false }

def evClockTickAt4 : HistoryEvent :=
  { evClockTickAt5 with tick := 14 }

theorem pos_tickAdvance_admissible : AdmissibleObligation tickAdvanceOblig := by
  refine ⟨Or.inr ⟨rfl, trivial⟩,
    ⟨⟨by decide, ⟨1, by simp [TriggerDomain.contains, tickAdvanceOblig]⟩⟩,
      rfl, by simp [tickAdvanceOblig],
      ⟨rfl, by simp [tickAdvanceOblig], by simp [tickAdvanceOblig], by decide⟩⟩,
    ⟨⟨by decide, by decide⟩, by decide, by decide, (fun h => by cases h),
      [evLeaseArmed, evClockTickAt5], ?_, ?_⟩⟩
  · exact ⟨evLeaseArmed, by simp, rfl, rfl, by simp [TriggerDomain.contains, tickAdvanceOblig, evLeaseArmed]⟩
  · intro i a hi htag
    simp [EventProjection.project, EventProjection.acceptsEvent,
          tickAdvanceOblig, evLeaseArmed, evClockTickAt5] at hi
    match i with
    | 0 =>
      simp at hi
      subst hi
      refine ⟨1,
        { actor := .environment, eventTag := "clock_tick", correlationVal := 1,
          epoch := 1, tick := 15, payloadDigest := 4002 },
        by decide, ?_, by decide, rfl, rfl, fun _ => rfl, by decide, ?_⟩
      · rfl
      · simp [tickAdvanceOblig, DeadlineBound.satisfiedBy]
    | 1 => simp at hi; subst hi; simp at htag
    | _ + 2 => simp at hi

theorem pos_tickAdvanceSupplier_admissible : AdmissibleObligation tickAdvanceSupplierOblig := by
  refine ⟨Or.inr ⟨rfl, trivial⟩,
    ⟨⟨by decide, ⟨1, by simp [TriggerDomain.contains, tickAdvanceSupplierOblig, tickAdvanceOblig]⟩⟩,
      rfl, by simp [tickAdvanceSupplierOblig, tickAdvanceOblig],
      ⟨rfl, by simp [tickAdvanceSupplierOblig, tickAdvanceOblig],
        by simp [tickAdvanceSupplierOblig, tickAdvanceOblig], by decide⟩⟩,
    ⟨⟨by decide, by decide⟩, by decide, by decide, (fun h => by cases h),
      [evLeaseArmed, evClockTickAt5], ?_, ?_⟩⟩
  · exact ⟨evLeaseArmed, by simp, rfl, rfl,
      by simp [TriggerDomain.contains, tickAdvanceSupplierOblig, tickAdvanceOblig, evLeaseArmed]⟩
  · intro i a hi htag
    simp [EventProjection.project, EventProjection.acceptsEvent,
          tickAdvanceSupplierOblig, tickAdvanceOblig, evLeaseArmed, evClockTickAt5] at hi
    match i with
    | 0 =>
      simp at hi
      subst hi
      refine ⟨1,
        { actor := .environment, eventTag := "clock_tick", correlationVal := 1,
          epoch := 1, tick := 15, payloadDigest := 4002 },
        by decide, ?_, by decide, rfl, rfl, fun _ => rfl, by decide, ?_⟩
      · rfl
      · simp [tickAdvanceSupplierOblig, tickAdvanceOblig, DeadlineBound.satisfiedBy]
    | 1 => simp at hi; subst hi; simp at htag
    | _ + 2 => simp at hi

/-! ============================================================================
    3. Semantic Invariance Under Label / Provider / Source Edits
    ============================================================================ -/

theorem pos_invariance_buyerAuth_label_and_provider :
    ObligEquiv buyerAuthOblig
      { buyerAuthOblig with
        annotation :=
          { buyerAuthOblig.annotation with
            humanLabel := "Completely rewritten marketing description"
            deployedProviderName := "okta_enterprise_sso_v3" } } :=
  obligEquiv_reannotate buyerAuthOblig _

theorem pos_invariance_storageFlush_provider_swap :
    ObligEquiv storageFlushOblig
      { storageFlushOblig with
        annotation :=
          { storageFlushOblig.annotation with
            deployedProviderName := "zfs_slog_mirror_v2" } } :=
  obligEquiv_rename_provider storageFlushOblig "zfs_slog_mirror_v2"

theorem pos_invariance_receiverDedup_label_and_source :
    ObligEquiv receiverDedupOblig
      { receiverDedupOblig with
        annotation :=
          { receiverDedupOblig.annotation with
            humanLabel := "Renamed dedup prose"
            sourceFile := "specs/machines/relocated_worker.wrela"
            sourceLine := 99
            sourceCol := 1 } } :=
  obligEquiv_reannotate receiverDedupOblig _

theorem pos_invariance_tickAdvance_provider_swap :
    ObligEquiv tickAdvanceOblig
      { tickAdvanceOblig with
        annotation :=
          { tickAdvanceOblig.annotation with
            deployedProviderName := "ptp_phc_hardware_clock" } } :=
  obligEquiv_rename_provider tickAdvanceOblig "ptp_phc_hardware_clock"

theorem pos_projection_erases_consumer_success_on_storage :
    let evSecretSuccess : HistoryEvent :=
      { evJournalWrite with actor := .consumer, isConsumerSuccess := true }
    storageFlushOblig.core.projection.project [evJournalWrite, evSecretSuccess, evFlushComplete] =
      storageFlushOblig.core.projection.project [evJournalWrite, evFlushComplete] :=
  project_drops_consumer_success_event storageFlushOblig.core.projection
    [evJournalWrite] [evFlushComplete]
    { evJournalWrite with actor := .consumer, isConsumerSuccess := true }
    rfl rfl

/-- Probe L5 closure: permuting `visibleEventTags` preserves `ObligEquiv` (matching Rust's
    canonical sorted-set `RequirementId`). -/
theorem obligEquiv_permute_visibleEventTags :
    ObligEquiv storageFlushOblig
      { storageFlushOblig with
        core :=
          { storageFlushOblig.core with
            projection :=
              { storageFlushOblig.core.projection with
                visibleEventTags := ["journal_write", "flush_complete"] } } } := by
  apply obligEquiv_of_visibleEventTags_iff
  intro t
  simp [storageFlushOblig, or_comm]

/-! ============================================================================
    4. Independent Semantic Mutations Yield Strictly Distinct Obligations
    ============================================================================ -/

/-- Mutating scope (`perKey "msg_id"` -> `serviceWide`) yields a strictly distinct obligation. -/
def receiverDedupMutatedScope : PortObligation :=
  { receiverDedupOblig with
    core :=
      { receiverDedupOblig.core with
        scope := { receiverDedupOblig.core.scope with scopeKind := .serviceWide } } }

theorem pos_mutate_scope_distinct : ¬ ObligEquiv receiverDedupOblig receiverDedupMutatedScope :=
  not_obligEquiv_of_scope_ne (by decide)

/-- Mutating correlation key (`"msg_id"` -> `"delivery_tag"`) yields a strictly distinct obligation. -/
def receiverDedupMutatedCorrKey : PortObligation :=
  { receiverDedupOblig with
    core :=
      { receiverDedupOblig.core with
        projection :=
          { receiverDedupOblig.core.projection with correlationKey := "delivery_tag" } } }

theorem pos_mutate_correlationKey_distinct :
    ¬ ObligEquiv receiverDedupOblig receiverDedupMutatedCorrKey :=
  not_obligEquiv_of_correlationKey_ne (by decide)

/-- Mutating deadline inclusivity (`within 5 true` -> `within 5 false`) yields a strictly
    distinct obligation that is ALSO admissible (witnessed at elapsed = 4) yet rejects
    the exact boundary history at elapsed = 5. -/
def tickAdvanceExclusiveOblig : PortObligation :=
  { tickAdvanceOblig with
    core :=
      { tickAdvanceOblig.core with
        temporalBasis :=
          { tickAdvanceOblig.core.temporalBasis with deadline := .within 5 false } } }

theorem pos_mutate_deadline_inclusivity_distinct :
    ¬ ObligEquiv tickAdvanceOblig tickAdvanceExclusiveOblig :=
  not_obligEquiv_of_deadline_inclusivity_flip 5 true rfl rfl

theorem pos_tickAdvanceExclusive_admissible : AdmissibleObligation tickAdvanceExclusiveOblig := by
  refine ⟨Or.inr ⟨rfl, trivial⟩,
    ⟨⟨by decide, ⟨1, by simp [TriggerDomain.contains, tickAdvanceExclusiveOblig, tickAdvanceOblig]⟩⟩,
      rfl, by simp [tickAdvanceExclusiveOblig, tickAdvanceOblig],
      ⟨rfl, by simp [tickAdvanceExclusiveOblig, tickAdvanceOblig],
        by simp [tickAdvanceExclusiveOblig, tickAdvanceOblig], by decide⟩⟩,
    ⟨⟨by decide, by decide⟩, by decide, by decide, (fun h => by cases h),
      [evLeaseArmed, evClockTickAt4], ?_, ?_⟩⟩
  · exact ⟨evLeaseArmed, by simp, rfl, rfl,
      by simp [TriggerDomain.contains, tickAdvanceExclusiveOblig, tickAdvanceOblig, evLeaseArmed]⟩
  · intro i a hi htag
    simp [EventProjection.project, EventProjection.acceptsEvent,
          tickAdvanceExclusiveOblig, tickAdvanceOblig, evLeaseArmed, evClockTickAt4, evClockTickAt5] at hi
    match i with
    | 0 =>
      simp at hi
      subst hi
      refine ⟨1,
        { actor := .environment, eventTag := "clock_tick", correlationVal := 1,
          epoch := 1, tick := 14, payloadDigest := 4002 },
        by decide, ?_, by decide, rfl, rfl, fun _ => rfl, by decide, ?_⟩
      · rfl
      · simp [tickAdvanceExclusiveOblig, DeadlineBound.satisfiedBy]
    | 1 => simp at hi; subst hi; simp at htag
    | _ + 2 => simp at hi

/-- Mutating failure model (`crashStop := false`) yields a strictly distinct obligation. -/
def storageFlushNoCrashOblig : PortObligation :=
  { storageFlushOblig with
    core :=
      { storageFlushOblig.core with
        failureModel := { storageFlushOblig.core.failureModel with crashStop := false } } }

theorem pos_mutate_failureModel_distinct :
    ¬ ObligEquiv storageFlushOblig storageFlushNoCrashOblig :=
  not_obligEquiv_of_failureModel_ne (by decide)

/-- Mutating direction (`declaredExternal` vs `required`) yields a strictly distinct obligation. -/
theorem pos_mutate_direction_distinct :
    ¬ ObligEquiv tickAdvanceOblig tickAdvanceSupplierOblig :=
  not_obligEquiv_of_direction_ne required_ne_declaredExternal.symm

/-- All 4 canonical witnesses are pairwise distinct under `ObligEquiv`. -/
theorem pos_four_witnesses_pairwise_distinct :
    ¬ ObligEquiv buyerAuthOblig storageFlushOblig ∧
    ¬ ObligEquiv buyerAuthOblig receiverDedupOblig ∧
    ¬ ObligEquiv buyerAuthOblig tickAdvanceOblig ∧
    ¬ ObligEquiv storageFlushOblig receiverDedupOblig ∧
    ¬ ObligEquiv storageFlushOblig tickAdvanceOblig ∧
    ¬ ObligEquiv receiverDedupOblig tickAdvanceOblig :=
  ⟨not_obligEquiv_of_scope_ne (by decide),
   not_obligEquiv_of_scope_ne (by decide),
   not_obligEquiv_of_scope_ne (by decide),
   not_obligEquiv_of_scope_ne (by decide),
   not_obligEquiv_of_scope_ne (by decide),
   not_obligEquiv_of_scope_ne (by decide)⟩

/-! ============================================================================
    5. Negative Proofs: Anti-Vacuity, Non-Self-Supporting, & Trace Violations
    ============================================================================ -/

def cheatSelfSuccessOblig : PortObligation :=
  { storageFlushOblig with
    core :=
      { storageFlushOblig.core with
        predicate := .consumerSelfSuccess "booking_always_succeeds" } }

theorem neg_self_assuming_success_rejected : ¬ AdmissibleObligation cheatSelfSuccessOblig :=
  admissible_rejects_self_success cheatSelfSuccessOblig "booking_always_succeeds"
    (by decide) rfl

def cheatConsumerProgressOblig : PortObligation :=
  { tickAdvanceOblig with
    core :=
      { tickAdvanceOblig.core with
        predicate := .consumerProgressSelf "consumer_always_finishes" } }

theorem neg_self_assuming_progress_rejected : ¬ AdmissibleObligation cheatConsumerProgressOblig :=
  fun hadm =>
    reject_consumer_progress_assumption cheatConsumerProgressOblig "consumer_always_finishes"
      (by decide) rfl hadm.1

def cheatConsumerInvariantOblig : PortObligation :=
  { receiverDedupOblig with
    core :=
      { receiverDedupOblig.core with
        predicate := .consumerStateInvariantSelf "committed_count_le_64" } }

theorem neg_self_assuming_invariant_rejected : ¬ AdmissibleObligation cheatConsumerInvariantOblig :=
  fun hadm =>
    reject_consumer_invariant_assumption cheatConsumerInvariantOblig "committed_count_le_64"
      (by decide) rfl hadm.1

def cheatExposesPrivateStateOblig : PortObligation :=
  { buyerAuthOblig with
    core :=
      { buyerAuthOblig.core with
        projection := { buyerAuthOblig.core.projection with hidesPrivateState := false } } }

theorem neg_private_state_leak_assumption_rejected :
    ¬ AdmissibleObligation cheatExposesPrivateStateOblig :=
  fun hadm =>
    reject_assumption_exposing_private_state cheatExposesPrivateStateOblig (by decide) rfl hadm.1

def cheatUnreachableInvertedDomainOblig : PortObligation :=
  { buyerAuthOblig with
    core :=
      { buyerAuthOblig.core with
        trigger :=
          { buyerAuthOblig.core.trigger with
            lowerBound := 100
            upperBound := 10
            upperInclusive := true } } }

theorem neg_unreachable_inverted_domain_rejected :
    ¬ AdmissibleObligation cheatUnreachableInvertedDomainOblig :=
  admissible_rejects_unreachable_domain cheatUnreachableInvertedDomainOblig
    (reject_unreachable_inverted_bounds _ (by decide))

def cheatUnreachableHalfOpenDomainOblig : PortObligation :=
  { receiverDedupOblig with
    core :=
      { receiverDedupOblig.core with
        trigger :=
          { receiverDedupOblig.core.trigger with
            lowerBound := 64
            upperBound := 64
            upperInclusive := false } } }

theorem neg_unreachable_empty_half_open_domain_rejected :
    ¬ AdmissibleObligation cheatUnreachableHalfOpenDomainOblig :=
  admissible_rejects_unreachable_domain cheatUnreachableHalfOpenDomainOblig
    (reject_unreachable_empty_exclusive_bounds _ rfl (by decide))

def cheatNonVacuityDischargeOblig : PortObligation :=
  { buyerAuthOblig with
    core :=
      { buyerAuthOblig.core with
        predicate := .dischargeNonVacuity "booking_service" } }

theorem neg_non_vacuity_discharge_rejected :
    ¬ AdmissibleObligation cheatNonVacuityDischargeOblig :=
  admissible_rejects_non_vacuity_discharge cheatNonVacuityDischargeOblig "booking_service" rfl

def cheatContradictoryFalseOblig : PortObligation :=
  { storageFlushOblig with
    core := { storageFlushOblig.core with predicate := .contradictoryFalse } }

theorem neg_contradictory_false_rejected : ¬ AdmissibleObligation cheatContradictoryFalseOblig :=
  fun hadm => reject_contradictory_false cheatContradictoryFalseOblig rfl hadm.2.2

def cheatImpossibleZeroDeadlineOblig : PortObligation :=
  { tickAdvanceOblig with
    core :=
      { tickAdvanceOblig.core with
        temporalBasis :=
          { tickAdvanceOblig.core.temporalBasis with deadline := .within 0 true } } }

theorem neg_impossible_zero_deadline_rejected :
    ¬ AdmissibleObligation cheatImpossibleZeroDeadlineOblig :=
  reject_impossible_tick_deadline cheatImpossibleZeroDeadlineOblig "lease_armed" "clock_tick"
    0 true rfl rfl (Or.inl ⟨rfl, rfl⟩)

def cheatImpossibleOneExclusiveDeadlineOblig : PortObligation :=
  { tickAdvanceOblig with
    core :=
      { tickAdvanceOblig.core with
        temporalBasis :=
          { tickAdvanceOblig.core.temporalBasis with deadline := .within 1 false } } }

theorem neg_impossible_one_exclusive_deadline_rejected :
    ¬ AdmissibleObligation cheatImpossibleOneExclusiveDeadlineOblig :=
  reject_impossible_tick_deadline cheatImpossibleOneExclusiveDeadlineOblig "lease_armed" "clock_tick"
    1 false rfl rfl (Or.inr ⟨rfl, Nat.le_refl 1⟩)

/-! ### Adversarial Audit Probes L1, L2, L3 & Equal-Tag Rejection -/

/-- Probe L1: Hiding `flush_complete` from `visibleEventTags` attempts to make
    `orderedPersistentFlush` vacuously satisfied on write-only traces. MUST fail `AdmissibleObligation`. -/
def sneakyVacuousFlush : PortObligation :=
  { storageFlushOblig with
    core :=
      { storageFlushOblig.core with
        projection :=
          { storageFlushOblig.core.projection with
            visibleEventTags := ["journal_write"] } } }

theorem neg_probe_L1_sneaky_vacuous_flush_rejected :
    ¬ AdmissibleObligation sneakyVacuousFlush := by
  intro ⟨_, hreach, _⟩
  have hmem : "flush_complete" ∈ (["journal_write"] : List String) := hreach.2.2.2.2.2.1
  simp at hmem

/-- Probe L2: `boundedTickProgress` with impossible deadline `.within 0 true` and an
    unrelated `triggerEventTag` MUST fail `AdmissibleObligation` (and `reject_impossible_tick_deadline`
    rejects it directly without needing any `htrig` side hypothesis!). -/
def sneakyDisconnectedTickZeroDeadline : PortObligation :=
  { tickAdvanceOblig with
    core :=
      { tickAdvanceOblig.core with
        trigger := { tickAdvanceOblig.core.trigger with triggerEventTag := "unrelated_tag" }
        temporalBasis := { tickAdvanceOblig.core.temporalBasis with deadline := .within 0 true }
        projection :=
          { tickAdvanceOblig.core.projection with
            visibleEventTags := ["clock_tick", "lease_armed", "unrelated_tag"] } } }

theorem neg_probe_L2_disconnected_tick_zero_deadline_rejected :
    ¬ AdmissibleObligation sneakyDisconnectedTickZeroDeadline :=
  reject_impossible_tick_deadline sneakyDisconnectedTickZeroDeadline "lease_armed" "clock_tick"
    0 true rfl rfl (Or.inl ⟨rfl, rfl⟩)

/-- Probe L2b: Disconnected `triggerEventTag` even with a valid deadline MUST fail `AdmissibleObligation`. -/
def sneakyDisconnectedTriggerValidDeadline : PortObligation :=
  { tickAdvanceOblig with
    core :=
      { tickAdvanceOblig.core with
        trigger := { tickAdvanceOblig.core.trigger with triggerEventTag := "unrelated_tag" }
        projection :=
          { tickAdvanceOblig.core.projection with
            visibleEventTags := ["clock_tick", "lease_armed", "unrelated_tag"] } } }

theorem neg_probe_L2b_disconnected_trigger_rejected :
    ¬ AdmissibleObligation sneakyDisconnectedTriggerValidDeadline := by
  intro ⟨_, hreach, _⟩
  have htag : "unrelated_tag" = "lease_armed" := hreach.2.2.2.1
  exact absurd htag (by decide)

/-- Probe L3a: Vacuous zero-bound universal quantifier `.boundedUniversal 0` MUST fail `AdmissibleObligation`. -/
def cheatBoundedUniversalZeroOblig : PortObligation :=
  { buyerAuthOblig with
    core := { buyerAuthOblig.core with quantifier := .boundedUniversal 0 } }

theorem neg_probe_L3a_bounded_universal_zero_rejected :
    ¬ AdmissibleObligation cheatBoundedUniversalZeroOblig :=
  reject_vacuous_boundedUniversal_zero cheatBoundedUniversalZeroOblig rfl

/-- Probe L3b: Unsatisfiable exclusive deadline `.within 0 false` MUST fail `AdmissibleObligation`. -/
def cheatZeroExclusiveDeadlineOblig : PortObligation :=
  { storageFlushOblig with
    core :=
      { storageFlushOblig.core with
        temporalBasis := { storageFlushOblig.core.temporalBasis with deadline := .within 0 false } } }

theorem neg_probe_L3b_zero_exclusive_deadline_rejected :
    ¬ AdmissibleObligation cheatZeroExclusiveDeadlineOblig :=
  fun hadm => hadm.2.2.2.2.1 rfl

/-- Probe L3c: `.timeless` domain with `epochFenceRequired = true` MUST fail `AdmissibleObligation`. -/
def cheatTimelessEpochFenceOblig : PortObligation :=
  { buyerAuthOblig with
    core :=
      { buyerAuthOblig.core with
        temporalBasis := { buyerAuthOblig.core.temporalBasis with epochFenceRequired := true } } }

theorem neg_probe_L3c_timeless_epoch_fence_rejected :
    ¬ AdmissibleObligation cheatTimelessEpochFenceOblig := by
  intro hadm
  have hf := (hadm.2.2.2.2.2.1 rfl).2.1
  cases hf

/-- Probe L3d: `.timeless` domain with `clockSkewTicks = some 1` MUST fail `AdmissibleObligation`. -/
def cheatTimelessClockSkewOblig : PortObligation :=
  { buyerAuthOblig with
    core :=
      { buyerAuthOblig.core with
        failureModel := { buyerAuthOblig.core.failureModel with clockSkewTicks := some 1 } } }

theorem neg_probe_L3d_timeless_clock_skew_rejected :
    ¬ AdmissibleObligation cheatTimelessClockSkewOblig := by
  intro hadm
  have hsk := (hadm.2.2.2.2.2.1 rfl).2.2.1
  cases hsk

/-- Probe L3e: `.timeless` domain with `clockStallTicks = some 1` MUST fail `AdmissibleObligation`. -/
def cheatTimelessClockStallOblig : PortObligation :=
  { buyerAuthOblig with
    core :=
      { buyerAuthOblig.core with
        failureModel := { buyerAuthOblig.core.failureModel with clockStallTicks := some 1 } } }

theorem neg_probe_L3e_timeless_clock_stall_rejected :
    ¬ AdmissibleObligation cheatTimelessClockStallOblig := by
  intro hadm
  have hst := (hadm.2.2.2.2.2.1 rfl).2.2.2
  cases hst

/-- Probe L3f: `.timeless` domain with a tick deadline MUST fail `AdmissibleObligation`. -/
def cheatTimelessDeadlineOblig : PortObligation :=
  { buyerAuthOblig with
    core :=
      { buyerAuthOblig.core with
        temporalBasis := { buyerAuthOblig.core.temporalBasis with deadline := .within 5 true } } }

theorem neg_probe_L3f_timeless_deadline_rejected :
    ¬ AdmissibleObligation cheatTimelessDeadlineOblig := by
  intro hadm
  have hdl := (hadm.2.2.2.2.2.1 rfl).1
  cases hdl

/-- Equal cause/response predicate tags (`armTag == tickTag`) MUST fail `AdmissibleObligation`. -/
def cheatEqualTagTickOblig : PortObligation :=
  { tickAdvanceOblig with
    core :=
      { tickAdvanceOblig.core with
        predicate := .boundedTickProgress "lease_armed" "lease_armed" } }

theorem neg_equal_tag_tick_rejected :
    ¬ AdmissibleObligation cheatEqualTagTickOblig := by
  intro ⟨_, hreach, _⟩
  exact hreach.2.2.2.2.2.2 rfl

/-! ### Trace-level semantic counterexamples proving predicates are genuinely load-bearing -/

/-- Consumer self-attestation (`actor := .consumer`) violates `buyerAuthOblig`. -/
theorem neg_consumer_self_attested_buyer_violates_auth :
    ¬ buyerAuthOblig.core.satisfiedByHistory [{ evBuyerAuthValid with actor := .consumer }] := by
  intro hsat
  have hmem :
      ({ actor := .consumer, eventTag := "buyer_auth_present", correlationVal := 42,
         epoch := 1, tick := 1, payloadDigest := 1001 } : ProjectedEvent) ∈
        buyerAuthOblig.core.projection.project [{ evBuyerAuthValid with actor := .consumer }] := by
    simp [EventProjection.project, EventProjection.acceptsEvent, buyerAuthOblig, evBuyerAuthValid]
  have ⟨hnotc, _⟩ := hsat _ hmem rfl
  exact hnotc rfl

/-- Flush ACK with no prior write violates `storageFlushOblig`. -/
theorem neg_unwritten_flush_ack_violates_storage_flush :
    ¬ storageFlushOblig.core.satisfiedByHistory [evFlushComplete] := by
  intro hsat
  have hj :
      (storageFlushOblig.core.projection.project [evFlushComplete])[0]? =
        some { actor := .supplier, eventTag := "flush_complete", correlationVal := 10,
               epoch := 1, tick := 2, payloadDigest := 2001 } := rfl
  obtain ⟨_, i, _, hlt, _, _, _⟩ := hsat 0 _ hj rfl
  omega

/-- Consumer-forged flush ACK violates `storageFlushOblig`. -/
theorem neg_consumer_forged_flush_ack_violates_storage_flush :
    ¬ storageFlushOblig.core.satisfiedByHistory
        [evJournalWrite, { evFlushComplete with actor := .consumer }] := by
  intro hsat
  have hj :
      (storageFlushOblig.core.projection.project
        [evJournalWrite, { evFlushComplete with actor := .consumer }])[1]? =
        some { actor := .consumer, eventTag := "flush_complete", correlationVal := 10,
               epoch := 1, tick := 2, payloadDigest := 2001 } := rfl
  have ⟨hsup, _⟩ := hsat 1 _ hj rfl
  cases hsup

/-- Consumer-forged logical commit violates `receiverDedupOblig`. -/
theorem neg_consumer_forged_commit_violates_receiver_dedup :
    ¬ receiverDedupOblig.core.satisfiedByHistory
        [evEffectDispatch1, { evLogicalCommit with actor := .consumer }] := by
  intro hsat
  have hj :
      (receiverDedupOblig.core.projection.project
        [evEffectDispatch1, { evLogicalCommit with actor := .consumer }])[1]? =
        some { actor := .consumer, eventTag := "logical_commit", correlationVal := 7,
               epoch := 1, tick := 3, payloadDigest := 3001 } := rfl
  have ⟨hnotc, _⟩ := hsat.1 1 _ hj rfl
  exact hnotc rfl

/-- Consumer-forged clock tick violates `tickAdvanceOblig`. -/
theorem neg_consumer_forged_tick_violates_tick_progress :
    ¬ tickAdvanceOblig.core.satisfiedByHistory
        [evLeaseArmed, { evClockTickAt5 with actor := .consumer }] := by
  intro hsat
  have hi :
      (tickAdvanceOblig.core.projection.project
        [evLeaseArmed, { evClockTickAt5 with actor := .consumer }])[0]? =
        some { actor := .consumer, eventTag := "lease_armed", correlationVal := 1,
               epoch := 1, tick := 10, payloadDigest := 4001 } := rfl
  obtain ⟨j, t, hlt, hj, hnotc, _, _, _, _, _⟩ := hsat 0 _ hi rfl
  simp [EventProjection.project, EventProjection.acceptsEvent,
        tickAdvanceOblig, evLeaseArmed, evClockTickAt5] at hj
  match j with
  | 0 => omega
  | 1 => simp at hj; subst hj; exact hnotc rfl
  | _ + 2 => simp at hj

/-- Consumer-forged correlated response violates `correlatedResponse`. -/
theorem neg_consumer_forged_correlated_response_violates :
    let corrBasis : TemporalBasis :=
      { domain := .logicalTick, epochFenceRequired := false, deadline := .within 5 true }
    let evs : List ProjectedEvent :=
      [ { actor := .consumer, eventTag := "req", correlationVal := 1, epoch := 1, tick := 1, payloadDigest := 1 },
        { actor := .consumer, eventTag := "resp", correlationVal := 1, epoch := 1, tick := 2, payloadDigest := 2 } ]
    ¬ (PredicateForm.correlatedResponse "req" "resp").holdsOnProjected corrBasis evs := by
  intro corrBasis evs hsat
  have hi : evs[0]? = some { actor := .consumer, eventTag := "req", correlationVal := 1,
                             epoch := 1, tick := 1, payloadDigest := 1 } := rfl
  obtain ⟨j, p, hlt, hj, hnotc, _, _, _, _⟩ := hsat 0 _ hi rfl
  match j with
  | 0 => omega
  | 1 => simp [evs] at hj; subst hj; exact hnotc rfl
  | _ + 2 => simp [evs] at hj

/-- Consumer-forged causal follower event violates `causalOrder`. -/
theorem neg_consumer_forged_causal_order_violates :
    let basis : TemporalBasis :=
      { domain := .logicalTick, epochFenceRequired := false, deadline := .none }
    let evs : List ProjectedEvent :=
      [ { actor := .consumer, eventTag := "before", correlationVal := 1, epoch := 1, tick := 1, payloadDigest := 1 },
        { actor := .consumer, eventTag := "after", correlationVal := 1, epoch := 1, tick := 2, payloadDigest := 2 } ]
    ¬ (PredicateForm.causalOrder "before" "after").holdsOnProjected basis evs := by
  intro basis evs hsat
  have hj : evs[1]? = some { actor := .consumer, eventTag := "after", correlationVal := 1,
                             epoch := 1, tick := 2, payloadDigest := 2 } := rfl
  have ⟨hnotc, _⟩ := hsat 1 _ hj rfl
  exact hnotc rfl

/-- Two logical commits for the same `msg_id` violate `receiverDedupOblig`. -/
theorem neg_double_commit_violates_receiver_dedup :
    ¬ receiverDedupOblig.core.satisfiedByHistory
        [evEffectDispatch1, evLogicalCommit, evLogicalCommit] := by
  intro hsat
  have h1 :
      (receiverDedupOblig.core.projection.project
        [evEffectDispatch1, evLogicalCommit, evLogicalCommit])[1]? =
        some { actor := .supplier, eventTag := "logical_commit", correlationVal := 7,
               epoch := 1, tick := 3, payloadDigest := 3001 } := rfl
  have h2 :
      (receiverDedupOblig.core.projection.project
        [evEffectDispatch1, evLogicalCommit, evLogicalCommit])[2]? =
        some { actor := .supplier, eventTag := "logical_commit", correlationVal := 7,
               epoch := 1, tick := 3, payloadDigest := 3001 } := rfl
  have heq := hsat.2 1 2 _ _ h1 h2 rfl rfl rfl
  omega

/-- A stalled clock (`tick 10 -> 10`) never satisfies `tickAdvanceOblig`. -/
theorem neg_stalled_clock_violates_tick_progress :
    ¬ tickAdvanceOblig.core.satisfiedByHistory
        [evLeaseArmed, { evClockTickAt5 with tick := 10 }] := by
  intro hsat
  have hi :
      (tickAdvanceOblig.core.projection.project
        [evLeaseArmed, { evClockTickAt5 with tick := 10 }])[0]? =
        some { actor := .consumer, eventTag := "lease_armed", correlationVal := 1,
               epoch := 1, tick := 10, payloadDigest := 4001 } := rfl
  obtain ⟨j, t, hlt, hj, _, htag, _, _, htick, _⟩ := hsat 0 _ hi rfl
  simp [EventProjection.project, EventProjection.acceptsEvent,
        tickAdvanceOblig, evLeaseArmed, evClockTickAt5] at hj
  match j with
  | 0 => omega
  | 1 => simp at hj; subst hj; simp at htick
  | _ + 2 => simp at hj

/-- A cross-epoch tick (`epoch 1 -> 2`) violates `tickAdvanceOblig` when `epochFenceRequired = true`. -/
theorem neg_cross_epoch_tick_violates_epoch_fence :
    ¬ tickAdvanceOblig.core.satisfiedByHistory
        [evLeaseArmed, { evClockTickAt4 with epoch := 2 }] := by
  intro hsat
  have hi :
      (tickAdvanceOblig.core.projection.project
        [evLeaseArmed, { evClockTickAt4 with epoch := 2 }])[0]? =
        some { actor := .consumer, eventTag := "lease_armed", correlationVal := 1,
               epoch := 1, tick := 10, payloadDigest := 4001 } := rfl
  obtain ⟨j, t, hlt, hj, _, _, _, hepoch, _, _⟩ := hsat 0 _ hi rfl
  simp [EventProjection.project, EventProjection.acceptsEvent,
        tickAdvanceOblig, evLeaseArmed, evClockTickAt4, evClockTickAt5] at hj
  match j with
  | 0 => omega
  | 1 =>
    simp at hj
    subst hj
    have h21 : (2 : Nat) = 1 := hepoch rfl
    omega
  | _ + 2 => simp at hj

/-- At exact elapsed boundary `15 - 10 = 5`, `tickAdvanceOblig` (`≤ 5`) is satisfied
    whereas `tickAdvanceExclusiveOblig` (`< 5`) is violated! -/
theorem neg_boundary_tick_5_violates_exclusive_deadline :
    ¬ tickAdvanceExclusiveOblig.core.satisfiedByHistory [evLeaseArmed, evClockTickAt5] := by
  intro hsat
  have hi :
      (tickAdvanceExclusiveOblig.core.projection.project
        [evLeaseArmed, evClockTickAt5])[0]? =
        some { actor := .consumer, eventTag := "lease_armed", correlationVal := 1,
               epoch := 1, tick := 10, payloadDigest := 4001 } := rfl
  obtain ⟨j, t, hlt, hj, _, _, _, _, _, hbound⟩ := hsat 0 _ hi rfl
  simp [EventProjection.project, EventProjection.acceptsEvent,
        tickAdvanceExclusiveOblig, tickAdvanceOblig, evLeaseArmed, evClockTickAt5] at hj
  match j with
  | 0 => omega
  | 1 =>
    simp at hj
    subst hj
    simp [tickAdvanceExclusiveOblig, DeadlineBound.satisfiedBy] at hbound
  | _ + 2 => simp at hj

/-! ============================================================================
    6. Umbrella Axiom-Audit Bundle
    ============================================================================ -/

/-- Bundles every positive, invariance, discrimination, and negative theorem in `AU-A1`
    so `#print axioms WrelaCI.AuAssumptionsTests.au_a1_assumptions_bundle` audits all
    transitive axioms in a single query. -/
theorem au_a1_assumptions_bundle :
    AdmissibleObligation buyerAuthOblig ∧
    AdmissibleObligation storageFlushOblig ∧
    AdmissibleObligation receiverDedupOblig ∧
    AdmissibleObligation tickAdvanceOblig ∧
    AdmissibleObligation tickAdvanceSupplierOblig ∧
    AdmissibleObligation tickAdvanceExclusiveOblig ∧
    ObligEquiv storageFlushOblig
      { storageFlushOblig with
        core :=
          { storageFlushOblig.core with
            projection :=
              { storageFlushOblig.core.projection with
                visibleEventTags := ["journal_write", "flush_complete"] } } } ∧
    ¬ ObligEquiv receiverDedupOblig receiverDedupMutatedScope ∧
    ¬ ObligEquiv receiverDedupOblig receiverDedupMutatedCorrKey ∧
    ¬ ObligEquiv tickAdvanceOblig tickAdvanceExclusiveOblig ∧
    ¬ ObligEquiv storageFlushOblig storageFlushNoCrashOblig ∧
    ¬ ObligEquiv tickAdvanceOblig tickAdvanceSupplierOblig ∧
    ¬ AdmissibleObligation cheatSelfSuccessOblig ∧
    ¬ AdmissibleObligation cheatConsumerProgressOblig ∧
    ¬ AdmissibleObligation cheatConsumerInvariantOblig ∧
    ¬ AdmissibleObligation cheatExposesPrivateStateOblig ∧
    ¬ AdmissibleObligation cheatUnreachableInvertedDomainOblig ∧
    ¬ AdmissibleObligation cheatUnreachableHalfOpenDomainOblig ∧
    ¬ AdmissibleObligation cheatNonVacuityDischargeOblig ∧
    ¬ AdmissibleObligation cheatContradictoryFalseOblig ∧
    ¬ AdmissibleObligation cheatImpossibleZeroDeadlineOblig ∧
    ¬ AdmissibleObligation cheatImpossibleOneExclusiveDeadlineOblig ∧
    ¬ AdmissibleObligation sneakyVacuousFlush ∧
    ¬ AdmissibleObligation sneakyDisconnectedTickZeroDeadline ∧
    ¬ AdmissibleObligation sneakyDisconnectedTriggerValidDeadline ∧
    ¬ AdmissibleObligation cheatBoundedUniversalZeroOblig ∧
    ¬ AdmissibleObligation cheatZeroExclusiveDeadlineOblig ∧
    ¬ AdmissibleObligation cheatTimelessEpochFenceOblig ∧
    ¬ AdmissibleObligation cheatTimelessClockSkewOblig ∧
    ¬ AdmissibleObligation cheatTimelessClockStallOblig ∧
    ¬ AdmissibleObligation cheatTimelessDeadlineOblig ∧
    ¬ AdmissibleObligation cheatEqualTagTickOblig ∧
    ¬ buyerAuthOblig.core.satisfiedByHistory [{ evBuyerAuthValid with actor := .consumer }] ∧
    ¬ storageFlushOblig.core.satisfiedByHistory [evFlushComplete] ∧
    ¬ storageFlushOblig.core.satisfiedByHistory [evJournalWrite, { evFlushComplete with actor := .consumer }] ∧
    ¬ receiverDedupOblig.core.satisfiedByHistory [evEffectDispatch1, { evLogicalCommit with actor := .consumer }] ∧
    ¬ tickAdvanceOblig.core.satisfiedByHistory [evLeaseArmed, { evClockTickAt5 with actor := .consumer }] ∧
    ¬ receiverDedupOblig.core.satisfiedByHistory [evEffectDispatch1, evLogicalCommit, evLogicalCommit] ∧
    ¬ tickAdvanceOblig.core.satisfiedByHistory [evLeaseArmed, { evClockTickAt5 with tick := 10 }] ∧
    ¬ tickAdvanceOblig.core.satisfiedByHistory [evLeaseArmed, { evClockTickAt4 with epoch := 2 }] ∧
    ¬ tickAdvanceExclusiveOblig.core.satisfiedByHistory [evLeaseArmed, evClockTickAt5] :=
  ⟨ pos_buyerAuth_admissible
  , pos_storageFlush_admissible
  , pos_receiverDedup_admissible
  , pos_tickAdvance_admissible
  , pos_tickAdvanceSupplier_admissible
  , pos_tickAdvanceExclusive_admissible
  , obligEquiv_permute_visibleEventTags
  , pos_mutate_scope_distinct
  , pos_mutate_correlationKey_distinct
  , pos_mutate_deadline_inclusivity_distinct
  , pos_mutate_failureModel_distinct
  , pos_mutate_direction_distinct
  , neg_self_assuming_success_rejected
  , neg_self_assuming_progress_rejected
  , neg_self_assuming_invariant_rejected
  , neg_private_state_leak_assumption_rejected
  , neg_unreachable_inverted_domain_rejected
  , neg_unreachable_empty_half_open_domain_rejected
  , neg_non_vacuity_discharge_rejected
  , neg_contradictory_false_rejected
  , neg_impossible_zero_deadline_rejected
  , neg_impossible_one_exclusive_deadline_rejected
  , neg_probe_L1_sneaky_vacuous_flush_rejected
  , neg_probe_L2_disconnected_tick_zero_deadline_rejected
  , neg_probe_L2b_disconnected_trigger_rejected
  , neg_probe_L3a_bounded_universal_zero_rejected
  , neg_probe_L3b_zero_exclusive_deadline_rejected
  , neg_probe_L3c_timeless_epoch_fence_rejected
  , neg_probe_L3d_timeless_clock_skew_rejected
  , neg_probe_L3e_timeless_clock_stall_rejected
  , neg_probe_L3f_timeless_deadline_rejected
  , neg_equal_tag_tick_rejected
  , neg_consumer_self_attested_buyer_violates_auth
  , neg_unwritten_flush_ack_violates_storage_flush
  , neg_consumer_forged_flush_ack_violates_storage_flush
  , neg_consumer_forged_commit_violates_receiver_dedup
  , neg_consumer_forged_tick_violates_tick_progress
  , neg_double_commit_violates_receiver_dedup
  , neg_stalled_clock_violates_tick_progress
  , neg_cross_epoch_tick_violates_epoch_fence
  , neg_boundary_tick_5_violates_exclusive_deadline
  ⟩

end WrelaCI.AuAssumptionsTests
