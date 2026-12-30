/-
  WrelaCI.AuInteractionExpiringTests: Machine-Checked Verification Suite for
  AU-I4 (`WrelaTargets.Domains.InteractionExpiring`), Positive & Negative
  Counterexamples, ClockMonitor Consistency Bridge, and `#print axioms` Audit.

  Verifies:
  1. Exact inclusive vs. exclusive deadline boundary (`tick == deadline`).
  2. Receipt-boundary authority: valid at enqueue, delayed past deadline or
     across epoch change -> rejected at receipt with unchanged `executedCount`.
  3. Clock discontinuity detection (stalled clock, same-epoch regression,
     epoch rollback, forward epoch jump, unrelated origin) -> `.holdUntilFreshEpoch`
     persisting across subsequent ticks and restarts until fresh monotonic
     `EpochWitness` arrives (and rejecting stale/unattested witnesses).
  4. Lost ACK + delayed duplicate replay (immediate and post-restart) ->
     suppressed with zero double execution (`DuplicateCommand` / `StaleSequence`).
  5. Unrelated clock origin and excessive sender-ahead skew rejected cleanly.
  6. Device enforcement capability gaps: strict refusal vs explicit named
     `OpenAssumption` (never `.fullyEnforced`).
  7. Bridge to `WrelaTargets.Domains.ClockMonitor.DurableClockState` kept strictly
     in `WrelaCI` so `WrelaTargets.Domains.InteractionExpiring` retains 0 transitive
     `WrelaCore.Isa.Rv64` imports!
  8. `#print axioms` confirming strictly `{propext, Quot.sound, Classical.choice}`.
-/
import WrelaTargets.Domains.InteractionExpiring
import WrelaTargets.Domains.ClockMonitor

namespace WrelaCI.AuInteractionExpiringTests

open WrelaTargets.Domains.Interactions
open WrelaTargets.Domains.InteractionExpiring
open WrelaTargets.Domains.ClockMonitor

/-! ============================================================================
    1. Concrete Fixture Definitions
    ============================================================================ -/

def baseReceiver : ReceiverState :=
  ReceiverState.init
    (ownerId := 7)
    (allowedCapability := 101)
    (clockOrigin := 42)
    (epoch := 1)
    (initialTick := 100)
    (maxStallTicks := 1)
    (dedupLimit := 16)

def cmdInclusiveAt100 : ExpiringCommand :=
  { ownerId          := 7
    epoch            := 1
    requestId        := 1001
    sequence         := 1
    capability       := 101
    clockOrigin      := 42
    issuedTick       := 95
    deadline         := 100
    inclusive        := true
    maxSkewTicks     := 5
    payloadDigest    := 0xABCD
    compensationCode := none }

def cmdExclusiveAt100 : ExpiringCommand :=
  { cmdInclusiveAt100 with
      requestId        := 1002
      sequence         := 2
      inclusive        := false
      compensationCode := some 77 }

def cmdDelayedAfterDeadline : ExpiringCommand :=
  { cmdInclusiveAt100 with
      requestId        := 1003
      sequence         := 3
      issuedTick       := 90
      deadline         := 100
      inclusive        := true
      compensationCode := some 88 }

def cmdUnrelatedOrigin : ExpiringCommand :=
  { cmdInclusiveAt100 with
      requestId   := 1004
      sequence    := 4
      clockOrigin := 999 }

def cmdExcessiveSkew : ExpiringCommand :=
  { cmdInclusiveAt100 with
      requestId    := 1005
      sequence     := 5
      issuedTick   := 110
      deadline     := 120
      maxSkewTicks := 5 }

def freshEpoch2Witness : EpochWitness :=
  { clockOrigin    := 42
    newEpoch       := 2
    initialTick    := 10
    quorumAttested := true
    monotoneProof  := true
    drainCompleted := true }

def staleEpoch1Witness : EpochWitness :=
  { freshEpoch2Witness with newEpoch := 1 }

def freshEpoch3Witness : EpochWitness :=
  { freshEpoch2Witness with newEpoch := 3 }

def cmdWidenedSkew : ExpiringCommand :=
  { cmdInclusiveAt100 with
      requestId    := 1006
      sequence     := 6
      issuedTick   := 100
      deadline     := 120
      maxSkewTicks := 17 }

def cmdBumpedSeqRetry : ExpiringCommand :=
  { cmdInclusiveAt100 with
      requestId  := 1005
      sequence   := 6
      issuedTick := 100
      deadline   := 120 }

def cmdLostAckReplay : ExpiringCommand :=
  { cmdInclusiveAt100 with
      requestId  := 1005
      sequence   := 5
      issuedTick := 100
      deadline   := 120 }

def cmdFreshReqStaleSeq : ExpiringCommand :=
  { cmdInclusiveAt100 with
      requestId  := 9999
      sequence   := 5
      issuedTick := 100
      deadline   := 120 }

/-! ============================================================================
    2. Positive & Negative Counterexample Theorems
    ============================================================================ -/

/-- Scenario 1: At exact deadline `tick == 100`, accepted iff `inclusive = true`,
    rejected with declared compensation code `77` iff `inclusive = false`. -/
theorem ci_scenario1_exact_deadline_boundary :
    let (stInc, decInc) := receiveCommand baseReceiver cmdInclusiveAt100
    let (stExc, decExc) := receiveCommand baseReceiver cmdExclusiveAt100
    decInc = .accepted 1001 1 100 ∧
    stInc.executedCount = 1 ∧
    decExc = .rejected (.compensate 1002 2 77 .expiredAtReceipt) ∧
    stExc.executedCount = 0 := by
  decide

/-- Scenario 2: Valid at enqueue (`tick = 98`), delayed in transit until `tick = 101`
    -> rejected at receipt with compensation `88` and zero execution! -/
theorem ci_scenario2_valid_at_enqueue_expired_at_receipt :
    let enqSample : ReceiverClockSample := { clockOrigin := 42, epoch := 1, tick := 98 }
    let stLater := observeClock baseReceiver { clockOrigin := 42, epoch := 1, tick := 101 }
    let (stAfter, dec) := receiveCommand stLater cmdDelayedAfterDeadline
    enqueueValid enqSample cmdDelayedAfterDeadline = true ∧
    dec = .rejected (.compensate 1003 3 88 .expiredAtReceipt) ∧
    stAfter.executedCount = 0 := by
  decide

/-- Scenario 3a & 3b: Stalled clock (2 consecutive identical ticks > maxStallTicks=1)
    and regressed clock BOTH latch discontinuity and emit `.holdUntilFreshEpoch`,
    surviving further ticks & restart, rejecting stale epoch-1 witness, and ONLY
    recovering authority on fresh monotonic epoch-2 witness! -/
theorem ci_scenario3_stalled_and_regressed_clock_discontinuity_and_epoch_witness :
    let sSame : ReceiverClockSample := { clockOrigin := 42, epoch := 1, tick := 100 }
    let stStall1 := observeClock baseReceiver sSame
    let stStall2 := observeClock stStall1 sSame
    let stStallRestart := restartReceiver stStall2 sSame
    let (_, decStalled) := receiveCommand stStallRestart cmdInclusiveAt100
    let stReg := observeClock baseReceiver { clockOrigin := 42, epoch := 1, tick := 99 }
    let (_, decReg) := receiveCommand stReg cmdInclusiveAt100
    let stAdvAfterReg := observeClock stReg { clockOrigin := 42, epoch := 1, tick := 100 }
    let (_, decStillHeld) := receiveCommand stAdvAfterReg cmdInclusiveAt100
    let stRec : ReceiverState :=
      { baseReceiver with
          epoch := 2, lastAuthorizedEpoch := 2, maxObservedEpoch := 2,
          lastTick := 10, stallCount := 0, authorityValid := true, discontinuity := .none }
    let cmdEp2 : ExpiringCommand :=
      { cmdInclusiveAt100 with
          epoch := 2, requestId := 2001, sequence := 1, issuedTick := 10, deadline := 20 }
    stStall1.authorityValid = true ∧
    stStall2.authorityValid = false ∧
    stStall2.discontinuity = .stalledClock ∧
    decStalled = .rejected (.holdUntilFreshEpoch 1001 .stalledClock) ∧
    stReg.authorityValid = false ∧
    stReg.discontinuity = .regressedClock ∧
    decReg = .rejected (.holdUntilFreshEpoch 1001 .regressedClock) ∧
    decStillHeld = .rejected (.holdUntilFreshEpoch 1001 .regressedClock) ∧
    revalidateWithEpochWitness stReg staleEpoch1Witness = none ∧
    revalidateWithEpochWitness stReg freshEpoch2Witness = some stRec ∧
    stRec.authorityValid = true ∧
    stRec.epoch = 2 ∧
    stRec.discontinuity = .none ∧
    (receiveCommand stRec cmdInclusiveAt100).2 =
      .rejected (.rejectStale 1001 1 .epochMismatch) ∧
    (receiveCommand stRec cmdEp2).2 = .accepted 2001 1 10 := by
  decide

/-- Scenario 3c: A clock fault (regression, stall, or unrelated origin) occurring
    inside an unvalidated jumped epoch (`maxObservedEpoch = 2`, `lastAuthorizedEpoch = 1`)
    MUST reject a witness for `newEpoch == maxObservedEpoch` (`2`) and accept ONLY a
    strictly newer epoch (`3 > 2`). -/
theorem ci_scenario3c_fault_in_jumped_epoch_rejects_same_epoch_witness :
    let stJump := observeClock baseReceiver { clockOrigin := 42, epoch := 2, tick := 10 }
    let stRegInJump := observeClock stJump { clockOrigin := 42, epoch := 2, tick := 9 }
    let stStall1InJump := observeClock stJump { clockOrigin := 42, epoch := 2, tick := 10 }
    let stStall2InJump := observeClock stStall1InJump { clockOrigin := 42, epoch := 2, tick := 10 }
    let stOrigInJump := observeClock stJump { clockOrigin := 999, epoch := 2, tick := 10 }
    stJump.discontinuity = .epochJumped 1 2 ∧
    (revalidateWithEpochWitness stJump freshEpoch2Witness).isSome = true ∧
    stRegInJump.discontinuity = .regressedClock ∧
    revalidateWithEpochWitness stRegInJump freshEpoch2Witness = none ∧
    (revalidateWithEpochWitness stRegInJump freshEpoch3Witness).isSome = true ∧
    stStall2InJump.discontinuity = .stalledClock ∧
    revalidateWithEpochWitness stStall2InJump freshEpoch2Witness = none ∧
    (revalidateWithEpochWitness stStall2InJump freshEpoch3Witness).isSome = true ∧
    stOrigInJump.discontinuity = .unrelatedOrigin 42 999 ∧
    revalidateWithEpochWitness stOrigInJump freshEpoch2Witness = none ∧
    (revalidateWithEpochWitness stOrigInJump freshEpoch3Witness).isSome = true := by
  decide

/-- Scenario 4: Unrelated clock origin rejected (both on command and on clock sample),
    and both excessive sender-ahead skew AND widening `cmd.maxSkewTicks` past
    receiver policy (`16`) are rejected with `.skewExceeded`! -/
theorem ci_scenario4_unrelated_origin_and_skew_rejected :
    let (_, decOrig) := receiveCommand baseReceiver cmdUnrelatedOrigin
    let stBadClock := observeClock baseReceiver { clockOrigin := 999, epoch := 1, tick := 101 }
    let (_, decBadClock) := receiveCommand stBadClock cmdInclusiveAt100
    let (_, decSkew) := receiveCommand baseReceiver cmdExcessiveSkew
    let (stWide, decWide) := receiveCommand baseReceiver cmdWidenedSkew
    decOrig = .rejected (.rejectStale 1004 4 .unrelatedClockOrigin) ∧
    stBadClock.authorityValid = false ∧
    stBadClock.discontinuity = .unrelatedOrigin 42 999 ∧
    decBadClock = .rejected (.holdUntilFreshEpoch 1001 (.unrelatedOrigin 42 999)) ∧
    decSkew = .rejected (.rejectStale 1005 5 .skewExceeded) ∧
    decWide = .rejected (.rejectStale 1006 6 .skewExceeded) ∧
    stWide.executedCount = 0 := by
  decide

/-- Scenario 5b: Bumped-sequence retry `(1005, 5)` -> `(1005, 6)` rejects with
    `.duplicateCommand` (`executedCount == 1`), while fresh requestId with stale
    sequence `(9999, 5)` rejects with `.staleSequence` (`executedCount == 1`)! -/
theorem ci_scenario5b_bumped_sequence_duplicate_vs_stale_sequence :
    let (st1, dec1) := receiveCommand baseReceiver cmdLostAckReplay
    let (stBumped, decBumped) := receiveCommand st1 cmdBumpedSeqRetry
    let (stStale, decStale) := receiveCommand st1 cmdFreshReqStaleSeq
    dec1 = .accepted 1005 5 100 ∧
    st1.executedCount = 1 ∧
    decBumped = .rejected (.rejectStale 1005 6 .duplicateCommand) ∧
    stBumped.executedCount = 1 ∧
    decStale = .rejected (.rejectStale 9999 5 .staleSequence) ∧
    stStale.executedCount = 1 := by
  decide

/-- Scenario 5 & 6: Lost ACK + delayed duplicate replay (immediate & post-restart)
    suppressed without double execution! -/
theorem ci_scenario5_6_lost_ack_duplicate_and_restart_suppression :
    let (st1, dec1) := receiveCommand baseReceiver cmdInclusiveAt100
    let (stDupImm, decDupImm) := receiveCommand st1 cmdInclusiveAt100
    let stRestart := restartReceiver st1 { clockOrigin := 42, epoch := 1, tick := 100 }
    let (stDupPost, decDupPost) := receiveCommand stRestart cmdInclusiveAt100
    let stRestartLate := restartReceiver st1 { clockOrigin := 42, epoch := 1, tick := 105 }
    let (stExpPost, decExpPost) := receiveCommand stRestartLate cmdDelayedAfterDeadline
    dec1 = .accepted 1001 1 100 ∧
    st1.executedCount = 1 ∧
    decDupImm = .rejected (.rejectStale 1001 1 .duplicateCommand) ∧
    stDupImm.executedCount = 1 ∧
    decDupPost = .rejected (.rejectStale 1001 1 .duplicateCommand) ∧
    stDupPost.executedCount = 1 ∧
    decExpPost = .rejected (.compensate 1003 3 88 .expiredAtReceipt) ∧
    stExpPost.executedCount = 1 := by
  decide

/-- Scenario 7: Device capability gap (lacking epoch & receipt-deadline enforcement)
    refuses under strict policy and emits named `OpenAssumption`s under open policy. -/
theorem ci_scenario7_limited_device_capability_binding :
    let limitedCaps : ReceiverCapabilityProfile :=
      { ReceiverCapabilityProfile.full with
          enforcesEpoch := false
          enforcesReceiptDeadline := false }
    evaluateReceiverBinding .strictRefuseGaps ReceiverCapabilityProfile.full = .fullyEnforced ∧
    evaluateReceiverBinding .strictRefuseGaps limitedCaps =
      .refuse [.epochCheck, .receiptDeadlineCheck] ∧
    evaluateReceiverBinding .allowDeclaredOpenAssumptions limitedCaps =
      .boundWithOpenAssumptions
        [ { missingCheck := .epochCheck
            assumptionName := "external_receiver_monotonic_epoch_check" }
        , { missingCheck := .receiptDeadlineCheck
            assumptionName := "external_receiver_deadline_at_receipt" } ] := by
  decide

/-! ============================================================================
    3. ClockMonitor Consistency Bridge (Strictly in WrelaCI)
    ============================================================================ -/

/-- Project `ReceiverState`'s clock fields onto `ClockMonitor.DurableClockState`. -/
def toDurableClockState (st : ReceiverState) : DurableClockState :=
  { epoch               := st.epoch
    lastAuthorizedEpoch := st.lastAuthorizedEpoch
    maxObservedEpoch    := st.maxObservedEpoch
    lastSample          := { epoch := st.epoch, ticks := st.lastTick }
    authorityValid      := st.authorityValid
    totalTicksInBoot    := 0
    stallCount          := st.stallCount }

/-- Bridge theorem: an initialized `ReceiverState` with `epoch > 0` projects to a
    `DurableClockState.WellFormed` clock state, and any fresh `EpochWitness`
    accepted by `revalidateWithEpochWitness` yields an epoch revalidation accepted
    by `ClockMonitor.clockRevalidateEpoch` when the receiver already jumped to `w.newEpoch`. -/
theorem receiver_init_toDurableClockState_wellFormed
    (owner cap orig ep tick maxStall lim maxSkew : Nat) (hpos : 0 < ep) :
    (toDurableClockState (ReceiverState.init owner cap orig ep tick maxStall lim maxSkew)).WellFormed := by
  unfold toDurableClockState ReceiverState.init DurableClockState.WellFormed
  simp [hpos]

theorem receiver_epoch_jump_revalidate_matches_clockMonitor
    (st stJumped stRec : ReceiverState) (w : EpochWitness)
    (horig : w.clockOrigin = st.clockOrigin)
    (hjump : stJumped = observeClock st { clockOrigin := w.clockOrigin, epoch := w.newEpoch, tick := w.initialTick })
    (hgt : st.epoch < w.newEpoch)
    (hfloor : st.maxObservedEpoch ≤ w.newEpoch)
    (hrev : revalidateWithEpochWitness stJumped w = some stRec) :
    let cmEv : EpochRevalidationEvidence :=
      { expectedEpoch      := w.newEpoch
        quorumAttested     := w.quorumAttested
        epochMonotoneProof := w.monotoneProof
        drainCompleted     := w.drainCompleted }
    clockRevalidateEpoch (toDurableClockState stJumped) cmEv = .ok (toDurableClockState stRec) := by
  have hj := observeClock_epoch_jump_latches st
    { clockOrigin := w.clockOrigin, epoch := w.newEpoch, tick := w.initialTick }
    horig hgt hfloor
  have hrevS := revalidateWithEpochWitness_sound stJumped stRec w hrev
  unfold revalidateWithEpochWitness at hrev
  dsimp only at hrev
  have hdiscEq : stJumped.discontinuity = .epochJumped st.epoch w.newEpoch := by
    rw [hjump]; exact hj.2.2.2
  simp only [hdiscEq] at hrev
  split at hrev
  · rename_i hcond
    simp only [Option.some.injEq] at hrev
    subst hrev
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨⟨_, hpos⟩, hgtAuth⟩, _⟩, hquor⟩, hmono⟩, hdrain⟩
    subst hjump
    dsimp only at hj hgtAuth ⊢
    unfold clockRevalidateEpoch toDurableClockState
    have hepEq : (observeClock st { clockOrigin := w.clockOrigin, epoch := w.newEpoch, tick := w.initialTick }).epoch = w.newEpoch := hj.2.1
    have hmaxEq : (observeClock st { clockOrigin := w.clockOrigin, epoch := w.newEpoch, tick := w.initialTick }).maxObservedEpoch = w.newEpoch := hj.2.2.1
    have hnz : (w.newEpoch == 0) = false := by simp; omega
    have hnr1 : ¬ (w.newEpoch < st.maxObservedEpoch) := by omega
    have hnr2 : ¬ (w.newEpoch < st.epoch) := by omega
    have htickEq : (observeClock st { clockOrigin := w.clockOrigin, epoch := w.newEpoch, tick := w.initialTick }).lastTick = w.initialTick := by
      simp [observeClock, horig, hnz, hnr1, hnr2, hgt]
    have hstallEq : (observeClock st { clockOrigin := w.clockOrigin, epoch := w.newEpoch, tick := w.initialTick }).stallCount = 0 := by
      simp [observeClock, horig, hnz, hnr1, hnr2, hgt]
    simp [hepEq, hmaxEq, htickEq, hstallEq, hpos, hgtAuth, hquor, hmono, hdrain]
  · simp at hrev

/-! ============================================================================
    4. Axiom Audit (`#print axioms` MUST be strictly subset of standard 3!)
    ============================================================================ -/

#print axioms WrelaTargets.Domains.InteractionExpiring.expiringLawForCommand_consistent
#print axioms WrelaTargets.Domains.InteractionExpiring.withinDeadline_at_exact_boundary
#print axioms WrelaTargets.Domains.InteractionExpiring.receiveCommand_rejected_preserves_state
#print axioms WrelaTargets.Domains.InteractionExpiring.recordDedup_mem_and_bounded
#print axioms WrelaTargets.Domains.InteractionExpiring.checkCommandRejection_eq_none
#print axioms WrelaTargets.Domains.InteractionExpiring.receiveCommand_accepted_effects
#print axioms WrelaTargets.Domains.InteractionExpiring.exact_deadline_boundary_inclusive_vs_exclusive
#print axioms WrelaTargets.Domains.InteractionExpiring.receipt_boundary_authority_expired_after_enqueue
#print axioms WrelaTargets.Domains.InteractionExpiring.receipt_boundary_authority_epoch_change_after_enqueue
#print axioms WrelaTargets.Domains.InteractionExpiring.observeClock_unrelated_origin_latches
#print axioms WrelaTargets.Domains.InteractionExpiring.observeClock_regression_latches
#print axioms WrelaTargets.Domains.InteractionExpiring.observeClock_epoch_rollback_latches
#print axioms WrelaTargets.Domains.InteractionExpiring.observeClock_stall_exceeding_limit_latches
#print axioms WrelaTargets.Domains.InteractionExpiring.observeClock_epoch_jump_latches
#print axioms WrelaTargets.Domains.InteractionExpiring.observeClock_preserves_discontinuity
#print axioms WrelaTargets.Domains.InteractionExpiring.applyClockSamples_preserves_discontinuity
#print axioms WrelaTargets.Domains.InteractionExpiring.restartReceiver_preserves_discontinuity
#print axioms WrelaTargets.Domains.InteractionExpiring.discontinuity_forbids_commands_until_epoch_witness
#print axioms WrelaTargets.Domains.InteractionExpiring.revalidateWithEpochWitness_sound
#print axioms WrelaTargets.Domains.InteractionExpiring.revalidateWithEpochWitness_rejects_non_monotone
#print axioms WrelaTargets.Domains.InteractionExpiring.revalidateWithEpochWitness_rejects_same_epoch_after_fault
#print axioms WrelaTargets.Domains.InteractionExpiring.skew_policy_widening_or_excess_rejected
#print axioms WrelaTargets.Domains.InteractionExpiring.unrelated_clock_origin_rejected
#print axioms WrelaTargets.Domains.InteractionExpiring.duplicate_replay_always_rejected
#print axioms WrelaTargets.Domains.InteractionExpiring.bumped_sequence_duplicate_request_rejected
#print axioms WrelaTargets.Domains.InteractionExpiring.observeClock_preserves_dedup_and_seq
#print axioms WrelaTargets.Domains.InteractionExpiring.restartReceiver_preserves_dedup_and_seq
#print axioms WrelaTargets.Domains.InteractionExpiring.delayed_duplicate_after_restart_suppressed
#print axioms WrelaTargets.Domains.InteractionExpiring.full_profile_fullyEnforced
#print axioms WrelaTargets.Domains.InteractionExpiring.evaluateReceiverBinding_fullyEnforced_iff
#print axioms WrelaTargets.Domains.InteractionExpiring.undeclared_device_gap_emits_open_assumption_or_refusal
#print axioms WrelaCI.AuInteractionExpiringTests.ci_scenario1_exact_deadline_boundary
#print axioms WrelaCI.AuInteractionExpiringTests.ci_scenario2_valid_at_enqueue_expired_at_receipt
#print axioms WrelaCI.AuInteractionExpiringTests.ci_scenario3_stalled_and_regressed_clock_discontinuity_and_epoch_witness
#print axioms WrelaCI.AuInteractionExpiringTests.ci_scenario3c_fault_in_jumped_epoch_rejects_same_epoch_witness
#print axioms WrelaCI.AuInteractionExpiringTests.ci_scenario4_unrelated_origin_and_skew_rejected
#print axioms WrelaCI.AuInteractionExpiringTests.ci_scenario5_6_lost_ack_duplicate_and_restart_suppression
#print axioms WrelaCI.AuInteractionExpiringTests.ci_scenario5b_bumped_sequence_duplicate_vs_stale_sequence
#print axioms WrelaCI.AuInteractionExpiringTests.ci_scenario7_limited_device_capability_binding
#print axioms WrelaCI.AuInteractionExpiringTests.receiver_init_toDurableClockState_wellFormed
#print axioms WrelaCI.AuInteractionExpiringTests.receiver_epoch_jump_revalidate_matches_clockMonitor

end WrelaCI.AuInteractionExpiringTests
