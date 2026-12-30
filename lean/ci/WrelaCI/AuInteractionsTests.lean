/-
  WrelaCI.AuInteractionsTests: Machine-Checked Verification Suite for AU-I1
  (`WrelaTargets.Domains.Interactions`) + Exact G4 `DurableSystem` Bridge.

  Verifies:
  1. Exact lossless projection from `WrelaTargets.Domains.Interactions.DurableSystemSpec`
     to G4's `WrelaCore.Core.Refinement.DurableSystem` AND `CrashRecoveryRefines Eq`
     (keeping `WrelaTargets.Domains.Interactions` strictly 0-transitive-RV64-imports!).
  2. Closed 4-profile consistency, deployment-vs-semantic separation, and
     cross-profile compatibility laws.
  3. Unified `Observe -> Transition -> Commit -> Interact` mixed-decision laws:
     required pre-commit validation, commit-before-interact ordering, optional
     non-abortion/non-authorization, atomic rejection, cross-port order, and
     post-commit expiry/compensation.
  4. All concrete positive and negative acceptance witnesses.
  5. `#print axioms` audit proving strictly `{propext, Quot.sound, Classical.choice}`.
-/
import WrelaTargets.Domains.Interactions
import WrelaCore.Core.Refinement

namespace WrelaCI.AuInteractionsTests

open WrelaCore.Core.RelationalContract
open WrelaCore.Core.Refinement
open WrelaTargets.Domains.Interactions

/-! ============================================================================
    1. Exact Bridge to G4 `WrelaCore.Core.Refinement.DurableSystem`
    ============================================================================ -/

/-- Field-for-field lossless embedding from target-neutral `DurableSystemSpec`
    (0 transitive RV64 imports) into G4 `WrelaCore.Core.Refinement.DurableSystem`. -/
def toG4DurableSystem {S Durable Ack Outbox : Type}
    (spec : DurableSystemSpec S Durable Ack Outbox) :
    WrelaCore.Core.Refinement.DurableSystem S Durable Ack Outbox where
  durableOf := spec.durableOf
  ackOf     := spec.ackOf
  outboxOf  := spec.outboxOf
  crashCut  := spec.crashCut
  recover   := spec.recover

/-- Flagship G4 bridge theorem: the `Durable` profile projects directly onto
    `WrelaCore.Core.Refinement.DurableSystem` and satisfies `CrashRecoveryRefines Eq`
    for any application state space `(AppS, initApp, appInv)`. -/
theorem durable_profile_projects_to_g4_crashRecoveryRefines {AppS O E : Type}
    (initApp appInv : AppS → Prop) :
    CrashRecoveryRefines Eq
      (durableProfileContract (O := O) (E := E) initApp appInv)
      (durableProfileContract (O := O) (E := E) initApp appInv)
      (toG4DurableSystem (durableProfileSystemSpec AppS))
      (toG4DurableSystem (durableProfileSystemSpec AppS)) := by
  have hrec := durableProfileSystemSpec_recovery_laws (AppS := AppS) appInv
  exact CrashRecoveryRefines.refl
    (durableProfileContract (O := O) (E := E) initApp appInv)
    (toG4DurableSystem (durableProfileSystemSpec AppS))
    hrec.1 hrec.2.1 hrec.2.2

/-- Non-vacuous concrete `WellFormedContract` witness for the projected `Durable`
    profile contract on a bounded balance machine (`AppS = Nat`). -/
theorem durable_profile_contract_wellFormed_concrete :
    WellFormedContract
      (durableProfileContract (AppS := Nat) (O := Nat) (E := Nat)
        (fun s => s = 100) (fun s => s ≤ 1000)) := by
  have hinv := durableProfileContract_invPreserved (O := Nat) (E := Nat)
    (initApp := fun s => s = 100) (appInv := fun s => s ≤ 1000)
    (fun s hs => by omega)
  have hacc := durableProfileContract_acceptIff (AppS := Nat) (O := Nat) (E := Nat)
    (fun s => s = 100) (fun s => s ≤ 1000)
  have htot := durableProfileContract_totalOnDomain (AppS := Nat) (O := Nat) (E := Nat)
    (fun s => s = 100) (fun s => s ≤ 1000)
  have hrej := durableProfileContract_rejectPreserves (AppS := Nat) (O := Nat) (E := Nat)
    (fun s => s = 100) (fun s => s ≤ 1000)
  refine ⟨hinv, hacc, htot, hrej, ?_⟩
  apply nonVacuous_of_laws hinv htot hacc
  · exact ⟨{ appState := 100, durableSeq := 0, ackedSeqs := [], outbox := [], volatile := 0 },
           rfl, rfl, rfl, rfl⟩
  · let s0 : DurableProfileState Nat :=
      { appState := 100, durableSeq := 0, ackedSeqs := [], outbox := [], volatile := 0 }
    let inp : DurableStepInput Nat Nat Nat :=
      { obs := sampleObs, nextAppState := 80, businessOutcome := .ok 1,
        proposedEffects := [bookingReceiptIntent] }
    refine ⟨s0, inp, ⟨s0, ⟨rfl, rfl, rfl, rfl⟩, ReachableFrom.refl s0⟩, ?_, ?_⟩
    · refine ⟨?_, fun _ => by decide⟩
      intro e hm
      simp only [inp, List.mem_singleton] at hm
      rw [hm]
      rfl
    · exact ⟨rfl, by decide⟩

/-! ============================================================================
    2. Deployment vs. Observable Law Separation & Cross-Profile Checks
    ============================================================================ -/

def receiptPortProd : PortDescriptor :=
  { portId := 1
    law    := canonicalLaw .durable
    deploy := { label := "booking.receipt.us-west", endpoint := "127.0.0.1:9101",
                bufferCapacity := 256, physicalSlaTicks := 50 } }

def receiptPortStaging : PortDescriptor :=
  receiptPortProd.withDeployment
    { label := "booking.receipt.staging", endpoint := "127.0.0.1:19101",
      bufferCapacity := 512, physicalSlaTicks := 200 }

def receiptPortLossyEdit : PortDescriptor :=
  { receiptPortProd with law := canonicalLaw .bestEffort }

theorem ci_deployment_edit_preserves_semantic_law :
    SemanticallyEquivalent receiptPortProd receiptPortStaging ∧
    lawConsistent receiptPortStaging.law = true ∧
    ¬ SemanticallyEquivalent receiptPortProd receiptPortLossyEdit := by
  refine ⟨rfl, by decide, ?_⟩
  intro h
  have hk := congrArg ObservableProfileLaw.profileKind h
  cases hk

theorem ci_all_four_profiles_consistent_and_self_compatible :
    ∀ k : ProfileKind,
      lawConsistent (canonicalLaw k) = true ∧
      portSlotCompatible (canonicalLaw k) (canonicalLaw k) = true := by
  intro k
  exact ⟨canonicalLaw_consistent k, portSlotCompatible_refl _ (canonicalLaw_consistent k)⟩

theorem ci_cross_profile_mismatches_rejected :
    portSlotCompatible (canonicalLaw .durable) (canonicalLaw .bestEffort) = false ∧
    portSlotCompatible (canonicalLaw .durable) (canonicalLaw .supersedable) = false ∧
    portSlotCompatible (canonicalLaw .durable) (canonicalLaw .expiring) = false ∧
    portSlotCompatible (canonicalLaw .expiring) (canonicalLaw .bestEffort) = false ∧
    portSlotCompatible (canonicalLaw .supersedable) (canonicalLaw .bestEffort) = false := by
  decide

/-! ============================================================================
    3. Mixed-Decision, Post-Commit Expiry & Negative Witnesses
    ============================================================================ -/

theorem ci_mixed_decision_positive_and_negative_suite :
    -- Positive: booking receipt + optional sample (ready & saturated)
    (let dR := evalMixedTransition (S := Nat) (O := Nat) (E := Nat)
        10 0 sampleObs 20 (.ok 1) [bookingReceiptIntent, optionalSampleIntent] true
     let dS := evalMixedTransition (S := Nat) (O := Nat) (E := Nat)
        10 0 sampleObs 20 (.ok 1) [bookingReceiptIntent, optionalSampleIntent] false
     dR.committed = true ∧ dR.emittedEffects = [bookingReceiptIntent, optionalSampleIntent] ∧
     dS.committed = true ∧ dS.emittedEffects = [bookingReceiptIntent] ∧ dS.droppedOptionalCount = 1) ∧
    -- Optional sample cannot authorize a rejected business transition
    (let dRej := evalMixedTransition (S := Nat) (O := Nat) (E := Nat)
        10 5 sampleObs 20 (.reject 99) [optionalSampleIntent] true
     dRej.committed = false ∧ dRej.postState = 10 ∧ dRej.commitSeq = 5 ∧ dRej.emittedEffects = []) ∧
    -- Post-commit expiry retains durable obligation even at far future tick & new epoch
    evaluatePostCommitExpiry { ownerEpoch := 9, clockEpoch := 9, clockTick := 999999, authorityValid := false }
      bookingReceiptIntent (some 77) = .retainedActive bookingReceiptIntent ∧
    -- Expiring command at exact inclusive boundary (tick == 100) stays active, at 101 compensates
    (let expCmd : EffectIntent :=
       { effectId := 4001, portId := 4, law := canonicalLaw .expiring,
         payloadBytes := 32, initialized := true, capabilityGranted := true,
         epoch := 1, seq := 1, deadlineTick := some 100, secretPresent := false }
     evaluatePostCommitExpiry sampleObs expCmd (some 55) = .retainedActive expCmd ∧
     evaluatePostCommitExpiry { sampleObs with clockTick := 101 } expCmd (some 55) =
       .expiredCompensated 4001 55) := by
  decide

theorem ci_partial_supersedable_frame_rejected :
    let partialFrame : EffectIntent :=
      { effectId := 5001, portId := 5, law := canonicalLaw .supersedable,
        payloadBytes := 256, initialized := false, capabilityGranted := true,
        epoch := 1, seq := 1, deadlineTick := none, secretPresent := false }
    let d := evalMixedTransition (S := Nat) (O := Nat) (E := Nat)
      10 0 sampleObs 20 (.ok 1) [partialFrame] true
    d.committed = false ∧ d.postState = 10 ∧ d.emittedEffects = [] := by
  decide

theorem ci_cex1_optional_partial_frame_dropped :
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
    d.committed = true ∧ d.emittedEffects = [] ∧ d.droppedOptionalCount = 1 := by
  decide

theorem ci_cex2_mislabeled_durable_atomically_rejected :
    let cexMislabeledDurable : EffectIntent :=
      { bookingReceiptIntent with law := { canonicalLaw .durable with status := .optional } }
    let d := evalMixedTransition (S := Nat) (O := Nat) (E := Nat)
      10 3 sampleObs 20 (.ok 1) [cexMislabeledDurable] true
    let durC := durableProfileContract (AppS := Nat) (O := Nat) (E := Nat)
      (fun s => s = 10) (fun s => s ≤ 100)
    let st0 : DurableProfileState Nat :=
      { appState := 10, durableSeq := 3, ackedSeqs := [], outbox := [], volatile := 0 }
    let inp : DurableStepInput Nat Nat Nat :=
      { obs := sampleObs, nextAppState := 20, businessOutcome := .ok 1,
        proposedEffects := [cexMislabeledDurable] }
    d.committed = false ∧ d.postState = 10 ∧ d.commitSeq = 3 ∧
    d.outcome = .reject .invalidRequiredEffect ∧ d.emittedEffects = [] ∧
    ¬ durC.accept st0 inp := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro h
  have h2 := h.2
  revert h2
  decide

theorem ci_cex3_port_slot_compatible_enforces_pressure_ambiguity_and_queue_depth :
    let dur := canonicalLaw .durable
    let sup := canonicalLaw .supersedable
    let blockingDur : ObservableProfileLaw := { dur with blocksPrimaryOnPressure := true }
    let ambigSup : ObservableProfileLaw := { sup with preservesDuplicateAmbiguity := true }
    let shallowDur : ObservableProfileLaw :=
      { dur with payload := { dur.payload with boundedQueueDepth := 1 } }
    let deeperDur : ObservableProfileLaw :=
      { dur with payload := { dur.payload with boundedQueueDepth := 512 } }
    lawConsistent blockingDur = true ∧
    lawConsistent ambigSup = true ∧
    lawConsistent shallowDur = true ∧
    lawConsistent deeperDur = true ∧
    portSlotCompatible dur blockingDur = false ∧
    portSlotCompatible sup ambigSup = false ∧
    portSlotCompatible dur shallowDur = false ∧
    portSlotCompatible dur deeperDur = false := by
  decide

/-! ============================================================================
    4. Axiom Audit (`#print axioms` MUST be strictly subset of standard 3!)
    ============================================================================ -/

#print axioms WrelaTargets.Domains.Interactions.canonicalLaw_consistent
#print axioms WrelaTargets.Domains.Interactions.deployment_edit_preserves_semantics
#print axioms WrelaTargets.Domains.Interactions.mixed_all_required_validated_before_commit
#print axioms WrelaTargets.Domains.Interactions.mixed_commit_before_interact
#print axioms WrelaTargets.Domains.Interactions.mixed_atomic_rejection_preserves_state_and_zero_effects
#print axioms WrelaTargets.Domains.Interactions.mixed_optional_never_aborts_or_authorizes
#print axioms WrelaTargets.Domains.Interactions.mixed_preserves_cross_port_order
#print axioms WrelaTargets.Domains.Interactions.post_commit_expiry_never_deletes_durable
#print axioms WrelaTargets.Domains.Interactions.post_commit_expiry_enforces_expiring_rule
#print axioms WrelaTargets.Domains.Interactions.durableProfileContract_invPreserved
#print axioms WrelaTargets.Domains.Interactions.durableProfileContract_rejectPreserves
#print axioms WrelaTargets.Domains.Interactions.durableProfileContract_acceptIff
#print axioms WrelaTargets.Domains.Interactions.durableProfileContract_totalOnDomain
#print axioms WrelaTargets.Domains.Interactions.durableProfileSystemSpec_recovery_laws
#print axioms WrelaTargets.Domains.Interactions.pos_mixed_booking_receipt_and_optional_sample
#print axioms WrelaTargets.Domains.Interactions.neg_contradictory_deadline_and_recovery_rejected
#print axioms WrelaTargets.Domains.Interactions.neg_lossy_substitute_for_required_durable_rejected
#print axioms WrelaTargets.Domains.Interactions.neg_optional_sample_cannot_abort_committed_transition
#print axioms WrelaTargets.Domains.Interactions.neg_capability_free_adapter_write_rejected
#print axioms WrelaTargets.Domains.Interactions.neg_secret_widening_and_stale_expiring_rejected
#print axioms WrelaTargets.Domains.Interactions.neg_optional_partial_supersedable_frame_dropped
#print axioms WrelaTargets.Domains.Interactions.neg_mislabeled_durable_and_expiring_atomically_rejected
#print axioms WrelaCI.AuInteractionsTests.durable_profile_projects_to_g4_crashRecoveryRefines
#print axioms WrelaCI.AuInteractionsTests.durable_profile_contract_wellFormed_concrete
#print axioms WrelaCI.AuInteractionsTests.ci_cex1_optional_partial_frame_dropped
#print axioms WrelaCI.AuInteractionsTests.ci_cex2_mislabeled_durable_atomically_rejected
#print axioms WrelaCI.AuInteractionsTests.ci_cex3_port_slot_compatible_enforces_pressure_ambiguity_and_queue_depth

end WrelaCI.AuInteractionsTests
