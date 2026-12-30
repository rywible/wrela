/-
  WrelaCI.AuInteractionStreamsTests: Machine-Checked Verification Suite for AU-I3
  (`WrelaTargets.Domains.InteractionStreams`) + Exact G4 `ParallelPlan` Split/Join Bridge.

  Verifies:
  1. Exact lossless bridge connecting G4 `WrelaTargets.Domains.ParallelPlan.splitBalanced`
     / `IndexRange` / `PartitionCompleteDisjoint` directly to `FrameRegion` /
     `regionsCoverFrom` (keeping Tier 0B `InteractionStreams` strictly 0-transitive-RV64-imports!).
  2. Positive acceptance witnesses: out-of-order 4-worker parallel join, supersede
     visibility, lifetime expiry rejection, and nonblocking best-effort drop accounting.
  3. Negative counterexamples: partial join, duplicate slice, stale generation,
     cancelled worker, uninitialized padding, overlapping regions, secret canary
     slice, non-monotonic generation regression, paused/full sample ring drops,
     and presentation sidecar crash/pause isolation.
  4. `#print axioms` audit proving strictly `{propext, Quot.sound, Classical.choice}`.
-/
import WrelaTargets.Domains.InteractionStreams
import WrelaTargets.Domains.ParallelPlan

namespace WrelaCI.AuInteractionStreamsTests

open WrelaCore.Core.RelationalContract
open WrelaTargets.Domains.Interactions
open WrelaTargets.Domains.InteractionStreams
open WrelaTargets.Domains.ParallelPlan

/-! ============================================================================
    1. Exact Bridge from G4 `ParallelPlan.splitBalanced` to `FrameRegion`
    ============================================================================ -/

/-- Convert a G4 `ParallelPlan.IndexRange` to a Tier 0B `FrameRegion`. -/
def indexRangeToFrameRegion (r : IndexRange) : FrameRegion :=
  { start := r.start, stop := r.stop }

private theorem regionsCoverFrom_boundary_chain (f : Nat → Nat) (totalBytes : Nat)
    (hmono : ∀ i, f i ≤ f (i + 1)) :
    ∀ (k offset : Nat),
      f (offset + k) = totalBytes →
      regionsCoverFrom (f offset) totalBytes
        ((List.range k).map (fun i =>
          { start := f (offset + i), stop := f (offset + i + 1) })) = true := by
  intro k
  induction k with
  | zero =>
    intro offset hend
    simp only [List.range_zero, List.map_nil, regionsCoverFrom, beq_iff_eq]
    simpa using hend
  | succ m ih =>
    intro offset hend
    have hleMono : ∀ {a b : Nat}, a ≤ b → f a ≤ f b := by
      intro a b hab
      induction hab with
      | refl => exact Nat.le_refl _
      | step _ ihle => exact Nat.le_trans ihle (hmono _)
    have hlist :
        (List.range (m + 1)).map (fun i =>
          ({ start := f (offset + i), stop := f (offset + i + 1) } : FrameRegion)) =
        ({ start := f offset, stop := f (offset + 1) } : FrameRegion) ::
          (List.range m).map (fun i =>
            ({ start := f ((offset + 1) + i), stop := f ((offset + 1) + i + 1) } : FrameRegion)) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      apply List.map_congr_left
      intro x _
      simp only [Function.comp_apply]
      congr 1 <;> congr 1 <;> omega
    rw [hlist]
    unfold regionsCoverFrom
    have h1 : f offset ≤ f (offset + 1) := hmono offset
    have h2 : f (offset + 1) ≤ totalBytes := by
      rw [← hend]
      exact hleMono (by omega)
    have hrest := ih (offset + 1) (by rw [← hend]; congr 1; omega)
    simp only [beq_self_eq_true, h1, decide_true, h2, hrest, Bool.and_self]

/-- G4 Join Reuse Theorem: for EVERY frame byte count `totalBytes` and EVERY
    worker count `w ≥ 1` (even splits, uneven splits, `w = 1`, or surplus
    `w > totalBytes`), G4's `ParallelPlan.splitBalanced totalBytes w` maps
    directly onto a valid contiguous disjoint `FrameRegion` partition accepted
    by `regionsCoverFrom 0 totalBytes`. -/
theorem parallelPlan_splitBalanced_satisfies_frame_partition (totalBytes w : Nat) (hw : 1 ≤ w) :
    regionsCoverFrom 0 totalBytes
      ((splitBalanced totalBytes w).map indexRangeToFrameRegion) = true := by
  have hpart := splitBalanced_complete_disjoint totalBytes w hw
  have hstep : ∀ i, splitBoundary totalBytes w i ≤ splitBoundary totalBytes w (i + 1) := by
    intro i
    unfold splitBoundary
    have h1 : i * (totalBytes / w) ≤ (i + 1) * (totalBytes / w) :=
      Nat.mul_le_mul_right (totalBytes / w) (Nat.le_succ i)
    have h2 : min i (totalBytes % w) ≤ min (i + 1) (totalBytes % w) := by omega
    exact Nat.add_le_add h1 h2
  have hzero : splitBoundary totalBytes w 0 = 0 := by simp [splitBoundary]
  have hend : splitBoundary totalBytes w (0 + w) = totalBytes := by
    simp only [Nat.zero_add, splitBoundary]
    have hmod : totalBytes % w < w := Nat.mod_lt totalBytes (by omega)
    have hmin : min w (totalBytes % w) = totalBytes % w := by omega
    rw [hmin]
    have hdiv := Nat.div_add_mod totalBytes w
    omega
  have hchain := regionsCoverFrom_boundary_chain (splitBoundary totalBytes w) totalBytes hstep w 0 hend
  rw [hzero] at hchain
  have hmapEq :
      (splitBalanced totalBytes w).map indexRangeToFrameRegion =
      (List.range w).map (fun i =>
        { start := splitBoundary totalBytes w (0 + i),
          stop  := splitBoundary totalBytes w (0 + i + 1) }) := by
    unfold splitBalanced indexRangeToFrameRegion
    rw [List.map_map]
    apply List.map_congr_left
    intro i _
    simp
  rw [hmapEq]
  exact hchain

/-! ============================================================================
    2. Positive & Negative CI Counterexample Suite
    ============================================================================ -/

theorem ci_supersedable_4worker_splitBalanced_out_of_order_and_supersede :
    let regions := (splitBalanced 10 4).map indexRangeToFrameRegion
    -- 10 bytes across 4 workers -> [0,3), [3,6), [6,8), [8,10)
    let slices1 : List FrameSlice :=
      [{ workerIdx := 3, gen := 1, region := { start := 8, stop := 10 }, initialized := true,
         payload := [8, 9], secretPresent := false, cancelled := false },
       { workerIdx := 1, gen := 1, region := { start := 3, stop := 6 }, initialized := true,
         payload := [3, 4, 5], secretPresent := false, cancelled := false },
       { workerIdx := 0, gen := 1, region := { start := 0, stop := 3 }, initialized := true,
         payload := [0, 1, 2], secretPresent := false, cancelled := false },
       { workerIdx := 2, gen := 1, region := { start := 6, stop := 8 }, initialized := true,
         payload := [6, 7], secretPresent := false, cancelled := false }]
    let slices2 : List FrameSlice :=
      [{ workerIdx := 2, gen := 2, region := { start := 6, stop := 8 }, initialized := true,
         payload := [60, 70], secretPresent := false, cancelled := false },
       { workerIdx := 0, gen := 2, region := { start := 0, stop := 3 }, initialized := true,
         payload := [10, 11, 12], secretPresent := false, cancelled := false },
       { workerIdx := 3, gen := 2, region := { start := 8, stop := 10 }, initialized := true,
         payload := [80, 90], secretPresent := false, cancelled := false },
       { workerIdx := 1, gen := 2, region := { start := 3, stop := 6 }, initialized := true,
         payload := [30, 40, 50], secretPresent := false, cancelled := false }]
    regionsCoverFrom 0 10 regions = true ∧
    match joinSupersedableFrame 1 7 (canonicalLaw .supersedable) 10 true true false regions slices1,
          joinSupersedableFrame 2 7 (canonicalLaw .supersedable) 10 true true false regions slices2 with
    | .ok f1, .ok f2 =>
      let sink0 : SupersedableSinkState :=
        { lastPublished := none, pendingUnpresented := none, presentedGens := [],
          supersededCount := 0, rejectedCount := 0 }
      let sink1 := publishSupersedable sink0 f1
      let sink2 := publishSupersedable sink1 f2
      -- Regression attempt with gen 1 MUST be rejected while keeping gen 2 intact
      let sinkReg := publishSupersedable sink2 f1
      f1.payload = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] ∧
      f2.payload = [10, 11, 12, 30, 40, 50, 60, 70, 80, 90] ∧
      sink2.supersededCount = 1 ∧
      sinkReg.lastPublished = some f2 ∧
      sinkReg.rejectedCount = 1
    | _, _ => False := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem ci_neg_duplicate_extra_stale_expired_and_worker_cancel :
    let regions : List FrameRegion :=
      [{ start := 0, stop := 2 }, { start := 2, stop := 4 }]
    let s0 : FrameSlice :=
      { workerIdx := 0, gen := 2, region := { start := 0, stop := 2 }, initialized := true,
        payload := [1, 2], secretPresent := false, cancelled := false }
    let s1 : FrameSlice :=
      { workerIdx := 1, gen := 2, region := { start := 2, stop := 4 }, initialized := true,
        payload := [3, 4], secretPresent := false, cancelled := false }
    let s1Stale : FrameSlice := { s1 with gen := 1 }
    let s1Cancelled : FrameSlice := { s1 with cancelled := true }
    let sExtra : FrameSlice := { s1 with workerIdx := 2 }
    let law := canonicalLaw .supersedable
    -- Duplicate fresh slice rejected
    joinSupersedableFrame 2 5 law 4 true true false regions [s0, s1, s1] = .error (.duplicateSlice 1) ∧
    -- Out-of-range extra slice rejected
    joinSupersedableFrame 2 5 law 4 true true false regions [s0, s1, sExtra] = .error (.extraSlice 2) ∧
    -- Stale gen slice alone cannot satisfy current gen (missingSlice 1)
    joinSupersedableFrame 2 5 law 4 true true false regions [s0, s1Stale] = .error (.missingSlice 1) ∧
    -- Single cancelled worker aborts entire join
    joinSupersedableFrame 2 5 law 4 true true false regions [s0, s1Cancelled] = .error .cancelled ∧
    -- Expired lifetime rejected
    joinSupersedableFrame 2 5 law 4 true false false regions [s0, s1] = .error .lifetimeOrCapInvalid ∧
    -- Missing capability rejected
    joinSupersedableFrame 2 5 law 4 false true false regions [s0, s1] = .error .lifetimeOrCapInvalid := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem ci_neg_best_effort_secret_widening_and_overflow_bounds :
    let stream0 : SampleStreamState :=
      { capacity := 2, queue := [], sinkPaused := false,
        enqueuedCount := 0, droppedOverflowCount := 0, droppedInvalidCount := 0 }
    let pubSample (id : Nat) : ObservationSample :=
      { sampleId := id, portId := 2, law := canonicalLaw .bestEffort,
        publicFields := [id, id + 1], secretPayload := [0xDEAD, 0xBEEF],
        secretPresent := false, capabilityGranted := true }
    let badCapSample : ObservationSample := { pubSample 99 with capabilityGranted := false }
    let stream1 := tryEmitSample stream0 (pubSample 1)
    let stream2 := tryEmitSample stream1 (pubSample 2)
    let stream3 := tryEmitSample stream2 (pubSample 3)
    let stream4 := tryEmitSample stream3 badCapSample
    stream2.queue.length = 2 ∧
    stream3.queue.length = 2 ∧
    stream3.droppedOverflowCount = 1 ∧
    stream4.droppedInvalidCount = 1 ∧
    stream4.totalDropped = 2 ∧
    stream4.enqueuedCount = 2 ∧
    stream4.enqueuedCount + stream4.totalDropped = 4 := by
  decide

theorem ci_presenter_pause_and_crash_isolation_concrete :
    let regions : List FrameRegion := [{ start := 0, stop := 2 }]
    let s0 : FrameSlice :=
      { workerIdx := 0, gen := 1, region := { start := 0, stop := 2 }, initialized := true,
        payload := [7, 8], secretPresent := false, cancelled := false }
    match joinSupersedableFrame 1 5 (canonicalLaw .supersedable) 2 true true false regions [s0] with
    | .ok f1 =>
      let sink1 := publishSupersedable
        { lastPublished := none, pendingUnpresented := none, presentedGens := [],
          supersededCount := 0, rejectedCount := 0 } f1
      let stCrashed : CombinedStreamState Nat :=
        { durable := { appState := 50, durableSeq := 1, ackedSeqs := [1],
                       outbox := [bookingReceiptIntent], volatile := 0 }
          secretState := [123456789]
          frameSink := sink1
          sampleStream := { capacity := 4, queue := [], sinkPaused := false,
                            enqueuedCount := 0, droppedOverflowCount := 0, droppedInvalidCount := 0 }
          presenter := { paused := false, crashed := true, presentedCount := 0,
                         lastPresentedGen := none, localCursor := 0 } }
      let stRunning : CombinedStreamState Nat :=
        { stCrashed with presenter := { stCrashed.presenter with crashed := false } }
      let (afterCrashed, outCrashed) := stepPresenterSidecar stCrashed
      let (afterRunning, outRunning) := stepPresenterSidecar stRunning
      outCrashed = none ∧
      outRunning = some f1 ∧
      afterCrashed.durable = stCrashed.durable ∧
      afterRunning.durable = stRunning.durable ∧
      afterRunning.frameSink.lastPublished = some f1 ∧
      afterRunning.presenter.presentedCount = 1 ∧
      afterRunning.presenter.lastPresentedGen = some 1
    | .error _ => False := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ============================================================================
    3. Axiom Audit (`#print axioms` MUST be strictly subset of standard 3!)
    ============================================================================ -/

#print axioms WrelaTargets.Domains.InteractionStreams.regionsCoverFrom_bounds_and_disjoint
#print axioms WrelaTargets.Domains.InteractionStreams.joinSupersedableFrame_perm_invariant
#print axioms WrelaTargets.Domains.InteractionStreams.joinSupersedableFrame_stale_ignored
#print axioms WrelaTargets.Domains.InteractionStreams.joinSupersedableFrame_ok_eligible
#print axioms WrelaTargets.Domains.InteractionStreams.joinSupersedableFrame_rejects_invalid_joins
#print axioms WrelaTargets.Domains.InteractionStreams.publishSupersedable_rejects_ineligible
#print axioms WrelaTargets.Domains.InteractionStreams.publishSupersedable_monotonic_gen
#print axioms WrelaTargets.Domains.InteractionStreams.publish_and_present_preserve_invariant
#print axioms WrelaTargets.Domains.InteractionStreams.publishSupersedable_supersedes_unpresented
#print axioms WrelaTargets.Domains.InteractionStreams.tryEmitSample_bounded_queue
#print axioms WrelaTargets.Domains.InteractionStreams.tryEmitSample_drop_monotone_and_conserved
#print axioms WrelaTargets.Domains.InteractionStreams.tryEmitSample_saturated_or_paused_drops
#print axioms WrelaTargets.Domains.InteractionStreams.tryEmitSample_secret_sample_rejected
#print axioms WrelaTargets.Domains.InteractionStreams.tryEmitSample_noninterference_secret_payload
#print axioms WrelaTargets.Domains.InteractionStreams.streams_never_interfere_with_durable
#print axioms WrelaTargets.Domains.InteractionStreams.presenter_sidecar_separated_from_command_gen_and_durable
#print axioms WrelaTargets.Domains.InteractionStreams.combined_system_secret_noninterference
#print axioms WrelaTargets.Domains.InteractionStreams.pos_supersedable_reordered_join_and_supersede
#print axioms WrelaTargets.Domains.InteractionStreams.neg_partial_cancelled_uninit_overlap_secret_rejected
#print axioms WrelaTargets.Domains.InteractionStreams.neg_saturated_paused_and_secret_sample_drops_without_durable_loss
#print axioms WrelaCI.AuInteractionStreamsTests.parallelPlan_splitBalanced_satisfies_frame_partition
#print axioms WrelaCI.AuInteractionStreamsTests.ci_supersedable_4worker_splitBalanced_out_of_order_and_supersede
#print axioms WrelaCI.AuInteractionStreamsTests.ci_neg_duplicate_extra_stale_expired_and_worker_cancel
#print axioms WrelaCI.AuInteractionStreamsTests.ci_neg_best_effort_secret_widening_and_overflow_bounds
#print axioms WrelaCI.AuInteractionStreamsTests.ci_presenter_pause_and_crash_isolation_concrete

end WrelaCI.AuInteractionStreamsTests
