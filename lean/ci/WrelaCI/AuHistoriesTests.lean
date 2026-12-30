/-
  WrelaCI.AuHistoriesTests: Machine-checked CI verification suite for AU-R2
  (`WrelaCore.Refinement.Histories` and `WrelaTargets.Domains.Linearizability`).

  Verifies:
  1. Positive multi-client concurrent bounded register trace with 3 overlapping
     clients, disjoint owners (`key 0 ≠ key 1`), contended same-key CAS
     serialization (`key 0`), bounded silent scrubbing (`WFStutter`), and
     crash-cut committed pending obligation preservation across recovery —
     proved `WellFormedHistory`, `Linearizable`, version-serialized, and
     disjoint-owner local.
  2. Legal history projection preservation (`legalHistory_refinement_preserves`)
     and `ObsMap` composition on `concReg_refines_absReg`.
  3. Progress under explicit `FairnessAssumption` (`progress_under_fairness`)
     AND formal safety-vs-liveness separation (`safety_does_not_imply_liveness`).
  4. Stateful disjoint-owner product linearizability
     (`disjoint_product_preserves_linearizable`).
  5. Finite `ScheduleSample` vs universal `Linearizable` separation
     (`scheduleSample_not_implies_linearizable`).
  6. ALL mandatory concrete machine-checked negative counterexamples:
     (1) `neg_stale_read_after_completed_write`
     (2) `neg_omitted_pending_at_recover`, `neg_omitted_pending_in_witness`,
         and `neg_post_crash_stale_read_omits_committed`
     (3) `neg_infinite_internal_stutter`
     (4) `neg_overlapping_effects_break_locality`
     (5) `neg_unfair_no_internal_fails_EventualResponse` and
         `neg_nondet_infinite_loop_fails_EventualResponse`

  Architectural invariants:
  - ZERO transitive imports of `WrelaCore.Isa.Rv64`!
  - Soundness discipline: strictly `{propext, Quot.sound, Classical.choice}`;
    zero `sorry`, custom axioms, `native_decide`, `bv_decide`, `unsafe`,
    `partial`, `implemented_by`, or floats.
-/
import WrelaCore.Refinement.Histories
import WrelaTargets.Domains.Linearizability

namespace WrelaCI.AuHistoriesTests

open WrelaCore.Core.RelationalContract
open WrelaCore.Refinement
open WrelaTargets.Domains.Linearizability

/-! ============================================================================
    SECTION 1: Positive Bounded Register Multi-Client Concurrent Trace Witness
               (>= 2 Overlapping Clients, Disjoint Owners, Contended Key, Crash Cut)
    ============================================================================ -/

/-- Concrete 3-client overlapping schedule exercising:
    - Contended key 0 (`owner = 0`): Client 0 (`write 42`, `cid=1`) overlaps with
      Client 1 (`cas expectedVer=1 newVal=99`, `cid=2`), followed by crash/recovery
      while committed `cid=2` is still pending response, then post-recovery `read` (`cid=4`).
    - Disjoint owner key 1 (`owner = 1`): Client 2 (`write 7`, `cid=3`) overlaps
      concurrently with both key-0 clients without interference.
    - Bounded internal `silentScrub` housekeeping step. -/
def multiClientActions : List ConcRegAction :=
  [ .invoke 1 0 (.write 0 42)
  , .invoke 2 1 (.cas 0 1 99)
  , .invoke 3 2 (.write 1 7)
  , .commit 1
  , .commit 3
  , .commit 2
  , .silentScrub
  , .respond 1 0 0 (.wrote 1)
  , .crash 1 0 [2]
  , .recover 1 0 [2]
  , .respond 3 2 1 (.wrote 1)
  , .respond 2 1 0 (.casOk 2)
  , .invoke 4 1 (.read 0)
  , .commit 4
  , .respond 4 1 0 (.readVal 99 2) ]

/-- Emitted observable concurrent history of `multiClientActions`. -/
def multiClientHistory : History RegOp RegRes :=
  multiClientActions.filterMap concRegEmit

/-- Proof that `multiClientActions` is a genuine concrete `ExecSteps (ConcRegStep 2 1000)`
    trace from `concRegInit` and therefore universally satisfies `WellFormedHistory` and
    `Linearizable (absRegSeqSpec 2 1000)` via `concReg_stepTraceToHistory`! -/
theorem pos_multi_client_contended_and_disjoint_linearizable :
    WellFormedHistory multiClientHistory ∧
    Linearizable (absRegSeqSpec 2 1000) multiClientHistory := by
  let s0 : ConcRegState := ⟨initRegState, [], [], [], fun _ => false, fun _ => 0, 1, [], []⟩
  have hInit : concRegInit s0 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  let s1 : ConcRegState :=
    { s0 with
      invoked := [⟨1, 0, .write 0 42⟩]
      usedIds := [1]
      hist    := [.invoke 1 0 0 (.write 0 42)] }
  let s2 : ConcRegState :=
    { s1 with
      invoked := [⟨1, 0, .write 0 42⟩, ⟨2, 1, .cas 0 1 99⟩]
      usedIds := [2, 1]
      hist    := s1.hist ++ [.invoke 2 1 0 (.cas 0 1 99)] }
  let s3 : ConcRegState :=
    { s2 with
      invoked := [⟨1, 0, .write 0 42⟩, ⟨2, 1, .cas 0 1 99⟩, ⟨3, 2, .write 1 7⟩]
      usedIds := [3, 2, 1]
      hist    := s2.hist ++ [.invoke 3 2 1 (.write 1 7)] }
  let c4 := (absRegEval s3.cells (.write 0 42)).1
  let s4 : ConcRegState :=
    { s3 with
      cells   := c4
      invoked := [⟨2, 1, .cas 0 1 99⟩, ⟨3, 2, .write 1 7⟩]
      ready   := [⟨1, 0, .write 0 42, .wrote 1⟩]
      linSeq  := [⟨1, 0, 0, .write 0 42, .wrote 1⟩] }
  let c5 := (absRegEval c4 (.write 1 7)).1
  let s5 : ConcRegState :=
    { s4 with
      cells   := c5
      invoked := [⟨2, 1, .cas 0 1 99⟩]
      ready   := [⟨1, 0, .write 0 42, .wrote 1⟩, ⟨3, 2, .write 1 7, .wrote 1⟩]
      linSeq  := s4.linSeq ++ [⟨3, 2, 1, .write 1 7, .wrote 1⟩] }
  have hc5k0 : c5 0 = ⟨42, 1⟩ := by
    simp [c5, c4, s3, s2, s1, s0, absRegEval, initRegState]
  have heval2 : absRegEval c5 (.cas 0 1 99) =
      (fun k' => if k' = 0 then ⟨99, 2⟩ else c5 k', .casOk 2) := by
    simp [absRegEval, hc5k0]
  let c6 := (absRegEval c5 (.cas 0 1 99)).1
  let s6 : ConcRegState :=
    { s5 with
      cells   := c6
      invoked := []
      ready   := [⟨1, 0, .write 0 42, .wrote 1⟩, ⟨3, 2, .write 1 7, .wrote 1⟩,
                  ⟨2, 1, .cas 0 1 99, .casOk 2⟩]
      linSeq  := s5.linSeq ++ [⟨2, 1, 0, .cas 0 1 99, .casOk 2⟩] }
  let s7 : ConcRegState := { s6 with scrubRank := 0 }
  let s8 : ConcRegState :=
    { s7 with
      ready := [⟨3, 2, .write 1 7, .wrote 1⟩, ⟨2, 1, .cas 0 1 99, .casOk 2⟩]
      hist  := s7.hist ++ [.respond 1 0 0 (.wrote 1)] }
  let s9 : ConcRegState :=
    { s8 with
      crashed := fun k => if k = 0 then true else s8.crashed k
      crashEp := fun k => if k = 0 then 1 else s8.crashEp k
      hist    := s8.hist ++ [.crashCut 1 0 [2]] }
  let s10 : ConcRegState :=
    { s9 with
      crashed := fun k => if k = 0 then false else s9.crashed k
      hist    := s9.hist ++ [.recover 1 0 [2]] }
  let s11 : ConcRegState :=
    { s10 with
      ready := [⟨2, 1, .cas 0 1 99, .casOk 2⟩]
      hist  := s10.hist ++ [.respond 3 2 1 (.wrote 1)] }
  let s12 : ConcRegState :=
    { s11 with
      ready := []
      hist  := s11.hist ++ [.respond 2 1 0 (.casOk 2)] }
  let s13 : ConcRegState :=
    { s12 with
      invoked := [⟨4, 1, .read 0⟩]
      usedIds := [4, 3, 2, 1]
      hist    := s12.hist ++ [.invoke 4 1 0 (.read 0)] }
  have hc6k0 : c6 0 = ⟨99, 2⟩ := by
    simp [c6, heval2]
  have heval4 : absRegEval c6 (.read 0) = (c6, .readVal 99 2) := by
    simp [absRegEval, hc6k0]
  let s14 : ConcRegState :=
    { s13 with
      cells   := c6
      invoked := []
      ready   := [⟨4, 1, .read 0, .readVal 99 2⟩]
      linSeq  := s13.linSeq ++ [⟨4, 1, 0, .read 0, .readVal 99 2⟩] }
  let s15 : ConcRegState :=
    { s14 with
      ready := []
      hist  := s14.hist ++ [.respond 4 1 0 (.readVal 99 2)] }
  have hst1 : ConcRegStep 2 1000 s0 (.invoke 1 0 (.write 0 42)) s1 :=
    ConcRegStep.invoke ⟨by decide, by decide⟩ (by simp [s0]) rfl
  have hst2 : ConcRegStep 2 1000 s1 (.invoke 2 1 (.cas 0 1 99)) s2 :=
    ConcRegStep.invoke ⟨by decide, by decide⟩ (by simp [s1]) rfl
  have hst3 : ConcRegStep 2 1000 s2 (.invoke 3 2 (.write 1 7)) s3 :=
    ConcRegStep.invoke ⟨by decide, by decide⟩ (by simp [s2]) rfl
  have hst4 : ConcRegStep 2 1000 s3 (.commit 1) s4 := by
    simpa [s4, c4, s3, s2, s1, s0, absRegEval, initRegState, RegOp.keyOf] using
      (ConcRegStep.commit (K := 2) (maxVal := 1000) (s := s3) (rec := ⟨1, 0, .write 0 42⟩)
        (List.Mem.head _) rfl)
  have hst5 : ConcRegStep 2 1000 s4 (.commit 3) s5 := by
    simpa [s5, c5, s4, c4, s3, s2, s1, s0, absRegEval, initRegState, RegOp.keyOf] using
      (ConcRegStep.commit (K := 2) (maxVal := 1000) (s := s4) (rec := ⟨3, 2, .write 1 7⟩)
        (List.Mem.tail _ (List.Mem.head _)) rfl)
  have hst6 : ConcRegStep 2 1000 s5 (.commit 2) s6 := by
    have hraw := ConcRegStep.commit (K := 2) (maxVal := 1000) (s := s5) (rec := ⟨2, 1, .cas 0 1 99⟩)
      (List.Mem.head _) rfl
    have hres2 : (absRegEval s5.cells (.cas 0 1 99)).2 = .casOk 2 := by
      change (absRegEval c5 (.cas 0 1 99)).2 = .casOk 2
      rw [heval2]
    simpa [s6, c6, s5, hres2, RegOp.keyOf] using hraw
  have hst7 : ConcRegStep 2 1000 s6 .silentScrub s7 :=
    ConcRegStep.silentScrub (by show 0 < 1; decide)
  have hst8 : ConcRegStep 2 1000 s7 (.respond 1 0 0 (.wrote 1)) s8 :=
    ConcRegStep.respond (rec := ⟨1, 0, .write 0 42, .wrote 1⟩) (List.Mem.head _) rfl
  have hst9 : ConcRegStep 2 1000 s8 (.crash 1 0 [2]) s9 :=
    ConcRegStep.crash (ow := 0) (by decide) rfl
  have hst10 : ConcRegStep 2 1000 s9 (.recover 1 0 [2]) s10 :=
    ConcRegStep.recover (ow := 0) (by decide) rfl
  have hst11 : ConcRegStep 2 1000 s10 (.respond 3 2 1 (.wrote 1)) s11 :=
    ConcRegStep.respond (rec := ⟨3, 2, .write 1 7, .wrote 1⟩) (List.Mem.head _) rfl
  have hst12 : ConcRegStep 2 1000 s11 (.respond 2 1 0 (.casOk 2)) s12 :=
    ConcRegStep.respond (rec := ⟨2, 1, .cas 0 1 99, .casOk 2⟩) (List.Mem.head _) rfl
  have hst13 : ConcRegStep 2 1000 s12 (.invoke 4 1 (.read 0)) s13 :=
    ConcRegStep.invoke (by show 0 < 2; decide) (by simp [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3]) rfl
  have hst14 : ConcRegStep 2 1000 s13 (.commit 4) s14 := by
    have hraw := ConcRegStep.commit (K := 2) (maxVal := 1000) (s := s13) (rec := ⟨4, 1, .read 0⟩)
      (List.Mem.head _) rfl
    have hres4 : (absRegEval s13.cells (.read 0)).2 = .readVal 99 2 := by
      change (absRegEval c6 (.read 0)).2 = .readVal 99 2
      rw [heval4]
    have hst4eq : (absRegEval s13.cells (.read 0)).1 = c6 := by
      change (absRegEval c6 (.read 0)).1 = c6
      rw [heval4]
    simpa [s14, s13, s12, hres4, hst4eq, RegOp.keyOf] using hraw
  have hst15 : ConcRegStep 2 1000 s14 (.respond 4 1 0 (.readVal 99 2)) s15 :=
    ConcRegStep.respond (rec := ⟨4, 1, .read 0, .readVal 99 2⟩) (List.Mem.head _) rfl
  have hExec : ExecSteps (ConcRegStep 2 1000) s0 multiClientActions s15 :=
    ExecSteps.cons hst1 (ExecSteps.cons hst2 (ExecSteps.cons hst3
      (ExecSteps.cons hst4 (ExecSteps.cons hst5 (ExecSteps.cons hst6
        (ExecSteps.cons hst7 (ExecSteps.cons hst8 (ExecSteps.cons hst9
          (ExecSteps.cons hst10 (ExecSteps.cons hst11 (ExecSteps.cons hst12
            (ExecSteps.cons hst13 (ExecSteps.cons hst14
              (ExecSteps.cons hst15 (ExecSteps.nil _)))))))))))))))
  exact ⟨(concReg_stepTraceToHistory 2 1000).trace_wellFormed s0 multiClientActions s15 hInit hExec,
         (concReg_stepTraceToHistory 2 1000).trace_linearizable s0 multiClientActions s15 hInit hExec⟩

/-- Contended same-key serialization witness: on key 0, call 1 (`write 42 -> wrote 1`)
    and call 2 (`cas 1 99 -> casOk 2`) strictly serialize with `1 < 2`! -/
theorem pos_same_key_contended_versions_strictly_increase :
    let seq : SeqHistory RegOp RegRes :=
      [ ⟨1, 0, 0, .write 0 42, .wrote 1⟩
      , ⟨3, 2, 1, .write 1 7, .wrote 1⟩
      , ⟨2, 1, 0, .cas 0 1 99, .casOk 2⟩
      , ⟨4, 1, 0, .read 0, .readVal 99 2⟩ ]
    (∃ stFin, AbsRegSeqExec 2 1000 initRegState seq stFin) ∧ (1 : Nat) < 2 := by
  let st1 := (absRegEval initRegState (.write 0 42)).1
  let st2 := (absRegEval st1 (.write 1 7)).1
  let st3 := (absRegEval st2 (.cas 0 1 99)).1
  let st4 := (absRegEval st3 (.read 0)).1
  have hr2 : (absRegEval st1 (.write 1 7)).2 = .wrote 1 := by simp [st1, absRegEval, initRegState]
  have hr3 : (absRegEval st2 (.cas 0 1 99)).2 = .casOk 2 := by simp [st2, st1, absRegEval, initRegState]
  have hr4 : (absRegEval st3 (.read 0)).2 = .readVal 99 2 := by simp [st3, st2, st1, absRegEval, initRegState]
  have hex : AbsRegSeqExec 2 1000 initRegState
      [ ⟨1, 0, 0, .write 0 42, .wrote 1⟩
      , ⟨3, 2, 1, .write 1 7, .wrote 1⟩
      , ⟨2, 1, 0, .cas 0 1 99, .casOk 2⟩
      , ⟨4, 1, 0, .read 0, .readVal 99 2⟩ ] st4 :=
    AbsRegSeqExec.cons rfl ⟨by decide, by decide⟩ rfl
      (AbsRegSeqExec.cons rfl ⟨by decide, by decide⟩ hr2
        (AbsRegSeqExec.cons rfl ⟨by decide, by decide⟩ hr3
          (AbsRegSeqExec.cons rfl (by show 0 < 2; decide) hr4
            (AbsRegSeqExec.nil st4))))
  have hlt := concReg_same_key_serialized hex 0 2
    ⟨1, 0, 0, .write 0 42, .wrote 1⟩ ⟨2, 1, 0, .cas 0 1 99, .casOk 2⟩ 0 1 2
    (by decide) rfl rfl rfl rfl (Or.inl rfl) (Or.inr rfl)
  exact ⟨⟨st4, hex⟩, hlt⟩

/-- Disjoint-owner locality witness explicitly invoking `concReg_disjoint_keys_local`
    on an overlapping 2-client, 2-key concurrent history (`owner 0` vs `owner 1`)! -/
theorem pos_disjoint_owners_locality_register :
    let hDisj : History RegOp RegRes :=
      [ .invoke 1 0 0 (.write 0 42)
      , .invoke 2 1 1 (.write 1 7)
      , .respond 2 1 1 (.wrote 1)
      , .respond 1 0 0 (.wrote 1) ]
    Linearizable (absRegSeqSpec 2 1000) hDisj := by
  let hDisj : History RegOp RegRes :=
    [ .invoke 1 0 0 (.write 0 42)
    , .invoke 2 1 1 (.write 1 7)
    , .respond 2 1 1 (.wrote 1)
    , .respond 1 0 0 (.wrote 1) ]
  -- Obtain `WellFormedHistory hDisj` from a real `ConcRegStep 2 1000` trace
  let s0 : ConcRegState := ⟨initRegState, [], [], [], fun _ => false, fun _ => 0, 0, [], []⟩
  let s1 : ConcRegState := { s0 with invoked := [⟨1, 0, .write 0 42⟩], usedIds := [1], hist := [.invoke 1 0 0 (.write 0 42)] }
  let s2 : ConcRegState := { s1 with invoked := [⟨1, 0, .write 0 42⟩, ⟨2, 1, .write 1 7⟩], usedIds := [2, 1], hist := s1.hist ++ [.invoke 2 1 1 (.write 1 7)] }
  let c3 := (absRegEval s2.cells (.write 1 7)).1
  let s3 : ConcRegState := { s2 with cells := c3, invoked := [⟨1, 0, .write 0 42⟩], ready := [⟨2, 1, .write 1 7, .wrote 1⟩], linSeq := [⟨2, 1, 1, .write 1 7, .wrote 1⟩] }
  let s4 : ConcRegState := { s3 with ready := [], hist := s3.hist ++ [.respond 2 1 1 (.wrote 1)] }
  let c5 := (absRegEval c3 (.write 0 42)).1
  let s5 : ConcRegState := { s4 with cells := c5, invoked := [], ready := [⟨1, 0, .write 0 42, .wrote 1⟩], linSeq := s4.linSeq ++ [⟨1, 0, 0, .write 0 42, .wrote 1⟩] }
  let s6 : ConcRegState := { s5 with ready := [], hist := s5.hist ++ [.respond 1 0 0 (.wrote 1)] }
  have hwAll : WellFormedHistory hDisj :=
    (concReg_stepTraceToHistory 2 1000).trace_wellFormed s0
      [.invoke 1 0 (.write 0 42), .invoke 2 1 (.write 1 7), .commit 2, .respond 2 1 1 (.wrote 1), .commit 1, .respond 1 0 0 (.wrote 1)]
      s6 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      (ExecSteps.cons (ConcRegStep.invoke ⟨by decide, by decide⟩ (by simp [s0]) rfl)
        (ExecSteps.cons (ConcRegStep.invoke ⟨by decide, by decide⟩ (by simp [s0]) rfl)
          (ExecSteps.cons (by simpa [s3, c3, s2, s1, s0, absRegEval, initRegState, RegOp.keyOf] using
              (ConcRegStep.commit (K := 2) (maxVal := 1000) (s := s2) (rec := ⟨2, 1, .write 1 7⟩)
                (List.Mem.tail _ (List.Mem.head _)) rfl))
            (ExecSteps.cons (ConcRegStep.respond (rec := ⟨2, 1, .write 1 7, .wrote 1⟩) (List.Mem.head _) rfl)
              (ExecSteps.cons (by simpa [s5, c5, s4, s3, c3, s2, s1, s0, absRegEval, initRegState, RegOp.keyOf] using
                  (ConcRegStep.commit (K := 2) (maxVal := 1000) (s := s4) (rec := ⟨1, 0, .write 0 42⟩)
                    (List.Mem.head _) rfl))
                (ExecSteps.cons (ConcRegStep.respond (rec := ⟨1, 0, .write 0 42, .wrote 1⟩) (List.Mem.head _) rfl)
                  (ExecSteps.nil _)))))))
  -- Prove per-owner linearizability independently for key 0 and key 1:
  have hlin0 : Linearizable (absRegSeqSpec 2 1000) (filterOwner 0 hDisj) := by
    have h0eq : filterOwner 0 hDisj = [.invoke 1 0 0 (.write 0 42), .respond 1 0 0 (.wrote 1)] := rfl
    rw [h0eq]
    let t0 : ConcRegState := ⟨initRegState, [], [], [], fun _ => false, fun _ => 0, 0, [], []⟩
    let t1 : ConcRegState := { t0 with invoked := [⟨1, 0, .write 0 42⟩], usedIds := [1], hist := [.invoke 1 0 0 (.write 0 42)] }
    let t2 : ConcRegState := { t1 with cells := (absRegEval initRegState (.write 0 42)).1, invoked := [], ready := [⟨1, 0, .write 0 42, .wrote 1⟩], linSeq := [⟨1, 0, 0, .write 0 42, .wrote 1⟩] }
    let t3 : ConcRegState := { t2 with ready := [], hist := [.invoke 1 0 0 (.write 0 42), .respond 1 0 0 (.wrote 1)] }
    exact (concReg_stepTraceToHistory 2 1000).trace_linearizable t0
      [.invoke 1 0 (.write 0 42), .commit 1, .respond 1 0 0 (.wrote 1)] t3
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      (ExecSteps.cons (ConcRegStep.invoke ⟨by decide, by decide⟩ (by simp [t0]) rfl)
        (ExecSteps.cons (ConcRegStep.commit (rec := ⟨1, 0, .write 0 42⟩) (List.Mem.head _) rfl)
          (ExecSteps.cons (ConcRegStep.respond (rec := ⟨1, 0, .write 0 42, .wrote 1⟩) (List.Mem.head _) rfl)
            (ExecSteps.nil _))))
  have hlin1 : Linearizable (absRegSeqSpec 2 1000) (filterOwner 1 hDisj) := by
    have h1eq : filterOwner 1 hDisj = [.invoke 2 1 1 (.write 1 7), .respond 2 1 1 (.wrote 1)] := rfl
    rw [h1eq]
    let t0 : ConcRegState := ⟨initRegState, [], [], [], fun _ => false, fun _ => 0, 0, [], []⟩
    let t1 : ConcRegState := { t0 with invoked := [⟨2, 1, .write 1 7⟩], usedIds := [2], hist := [.invoke 2 1 1 (.write 1 7)] }
    let t2 : ConcRegState := { t1 with cells := (absRegEval initRegState (.write 1 7)).1, invoked := [], ready := [⟨2, 1, .write 1 7, .wrote 1⟩], linSeq := [⟨2, 1, 1, .write 1 7, .wrote 1⟩] }
    let t3 : ConcRegState := { t2 with ready := [], hist := [.invoke 2 1 1 (.write 1 7), .respond 2 1 1 (.wrote 1)] }
    exact (concReg_stepTraceToHistory 2 1000).trace_linearizable t0
      [.invoke 2 1 (.write 1 7), .commit 2, .respond 2 1 1 (.wrote 1)] t3
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      (ExecSteps.cons (ConcRegStep.invoke ⟨by decide, by decide⟩ (by simp [t0]) rfl)
        (ExecSteps.cons (ConcRegStep.commit (rec := ⟨2, 1, .write 1 7⟩) (List.Mem.head _) rfl)
          (ExecSteps.cons (ConcRegStep.respond (rec := ⟨2, 1, .write 1 7, .wrote 1⟩) (List.Mem.head _) rfl)
            (ExecSteps.nil _))))
  exact concReg_disjoint_keys_local hwAll
    (fun ev hev => by simp at hev; rcases hev with rfl | rfl | rfl | rfl <;> simp [HistoryEvent.ownerOf])
    hlin0 hlin1

/-! ============================================================================
    SECTION 2: Legal History Projection & Progress under Explicit Fairness
    ============================================================================ -/

/-- Legal concrete history of `concSerialLayer` (write, bounded silent scrub,
    durable crash/recovery, read) projects cleanly via `projectHistory concRegObsMap`
    to a legal abstract history of `absRegLayer`! -/
theorem pos_legal_history_projection_preservation :
    let hC : History RegOp (Outcome RegRes RegErr) :=
      [ .invoke 1 0 0 (.write 0 55)
      , .respond 1 0 0 (.ok (.wrote 1))
      , .crashCut 1 0 []
      , .recover 1 0 []
      , .invoke 2 1 0 (.read 0)
      , .respond 2 1 0 (.ok (.readVal 55 1)) ]
    ∃ saFin,
      LegalHistoryStep regContractProfile (absRegLayer 2 1000)
        (EnvAssumption.trivial () (.read 0)) () (absRegLayer 2 1000).contract.dom
        initRegState [] (projectHistory concRegObsMap hC) saFin
        [.committed 0 (.wrote 1), .committed 0 (.readVal 55 1)] := by
  have href := concReg_refines_absReg 2 1000 (by decide)
  have hspecInv : InvPreserved (absRegLayer 2 1000).contract := by
    refine ⟨fun s hs k => by rw [hs]; simp [initRegState], ?_⟩
    intro s op s' out effs hb hdom ⟨hs', _, _⟩ k
    rw [hs']; exact absRegEval_val_bounded hb hdom k
  let sc0 : ConcSerialState := ⟨initRegState, 0⟩
  let st1 : RegState := (absRegEval initRegState (.write 0 55)).1
  let sc1 : ConcSerialState := ⟨st1, 1⟩
  let sc1Q : ConcSerialState := ⟨st1, 0⟩
  let sc2 : ConcSerialState := ⟨st1, 1⟩
  have hinv0 : (concSerialLayer 2 1000).contract.inv sc0 := ⟨fun _ => Nat.zero_le _, by decide⟩
  have hinv1 : (concSerialLayer 2 1000).contract.inv sc1 :=
    ⟨fun k => absRegEval_val_bounded (K := 2) (maxVal := 1000) (op := .write 0 55) (fun _ => Nat.zero_le _) ⟨by decide, by decide⟩ k, by decide⟩
  have hinv1Q : (concSerialLayer 2 1000).contract.inv sc1Q := ⟨hinv1.1, by decide⟩
  have hinv2 : (concSerialLayer 2 1000).contract.inv sc2 := ⟨hinv1.1, by decide⟩
  have hstep1 : (concSerialLayer 2 1000).contract.step sc0 (.write 0 55) sc1 (.ok (.wrote 1))
      [.internalTouch 0, .durableCommit 0 (.wrote 1)] := ⟨rfl, rfl, rfl, rfl⟩
  have hsil1 : (concSerialLayer 2 1000).silent sc1 sc1Q := ⟨by decide, rfl⟩
  have hstep2 : (concSerialLayer 2 1000).contract.step sc1Q (.read 0) sc2 (.ok (.readVal 55 1))
      [.internalTouch 0, .durableCommit 0 (.readVal 55 1)] := by
    have hst1k0 : st1 0 = ⟨55, 1⟩ := by simp [st1, absRegEval, initRegState]
    refine ⟨rfl, rfl, ?_, ?_⟩
    · simp [sc1Q, hst1k0]
    · simp [sc1Q, hst1k0, RegOp.keyOf]
  have hlegC : LegalHistoryStep regContractProfile (concSerialLayer 2 1000)
      (EnvAssumption.trivial () (.read 0)) () (concSerialLayer 2 1000).contract.dom
      sc0 []
      [ .invoke 1 0 0 (.write 0 55)
      , .respond 1 0 0 (.ok (.wrote 1))
      , .crashCut 1 0 []
      , .recover 1 0 []
      , .invoke 2 1 0 (.read 0)
      , .respond 2 1 0 (.ok (.readVal 55 1)) ]
      sc2
      [.internalTouch 0, .durableCommit 0 (.wrote 1),
       .internalTouch 0, .durableCommit 0 (.readVal 55 1)] :=
    LegalHistoryStep.call hinv0 trivial ⟨by decide, by decide⟩ hstep1
      (LegalHistoryStep.silent hinv1 hsil1
        (LegalHistoryStep.crashRecover rfl hinv1Q rfl
          (LegalHistoryStep.call hinv1Q trivial (by show 0 < 2; decide) hstep2
            (LegalHistoryStep.nil hinv2))))
  obtain ⟨saFin, _, hlegA⟩ :=
    legalHistory_refinement_preserves (A_abs := EnvAssumption.trivial () (.read 0))
      href.2 hspecInv
      (fun _ _ _ _ _ _ h => h) (fun _ _ _ _ => trivial)
      (rfl : concRegRel sc0 initRegState) (fun _ => Nat.zero_le _) hlegC
  exact ⟨saFin, hlegA⟩

/-- Progress under explicit `FairnessAssumption` + Safety-vs-Liveness separation:
    1. Under an explicit alternating fair scheduler, `concSerialLayer` starting with
       pending internal scrub work (`scrubLeft = 1`) reaches quiescence and produces
       a correlated response matching `absRegLayer`.
    2. Under an always-stalling unfair scheduler (`fun _ => .stall`), the exact same
       safe `concSerialLayer` strictly fails `EventualResponse`! -/
theorem pos_progress_under_fairness_and_separation :
    let fairSched : Nat → SchedAction := fun t => if t % 2 = 0 then .internalStep else .dispatchCall
    let sc0 : ConcSerialState := ⟨initRegState, 1⟩
    EventualResponse concRegRel concRegObsMap
      (concSerialLayer 2 1000) (absRegLayer 2 1000) fairSched sc0 initRegState (.write 0 42) ∧
    ¬ EventualResponse concRegRel concRegObsMap
      (concSerialLayer 2 1000) (absRegLayer 2 1000) (fun _ => .stall) sc0 initRegState (.write 0 42) := by
  let fairSched : Nat → SchedAction := fun t => if t % 2 = 0 then .internalStep else .dispatchCall
  let fair : FairnessAssumption Unit ConcRegEff RegState RegOp
      (EnvAssumption.trivial () (.read 0)) (absRegLayer 2 1000).contract.dom :=
    { sched := fairSched
      fair_internal := fun t => ⟨2 * t, by omega, by simp [fairSched]⟩
      fair_dispatch := fun t => ⟨2 * t + 1, by omega, by simp [fairSched]⟩
      env := ()
      eh := []
      sa := initRegState
      input := .write 0 42
      env_ok := trivial
      dom_ok := ⟨by decide, by decide⟩ }
  have href := concReg_refines_absReg 2 1000 (by decide)
  have hprog := progress_under_fairness href.2 (fun _ _ h => h) href.1.2.2.1 fair
    (rfl : concRegRel ⟨initRegState, 1⟩ initRegState)
    ⟨fun _ => Nat.zero_le _, by decide⟩
    (fun _ => Nat.zero_le _)
  have hsep := safety_does_not_imply_liveness concRegRel concRegObsMap
    (concSerialLayer 2 1000) (absRegLayer 2 1000) ⟨initRegState, 1⟩ initRegState (.write 0 42)
  exact ⟨hprog, hsep⟩

/-- Positive stateful disjoint-owner product witness explicitly exercising
    `disjointOwnerProduct_channels_disjoint`, `disjointOwnerProduct_frame_independent`,
    and `disjoint_product_preserves_linearizable` on two stateful single-key counters! -/
theorem pos_stateful_disjoint_owner_product_locality :
    let counterC : TransitionContract Nat Nat Nat Unit Nat :=
      { init   := fun s => s = 0
        dom    := fun _ _ => True
        accept := fun _ _ => True
        inv    := fun _ => True
        step   := fun s d s' out effs => s' = s + d ∧ out = .ok (s + d) ∧ effs = [s + d] }
    let hProd : History (Sum Nat Nat) (Outcome (Sum Nat Nat) (Sum Unit Unit)) :=
      [ .invoke 1 0 0 (.inl 3)
      , .invoke 2 1 1 (.inr 5)
      , .respond 2 1 1 (.ok (.inr 5))
      , .respond 1 0 0 (.ok (.inl 3)) ]
    DisjointEffectChannels
      (fun e : Sum Nat Nat => match e with | .inl x => some x | .inr _ => none)
      (fun e : Sum Nat Nat => match e with | .inl _ => none | .inr y => some y) ∧
    HistoryLinearizable
      (fun seq => ∃ sFin, SeqExecFrom (DisjointOwnerProduct counterC counterC) (0, 0) seq sFin)
      hProd := by
  let counterC : TransitionContract Nat Nat Nat Unit Nat :=
    { init   := fun s => s = 0
      dom    := fun _ _ => True
      accept := fun _ _ => True
      inv    := fun _ => True
      step   := fun s d s' out effs => s' = s + d ∧ out = .ok (s + d) ∧ effs = [s + d] }
  let hProd : History (Sum Nat Nat) (Outcome (Sum Nat Nat) (Sum Unit Unit)) :=
    [ .invoke 1 0 0 (.inl 3)
    , .invoke 2 1 1 (.inr 5)
    , .respond 2 1 1 (.ok (.inr 5))
    , .respond 1 0 0 (.ok (.inl 3)) ]
  have hw : WellFormedHistory hProd :=
    { unique_invoke := fun i j _ _ _ _ _ _ _ hi hj => by
        match i, j with
        | 0, 0 => rfl | 1, 1 => rfl
        | 0, 1 => simp [hProd] at hi hj; rw [← hi.1] at hj; cases hj.1
        | 1, 0 => simp [hProd] at hi hj; rw [← hi.1] at hj; cases hj.1
        | 0, 2 => simp [hProd] at hj | 0, 3 => simp [hProd] at hj | 0, _ + 4 => simp [hProd] at hj
        | 1, 2 => simp [hProd] at hj | 1, 3 => simp [hProd] at hj | 1, _ + 4 => simp [hProd] at hj
        | 2, _ => simp [hProd] at hi | 3, _ => simp [hProd] at hi | _ + 4, _ => simp [hProd] at hi
      unique_respond := fun i j _ _ _ _ _ _ _ hi hj => by
        match i, j with
        | 2, 2 => rfl | 3, 3 => rfl
        | 2, 3 => simp [hProd] at hi hj; rw [← hi.1] at hj; cases hj.1
        | 3, 2 => simp [hProd] at hi hj; rw [← hi.1] at hj; cases hj.1
        | 0, _ => simp [hProd] at hi | 1, _ => simp [hProd] at hi | _ + 4, _ => simp [hProd] at hi
        | 2, 0 => simp [hProd] at hj | 2, 1 => simp [hProd] at hj | 2, _ + 4 => simp [hProd] at hj
        | 3, 0 => simp [hProd] at hj | 3, 1 => simp [hProd] at hj | 3, _ + 4 => simp [hProd] at hj
      matched_respond := fun j _ _ _ _ hj => by
        match j with
        | 0 => simp [hProd] at hj | 1 => simp [hProd] at hj
        | 2 => simp [hProd] at hj; rcases hj with ⟨rfl, rfl, rfl, rfl⟩; exact ⟨1, .inr 5, by decide, rfl⟩
        | 3 => simp [hProd] at hj; rcases hj with ⟨rfl, rfl, rfl, rfl⟩; exact ⟨0, .inl 3, by decide, rfl⟩
        | _ + 4 => simp [hProd] at hj
      crashCut_pending_valid := fun k _ _ _ _ hk => by
        match k with | 0 => simp [hProd] at hk | 1 => simp [hProd] at hk | 2 => simp [hProd] at hk | 3 => simp [hProd] at hk | _ + 4 => simp [hProd] at hk
      crashCut_recover_preserves := fun k _ _ _ _ _ _ hk => by
        match k with | 0 => simp [hProd] at hk | 1 => simp [hProd] at hk | 2 => simp [hProd] at hk | 3 => simp [hProd] at hk | _ + 4 => simp [hProd] at hk
      recover_has_crashCut := fun m _ _ _ hm => by
        match m with | 0 => simp [hProd] at hm | 1 => simp [hProd] at hm | 2 => simp [hProd] at hm | 3 => simp [hProd] at hm | _ + 4 => simp [hProd] at hm }
  have hwf0 : WellFormedHistory (filterOwner 0 hProd) := wellFormed_filterOwner 0 hw
  have hwf1 : WellFormedHistory (filterOwner 1 hProd) := wellFormed_filterOwner 1 hw
  have hlin0 : HistoryLinearizable
      (fun seq => ∃ seq1 s1Fin, seq = seq1.map liftSeqCallLeft ∧ SeqExecFrom counterC 0 seq1 s1Fin)
      (filterOwner 0 hProd) := by
    refine ⟨hwf0, filterOwner 0 hProd, [⟨1, 0, 0, .inl 3, .ok (.inl 3)⟩], ?_,
      [⟨1, 0, 0, 3, .ok 3⟩], 3, rfl,
      SeqExecFrom.cons [3] trivial trivial ⟨rfl, rfl, rfl⟩ (SeqExecFrom.nil trivial)⟩
    refine
      { wf_comp := hwf0
        extends_h := ⟨[], by simp, fun _ h => by cases h⟩
        nodup_calls := by simp
        seq_sound := by
          intro e he; simp at he; subst he
          exact ⟨0, 1, by decide, rfl, rfl⟩
        covers_completed := by
          intro j c cl ow r hj
          match j with
          | 0 => simp [hProd, filterOwner, HistoryEvent.ownerOf] at hj
          | 1 =>
            simp [hProd, filterOwner, HistoryEvent.ownerOf] at hj
            rcases hj with ⟨rfl, rfl, rfl, rfl⟩
            exact ⟨⟨1, 0, 0, .inl 3, .ok (.inl 3)⟩, List.Mem.head _, rfl, rfl, rfl, rfl⟩
          | _ + 2 => simp [hProd, filterOwner, HistoryEvent.ownerOf] at hj
        covers_committed_pending := by intro c hc; simp [hProd, filterOwner, HistoryEvent.ownerOf, committedPendingIds] at hc
        respects_order := by
          intro c1 c2 hc1 hc2 hhb
          simp at hc1 hc2; subst hc1; subst hc2
          exact False.elim (happensBefore_irrefl hwf0 hhb) }
  have hlin1 : HistoryLinearizable
      (fun seq => ∃ seq2 s2Fin, seq = seq2.map liftSeqCallRight ∧ SeqExecFrom counterC 0 seq2 s2Fin)
      (filterOwner 1 hProd) := by
    refine ⟨hwf1, filterOwner 1 hProd, [⟨2, 1, 1, .inr 5, .ok (.inr 5)⟩], ?_,
      [⟨2, 1, 1, 5, .ok 5⟩], 5, rfl,
      SeqExecFrom.cons [5] trivial trivial ⟨rfl, rfl, rfl⟩ (SeqExecFrom.nil trivial)⟩
    refine
      { wf_comp := hwf1
        extends_h := ⟨[], by simp, fun _ h => by cases h⟩
        nodup_calls := by simp
        seq_sound := by
          intro e he; simp at he; subst he
          exact ⟨0, 1, by decide, rfl, rfl⟩
        covers_completed := by
          intro j c cl ow r hj
          match j with
          | 0 => simp [hProd, filterOwner, HistoryEvent.ownerOf] at hj
          | 1 =>
            simp [hProd, filterOwner, HistoryEvent.ownerOf] at hj
            rcases hj with ⟨rfl, rfl, rfl, rfl⟩
            exact ⟨⟨2, 1, 1, .inr 5, .ok (.inr 5)⟩, List.Mem.head _, rfl, rfl, rfl, rfl⟩
          | _ + 2 => simp [hProd, filterOwner, HistoryEvent.ownerOf] at hj
        covers_committed_pending := by intro c hc; simp [hProd, filterOwner, HistoryEvent.ownerOf, committedPendingIds] at hc
        respects_order := by
          intro c1 c2 hc1 hc2 hhb
          simp at hc1 hc2; subst hc1; subst hc2
          exact False.elim (happensBefore_irrefl hwf1 hhb) }
  exact ⟨fun e h => by
      cases e with
      | inl v => exact disjointOwnerProduct_channels_disjoint (Eff1 := Nat) (Eff2 := Nat) (.inl v) h
      | inr v => exact disjointOwnerProduct_channels_disjoint (Eff1 := Nat) (Eff2 := Nat) (.inr v) h,
    disjoint_product_preserves_linearizable (by decide : (0 : OwnerId) ≠ 1) hw
      (fun ev hev => by simp at hev; rcases hev with rfl | rfl | rfl | rfl <;> simp [HistoryEvent.ownerOf])
      hlin0 hlin1⟩

/-- Schedule sample vs universal linearizability separation re-verified in CI. -/
theorem pos_schedule_sample_distinct_from_linearizable :
    (∃ sample : ScheduleSample ConcRegAction RegOp RegRes,
      sample.validFor concRegInit BuggyRegStep concRegEmit (absRegSeqSpec 2 1000)) ∧
    ¬ StepTraceToHistory concRegInit BuggyRegStep concRegEmit (absRegSeqSpec 2 1000) :=
  scheduleSample_not_implies_linearizable

/-! ============================================================================
    SECTION 3: ALL FOUR MANDATORY MACHINE-CHECKED NEGATIVE COUNTEREXAMPLES
    ============================================================================ -/

/-- NEGATIVE #1: Stale read after completed write strictly violates real-time
    precedence `precedes` in `Linearizable (absRegSeqSpec 2 1000)`. -/
theorem neg_stale_read_after_completed_write :
    let hStale : History RegOp RegRes :=
      [ .invoke 1 0 0 (.write 0 42)
      , .respond 1 0 0 (.wrote 1)
      , .invoke 2 1 0 (.read 0)
      , .respond 2 1 0 (.readVal 0 0) ]
    precedes hStale 1 2 ∧ ¬ Linearizable (absRegSeqSpec 2 1000) hStale :=
  ⟨⟨1, 2, 0, 0, .wrote 1, 1, 0, .read 0, by decide, rfl, rfl⟩,
   stale_read_after_write_not_linearizable⟩

/-- NEGATIVE #2A: Silently dropping a committed pending obligation at `recover`
    (`crashCut 1 0 [1]` followed by `recover 1 0 []`) strictly violates
    `WellFormedHistory` and `Linearizable`. -/
theorem neg_omitted_pending_at_recover :
    let hDropRecover : History RegOp RegRes :=
      [ .invoke 1 0 0 (.write 0 7)
      , .crashCut 1 0 [1]
      , .recover 1 0 [] ]
    ¬ WellFormedHistory hDropRecover ∧ ¬ Linearizable (absRegSeqSpec 2 1000) hDropRecover := by
  have hnotWf : ¬ WellFormedHistory
      ([ .invoke 1 0 0 (.write 0 7)
       , .crashCut 1 0 [1]
       , .recover 1 0 [] ] : History RegOp RegRes) :=
    refute_dropped_crashCut_obligation (k := 1) (m := 2) (ep := 1) (ow := 0)
      (comm := [1]) (restored := []) (c := 1) (by decide) rfl rfl (List.Mem.head _) (by simp)
  exact ⟨hnotWf, fun hlin => hnotWf hlin.1⟩

/-- NEGATIVE #2B: Even when `recover` preserves `[1]`, any supposed completion
    witness `seq = []` that omits committed pending call `1` strictly fails
    `CompletedHistoryExt`. -/
theorem neg_omitted_pending_in_witness :
    let hCrashPending : History RegOp RegRes :=
      [ .invoke 1 0 0 (.write 0 7)
      , .crashCut 1 0 [1]
      , .recover 1 0 [1] ]
    ∀ hComp, ¬ CompletedHistoryExt hCrashPending hComp [] := by
  intro hCrashPending hComp hex
  obtain ⟨e, hem, _⟩ := hex.covers_committed_pending 1 (by simp [hCrashPending, committedPendingIds])
  cases hem

/-- NEGATIVE #2C: Post-crash stale read observing pre-write value `0` after
    `crashCut 1 0 [1]` (where call 1 committed `write 0 7`) IS `WellFormedHistory`
    YET strictly refutes `Linearizable (absRegSeqSpec 2 1000)` via `crashPrecedes`! -/
theorem neg_post_crash_stale_read_omits_committed :
    let hCrashStale : History RegOp RegRes :=
      [ .invoke 1 0 0 (.write 0 7)
      , .crashCut 1 0 [1]
      , .recover 1 0 [1]
      , .invoke 2 1 0 (.read 0)
      , .respond 2 1 0 (.readVal 0 0) ]
    WellFormedHistory hCrashStale ∧
    crashPrecedes hCrashStale 1 2 ∧
    ¬ Linearizable (absRegSeqSpec 2 1000) hCrashStale := by
  have hwfCS : WellFormedHistory
      ([ .invoke 1 0 0 (.write 0 7)
       , .crashCut 1 0 [1]
       , .recover 1 0 [1]
       , .invoke 2 1 0 (.read 0)
       , .respond 2 1 0 (.readVal 0 0) ] : History RegOp RegRes) :=
    { unique_invoke := fun i j _ _ _ _ _ _ _ hi hj => by
        match i, j with
        | 0, 0 => rfl | 3, 3 => rfl
        | 0, 3 => simp at hi hj; rw [← hi.1] at hj; cases hj.1
        | 3, 0 => simp at hi hj; rw [← hi.1] at hj; cases hj.1
        | 0, 1 => simp at hj | 0, 2 => simp at hj | 0, 4 => simp at hj | 0, _ + 5 => simp at hj
        | 3, 1 => simp at hj | 3, 2 => simp at hj | 3, 4 => simp at hj | 3, _ + 5 => simp at hj
        | 1, _ => simp at hi | 2, _ => simp at hi | 4, _ => simp at hi | _ + 5, _ => simp at hi
      unique_respond := fun i j _ _ _ _ _ _ _ hi hj => by
        match i, j with
        | 4, 4 => rfl
        | 0, _ => simp at hi | 1, _ => simp at hi | 2, _ => simp at hi | 3, _ => simp at hi | _ + 5, _ => simp at hi
        | 4, 0 => simp at hj | 4, 1 => simp at hj | 4, 2 => simp at hj | 4, 3 => simp at hj | 4, _ + 5 => simp at hj
      matched_respond := fun j _ _ _ _ hj => by
        match j with
        | 0 => simp at hj | 1 => simp at hj | 2 => simp at hj | 3 => simp at hj
        | 4 => simp at hj; rcases hj with ⟨rfl, rfl, rfl, rfl⟩; exact ⟨3, .read 0, by decide, rfl⟩
        | _ + 5 => simp at hj
      crashCut_pending_valid := fun k _ _ _ c hk hmem => by
        match k with
        | 0 => simp at hk | 2 => simp at hk | 3 => simp at hk | 4 => simp at hk | _ + 5 => simp at hk
        | 1 =>
          simp at hk; rcases hk with ⟨rfl, rfl, rfl⟩
          simp at hmem; subst hmem
          refine ⟨0, 0, .write 0 7, by decide, rfl, ?_⟩
          intro j _ _ _ hjlt hj
          match j with | 0 => simp at hj | _ + 1 => omega
      crashCut_recover_preserves := fun k m _ _ _ _ _ hk hm c hmem => by
        match k, m with
        | 1, 2 => simp at hk hm; rcases hk with ⟨rfl, rfl, rfl⟩; rcases hm with ⟨_, _, rfl⟩; exact hmem
        | 0, _ => simp at hk | 2, _ => simp at hk | 3, _ => simp at hk | 4, _ => simp at hk | _ + 5, _ => simp at hk
        | 1, 0 => simp at hm | 1, 1 => simp at hm | 1, 3 => simp at hm | 1, 4 => simp at hm | 1, _ + 5 => simp at hm
      recover_has_crashCut := fun m _ _ _ hm => by
        match m with
        | 2 => simp at hm; rcases hm with ⟨rfl, rfl, rfl⟩; exact ⟨1, [1], by decide, rfl⟩
        | 0 => simp at hm | 1 => simp at hm | 3 => simp at hm | 4 => simp at hm | _ + 5 => simp at hm }
  refine ⟨hwfCS, ⟨1, 3, 1, 0, [1], 1, 0, .read 0, by decide, rfl, List.Mem.head _, rfl⟩, ?_⟩
  intro hlin
  let hCrashStale : History RegOp RegRes :=
    [ .invoke 1 0 0 (.write 0 7)
    , .crashCut 1 0 [1]
    , .recover 1 0 [1]
    , .invoke 2 1 0 (.read 0)
    , .respond 2 1 0 (.readVal 0 0) ]
  obtain ⟨hw, hComp, seq, hex, stFin, hExec⟩ := hlin
  obtain ⟨suf, hEq, hSuf⟩ := hex.extends_h
  obtain ⟨e1, he1m, he1c⟩ := hex.covers_committed_pending 1 (by simp [committedPendingIds])
  obtain ⟨e2, he2m, he2c, _, _, he2r⟩ := hex.covers_completed 4 2 1 0 (.readVal 0 0) rfl
  have hcp : crashPrecedes hCrashStale 1 2 :=
    ⟨1, 3, 1, 0, [1], 1, 0, .read 0, by decide, rfl, List.Mem.head _, rfl⟩
  have hsb : SeqBefore seq 1 2 :=
    hex.respects_order 1 2
      (List.mem_map.mpr ⟨e1, he1m, he1c⟩)
      (List.mem_map.mpr ⟨e2, he2m, he2c⟩)
      (hEq ▸ happensBefore_append_left (Or.inr hcp))
  have hCallOp : ∀ e ∈ seq,
      (e.callId = 1 ∧ e.op = .write 0 7) ∨
      (e.callId = 2 ∧ e.op = .read 0 ∧ e.res = .readVal 0 0) := by
    intro e hem
    obtain ⟨i, j, _, hi, hj⟩ := hex.seq_sound e hem
    have hiH : i < hCrashStale.length := by
      rcases Nat.lt_or_ge i hCrashStale.length with hlt | hge
      · exact hlt
      · rw [hEq, List.getElem?_append_right hge] at hi
        obtain ⟨_, _, _, _, hcontra⟩ := hSuf _ (List.mem_of_getElem? hi)
        cases hcontra
    rw [hEq, List.getElem?_append_left hiH] at hi
    match i with
    | 0 =>
      simp [hCrashStale] at hi
      exact Or.inl ⟨hi.1.symm, hi.2.2.2.symm⟩
    | 1 => simp [hCrashStale] at hi
    | 2 => simp [hCrashStale] at hi
    | 3 =>
      simp [hCrashStale] at hi
      rcases hi with ⟨h1, h2, h3, h4⟩
      have hj4 : hComp[4]? = some (HistoryEvent.respond 2 1 0 (.readVal 0 0)) := by
        rw [hEq]; rfl
      have hj' : hComp[j]? = some (HistoryEvent.respond 2 e.client e.owner e.res) := by
        rw [h1]; exact hj
      have heqj := hex.wf_comp.unique_respond j 4 2 e.client 1 e.owner 0 e.res (.readVal 0 0) hj' hj4
      subst heqj
      have hinj := Option.some.inj (hj'.symm.trans hj4)
      have hresEq : e.res = .readVal 0 0 := by injection hinj
      exact Or.inr ⟨h1.symm, h4.symm, hresEq⟩
    | 4 => simp [hCrashStale] at hi
    | n + 5 => simp [hCrashStale] at hiH; omega
  obtain ⟨p, q, a1, a2, hlt, hp, hq, ha1, ha2⟩ := hsb
  have ha1Write : a1.op = .write 0 7 := by
    rcases hCallOp a1 (List.mem_of_getElem? hp) with ⟨_, hop⟩ | ⟨hc, _, _⟩
    · exact hop
    · rw [ha1] at hc; cases hc
  have ha2Read : a2.op = .read 0 ∧ a2.res = .readVal 0 0 := by
    rcases hCallOp a2 (List.mem_of_getElem? hq) with ⟨hc, _⟩ | ⟨_, hop, hres⟩
    · rw [ha2] at hc; cases hc
    · exact ⟨hop, hres⟩
  have hcontra : ∀ {sA sB : RegState} {xs : SeqHistory RegOp RegRes} {p q : Nat},
      AbsRegSeqExec 2 1000 sA xs sB →
      p < q → xs[p]? = some a1 → xs[q]? = some a2 → False := by
    intro sA sB xs p q hx
    induction hx generalizing p q with
    | nil _ => intro _ hp'; simp at hp'
    | @cons sA _ c0 r0 _ _ hres0 htail0 ih0 =>
      intro hlt' hp' hq'
      cases p with
      | zero =>
        cases q with
        | zero => omega
        | succ q0 =>
          simp at hp'; subst hp'
          have hpos : 1 ≤ ((absRegEval sA c0.op).1 0).ver := by
            rw [ha1Write]; simp [absRegEval]
          have hwalk : ∀ {sX sY : RegState} {ys : SeqHistory RegOp RegRes} {idx : Nat},
              AbsRegSeqExec 2 1000 sX ys sY →
              1 ≤ (sX 0).ver →
              ys[idx]? = some a2 → False := by
            intro sX sY ys idx hy
            induction hy generalizing idx with
            | nil _ => intro _ h; simp at h
            | @cons sX _ c1 r1 _ _ hres1 htail1 ih1 =>
              intro hge hidx
              cases idx with
              | zero =>
                simp at hidx; subst hidx
                rw [ha2Read.1, ha2Read.2] at hres1
                simp [absRegEval] at hres1
                omega
              | succ idx0 =>
                exact ih1 (Nat.le_trans hge (absRegEval_ver_mono sX c1.op 0)) hidx
          exact hwalk htail0 hpos hq'
      | succ p0 =>
        cases q with
        | zero => omega
        | succ q0 => exact ih0 (Nat.lt_of_succ_lt_succ hlt') hp' hq'
  exact hcontra hExec hlt hp hq

/-- Stuttering concrete register with an infinite silent self-loop (`silent s s`). -/
def stutteringRegLayer :
    LayerSystem regCostUnit Nat ConcSerialState RegOp RegRes RegErr ConcRegEff
      (Nat → RegCell) RegState RegState Unit :=
  { concSerialLayer 2 1000 with
    silent     := fun s s' => s' = s
    silent_inv := fun _ _ hinv hs => by subst hs; exact hinv }

/-- NEGATIVE #3: Infinite internal stutter strictly refutes `RefinementJudgment`
    for EVERY `ContractProfile` (covering BOTH `hasHiddenWork = true` via `WFStutter`
    AND `hasHiddenWork = false` via `stutter_discipline`), as well as `WFStutter`! -/
theorem neg_infinite_internal_stutter :
    (∀ (profile : ContractProfile) (R : ConcSerialState → RegState → Prop)
       (π : ObsMap RegRes RegErr ConcRegEff RegRes RegErr AbsRegEff)
       (A : EnvAssumption Unit ConcRegEff RegOp)
       (b : CostBridge stutteringRegLayer.costAlg (absRegLayer 2 1000).costAlg),
       ¬ RefinementJudgment profile R π A stutteringRegLayer (absRegLayer 2 1000) b) ∧
    (∀ (R : ConcSerialState → RegState → Prop),
       R ⟨initRegState, 0⟩ initRegState →
       ¬ WFStutter R stutteringRegLayer (absRegLayer 2 1000)) := by
  constructor
  · intro profile R π A b hj
    let sc0 : ConcSerialState := ⟨initRegState, 0⟩
    have hinitC : stutteringRegLayer.contract.init sc0 := ⟨rfl, by decide⟩
    obtain ⟨sa0, hinitA, hR0⟩ := hj.init_sim rfl sc0 hinitC
    have hinvC : stutteringRegLayer.contract.inv sc0 := ⟨fun _ => Nat.zero_le _, by decide⟩
    have hinvA : (absRegLayer 2 1000).contract.inv sa0 := by
      have hsaEq : sa0 = initRegState := hinitA
      intro k; rw [hsaEq]; simp [initRegState]
    exact RefinementJudgment.refute_hidden_nontermination
      (fun _ _ h => h) hinvA (fun _ => sc0) hR0 hinvC (fun _ => rfl) hj
  · intro R hR0
    exact WFStutter.no_silent_self_loop (fun _ _ h => h) hR0
      ⟨fun _ => by simp [initRegState], by decide⟩
      (fun _ => by simp [initRegState])
      rfl

/-- Shared-effect-channel sequential specification requiring that an overlapping global
    audit channel preserves exact first-to-append ordering (`[10, 20]`), where BOTH
    owner 0 (emits `10`) and owner 1 (emits `20`) observe the SAME shared effect channel. -/
def sharedAuditSpec : SeqSpec Nat (List Nat) :=
  fun seq =>
    match seq with
    | [c1, c2] => c1.res = [c1.op] ∧ c2.res = [c1.op, c2.op]
    | _        => False

/-- Local per-owner specification ignoring the other owner's effect on the shared channel. -/
def localSingleOwnerSpec (ow : OwnerId) : SeqSpec Nat (List Nat) :=
  fun seq =>
    match seq with
    | [c] => c.owner = ow ∧ c.res = [c.op]
    | _   => False

/-- NEGATIVE #4: Supposed proof of independent partitions with overlapping effects FAILS:
    1. Overlapping effect projections strictly violate `DisjointEffectChannels`.
    2. Executing owner 0 (effect `10`) and owner 1 (effect `20`) on a shared channel
       fails to commute (`[10, 20] ≠ [20, 10]`).
    3. Even when `filterOwner 0 hOverlap` IS locally linearizable against
       `localSingleOwnerSpec 0` AND `filterOwner 1 hOverlap` IS locally linearizable
       against `localSingleOwnerSpec 1`, the combined history `hOverlap` strictly
       refutes global linearizability `¬ Linearizable sharedAuditSpec hOverlap`! -/
theorem neg_overlapping_effects_break_locality :
    let hOverlap : History Nat (List Nat) :=
      [ .invoke 1 0 0 10
      , .invoke 2 1 1 20
      , .respond 1 0 0 [10]
      , .respond 2 1 1 [20] ]
    (¬ DisjointEffectChannels (some : Nat → Option Nat) (some : Nat → Option Nat)) ∧
    (([10, 20] : List Nat) ≠ [20, 10]) ∧
    Linearizable (localSingleOwnerSpec 0) (filterOwner 0 hOverlap) ∧
    Linearizable (localSingleOwnerSpec 1) (filterOwner 1 hOverlap) ∧
    ¬ Linearizable sharedAuditSpec hOverlap := by
  let hOverlap : History Nat (List Nat) :=
    [ .invoke 1 0 0 10
    , .invoke 2 1 1 20
    , .respond 1 0 0 [10]
    , .respond 2 1 1 [20] ]
  have hNotDisj : ¬ DisjointEffectChannels (some : Nat → Option Nat) (some : Nat → Option Nat) :=
    fun h => h 10 ⟨rfl, rfl⟩
  have hNonComm : ([10, 20] : List Nat) ≠ [20, 10] := by decide
  have hwfSingle : ∀ (cid : CallId) (cl : ClientId) (ow : OwnerId) (op : Nat),
      WellFormedHistory ([HistoryEvent.invoke cid cl ow op, HistoryEvent.respond cid cl ow [op]]) := by
    intro cid cl ow op
    refine
      { unique_invoke := fun i j _ _ _ _ _ _ _ hi hj => by
          match i, j with
          | 0, 0 => rfl
          | 0, 1 => simp at hj
          | 0, n + 2 => simp at hj
          | 1, _ => simp at hi
          | n + 2, _ => simp at hi
        unique_respond := fun i j _ _ _ _ _ _ _ hi hj => by
          match i, j with
          | 1, 1 => rfl
          | 0, _ => simp at hi
          | 1, 0 => simp at hj
          | 1, n + 2 => simp at hj
          | n + 2, _ => simp at hi
        matched_respond := fun j _ _ _ _ hj => by
          match j with
          | 0 => simp at hj
          | 1 => simp at hj; rcases hj with ⟨rfl, rfl, rfl, rfl⟩; exact ⟨0, op, by decide, rfl⟩
          | n + 2 => simp at hj
        crashCut_pending_valid := fun k _ _ _ _ hk => by
          match k with | 0 => simp at hk | 1 => simp at hk | n + 2 => simp at hk
        crashCut_recover_preserves := fun k _ _ _ _ _ _ hk => by
          match k with | 0 => simp at hk | 1 => simp at hk | n + 2 => simp at hk
        recover_has_crashCut := fun m _ _ _ hm => by
          match m with | 0 => simp at hm | 1 => simp at hm | n + 2 => simp at hm }
  have hlinSingle : ∀ (cid : CallId) (cl : ClientId) (ow : OwnerId) (op : Nat),
      Linearizable (localSingleOwnerSpec ow)
        ([HistoryEvent.invoke cid cl ow op, HistoryEvent.respond cid cl ow [op]]) := by
    intro cid cl ow op
    have hwf := hwfSingle cid cl ow op
    refine ⟨hwf, [HistoryEvent.invoke cid cl ow op, HistoryEvent.respond cid cl ow [op]],
      [⟨cid, cl, ow, op, [op]⟩], ?_, rfl, rfl⟩
    refine
      { wf_comp := hwf
        extends_h := ⟨[], by simp, fun _ h => by cases h⟩
        nodup_calls := by simp
        seq_sound := by
          intro e he; simp at he; subst he; exact ⟨0, 1, by decide, rfl, rfl⟩
        covers_completed := by
          intro j c cl' ow' r' hj
          match j with
          | 0 => simp at hj
          | 1 =>
            simp at hj; rcases hj with ⟨rfl, rfl, rfl, rfl⟩
            exact ⟨⟨cid, cl, ow, op, [op]⟩, List.Mem.head _, rfl, rfl, rfl, rfl⟩
          | n + 2 => simp at hj
        covers_committed_pending := by intro c hc; simp [committedPendingIds] at hc
        respects_order := by
          intro c1 c2 hc1 hc2 hhb
          simp at hc1 hc2; subst hc1; subst hc2
          exact False.elim (happensBefore_irrefl hwf hhb) }
  have hlin0 : Linearizable (localSingleOwnerSpec 0) (filterOwner 0 hOverlap) := by
    simpa [hOverlap, filterOwner, HistoryEvent.ownerOf] using hlinSingle 1 0 0 10
  have hlin1 : Linearizable (localSingleOwnerSpec 1) (filterOwner 1 hOverlap) := by
    simpa [hOverlap, filterOwner, HistoryEvent.ownerOf] using hlinSingle 2 1 1 20
  have hNotGlobal : ¬ Linearizable sharedAuditSpec hOverlap := by
    intro hlin
    obtain ⟨_, hComp, seq, hex, hspec⟩ := hlin
    obtain ⟨suf, hEq, hSuf⟩ := hex.extends_h
    cases seq with
    | nil => cases hspec
    | cons c1 rest =>
      cases rest with
      | nil => cases hspec
      | cons c2 rest2 =>
        cases rest2 with
        | cons _ _ => cases hspec
        | nil =>
          rcases hspec with ⟨_, hc2len⟩
          have hc2ResLen : c2.res.length = 2 := by rw [hc2len]; rfl
          obtain ⟨i, j, _, hi, hj⟩ := hex.seq_sound c2 (List.Mem.tail _ (List.Mem.head _))
          have hiH : i < hOverlap.length := by
            rcases Nat.lt_or_ge i hOverlap.length with hlt | hge
            · exact hlt
            · rw [hEq, List.getElem?_append_right hge] at hi
              obtain ⟨_, _, _, _, hcontra⟩ := hSuf _ (List.mem_of_getElem? hi)
              cases hcontra
          rw [hEq, List.getElem?_append_left hiH] at hi
          match i with
          | 0 =>
            simp [hOverlap] at hi
            have hj2 : hComp[2]? = some (HistoryEvent.respond 1 0 0 [10]) := by rw [hEq]; rfl
            have hj' : hComp[j]? = some (HistoryEvent.respond 1 c2.client c2.owner c2.res) := by
              rw [hi.1]; exact hj
            have heqj := hex.wf_comp.unique_respond j 2 1 c2.client 0 c2.owner 0 c2.res [10] hj' hj2
            subst heqj
            have hinj := Option.some.inj (hj'.symm.trans hj2)
            have hresEq : c2.res = [10] := by injection hinj
            rw [hresEq] at hc2ResLen; cases hc2ResLen
          | 1 =>
            simp [hOverlap] at hi
            have hj3 : hComp[3]? = some (HistoryEvent.respond 2 1 1 [20]) := by rw [hEq]; rfl
            have hj' : hComp[j]? = some (HistoryEvent.respond 2 c2.client c2.owner c2.res) := by
              rw [hi.1]; exact hj
            have heqj := hex.wf_comp.unique_respond j 3 2 c2.client 1 c2.owner 1 c2.res [20] hj' hj3
            subst heqj
            have hinj := Option.some.inj (hj'.symm.trans hj3)
            have hresEq : c2.res = [20] := by injection hinj
            rw [hresEq] at hc2ResLen; cases hc2ResLen
          | 2 => simp [hOverlap] at hi
          | 3 => simp [hOverlap] at hi
          | n + 4 => simp [hOverlap] at hiH; omega
  exact ⟨hNotDisj, hNonComm, hlin0, hlin1, hNotGlobal⟩

/-- Scheduler that dispatches at `t = 0` but never grants `.internalStep`
    (violating `fair_internal`). -/
def unfairNoInternalSched : Nat → SchedAction :=
  fun t => if t = 0 then .dispatchCall else .stall

/-- NEGATIVE #5A: Even on the safe, well-founded `concSerialLayer 2 1000` starting
    from non-quiescent state `⟨initRegState, 1⟩`, omitting `fair_internal` strictly
    refutes `EventualResponse` — proving `fair_internal` is genuinely required! -/
theorem neg_unfair_no_internal_fails_EventualResponse :
    ¬ EventualResponse concRegRel concRegObsMap
        (concSerialLayer 2 1000) (absRegLayer 2 1000)
        unfairNoInternalSched ⟨initRegState, 1⟩ initRegState (.write 0 42) := by
  intro hev
  let sc0 : ConcSerialState := ⟨initRegState, 1⟩
  have htrace : ∀ t,
      (unfairNoInternalSched t = .internalStep ∧ (concSerialLayer 2 1000).silent sc0 sc0) ∨
      ((unfairNoInternalSched t ≠ .internalStep ∨ ∀ s', ¬ (concSerialLayer 2 1000).silent sc0 s') ∧
        sc0 = sc0) := by
    intro t
    refine Or.inr ⟨Or.inl ?_, rfl⟩
    dsimp only [unfairNoInternalSched]
    split <;> decide
  obtain ⟨tQ, _, _, _, _, _, _, _, _, _, hqDone, _⟩ := hev (fun _ => sc0) rfl htrace
  exact hqDone ⟨initRegState, 0⟩ ⟨by decide, rfl⟩

/-- Nondeterministic concrete register layer whose `silent` relation allows BOTH a
    terminating scrub step (`scrubLeft - 1`) AND a silent self-loop (`s' = s`) whenever
    `0 < s.scrubLeft`. -/
def nondetLoopLayer :
    LayerSystem regCostUnit Nat ConcSerialState RegOp RegRes RegErr ConcRegEff
      (Nat → RegCell) RegState RegState Unit :=
  { concSerialLayer 2 1000 with
    silent := fun s s' =>
      (0 < s.scrubLeft ∧ s' = s) ∨
      (0 < s.scrubLeft ∧ s' = { s with scrubLeft := s.scrubLeft - 1 })
    silent_inv := by
      intro s s' ⟨hb, hsc⟩ hs
      rcases hs with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact ⟨hb, hsc⟩
      · exact ⟨hb, by dsimp only; omega⟩ }

/-- NEGATIVE #5B: A nondeterministic infinite silent loop (`nondetLoopLayer`) strictly
    fails `EventualResponse` from `⟨initRegState, 1⟩` even under an explicit fair
    scheduler (in fact under EVERY scheduler), because the trace-universal definition
    rejects adversarial non-terminating silent branches! -/
theorem neg_nondet_infinite_loop_fails_EventualResponse :
    let fairSched : Nat → SchedAction := fun t => if t % 2 = 0 then .internalStep else .dispatchCall
    (∀ t, ∃ t', t ≤ t' ∧ fairSched t' = .internalStep) ∧
    (∀ t, ∃ t', t ≤ t' ∧ fairSched t' = .dispatchCall) ∧
    (∀ sched,
      ¬ EventualResponse concRegRel concRegObsMap
          nondetLoopLayer (absRegLayer 2 1000)
          sched ⟨initRegState, 1⟩ initRegState (.write 0 42)) := by
  let fairSched : Nat → SchedAction := fun t => if t % 2 = 0 then .internalStep else .dispatchCall
  refine ⟨fun t => ⟨2 * t, by omega, by simp⟩,
          fun t => ⟨2 * t + 1, by omega, by simp⟩, ?_⟩
  intro sched hev
  let sc0 : ConcSerialState := ⟨initRegState, 1⟩
  have htrace : ∀ t,
      (sched t = .internalStep ∧ nondetLoopLayer.silent sc0 sc0) ∨
      ((sched t ≠ .internalStep ∨ ∀ s', ¬ nondetLoopLayer.silent sc0 s') ∧ sc0 = sc0) := by
    intro t
    by_cases hact : sched t = .internalStep
    · exact Or.inl ⟨hact, Or.inl ⟨by decide, rfl⟩⟩
    · exact Or.inr ⟨Or.inl hact, rfl⟩
  obtain ⟨tQ, _, _, _, _, _, _, _, _, _, hqDone, _⟩ := hev (fun _ => sc0) rfl htrace
  exact hqDone sc0 (Or.inl ⟨by decide, rfl⟩)

/-- Top-level AU-R2 sanity conjunction combining all flagship positive & negative checks. -/
theorem au_r2_sanity_check :
    Linearizable (absRegSeqSpec 2 1000) multiClientHistory ∧
    ¬ Linearizable (absRegSeqSpec 2 1000)
        [ .invoke 1 0 0 (.write 0 42), .respond 1 0 0 (.wrote 1)
        , .invoke 2 1 0 (.read 0), .respond 2 1 0 (.readVal 0 0) ] ∧
    ¬ WellFormedHistory
        ([ .invoke 1 0 0 (.write 0 7), .crashCut 1 0 [1], .recover 1 0 [] ] : History RegOp RegRes) ∧
    ¬ DisjointEffectChannels (some : Nat → Option Nat) (some : Nat → Option Nat) ∧
    ¬ EventualResponse concRegRel concRegObsMap
        (concSerialLayer 2 1000) (absRegLayer 2 1000)
        unfairNoInternalSched ⟨initRegState, 1⟩ initRegState (.write 0 42) ∧
    ¬ EventualResponse concRegRel concRegObsMap
        nondetLoopLayer (absRegLayer 2 1000)
        (fun t => if t % 2 = 0 then .internalStep else .dispatchCall)
        ⟨initRegState, 1⟩ initRegState (.write 0 42) :=
  ⟨pos_multi_client_contended_and_disjoint_linearizable.2,
   neg_stale_read_after_completed_write.2,
   neg_omitted_pending_at_recover.1,
   neg_overlapping_effects_break_locality.1,
   neg_unfair_no_internal_fails_EventualResponse,
   neg_nondet_infinite_loop_fails_EventualResponse.2.2 _⟩

end WrelaCI.AuHistoriesTests
