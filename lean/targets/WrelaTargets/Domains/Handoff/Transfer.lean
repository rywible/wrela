/-
  WrelaTargets.Domains.Handoff.Transfer:
  Linear `N + N` export/import cut-class composition, canonical checkpoint / private delta /
  compaction / interrupted-compaction recovery / duplicate-detection abstraction equivalence,
  4 (+ 5th) cross-target/cross-representation seats realizations, direct/code-only transfer
  and byte-cost comparison, effectful ledger/worker transfer, reversible & one-way versioned
  schema migrations, and fail-closed negative rejections (Design Contract E / AU-H2).

  Trust & isolation invariants:
  - Tier 0B domain module under `WrelaTargets.Domains.Handoff`.
  - Zero transitive imports from `WrelaCore.Isa.Rv64` or `WrelaCore.Core.HyperProbReflect`
    (imports ONLY `WrelaTargets.Domains.Handoff.Judgment` and `WrelaCore.Refinement.{Basic,Composition}`).
  - Strictly standard Lean foundations (`propext`, `Quot.sound`, `Classical.choice`).
  - Pure total definitions, zero floating-point arithmetic.
-/
import WrelaTargets.Domains.Handoff.Judgment
import WrelaCore.Refinement.Basic
import WrelaCore.Refinement.Composition

namespace WrelaTargets.Domains.Handoff.Transfer

open WrelaCore.Core.RelationalContract
open WrelaCore.Refinement
open WrelaTargets.Domains.Handoff.Judgment

/-! ============================================================================
    1. Abstraction Equivalence Through Canonical Checkpoints, Private Deltas,
       Compaction, Duplicate Detection, and Interrupted Compaction Recovery
    ============================================================================ -/

/-- Validated private delta WAL entry pairing sequence/epoch with optional effect & dedup IDs. -/
structure DeltaRecord (Delta : Type) where
  seq      : Nat
  epoch    : Nat
  payload  : Delta
  dedupKey : Option Nat
  effectId : Option Nat
  deriving DecidableEq, BEq, Repr

/-- Crash-safe atomic compaction stages matching Tier 1 `resident.rs`. -/
inductive CompactionStage where
  | clean
  | tempWritten
  | prepared
  | snapshotSwapped
  | committed
  deriving DecidableEq, BEq, Repr

/-- Log-structured private resident store with base snapshot, delta WAL, pending outbox,
    deduplication set, and crash-safe atomic compaction journal state. -/
structure ResidentStore (Abs Delta : Type) where
  baseState       : Abs
  baseSeq         : Nat
  epoch           : Nat
  wal             : List (DeltaRecord Delta)
  pendingOutbox   : List OutboxObligation
  dedupSeen       : List Nat
  stage           : CompactionStage
  stagedCompacted : Option (Abs × Nat)
  backup          : Option (Abs × Nat × List (DeltaRecord Delta))
  deriving DecidableEq, BEq, Repr

/-- Representation- and target-independent canonical checkpoint image. -/
structure CanonicalCheckpoint (Abs : Type) where
  logical       : Abs
  seq           : Nat
  epoch         : Nat
  pendingOutbox : List OutboxObligation
  dedupSeen     : List Nat
  deriving DecidableEq, BEq, Repr

/-- Replay an ordered delta WAL over a base snapshot. -/
def replayWal {Abs Delta : Type} (apply : Abs → Delta → Abs)
    (base : Abs) (wal : List (DeltaRecord Delta)) : Abs :=
  wal.foldl (fun s r => apply s r.payload) base

theorem replayWal_append {Abs Delta : Type} (apply : Abs → Delta → Abs)
    (base : Abs) (w1 w2 : List (DeltaRecord Delta)) :
    replayWal apply base (w1 ++ w2) = replayWal apply (replayWal apply base w1) w2 :=
  List.foldl_append

/-- Committed logical state view accounting for atomic compaction swap boundaries:
    once `snapshotSwapped` has atomically installed the compacted base snapshot before
    truncating `wal`, the committed logical state is `baseState` (preventing double replay). -/
def committedLogicalView {Abs Delta : Type} (apply : Abs → Delta → Abs)
    (st : ResidentStore Abs Delta) : Abs :=
  match st.stage with
  | .snapshotSwapped => st.baseState
  | _                => replayWal apply st.baseState st.wal

/-- Effective committed sequence watermark of a resident store. -/
def committedSeq {Abs Delta : Type} (st : ResidentStore Abs Delta) : Nat :=
  match st.stage with
  | .snapshotSwapped => st.baseSeq
  | _                => st.baseSeq + st.wal.length

/-- Export a target-neutral canonical checkpoint from a resident store. -/
def exportCanonical {Abs Delta : Type} (apply : Abs → Delta → Abs)
    (st : ResidentStore Abs Delta) : CanonicalCheckpoint Abs where
  logical       := committedLogicalView apply st
  seq           := committedSeq st
  epoch         := st.epoch
  pendingOutbox := st.pendingOutbox
  dedupSeen     := st.dedupSeen

/-- Reconstruct a fresh clean resident store on any target/epoch from a canonical checkpoint. -/
def importCanonical {Abs Delta : Type} (cp : CanonicalCheckpoint Abs)
    (newEpoch : Nat) : ResidentStore Abs Delta where
  baseState       := cp.logical
  baseSeq         := cp.seq
  epoch           := newEpoch
  wal             := []
  pendingOutbox   := cp.pendingOutbox
  dedupSeen       := cp.dedupSeen
  stage           := .clean
  stagedCompacted := none
  backup          := none

theorem canonical_checkpoint_roundtrip {Abs Delta : Type} (apply : Abs → Delta → Abs)
    (st : ResidentStore Abs Delta) (newEpoch : Nat) :
    let st' : ResidentStore Abs Delta := importCanonical (exportCanonical apply st) newEpoch
    committedLogicalView apply st' = committedLogicalView apply st ∧
    committedSeq st' = committedSeq st ∧
    st'.pendingOutbox = st.pendingOutbox ∧
    st'.dedupSeen = st.dedupSeen ∧
    st'.stage = .clean := by
  exact ⟨rfl, Nat.add_zero _, rfl, rfl, rfl⟩

/-- Duplicate-detecting delta commit: suppresses already-seen `dedupKey` without double apply,
    and otherwise appends the delta + records pending outbox receipt and dedup key. -/
def applyDeltaDedup {Abs Delta : Type}
    (st : ResidentStore Abs Delta) (delta : Delta) (dedupKey effectId : Nat) :
    ResidentStore Abs Delta × Bool :=
  if st.dedupSeen.contains dedupKey then
    (st, false)
  else
    let nextSeq := st.baseSeq + st.wal.length + 1
    let recEntry : DeltaRecord Delta :=
      { seq := nextSeq, epoch := st.epoch, payload := delta,
        dedupKey := some dedupKey, effectId := some effectId }
    let obl : OutboxObligation :=
      { effectId := effectId, dedupKey := dedupKey, dispatched := false, acked := false }
    ({ st with
       wal := st.wal ++ [recEntry]
       pendingOutbox := st.pendingOutbox ++ [obl]
       dedupSeen := dedupKey :: st.dedupSeen }, true)

theorem applyDeltaDedup_duplicate_noop {Abs Delta : Type}
    (st : ResidentStore Abs Delta) (delta : Delta) (dedupKey effectId : Nat)
    (hSeen : st.dedupSeen.contains dedupKey = true) :
    applyDeltaDedup st delta dedupKey effectId = (st, false) := by
  unfold applyDeltaDedup
  rw [hSeen]
  rfl

theorem applyDeltaDedup_fresh_advances {Abs Delta : Type} (apply : Abs → Delta → Abs)
    (st : ResidentStore Abs Delta) (delta : Delta) (dedupKey effectId : Nat)
    (hClean : st.stage = .clean)
    (hNew : st.dedupSeen.contains dedupKey = false) :
    let res := applyDeltaDedup st delta dedupKey effectId
    res.2 = true ∧
    committedLogicalView apply res.1 = apply (committedLogicalView apply st) delta ∧
    res.1.dedupSeen.contains dedupKey = true ∧
    res.1.pendingOutbox = st.pendingOutbox ++
      [{ effectId := effectId, dedupKey := dedupKey, dispatched := false, acked := false }] := by
  dsimp only
  unfold applyDeltaDedup
  rw [hNew]
  dsimp only [Bool.false_eq_true, ↓reduceIte]
  refine ⟨rfl, ?_, ?_, rfl⟩
  · simp [committedLogicalView, hClean, replayWal]
  · simp

/-- Compaction journal invariant across all five `CompactionStage`s. -/
def compactionInv {Abs Delta : Type} (apply : Abs → Delta → Abs)
    (st : ResidentStore Abs Delta) : Prop :=
  match st.stage with
  | .clean => True
  | .tempWritten =>
      st.stagedCompacted = some (replayWal apply st.baseState st.wal, st.baseSeq + st.wal.length)
  | .prepared =>
      ∃ b s w,
        st.backup = some (b, s, w) ∧
        replayWal apply b w = replayWal apply st.baseState st.wal ∧
        s + w.length = st.baseSeq + st.wal.length
  | .snapshotSwapped =>
      st.stagedCompacted = some (st.baseState, st.baseSeq)
  | .committed =>
      st.wal = []

/-- Complete clean compaction folding `wal` into `baseState` and resetting `wal := []`. -/
def compactClean {Abs Delta : Type} (apply : Abs → Delta → Abs)
    (st : ResidentStore Abs Delta) : ResidentStore Abs Delta :=
  { st with
    baseState := committedLogicalView apply st
    baseSeq := committedSeq st
    wal := []
    stage := .clean
    stagedCompacted := none
    backup := none }

/-- Crash-safe recovery procedure for every interrupted compaction boundary:
    - `clean` -> no-op
    - `tempWritten` -> remove orphan temp snapshot
    - `prepared` -> roll back from durable backup
    - `snapshotSwapped` -> roll forward (reset `wal := []`)
    - `committed` -> finalize cleanup -/
def recoverCompaction {Abs Delta : Type} (st : ResidentStore Abs Delta) : ResidentStore Abs Delta :=
  match st.stage with
  | .clean => st
  | .tempWritten => { st with stage := .clean, stagedCompacted := none }
  | .prepared =>
      match st.backup with
      | some (b, s, w) =>
          { st with
            baseState := b, baseSeq := s, wal := w,
            stage := .clean, stagedCompacted := none, backup := none }
      | none => { st with stage := .clean, stagedCompacted := none }
  | .snapshotSwapped =>
      { st with wal := [], stage := .clean, stagedCompacted := none, backup := none }
  | .committed =>
      { st with stage := .clean, stagedCompacted := none, backup := none }

theorem compaction_preserves_abstraction {Abs Delta : Type} (apply : Abs → Delta → Abs)
    (st : ResidentStore Abs Delta) :
    let st' := compactClean apply st
    committedLogicalView apply st' = committedLogicalView apply st ∧
    committedSeq st' = committedSeq st ∧
    st'.pendingOutbox = st.pendingOutbox ∧
    st'.dedupSeen = st.dedupSeen ∧
    st'.wal = [] ∧
    st'.stage = .clean := by
  exact ⟨rfl, Nat.add_zero _, rfl, rfl, rfl, rfl⟩

theorem interrupted_compaction_recovery_equiv {Abs Delta : Type} (apply : Abs → Delta → Abs)
    (st : ResidentStore Abs Delta) (hInv : compactionInv apply st) :
    committedLogicalView apply (recoverCompaction st) = committedLogicalView apply st ∧
    committedSeq (recoverCompaction st) = committedSeq st ∧
    (recoverCompaction st).pendingOutbox = st.pendingOutbox ∧
    (recoverCompaction st).dedupSeen = st.dedupSeen ∧
    (recoverCompaction st).stage = .clean := by
  cases hs : st.stage <;> simp only [compactionInv, hs] at hInv
  · simp [recoverCompaction, hs]
  · simp [recoverCompaction, committedLogicalView, committedSeq, hs]
  · rcases hInv with ⟨b, s, w, hbak, hrep, hseq⟩
    simp [recoverCompaction, committedLogicalView, committedSeq, hs, hbak, hrep, hseq]
  · simp [recoverCompaction, committedLogicalView, committedSeq, hs, replayWal]
  · simp [recoverCompaction, committedLogicalView, committedSeq, hs]

theorem recoverCompaction_idempotent {Abs Delta : Type} (st : ResidentStore Abs Delta) :
    recoverCompaction (recoverCompaction st) = recoverCompaction st := by
  cases hs : st.stage with
  | clean => simp [recoverCompaction, hs]
  | tempWritten => simp [recoverCompaction, hs]
  | prepared =>
      cases hb : st.backup <;> simp [recoverCompaction, hs, hb]
  | snapshotSwapped => simp [recoverCompaction, hs]
  | committed => simp [recoverCompaction, hs]

/-- Direct connection to `WrelaCore.Refinement.{Basic,Composition}`:
    log-structured `ResidentStore` with interrupted compaction crash cuts refines the
    abstract transition layer with `hasDurability := true` (`CrashRecoveryLaw`). -/
def residentLayerSystem {Abs Delta : Type} (apply : Abs → Delta → Abs) (initAbs : Abs) :
    LayerSystem ⟨"unit_trivial"⟩ Unit
      (ResidentStore Abs Delta) (Delta × Nat × Nat) Bool Unit (Option OutboxObligation)
      Unit (ResidentStore Abs Delta) (List Nat) (List OutboxObligation) where
  contract :=
    { init := fun st =>
        st.baseState = initAbs ∧ st.wal = [] ∧ st.stage = .clean ∧
        st.pendingOutbox = [] ∧ st.dedupSeen = []
      dom := fun _ _ => True
      accept := fun _ _ => True
      step := fun st inp st' out effs =>
        let r := applyDeltaDedup (recoverCompaction st) inp.1 inp.2.1 inp.2.2
        st' = r.1 ∧ out = .ok r.2 ∧
        effs = (if r.2 then [some { effectId := inp.2.2, dedupKey := inp.2.1,
                                    dispatched := false, acked := false }] else [])
      inv := compactionInv apply }
  silent := fun _ _ => False
  silent_inv := fun _ _ _ h => False.elim h
  frameOf := fun _ _ => ()
  costAlg := CostAlgebra.unitTrivial
  costOf := fun _ _ => ()
  durable :=
    { durableOf := id
      ackOf := fun st => st.dedupSeen
      outboxOf := fun st => st.pendingOutbox
      crashCut := fun st d => d = st ∧ compactionInv apply st
      recover := recoverCompaction }

def abstractDedupLayerSystem {Abs Delta : Type} (apply : Abs → Delta → Abs) (initAbs : Abs) :
    LayerSystem ⟨"unit_trivial"⟩ Unit
      (Abs × List Nat × List OutboxObligation) (Delta × Nat × Nat) Bool Unit (Option OutboxObligation)
      Unit (Abs × List Nat × List OutboxObligation) (List Nat) (List OutboxObligation) where
  contract :=
    { init := fun s => s = (initAbs, [], [])
      dom := fun _ _ => True
      accept := fun _ _ => True
      step := fun s inp s' out effs =>
        if s.2.1.contains inp.2.1 then
          s' = s ∧ out = .ok false ∧ effs = []
        else
          let obl : OutboxObligation :=
            { effectId := inp.2.2, dedupKey := inp.2.1, dispatched := false, acked := false }
          s' = (apply s.1 inp.1, inp.2.1 :: s.2.1, s.2.2 ++ [obl]) ∧
          out = .ok true ∧ effs = [some obl]
      inv := fun _ => True }
  silent := fun _ _ => False
  silent_inv := fun _ _ _ h => False.elim h
  frameOf := fun _ _ => ()
  costAlg := CostAlgebra.unitTrivial
  costOf := fun _ _ => ()
  durable :=
    { durableOf := id
      ackOf := fun s => s.2.1
      outboxOf := fun s => s.2.2
      crashCut := fun s d => d = s
      recover := id }

def residentAbsRel {Abs Delta : Type} (apply : Abs → Delta → Abs)
    (sc : ResidentStore Abs Delta) (sa : Abs × List Nat × List OutboxObligation) : Prop :=
  committedLogicalView apply sc = sa.1 ∧
  sc.dedupSeen = sa.2.1 ∧
  sc.pendingOutbox = sa.2.2

theorem resident_refines_abstract_durable {Abs Delta : Type}
    (apply : Abs → Delta → Abs) (initAbs : Abs) (d0 : Delta) :
    RefinementJudgment { hasDurability := true }
      (residentAbsRel apply)
      (ObsMap.id Bool Unit (Option OutboxObligation))
      (EnvAssumption.trivial () (d0, 0, 0))
      (residentLayerSystem apply initAbs)
      (abstractDedupLayerSystem apply initAbs)
      (CostBridge.id CostAlgebra.unitTrivial) := by
  refine
    { init_sim := ?_
      dom_preserve := fun _ _ _ _ _ _ _ _ _ _ _ => trivial
      accept_preserve := fun _ _ _ _ _ _ _ _ _ _ _ => Iff.rfl
      step_sim := ?_
      env_discipline := fun _ _ _ _ => trivial
      frame_law := fun h => by cases h
      stutter_law := fun h => by cases h
      stutter_discipline := fun _ _ _ _ h => h
      cost_law := fun h => by cases h
      recovery_law := ?_ }
  · intro _ sc ⟨hb, hw, hst, ho, hd⟩
    exact ⟨(initAbs, [], []), rfl, by simp [committedLogicalView, hb, hw, hst, replayWal], hd, ho⟩
  · intro _ _ _ _ sc sa inp sc' outC effsC _ ⟨hlog, hded, hout⟩ hcInv _ _ hstep
    rcases hstep with ⟨rfl, rfl, rfl⟩
    have hrec := interrupted_compaction_recovery_equiv apply sc hcInv
    rw [ObsMap.id_mapOutcome, ObsMap.id_projectEffs]
    cases hseen : sc.dedupSeen.contains inp.2.1 with
    | true =>
      have hseen' : (recoverCompaction sc).dedupSeen.contains inp.2.1 = true := by
        rw [hrec.2.2.2.1]; exact hseen
      have hnoop := applyDeltaDedup_duplicate_noop (recoverCompaction sc) inp.1 inp.2.1 inp.2.2 hseen'
      refine ⟨sa, ?_, ?_⟩
      · dsimp only [abstractDedupLayerSystem]
        rw [← hded, hseen, hnoop]
        exact ⟨rfl, rfl, rfl⟩
      · rw [hnoop]
        exact ⟨hrec.1.trans hlog, hrec.2.2.2.1.trans hded, hrec.2.2.1.trans hout⟩
    | false =>
      have hseen' : (recoverCompaction sc).dedupSeen.contains inp.2.1 = false := by
        rw [hrec.2.2.2.1]; exact hseen
      have hfr := applyDeltaDedup_fresh_advances apply (recoverCompaction sc) inp.1 inp.2.1 inp.2.2
        hrec.2.2.2.2 hseen'
      let obl : OutboxObligation :=
        { effectId := inp.2.2, dedupKey := inp.2.1, dispatched := false, acked := false }
      refine ⟨(apply sa.1 inp.1, inp.2.1 :: sa.2.1, sa.2.2 ++ [obl]), ?_, ?_⟩
      · dsimp only [abstractDedupLayerSystem]
        rw [← hded, hseen]
        simp [hfr.1, obl]
      · refine ⟨?_, ?_, ?_⟩
        · rw [hfr.2.1, hrec.1, hlog]
        · unfold applyDeltaDedup
          rw [hseen']
          simp [hrec.2.2.2.1, hded]
        · rw [hfr.2.2.2, hrec.2.2.1, hout]
  · intro _
    refine
      { durable_agree := fun _ _ ⟨_, hded, hout⟩ _ _ => ⟨hded, hout⟩
        clean_cut_admissible_c := fun _ hcInv => ⟨rfl, hcInv⟩
        clean_cut_admissible_a := fun _ _ => rfl
        crash_cut_valid := fun _ _ _ ⟨hd, hInv⟩ => by
          subst hd
          have hst := (interrupted_compaction_recovery_equiv apply _ hInv).2.2.2.2
          simp [residentLayerSystem, compactionInv, hst]
        recover_sim := fun sc sa dC ⟨hlog, hded, hout⟩ hcInv _ ⟨hd, _⟩ => by
          subst hd
          have hrec := interrupted_compaction_recovery_equiv apply dC hcInv
          refine ⟨sa, rfl, ?_, trivial, ?_, hrec.2.2.2.1, hrec.2.2.1, rfl, rfl⟩
          · simp [residentLayerSystem, compactionInv, hrec.2.2.2.2]
          · exact ⟨hrec.1.trans hlog, hrec.2.2.2.1.trans hded, hrec.2.2.1.trans hout⟩ }

/-! ============================================================================
    2. Linear `N + N` Cut-Class Composition Theorem Against AU-H1 Interface
    ============================================================================ -/

/-- Per-realization certificate bundle for joining logical cut class `C` under `policy`.
    For `N` implementations in one class, each implementation supplies ONLY its own
    1 `ExportSound` + 1 `ImportSound` witness (linear `N + N`, never `N(N-1)`). -/
structure ClassMember {Summary In Obs : Type}
    (C : LogicalCutClass Summary In Obs)
    (policy : SwitchPolicy Summary In Obs)
    (Pub Priv : Type) where
  realization       : Realization Pub Priv In Obs
  exportRel         : LiveCut Pub Priv → Summary → Prop
  importRel         : Summary → ObligationState → OwnerBinding → LiveCut Pub Priv → Prop
  exportSound       : ExportSound realization C exportRel
  importSound       : ImportSound C realization importRel
  exportDomainValid : ∀ k sym, exportRel k sym → C.summaryValid sym k.obligations
  inhabitedCovered  : ∃ h k, CoveredHistory realization h k ∧ Covered k C exportRel policy

theorem owner_bump_monotone (owner : OwnerBinding) :
    ∃ owner', owner'.fenced = true ∧ OwnerMonotone owner owner' :=
  ⟨{ owner with ownerEpoch := owner.ownerEpoch + 1, fenced := true }, rfl,
   ⟨rfl, Or.inl (Nat.lt_succ_self _), Nat.le_refl _⟩⟩

/-- Automatic compatibility derivation for ANY pair `(mA, mB)` in class `C`. -/
theorem classMember_compatible {PubA PrivA PubB PrivB Summary In Obs : Type}
    {C : LogicalCutClass Summary In Obs}
    {policy : SwitchPolicy Summary In Obs}
    (mA : ClassMember C policy PubA PrivA)
    (mB : ClassMember C policy PubB PrivB)
    (hMode : (cutClassSupport C.cutClass policy.transferMode).isSupported = true)
    (hProb : C.cutClass = .probabilisticSecret →
      policy.requireNoSecretBias = true ∧ policy.requireCondDistLaw = true) :
    Compatible mA.realization C mB.realization policy mA.exportRel mB.importRel where
  modeSupported        := hMode
  exportInImportDomain := mA.exportDomainValid
  ownerBumpValid       := owner_bump_monotone
  policyMatchesClass   := hProb

/-- Flagship Linear `N + N` Class Composition Theorem (Design Contract E / AU-H2):
    Given `AU-H1`'s shared `LogicalCutClass`, `ExportSound`, `ImportSound`, `Compatible`,
    `Covered`, and `factorization_implies_replaceable` interface — conditional on
    `MixedHistoryLaws` (proved in parallel by AU-H3 and instantiated jointly by AU-H4) —
    ANY ordered pair `(mA, mB)` of class members is `Replaceable` with ZERO pairwise lemmas. -/
theorem linear_class_transfer {PubA PrivA PubB PrivB Summary In Obs : Type}
    (contract : HistoryContract In Obs)
    (C : LogicalCutClass Summary In Obs)
    (policy : SwitchPolicy Summary In Obs)
    (mA : ClassMember C policy PubA PrivA)
    (mB : ClassMember C policy PubB PrivB)
    (hMode : (cutClassSupport C.cutClass policy.transferMode).isSupported = true)
    (hProb : C.cutClass = .probabilisticSecret →
      policy.requireNoSecretBias = true ∧ policy.requireCondDistLaw = true)
    (preCommitCrash : LiveCut PubA PrivA → LiveCut PubA PrivA → Obs → Prop)
    (obsProject : TraceEvent In Obs → TraceEvent In Obs)
    (hMixed : MixedHistoryLaws contract mA.realization C mB.realization policy
      mA.exportRel preCommitCrash obsProject) :
    Replaceable contract mA.realization mB.realization
      (factoredBoundary C policy mA.exportRel mB.importRel preCommitCrash obsProject) :=
  factorization_implies_replaceable contract mA.realization C mB.realization policy
    mA.exportRel mB.importRel preCommitCrash obsProject
    mA.exportSound
    mB.importSound
    (classMember_compatible mA mB hMode hProb)
    mA.inhabitedCovered
    hMixed

/-! ============================================================================
    3. Canonical 64-Seat Contract, Representation Bijections, and 4 (+ 5th) Realizations
    ============================================================================ -/

inductive SeatInput where
  | reserve
  | release (seat : Fin 64)
  deriving DecidableEq, BEq, Repr

inductive SeatObs where
  | reserved (seat : Fin 64)
  | released (seat : Fin 64)
  | rejectFull
  | rejectNotTaken
  | crashed
  deriving DecidableEq, BEq, Repr

def leastFreeAux (taken : Nat → Bool) (start : Nat) : Nat → Option (Fin 64)
  | 0 => none
  | rem + 1 =>
    if hlt : start < 64 then
      if taken start = false then some ⟨start, hlt⟩
      else leastFreeAux taken (start + 1) rem
    else none

def leastFree (taken : Nat → Bool) : Option (Fin 64) :=
  leastFreeAux taken 0 64

private theorem leastFreeAux_congr {f1 f2 : Nat → Bool}
    (h : ∀ k, k < 64 → f1 k = f2 k) (start rem : Nat) :
    leastFreeAux f1 start rem = leastFreeAux f2 start rem := by
  induction rem generalizing start with
  | zero => rfl
  | succ r ih =>
    unfold leastFreeAux
    by_cases hlt : start < 64
    · simp only [hlt, ↓reduceDIte, h start hlt]
      cases f2 start with
      | false => rfl
      | true => exact ih (start + 1)
    · simp [hlt]

theorem leastFree_congr {f1 f2 : Nat → Bool} (h : ∀ k, k < 64 → f1 k = f2 k) :
    leastFree f1 = leastFree f2 :=
  leastFreeAux_congr h 0 64

def setBit64 (m : BitVec 64) (k : Fin 64) : BitVec 64 :=
  m ||| (1#64 <<< k.val)

def clearBit64 (m : BitVec 64) (k : Fin 64) : BitVec 64 :=
  m &&& (~~~(1#64 <<< k.val))

private theorem getLsbD_unitBit64 (k j : Fin 64) :
    (1#64 <<< k.val).getLsbD j.val = decide (j = k) := by
  rw [BitVec.getLsbD_shiftLeft]
  have hjLt : j.val < 64 := j.isLt
  simp only [hjLt, decide_true, Bool.true_and]
  by_cases hjk : j = k
  · subst hjk
    have hsub : j.val - j.val = 0 := Nat.sub_self _
    simp [hsub]
  · have hne : j.val ≠ k.val := fun hv => hjk (Fin.ext hv)
    by_cases hle : k.val ≤ j.val
    · have hpos : j.val - k.val ≠ 0 := by omega
      have hbit : (1#64).getLsbD (j.val - k.val) = false := by
        rw [BitVec.getLsbD_ofNat]
        have hpow : (1 : Nat) / 2 ^ (j.val - k.val) = 0 := by
          cases hm : j.val - k.val with
          | zero => exact absurd hm hpos
          | succ t =>
            exact Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (by decide : 1 < 2)
              (Nat.le_self_pow (Nat.succ_ne_zero t) 2))
        simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hpow]
      simp [hjk, hbit]
    · simp [hjk, hle]

theorem getLsbD_setBit64 (m : BitVec 64) (k j : Fin 64) :
    (setBit64 m k).getLsbD j.val = if j = k then true else m.getLsbD j.val := by
  unfold setBit64
  rw [BitVec.getLsbD_or, getLsbD_unitBit64]
  by_cases hjk : j = k <;> simp [hjk]

theorem getLsbD_clearBit64 (m : BitVec 64) (k j : Fin 64) :
    (clearBit64 m k).getLsbD j.val = if j = k then false else m.getLsbD j.val := by
  unfold clearBit64
  rw [BitVec.getLsbD_and, BitVec.getLsbD_not, getLsbD_unitBit64]
  have hjLt : j.val < 64 := j.isLt
  simp only [hjLt, decide_true, Bool.true_and]
  by_cases hjk : j = k <;> simp [hjk]

def insertSorted64 (k : Fin 64) : List (Fin 64) → List (Fin 64)
  | [] => [k]
  | x :: xs =>
    if k.val < x.val then k :: x :: xs
    else if k = x then x :: xs
    else x :: insertSorted64 k xs

def removeSorted64 (k : Fin 64) : List (Fin 64) → List (Fin 64)
  | [] => []
  | x :: xs => if k = x then xs else x :: removeSorted64 k xs

theorem mem_insertSorted64 (k j : Fin 64) (xs : List (Fin 64)) :
    j ∈ insertSorted64 k xs ↔ j = k ∨ j ∈ xs := by
  induction xs with
  | nil => simp [insertSorted64]
  | cons x rest ih =>
    unfold insertSorted64
    by_cases hlt : k.val < x.val
    · simp [hlt]
    · simp only [hlt, ↓reduceIte]
      by_cases heq : k = x
      · subst heq
        simp only [↓reduceIte, List.mem_cons]
        constructor
        · intro h; rcases h with rfl | hr; exact Or.inl rfl; exact Or.inr (Or.inr hr)
        · intro h; rcases h with rfl | rfl | hr; exact Or.inl rfl; exact Or.inl rfl; exact Or.inr hr
      · simp only [heq, ↓reduceIte, List.mem_cons, ih]
        constructor
        · rintro (rfl | rfl | hr); exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr hr)
        · rintro (rfl | rfl | hr); exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr hr)

theorem pairwise_insertSorted64 (k : Fin 64) (xs : List (Fin 64))
    (hp : xs.Pairwise (fun a b => a.val < b.val)) :
    (insertSorted64 k xs).Pairwise (fun a b => a.val < b.val) := by
  induction xs with
  | nil => simp [insertSorted64]
  | cons x rest ih =>
    rw [List.pairwise_cons] at hp
    unfold insertSorted64
    by_cases hlt : k.val < x.val
    · simp only [hlt, ↓reduceIte, List.pairwise_cons]
      refine ⟨fun y hy => ?_, hp.1, hp.2⟩
      rcases List.mem_cons.mp hy with rfl | hm
      · exact hlt
      · exact Nat.lt_trans hlt (hp.1 y hm)
    · simp only [hlt, ↓reduceIte]
      by_cases heq : k = x
      · subst heq
        simp only [↓reduceIte, List.pairwise_cons]
        exact hp
      · simp only [heq, ↓reduceIte, List.pairwise_cons]
        refine ⟨fun y hy => ?_, ih hp.2⟩
        rcases (mem_insertSorted64 k y rest).mp hy with heqy | hm
        · rw [heqy]
          have hne : k.val ≠ x.val := fun hv => heq (Fin.ext hv)
          omega
        · exact hp.1 y hm

theorem mem_removeSorted64 (k j : Fin 64) (xs : List (Fin 64))
    (hp : xs.Pairwise (fun a b => a.val < b.val)) :
    j ∈ removeSorted64 k xs ↔ j ≠ k ∧ j ∈ xs := by
  induction xs with
  | nil => simp [removeSorted64]
  | cons x rest ih =>
    rw [List.pairwise_cons] at hp
    unfold removeSorted64
    by_cases hkx : k = x
    · subst hkx
      simp only [↓reduceIte, List.mem_cons]
      constructor
      · intro hm
        have hlt := hp.1 j hm
        exact ⟨fun heq => by subst heq; omega, Or.inr hm⟩
      · rintro ⟨hne, rfl | hm⟩
        · exact absurd rfl hne
        · exact hm
    · simp only [hkx, ↓reduceIte, List.mem_cons, ih hp.2]
      constructor
      · rintro (rfl | ⟨hne, hm⟩)
        · exact ⟨Ne.symm hkx, Or.inl rfl⟩
        · exact ⟨hne, Or.inr hm⟩
      · rintro ⟨hne, rfl | hm⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hne, hm⟩

theorem pairwise_removeSorted64 (k : Fin 64) (xs : List (Fin 64))
    (hp : xs.Pairwise (fun a b => a.val < b.val)) :
    (removeSorted64 k xs).Pairwise (fun a b => a.val < b.val) := by
  induction xs with
  | nil => simp [removeSorted64]
  | cons x rest ih =>
    rw [List.pairwise_cons] at hp
    unfold removeSorted64
    by_cases hkx : k = x
    · simp [hkx, hp.2]
    · simp only [hkx, ↓reduceIte, List.pairwise_cons]
      refine ⟨fun y hy => ?_, ih hp.2⟩
      exact hp.1 y ((mem_removeSorted64 k y rest hp.2).mp hy).2

/-- Strictly ascending `List (Fin 64)` canonical summary projection from `BitVec 64`. -/
def maskToSortedAux (m : BitVec 64) (start : Nat) : Nat → List (Fin 64)
  | 0 => []
  | rem + 1 =>
    if hlt : start < 64 then
      let rest := maskToSortedAux m (start + 1) rem
      if m.getLsbD start then ⟨start, hlt⟩ :: rest else rest
    else []

def maskToSorted (m : BitVec 64) : List (Fin 64) :=
  maskToSortedAux m 0 64

def sortedToMask (xs : List (Fin 64)) : BitVec 64 :=
  xs.foldl setBit64 0#64

private theorem mem_maskToSortedAux (m : BitVec 64) (start rem : Nat) (k : Fin 64) :
    k ∈ maskToSortedAux m start rem ↔
      start ≤ k.val ∧ k.val < start + rem ∧ m.getLsbD k.val = true := by
  induction rem generalizing start with
  | zero =>
    simp only [maskToSortedAux, List.not_mem_nil, Nat.add_zero, false_iff]
    omega
  | succ r ih =>
    unfold maskToSortedAux
    by_cases hlt : start < 64
    · simp only [hlt, ↓reduceDIte]
      cases hb : m.getLsbD start with
      | true =>
        simp only [↓reduceIte, List.mem_cons, ih (start + 1)]
        constructor
        · rintro (rfl | ⟨h1, h2, h3⟩)
          · exact ⟨Nat.le_refl _, by dsimp only; omega, hb⟩
          · exact ⟨by omega, by omega, h3⟩
        · rintro ⟨h1, h2, h3⟩
          by_cases heq : k.val = start
          · exact Or.inl (Fin.ext heq)
          · exact Or.inr ⟨by omega, by omega, h3⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ih (start + 1)]
        constructor
        · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, by omega, h3⟩
        · rintro ⟨h1, h2, h3⟩
          have hne : k.val ≠ start := fun heq => by rw [heq, hb] at h3; cases h3
          exact ⟨by omega, by omega, h3⟩
    · simp only [hlt, ↓reduceDIte, List.not_mem_nil, false_iff]
      have hk := k.isLt; omega

theorem mem_maskToSorted (m : BitVec 64) (k : Fin 64) :
    k ∈ maskToSorted m ↔ m.getLsbD k.val = true := by
  rw [maskToSorted, mem_maskToSortedAux]
  exact ⟨fun h => h.2.2, fun h => ⟨Nat.zero_le _, k.isLt, h⟩⟩

private theorem pairwise_maskToSortedAux (m : BitVec 64) (start rem : Nat) :
    (maskToSortedAux m start rem).Pairwise (fun a b => a.val < b.val) := by
  induction rem generalizing start with
  | zero => exact List.Pairwise.nil
  | succ r ih =>
    unfold maskToSortedAux
    by_cases hlt : start < 64
    · simp only [hlt, ↓reduceDIte]
      cases m.getLsbD start with
      | false => exact ih (start + 1)
      | true =>
        simp only [↓reduceIte, List.pairwise_cons]
        refine ⟨fun y hy => ?_, ih (start + 1)⟩
        have h := (mem_maskToSortedAux m (start + 1) r y).mp hy
        exact Nat.lt_of_lt_of_le (Nat.lt_succ_self start) h.1
    · simp [hlt]

theorem pairwise_maskToSorted (m : BitVec 64) :
    (maskToSorted m).Pairwise (fun a b => a.val < b.val) :=
  pairwise_maskToSortedAux m 0 64

private theorem getLsbD_foldl_setBit64 (xs : List (Fin 64)) (acc : BitVec 64) (k : Fin 64) :
    (xs.foldl setBit64 acc).getLsbD k.val = (acc.getLsbD k.val || decide (k ∈ xs)) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldl_cons, ih, getLsbD_setBit64, List.mem_cons]
    by_cases hkx : k = x
    · subst hkx; simp
    · simp [hkx]

theorem getLsbD_sortedToMask (xs : List (Fin 64)) (k : Fin 64) :
    (sortedToMask xs).getLsbD k.val = decide (k ∈ xs) := by
  unfold sortedToMask
  rw [getLsbD_foldl_setBit64]
  simp

theorem sorted_eq_of_mem_iff {xs ys : List (Fin 64)}
    (hx : xs.Pairwise (fun a b => a.val < b.val))
    (hy : ys.Pairwise (fun a b => a.val < b.val))
    (hmem : ∀ k, k ∈ xs ↔ k ∈ ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y _ => exact absurd ((hmem y).mpr (List.Mem.head _)) (by simp)
  | cons x xr ih =>
    cases ys with
    | nil => exact absurd ((hmem x).mp (List.Mem.head _)) (by simp)
    | cons y yr =>
      rw [List.pairwise_cons] at hx hy
      have hxy : x = y := by
        have hxInY := (hmem x).mp (List.Mem.head _)
        have hyInX := (hmem y).mpr (List.Mem.head _)
        rcases List.mem_cons.mp hxInY with rfl | hxYr
        · rfl
        · rcases List.mem_cons.mp hyInX with rfl | hyXr
          · rfl
          · have h1 := hy.1 x hxYr
            have h2 := hx.1 y hyXr
            omega
      subst hxy
      congr 1
      apply ih hx.2 hy.2
      intro k
      constructor
      · intro hkr
        have hne : k ≠ x := fun heq => by subst heq; have := hx.1 k hkr; omega
        rcases List.mem_cons.mp ((hmem k).mp (List.Mem.tail x hkr)) with rfl | hky
        · exact absurd rfl hne
        · exact hky
      · intro hkr
        have hne : k ≠ x := fun heq => by subst heq; have := hy.1 k hkr; omega
        rcases List.mem_cons.mp ((hmem k).mpr (List.Mem.tail x hkr)) with rfl | hkx
        · exact absurd rfl hne
        · exact hkx

theorem maskToSorted_sortedToMask (xs : List (Fin 64))
    (hp : xs.Pairwise (fun a b => a.val < b.val)) :
    maskToSorted (sortedToMask xs) = xs := by
  apply sorted_eq_of_mem_iff (pairwise_maskToSorted _) hp
  intro k
  rw [mem_maskToSorted, getLsbD_sortedToMask, decide_eq_true_eq]

theorem sortedToMask_maskToSorted (m : BitVec 64) :
    sortedToMask (maskToSorted m) = m := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h := getLsbD_sortedToMask (maskToSorted m) ⟨i, hi⟩
  rw [h]
  by_cases hs : (⟨i, hi⟩ : Fin 64) ∈ maskToSorted m
  · rw [decide_eq_true hs, (mem_maskToSorted m ⟨i, hi⟩).mp hs]
  · rw [decide_eq_false hs]
    cases hb : m.getLsbD i with
    | false => rfl
    | true => exact absurd ((mem_maskToSorted m ⟨i, hi⟩).mpr hb) hs

/-- Canonical abstract 64-seat step semantics on strictly ascending `List (Fin 64)`. -/
def seatsAbsLookup (xs : List (Fin 64)) (k : Nat) : Bool :=
  if h : k < 64 then decide (⟨k, h⟩ ∈ xs) else true

def seatsAbsStep (xs : List (Fin 64)) (inp : SeatInput) : List (Fin 64) × SeatObs :=
  match inp with
  | .reserve =>
    match leastFree (seatsAbsLookup xs) with
    | some k => (insertSorted64 k xs, .reserved k)
    | none   => (xs, .rejectFull)
  | .release s =>
    if decide (s ∈ xs) then (removeSorted64 s xs, .released s)
    else (xs, .rejectNotTaken)

theorem seatsAbsStep_preserves_pairwise (xs : List (Fin 64)) (inp : SeatInput)
    (hp : xs.Pairwise (fun a b => a.val < b.val)) :
    (seatsAbsStep xs inp).1.Pairwise (fun a b => a.val < b.val) := by
  cases inp with
  | reserve =>
    dsimp [seatsAbsStep]
    cases leastFree (seatsAbsLookup xs) with
    | some k => exact pairwise_insertSorted64 k xs hp
    | none => exact hp
  | release s =>
    dsimp [seatsAbsStep]
    cases decide (s ∈ xs) with
    | true => exact pairwise_removeSorted64 s xs hp
    | false => exact hp

/-- Abstract seats trace semantics (ordinary steps + state-preserving clean crash). -/
inductive SeatsAbsRun : List (Fin 64) → List (TraceEvent SeatInput SeatObs) → List (Fin 64) → Prop where
  | nil (xs : List (Fin 64)) : SeatsAbsRun xs [] xs
  | step {xs1 xs2 : List (Fin 64)} {inp : SeatInput} {tr : List (TraceEvent SeatInput SeatObs)} :
      SeatsAbsRun (seatsAbsStep xs1 inp).1 tr xs2 →
      SeatsAbsRun xs1 (.step inp (seatsAbsStep xs1 inp).2 :: tr) xs2
  | crash {xs1 xs2 : List (Fin 64)} {tr : List (TraceEvent SeatInput SeatObs)} :
      SeatsAbsRun xs1 tr xs2 →
      SeatsAbsRun xs1 (.crash .crashed :: tr) xs2

theorem seatsAbsRun_append {xs0 xs1 xs2 : List (Fin 64)} {h1 h2 : List (TraceEvent SeatInput SeatObs)}
    (r1 : SeatsAbsRun xs0 h1 xs1) (r2 : SeatsAbsRun xs1 h2 xs2) :
    SeatsAbsRun xs0 (h1 ++ h2) xs2 := by
  induction r1 with
  | nil => exact r2
  | step _ ih => exact SeatsAbsRun.step (ih r2)
  | crash _ ih => exact SeatsAbsRun.crash (ih r2)

theorem seatsAbsRun_prefix {xs0 xs2 : List (Fin 64)} {h1 h2 : List (TraceEvent SeatInput SeatObs)}
    (r : SeatsAbsRun xs0 (h1 ++ h2) xs2) : ∃ xs1, SeatsAbsRun xs0 h1 xs1 := by
  induction h1 generalizing xs0 with
  | nil => exact ⟨xs0, SeatsAbsRun.nil xs0⟩
  | cons e rest ih =>
    cases r with
    | step r' =>
      obtain ⟨xs1, hr1⟩ := ih r'
      exact ⟨xs1, SeatsAbsRun.step hr1⟩
    | crash r' =>
      obtain ⟨xs1, hr1⟩ := ih r'
      exact ⟨xs1, SeatsAbsRun.crash hr1⟩

/-- Prefix-closed history contract for the 64-seat allocator. -/
def seatsHistoryContract : HistoryContract SeatInput SeatObs where
  legalHistory := fun tr => ∃ xsFin, SeatsAbsRun [] tr xsFin
  prefixClosed := fun _ _ ⟨_, hr⟩ => seatsAbsRun_prefix hr

/-- Shared logical cut class `C` for ALL 64-seat realizations (Design Contract E / AU-H1). -/
def seatsCutClass : LogicalCutClass (List (Fin 64)) SeatInput SeatObs where
  classId         := "class_seats_64_canonical_v1"
  cutClass        := .reprChanging
  behavioralEpoch := 1
  summaryValid    := fun sym _ => sym.Pairwise (fun a b => a.val < b.val)
  logicalCont     := fun _ sym _ tr => ∃ xs', SeatsAbsRun sym tr xs'

/-- Shared canonical switch policy for the 64-seat cut class. -/
def seatsSwitchPolicy : SwitchPolicy (List (Fin 64)) SeatInput SeatObs where
  policyId            := "pol_seats_64_canonical_v1"
  transferMode        := .canonical
  publicSwitchGuard   := fun _ _ => true
  requireNoSecretBias := false
  requireCondDistLaw  := false
  maxDrainSteps       := 0

/-- Generic builder for a concrete 64-seat realization from its representation step function. -/
def mkSeatsRealization {Pub : Type}
    (binding : RealizationBinding)
    (initPub : Pub) (invPub : Pub → Prop) (stepPub : Pub → SeatInput → Pub × SeatObs) :
    Realization Pub Unit SeatInput SeatObs where
  binding := binding
  init := fun k =>
    k.publicSnapshot = initPub ∧ invPub k.publicSnapshot ∧ k.owner.fenced = true ∧
    (k.cutClass = .reprChanging ∨ k.cutClass = .checkpoint) ∧
    k.schemaDigest = binding.schemaDigest
  step := fun k1 inp k2 obs =>
    invPub k1.publicSnapshot ∧
    k2 = { k1 with publicSnapshot := (stepPub k1.publicSnapshot inp).1 } ∧
    obs = (stepPub k1.publicSnapshot inp).2
  crash := fun k1 k2 obs =>
    invPub k1.publicSnapshot ∧ k2 = k1 ∧ obs = .crashed
  inv := fun k =>
    invPub k.publicSnapshot ∧ k.owner.fenced = true ∧
    (k.cutClass = .reprChanging ∨ k.cutClass = .checkpoint) ∧
    k.schemaDigest = binding.schemaDigest

/-- Concrete Bitset64 transition step (shared by `BitsetRv64` and `BitsetWasm`). -/
def bitsetStep (m : BitVec 64) (inp : SeatInput) : BitVec 64 × SeatObs :=
  match inp with
  | .reserve =>
    match leastFree (fun k => m.getLsbD k) with
    | some k => (setBit64 m k, .reserved k)
    | none   => (m, .rejectFull)
  | .release s =>
    if m.getLsbD s.val then (clearBit64 m s, .released s)
    else (m, .rejectNotTaken)

theorem bitsetStep_sim (m : BitVec 64) (inp : SeatInput) :
    maskToSorted (bitsetStep m inp).1 = (seatsAbsStep (maskToSorted m) inp).1 ∧
    (bitsetStep m inp).2 = (seatsAbsStep (maskToSorted m) inp).2 := by
  have hL : leastFree (fun k => m.getLsbD k) = leastFree (seatsAbsLookup (maskToSorted m)) := by
    apply leastFree_congr
    intro k hk
    simp only [seatsAbsLookup, hk, ↓reduceDIte, mem_maskToSorted]
    cases m.getLsbD k <;> rfl
  cases inp with
  | reserve =>
    dsimp [bitsetStep, seatsAbsStep]
    rw [hL]
    cases hlf : leastFree (seatsAbsLookup (maskToSorted m)) with
    | none => exact ⟨rfl, rfl⟩
    | some k =>
      refine ⟨?_, rfl⟩
      apply sorted_eq_of_mem_iff (pairwise_maskToSorted _)
        (pairwise_insertSorted64 k _ (pairwise_maskToSorted m))
      intro j
      rw [mem_maskToSorted, getLsbD_setBit64, mem_insertSorted64, mem_maskToSorted]
      by_cases hjk : j = k <;> simp [hjk]
  | release s =>
    dsimp [bitsetStep, seatsAbsStep]
    have hm : decide (s ∈ maskToSorted m) = m.getLsbD s.val := by
      by_cases hs : s ∈ maskToSorted m
      · rw [decide_eq_true hs, (mem_maskToSorted m s).mp hs]
      · rw [decide_eq_false hs]
        cases hb : m.getLsbD s.val with
        | false => rfl
        | true => exact absurd ((mem_maskToSorted m s).mpr hb) hs
    rw [hm]
    cases hbit : m.getLsbD s.val with
    | false => exact ⟨rfl, rfl⟩
    | true =>
      refine ⟨?_, by simp⟩
      simp only [↓reduceIte]
      apply sorted_eq_of_mem_iff (pairwise_maskToSorted _)
        (pairwise_removeSorted64 s _ (pairwise_maskToSorted m))
      intro j
      rw [mem_maskToSorted, getLsbD_clearBit64, mem_removeSorted64 s j _ (pairwise_maskToSorted m),
        mem_maskToSorted]
      by_cases hjs : j = s <;> simp [hjs]

/-- Per-realization seats witness bundle (purely unary in `Pub`, independent of any peer). -/
structure SeatsMember (Pub : Type) where
  member       : ClassMember seatsCutClass seatsSwitchPolicy Pub Unit
  toSummary    : Pub → List (Fin 64)
  exportRel_eq : ∀ k sym, member.exportRel k sym ↔
    sym = toSummary k.publicSnapshot ∧ (toSummary k.publicSnapshot).Pairwise (fun a b => a.val < b.val)
  run_abs      : ∀ h k, CoveredHistory member.realization h k →
    SeatsAbsRun [] h (toSummary k.publicSnapshot)
  crash_pres   : ∀ k1 k2 obs, member.realization.crash k1 k2 obs →
    toSummary k2.publicSnapshot = toSummary k1.publicSnapshot ∧ obs = .crashed
  run_from_abs : ∀ k1 tr k2, member.realization.inv k1 → RunFrom member.realization k1 tr k2 →
    SeatsAbsRun (toSummary k1.publicSnapshot) tr (toSummary k2.publicSnapshot)

/-- Helper proving `RunFrom` simulation for any `mkSeatsRealization` whose step simulates `seatsAbsStep`. -/
private theorem mkSeats_run_sim {Pub : Type}
    (binding : RealizationBinding) (initPub : Pub) (invPub : Pub → Prop)
    (stepPub : Pub → SeatInput → Pub × SeatObs)
    (toSum : Pub → List (Fin 64))
    (hInvStep : ∀ p inp, invPub p → invPub (stepPub p inp).1)
    (hSim : ∀ p inp, invPub p →
      toSum (stepPub p inp).1 = (seatsAbsStep (toSum p) inp).1 ∧
      (stepPub p inp).2 = (seatsAbsStep (toSum p) inp).2)
    {k0 k1 : LiveCut Pub Unit} {tr : List (TraceEvent SeatInput SeatObs)}
    (hInv0 : (mkSeatsRealization binding initPub invPub stepPub).inv k0)
    (hr : RunFrom (mkSeatsRealization binding initPub invPub stepPub) k0 tr k1) :
    (mkSeatsRealization binding initPub invPub stepPub).inv k1 ∧
    SeatsAbsRun (toSum k0.publicSnapshot) tr (toSum k1.publicSnapshot) := by
  induction hr with
  | nil => exact ⟨hInv0, SeatsAbsRun.nil _⟩
  | @step kA _ kC inp _ _ hs _ ih =>
    rcases hs with ⟨hp, rfl, rfl⟩
    have hInv1 : (mkSeatsRealization binding initPub invPub stepPub).inv
        { kA with publicSnapshot := (stepPub kA.publicSnapshot inp).1 } :=
      ⟨hInvStep _ _ hp, hInv0.2.1, hInv0.2.2.1, hInv0.2.2.2⟩
    obtain ⟨hInv2, hRun⟩ := ih hInv1
    obtain ⟨hState, hObs⟩ := hSim _ _ hp
    refine ⟨hInv2, ?_⟩
    rw [hObs]
    exact SeatsAbsRun.step (hState ▸ hRun)
  | crash hc _ ih =>
    rcases hc with ⟨_, rfl, rfl⟩
    obtain ⟨hInv2, hRun⟩ := ih hInv0
    exact ⟨hInv2, SeatsAbsRun.crash hRun⟩

/-- Generic unary `SeatsMember` builder: requires ONLY the implementation's own `ExportSound`
    and `ImportSound` witnesses (plus its unary simulation properties). -/
def mkSeatsMember {Pub : Type}
    (binding : RealizationBinding) (initPub : Pub) (invPub : Pub → Prop)
    (stepPub : Pub → SeatInput → Pub × SeatObs)
    (toSum : Pub → List (Fin 64)) (fromSum : List (Fin 64) → Pub)
    (hSch : binding.schemaDigest ≠ "")
    (hInitInv : invPub initPub)
    (hInitEmpty : toSum initPub = [])
    (hInvStep : ∀ p inp, invPub p → invPub (stepPub p inp).1)
    (hToSumPw : ∀ p, invPub p → (toSum p).Pairwise (fun a b => a.val < b.val))
    (hFromInv : ∀ sym, sym.Pairwise (fun a b => a.val < b.val) → invPub (fromSum sym))
    (hRound : ∀ sym, sym.Pairwise (fun a b => a.val < b.val) → toSum (fromSum sym) = sym)
    (hSim : ∀ p inp, invPub p →
      toSum (stepPub p inp).1 = (seatsAbsStep (toSum p) inp).1 ∧
      (stepPub p inp).2 = (seatsAbsStep (toSum p) inp).2) :
    SeatsMember Pub where
  member :=
    { realization := mkSeatsRealization binding initPub invPub stepPub
      exportRel := fun k sym =>
        sym = toSum k.publicSnapshot ∧
        (toSum k.publicSnapshot).Pairwise (fun (a b : Fin 64) => a.val < b.val)
      importRel := fun sym obls owner kB =>
        kB = { publicSnapshot := fromSum sym
               privateHandle := { secretBlobDigest := none, privateState := () }
               obligations := obls
               owner := owner
               cutClass := .reprChanging
               schemaDigest := binding.schemaDigest }
      exportSound :=
        { schemaValid := hSch
          invReachable := fun _ _ ⟨_, hInit, hRun⟩ =>
            (mkSeats_run_sim binding initPub invPub stepPub toSum hInvStep hSim
              ⟨hInit.2.1, hInit.2.2⟩ hRun).1
          exportTotal := fun _ kA _ hInv _ => ⟨toSum kA.publicSnapshot, rfl, hToSumPw _ hInv.1⟩ }
      importSound :=
        { schemaValid := hSch
          importTotal := fun sym obls owner hValid hf =>
            ⟨{ publicSnapshot := fromSum sym
               privateHandle := { secretBlobDigest := none, privateState := () }
               obligations := obls
               owner := owner
               cutClass := .reprChanging
               schemaDigest := binding.schemaDigest },
             rfl, ⟨hFromInv sym hValid, hf, Or.inl rfl, rfl⟩, rfl, ownerMonotone_refl owner hf⟩
          importPreservesCont := fun _ sym obls owner kB tr kB' hValid hf hIR hRun => by
            have hkEq : kB =
                ({ publicSnapshot := fromSum sym
                   privateHandle := { secretBlobDigest := none, privateState := () }
                   obligations := obls
                   owner := owner
                   cutClass := .reprChanging
                   schemaDigest := binding.schemaDigest } : LiveCut Pub Unit) := hIR
            rw [hkEq] at hRun
            have hSimRun := (mkSeats_run_sim binding initPub invPub stepPub toSum hInvStep hSim
              ⟨hFromInv sym hValid, hf, Or.inl rfl, rfl⟩ hRun).2
            exact ⟨toSum kB'.publicSnapshot, hRound sym hValid ▸ hSimRun⟩ }
      exportDomainValid := fun _ _ hER => hER.1 ▸ hER.2
      inhabitedCovered :=
        ⟨[],
         { publicSnapshot := initPub
           privateHandle := { secretBlobDigest := none, privateState := () }
           obligations := emptyObligations
           owner := { ownerEpoch := 1, ownerSeq := 0, snapshotVersion := 0, fenced := true }
           cutClass := .reprChanging
           schemaDigest := binding.schemaDigest },
         ⟨{ publicSnapshot := initPub
            privateHandle := { secretBlobDigest := none, privateState := () }
            obligations := emptyObligations
            owner := { ownerEpoch := 1, ownerSeq := 0, snapshotVersion := 0, fenced := true }
            cutClass := .reprChanging
            schemaDigest := binding.schemaDigest },
          ⟨rfl, hInitInv, rfl, Or.inl rfl, rfl⟩, RunFrom.nil _⟩,
         ⟨rfl, hSch, fun _ _ => rfl⟩⟩ }
  toSummary := toSum
  exportRel_eq := fun _ _ => Iff.rfl
  run_abs := fun _ _ ⟨k0, hInit, hRun⟩ => by
    have hSimRun := (mkSeats_run_sim binding initPub invPub stepPub toSum hInvStep hSim
      ⟨hInit.2.1, hInit.2.2⟩ hRun).2
    rw [hInit.1, hInitEmpty] at hSimRun
    exact hSimRun
  crash_pres := fun _ _ _ ⟨_, hEq, hObs⟩ => ⟨congrArg (fun k => toSum k.publicSnapshot) hEq, hObs⟩
  run_from_abs := fun _ _ _ hInv hRun =>
    (mkSeats_run_sim binding initPub invPub stepPub toSum hInvStep hSim hInv hRun).2

/-- Shared class-level `MixedHistoryLaws` discharge for ANY ordered pair `(mA, mB)` of
    `SeatsMember`s (discharged ONCE for the entire class, independent of `N`). -/
theorem seats_mixed_history_laws {PubA PubB : Type}
    (mA : SeatsMember PubA) (mB : SeatsMember PubB) :
    MixedHistoryLaws seatsHistoryContract mA.member.realization seatsCutClass
      mB.member.realization seatsSwitchPolicy mA.member.exportRel
      mA.member.realization.crash id where
  preCommitCrashCovers := fun _ _ _ h => h
  obsProjectFaithful   := fun _ => rfl
  continuationLegal := fun h kA sym tr hCov hER _ ⟨xs', hCont⟩ => by
    rw [List.map_id]
    have hPre := mA.run_abs h kA hCov
    have hSym : sym = mA.toSummary kA.publicSnapshot := ((mA.exportRel_eq kA sym).mp hER).1
    subst hSym
    exact ⟨xs', seatsAbsRun_append hPre hCont⟩
  preCommitCrashLegal := fun h kA kRec obs tr kA' hCov _ hCrash hRunRec => by
    rw [List.map_id]
    have hPre := mA.run_abs h kA hCov
    have hInvA := mA.member.exportSound.invReachable h kA hCov
    obtain ⟨hSumEq, hObsEq⟩ := mA.crash_pres kA kRec obs hCrash
    have hInvRec : mA.member.realization.inv kRec := by
      have hRecCov : CoveredHistory mA.member.realization (h ++ [.crash obs]) kRec := by
        obtain ⟨k0, hInit, hRun0⟩ := hCov
        exact ⟨k0, hInit, runFrom_append hRun0 (RunFrom.crash hCrash (RunFrom.nil _))⟩
      exact mA.member.exportSound.invReachable _ _ hRecCov
    have hPost := mA.run_from_abs kRec tr kA' hInvRec hRunRec
    rw [hSumEq] at hPost
    subst hObsEq
    exact ⟨mA.toSummary kA'.publicSnapshot, seatsAbsRun_append hPre (SeatsAbsRun.crash hPost)⟩
  publicSwitchInvariance := fun _ _ _ _ _ _ _ => rfl

/-- ONE shared Seats class theorem deriving `Replaceable(A, B)` for ANY ordered pair `(mA, mB)`
    directly from `linear_class_transfer` (and thus `AU-H1`'s `factorization_implies_replaceable`). -/
theorem seats_linear_transfer {PubA PubB : Type}
    (mA : SeatsMember PubA) (mB : SeatsMember PubB) :
    Replaceable seatsHistoryContract mA.member.realization mB.member.realization
      (factoredBoundary seatsCutClass seatsSwitchPolicy
        mA.member.exportRel mB.member.importRel mA.member.realization.crash id) :=
  linear_class_transfer seatsHistoryContract seatsCutClass seatsSwitchPolicy
    mA.member mB.member rfl (fun h => by cases h)
    mA.member.realization.crash id
    (seats_mixed_history_laws mA mB)

/-! ### The 4 Base Seats Implementations (Strictly 4 `ExportSound` + 4 `ImportSound` Witnesses) -/

def bitsetRv64Binding : RealizationBinding where
  realizationDigest   := "real_seats_bitset_rv64_v1"
  admissionRootDigest := "root_seats_bitset_rv64_v1"
  schemaDigest        := "schema_seats_64_v1"
  theoremId           := "thm_seats_bitset_rv64_v1"

def bitsetWasmBinding : RealizationBinding where
  realizationDigest   := "real_seats_bitset_wasm_v1"
  admissionRootDigest := "root_seats_bitset_wasm_v1"
  schemaDigest        := "schema_seats_64_v1"
  theoremId           := "thm_seats_bitset_wasm_v1"

def sortedSetRv64Binding : RealizationBinding where
  realizationDigest   := "real_seats_sorted_set_rv64_v1"
  admissionRootDigest := "root_seats_sorted_set_rv64_v1"
  schemaDigest        := "schema_seats_64_v1"
  theoremId           := "thm_seats_sorted_set_rv64_v1"

def sortedSetWasmBinding : RealizationBinding where
  realizationDigest   := "real_seats_sorted_set_wasm_v1"
  admissionRootDigest := "root_seats_sorted_set_wasm_v1"
  schemaDigest        := "schema_seats_64_v1"
  theoremId           := "thm_seats_sorted_set_wasm_v1"

def memberBitsetRv64 : SeatsMember (BitVec 64) :=
  mkSeatsMember bitsetRv64Binding 0#64 (fun _ => True) bitsetStep maskToSorted sortedToMask
    (by decide) trivial rfl (fun _ _ _ => trivial) (fun m _ => pairwise_maskToSorted m)
    (fun _ _ => trivial) maskToSorted_sortedToMask (fun m inp _ => bitsetStep_sim m inp)

def memberBitsetWasm : SeatsMember (BitVec 64) :=
  mkSeatsMember bitsetWasmBinding 0#64 (fun _ => True) bitsetStep maskToSorted sortedToMask
    (by decide) trivial rfl (fun _ _ _ => trivial) (fun m _ => pairwise_maskToSorted m)
    (fun _ _ => trivial) maskToSorted_sortedToMask (fun m inp _ => bitsetStep_sim m inp)

def memberSortedSetRv64 : SeatsMember (List (Fin 64)) :=
  mkSeatsMember sortedSetRv64Binding [] (fun xs => xs.Pairwise (fun a b => a.val < b.val))
    seatsAbsStep id id (by decide) List.Pairwise.nil rfl
    (fun xs inp hp => seatsAbsStep_preserves_pairwise xs inp hp)
    (fun _ hp => hp) (fun _ hp => hp) (fun _ _ => rfl) (fun _ _ _ => ⟨rfl, rfl⟩)

def memberSortedSetWasm : SeatsMember (List (Fin 64)) :=
  mkSeatsMember sortedSetWasmBinding [] (fun xs => xs.Pairwise (fun a b => a.val < b.val))
    seatsAbsStep id id (by decide) List.Pairwise.nil rfl
    (fun xs inp hp => seatsAbsStep_preserves_pairwise xs inp hp)
    (fun _ hp => hp) (fun _ hp => hp) (fun _ _ => rfl) (fun _ _ _ => ⟨rfl, rfl⟩)

/-- Explicit 4 `ExportSound` + 4 `ImportSound` witnesses for the 4 seats implementations. -/
theorem bitsetRv64_exportSound :
    ExportSound memberBitsetRv64.member.realization seatsCutClass memberBitsetRv64.member.exportRel :=
  memberBitsetRv64.member.exportSound

theorem bitsetRv64_importSound :
    ImportSound seatsCutClass memberBitsetRv64.member.realization memberBitsetRv64.member.importRel :=
  memberBitsetRv64.member.importSound

theorem bitsetWasm_exportSound :
    ExportSound memberBitsetWasm.member.realization seatsCutClass memberBitsetWasm.member.exportRel :=
  memberBitsetWasm.member.exportSound

theorem bitsetWasm_importSound :
    ImportSound seatsCutClass memberBitsetWasm.member.realization memberBitsetWasm.member.importRel :=
  memberBitsetWasm.member.importSound

theorem sortedSetRv64_exportSound :
    ExportSound memberSortedSetRv64.member.realization seatsCutClass memberSortedSetRv64.member.exportRel :=
  memberSortedSetRv64.member.exportSound

theorem sortedSetRv64_importSound :
    ImportSound seatsCutClass memberSortedSetRv64.member.realization memberSortedSetRv64.member.importRel :=
  memberSortedSetRv64.member.importSound

theorem sortedSetWasm_exportSound :
    ExportSound memberSortedSetWasm.member.realization seatsCutClass memberSortedSetWasm.member.exportRel :=
  memberSortedSetWasm.member.exportSound

theorem sortedSetWasm_importSound :
    ImportSound seatsCutClass memberSortedSetWasm.member.realization memberSortedSetWasm.member.importRel :=
  memberSortedSetWasm.member.importSound

/-- ALL 12 ordered non-identity directed transfer theorems across the 4 seats realizations
    derived automatically from `seats_linear_transfer` with ZERO bespoke pairwise lemmas! -/
theorem seats_four_impls_all_12_directed_transfers :
    Replaceable seatsHistoryContract memberBitsetRv64.member.realization memberBitsetWasm.member.realization
      (factoredBoundary seatsCutClass seatsSwitchPolicy memberBitsetRv64.member.exportRel memberBitsetWasm.member.importRel memberBitsetRv64.member.realization.crash id) ∧
    Replaceable seatsHistoryContract memberBitsetRv64.member.realization memberSortedSetRv64.member.realization
      (factoredBoundary seatsCutClass seatsSwitchPolicy memberBitsetRv64.member.exportRel memberSortedSetRv64.member.importRel memberBitsetRv64.member.realization.crash id) ∧
    Replaceable seatsHistoryContract memberBitsetRv64.member.realization memberSortedSetWasm.member.realization
      (factoredBoundary seatsCutClass seatsSwitchPolicy memberBitsetRv64.member.exportRel memberSortedSetWasm.member.importRel memberBitsetRv64.member.realization.crash id) ∧
    Replaceable seatsHistoryContract memberBitsetWasm.member.realization memberBitsetRv64.member.realization
      (factoredBoundary seatsCutClass seatsSwitchPolicy memberBitsetWasm.member.exportRel memberBitsetRv64.member.importRel memberBitsetWasm.member.realization.crash id) ∧
    Replaceable seatsHistoryContract memberBitsetWasm.member.realization memberSortedSetRv64.member.realization
      (factoredBoundary seatsCutClass seatsSwitchPolicy memberBitsetWasm.member.exportRel memberSortedSetRv64.member.importRel memberBitsetWasm.member.realization.crash id) ∧
    Replaceable seatsHistoryContract memberBitsetWasm.member.realization memberSortedSetWasm.member.realization
      (factoredBoundary seatsCutClass seatsSwitchPolicy memberBitsetWasm.member.exportRel memberSortedSetWasm.member.importRel memberBitsetWasm.member.realization.crash id) ∧
    Replaceable seatsHistoryContract memberSortedSetRv64.member.realization memberBitsetRv64.member.realization
      (factoredBoundary seatsCutClass seatsSwitchPolicy memberSortedSetRv64.member.exportRel memberBitsetRv64.member.importRel memberSortedSetRv64.member.realization.crash id) ∧
    Replaceable seatsHistoryContract memberSortedSetRv64.member.realization memberBitsetWasm.member.realization
      (factoredBoundary seatsCutClass seatsSwitchPolicy memberSortedSetRv64.member.exportRel memberBitsetWasm.member.importRel memberSortedSetRv64.member.realization.crash id) ∧
    Replaceable seatsHistoryContract memberSortedSetRv64.member.realization memberSortedSetWasm.member.realization
      (factoredBoundary seatsCutClass seatsSwitchPolicy memberSortedSetRv64.member.exportRel memberSortedSetWasm.member.importRel memberSortedSetRv64.member.realization.crash id) ∧
    Replaceable seatsHistoryContract memberSortedSetWasm.member.realization memberBitsetRv64.member.realization
      (factoredBoundary seatsCutClass seatsSwitchPolicy memberSortedSetWasm.member.exportRel memberBitsetRv64.member.importRel memberSortedSetWasm.member.realization.crash id) ∧
    Replaceable seatsHistoryContract memberSortedSetWasm.member.realization memberBitsetWasm.member.realization
      (factoredBoundary seatsCutClass seatsSwitchPolicy memberSortedSetWasm.member.exportRel memberBitsetWasm.member.importRel memberSortedSetWasm.member.realization.crash id) ∧
    Replaceable seatsHistoryContract memberSortedSetWasm.member.realization memberSortedSetRv64.member.realization
      (factoredBoundary seatsCutClass seatsSwitchPolicy memberSortedSetWasm.member.exportRel memberSortedSetRv64.member.importRel memberSortedSetWasm.member.realization.crash id) :=
  ⟨seats_linear_transfer memberBitsetRv64 memberBitsetWasm,
   seats_linear_transfer memberBitsetRv64 memberSortedSetRv64,
   seats_linear_transfer memberBitsetRv64 memberSortedSetWasm,
   seats_linear_transfer memberBitsetWasm memberBitsetRv64,
   seats_linear_transfer memberBitsetWasm memberSortedSetRv64,
   seats_linear_transfer memberBitsetWasm memberSortedSetWasm,
   seats_linear_transfer memberSortedSetRv64 memberBitsetRv64,
   seats_linear_transfer memberSortedSetRv64 memberBitsetWasm,
   seats_linear_transfer memberSortedSetRv64 memberSortedSetWasm,
   seats_linear_transfer memberSortedSetWasm memberBitsetRv64,
   seats_linear_transfer memberSortedSetWasm memberBitsetWasm,
   seats_linear_transfer memberSortedSetWasm memberSortedSetRv64⟩

/-! ### 5th Seats Implementation (`SplitMaskWasm`: Two 32-Bit Half-Masks `(lo, hi)`)
    Supplies ONLY its own 1 `ExportSound` + 1 `ImportSound` witness with ZERO edits
    to the first 4 implementations, automatically deriving all 8 new directed transfers
    (20 ordered non-identity pairs total)! -/

def splitToMask (p : BitVec 32 × BitVec 32) : BitVec 64 :=
  BitVec.ofNat 64 (p.1.toNat + p.2.toNat * 2 ^ 32)

def maskToSplit (m : BitVec 64) : BitVec 32 × BitVec 32 :=
  (BitVec.ofNat 32 m.toNat, BitVec.ofNat 32 (m.toNat / 2 ^ 32))

theorem splitToMask_maskToSplit (m : BitVec 64) :
    splitToMask (maskToSplit m) = m := by
  unfold splitToMask maskToSplit
  apply BitVec.eq_of_toNat_eq
  have hm : m.toNat < 2 ^ 64 := m.isLt
  simp only [BitVec.toNat_ofNat]
  have h1 : m.toNat % 2 ^ 32 + (m.toNat / 2 ^ 32) % 2 ^ 32 * 2 ^ 32 = m.toNat := by omega
  omega

def splitMaskStep (p : BitVec 32 × BitVec 32) (inp : SeatInput) :
    (BitVec 32 × BitVec 32) × SeatObs :=
  let res := bitsetStep (splitToMask p) inp
  (maskToSplit res.1, res.2)

def splitMaskWasmBinding : RealizationBinding where
  realizationDigest   := "real_seats_split_mask_wasm_v1"
  admissionRootDigest := "root_seats_split_mask_wasm_v1"
  schemaDigest        := "schema_seats_64_v1"
  theoremId           := "thm_seats_split_mask_wasm_v1"

def memberSplitMaskWasm : SeatsMember (BitVec 32 × BitVec 32) :=
  mkSeatsMember splitMaskWasmBinding (0#32, 0#32) (fun _ => True) splitMaskStep
    (fun p => maskToSorted (splitToMask p))
    (fun xs => maskToSplit (sortedToMask xs))
    (by decide) trivial rfl (fun _ _ _ => trivial)
    (fun p _ => pairwise_maskToSorted (splitToMask p))
    (fun _ _ => trivial)
    (fun sym hp => by
      rw [splitToMask_maskToSplit, maskToSorted_sortedToMask sym hp])
    (fun p inp _ => by
      unfold splitMaskStep
      rw [splitToMask_maskToSplit]
      exact bitsetStep_sim (splitToMask p) inp)

theorem splitMaskWasm_exportSound :
    ExportSound memberSplitMaskWasm.member.realization seatsCutClass memberSplitMaskWasm.member.exportRel :=
  memberSplitMaskWasm.member.exportSound

theorem splitMaskWasm_importSound :
    ImportSound seatsCutClass memberSplitMaskWasm.member.realization memberSplitMaskWasm.member.importRel :=
  memberSplitMaskWasm.member.importSound

/-- ALL 8 new directed transfers for the 5th implementation (`SplitMaskWasm`) derived
    automatically from `seats_linear_transfer` with ZERO edits to the first 4 realizations! -/
theorem seats_fifth_impl_all_8_new_transfers :
    Replaceable seatsHistoryContract memberSplitMaskWasm.member.realization memberBitsetRv64.member.realization
      (factoredBoundary seatsCutClass seatsSwitchPolicy memberSplitMaskWasm.member.exportRel memberBitsetRv64.member.importRel memberSplitMaskWasm.member.realization.crash id) ∧
    Replaceable seatsHistoryContract memberSplitMaskWasm.member.realization memberBitsetWasm.member.realization
      (factoredBoundary seatsCutClass seatsSwitchPolicy memberSplitMaskWasm.member.exportRel memberBitsetWasm.member.importRel memberSplitMaskWasm.member.realization.crash id) ∧
    Replaceable seatsHistoryContract memberSplitMaskWasm.member.realization memberSortedSetRv64.member.realization
      (factoredBoundary seatsCutClass seatsSwitchPolicy memberSplitMaskWasm.member.exportRel memberSortedSetRv64.member.importRel memberSplitMaskWasm.member.realization.crash id) ∧
    Replaceable seatsHistoryContract memberSplitMaskWasm.member.realization memberSortedSetWasm.member.realization
      (factoredBoundary seatsCutClass seatsSwitchPolicy memberSplitMaskWasm.member.exportRel memberSortedSetWasm.member.importRel memberSplitMaskWasm.member.realization.crash id) ∧
    Replaceable seatsHistoryContract memberBitsetRv64.member.realization memberSplitMaskWasm.member.realization
      (factoredBoundary seatsCutClass seatsSwitchPolicy memberBitsetRv64.member.exportRel memberSplitMaskWasm.member.importRel memberBitsetRv64.member.realization.crash id) ∧
    Replaceable seatsHistoryContract memberBitsetWasm.member.realization memberSplitMaskWasm.member.realization
      (factoredBoundary seatsCutClass seatsSwitchPolicy memberBitsetWasm.member.exportRel memberSplitMaskWasm.member.importRel memberBitsetWasm.member.realization.crash id) ∧
    Replaceable seatsHistoryContract memberSortedSetRv64.member.realization memberSplitMaskWasm.member.realization
      (factoredBoundary seatsCutClass seatsSwitchPolicy memberSortedSetRv64.member.exportRel memberSplitMaskWasm.member.importRel memberSortedSetRv64.member.realization.crash id) ∧
    Replaceable seatsHistoryContract memberSortedSetWasm.member.realization memberSplitMaskWasm.member.realization
      (factoredBoundary seatsCutClass seatsSwitchPolicy memberSortedSetWasm.member.exportRel memberSplitMaskWasm.member.importRel memberSortedSetWasm.member.realization.crash id) :=
  ⟨seats_linear_transfer memberSplitMaskWasm memberBitsetRv64,
   seats_linear_transfer memberSplitMaskWasm memberBitsetWasm,
   seats_linear_transfer memberSplitMaskWasm memberSortedSetRv64,
   seats_linear_transfer memberSplitMaskWasm memberSortedSetWasm,
   seats_linear_transfer memberBitsetRv64 memberSplitMaskWasm,
   seats_linear_transfer memberBitsetWasm memberSplitMaskWasm,
   seats_linear_transfer memberSortedSetRv64 memberSplitMaskWasm,
   seats_linear_transfer memberSortedSetWasm memberSplitMaskWasm⟩

/-! ============================================================================
    4. Specialized Direct & Code-Only Bitset Transfer + Byte-Cost Comparison
    ============================================================================ -/

/-- Direct/code-only same-representation boundary between two `BitVec 64` seats realizations. -/
def bitsetDirectBoundary (A B : Realization (BitVec 64) Unit SeatInput SeatObs)
    (mode : TransferMode) :
    HandoffBoundary (BitVec 64) Unit (BitVec 64) Unit SeatInput SeatObs where
  cutClass            := .checkpoint
  transferMode        := mode
  eligible            := fun k => k.owner.fenced = true ∧ k.cutClass = .checkpoint ∧ k.schemaDigest ≠ ""
  transfer            := fun kA kB =>
    kB.publicSnapshot = kA.publicSnapshot ∧
    kB.obligations = kA.obligations ∧
    OwnerMonotone kA.owner kB.owner ∧
    kB.cutClass = .checkpoint ∧
    kB.schemaDigest = B.binding.schemaDigest
  preCommitCrash      := A.crash
  obsProject          := id
  obligationPreserved := fun kA kB => ObligationsPreserved kA.obligations kB.obligations
  ownerMonotone       := OwnerMonotone

theorem bitset_same_repr_transfer (mode : TransferMode)
    (mA mB : SeatsMember (BitVec 64))
    (hA : mA.member.realization = mkSeatsRealization mA.member.realization.binding 0#64 (fun _ => True) bitsetStep)
    (hB : mB.member.realization = mkSeatsRealization mB.member.realization.binding 0#64 (fun _ => True) bitsetStep)
    (hToA : mA.toSummary = maskToSorted)
    (hToB : mB.toSummary = maskToSorted)
    (hSup : (cutClassSupport .checkpoint mode).isSupported = true) :
    Replaceable seatsHistoryContract mA.member.realization mB.member.realization
      (bitsetDirectBoundary mA.member.realization mB.member.realization mode) := by
  let initChk : LiveCut (BitVec 64) Unit :=
    { publicSnapshot := 0#64
      privateHandle := { secretBlobDigest := none, privateState := () }
      obligations := emptyObligations
      owner := { ownerEpoch := 1, ownerSeq := 0, snapshotVersion := 0, fenced := true }
      cutClass := .checkpoint
      schemaDigest := mA.member.realization.binding.schemaDigest }
  refine
    { modeSupported := hSup
      schemaNonEmpty := ⟨mA.member.exportSound.schemaValid, mB.member.importSound.schemaValid⟩
      obligationPreservedSound := fun _ _ h => h
      ownerMonotoneSound := fun _ _ h => h
      preCommitCrashCovers := fun _ _ _ h => h
      obsProjectFaithful := fun _ => rfl
      probabilisticPolicyEnforced := fun h => by cases h
      noSecretBiasSound := fun h => by cases h
      nonVacuousCut := ?_
      transferSound := ?_
      transferPreserves := ?_
      continuationSound := ?_
      handoffCrashSound := ?_ }
  · refine ⟨[], initChk, ⟨initChk, ?_, RunFrom.nil _⟩, ⟨rfl, rfl, mA.member.exportSound.schemaValid⟩⟩
    rw [hA]
    exact ⟨rfl, trivial, rfl, Or.inr rfl, rfl⟩
  · intro _ kA _ ⟨hf, _, _⟩
    obtain ⟨own', hf', hMono⟩ := owner_bump_monotone kA.owner
    let kB : LiveCut (BitVec 64) Unit :=
      { publicSnapshot := kA.publicSnapshot
        privateHandle := { secretBlobDigest := none, privateState := () }
        obligations := kA.obligations
        owner := own'
        cutClass := .checkpoint
        schemaDigest := mB.member.realization.binding.schemaDigest }
    refine ⟨kB, ⟨rfl, rfl, hMono, rfl, rfl⟩, ?_,
      obligationsPreserved_refl kA.obligations, obligationsPreserved_refl kA.obligations,
      hMono, hMono⟩
    rw [hB]
    exact ⟨trivial, hf', Or.inr rfl, rfl⟩
  · intro _ kA kB _ _ ⟨_, hObl, hMono, _, _⟩
    have hOblP : ObligationsPreserved kA.obligations kB.obligations := by
      simpa [hObl] using obligationsPreserved_refl kA.obligations
    exact ⟨hOblP, hOblP, hMono, hMono⟩
  · intro h kA kB tr kB' hCov _ ⟨hSnap, _, hMono, hClsB, hSchB⟩ hRunB
    rw [show (bitsetDirectBoundary _ _ mode).obsProject = id from rfl, List.map_id]
    have hPre := mA.run_abs h kA hCov
    have hInvB : mB.member.realization.inv kB := by
      rw [hB]
      exact ⟨trivial, hMono.1, Or.inr hClsB, hSchB⟩
    have hPost := mB.run_from_abs kB tr kB' hInvB hRunB
    rw [hToA] at hPre
    rw [hToB, hSnap] at hPost
    exact ⟨maskToSorted kB'.publicSnapshot, seatsAbsRun_append hPre hPost⟩
  · intro h kA kRec obs tr kA' hCov _ hCrash hRunRec
    rw [show (bitsetDirectBoundary _ _ mode).obsProject = id from rfl, List.map_id]
    have hPre := mA.run_abs h kA hCov
    obtain ⟨hSumEq, hObsEq⟩ := mA.crash_pres kA kRec obs hCrash
    have hRecCov : CoveredHistory mA.member.realization (h ++ [.crash obs]) kRec := by
      obtain ⟨k0, hInit, hRun0⟩ := hCov
      exact ⟨k0, hInit, runFrom_append hRun0 (RunFrom.crash hCrash (RunFrom.nil _))⟩
    have hInvRec := mA.member.exportSound.invReachable _ _ hRecCov
    have hPost := mA.run_from_abs kRec tr kA' hInvRec hRunRec
    rw [hSumEq] at hPost
    subst hObsEq
    exact ⟨mA.toSummary kA'.publicSnapshot, seatsAbsRun_append hPre (SeatsAbsRun.crash hPost)⟩

/-- Specialized direct (`TransferMode.direct`) and code-only (`TransferMode.codeOnly`) transfers
    between `BitsetRv64` and `BitsetWasm`. -/
theorem bitset_direct_and_codeOnly_transfers :
    Replaceable seatsHistoryContract memberBitsetRv64.member.realization memberBitsetWasm.member.realization
      (bitsetDirectBoundary memberBitsetRv64.member.realization memberBitsetWasm.member.realization .direct) ∧
    Replaceable seatsHistoryContract memberBitsetWasm.member.realization memberBitsetRv64.member.realization
      (bitsetDirectBoundary memberBitsetWasm.member.realization memberBitsetRv64.member.realization .direct) ∧
    Replaceable seatsHistoryContract memberBitsetRv64.member.realization memberBitsetWasm.member.realization
      (bitsetDirectBoundary memberBitsetRv64.member.realization memberBitsetWasm.member.realization .codeOnly) :=
  ⟨bitset_same_repr_transfer .direct memberBitsetRv64 memberBitsetWasm rfl rfl rfl rfl rfl,
   bitset_same_repr_transfer .direct memberBitsetWasm memberBitsetRv64 rfl rfl rfl rfl rfl,
   bitset_same_repr_transfer .codeOnly memberBitsetRv64 memberBitsetWasm rfl rfl rfl rfl rfl⟩

/-- Exact wire-byte cost comparison: `codeOnly (0B) < directBitset (8B) ≤ canonicalSet (8 + 8*k B)`. -/
def codeOnlyTransferBytes : Nat := 0
def directBitsetTransferBytes : Nat := 8
def canonicalSetTransferBytes (taken : List (Fin 64)) : Nat := 8 + 8 * taken.length

theorem transfer_cost_comparison (taken : List (Fin 64)) :
    codeOnlyTransferBytes < directBitsetTransferBytes ∧
    directBitsetTransferBytes ≤ canonicalSetTransferBytes taken ∧
    (taken ≠ [] → directBitsetTransferBytes < canonicalSetTransferBytes taken) ∧
    (taken.length = 64 → canonicalSetTransferBytes taken = 520 ∧
      directBitsetTransferBytes * 65 = canonicalSetTransferBytes taken) := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · unfold directBitsetTransferBytes canonicalSetTransferBytes; omega
  · intro hne
    cases taken with
    | nil => exact absurd rfl hne
    | cons _ _ => unfold directBitsetTransferBytes canonicalSetTransferBytes; simp
  · intro hlen
    unfold directBitsetTransferBytes canonicalSetTransferBytes
    rw [hlen]; decide

/-! ============================================================================
    5. Effectful Ledger / Worker Transfer Preserving Funds, Pending Receipt IDs, & Dedup
    ============================================================================ -/

structure LedgerWorkerState where
  buyerBalance    : Nat
  merchantBalance : Nat
  committedCount  : Nat
  deriving DecidableEq, BEq, Repr

inductive LedgerInput where
  | pay (amount effectId dedupKey : Nat)
  | ackReceipt (effectId : Nat)
  deriving DecidableEq, BEq, Repr

inductive LedgerObs where
  | paid (effectId dedupKey : Nat)
  | duplicateAcked (dedupKey : Nat)
  | insufficientFunds
  | receiptAcked (effectId : Nat)
  | crashed
  deriving DecidableEq, BEq, Repr

def markReceiptAcked (effectId : Nat) (obls : List OutboxObligation) : List OutboxObligation :=
  obls.map (fun o => if o.effectId == effectId then { o with dispatched := true, acked := true } else o)

def ledgerStepCore (st : LedgerWorkerState) (obls : ObligationState) (inp : LedgerInput) :
    LedgerWorkerState × ObligationState × LedgerObs :=
  match inp with
  | .pay amt eid dkey =>
    if obls.dedupIds.contains dkey then
      (st, obls, .duplicateAcked dkey)
    else if amt ≤ st.buyerBalance then
      let st' : LedgerWorkerState :=
        { buyerBalance := st.buyerBalance - amt
          merchantBalance := st.merchantBalance + amt
          committedCount := st.committedCount + 1 }
      let obl' : ObligationState :=
        { obls with
          outboxCursor := obls.outboxCursor + 1
          outboxPending := obls.outboxPending ++
            [{ effectId := eid, dedupKey := dkey, dispatched := false, acked := false }]
          dedupIds := dkey :: obls.dedupIds }
      (st', obl', .paid eid dkey)
    else
      (st, obls, .insufficientFunds)
  | .ackReceipt eid =>
    (st, { obls with outboxPending := markReceiptAcked eid obls.outboxPending }, .receiptAcked eid)

def ledgerInitState : LedgerWorkerState :=
  { buyerBalance := 1000, merchantBalance := 3000, committedCount := 0 }

def ledgerInitObls : ObligationState :=
  { emptyObligations with declaredObligationKinds := ["pending_outbox", "dedup_cursor"] }

inductive LedgerAbsRun :
    LedgerWorkerState → ObligationState → List (TraceEvent LedgerInput LedgerObs) →
    LedgerWorkerState → ObligationState → Prop where
  | nil (s : LedgerWorkerState) (o : ObligationState) : LedgerAbsRun s o [] s o
  | step {s1 s2 : LedgerWorkerState} {o1 o2 : ObligationState} {inp : LedgerInput}
      {tr : List (TraceEvent LedgerInput LedgerObs)} :
      LedgerAbsRun (ledgerStepCore s1 o1 inp).1 (ledgerStepCore s1 o1 inp).2.1 tr s2 o2 →
      LedgerAbsRun s1 o1 (.step inp (ledgerStepCore s1 o1 inp).2.2 :: tr) s2 o2
  | crash {s1 s2 : LedgerWorkerState} {o1 o2 : ObligationState}
      {tr : List (TraceEvent LedgerInput LedgerObs)} :
      LedgerAbsRun s1 o1 tr s2 o2 →
      LedgerAbsRun s1 o1 (.crash .crashed :: tr) s2 o2

theorem ledgerAbsRun_append {s0 s1 s2 : LedgerWorkerState} {o0 o1 o2 : ObligationState}
    {h1 h2 : List (TraceEvent LedgerInput LedgerObs)}
    (r1 : LedgerAbsRun s0 o0 h1 s1 o1) (r2 : LedgerAbsRun s1 o1 h2 s2 o2) :
    LedgerAbsRun s0 o0 (h1 ++ h2) s2 o2 := by
  induction r1 with
  | nil => exact r2
  | step _ ih => exact LedgerAbsRun.step (ih r2)
  | crash _ ih => exact LedgerAbsRun.crash (ih r2)

theorem ledgerAbsRun_prefix {s0 s2 : LedgerWorkerState} {o0 o2 : ObligationState}
    {h1 h2 : List (TraceEvent LedgerInput LedgerObs)}
    (r : LedgerAbsRun s0 o0 (h1 ++ h2) s2 o2) : ∃ s1 o1, LedgerAbsRun s0 o0 h1 s1 o1 := by
  induction h1 generalizing s0 o0 with
  | nil => exact ⟨s0, o0, LedgerAbsRun.nil s0 o0⟩
  | cons e rest ih =>
    cases r with
    | step r' =>
      obtain ⟨s1, o1, hr1⟩ := ih r'
      exact ⟨s1, o1, LedgerAbsRun.step hr1⟩
    | crash r' =>
      obtain ⟨s1, o1, hr1⟩ := ih r'
      exact ⟨s1, o1, LedgerAbsRun.crash hr1⟩

def ledgerHistoryContract : HistoryContract LedgerInput LedgerObs where
  legalHistory := fun tr => ∃ sF oF, LedgerAbsRun ledgerInitState ledgerInitObls tr sF oF
  prefixClosed := fun _ _ ⟨_, _, hr⟩ => ledgerAbsRun_prefix hr

def mkLedgerWorkerRealization (binding : RealizationBinding) :
    Realization LedgerWorkerState Unit LedgerInput LedgerObs where
  binding := binding
  init := fun k =>
    k.publicSnapshot = ledgerInitState ∧ k.obligations = ledgerInitObls ∧
    k.owner.fenced = true ∧ k.cutClass = .outstandingEffect ∧
    k.schemaDigest = binding.schemaDigest
  step := fun k1 inp k2 obs =>
    let r := ledgerStepCore k1.publicSnapshot k1.obligations inp
    k1.publicSnapshot.buyerBalance + k1.publicSnapshot.merchantBalance = 4000 ∧
    k2 = { k1 with publicSnapshot := r.1, obligations := r.2.1 } ∧
    obs = r.2.2
  crash := fun k1 k2 obs =>
    k1.publicSnapshot.buyerBalance + k1.publicSnapshot.merchantBalance = 4000 ∧
    k2 = k1 ∧ obs = .crashed
  inv := fun k =>
    k.publicSnapshot.buyerBalance + k.publicSnapshot.merchantBalance = 4000 ∧
    k.owner.fenced = true ∧ k.cutClass = .outstandingEffect ∧
    k.schemaDigest = binding.schemaDigest

def ledgerWorkerRv64 : Realization LedgerWorkerState Unit LedgerInput LedgerObs :=
  mkLedgerWorkerRealization
    { realizationDigest := "real_ledger_worker_rv64_v1"
      admissionRootDigest := "root_ledger_worker_rv64_v1"
      schemaDigest := "schema_ledger_worker_v1"
      theoremId := "thm_ledger_worker_rv64_v1" }

def ledgerWorkerWasm : Realization LedgerWorkerState Unit LedgerInput LedgerObs :=
  mkLedgerWorkerRealization
    { realizationDigest := "real_ledger_worker_wasm_v1"
      admissionRootDigest := "root_ledger_worker_wasm_v1"
      schemaDigest := "schema_ledger_worker_v1"
      theoremId := "thm_ledger_worker_wasm_v1" }

def ledgerCutClass : LogicalCutClass LedgerWorkerState LedgerInput LedgerObs where
  classId         := "class_ledger_worker_outbox_v1"
  cutClass        := .outstandingEffect
  behavioralEpoch := 1
  summaryValid    := fun st _ => st.buyerBalance + st.merchantBalance = 4000
  logicalCont     := fun _ st obls tr => ∃ sF oF, LedgerAbsRun st obls tr sF oF

def ledgerSwitchPolicy : SwitchPolicy LedgerWorkerState LedgerInput LedgerObs where
  policyId            := "pol_ledger_worker_canonical_v1"
  transferMode        := .canonical
  publicSwitchGuard   := fun _ _ => true
  requireNoSecretBias := false
  requireCondDistLaw  := false
  maxDrainSteps       := 8

private theorem ledgerStepCore_conserves (st : LedgerWorkerState) (obls : ObligationState)
    (inp : LedgerInput) (hSum : st.buyerBalance + st.merchantBalance = 4000) :
    (ledgerStepCore st obls inp).1.buyerBalance + (ledgerStepCore st obls inp).1.merchantBalance = 4000 := by
  cases inp with
  | ackReceipt eid => exact hSum
  | pay amt eid dkey =>
    dsimp [ledgerStepCore]
    cases obls.dedupIds.contains dkey with
    | true => exact hSum
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hle : amt ≤ st.buyerBalance
      · simp only [hle, ↓reduceIte]; omega
      · simp [hle, hSum]

private theorem mkLedger_run_sim (b : RealizationBinding)
    {k0 k1 : LiveCut LedgerWorkerState Unit} {tr : List (TraceEvent LedgerInput LedgerObs)}
    (hInv0 : (mkLedgerWorkerRealization b).inv k0)
    (hr : RunFrom (mkLedgerWorkerRealization b) k0 tr k1) :
    (mkLedgerWorkerRealization b).inv k1 ∧
    LedgerAbsRun k0.publicSnapshot k0.obligations tr k1.publicSnapshot k1.obligations := by
  induction hr with
  | nil => exact ⟨hInv0, LedgerAbsRun.nil _ _⟩
  | @step kA _ kC inp _ _ hs _ ih =>
    rcases hs with ⟨hSum, rfl, rfl⟩
    have hInv1 : (mkLedgerWorkerRealization b).inv
        { kA with publicSnapshot := (ledgerStepCore kA.publicSnapshot kA.obligations inp).1,
                  obligations := (ledgerStepCore kA.publicSnapshot kA.obligations inp).2.1 } :=
      ⟨ledgerStepCore_conserves _ _ _ hSum, hInv0.2⟩
    obtain ⟨hInv2, hRun⟩ := ih hInv1
    exact ⟨hInv2, LedgerAbsRun.step hRun⟩
  | crash hc _ ih =>
    rcases hc with ⟨_, rfl, rfl⟩
    obtain ⟨hInv2, hRun⟩ := ih hInv0
    exact ⟨hInv2, LedgerAbsRun.crash hRun⟩

def mkLedgerMember (b : RealizationBinding) (hSch : b.schemaDigest ≠ "") :
    ClassMember ledgerCutClass ledgerSwitchPolicy LedgerWorkerState Unit where
  realization := mkLedgerWorkerRealization b
  exportRel := fun k sym => sym = k.publicSnapshot ∧ sym.buyerBalance + sym.merchantBalance = 4000
  importRel := fun sym obls owner kB =>
    kB = { publicSnapshot := sym
           privateHandle := { secretBlobDigest := none, privateState := () }
           obligations := obls
           owner := owner
           cutClass := .outstandingEffect
           schemaDigest := b.schemaDigest }
  exportSound :=
    { schemaValid := hSch
      invReachable := fun _ _ ⟨_, hInit, hRun⟩ =>
        (mkLedger_run_sim b ⟨by rw [hInit.1]; decide, hInit.2.2⟩ hRun).1
      exportTotal := fun _ kA _ hInv _ => ⟨kA.publicSnapshot, rfl, hInv.1⟩ }
  importSound :=
    { schemaValid := hSch
      importTotal := fun sym obls owner hValid hf =>
        ⟨{ publicSnapshot := sym
           privateHandle := { secretBlobDigest := none, privateState := () }
           obligations := obls
           owner := owner
           cutClass := .outstandingEffect
           schemaDigest := b.schemaDigest },
         rfl, ⟨hValid, hf, rfl, rfl⟩, rfl, ownerMonotone_refl owner hf⟩
      importPreservesCont := fun _ sym obls owner kB _ kB' hValid hf hIR hRun => by
        let k0 : LiveCut LedgerWorkerState Unit :=
          { publicSnapshot := sym
            privateHandle := { secretBlobDigest := none, privateState := () }
            obligations := obls
            owner := owner
            cutClass := .outstandingEffect
            schemaDigest := b.schemaDigest }
        have hkEq : kB = k0 := hIR
        rw [hkEq] at hRun
        have hInv0 : (mkLedgerWorkerRealization b).inv k0 := ⟨hValid, hf, rfl, rfl⟩
        exact ⟨kB'.publicSnapshot, kB'.obligations, (mkLedger_run_sim b hInv0 hRun).2⟩ }
  exportDomainValid := fun _ _ hER => hER.2
  inhabitedCovered :=
    ⟨[],
     { publicSnapshot := ledgerInitState
       privateHandle := { secretBlobDigest := none, privateState := () }
       obligations := ledgerInitObls
       owner := { ownerEpoch := 1, ownerSeq := 0, snapshotVersion := 0, fenced := true }
       cutClass := .outstandingEffect
       schemaDigest := b.schemaDigest },
     ⟨{ publicSnapshot := ledgerInitState
        privateHandle := { secretBlobDigest := none, privateState := () }
        obligations := ledgerInitObls
        owner := { ownerEpoch := 1, ownerSeq := 0, snapshotVersion := 0, fenced := true }
        cutClass := .outstandingEffect
        schemaDigest := b.schemaDigest },
      ⟨rfl, rfl, rfl, rfl, rfl⟩, RunFrom.nil _⟩,
     ⟨rfl, hSch, fun _ _ => rfl⟩⟩

theorem ledgerWorker_transfer (bA bB : RealizationBinding)
    (hSchA : bA.schemaDigest ≠ "") (hSchB : bB.schemaDigest ≠ "") :
    Replaceable ledgerHistoryContract
      (mkLedgerWorkerRealization bA) (mkLedgerWorkerRealization bB)
      (factoredBoundary ledgerCutClass ledgerSwitchPolicy
        (mkLedgerMember bA hSchA).exportRel (mkLedgerMember bB hSchB).importRel
        (mkLedgerWorkerRealization bA).crash id) := by
  apply linear_class_transfer ledgerHistoryContract ledgerCutClass ledgerSwitchPolicy
    (mkLedgerMember bA hSchA) (mkLedgerMember bB hSchB) rfl (fun h => by cases h)
    (mkLedgerWorkerRealization bA).crash id
  exact
    { preCommitCrashCovers := fun _ _ _ h => h
      obsProjectFaithful := fun _ => rfl
      continuationLegal := fun h kA sym tr ⟨k0, hInit, hRunA⟩ hER _ ⟨sF, oF, hCont⟩ => by
        rw [List.map_id]
        have hPre := (mkLedger_run_sim bA ⟨by rw [hInit.1]; decide, hInit.2.2⟩ hRunA).2
        rw [hInit.1, hInit.2.1] at hPre
        rw [hER.1] at hCont
        exact ⟨sF, oF, ledgerAbsRun_append hPre hCont⟩
      preCommitCrashLegal := fun h kA kRec obs tr kA' ⟨k0, hInit, hRunA⟩ _ hCrash hRunRec => by
        rw [List.map_id]
        have hFull := runFrom_append hRunA (RunFrom.crash hCrash hRunRec)
        have hRun := (mkLedger_run_sim bA ⟨by rw [hInit.1]; decide, hInit.2.2⟩ hFull).2
        rw [hInit.1, hInit.2.1] at hRun
        exact ⟨kA'.publicSnapshot, kA'.obligations, hRun⟩
      publicSwitchInvariance := fun _ _ _ _ _ _ _ => rfl }

/-- Bidirectional effectful ledger/worker transfer (`RV64 ↔ Wasm`) + concrete witness that
    pending outbox receipt ID (`effectId=701`, `dedupKey=9001`), buyer/merchant funds (`750/3250`),
    and post-handoff duplicate suppression are preserved identically. -/
theorem ledgerWorker_bidir_and_receipt_dedup_preserved :
    Replaceable ledgerHistoryContract ledgerWorkerRv64 ledgerWorkerWasm
      (factoredBoundary ledgerCutClass ledgerSwitchPolicy
        (mkLedgerMember ledgerWorkerRv64.binding (by decide)).exportRel
        (mkLedgerMember ledgerWorkerWasm.binding (by decide)).importRel
        ledgerWorkerRv64.crash id) ∧
    Replaceable ledgerHistoryContract ledgerWorkerWasm ledgerWorkerRv64
      (factoredBoundary ledgerCutClass ledgerSwitchPolicy
        (mkLedgerMember ledgerWorkerWasm.binding (by decide)).exportRel
        (mkLedgerMember ledgerWorkerRv64.binding (by decide)).importRel
        ledgerWorkerWasm.crash id) ∧
    (let p1 := ledgerStepCore ledgerInitState ledgerInitObls (.pay 250 701 9001)
     let dup := ledgerStepCore p1.1 p1.2.1 (.pay 250 702 9001)
     p1.1 = { buyerBalance := 750, merchantBalance := 3250, committedCount := 1 } ∧
     p1.2.1.outboxPending = [{ effectId := 701, dedupKey := 9001, dispatched := false, acked := false }] ∧
     dup.1 = p1.1 ∧ dup.2.1 = p1.2.1 ∧ dup.2.2 = .duplicateAcked 9001) :=
  ⟨ledgerWorker_transfer ledgerWorkerRv64.binding ledgerWorkerWasm.binding (by decide) (by decide),
   ledgerWorker_transfer ledgerWorkerWasm.binding ledgerWorkerRv64.binding (by decide) (by decide),
   ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

/-! ============================================================================
    6. Versioned Schema Migration (`v1 ↔ v2` Reversible) & Labeled One-Way Migration
       with Proved Rollback Refusal (`¬ ReverseTransferEligible`)
    ============================================================================ -/

/-- Explicit versioned schema migration descriptor between state invariants `inv1` and `inv2`. -/
structure SchemaMigration (S1 S2 : Type) where
  fromSchema : String
  toSchema   : String
  inv1       : S1 → Prop
  inv2       : S2 → Prop
  forward    : S1 → S2
  oneWay     : Bool
  reverse    : Option (S2 → S1)

/-- Rollback eligibility requires `oneWay = false` AND a verified two-sided inverse on valid states. -/
def ReverseTransferEligible {S1 S2 : Type} (m : SchemaMigration S1 S2) : Prop :=
  m.oneWay = false ∧
  ∃ rev, m.reverse = some rev ∧
    (∀ x, m.inv1 x → m.inv2 (m.forward x) ∧ rev (m.forward x) = x) ∧
    (∀ y, m.inv2 y → m.inv1 (rev y) ∧ m.forward (rev y) = y)

/-- Reversible bijective schema migration `v1 → v2`: adds a verified cached occupancy count
    `cachedCount = (maskToSorted mask).length` alongside `BitVec 64`. -/
def seatsSchemaV1ToV2 : SchemaMigration (BitVec 64) (BitVec 64 × Nat) where
  fromSchema := "schema_seats_64_v1"
  toSchema   := "schema_seats_64_v2_counted"
  inv1       := fun _ => True
  inv2       := fun s => s.2 = (maskToSorted s.1).length
  forward    := fun m => (m, (maskToSorted m).length)
  oneWay     := false
  reverse    := some Prod.fst

theorem seatsSchemaV1ToV2_reversible : ReverseTransferEligible seatsSchemaV1ToV2 := by
  refine ⟨rfl, Prod.fst, rfl, fun _ _ => ⟨rfl, rfl⟩, fun ⟨m, c⟩ hInv => ⟨trivial, ?_⟩⟩
  dsimp [seatsSchemaV1ToV2] at hInv ⊢
  exact Prod.ext rfl hInv.symm

/-- V2 counted-bitset seats member joining `seatsCutClass` for bidirectional `v1 ↔ v2` transfer! -/
def memberSeatsV2Counted : SeatsMember (BitVec 64 × Nat) :=
  mkSeatsMember
    { realizationDigest := "real_seats_v2_counted_v1"
      admissionRootDigest := "root_seats_v2_counted_v1"
      schemaDigest := "schema_seats_64_v2_counted"
      theoremId := "thm_seats_v2_counted_v1" }
    (0#64, 0) (fun s => s.2 = (maskToSorted s.1).length)
    (fun s inp => let r := bitsetStep s.1 inp; ((r.1, (maskToSorted r.1).length), r.2))
    (fun s => maskToSorted s.1)
    (fun xs => let m := sortedToMask xs; (m, (maskToSorted m).length))
    (by decide) rfl rfl (fun _ _ _ => rfl)
    (fun s _ => pairwise_maskToSorted s.1)
    (fun _ _ => rfl)
    (fun sym hp => maskToSorted_sortedToMask sym hp)
    (fun s inp _ => bitsetStep_sim s.1 inp)

theorem seats_schema_v1_v2_bidirectional_replaceable :
    ReverseTransferEligible seatsSchemaV1ToV2 ∧
    Replaceable seatsHistoryContract memberBitsetRv64.member.realization memberSeatsV2Counted.member.realization
      (factoredBoundary seatsCutClass seatsSwitchPolicy memberBitsetRv64.member.exportRel memberSeatsV2Counted.member.importRel memberBitsetRv64.member.realization.crash id) ∧
    Replaceable seatsHistoryContract memberSeatsV2Counted.member.realization memberBitsetRv64.member.realization
      (factoredBoundary seatsCutClass seatsSwitchPolicy memberSeatsV2Counted.member.exportRel memberBitsetRv64.member.importRel memberSeatsV2Counted.member.realization.crash id) :=
  ⟨seatsSchemaV1ToV2_reversible,
   seats_linear_transfer memberBitsetRv64 memberSeatsV2Counted,
   seats_linear_transfer memberSeatsV2Counted memberBitsetRv64⟩

/-- Labeled ONE-WAY irreversible schema migration (`v1_detailed → v2_aggregate_count`):
    projects a 64-seat bitmask to its cardinality `(maskToSorted m).length`, discarding
    which specific seats are occupied. -/
def seatsOneWayMigration : SchemaMigration (BitVec 64) Nat where
  fromSchema := "schema_seats_64_v1"
  toSchema   := "schema_seats_v2_aggregate_oneway"
  inv1       := fun _ => True
  inv2       := fun c => c ≤ 64
  forward    := fun m => (maskToSorted m).length
  oneWay     := true
  reverse    := none

/-- Proved rollback refusal on the labeled one-way migration: BOTH fails `ReverseTransferEligible`
    AND is mathematically non-invertible (distinct subsets `{0}` and `{1}` collide at count `1`). -/
theorem seatsOneWay_rollback_refused :
    ¬ ReverseTransferEligible seatsOneWayMigration ∧
    ((1#64 : BitVec 64) ≠ 2#64 ∧
      seatsOneWayMigration.forward 1#64 = 1 ∧
      seatsOneWayMigration.forward 2#64 = 1) ∧
    ¬ (∃ rev : Nat → BitVec 64, ∀ m : BitVec 64, rev (seatsOneWayMigration.forward m) = m) := by
  refine ⟨(fun h => by cases h.1), ⟨by decide, rfl, rfl⟩, ?_⟩
  rintro ⟨rev, hinv⟩
  have h1 : rev 1 = 1#64 := hinv 1#64
  have h2 : rev 1 = 2#64 := hinv 2#64
  have hEq : (1#64 : BitVec 64) = 2#64 := h1.symm.trans h2
  cases hEq

/-! ============================================================================
    7. Mandatory Fail-Closed Negative Rejections
    ============================================================================ -/

/-- Negative 1: Out-of-domain import — capacity-32 destination (`cap = 32`, seats `< 32`)
    cannot import a 64-seat cut containing seat `32` (reachable after 33 reserves). -/
def narrow32CutClass : LogicalCutClass (List (Fin 64)) SeatInput SeatObs :=
  { seatsCutClass with
    classId := "class_seats_32_narrow_v1"
    summaryValid := fun sym _ =>
      sym.Pairwise (fun a b => a.val < b.val) ∧ ∀ s, s ∈ sym → s.val < 32 }

def narrow32Step (m : BitVec 32) (inp : SeatInput) : BitVec 32 × SeatObs :=
  match inp with
  | .reserve =>
    match leastFree (fun k => if k < 32 then m.getLsbD k else true) with
    | some k => (m ||| (1#32 <<< k.val), .reserved k)
    | none   => (m, .rejectFull)
  | .release s =>
    if s.val < 32 && m.getLsbD s.val then (m &&& (~~~(1#32 <<< s.val)), .released s)
    else (m, .rejectNotTaken)

def narrow32Realization : Realization (BitVec 32) Unit SeatInput SeatObs :=
  mkSeatsRealization
    { realizationDigest := "real_seats_narrow32_v1"
      admissionRootDigest := "root_seats_narrow32_v1"
      schemaDigest := "schema_seats_32_v1"
      theoremId := "thm_seats_narrow32_v1" }
    0#32 (fun _ => True) narrow32Step

/-- Helper: reach a bitset cut with seats `0..n-1` reserved by `n` consecutive `reserve` calls. -/
private def reservePrefixTrace : Nat → List (TraceEvent SeatInput SeatObs)
  | 0 => []
  | n + 1 =>
    if h : n < 64 then
      reservePrefixTrace n ++ [.step .reserve (.reserved ⟨n, h⟩)]
    else []

private def prefixMask (n : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (2 ^ n - 1)

private theorem prefixMask_getLsbD (m j : Nat) (_hm : m ≤ 64) (hj : j < 64) :
    (prefixMask m).getLsbD j = decide (j < m) := by
  unfold prefixMask
  rw [BitVec.getLsbD_ofNat]
  simp only [hj, decide_true, Bool.true_and, Nat.testBit, Nat.shiftRight_eq_div_pow]
  by_cases hjm : j < m
  · have hpos : 2 ^ j > 0 := Nat.pow_pos (by decide)
    have hposM : 2 ^ m > 0 := Nat.pow_pos (by decide)
    have hle : 2 ^ j ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
    have hmul : 2 ^ m = 2 ^ j * 2 ^ (m - j) := by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
    have hdiv : (2 ^ m - 1) / 2 ^ j = 2 ^ (m - j) - 1 := by
      have h1 : 2 ^ j * (2 ^ (m - j) - 1) + (2 ^ j - 1) = 2 ^ m - 1 := by
        rw [Nat.mul_sub_left_distrib, Nat.mul_one, ← hmul]; omega
      rw [← h1, Nat.mul_add_div hpos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
    have hodd : (2 ^ (m - j) - 1) % 2 = 1 := by
      cases hd : m - j with
      | zero => omega
      | succ t =>
        have hpow2 : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [Nat.pow_succ, Nat.mul_comm]
        have hpt : 1 ≤ 2 ^ t := Nat.pow_pos (by decide)
        omega
    rw [hdiv, Nat.and_comm, Nat.and_one_is_mod, hodd]
    simp [hjm]
  · have hposM : 2 ^ m > 0 := Nat.pow_pos (by decide)
    have hle : 2 ^ m ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
    have hdiv : (2 ^ m - 1) / 2 ^ j = 0 := Nat.div_eq_of_lt (by omega)
    rw [hdiv]
    simp [hjm]

private theorem prefixMask_step (n : Nat) (hn : n < 64) :
    bitsetStep (prefixMask n) .reserve = (prefixMask (n + 1), .reserved ⟨n, hn⟩) := by
  have hL : leastFree (fun k => (prefixMask n).getLsbD k) = some ⟨n, hn⟩ := by
    have hEq : leastFree (fun k => (prefixMask n).getLsbD k) =
        leastFree (fun k => decide (k < n)) :=
      leastFree_congr (fun k hk => prefixMask_getLsbD n k (by omega) hk)
    rw [hEq]
    have haux : ∀ start rem, start + rem = 64 → start ≤ n →
        leastFreeAux (fun k => decide (k < n)) start rem = some ⟨n, hn⟩ := by
      intro start rem
      induction rem generalizing start with
      | zero => intro hc hs; omega
      | succ r ih =>
        intro hc hs
        unfold leastFreeAux
        have hlt : start < 64 := by omega
        simp only [hlt, ↓reduceDIte]
        by_cases hsn : start < n
        · simp only [hsn, decide_true, Bool.true_eq_false, ↓reduceIte]
          exact ih (start + 1) (by omega) (by omega)
        · have heq : start = n := by omega
          subst heq
          simp
    exact haux 0 64 (by decide) (Nat.zero_le n)
  dsimp [bitsetStep]
  rw [hL]
  refine Prod.ext ?_ rfl
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hset := getLsbD_setBit64 (prefixMask n) ⟨n, hn⟩ ⟨j, hj⟩
  rw [hset, prefixMask_getLsbD n j (by omega) hj, prefixMask_getLsbD (n + 1) j (by omega) hj]
  by_cases hjn : (⟨j, hj⟩ : Fin 64) = ⟨n, hn⟩
  · have : j = n := congrArg Fin.val hjn
    subst this; simp
  · have : j ≠ n := fun h => hjn (Fin.ext h)
    simp only [hjn, ↓reduceIte]
    by_cases hlt : j < n <;> simp [hlt, show (j < n + 1) ↔ j < n by omega]

private def mkBitsetRv64Cut (m : BitVec 64) (cls : CutClass) : LiveCut (BitVec 64) Unit where
  publicSnapshot := m
  privateHandle  := { secretBlobDigest := none, privateState := () }
  obligations    := emptyObligations
  owner          := { ownerEpoch := 1, ownerSeq := 0, snapshotVersion := 0, fenced := true }
  cutClass       := cls
  schemaDigest   := bitsetRv64Binding.schemaDigest

private theorem bitsetRv64_reaches_prefixMask (n : Nat) (hn : n ≤ 64) (cls : CutClass)
    (hcls : cls = .reprChanging ∨ cls = .checkpoint) :
    CoveredHistory memberBitsetRv64.member.realization (reservePrefixTrace n) (mkBitsetRv64Cut (prefixMask n) cls) := by
  induction n with
  | zero =>
    exact ⟨mkBitsetRv64Cut 0#64 cls, ⟨rfl, trivial, rfl, hcls, rfl⟩, RunFrom.nil _⟩
  | succ k ih =>
    have hk : k < 64 := by omega
    obtain ⟨k0, hInit, hRun⟩ := ih (by omega)
    refine ⟨k0, hInit, ?_⟩
    simp only [reservePrefixTrace, hk, ↓reduceDIte]
    apply runFrom_append hRun
    have hstep : memberBitsetRv64.member.realization.step
        (mkBitsetRv64Cut (prefixMask k) cls) .reserve
        (mkBitsetRv64Cut (prefixMask (k + 1)) cls) (.reserved ⟨k, hk⟩) := by
      dsimp only [memberBitsetRv64, mkSeatsMember, mkSeatsRealization]
      refine ⟨trivial, ?_, ?_⟩
      · dsimp only [mkBitsetRv64Cut]
        rw [prefixMask_step k hk]
      · dsimp only [mkBitsetRv64Cut]
        rw [prefixMask_step k hk]
    exact RunFrom.step hstep (RunFrom.nil _)

private theorem seatsAbsRun_split_last {xs0 xsA xsF : List (Fin 64)}
    {h1 : List (TraceEvent SeatInput SeatObs)} {e : TraceEvent SeatInput SeatObs}
    (r1 : SeatsAbsRun xs0 h1 xsA) (r2 : SeatsAbsRun xs0 (h1 ++ [e]) xsF) :
    SeatsAbsRun xsA [e] xsF := by
  induction r1 with
  | nil => exact r2
  | step _ ih => cases r2 with | step r2' => exact ih r2'
  | crash _ ih => cases r2 with | crash r2' => exact ih r2'

private theorem seatsAbsRun_single_step_obs {xs1 xs2 : List (Fin 64)} {inp : SeatInput} {obs : SeatObs}
    (h : SeatsAbsRun xs1 [.step inp obs] xs2) : obs = (seatsAbsStep xs1 inp).2 := by
  cases h with
  | step => rfl

/-- Negative Rejection 1: Out-of-domain import into a capacity-32 destination fails BOTH
    cut-class `Compatible` (domain containment violated at seat `32`) AND direct `Replaceable`
    at the reachable 33-seat cut! -/
theorem neg_out_of_domain_import_rejected
    (importRel32 : List (Fin 64) → ObligationState → OwnerBinding → LiveCut (BitVec 32) Unit → Prop) :
    (¬ Compatible memberBitsetRv64.member.realization narrow32CutClass narrow32Realization
      seatsSwitchPolicy memberBitsetRv64.member.exportRel importRel32) ∧
    (∀ b : HandoffBoundary (BitVec 64) Unit (BitVec 32) Unit SeatInput SeatObs,
      b.eligible (mkBitsetRv64Cut (prefixMask 33) .reprChanging) →
      ¬ Replaceable seatsHistoryContract memberBitsetRv64.member.realization narrow32Realization b) := by
  constructor
  · intro hComp
    let k33 := mkBitsetRv64Cut (prefixMask 33) .reprChanging
    have hER : memberBitsetRv64.member.exportRel k33 (maskToSorted (prefixMask 33)) :=
      ⟨rfl, pairwise_maskToSorted _⟩
    have hVal := hComp.exportInImportDomain k33 (maskToSorted (prefixMask 33)) hER
    have hIn : (⟨32, by decide⟩ : Fin 64) ∈ maskToSorted (prefixMask 33) := by
      rw [mem_maskToSorted]; decide
    have hLt := hVal.2 ⟨32, by decide⟩ hIn
    dsimp only at hLt
    omega
  · intro b hElig hRep
    let k33 := mkBitsetRv64Cut (prefixMask 33) .reprChanging
    have hCov : CoveredHistory memberBitsetRv64.member.realization (reservePrefixTrace 33) k33 :=
      bitsetRv64_reaches_prefixMask 33 (by decide) .reprChanging (Or.inl rfl)
    obtain ⟨kB, hTrans, _, _, _, _, _⟩ := hRep.transferSound _ k33 hCov hElig
    have hStepB : narrow32Realization.step kB (.release ⟨32, by decide⟩) kB .rejectNotTaken := by
      refine ⟨trivial, ?_, ?_⟩ <;> simp [narrow32Step]
    have hLeg := hRep.continuationSound _ k33 kB [.step (.release ⟨32, by decide⟩) .rejectNotTaken] kB
      hCov hElig hTrans (RunFrom.step hStepB (RunFrom.nil _))
    have hProj := hRep.obsProjectFaithful (.step (.release ⟨32, by decide⟩) .rejectNotTaken)
    simp only [List.map, hProj] at hLeg
    obtain ⟨xsFin, hRun⟩ := hLeg
    have hPre := memberBitsetRv64.run_abs _ k33 hCov
    have hStepAbs := seatsAbsRun_split_last hPre hRun
    have hObsEq := seatsAbsRun_single_step_obs hStepAbs
    dsimp only [memberBitsetRv64, mkSeatsMember, k33, mkBitsetRv64Cut] at hObsEq
    have hNe : (SeatObs.rejectNotTaken : SeatObs) ≠
        (seatsAbsStep (maskToSorted (prefixMask 33)) (.release ⟨32, by decide⟩)).2 := by
      decide
    exact hNe hObsEq

/-- Negative 2: Equal raw bytes with different live invariants (`CodeOnly` rejected)!
    `bitsetFreeInvRealization` uses the EXACT SAME `BitVec 64` 8-byte layout and schema label,
    but interprets bit `1` as FREE instead of TAKEN. At raw bytes `3#64` (reachable after 2
    reserves on `BitsetRv64`), `BitsetRv64` must next reserve seat `2`, whereas
    `bitsetFreeInvRealization` reserves seat `0`! -/
def bitsetFreeInvStep (freeMask : BitVec 64) (inp : SeatInput) : BitVec 64 × SeatObs :=
  match inp with
  | .reserve =>
    match leastFree (fun k => !(freeMask.getLsbD k)) with
    | some k => (clearBit64 freeMask k, .reserved k)
    | none   => (freeMask, .rejectFull)
  | .release s =>
    if !(freeMask.getLsbD s.val) then (setBit64 freeMask s, .released s)
    else (freeMask, .rejectNotTaken)

def bitsetFreeInvRealization : Realization (BitVec 64) Unit SeatInput SeatObs :=
  mkSeatsRealization
    { realizationDigest := "real_seats_free_mask_inverted_v1"
      admissionRootDigest := "root_seats_free_mask_inverted_v1"
      schemaDigest := "schema_seats_64_v1"
      theoremId := "thm_seats_free_mask_inverted_v1" }
    (~~~0#64) (fun _ => True) bitsetFreeInvStep

theorem neg_equal_bytes_different_invariants_codeOnly_rejected :
    (mkBitsetRv64Cut (prefixMask 2) .checkpoint).publicSnapshot = 3#64 ∧
    (bitsetStep 3#64 .reserve).2 = .reserved ⟨2, by decide⟩ ∧
    (bitsetFreeInvStep 3#64 .reserve).2 = .reserved ⟨0, by decide⟩ ∧
    ¬ Replaceable seatsHistoryContract memberBitsetRv64.member.realization bitsetFreeInvRealization
      (bitsetDirectBoundary memberBitsetRv64.member.realization bitsetFreeInvRealization .codeOnly) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro hRep
  let k2 := mkBitsetRv64Cut (prefixMask 2) .checkpoint
  have hCov : CoveredHistory memberBitsetRv64.member.realization (reservePrefixTrace 2) k2 :=
    bitsetRv64_reaches_prefixMask 2 (by decide) .checkpoint (Or.inr rfl)
  have hElig : (bitsetDirectBoundary memberBitsetRv64.member.realization bitsetFreeInvRealization .codeOnly).eligible k2 :=
    ⟨rfl, rfl, by decide⟩
  obtain ⟨kB, hTrans, _, _, _, _, _⟩ := hRep.transferSound _ k2 hCov hElig
  have hSnap : kB.publicSnapshot = 3#64 := hTrans.1
  have hStepB : bitsetFreeInvRealization.step kB .reserve
      { kB with publicSnapshot := (bitsetFreeInvStep 3#64 .reserve).1 }
      (.reserved ⟨0, by decide⟩) := by
    refine ⟨trivial, ?_, ?_⟩ <;> simp [hSnap, bitsetFreeInvStep, leastFree, leastFreeAux]
  have hLeg := hRep.continuationSound _ k2 kB [.step .reserve (.reserved ⟨0, by decide⟩)] _
    hCov hElig hTrans (RunFrom.step hStepB (RunFrom.nil _))
  rw [show (bitsetDirectBoundary _ _ .codeOnly).obsProject = id from rfl, List.map_id] at hLeg
  obtain ⟨xsFin, hRun⟩ := hLeg
  have hPre := memberBitsetRv64.run_abs _ k2 hCov
  have hAfter := seatsAbsRun_split_last hPre hRun
  have hObsEq := seatsAbsRun_single_step_obs hAfter
  dsimp only [memberBitsetRv64, mkSeatsMember, k2, mkBitsetRv64Cut] at hObsEq
  have hNe : (.reserved ⟨0, by decide⟩ : SeatObs) ≠ (seatsAbsStep (maskToSorted (prefixMask 2)) .reserve).2 := by
    decide
  exact hNe hObsEq

/-- Negative 3: Incompatible schema & forbidden reverse one-way schema both refused fail-closed
    by AU-H1's `decideCutEligibility`. -/
def seatsCutPolicy : CutPolicyBounds where
  knownSchemas           := ["schema_seats_64_v1", "schema_seats_64_v2_counted"]
  requiredObligations    := []
  minOwnerEpoch          := 1
  allowPendingDrain      := false
  maxDrainSteps          := 0
  minRemainingLeaseTicks := 1

theorem neg_incompatible_and_oneway_reverse_schema_refused :
    decideCutEligibility
      { (mkBitsetRv64Cut 0#64 .reprChanging).publicView with schemaDigest := "schema_ledger_worker_v1" }
      .canonical seatsCutPolicy = .refused .unknownOrEmptySchema ∧
    decideCutEligibility
      { (mkBitsetRv64Cut 0#64 .reprChanging).publicView with schemaDigest := seatsOneWayMigration.toSchema }
      .canonical seatsCutPolicy = .refused .unknownOrEmptySchema :=
  ⟨rfl, rfl⟩

end WrelaTargets.Domains.Handoff.Transfer
