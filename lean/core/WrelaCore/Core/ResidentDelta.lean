/-
  WrelaCore.Core.ResidentDelta: Domain-independent resident state,
  validated delta/sequence log, compaction, crash recovery, bounded delta size, and
  secret-isolation refinement calculus.

  Provides the formal foundations for representation, interchange, and persistence:
  1. Three-layer state separation:
     - `LogicalCheckpoint` & `LogicalCodec` (canonical target-independent interchange)
     - `ResidentImpl` & `PrivateResumeArtifact` (private implementation-specific state
       strictly bound to `(implDigest, schemaVersion)`, rejecting cross-implementation resume)
     - `DeltaRecord` (bounded, versioned, sequence-numbered, epoch-tagged durable delta)
  2. Validated log replay (`validateDelta`, `replayDeltasAux`, `replayDeltas`):
     - Strict contiguous `seq` progression (`baseSeq + 1, baseSeq + 2, ...`)
     - Exact `schemaVersion`, `implDigest`, `epoch`, byte ceiling, and checksum validation
     - Clean discard of a single truncated final trailing record on crash cut, while
       failing closed on mid-log truncation, mid-log/trailing checksum corruption,
       reordered sequences, gaps, duplicates, stale epochs, and wrong `implDigest`
  3. Abstraction & commutation (`ResidentDeltaRefines`):
     - Init law (`resInv initRes ∧ abs initRes = initLog`)
     - Delta commutation (`delta_commutes_with_abs`, `replay_commutes_with_abs`)
     - Checkpoint round-trip (`checkpoint_roundtrip_abs`) and two-way cross-target /
       cross-implementation checkpoint migration (`cross_impl_checkpoint_migration`,
       `cross_impl_two_way_migration`)
     - Compaction commutation (`compaction_preserves_abs`, `compaction_then_post_deltas_commutes`)
       and interrupted compaction safety (`CompactionCut`, `interrupted_compaction_safe`)
  4. Bounded per-update delta size & no-full-scan law (`DeltaSizeBounded`, `MapDeltaOp`,
     `encodeMapDeltaBytes`, `decodeMapDeltaBytes`), connecting directly to
     `WrelaCore.Core.BoundedValues.BoundedMap` across arbitrary capacities (256, 4096, 65536)
  5. Secret isolation during compaction & transfer (`PartitionedState`,
     `PartitionedResidentOps`, `ResidentSecretSafe`)
  6. Direct bridge (`residentDelta_to_crashRecoveryRefines`) lifting `ResidentDeltaRefines`
     into `WrelaCore.Core.Refinement.CrashRecoveryRefines`.

  Soundness discipline:
  - Pure `WrelaCore` Tier 0A module: zero imports from `WrelaTargets` or `WrelaCI`.
  - Standard axioms only (`{propext, Quot.sound, Classical.choice}`).
-/
import WrelaCore.Core.RelationalContract
import WrelaCore.Core.Refinement
import WrelaCore.Core.BoundedValues

namespace WrelaCore.Core.ResidentDelta

open WrelaCore.Semantics
open WrelaCore.Core.RelationalContract
open WrelaCore.Core.Refinement
open WrelaCore.Core.BoundedValues

/-! ============================================================================
    1. Three-Layer State Separation: Logical Interchange, Private Resident, Delta
    ============================================================================ -/

/-- Canonical, target-independent, versioned checkpoint interchange record. -/
structure LogicalCheckpoint (Eff : Type) where
  schemaVersion : Nat
  epoch         : Nat
  seq           : Nat
  payload       : List UInt8
  outbox        : List Eff
  checksumOk    : Bool := true
  deriving DecidableEq, BEq, Repr

/-- Canonical bounded byte codec for a logical state type `LogState`.
    Independently decodable across arbitrary targets and implementations. -/
structure LogicalCodec (LogState : Type) where
  schemaVersion : Nat
  maxBytes      : Nat
  encode        : LogState → List UInt8
  decode        : List UInt8 → Option LogState
  sizeBound     : ∀ s, (encode s).length ≤ maxBytes
  roundTrip     : ∀ s, decode (encode s) = some s

/-- Abstract target-independent logical state machine equipped with a canonical
    interchange codec. -/
structure LogicalMachine (LogState LogOp Eff : Type) where
  initLog          : LogState
  logInv           : LogState → Prop
  applyLogicalStep : LogState → LogOp → LogState
  stepEffects      : LogState → LogOp → List Eff
  codec            : LogicalCodec LogState
  init_inv         : logInv initLog
  step_inv         : ∀ s op, logInv s → logInv (applyLogicalStep s op)

/-- Apply a sequence of logical operations left-to-right. -/
def applyLogicalOps {LogState LogOp Eff : Type}
    (lm : LogicalMachine LogState LogOp Eff)
    (s : LogState) (ops : List LogOp) : LogState :=
  ops.foldl lm.applyLogicalStep s

theorem applyLogicalOps_nil {LogState LogOp Eff : Type}
    (lm : LogicalMachine LogState LogOp Eff) (s : LogState) :
    applyLogicalOps lm s [] = s := rfl

theorem applyLogicalOps_cons {LogState LogOp Eff : Type}
    (lm : LogicalMachine LogState LogOp Eff) (s : LogState) (op : LogOp) (ops : List LogOp) :
    applyLogicalOps lm s (op :: ops) = applyLogicalOps lm (lm.applyLogicalStep s op) ops := rfl

theorem applyLogicalOps_append {LogState LogOp Eff : Type}
    (lm : LogicalMachine LogState LogOp Eff) (s : LogState) (ops1 ops2 : List LogOp) :
    applyLogicalOps lm s (ops1 ++ ops2) =
      applyLogicalOps lm (applyLogicalOps lm s ops1) ops2 := by
  simp [applyLogicalOps, List.foldl_append]

theorem applyLogicalOps_inv {LogState LogOp Eff : Type}
    (lm : LogicalMachine LogState LogOp Eff) {s : LogState} (ops : List LogOp)
    (hinv : lm.logInv s) : lm.logInv (applyLogicalOps lm s ops) := by
  induction ops generalizing s with
  | nil => exact hinv
  | cons op rest ih => exact ih (lm.step_inv s op hinv)

/-- Private implementation-bound resume artifact.
    Strictly bound to `(implDigest, schemaVersion, epoch)`: cross-implementation or
    stale-schema private memory resume is unconditionally rejected. -/
structure PrivateResumeArtifact (ResState : Type) where
  implDigest    : String
  schemaVersion : Nat
  epoch         : Nat
  seq           : Nat
  resident      : ResState
  deriving DecidableEq, BEq, Repr

/-- Explicit rejection domain for private resident resume loading. -/
inductive ResumeErr where
  | implMismatch (expected actual : String)
  | schemaMismatch (expected actual : Nat)
  | staleEpoch (expected actual : Nat)
  deriving DecidableEq, BEq, Repr

/-- Fail-closed private resume loader rejecting any mismatch in `implDigest`,
    `schemaVersion`, or `epoch`. -/
def loadPrivateResume {ResState : Type}
    (expectedImpl : String) (expectedSchema expectedEpoch : Nat)
    (art : PrivateResumeArtifact ResState) : Except ResumeErr ResState :=
  if art.implDigest != expectedImpl then
    .error (.implMismatch expectedImpl art.implDigest)
  else if art.schemaVersion != expectedSchema then
    .error (.schemaMismatch expectedSchema art.schemaVersion)
  else if art.epoch != expectedEpoch then
    .error (.staleEpoch expectedEpoch art.epoch)
  else
    .ok art.resident

theorem loadPrivateResume_ok_iff {ResState : Type}
    (expectedImpl : String) (expectedSchema expectedEpoch : Nat)
    (art : PrivateResumeArtifact ResState) (res : ResState) :
    loadPrivateResume expectedImpl expectedSchema expectedEpoch art = .ok res ↔
      art.implDigest = expectedImpl ∧
      art.schemaVersion = expectedSchema ∧
      art.epoch = expectedEpoch ∧
      art.resident = res := by
  unfold loadPrivateResume
  by_cases himpl : art.implDigest = expectedImpl
  · simp only [himpl, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, true_and]
    by_cases hsch : art.schemaVersion = expectedSchema
    · simp only [hsch, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, true_and]
      by_cases hep : art.epoch = expectedEpoch
      · simp [hep]
      · have hne : (art.epoch != expectedEpoch) = true := bne_iff_ne.mpr hep
        simp [hne, hep]
    · have hne : (art.schemaVersion != expectedSchema) = true := bne_iff_ne.mpr hsch
      simp [hne, hsch]
  · have hne : (art.implDigest != expectedImpl) = true := bne_iff_ne.mpr himpl
    simp [hne, himpl]

theorem loadPrivateResume_rejects_wrong_impl {ResState : Type}
    (expectedImpl : String) (expectedSchema expectedEpoch : Nat)
    (art : PrivateResumeArtifact ResState)
    (hne : art.implDigest ≠ expectedImpl) :
    loadPrivateResume expectedImpl expectedSchema expectedEpoch art =
      .error (.implMismatch expectedImpl art.implDigest) := by
  unfold loadPrivateResume
  have hb : (art.implDigest != expectedImpl) = true := bne_iff_ne.mpr hne
  simp [hb]

theorem loadPrivateResume_rejects_wrong_schema {ResState : Type}
    (expectedImpl : String) (expectedSchema expectedEpoch : Nat)
    (art : PrivateResumeArtifact ResState)
    (himpl : art.implDigest = expectedImpl)
    (hne : art.schemaVersion ≠ expectedSchema) :
    loadPrivateResume expectedImpl expectedSchema expectedEpoch art =
      .error (.schemaMismatch expectedSchema art.schemaVersion) := by
  unfold loadPrivateResume
  have hb : (art.schemaVersion != expectedSchema) = true := bne_iff_ne.mpr hne
  simp [himpl, hb]

theorem loadPrivateResume_rejects_stale_epoch {ResState : Type}
    (expectedImpl : String) (expectedSchema expectedEpoch : Nat)
    (art : PrivateResumeArtifact ResState)
    (himpl : art.implDigest = expectedImpl)
    (hsch : art.schemaVersion = expectedSchema)
    (hne : art.epoch ≠ expectedEpoch) :
    loadPrivateResume expectedImpl expectedSchema expectedEpoch art =
      .error (.staleEpoch expectedEpoch art.epoch) := by
  unfold loadPrivateResume
  have hb : (art.epoch != expectedEpoch) = true := bne_iff_ne.mpr hne
  simp [himpl, hsch, hb]

/-- Bounded, versioned, sequence-numbered, epoch-tagged durable delta record. -/
structure DeltaRecord (DeltaPayload Eff : Type) where
  schemaVersion  : Nat
  implDigest     : String
  epoch          : Nat
  seq            : Nat
  deltaPayload   : DeltaPayload
  payloadBytes   : List UInt8
  outboxEffects  : List Eff
  checksumOk     : Bool
  completeRecord : Bool
  deriving DecidableEq, BEq, Repr

/-- Explicit validation and recovery error domain for delta logs and checkpoints. -/
inductive DeltaErr where
  | schemaMismatch (expected actual : Nat)
  | implMismatch (expected actual : String)
  | staleOrWrongEpoch (expected actual : Nat)
  | badSequence (expected actual : Nat)
  | payloadTooLarge (maxBytes actual : Nat)
  | corruptChecksum
  | truncatedMidLog
  | corruptCheckpoint
  deriving DecidableEq, BEq, Repr

/-- Propositional validity of a single committed delta record at `(epoch, curSeq)`. -/
def DeltaValid {DeltaPayload Eff : Type}
    (expectedSchema : Nat) (expectedImpl : String)
    (expectedEpoch curSeq maxDeltaBytes : Nat)
    (d : DeltaRecord DeltaPayload Eff) : Prop :=
  d.schemaVersion = expectedSchema ∧
  d.implDigest = expectedImpl ∧
  d.epoch = expectedEpoch ∧
  d.seq = curSeq + 1 ∧
  d.payloadBytes.length ≤ maxDeltaBytes ∧
  d.completeRecord = true ∧
  d.checksumOk = true

/-- Computable strict validator for a single delta record. -/
def validateDelta {DeltaPayload Eff : Type}
    (expectedSchema : Nat) (expectedImpl : String)
    (expectedEpoch curSeq maxDeltaBytes : Nat)
    (d : DeltaRecord DeltaPayload Eff) : Except DeltaErr Unit :=
  if d.schemaVersion != expectedSchema then
    .error (.schemaMismatch expectedSchema d.schemaVersion)
  else if d.implDigest != expectedImpl then
    .error (.implMismatch expectedImpl d.implDigest)
  else if d.epoch != expectedEpoch then
    .error (.staleOrWrongEpoch expectedEpoch d.epoch)
  else if d.seq != curSeq + 1 then
    .error (.badSequence (curSeq + 1) d.seq)
  else if d.payloadBytes.length > maxDeltaBytes then
    .error (.payloadTooLarge maxDeltaBytes d.payloadBytes.length)
  else if !d.completeRecord then
    .error .truncatedMidLog
  else if !d.checksumOk then
    .error .corruptChecksum
  else
    .ok ()

theorem validateDelta_ok_iff {DeltaPayload Eff : Type}
    (expectedSchema : Nat) (expectedImpl : String)
    (expectedEpoch curSeq maxDeltaBytes : Nat)
    (d : DeltaRecord DeltaPayload Eff) :
    validateDelta expectedSchema expectedImpl expectedEpoch curSeq maxDeltaBytes d = .ok () ↔
      DeltaValid expectedSchema expectedImpl expectedEpoch curSeq maxDeltaBytes d := by
  unfold validateDelta DeltaValid
  by_cases h1 : d.schemaVersion = expectedSchema
  · simp only [h1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, true_and]
    by_cases h2 : d.implDigest = expectedImpl
    · simp only [h2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, true_and]
      by_cases h3 : d.epoch = expectedEpoch
      · simp only [h3, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, true_and]
        by_cases h4 : d.seq = curSeq + 1
        · simp only [h4, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, true_and]
          by_cases h5 : d.payloadBytes.length ≤ maxDeltaBytes
          · have h5' : ¬ (d.payloadBytes.length > maxDeltaBytes) := by omega
            simp only [h5', ↓reduceIte, h5, true_and]
            cases hc : d.completeRecord with
            | false => simp
            | true =>
              cases hk : d.checksumOk with
              | false => simp
              | true => simp
          · have h5' : d.payloadBytes.length > maxDeltaBytes := by omega
            simp [h5', h5]
        · have hne : (d.seq != curSeq + 1) = true := bne_iff_ne.mpr h4
          simp [hne, h4]
      · have hne : (d.epoch != expectedEpoch) = true := bne_iff_ne.mpr h3
        simp [hne, h3]
    · have hne : (d.implDigest != expectedImpl) = true := bne_iff_ne.mpr h2
      simp [hne, h2]
  · have hne : (d.schemaVersion != expectedSchema) = true := bne_iff_ne.mpr h1
    simp [hne, h1]

/-! ============================================================================
    2. Log Replay, Trailing Crash-Cut Discard & Strict Rejection Theorems
    ============================================================================ -/

/-- Result of replaying a validated delta log from a base resident state. -/
structure ReplayResult (ResState Eff : Type) where
  state  : ResState
  seq    : Nat
  outbox : List Eff
  deriving DecidableEq, BEq, Repr

/-- Strip an optional single incomplete trailing record (from a crash mid-append) while
    leaving all preceding records intact. -/
def stripTruncatedTail {DeltaPayload Eff : Type} :
    List (DeltaRecord DeltaPayload Eff) → List (DeltaRecord DeltaPayload Eff)
  | [] => []
  | [d] => if d.completeRecord then [d] else []
  | d :: d2 :: rest => d :: stripTruncatedTail (d2 :: rest)

theorem stripTruncatedTail_of_all_complete {DeltaPayload Eff : Type} :
    ∀ {ds : List (DeltaRecord DeltaPayload Eff)},
      (∀ d ∈ ds, d.completeRecord = true) →
      stripTruncatedTail ds = ds
  | [], _ => rfl
  | [d], hall => by
    have hc : d.completeRecord = true := hall d (List.Mem.head _)
    simp [stripTruncatedTail, hc]
  | d :: d2 :: rest, hall => by
    simp only [stripTruncatedTail]
    exact congrArg (d :: ·)
      (stripTruncatedTail_of_all_complete (fun x hx => hall x (List.Mem.tail _ hx)))

theorem stripTruncatedTail_append_truncated {DeltaPayload Eff : Type}
    (ds : List (DeltaRecord DeltaPayload Eff))
    (dTail : DeltaRecord DeltaPayload Eff)
    (htrunc : dTail.completeRecord = false) :
    stripTruncatedTail (ds ++ [dTail]) = ds := by
  induction ds with
  | nil => simp [stripTruncatedTail, htrunc]
  | cons d rest ih =>
    cases rest with
    | nil => simp [stripTruncatedTail, htrunc]
    | cons d2 rest' =>
      simp only [List.cons_append, stripTruncatedTail]
      exact congrArg (d :: ·) ih

theorem stripTruncatedTail_all_complete {DeltaPayload Eff : Type} :
    ∀ {ds : List (DeltaRecord DeltaPayload Eff)},
      (∀ d ∈ ds, d.completeRecord = true) →
      ∀ d ∈ stripTruncatedTail ds, d.completeRecord = true := by
  intro ds hall d hmem
  rw [stripTruncatedTail_of_all_complete hall] at hmem
  exact hall d hmem

/-- Validated sequential delta log replay:
    - Enforces exact `schemaVersion`, `implDigest`, `epoch`, contiguous `seq = curSeq + 1`,
      byte bound, and valid checksum on every committed record.
    - Cleanly discards ONLY a single truncated final trailing record (`[d]` with
      `d.completeRecord = false`) representing a crash mid-append.
    - Rejects mid-log truncation (`d :: dNext :: rest` with `d.completeRecord = false`),
      any corrupt checksum (`d.checksumOk = false`), reordered sequences, gaps, duplicates,
      stale epochs, and mismatched `implDigest`. -/
def replayDeltasAux {ResState DeltaPayload Eff : Type}
    (expectedSchema : Nat) (expectedImpl : String)
    (expectedEpoch maxDeltaBytes : Nat)
    (applyDelta : ResState → DeltaRecord DeltaPayload Eff → ResState)
    (res : ResState) (curSeq : Nat) (curOutbox : List Eff) :
    List (DeltaRecord DeltaPayload Eff) → Except DeltaErr (ReplayResult ResState Eff)
  | [] => .ok { state := res, seq := curSeq, outbox := curOutbox }
  | [d] =>
    if !d.completeRecord then
      .ok { state := res, seq := curSeq, outbox := curOutbox }
    else
      match validateDelta expectedSchema expectedImpl expectedEpoch curSeq maxDeltaBytes d with
      | .error e => .error e
      | .ok () =>
        .ok { state  := applyDelta res d
              seq    := d.seq
              outbox := curOutbox ++ d.outboxEffects }
  | d :: dNext :: rest =>
    match validateDelta expectedSchema expectedImpl expectedEpoch curSeq maxDeltaBytes d with
    | .error e => .error e
    | .ok () =>
      replayDeltasAux expectedSchema expectedImpl expectedEpoch maxDeltaBytes applyDelta
        (applyDelta res d) d.seq (curOutbox ++ d.outboxEffects) (dNext :: rest)

/-- Homomorphism of `replayDeltasAux` over log concatenation whenever every record in the
    committed prefix `ds1` is complete. -/
theorem replayDeltasAux_append {ResState DeltaPayload Eff : Type}
    (expectedSchema : Nat) (expectedImpl : String)
    (expectedEpoch maxDeltaBytes : Nat)
    (applyDelta : ResState → DeltaRecord DeltaPayload Eff → ResState)
    (ds1 ds2 : List (DeltaRecord DeltaPayload Eff))
    (hcomp : ∀ d ∈ ds1, d.completeRecord = true) :
    ∀ (res : ResState) (curSeq : Nat) (curOutbox : List Eff)
      (r1 : ReplayResult ResState Eff),
      replayDeltasAux expectedSchema expectedImpl expectedEpoch maxDeltaBytes
        applyDelta res curSeq curOutbox ds1 = .ok r1 →
      replayDeltasAux expectedSchema expectedImpl expectedEpoch maxDeltaBytes
        applyDelta res curSeq curOutbox (ds1 ++ ds2) =
      replayDeltasAux expectedSchema expectedImpl expectedEpoch maxDeltaBytes
        applyDelta r1.state r1.seq r1.outbox ds2 := by
  induction ds1 with
  | nil =>
    intro res curSeq curOutbox r1 h1
    simp only [replayDeltasAux, Except.ok.injEq] at h1
    subst h1
    rfl
  | cons d rest ih =>
    intro res curSeq curOutbox r1 h1
    have hdComp : d.completeRecord = true := hcomp d (List.Mem.head _)
    cases rest with
    | nil =>
      simp only [replayDeltasAux, hdComp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1
      cases hval : validateDelta expectedSchema expectedImpl expectedEpoch curSeq maxDeltaBytes d with
      | error e => rw [hval] at h1; cases h1
      | ok u =>
        cases u
        rw [hval] at h1
        simp only [Except.ok.injEq] at h1
        subst h1
        cases ds2 with
        | nil =>
          simp [replayDeltasAux, hdComp, hval]
        | cons d2 ds2' =>
          simp [List.cons_append, replayDeltasAux, hval]
    | cons d2 rest' =>
      simp only [replayDeltasAux] at h1
      cases hval : validateDelta expectedSchema expectedImpl expectedEpoch curSeq maxDeltaBytes d with
      | error e => rw [hval] at h1; cases h1
      | ok u =>
        cases u
        rw [hval] at h1
        simp only [List.cons_append, replayDeltasAux, hval]
        exact ih (fun x hx => hcomp x (List.Mem.tail _ hx))
          (applyDelta res d) d.seq (curOutbox ++ d.outboxEffects) r1 h1

/-- Appending a single truncated partial record (`completeRecord = false`) at the tail
    of a committed complete delta log is cleanly discarded on recovery. -/
theorem replayDeltasAux_discards_truncated_tail {ResState DeltaPayload Eff : Type}
    (expectedSchema : Nat) (expectedImpl : String)
    (expectedEpoch maxDeltaBytes : Nat)
    (applyDelta : ResState → DeltaRecord DeltaPayload Eff → ResState)
    (ds : List (DeltaRecord DeltaPayload Eff))
    (hcomp : ∀ d ∈ ds, d.completeRecord = true)
    (dTail : DeltaRecord DeltaPayload Eff)
    (htrunc : dTail.completeRecord = false)
    (res : ResState) (curSeq : Nat) (curOutbox : List Eff)
    (r : ReplayResult ResState Eff)
    (hok : replayDeltasAux expectedSchema expectedImpl expectedEpoch maxDeltaBytes
             applyDelta res curSeq curOutbox ds = .ok r) :
    replayDeltasAux expectedSchema expectedImpl expectedEpoch maxDeltaBytes
      applyDelta res curSeq curOutbox (ds ++ [dTail]) = .ok r := by
  rw [replayDeltasAux_append expectedSchema expectedImpl expectedEpoch maxDeltaBytes
        applyDelta ds [dTail] hcomp res curSeq curOutbox r hok]
  simp [replayDeltasAux, htrunc]

/-- Mid-log truncation fails closed: an incomplete record followed by any subsequent record
    always yields `.error .truncatedMidLog` (when preceding header fields match). -/
theorem replayDeltasAux_rejects_mid_log_truncated {ResState DeltaPayload Eff : Type}
    (expectedSchema : Nat) (expectedImpl : String)
    (expectedEpoch curSeq maxDeltaBytes : Nat)
    (applyDelta : ResState → DeltaRecord DeltaPayload Eff → ResState)
    (res : ResState) (curOutbox : List Eff)
    (d dNext : DeltaRecord DeltaPayload Eff) (rest : List (DeltaRecord DeltaPayload Eff))
    (htrunc : d.completeRecord = false) :
    ∀ r, replayDeltasAux expectedSchema expectedImpl expectedEpoch maxDeltaBytes
           applyDelta res curSeq curOutbox (d :: dNext :: rest) ≠ .ok r := by
  intro r hok
  simp only [replayDeltasAux] at hok
  cases hval : validateDelta expectedSchema expectedImpl expectedEpoch curSeq maxDeltaBytes d with
  | error e => rw [hval] at hok; cases hok
  | ok u =>
    cases u
    have hvalid := (validateDelta_ok_iff _ _ _ _ _ d).mp hval
    unfold DeltaValid at hvalid
    rw [htrunc] at hvalid
    exact Bool.noConfusion hvalid.2.2.2.2.2.1

/-- Corrupt checksum fails closed anywhere in the log (both mid-log and trailing when
    `completeRecord = true`). -/
theorem replayDeltasAux_rejects_corrupt_checksum {ResState DeltaPayload Eff : Type}
    (expectedSchema : Nat) (expectedImpl : String)
    (expectedEpoch curSeq maxDeltaBytes : Nat)
    (applyDelta : ResState → DeltaRecord DeltaPayload Eff → ResState)
    (res : ResState) (curOutbox : List Eff)
    (d : DeltaRecord DeltaPayload Eff) (rest : List (DeltaRecord DeltaPayload Eff))
    (hcomp : d.completeRecord = true) (hbad : d.checksumOk = false) :
    ∀ r, replayDeltasAux expectedSchema expectedImpl expectedEpoch maxDeltaBytes
           applyDelta res curSeq curOutbox (d :: rest) ≠ .ok r := by
  intro r hok
  cases rest with
  | nil =>
    simp only [replayDeltasAux, hcomp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
    cases hval : validateDelta expectedSchema expectedImpl expectedEpoch curSeq maxDeltaBytes d with
    | error e => rw [hval] at hok; cases hok
    | ok u =>
      cases u
      have hvalid := (validateDelta_ok_iff _ _ _ _ _ d).mp hval
      unfold DeltaValid at hvalid
      rw [hbad] at hvalid
      exact Bool.noConfusion hvalid.2.2.2.2.2.2
  | cons d2 rest' =>
    simp only [replayDeltasAux] at hok
    cases hval : validateDelta expectedSchema expectedImpl expectedEpoch curSeq maxDeltaBytes d with
    | error e => rw [hval] at hok; cases hok
    | ok u =>
      cases u
      have hvalid := (validateDelta_ok_iff _ _ _ _ _ d).mp hval
      unfold DeltaValid at hvalid
      rw [hbad] at hvalid
      exact Bool.noConfusion hvalid.2.2.2.2.2.2

/-- Out-of-order, gap, or duplicate sequence (`d.seq ≠ curSeq + 1`) fails closed on any
    complete record. -/
theorem replayDeltasAux_rejects_bad_seq {ResState DeltaPayload Eff : Type}
    (expectedSchema : Nat) (expectedImpl : String)
    (expectedEpoch curSeq maxDeltaBytes : Nat)
    (applyDelta : ResState → DeltaRecord DeltaPayload Eff → ResState)
    (res : ResState) (curOutbox : List Eff)
    (d : DeltaRecord DeltaPayload Eff) (rest : List (DeltaRecord DeltaPayload Eff))
    (hcomp : d.completeRecord = true) (hseq : d.seq ≠ curSeq + 1) :
    ∀ r, replayDeltasAux expectedSchema expectedImpl expectedEpoch maxDeltaBytes
           applyDelta res curSeq curOutbox (d :: rest) ≠ .ok r := by
  intro r hok
  cases rest with
  | nil =>
    simp only [replayDeltasAux, hcomp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
    cases hval : validateDelta expectedSchema expectedImpl expectedEpoch curSeq maxDeltaBytes d with
    | error e => rw [hval] at hok; cases hok
    | ok u =>
      cases u
      have hvalid := (validateDelta_ok_iff _ _ _ _ _ d).mp hval
      exact hseq hvalid.2.2.2.1
  | cons d2 rest' =>
    simp only [replayDeltasAux] at hok
    cases hval : validateDelta expectedSchema expectedImpl expectedEpoch curSeq maxDeltaBytes d with
    | error e => rw [hval] at hok; cases hok
    | ok u =>
      cases u
      have hvalid := (validateDelta_ok_iff _ _ _ _ _ d).mp hval
      exact hseq hvalid.2.2.2.1

/-- Stale or mismatched epoch (`d.epoch ≠ expectedEpoch`) fails closed on any complete record. -/
theorem replayDeltasAux_rejects_wrong_epoch {ResState DeltaPayload Eff : Type}
    (expectedSchema : Nat) (expectedImpl : String)
    (expectedEpoch curSeq maxDeltaBytes : Nat)
    (applyDelta : ResState → DeltaRecord DeltaPayload Eff → ResState)
    (res : ResState) (curOutbox : List Eff)
    (d : DeltaRecord DeltaPayload Eff) (rest : List (DeltaRecord DeltaPayload Eff))
    (hcomp : d.completeRecord = true) (hep : d.epoch ≠ expectedEpoch) :
    ∀ r, replayDeltasAux expectedSchema expectedImpl expectedEpoch maxDeltaBytes
           applyDelta res curSeq curOutbox (d :: rest) ≠ .ok r := by
  intro r hok
  cases rest with
  | nil =>
    simp only [replayDeltasAux, hcomp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
    cases hval : validateDelta expectedSchema expectedImpl expectedEpoch curSeq maxDeltaBytes d with
    | error e => rw [hval] at hok; cases hok
    | ok u =>
      cases u
      have hvalid := (validateDelta_ok_iff _ _ _ _ _ d).mp hval
      exact hep hvalid.2.2.1
  | cons d2 rest' =>
    simp only [replayDeltasAux] at hok
    cases hval : validateDelta expectedSchema expectedImpl expectedEpoch curSeq maxDeltaBytes d with
    | error e => rw [hval] at hok; cases hok
    | ok u =>
      cases u
      have hvalid := (validateDelta_ok_iff _ _ _ _ _ d).mp hval
      exact hep hvalid.2.2.1

/-- Mismatched `implDigest` (`d.implDigest ≠ expectedImpl`) fails closed on any complete record. -/
theorem replayDeltasAux_rejects_wrong_impl {ResState DeltaPayload Eff : Type}
    (expectedSchema : Nat) (expectedImpl : String)
    (expectedEpoch curSeq maxDeltaBytes : Nat)
    (applyDelta : ResState → DeltaRecord DeltaPayload Eff → ResState)
    (res : ResState) (curOutbox : List Eff)
    (d : DeltaRecord DeltaPayload Eff) (rest : List (DeltaRecord DeltaPayload Eff))
    (hcomp : d.completeRecord = true) (himpl : d.implDigest ≠ expectedImpl) :
    ∀ r, replayDeltasAux expectedSchema expectedImpl expectedEpoch maxDeltaBytes
           applyDelta res curSeq curOutbox (d :: rest) ≠ .ok r := by
  intro r hok
  cases rest with
  | nil =>
    simp only [replayDeltasAux, hcomp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
    cases hval : validateDelta expectedSchema expectedImpl expectedEpoch curSeq maxDeltaBytes d with
    | error e => rw [hval] at hok; cases hok
    | ok u =>
      cases u
      have hvalid := (validateDelta_ok_iff _ _ _ _ _ d).mp hval
      exact himpl hvalid.2.1
  | cons d2 rest' =>
    simp only [replayDeltasAux] at hok
    cases hval : validateDelta expectedSchema expectedImpl expectedEpoch curSeq maxDeltaBytes d with
    | error e => rw [hval] at hok; cases hok
    | ok u =>
      cases u
      have hvalid := (validateDelta_ok_iff _ _ _ _ _ d).mp hval
      exact himpl hvalid.2.1

/-! ============================================================================
    3. Resident Implementation, Abstraction & Commutation (`ResidentDeltaRefines`)
    ============================================================================ -/

/-- Concrete private resident state implementation bound to `(implDigest, schemaVersion)`. -/
structure ResidentImpl (LogState ResState DeltaPayload LogOp Eff : Type) where
  implDigest       : String
  schemaVersion    : Nat
  maxDeltaBytes    : Nat
  initRes          : ResState
  resInv           : ResState → Prop
  abs              : ResState → LogState
  logicalOpOf      : DeltaPayload → LogOp
  applyDelta       : ResState → DeltaRecord DeltaPayload Eff → ResState
  exportCheckpoint : ResState → Nat → Nat → List Eff → LogicalCheckpoint Eff
  importCheckpoint : LogicalCheckpoint Eff → Option ResState

/-- Replay a delta log on a concrete `ResidentImpl` starting from `(baseRes, epoch, baseSeq, baseOutbox)`. -/
def replayDeltas {LogState ResState DeltaPayload LogOp Eff : Type}
    (ri : ResidentImpl LogState ResState DeltaPayload LogOp Eff)
    (baseRes : ResState) (epoch baseSeq : Nat) (baseOutbox : List Eff)
    (deltas : List (DeltaRecord DeltaPayload Eff)) :
    Except DeltaErr (ReplayResult ResState Eff) :=
  replayDeltasAux ri.schemaVersion ri.implDigest epoch ri.maxDeltaBytes
    ri.applyDelta baseRes baseSeq baseOutbox deltas

/-- Durable store pairing a canonical checkpoint with its trailing delta log. -/
structure DurableLogStore (DeltaPayload Eff : Type) where
  checkpoint : LogicalCheckpoint Eff
  deltas     : List (DeltaRecord DeltaPayload Eff)
  deriving DecidableEq, BEq, Repr

/-- Recover resident state, sequence number, and pending outbox from a durable store:
    1. Import canonical checkpoint into fresh resident state.
    2. Replay validated delta log from `checkpoint.seq` and `checkpoint.outbox`. -/
def recoverStore {LogState ResState DeltaPayload LogOp Eff : Type}
    (ri : ResidentImpl LogState ResState DeltaPayload LogOp Eff)
    (store : DurableLogStore DeltaPayload Eff) :
    Except DeltaErr (ReplayResult ResState Eff) :=
  match ri.importCheckpoint store.checkpoint with
  | none => .error .corruptCheckpoint
  | some baseRes =>
    replayDeltas ri baseRes store.checkpoint.epoch store.checkpoint.seq
      store.checkpoint.outbox store.deltas

/-- Compact a durable store into a fresh canonical checkpoint at the recovered `seq` and
    an empty delta log. -/
def compactStore {LogState ResState DeltaPayload LogOp Eff : Type}
    (ri : ResidentImpl LogState ResState DeltaPayload LogOp Eff)
    (store : DurableLogStore DeltaPayload Eff) :
    Except DeltaErr (DurableLogStore DeltaPayload Eff) :=
  match recoverStore ri store with
  | .error e => .error e
  | .ok rec =>
    .ok { checkpoint := ri.exportCheckpoint rec.state store.checkpoint.epoch rec.seq rec.outbox
          deltas     := [] }

/-- Crash cuts during compaction separating pre-swap (atomic pointer still on old store)
    from post-swap (atomic pointer flipped to compacted checkpoint + optional post-swap deltas). -/
inductive CompactionCut (DeltaPayload Eff : Type) where
  | preSwap  (oldStore : DurableLogStore DeltaPayload Eff)
             (stagedCheckpoint : Option (LogicalCheckpoint Eff))
  | postSwap (newCheckpoint : LogicalCheckpoint Eff)
             (postDeltas : List (DeltaRecord DeltaPayload Eff))
  deriving DecidableEq, BEq, Repr

/-- Recovery from a compaction crash cut reads strictly the committed authoritative pointer,
    ignoring any uncommitted/partial staged checkpoint on a pre-swap crash. -/
def recoverCompactionCut {LogState ResState DeltaPayload LogOp Eff : Type}
    (ri : ResidentImpl LogState ResState DeltaPayload LogOp Eff) :
    CompactionCut DeltaPayload Eff → Except DeltaErr (ReplayResult ResState Eff)
  | .preSwap oldStore _ => recoverStore ri oldStore
  | .postSwap newCp postDeltas =>
    recoverStore ri { checkpoint := newCp, deltas := postDeltas }

/-- Domain-independent abstraction and commutation contract `ResidentDeltaRefines`:
    1. Schema matches the logical codec.
    2. `init_inv` & `init_abs`: initial resident state satisfies `resInv` and abstracts to `initLog`.
    3. `abs_inv`: resident invariant implies logical invariant on `abs res`.
    4. `delta_inv` & `delta_commutes_with_abs`: every validated delta preserves `resInv` AND
       commutes with `abs` (`abs (applyDelta res d) = applyLogicalStep (abs res) (logicalOpOf d)`).
    5. `export_spec` & `import_spec` & `import_rejects_bad`: checkpoint export produces the
       exact canonical `lm.codec.encode (abs res)`, and import validates and restores `resInv` & `abs`. -/
structure ResidentDeltaRefines {LogState ResState DeltaPayload LogOp Eff : Type}
    (lm : LogicalMachine LogState LogOp Eff)
    (ri : ResidentImpl LogState ResState DeltaPayload LogOp Eff) : Prop where
  schema_match            : ri.schemaVersion = lm.codec.schemaVersion
  init_inv                : ri.resInv ri.initRes
  init_abs                : ri.abs ri.initRes = lm.initLog
  abs_inv                 : ∀ res, ri.resInv res → lm.logInv (ri.abs res)
  delta_inv               : ∀ (res : ResState) (epoch curSeq : Nat) (d : DeltaRecord DeltaPayload Eff),
    ri.resInv res →
    DeltaValid ri.schemaVersion ri.implDigest epoch curSeq ri.maxDeltaBytes d →
    ri.resInv (ri.applyDelta res d)
  delta_commutes_with_abs : ∀ (res : ResState) (epoch curSeq : Nat) (d : DeltaRecord DeltaPayload Eff),
    ri.resInv res →
    DeltaValid ri.schemaVersion ri.implDigest epoch curSeq ri.maxDeltaBytes d →
    ri.abs (ri.applyDelta res d) = lm.applyLogicalStep (ri.abs res) (ri.logicalOpOf d.deltaPayload)
  export_spec             : ∀ (res : ResState) (epoch seq : Nat) (outbox : List Eff),
    ri.resInv res →
    ri.exportCheckpoint res epoch seq outbox =
      { schemaVersion := lm.codec.schemaVersion
        epoch         := epoch
        seq           := seq
        payload       := lm.codec.encode (ri.abs res)
        outbox        := outbox
        checksumOk    := true }
  import_spec             : ∀ (cp : LogicalCheckpoint Eff),
    cp.schemaVersion = lm.codec.schemaVersion →
    cp.checksumOk = true →
    ∀ s, lm.codec.decode cp.payload = some s →
    lm.logInv s →
    ∃ res', ri.importCheckpoint cp = some res' ∧ ri.resInv res' ∧ ri.abs res' = s
  import_rejects_bad      : ∀ (cp : LogicalCheckpoint Eff),
    (cp.schemaVersion ≠ lm.codec.schemaVersion ∨
     cp.checksumOk = false ∨
     lm.codec.decode cp.payload = none) →
    ri.importCheckpoint cp = none

namespace ResidentDeltaRefines

/-- Single-implementation checkpoint export/import round-trip equivalence:
    `abs (importCheckpoint (exportCheckpoint res)) = abs res`. -/
theorem checkpoint_roundtrip_abs {LogState ResState DeltaPayload LogOp Eff : Type}
    {lm : LogicalMachine LogState LogOp Eff}
    {ri : ResidentImpl LogState ResState DeltaPayload LogOp Eff}
    (href : ResidentDeltaRefines lm ri)
    (res : ResState) (hinv : ri.resInv res) (epoch seq : Nat) (outbox : List Eff) :
    ∃ res',
      ri.importCheckpoint (ri.exportCheckpoint res epoch seq outbox) = some res' ∧
      ri.resInv res' ∧
      ri.abs res' = ri.abs res := by
  rw [href.export_spec res epoch seq outbox hinv]
  exact href.import_spec _ rfl rfl (ri.abs res) (lm.codec.roundTrip (ri.abs res)) (href.abs_inv res hinv)

/-- Cross-target / cross-representation checkpoint migration theorem:
    exporting a canonical checkpoint from `ri1` and importing it into ANY distinct
    implementation `ri2` refining the same `LogicalMachine lm` preserves the exact
    logical abstraction `ri2.abs res2 = ri1.abs res1`! -/
theorem cross_impl_checkpoint_migration
    {LogState ResState1 ResState2 DeltaPayload1 DeltaPayload2 LogOp Eff : Type}
    {lm : LogicalMachine LogState LogOp Eff}
    {ri1 : ResidentImpl LogState ResState1 DeltaPayload1 LogOp Eff}
    {ri2 : ResidentImpl LogState ResState2 DeltaPayload2 LogOp Eff}
    (href1 : ResidentDeltaRefines lm ri1)
    (href2 : ResidentDeltaRefines lm ri2)
    (res1 : ResState1) (hinv1 : ri1.resInv res1) (epoch seq : Nat) (outbox : List Eff) :
    ∃ res2,
      ri2.importCheckpoint (ri1.exportCheckpoint res1 epoch seq outbox) = some res2 ∧
      ri2.resInv res2 ∧
      ri2.abs res2 = ri1.abs res1 := by
  rw [href1.export_spec res1 epoch seq outbox hinv1]
  exact href2.import_spec _ rfl rfl (ri1.abs res1) (lm.codec.roundTrip (ri1.abs res1))
    (href1.abs_inv res1 hinv1)

/-- Two-way cross-target / cross-implementation checkpoint replacement theorem:
    `impl1 -> checkpoint -> impl2 -> checkpoint -> impl1` preserves `resInv` and exact
    logical abstraction in BOTH directions. -/
theorem cross_impl_two_way_migration
    {LogState ResState1 ResState2 DeltaPayload1 DeltaPayload2 LogOp Eff : Type}
    {lm : LogicalMachine LogState LogOp Eff}
    {ri1 : ResidentImpl LogState ResState1 DeltaPayload1 LogOp Eff}
    {ri2 : ResidentImpl LogState ResState2 DeltaPayload2 LogOp Eff}
    (href1 : ResidentDeltaRefines lm ri1)
    (href2 : ResidentDeltaRefines lm ri2)
    (res1 : ResState1) (hinv1 : ri1.resInv res1) (epoch seq : Nat) (outbox : List Eff) :
    ∃ res2 res1',
      ri2.importCheckpoint (ri1.exportCheckpoint res1 epoch seq outbox) = some res2 ∧
      ri1.importCheckpoint (ri2.exportCheckpoint res2 epoch seq outbox) = some res1' ∧
      ri2.resInv res2 ∧
      ri1.resInv res1' ∧
      ri2.abs res2 = ri1.abs res1 ∧
      ri1.abs res1' = ri1.abs res1 := by
  obtain ⟨res2, himp2, hinv2, habs2⟩ :=
    cross_impl_checkpoint_migration href1 href2 res1 hinv1 epoch seq outbox
  obtain ⟨res1', himp1, hinv1', habs1'⟩ :=
    cross_impl_checkpoint_migration href2 href1 res2 hinv2 epoch seq outbox
  exact ⟨res2, res1', himp2, himp1, hinv2, hinv1', habs2, habs1'.trans habs2⟩

/-- Multi-delta replay commutation: replaying any accepted delta sequence preserves `resInv`,
    advances `seq` by the committed record count, appends outbox effects in exact order,
    and commutes with `abs` (`abs rec.state = applyLogicalOps lm (abs baseRes) ops`). -/
theorem replay_commutes_with_abs {LogState ResState DeltaPayload LogOp Eff : Type}
    {lm : LogicalMachine LogState LogOp Eff}
    {ri : ResidentImpl LogState ResState DeltaPayload LogOp Eff}
    (href : ResidentDeltaRefines lm ri)
    (deltas : List (DeltaRecord DeltaPayload Eff)) :
    ∀ (baseRes : ResState) (epoch baseSeq : Nat) (baseOutbox : List Eff)
      (rec : ReplayResult ResState Eff),
      ri.resInv baseRes →
      replayDeltas ri baseRes epoch baseSeq baseOutbox deltas = .ok rec →
      ri.resInv rec.state ∧
      ri.abs rec.state =
        applyLogicalOps lm (ri.abs baseRes)
          ((stripTruncatedTail deltas).map (fun d => ri.logicalOpOf d.deltaPayload)) ∧
      rec.seq = baseSeq + (stripTruncatedTail deltas).length ∧
      rec.outbox = baseOutbox ++ ((stripTruncatedTail deltas).flatMap DeltaRecord.outboxEffects) := by
  induction deltas with
  | nil =>
    intro baseRes epoch baseSeq baseOutbox rec hinv hrep
    simp only [replayDeltas, replayDeltasAux, Except.ok.injEq] at hrep
    subst hrep
    simp [stripTruncatedTail, applyLogicalOps, hinv]
  | cons d rest ih =>
    intro baseRes epoch baseSeq baseOutbox rec hinv hrep
    cases rest with
    | nil =>
      unfold replayDeltas replayDeltasAux at hrep
      cases hc : d.completeRecord with
      | false =>
        simp only [hc, Bool.not_false, ↓reduceIte, Except.ok.injEq] at hrep
        subst hrep
        simp [stripTruncatedTail, hc, applyLogicalOps, hinv]
      | true =>
        simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrep
        cases hval : validateDelta ri.schemaVersion ri.implDigest epoch baseSeq ri.maxDeltaBytes d with
        | error e => rw [hval] at hrep; cases hrep
        | ok u =>
          cases u
          rw [hval] at hrep
          simp only [Except.ok.injEq] at hrep
          subst hrep
          have hdv := (validateDelta_ok_iff _ _ _ _ _ d).mp hval
          have hinv' := href.delta_inv baseRes epoch baseSeq d hinv hdv
          have habs' := href.delta_commutes_with_abs baseRes epoch baseSeq d hinv hdv
          simp [stripTruncatedTail, hc, applyLogicalOps, hinv', habs', hdv.2.2.2.1]
    | cons d2 rest' =>
      unfold replayDeltas replayDeltasAux at hrep
      cases hval : validateDelta ri.schemaVersion ri.implDigest epoch baseSeq ri.maxDeltaBytes d with
      | error e => rw [hval] at hrep; cases hrep
      | ok u =>
        cases u
        rw [hval] at hrep
        have hdv := (validateDelta_ok_iff _ _ _ _ _ d).mp hval
        have hinv1 := href.delta_inv baseRes epoch baseSeq d hinv hdv
        have habs1 := href.delta_commutes_with_abs baseRes epoch baseSeq d hinv hdv
        have hrec := ih (ri.applyDelta baseRes d) epoch d.seq (baseOutbox ++ d.outboxEffects) rec hinv1 hrep
        obtain ⟨hinvR, habsR, hseqR, houtR⟩ := hrec
        refine ⟨hinvR, ?_, ?_, ?_⟩
        · simp only [stripTruncatedTail, List.map_cons, applyLogicalOps_cons]
          rw [← habs1]
          exact habsR
        · simp only [stripTruncatedTail, List.length_cons]
          rw [hseqR, hdv.2.2.2.1]
          omega
        · simp only [stripTruncatedTail, List.flatMap_cons]
          rw [houtR, List.append_assoc]

/-- Recovery from any accepted `DurableLogStore` preserves `resInv` whenever the checkpoint
    decodes to a valid logical invariant state. -/
theorem recoverStore_inv {LogState ResState DeltaPayload LogOp Eff : Type}
    {lm : LogicalMachine LogState LogOp Eff}
    {ri : ResidentImpl LogState ResState DeltaPayload LogOp Eff}
    (href : ResidentDeltaRefines lm ri)
    (store : DurableLogStore DeltaPayload Eff)
    (hcpLogInv : ∀ s, lm.codec.decode store.checkpoint.payload = some s → lm.logInv s)
    (rec : ReplayResult ResState Eff)
    (hrec : recoverStore ri store = .ok rec) :
    ri.resInv rec.state := by
  unfold recoverStore at hrec
  cases himp : ri.importCheckpoint store.checkpoint with
  | none => rw [himp] at hrec; cases hrec
  | some baseRes =>
    rw [himp] at hrec
    have hsch : store.checkpoint.schemaVersion = lm.codec.schemaVersion := by
      by_cases heq : store.checkpoint.schemaVersion = lm.codec.schemaVersion
      · exact heq
      · have hbad := href.import_rejects_bad store.checkpoint (Or.inl heq)
        rw [himp] at hbad; cases hbad
    have hck : store.checkpoint.checksumOk = true := by
      cases hc : store.checkpoint.checksumOk with
      | true => rfl
      | false =>
        have := href.import_rejects_bad store.checkpoint (Or.inr (Or.inl hc))
        rw [himp] at this; cases this
    cases hdec : lm.codec.decode store.checkpoint.payload with
    | none =>
      have := href.import_rejects_bad store.checkpoint (Or.inr (Or.inr hdec))
      rw [himp] at this; cases this
    | some s =>
      obtain ⟨res', himp', hinv', _⟩ := href.import_spec store.checkpoint hsch hck s hdec (hcpLogInv s hdec)
      rw [himp] at himp'
      cases himp'
      exact (href.replay_commutes_with_abs store.deltas baseRes store.checkpoint.epoch
        store.checkpoint.seq store.checkpoint.outbox rec hinv' hrec).1

/-- Compaction commutation (`compaction_preserves_abs`):
    compacting a durable store produces a checkpoint-only store whose recovery satisfies
    `resInv` and has the EXACT same logical abstraction `ri.abs`, `seq`, and `outbox`
    as recovering the original uncompacted store! -/
theorem compaction_preserves_abs {LogState ResState DeltaPayload LogOp Eff : Type}
    {lm : LogicalMachine LogState LogOp Eff}
    {ri : ResidentImpl LogState ResState DeltaPayload LogOp Eff}
    (href : ResidentDeltaRefines lm ri)
    (store : DurableLogStore DeltaPayload Eff)
    (hcpLogInv : ∀ s, lm.codec.decode store.checkpoint.payload = some s → lm.logInv s)
    (rec : ReplayResult ResState Eff)
    (hrec : recoverStore ri store = .ok rec) :
    ∃ compacted rec',
      compactStore ri store = .ok compacted ∧
      recoverStore ri compacted = .ok rec' ∧
      ri.resInv rec'.state ∧
      ri.abs rec'.state = ri.abs rec.state ∧
      rec'.seq = rec.seq ∧
      rec'.outbox = rec.outbox := by
  have hinvRec : ri.resInv rec.state := href.recoverStore_inv store hcpLogInv rec hrec
  let cpNew := ri.exportCheckpoint rec.state store.checkpoint.epoch rec.seq rec.outbox
  let compacted : DurableLogStore DeltaPayload Eff := { checkpoint := cpNew, deltas := [] }
  have hcomp : compactStore ri store = .ok compacted := by
    simp [compactStore, hrec, compacted, cpNew]
  obtain ⟨res', himp', hinv', habs'⟩ :=
    href.checkpoint_roundtrip_abs rec.state hinvRec store.checkpoint.epoch rec.seq rec.outbox
  have hrec' : recoverStore ri compacted =
      .ok { state := res', seq := rec.seq, outbox := rec.outbox } := by
    unfold recoverStore
    dsimp only [compacted]
    rw [himp']
    have hcpEq := href.export_spec rec.state store.checkpoint.epoch rec.seq rec.outbox hinvRec
    simp [cpNew, hcpEq, replayDeltas, replayDeltasAux]
  exact ⟨compacted, { state := res', seq := rec.seq, outbox := rec.outbox },
    hcomp, hrec', hinv', habs', rfl, rfl⟩

/-- Compaction followed by subsequent deltas commutes with appending those deltas to the
    uncompacted store: both recover to the EXACT same `ri.abs`, `seq`, and `outbox`. -/
theorem compaction_then_post_deltas_commutes {LogState ResState DeltaPayload LogOp Eff : Type}
    {lm : LogicalMachine LogState LogOp Eff}
    {ri : ResidentImpl LogState ResState DeltaPayload LogOp Eff}
    (href : ResidentDeltaRefines lm ri)
    (store : DurableLogStore DeltaPayload Eff)
    (hcpLogInv : ∀ s, lm.codec.decode store.checkpoint.payload = some s → lm.logInv s)
    (hStoreComplete : ∀ d ∈ store.deltas, d.completeRecord = true)
    (recBase : ReplayResult ResState Eff)
    (hrecBase : recoverStore ri store = .ok recBase)
    (postDeltas : List (DeltaRecord DeltaPayload Eff))
    (recUncomp recComp : ReplayResult ResState Eff)
    (hUncomp : recoverStore ri { checkpoint := store.checkpoint, deltas := store.deltas ++ postDeltas } = .ok recUncomp)
    (hComp : ∀ compacted, compactStore ri store = .ok compacted →
      recoverStore ri { checkpoint := compacted.checkpoint, deltas := postDeltas } = .ok recComp) :
    ri.resInv recUncomp.state ∧
    ri.resInv recComp.state ∧
    ri.abs recComp.state = ri.abs recUncomp.state ∧
    recComp.seq = recUncomp.seq ∧
    recComp.outbox = recUncomp.outbox := by
  obtain ⟨compacted, rec0, hcompactOk, hrecComp0, hinv0, habs0, hseq0, hout0⟩ :=
    href.compaction_preserves_abs store hcpLogInv recBase hrecBase
  have hrecComp := hComp compacted hcompactOk
  have hinvBase : ri.resInv recBase.state := href.recoverStore_inv store hcpLogInv recBase hrecBase
  -- Uncompacted recovery = base recovery followed by postDeltas
  have hUncompTail :
      replayDeltas ri recBase.state store.checkpoint.epoch recBase.seq recBase.outbox postDeltas =
        .ok recUncomp := by
    unfold recoverStore at hrecBase hUncomp
    cases himp : ri.importCheckpoint store.checkpoint with
    | none => rw [himp] at hrecBase; cases hrecBase
    | some baseRes =>
      rw [himp] at hrecBase hUncomp
      dsimp only at hrecBase hUncomp
      have happ := replayDeltasAux_append ri.schemaVersion ri.implDigest store.checkpoint.epoch
        ri.maxDeltaBytes ri.applyDelta store.deltas postDeltas hStoreComplete
        baseRes store.checkpoint.seq store.checkpoint.outbox recBase hrecBase
      unfold replayDeltas at hUncomp ⊢
      rw [happ] at hUncomp
      exact hUncomp
  -- Compacted recovery = rec0 followed by postDeltas
  have hCompTail :
      replayDeltas ri rec0.state store.checkpoint.epoch recBase.seq recBase.outbox postDeltas =
        .ok recComp := by
    have hcompEq : compacted =
        { checkpoint := ri.exportCheckpoint recBase.state store.checkpoint.epoch recBase.seq recBase.outbox
          deltas := [] } := by
      simp only [compactStore, hrecBase, Except.ok.injEq] at hcompactOk
      exact hcompactOk.symm
    have hcpSpec := href.export_spec recBase.state store.checkpoint.epoch recBase.seq recBase.outbox hinvBase
    unfold recoverStore at hrecComp0 hrecComp
    cases himp : ri.importCheckpoint compacted.checkpoint with
    | none => rw [himp] at hrecComp0; cases hrecComp0
    | some r0 =>
      rw [himp] at hrecComp0 hrecComp
      simp only [hcompEq, hcpSpec, replayDeltas, replayDeltasAux, Except.ok.injEq] at hrecComp0
      subst hrecComp0
      simpa [hcompEq, hcpSpec, replayDeltas] using hrecComp
  have ⟨hinvU, habsU, hseqU, houtU⟩ :=
    href.replay_commutes_with_abs postDeltas recBase.state store.checkpoint.epoch
      recBase.seq recBase.outbox recUncomp hinvBase hUncompTail
  have ⟨hinvC, habsC, hseqC, houtC⟩ :=
    href.replay_commutes_with_abs postDeltas rec0.state store.checkpoint.epoch
      recBase.seq recBase.outbox recComp hinv0 hCompTail
  refine ⟨hinvU, hinvC, ?_, ?_, ?_⟩
  · rw [habsC, habs0, ← habsU]
  · rw [hseqC, hseqU]
  · rw [houtC, houtU]

/-- Interrupted compaction safety (`interrupted_compaction_safe`):
    1. Pre-swap crash (with ANY uncommitted/partial/corrupt staged checkpoint): recovers
       identically to the old store (`recoverStore ri oldStore = .ok rec`).
    2. Post-swap crash (with empty log OR a single trailing truncated delta): recovers to a
       valid resident state with the EXACT same `ri.abs`, `seq`, and `outbox` as `rec`! -/
theorem interrupted_compaction_safe {LogState ResState DeltaPayload LogOp Eff : Type}
    {lm : LogicalMachine LogState LogOp Eff}
    {ri : ResidentImpl LogState ResState DeltaPayload LogOp Eff}
    (href : ResidentDeltaRefines lm ri)
    (oldStore : DurableLogStore DeltaPayload Eff)
    (hcpLogInv : ∀ s, lm.codec.decode oldStore.checkpoint.payload = some s → lm.logInv s)
    (rec : ReplayResult ResState Eff)
    (hrec : recoverStore ri oldStore = .ok rec) :
    -- (1) Pre-swap crash safety for ANY staged checkpoint (none, partial, or corrupt)
    (∀ stagedCp : Option (LogicalCheckpoint Eff),
      recoverCompactionCut ri (.preSwap oldStore stagedCp) = .ok rec) ∧
    -- (2) Post-swap crash safety (empty log OR trailing truncated record)
    (∃ compacted,
      compactStore ri oldStore = .ok compacted ∧
      (∀ postTail : List (DeltaRecord DeltaPayload Eff),
        (postTail = [] ∨ ∃ dTail, postTail = [dTail] ∧ dTail.completeRecord = false) →
        ∃ rec',
          recoverCompactionCut ri (.postSwap compacted.checkpoint postTail) = .ok rec' ∧
          ri.resInv rec'.state ∧
          ri.abs rec'.state = ri.abs rec.state ∧
          rec'.seq = rec.seq ∧
          rec'.outbox = rec.outbox)) := by
  refine ⟨fun _ => hrec, ?_⟩
  obtain ⟨compacted, rec0, hcompOk, hrec0, hinv0, habs0, hseq0, hout0⟩ :=
    href.compaction_preserves_abs oldStore hcpLogInv rec hrec
  refine ⟨compacted, hcompOk, ?_⟩
  intro postTail htail
  rcases htail with rfl | ⟨dTail, rfl, htrunc⟩
  · have hcompDeltas : compacted.deltas = [] := by
      simp only [compactStore, hrec, Except.ok.injEq] at hcompOk
      rw [← hcompOk]
    have hrecEq : recoverCompactionCut ri (.postSwap compacted.checkpoint []) =
        recoverStore ri compacted := by
      unfold recoverCompactionCut
      cases compacted with
      | mk cp ds =>
        dsimp only at hcompDeltas
        subst hcompDeltas
        rfl
    exact ⟨rec0, hrecEq.trans hrec0, hinv0, habs0, hseq0, hout0⟩
  · have hcompDeltas : compacted.deltas = [] := by
      simp only [compactStore, hrec, Except.ok.injEq] at hcompOk
      rw [← hcompOk]
    unfold recoverCompactionCut recoverStore
    unfold recoverStore at hrec0
    cases himp : ri.importCheckpoint compacted.checkpoint with
    | none => rw [himp] at hrec0; cases hrec0
    | some baseRes =>
      rw [himp] at hrec0
      simp only [hcompDeltas, replayDeltas, replayDeltasAux, Except.ok.injEq] at hrec0
      subst hrec0
      refine ⟨{ state := baseRes, seq := compacted.checkpoint.seq, outbox := compacted.checkpoint.outbox },
        ?_, hinv0, habs0, hseq0, hout0⟩
      dsimp only
      rw [himp]
      simp [replayDeltas, replayDeltasAux, htrunc]

end ResidentDeltaRefines

/-! ============================================================================
    4. Bounded Per-Update Delta Size & No-Full-Scan Law (`DeltaSizeBounded`)
    ============================================================================ -/

/-- Domain-independent `O(1)` delta size bound: every single-step delta byte encoding has
    length bounded by a constant `bound` strictly independent of logical state size `N`. -/
def DeltaSizeBounded {LogState Op : Type}
    (encodeDelta : LogState → Op → List UInt8) (bound : Nat) : Prop :=
  ∀ (s : LogState) (op : Op), (encodeDelta s op).length ≤ bound

/-- Fixed header byte width for a canonical keyed map delta:
    `schemaVersion` (4 B) + `epoch` (4 B) + `seq` (4 B) + `opTag` (1 B) = 13 bytes. -/
def MAP_DELTA_HEADER_BYTES : Nat := 13

/-- Single-key logical mutation on a keyed `BoundedMap`. -/
inductive MapDeltaOp (K V : Type) where
  | put (k : K) (v : V)
  | del (k : K)
  deriving DecidableEq, BEq, Repr

/-- Canonical fixed-width single-key map delta byte encoder (independent of map occupancy `N`). -/
def encodeMapDeltaBytes {K V : Type} (kc : WireCodec K) (vc : WireCodec V)
    (schemaVersion epoch seq : Nat) (op : MapDeltaOp K V) : List UInt8 :=
  let hdr := encodeU32LE schemaVersion ++ encodeU32LE epoch ++ encodeU32LE seq
  match op with
  | .put k v => hdr ++ [1] ++ kc.encode k ++ vc.encode v
  | .del k   => hdr ++ [2] ++ kc.encode k

/-- Canonical decoder for single-key map delta bytes. -/
def decodeMapDeltaBytes {K V : Type} (kc : WireCodec K) (vc : WireCodec V)
    (bs : List UInt8) : Option (Nat × Nat × Nat × MapDeltaOp K V) :=
  match decodeU32LEPrefix bs with
  | none => none
  | some (schemaVersion, bs1) =>
    match decodeU32LEPrefix bs1 with
    | none => none
    | some (epoch, bs2) =>
      match decodeU32LEPrefix bs2 with
      | none => none
      | some (seq, tag :: bs3) =>
        if tag == 1 then
          match kc.decodePrefix bs3 with
          | some (k, bs4) =>
            match vc.decodePrefix bs4 with
            | some (v, []) => some (schemaVersion, epoch, seq, .put k v)
            | _ => none
          | none => none
        else if tag == 2 then
          match kc.decodePrefix bs3 with
          | some (k, []) => some (schemaVersion, epoch, seq, .del k)
          | _ => none
        else
          none
      | some (_, []) => none

/-- Exact round-trip law for `encodeMapDeltaBytes` / `decodeMapDeltaBytes`. -/
theorem decodeMapDeltaBytes_encode {K V : Type} (kc : WireCodec K) (vc : WireCodec V)
    (schemaVersion epoch seq : Nat)
    (hsch : schemaVersion < 2 ^ 32) (hep : epoch < 2 ^ 32) (hseq : seq < 2 ^ 32)
    (op : MapDeltaOp K V) :
    decodeMapDeltaBytes kc vc (encodeMapDeltaBytes kc vc schemaVersion epoch seq op) =
      some (schemaVersion, epoch, seq, op) := by
  cases op with
  | put k v =>
    unfold encodeMapDeltaBytes decodeMapDeltaBytes
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [decodeU32LEPrefix_encode schemaVersion hsch]
    dsimp only
    rw [decodeU32LEPrefix_encode epoch hep]
    dsimp only
    rw [decodeU32LEPrefix_encode seq hseq]
    dsimp only
    rw [kc.roundTrip k (vc.encode v)]
    dsimp only
    have hv := vc.roundTrip v []
    rw [List.append_nil] at hv
    rw [hv]
    rfl
  | del k =>
    unfold encodeMapDeltaBytes decodeMapDeltaBytes
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [decodeU32LEPrefix_encode schemaVersion hsch]
    dsimp only
    rw [decodeU32LEPrefix_encode epoch hep]
    dsimp only
    rw [decodeU32LEPrefix_encode seq hseq]
    dsimp only
    have hk := kc.roundTrip k []
    rw [List.append_nil] at hk
    rw [hk]
    rfl

/-- `O(1)` byte-size upper bound for every single-key map delta, strictly independent of
    the map capacity `maxCap` and occupied map size `N`! -/
theorem mapDelta_size_bound {K V : Type} (kc : WireCodec K) (vc : WireCodec V)
    (schemaVersion epoch seq : Nat) (op : MapDeltaOp K V) :
    (encodeMapDeltaBytes kc vc schemaVersion epoch seq op).length ≤
      MAP_DELTA_HEADER_BYTES + kc.maxBytes + vc.maxBytes := by
  cases op with
  | put k v =>
    unfold encodeMapDeltaBytes MAP_DELTA_HEADER_BYTES
    simp only [List.length_append, encodeU32LE_length, List.length_cons, List.length_nil]
    have hk := kc.sizeBound k
    have hv := vc.sizeBound v
    omega
  | del k =>
    unfold encodeMapDeltaBytes MAP_DELTA_HEADER_BYTES
    simp only [List.length_append, encodeU32LE_length, List.length_cons, List.length_nil]
    have hk := kc.sizeBound k
    omega

/-- `DeltaSizeBounded` for any `BoundedMap K V ord maxCap` (covering 256, 4,096, and 65,536
    keys with the exact same constant ceiling `MAP_DELTA_HEADER_BYTES + kc.maxBytes + vc.maxBytes`). -/
theorem boundedMap_deltaSizeBounded {K V : Type} (kc : WireCodec K) (vc : WireCodec V)
    (ord : DecStrictOrder K) (maxCap schemaVersion epoch seq : Nat) :
    DeltaSizeBounded
      (fun (_ : BoundedMap K V ord maxCap) (op : MapDeltaOp K V) =>
        encodeMapDeltaBytes kc vc schemaVersion epoch seq op)
      (MAP_DELTA_HEADER_BYTES + kc.maxBytes + vc.maxBytes) :=
  fun _ op => mapDelta_size_bound kc vc schemaVersion epoch seq op

/-- Exact width theorem for `U64 → U64` single-key replacement deltas:
    always exactly `29` bytes (`13 B` header + `8 B` key + `8 B` value), regardless of
    whether the map holds 256, 4,096, or 65,536 occupied keys. -/
theorem mapDelta_u64_put_exact_bytes (schemaVersion epoch seq : Nat) (k v : U64) :
    (encodeMapDeltaBytes u64WireCodec u64WireCodec schemaVersion epoch seq (.put k v)).length = 29 := by
  unfold encodeMapDeltaBytes u64WireCodec
  simp [encodeU32LE_length, WrelaCore.Core.DataAndStreams.unpackWordLE_length]

/-- Exact encoded size of a canonical `BoundedMap U64 U64` full checkpoint:
    `4 + 16 * m.size` bytes (strictly linear in `m.size`, proving why incremental `29`-byte
    deltas eliminate full-state serialization on the ordinary update path). -/
theorem encodeMap_u64_exact_bytes {maxCap : Nat} (m : BoundedMap U64 U64 u64Order maxCap) :
    (BoundedMap.encodeMap u64WireCodec u64WireCodec m).length = 4 + 16 * m.size := by
  suffices ∀ xs : List (U64 × U64),
      (BoundedMap.encodePairs u64WireCodec u64WireCodec xs).length = 16 * xs.length by
    unfold BoundedMap.encodeMap BoundedMap.size
    rw [List.length_append, encodeU32LE_length, this m.entries]
  intro xs
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k, v⟩
    simp only [BoundedMap.encodePairs, List.length_append, List.length_cons, ih]
    have hk : (u64WireCodec.encode k).length = 8 := WrelaCore.Core.DataAndStreams.unpackWordLE_length k
    have hv : (u64WireCodec.encode v).length = 8 := WrelaCore.Core.DataAndStreams.unpackWordLE_length v
    omega

/-- Extensionality for `BoundedMap`: two canonical `BoundedMap`s with identical `lookup`
    behavior are structurally equal. -/
private theorem strictlySorted_eq_of_lookup_eq {K V : Type} (ord : DecStrictOrder K) :
    ∀ {xs ys : List (K × V)},
      StrictlySorted ord.lt xs →
      StrictlySorted ord.lt ys →
      (∀ k, BoundedMap.lookupEntries ord k xs = BoundedMap.lookupEntries ord k ys) →
      xs = ys
  | [], [], _, _, _ => rfl
  | (k, v) :: rest, [], _, _, hlu => by
    have h := hlu k
    simp [BoundedMap.lookupEntries, ord.irrefl] at h
  | [], (k, v) :: rest, _, _, hlu => by
    have h := hlu k
    simp [BoundedMap.lookupEntries, ord.irrefl] at h
  | (k1, v1) :: xs', (k2, v2) :: ys', hsx, hsy, hlu => by
    rcases ord.trichotomy k1 k2 with hlt | heq | hgt
    · have h := hlu k1
      simp [BoundedMap.lookupEntries, ord.irrefl, hlt] at h
    · subst heq
      have hv : v1 = v2 := by
        have h := hlu k1
        simp [BoundedMap.lookupEntries, ord.irrefl] at h
        exact h
      subst hv
      have hsx' : StrictlySorted ord.lt xs' := by
        cases xs' with | nil => trivial | cons _ _ => exact hsx.2
      have hsy' : StrictlySorted ord.lt ys' := by
        cases ys' with | nil => trivial | cons _ _ => exact hsy.2
      have hlu' : ∀ k, BoundedMap.lookupEntries ord k xs' = BoundedMap.lookupEntries ord k ys' := by
        intro k
        rcases ord.trichotomy k1 k with hgt1 | heq1 | hlt1
        · have h := hlu k
          simp [BoundedMap.lookupEntries, ord.asymm hgt1, hgt1] at h
          exact h
        · subst heq1
          have h1 : BoundedMap.lookupEntries ord k1 xs' = none := by
            cases xs' with
            | nil => rfl
            | cons p tl =>
              have hp : ord.lt k1 p.1 = true := strictlySorted_head_lt_mem ord hsx p (List.Mem.head _)
              simp [BoundedMap.lookupEntries, hp]
          have h2 : BoundedMap.lookupEntries ord k1 ys' = none := by
            cases ys' with
            | nil => rfl
            | cons p tl =>
              have hp : ord.lt k1 p.1 = true := strictlySorted_head_lt_mem ord hsy p (List.Mem.head _)
              simp [BoundedMap.lookupEntries, hp]
          rw [h1, h2]
        · have h1 : BoundedMap.lookupEntries ord k xs' = none := by
            cases xs' with
            | nil => rfl
            | cons p tl =>
              have hp : ord.lt k1 p.1 = true := strictlySorted_head_lt_mem ord hsx p (List.Mem.head _)
              have hkp : ord.lt k p.1 = true := ord.trans k k1 p.1 hlt1 hp
              simp [BoundedMap.lookupEntries, hkp]
          have h2 : BoundedMap.lookupEntries ord k ys' = none := by
            cases ys' with
            | nil => rfl
            | cons p tl =>
              have hp : ord.lt k1 p.1 = true := strictlySorted_head_lt_mem ord hsy p (List.Mem.head _)
              have hkp : ord.lt k p.1 = true := ord.trans k k1 p.1 hlt1 hp
              simp [BoundedMap.lookupEntries, hkp]
          rw [h1, h2]
      exact congrArg ((k1, v1) :: ·) (strictlySorted_eq_of_lookup_eq ord hsx' hsy' hlu')
    · have h := hlu k2
      simp [BoundedMap.lookupEntries, ord.irrefl, hgt] at h

theorem boundedMap_ext_of_lookup_eq {K V : Type} {ord : DecStrictOrder K} {maxCap : Nat}
    {m1 m2 : BoundedMap K V ord maxCap}
    (h : ∀ k, m1.lookup k = m2.lookup k) : m1 = m2 :=
  BoundedMap.ext (strictlySorted_eq_of_lookup_eq ord m1.sorted m2.sorted h)

/-! ============================================================================
    5. Secret Isolation During Compaction & Transfer (`ResidentSecretSafe`)
    ============================================================================ -/

/-- Partitioned resident state separating public state from `0600`-isolated `secretState`. -/
structure PartitionedState (PubRes SecState : Type) where
  pubState : PubRes
  secState : SecState
  deriving DecidableEq, BEq, Repr

/-- Full public-output surface of a secret-partitioned resident service across
    normal requests, outbox logging, delta emission, checkpoint export, and compaction. -/
structure PartitionedResidentOps (PubRes SecState In Reply DeltaPayload Eff : Type) where
  stepPubReply    : PartitionedState PubRes SecState → In → Reply
  stepPubOutbox   : PartitionedState PubRes SecState → In → List Eff
  stepPubDelta    : PartitionedState PubRes SecState → In → Nat → Nat → DeltaRecord DeltaPayload Eff
  exportPubCp     : PartitionedState PubRes SecState → Nat → Nat → List Eff → LogicalCheckpoint Eff
  compactPubFrame : PartitionedState PubRes SecState → List (DeltaRecord DeltaPayload Eff) →
                      Nat → Nat → List Eff → Except DeltaErr (LogicalCheckpoint Eff)

/-- Two-run secret isolation for resident state, deltas, checkpoints, compaction, and replies:
    varying `secState` while holding `pubState` and public inputs fixed produces byte-for-byte
    identical public replies, outbox logs, delta records, checkpoints, and compaction frames. -/
structure ResidentSecretSafe {PubRes SecState In Reply DeltaPayload Eff : Type}
    (pubInv : PubRes → Prop)
    (ops : PartitionedResidentOps PubRes SecState In Reply DeltaPayload Eff) : Prop where
  reply_ni      : ∀ (p : PubRes) (sec1 sec2 : SecState) (inp : In),
    pubInv p →
    ops.stepPubReply ⟨p, sec1⟩ inp = ops.stepPubReply ⟨p, sec2⟩ inp
  outbox_ni     : ∀ (p : PubRes) (sec1 sec2 : SecState) (inp : In),
    pubInv p →
    ops.stepPubOutbox ⟨p, sec1⟩ inp = ops.stepPubOutbox ⟨p, sec2⟩ inp
  delta_ni      : ∀ (p : PubRes) (sec1 sec2 : SecState) (inp : In) (epoch seq : Nat),
    pubInv p →
    ops.stepPubDelta ⟨p, sec1⟩ inp epoch seq = ops.stepPubDelta ⟨p, sec2⟩ inp epoch seq
  checkpoint_ni : ∀ (p : PubRes) (sec1 sec2 : SecState) (epoch seq : Nat) (outbox : List Eff),
    pubInv p →
    ops.exportPubCp ⟨p, sec1⟩ epoch seq outbox = ops.exportPubCp ⟨p, sec2⟩ epoch seq outbox
  compaction_ni : ∀ (p : PubRes) (sec1 sec2 : SecState)
      (deltas : List (DeltaRecord DeltaPayload Eff)) (epoch seq : Nat) (outbox : List Eff),
    pubInv p →
    ops.compactPubFrame ⟨p, sec1⟩ deltas epoch seq outbox =
      ops.compactPubFrame ⟨p, sec2⟩ deltas epoch seq outbox

namespace ResidentSecretSafe

/-- Constructive introduction rule: any service whose public reply, outbox, delta, checkpoint,
    and compaction paths depend strictly on `st.pubState` automatically satisfies
    `ResidentSecretSafe`. -/
def ofPubOnly {PubRes SecState In Reply DeltaPayload Eff : Type}
    (pubReply : PubRes → In → Reply)
    (pubOutbox : PubRes → In → List Eff)
    (pubDelta : PubRes → In → Nat → Nat → DeltaRecord DeltaPayload Eff)
    (pubCp : PubRes → Nat → Nat → List Eff → LogicalCheckpoint Eff)
    (pubCompact : PubRes → List (DeltaRecord DeltaPayload Eff) → Nat → Nat → List Eff →
      Except DeltaErr (LogicalCheckpoint Eff)) :
    PartitionedResidentOps PubRes SecState In Reply DeltaPayload Eff where
  stepPubReply    := fun st inp => pubReply st.pubState inp
  stepPubOutbox   := fun st inp => pubOutbox st.pubState inp
  stepPubDelta    := fun st inp ep sq => pubDelta st.pubState inp ep sq
  exportPubCp     := fun st ep sq ob => pubCp st.pubState ep sq ob
  compactPubFrame := fun st ds ep sq ob => pubCompact st.pubState ds ep sq ob

theorem ofPubOnly_safe {PubRes SecState In Reply DeltaPayload Eff : Type}
    (pubInv : PubRes → Prop)
    (pubReply : PubRes → In → Reply)
    (pubOutbox : PubRes → In → List Eff)
    (pubDelta : PubRes → In → Nat → Nat → DeltaRecord DeltaPayload Eff)
    (pubCp : PubRes → Nat → Nat → List Eff → LogicalCheckpoint Eff)
    (pubCompact : PubRes → List (DeltaRecord DeltaPayload Eff) → Nat → Nat → List Eff →
      Except DeltaErr (LogicalCheckpoint Eff)) :
    ResidentSecretSafe pubInv (ofPubOnly (SecState := SecState) pubReply pubOutbox pubDelta pubCp pubCompact) where
  reply_ni      := fun _ _ _ _ _ => rfl
  outbox_ni     := fun _ _ _ _ _ => rfl
  delta_ni      := fun _ _ _ _ _ _ _ => rfl
  checkpoint_ni := fun _ _ _ _ _ _ _ => rfl
  compaction_ni := fun _ _ _ _ _ _ _ _ => rfl

/-- Refutation helper: if varying `secState` changes the emitted compaction frame, then
    `ResidentSecretSafe` strictly fails. -/
theorem forbids_compaction_leak {PubRes SecState In Reply DeltaPayload Eff : Type}
    {pubInv : PubRes → Prop}
    {ops : PartitionedResidentOps PubRes SecState In Reply DeltaPayload Eff}
    {p : PubRes} {sec1 sec2 : SecState}
    {deltas : List (DeltaRecord DeltaPayload Eff)} {epoch seq : Nat} {outbox : List Eff}
    (hinv : pubInv p)
    (hdiff : ops.compactPubFrame ⟨p, sec1⟩ deltas epoch seq outbox ≠
             ops.compactPubFrame ⟨p, sec2⟩ deltas epoch seq outbox) :
    ¬ ResidentSecretSafe pubInv ops := by
  intro hsafe
  exact hdiff (hsafe.compaction_ni p sec1 sec2 deltas epoch seq outbox hinv)

/-- Refutation helper: if varying `secState` changes the emitted public checkpoint, then
    `ResidentSecretSafe` strictly fails. -/
theorem forbids_checkpoint_leak {PubRes SecState In Reply DeltaPayload Eff : Type}
    {pubInv : PubRes → Prop}
    {ops : PartitionedResidentOps PubRes SecState In Reply DeltaPayload Eff}
    {p : PubRes} {sec1 sec2 : SecState} {epoch seq : Nat} {outbox : List Eff}
    (hinv : pubInv p)
    (hdiff : ops.exportPubCp ⟨p, sec1⟩ epoch seq outbox ≠
             ops.exportPubCp ⟨p, sec2⟩ epoch seq outbox) :
    ¬ ResidentSecretSafe pubInv ops := by
  intro hsafe
  exact hdiff (hsafe.checkpoint_ni p sec1 sec2 epoch seq outbox hinv)

/-- Refutation helper: if varying `secState` changes the emitted public delta record, then
    `ResidentSecretSafe` strictly fails. -/
theorem forbids_delta_leak {PubRes SecState In Reply DeltaPayload Eff : Type}
    {pubInv : PubRes → Prop}
    {ops : PartitionedResidentOps PubRes SecState In Reply DeltaPayload Eff}
    {p : PubRes} {sec1 sec2 : SecState} {inp : In} {epoch seq : Nat}
    (hinv : pubInv p)
    (hdiff : ops.stepPubDelta ⟨p, sec1⟩ inp epoch seq ≠
             ops.stepPubDelta ⟨p, sec2⟩ inp epoch seq) :
    ¬ ResidentSecretSafe pubInv ops := by
  intro hsafe
  exact hdiff (hsafe.delta_ni p sec1 sec2 inp epoch seq hinv)

end ResidentSecretSafe

/-! ============================================================================
    6. Bridge to `WrelaCore.Core.Refinement.CrashRecoveryRefines`
    ============================================================================ -/

/-- Concrete runtime state combining live resident state with its durable checkpoint and
    committed delta log. -/
structure ResidentRuntimeState (ResState DeltaPayload Eff : Type) where
  resident   : ResState
  epoch      : Nat
  seq        : Nat
  outbox     : List Eff
  checkpoint : LogicalCheckpoint Eff
  deltas     : List (DeltaRecord DeltaPayload Eff)

/-- Abstract logical runtime state tracking logical state, epoch, sequence number, and
    pending outbox effects. -/
structure LogicalRuntimeState (LogState Eff : Type) where
  logical : LogState
  epoch   : Nat
  seq     : Nat
  outbox  : List Eff
  deriving DecidableEq, BEq, Repr

/-- Validated delta builder supplied by a concrete resident service to construct the next
    durable delta record for a logical operation `op`. -/
structure ValidDeltaBuilder {LogState ResState DeltaPayload LogOp Eff : Type}
    (lm : LogicalMachine LogState LogOp Eff)
    (ri : ResidentImpl LogState ResState DeltaPayload LogOp Eff) where
  mkDelta     : Nat → Nat → ResState → LogOp → DeltaRecord DeltaPayload Eff
  mkDelta_valid : ∀ epoch curSeq res op,
    ri.resInv res →
    DeltaValid ri.schemaVersion ri.implDigest epoch curSeq ri.maxDeltaBytes
      (mkDelta epoch curSeq res op)
  mkDelta_op  : ∀ epoch curSeq res op,
    ri.logicalOpOf (mkDelta epoch curSeq res op).deltaPayload = op
  mkDelta_eff : ∀ epoch curSeq res op,
    ri.resInv res →
    (mkDelta epoch curSeq res op).outboxEffects = lm.stepEffects (ri.abs res) op

/-- Invariant on concrete `ResidentRuntimeState`:
    1. Live resident state satisfies `ri.resInv`.
    2. Durable checkpoint has valid schema, checksum, matching epoch, and decodes to a valid
       `lm.logInv` state.
    3. Every committed delta in `deltas` is complete (`completeRecord = true`).
    4. Replaying `(checkpoint, deltas)` succeeds and agrees with `resident` on `ri.abs`,
       `seq`, and `outbox`. -/
def residentRuntimeInv {LogState ResState DeltaPayload LogOp Eff : Type}
    (lm : LogicalMachine LogState LogOp Eff)
    (ri : ResidentImpl LogState ResState DeltaPayload LogOp Eff)
    (sc : ResidentRuntimeState ResState DeltaPayload Eff) : Prop :=
  ri.resInv sc.resident ∧
  sc.checkpoint.schemaVersion = lm.codec.schemaVersion ∧
  sc.checkpoint.checksumOk = true ∧
  sc.checkpoint.epoch = sc.epoch ∧
  (∀ s, lm.codec.decode sc.checkpoint.payload = some s → lm.logInv s) ∧
  (∀ d ∈ sc.deltas, d.completeRecord = true) ∧
  ∃ rec,
    recoverStore ri { checkpoint := sc.checkpoint, deltas := sc.deltas } = .ok rec ∧
    ri.resInv rec.state ∧
    ri.abs rec.state = ri.abs sc.resident ∧
    rec.seq = sc.seq ∧
    rec.outbox = sc.outbox

/-- Abstraction relation connecting concrete `ResidentRuntimeState` to abstract
    `LogicalRuntimeState`. -/
def residentRuntimeRel {LogState ResState DeltaPayload LogOp Eff : Type}
    (ri : ResidentImpl LogState ResState DeltaPayload LogOp Eff)
    (sc : ResidentRuntimeState ResState DeltaPayload Eff)
    (sa : LogicalRuntimeState LogState Eff) : Prop :=
  ri.abs sc.resident = sa.logical ∧
  sc.epoch = sa.epoch ∧
  sc.seq = sa.seq ∧
  sc.outbox = sa.outbox

/-- Abstract `TransitionContract` over `LogicalRuntimeState`. -/
def logicalRuntimeContract {LogState LogOp Eff : Type}
    (lm : LogicalMachine LogState LogOp Eff) (initEpoch : Nat) :
    TransitionContract (LogicalRuntimeState LogState Eff) LogOp Unit Empty Eff where
  init   := fun sa =>
    sa = { logical := lm.initLog, epoch := initEpoch, seq := 0, outbox := [] }
  dom    := fun _ _ => True
  accept := fun _ _ => True
  step   := fun sa op sa' out effs =>
    let eff := lm.stepEffects sa.logical op
    sa' = { logical := lm.applyLogicalStep sa.logical op
            epoch   := sa.epoch
            seq     := sa.seq + 1
            outbox  := sa.outbox ++ eff } ∧
    out = .ok () ∧
    effs = eff
  inv    := fun sa => lm.logInv sa.logical

/-- Concrete `TransitionContract` over `ResidentRuntimeState`, appending validated deltas
    per logical operation. -/
def residentRuntimeContract {LogState ResState DeltaPayload LogOp Eff : Type}
    (lm : LogicalMachine LogState LogOp Eff)
    (ri : ResidentImpl LogState ResState DeltaPayload LogOp Eff)
    (builder : ValidDeltaBuilder lm ri)
    (initEpoch : Nat) :
    TransitionContract (ResidentRuntimeState ResState DeltaPayload Eff) LogOp Unit Empty Eff where
  init   := fun sc =>
    sc = { resident   := ri.initRes
           epoch      := initEpoch
           seq        := 0
           outbox     := []
           checkpoint := ri.exportCheckpoint ri.initRes initEpoch 0 []
           deltas     := [] }
  dom    := fun _ _ => True
  accept := fun _ _ => True
  step   := fun sc op sc' out effs =>
    let d := builder.mkDelta sc.epoch sc.seq sc.resident op
    sc' = { resident   := ri.applyDelta sc.resident d
            epoch      := sc.epoch
            seq        := sc.seq + 1
            outbox     := sc.outbox ++ d.outboxEffects
            checkpoint := sc.checkpoint
            deltas     := sc.deltas ++ [d] } ∧
    out = .ok () ∧
    effs = d.outboxEffects
  inv    := residentRuntimeInv lm ri

/-- Admissible crash cuts for a concrete `ResidentRuntimeState`:
    1. Clean durable store `(checkpoint, deltas)`
    2. Trailing truncated partial record `(checkpoint, deltas ++ [dTail])` with `dTail.completeRecord = false`
    3. Post-compaction checkpoint `(compacted.checkpoint, [])`
    4. Post-compaction checkpoint with trailing truncated record `(compacted.checkpoint, [dTail])`. -/
def residentCrashCut {LogState ResState DeltaPayload LogOp Eff : Type}
    (ri : ResidentImpl LogState ResState DeltaPayload LogOp Eff)
    (sc : ResidentRuntimeState ResState DeltaPayload Eff)
    (dC : DurableLogStore DeltaPayload Eff) : Prop :=
  dC = { checkpoint := sc.checkpoint, deltas := sc.deltas } ∨
  (∃ dTail, dTail.completeRecord = false ∧
    dC = { checkpoint := sc.checkpoint, deltas := sc.deltas ++ [dTail] }) ∨
  (∃ compacted,
    compactStore ri { checkpoint := sc.checkpoint, deltas := sc.deltas } = .ok compacted ∧
    (dC = compacted ∨
      ∃ dTail, dTail.completeRecord = false ∧
        dC = { checkpoint := compacted.checkpoint, deltas := [dTail] }))

/-- Concrete `DurableSystem` for a resident delta-logged service. -/
def residentDurableSystem {LogState ResState DeltaPayload LogOp Eff : Type}
    (ri : ResidentImpl LogState ResState DeltaPayload LogOp Eff) :
    DurableSystem
      (ResidentRuntimeState ResState DeltaPayload Eff)
      (DurableLogStore DeltaPayload Eff)
      (LogState × Nat × Nat)
      (List Eff) where
  durableOf := fun sc => { checkpoint := sc.checkpoint, deltas := sc.deltas }
  ackOf     := fun sc => (ri.abs sc.resident, sc.epoch, sc.seq)
  outboxOf  := fun sc => sc.outbox
  crashCut  := residentCrashCut ri
  recover   := fun dC =>
    match recoverStore ri dC with
    | .ok rec =>
      { resident   := rec.state
        epoch      := dC.checkpoint.epoch
        seq        := rec.seq
        outbox     := rec.outbox
        checkpoint := dC.checkpoint
        deltas     := stripTruncatedTail dC.deltas }
    | .error _ =>
      { resident   := ri.initRes
        epoch      := 0
        seq        := 0
        outbox     := []
        checkpoint := ri.exportCheckpoint ri.initRes 0 0 []
        deltas     := [] }

/-- Abstract `DurableSystem` for `LogicalRuntimeState`. -/
def logicalDurableSystem {LogState Eff : Type} :
    DurableSystem
      (LogicalRuntimeState LogState Eff)
      (LogicalRuntimeState LogState Eff)
      (LogState × Nat × Nat)
      (List Eff) where
  durableOf := id
  ackOf     := fun sa => (sa.logical, sa.epoch, sa.seq)
  outboxOf  := fun sa => sa.outbox
  crashCut  := fun sa dA => dA = sa
  recover   := id

/-- Helper: every admissible crash cut of a valid `ResidentRuntimeState` recovers to a
    valid `ResidentRuntimeState` preserving `ri.abs`, `epoch`, `seq`, and `outbox`. -/
private theorem residentCrashCut_recover_ok {LogState ResState DeltaPayload LogOp Eff : Type}
    {lm : LogicalMachine LogState LogOp Eff}
    {ri : ResidentImpl LogState ResState DeltaPayload LogOp Eff}
    (href : ResidentDeltaRefines lm ri)
    {sc : ResidentRuntimeState ResState DeltaPayload Eff}
    {dC : DurableLogStore DeltaPayload Eff}
    (hinv : residentRuntimeInv lm ri sc)
    (hcut : residentCrashCut ri sc dC) :
    let sc' := (residentDurableSystem ri).recover dC
    residentRuntimeInv lm ri sc' ∧
    ri.abs sc'.resident = ri.abs sc.resident ∧
    sc'.epoch = sc.epoch ∧
    sc'.seq = sc.seq ∧
    sc'.outbox = sc.outbox := by
  obtain ⟨hresInv, hsch, hck, hep, hcpLog, hcompDs, rec0, hrec0, hinvRec0, habsRec0, hseq0, hout0⟩ := hinv
  rcases hcut with hdC | ⟨dTail, htrunc, hdC⟩ | ⟨compacted, hcompactOk, hdC | ⟨dTail, htrunc, hdC⟩⟩
  · -- Case 1: Clean durable cut
    subst hdC
    dsimp only [residentDurableSystem]
    rw [hrec0]
    have hstrip : stripTruncatedTail sc.deltas = sc.deltas :=
      stripTruncatedTail_of_all_complete hcompDs
    refine ⟨⟨hinvRec0, hsch, hck, rfl, hcpLog, ?_, rec0, ?_, hinvRec0, rfl, rfl, rfl⟩,
      habsRec0, hep, hseq0, hout0⟩
    · rw [hstrip]; exact hcompDs
    · rw [hstrip]; exact hrec0
  · -- Case 2: Trailing truncated partial record cut
    subst hdC
    have hrecTrunc :
        recoverStore ri { checkpoint := sc.checkpoint, deltas := sc.deltas ++ [dTail] } = .ok rec0 := by
      unfold recoverStore at hrec0 ⊢
      cases himp : ri.importCheckpoint sc.checkpoint with
      | none => rw [himp] at hrec0; cases hrec0
      | some baseRes =>
        rw [himp] at hrec0
        exact replayDeltasAux_discards_truncated_tail ri.schemaVersion ri.implDigest
          sc.checkpoint.epoch ri.maxDeltaBytes ri.applyDelta sc.deltas hcompDs dTail htrunc
          baseRes sc.checkpoint.seq sc.checkpoint.outbox rec0 hrec0
    dsimp only [residentDurableSystem]
    rw [hrecTrunc]
    have hstrip : stripTruncatedTail (sc.deltas ++ [dTail]) = sc.deltas :=
      stripTruncatedTail_append_truncated sc.deltas dTail htrunc
    refine ⟨⟨hinvRec0, hsch, hck, rfl, hcpLog, ?_, rec0, ?_, hinvRec0, rfl, rfl, rfl⟩,
      habsRec0, hep, hseq0, hout0⟩
    · rw [hstrip]; exact hcompDs
    · rw [hstrip]; exact hrec0
  · -- Case 3: Post-compaction cut (empty delta log)
    subst dC
    obtain ⟨comp', rec', hcompOk', hrec', hinvRec', habsRec', hseq', hout'⟩ :=
      href.compaction_preserves_abs { checkpoint := sc.checkpoint, deltas := sc.deltas } hcpLog rec0 hrec0
    rw [hcompactOk] at hcompOk'
    cases hcompOk'
    have hcompStruct : compacted =
        { checkpoint := ri.exportCheckpoint rec0.state sc.checkpoint.epoch rec0.seq rec0.outbox
          deltas := [] } := by
      simp only [compactStore, hrec0, Except.ok.injEq] at hcompactOk
      exact hcompactOk.symm
    have hcpExp := href.export_spec rec0.state sc.checkpoint.epoch rec0.seq rec0.outbox hinvRec0
    have hcpSch : compacted.checkpoint.schemaVersion = lm.codec.schemaVersion := by
      rw [hcompStruct, hcpExp]
    have hcpCk : compacted.checkpoint.checksumOk = true := by
      rw [hcompStruct, hcpExp]
    have hcpEp : compacted.checkpoint.epoch = sc.epoch := by
      rw [hcompStruct, hcpExp]; exact hep
    have hcpDecInv : ∀ s, lm.codec.decode compacted.checkpoint.payload = some s → lm.logInv s := by
      intro s hs
      rw [hcompStruct, hcpExp] at hs
      simp only [lm.codec.roundTrip, Option.some.injEq] at hs
      subst hs
      exact href.abs_inv rec0.state hinvRec0
    have hdsNil : compacted.deltas = [] := by rw [hcompStruct]
    dsimp only [residentDurableSystem]
    rw [hrec']
    have hstrip : stripTruncatedTail compacted.deltas = [] := by rw [hdsNil]; rfl
    refine ⟨⟨hinvRec', hcpSch, hcpCk, rfl, hcpDecInv, ?_, rec', ?_, hinvRec', rfl, rfl, rfl⟩,
      habsRec'.trans habsRec0, hcpEp, hseq'.trans hseq0, hout'.trans hout0⟩
    · rw [hstrip]; intro d hd; cases hd
    · rw [hstrip, ← hdsNil]; exact hrec'
  · -- Case 4: Post-compaction cut with trailing truncated partial record
    subst hdC
    obtain ⟨comp', rec', hcompOk', hrec', hinvRec', habsRec', hseq', hout'⟩ :=
      href.compaction_preserves_abs { checkpoint := sc.checkpoint, deltas := sc.deltas } hcpLog rec0 hrec0
    rw [hcompactOk] at hcompOk'
    cases hcompOk'
    have hcompStruct : compacted =
        { checkpoint := ri.exportCheckpoint rec0.state sc.checkpoint.epoch rec0.seq rec0.outbox
          deltas := [] } := by
      simp only [compactStore, hrec0, Except.ok.injEq] at hcompactOk
      exact hcompactOk.symm
    have hcpExp := href.export_spec rec0.state sc.checkpoint.epoch rec0.seq rec0.outbox hinvRec0
    have hcpSch : compacted.checkpoint.schemaVersion = lm.codec.schemaVersion := by
      rw [hcompStruct, hcpExp]
    have hcpCk : compacted.checkpoint.checksumOk = true := by
      rw [hcompStruct, hcpExp]
    have hcpEp : compacted.checkpoint.epoch = sc.epoch := by
      rw [hcompStruct, hcpExp]; exact hep
    have hcpDecInv : ∀ s, lm.codec.decode compacted.checkpoint.payload = some s → lm.logInv s := by
      intro s hs
      rw [hcompStruct, hcpExp] at hs
      simp only [lm.codec.roundTrip, Option.some.injEq] at hs
      subst hs
      exact href.abs_inv rec0.state hinvRec0
    have hdsNil : compacted.deltas = [] := by rw [hcompStruct]
    have hrecTail :
        recoverStore ri { checkpoint := compacted.checkpoint, deltas := [dTail] } = .ok rec' := by
      unfold recoverStore at hrec' ⊢
      cases himp : ri.importCheckpoint compacted.checkpoint with
      | none => rw [himp] at hrec'; cases hrec'
      | some baseRes =>
        rw [himp] at hrec'
        simp only [hdsNil, replayDeltas, replayDeltasAux] at hrec' ⊢
        simp [htrunc, hrec']
    dsimp only [residentDurableSystem]
    rw [hrecTail]
    have hstrip : stripTruncatedTail [dTail] = [] := by simp [stripTruncatedTail, htrunc]
    refine ⟨⟨hinvRec', hcpSch, hcpCk, rfl, hcpDecInv, ?_, rec', ?_, hinvRec', rfl, rfl, rfl⟩,
      habsRec'.trans habsRec0, hcpEp, hseq'.trans hseq0, hout'.trans hout0⟩
    · rw [hstrip]; intro d hd; cases hd
    · rw [hstrip, ← hdsNil]; exact hrec'

/-- Concrete `residentRuntimeContract` preserves `residentRuntimeInv` from `init` across
    every delta step. -/
theorem residentRuntimeContract_invPreserved
    {LogState ResState DeltaPayload LogOp Eff : Type}
    {lm : LogicalMachine LogState LogOp Eff}
    {ri : ResidentImpl LogState ResState DeltaPayload LogOp Eff}
    (href : ResidentDeltaRefines lm ri)
    (builder : ValidDeltaBuilder lm ri)
    (initEpoch : Nat) :
    InvPreserved (residentRuntimeContract lm ri builder initEpoch) := by
  constructor
  · intro sc hinit
    subst hinit
    have hcpExp := href.export_spec ri.initRes initEpoch 0 [] href.init_inv
    obtain ⟨res', himp', hinv', habs'⟩ :=
      href.checkpoint_roundtrip_abs ri.initRes href.init_inv initEpoch 0 []
    refine ⟨href.init_inv, ?_, ?_, ?_, ?_, ?_,
      { state := res', seq := 0, outbox := [] }, ?_, hinv', habs', rfl, rfl⟩
    · simp [hcpExp]
    · simp [hcpExp]
    · simp [hcpExp]
    · intro s hs
      simp only [hcpExp, lm.codec.roundTrip, Option.some.injEq] at hs
      subst hs
      exact href.abs_inv ri.initRes href.init_inv
    · intro d hd; cases hd
    · unfold recoverStore
      rw [himp']
      simp [hcpExp, replayDeltas, replayDeltasAux]
  · intro sc op sc' out effs hinv _ hstep
    obtain ⟨rfl, rfl, rfl⟩ := hstep
    obtain ⟨hresInv, hsch, hck, hep, hcpLog, hcompDs, rec0, hrec0, hinvRec0, habsRec0, hseq0, hout0⟩ := hinv
    let d := builder.mkDelta sc.epoch sc.seq sc.resident op
    have hdv : DeltaValid ri.schemaVersion ri.implDigest sc.epoch sc.seq ri.maxDeltaBytes d :=
      builder.mkDelta_valid sc.epoch sc.seq sc.resident op hresInv
    have hresInv' : ri.resInv (ri.applyDelta sc.resident d) :=
      href.delta_inv sc.resident sc.epoch sc.seq d hresInv hdv
    have hdvRec : DeltaValid ri.schemaVersion ri.implDigest sc.checkpoint.epoch rec0.seq ri.maxDeltaBytes d := by
      rw [hep, hseq0]; exact hdv
    have hvalOk :
        validateDelta ri.schemaVersion ri.implDigest sc.checkpoint.epoch rec0.seq ri.maxDeltaBytes d = .ok () :=
      (validateDelta_ok_iff _ _ _ _ _ d).mpr hdvRec
    have hrecNext :
        recoverStore ri { checkpoint := sc.checkpoint, deltas := sc.deltas ++ [d] } =
          .ok { state := ri.applyDelta rec0.state d
                seq := d.seq
                outbox := rec0.outbox ++ d.outboxEffects } := by
      unfold recoverStore at hrec0 ⊢
      cases himp : ri.importCheckpoint sc.checkpoint with
      | none => rw [himp] at hrec0; cases hrec0
      | some baseRes =>
        rw [himp] at hrec0
        dsimp only at hrec0 ⊢
        have happ := replayDeltasAux_append ri.schemaVersion ri.implDigest sc.checkpoint.epoch
          ri.maxDeltaBytes ri.applyDelta sc.deltas [d] hcompDs
          baseRes sc.checkpoint.seq sc.checkpoint.outbox rec0 hrec0
        unfold replayDeltas at happ ⊢
        rw [happ]
        simp [replayDeltasAux, hdv.2.2.2.2.2.1, hvalOk]
    have hinvRecNext : ri.resInv (ri.applyDelta rec0.state d) :=
      href.delta_inv rec0.state sc.checkpoint.epoch rec0.seq d hinvRec0 hdvRec
    have habsRecNext :
        ri.abs (ri.applyDelta rec0.state d) = ri.abs (ri.applyDelta sc.resident d) := by
      rw [href.delta_commutes_with_abs rec0.state sc.checkpoint.epoch rec0.seq d hinvRec0 hdvRec,
          href.delta_commutes_with_abs sc.resident sc.epoch sc.seq d hresInv hdv,
          habsRec0]
    refine ⟨hresInv', hsch, hck, hep, hcpLog, ?_,
      { state := ri.applyDelta rec0.state d
        seq := d.seq
        outbox := rec0.outbox ++ d.outboxEffects },
      hrecNext, hinvRecNext, habsRecNext, hdv.2.2.2.1, by rw [hout0]⟩
    intro x hx
    rcases List.mem_append.mp hx with hx1 | hx2
    · exact hcompDs x hx1
    · simp only [List.mem_singleton] at hx2
      subst hx2
      exact hdv.2.2.2.2.2.1

/-- Flagship bridge theorem (`residentDelta_to_crashRecoveryRefines`):
    lifts ANY `ResidentDeltaRefines` implementation with a `ValidDeltaBuilder` directly into
    `WrelaCore.Core.Refinement.CrashRecoveryRefines` covering clean cuts, truncated trailing
    delta cuts, post-compaction cuts, and post-compaction truncated cuts! -/
theorem residentDelta_to_crashRecoveryRefines
    {LogState ResState DeltaPayload LogOp Eff : Type}
    {lm : LogicalMachine LogState LogOp Eff}
    {ri : ResidentImpl LogState ResState DeltaPayload LogOp Eff}
    (href : ResidentDeltaRefines lm ri)
    (builder : ValidDeltaBuilder lm ri)
    (initEpoch : Nat) :
    CrashRecoveryRefines
      (residentRuntimeRel ri)
      (residentRuntimeContract lm ri builder initEpoch)
      (logicalRuntimeContract lm initEpoch)
      (residentDurableSystem ri)
      logicalDurableSystem where
  refines := {
    init_sim := by
      intro sc hinit
      subst hinit
      exact ⟨{ logical := lm.initLog, epoch := initEpoch, seq := 0, outbox := [] },
        rfl, href.init_abs, rfl, rfl, rfl⟩
    dom_preserve := fun _ _ _ _ _ _ _ => trivial
    accept_preserve := fun _ _ _ _ _ _ _ => Iff.rfl
    step_sim := by
      intro sc sa op sc' out effs ⟨habs, hep, hseq, hout⟩ hinvC _ _ hstep
      obtain ⟨rfl, rfl, rfl⟩ := hstep
      have hresInv : ri.resInv sc.resident := hinvC.1
      let d := builder.mkDelta sc.epoch sc.seq sc.resident op
      have hdv := builder.mkDelta_valid sc.epoch sc.seq sc.resident op hresInv
      have hop := builder.mkDelta_op sc.epoch sc.seq sc.resident op
      have heff := builder.mkDelta_eff sc.epoch sc.seq sc.resident op hresInv
      have habs' : ri.abs (ri.applyDelta sc.resident d) = lm.applyLogicalStep sa.logical op := by
        rw [href.delta_commutes_with_abs sc.resident sc.epoch sc.seq d hresInv hdv, hop, habs]
      have heff' : d.outboxEffects = lm.stepEffects sa.logical op := by
        rw [heff, habs]
      exact ⟨{ logical := lm.applyLogicalStep sa.logical op
               epoch   := sa.epoch
               seq     := sa.seq + 1
               outbox  := sa.outbox ++ lm.stepEffects sa.logical op },
        ⟨rfl, rfl, heff'⟩,
        ⟨habs', hep, congrArg Nat.succ hseq, by rw [hout, heff']⟩⟩
  }
  durable_agree := by
    intro sc sa ⟨habs, hep, hseq, hout⟩ _ _
    exact ⟨by simp [residentDurableSystem, logicalDurableSystem, habs, hep, hseq],
           by simp [residentDurableSystem, logicalDurableSystem, hout]⟩
  clean_cut_admissible_c := fun _ _ => Or.inl rfl
  clean_cut_admissible_a := fun _ _ => rfl
  crash_cut_valid := fun _ _ hinv hcut =>
    (residentCrashCut_recover_ok href hinv hcut).1
  recover_sim := by
    intro sc sa dC ⟨habs, hep, hseq, hout⟩ hinvC hinvA hcut
    obtain ⟨hinvRec, habsRec, hepRec, hseqRec, houtRec⟩ :=
      residentCrashCut_recover_ok href hinvC hcut
    exact ⟨sa, rfl, hinvRec, hinvA,
      ⟨habsRec.trans habs, hepRec.trans hep, hseqRec.trans hseq, houtRec.trans hout⟩,
      by
        change (ri.abs ((residentDurableSystem ri).recover dC).resident,
                ((residentDurableSystem ri).recover dC).epoch,
                ((residentDurableSystem ri).recover dC).seq) =
               (ri.abs sc.resident, sc.epoch, sc.seq)
        rw [habsRec, hepRec, hseqRec],
      by
        change ((residentDurableSystem ri).recover dC).outbox = sc.outbox
        exact houtRec,
      rfl, rfl⟩

end WrelaCore.Core.ResidentDelta
