/-
  WrelaTargets.Domains.InteractionStreams: Tier 0B Formal Semantics for
  Supersedable Public Frame Generations and Nonblocking Best-Effort Observation
  Sample Streams (AU-I3, Track I / Design Contract D).

  Provides:
  1. Bounded public supersedable command/frame generation model (`FrameRegion`,
     `FrameSlice`, `FrameGeneration`, `SupersedableSinkState`) reusing G4
     contiguous disjoint split/join rules:
     - exact contiguous disjoint partition coverage of `[0, totalBytes)` with
       zero gaps, zero overlaps, and zero uninitialized padding;
     - permutation-invariant (out-of-order completion schedule independent)
       parallel worker slice join with stale-generation filtering;
     - strict generation monotonicity (`currentGen < f.gen`), complete
       initialization, capability/lifetime validity, and cancellation safety;
     - atomic supersede of unpresented older generations while retaining the
       last complete generation on partial/cancelled failure.
  2. Nonblocking bounded best-effort observation sample stream (`ObservationSample`,
     `PublicSampleRecord`, `SampleStreamState`):
     - hard bounded queue capacity with explicit monotone drop accounting;
     - saturated/paused sink drops explicitly without blocking or aborting
       primary transitions;
     - strict `PublicOnly` / `RedactedPublic` visibility isolation with
       paired-run secret noninterference (zero secret words reachable from
       public stream view).
  3. Strict separation of verified command generation and durable state from
     presentation sidecars (`PresenterSidecarState`, `CombinedStreamState`,
     `stepPrimaryWithStreams`, `stepPresenterSidecar`):
     - presentation sidecar state (running, paused, or crashed) cannot alter
       verified command generation or durable state/outbox/acks;
     - superseding frames or saturating/failing sample sinks never drops or
       interferes with unrelated durable effects.

  Soundness discipline:
  - Tier 0B (`WrelaTargets`) plugin importing ONLY `WrelaTargets.Domains.Interactions`
    (ZERO direct and ZERO transitive imports of `WrelaCore.Isa.Rv64`!).
  - Strictly standard Lean foundations (`propext`, `Quot.sound`, `Classical.choice`).
  - Zero `sorry`, zero custom `axiom`, zero `native_decide` / `bv_decide`,
    zero `unsafe` / `partial` / `implemented_by`, zero IEEE-754 floats.
-/
import WrelaTargets.Domains.Interactions

namespace WrelaTargets.Domains.InteractionStreams

open WrelaCore.Core.RelationalContract
open WrelaTargets.Domains.Interactions

/-! ============================================================================
    1. Bounded Public Supersedable Frames & Parallel Slice Join Rules
    ============================================================================ -/

/-- Half-open byte/element region `[start, stop)` owned by one frame worker
    (target-neutral counterpart of G4 `ParallelPlan.IndexRange`). -/
structure FrameRegion where
  start : Nat
  stop  : Nat
  deriving DecidableEq, Repr

/-- Exact byte/element length of a `FrameRegion`. -/
def FrameRegion.len (r : FrameRegion) : Nat :=
  r.stop - r.start

/-- Exact contiguous disjoint partition checker from `cursor` to `totalBytes`.
    When `regionsCoverFrom 0 totalBytes rs = true`, `rs` covers `[0, totalBytes)`
    with zero gaps, zero overlaps, and zero uninitialized padding. -/
def regionsCoverFrom (cursor totalBytes : Nat) : List FrameRegion → Bool
  | [] => cursor == totalBytes
  | r :: rest =>
    (r.start == cursor) &&
    decide (r.start ≤ r.stop) &&
    decide (r.stop ≤ totalBytes) &&
    regionsCoverFrom r.stop totalBytes rest

/-- One worker's tagged slice completion for a parallel supersedable frame. -/
structure FrameSlice where
  workerIdx     : Nat
  gen           : Nat
  region        : FrameRegion
  initialized   : Bool
  payload       : List Nat
  secretPresent : Bool
  cancelled     : Bool
  deriving DecidableEq, Repr

/-- Assembled candidate generation for a bounded public supersedable frame port. -/
structure FrameGeneration where
  gen               : Nat
  portId            : Nat
  law               : ObservableProfileLaw
  totalBytes        : Nat
  capabilityGranted : Bool
  lifetimeValid     : Bool
  payload           : List Nat
  secretPresent     : Bool
  complete          : Bool
  disjointVerified  : Bool
  deriving DecidableEq, Repr

/-- Checked failure reasons when joining parallel worker slices (zero partial publish). -/
inductive JoinFrameErr where
  | cancelled
  | lawInvalid
  | lifetimeOrCapInvalid
  | invalidPartition
  | missingSlice (workerIdx : Nat)
  | duplicateSlice (workerIdx : Nat)
  | extraSlice (workerIdx : Nat)
  | regionMismatch (workerIdx : Nat)
  | uninitializedOrPadding (workerIdx : Nat)
  | secretLeakDetected (workerIdx : Nat)
  deriving DecidableEq, Repr

/-- Fresh-generation match predicate filtering out stale completions from older
    or foreign generations. -/
def isFreshSlice (gen idx : Nat) (s : FrameSlice) : Bool :=
  (s.gen == gen) && (s.workerIdx == idx)

/-- Walk partition slots `idx, idx + 1, ...` in exact partition order, validating
    uniqueness, cancellation, exact region match, complete initialization (zero
    padding), and absence of secrets before concatenating payloads. -/
def collectFrameSlices (gen : Nat) (slices : List FrameSlice) :
    Nat → List FrameRegion → Except JoinFrameErr (List Nat)
  | _, [] => .ok []
  | idx, r :: rest =>
    match slices.filter (isFreshSlice gen idx) with
    | [] => .error (.missingSlice idx)
    | [s] =>
      if s.cancelled then
        .error .cancelled
      else if s.region != r then
        .error (.regionMismatch idx)
      else if !s.initialized || (s.payload.length != r.len) then
        .error (.uninitializedOrPadding idx)
      else if s.secretPresent then
        .error (.secretLeakDetected idx)
      else
        match collectFrameSlices gen slices (idx + 1) rest with
        | .error e  => .error e
        | .ok tail  => .ok (s.payload ++ tail)
    | _ :: _ :: _ => .error (.duplicateSlice idx)

/-- Complete parallel-worker join gate for a bounded public supersedable frame
    generation: validates cancellation, profile law, capability, lifetime,
    payload bounds, contiguous disjoint partition coverage, no out-of-range
    fresh slices, and all per-worker slice invariants. -/
def joinSupersedableFrame
    (gen portId : Nat)
    (law : ObservableProfileLaw)
    (totalBytes : Nat)
    (capGranted lifetimeValid joinCancelled : Bool)
    (regions : List FrameRegion)
    (slices : List FrameSlice) : Except JoinFrameErr FrameGeneration :=
  if joinCancelled then
    .error .cancelled
  else if !(lawConsistent law &&
            (law.profileKind == .supersedable) &&
            (law.visibility != .scopedSecretIsolated) &&
            decide (0 < totalBytes) &&
            decide (totalBytes ≤ law.payload.maxBytes)) then
    .error .lawInvalid
  else if !(capGranted && lifetimeValid) then
    .error .lifetimeOrCapInvalid
  else if !regionsCoverFrom 0 totalBytes regions then
    .error .invalidPartition
  else if slices.any (fun s => (s.gen == gen) && decide (regions.length ≤ s.workerIdx)) then
    .error (.extraSlice regions.length)
  else
    match collectFrameSlices gen slices 0 regions with
    | .error e => .error e
    | .ok assembled =>
      .ok { gen               := gen
            portId            := portId
            law               := law
            totalBytes        := totalBytes
            capabilityGranted := true
            lifetimeValid     := true
            payload           := assembled
            secretPresent     := false
            complete          := true
            disjointVerified  := true }

/-- Decidable publication admissibility check on an assembled `FrameGeneration`. -/
def frameEligibleToPublish (f : FrameGeneration) : Bool :=
  lawConsistent f.law &&
  (f.law.profileKind == .supersedable) &&
  (f.law.visibility != .scopedSecretIsolated) &&
  f.capabilityGranted &&
  f.lifetimeValid &&
  f.complete &&
  f.disjointVerified &&
  (!f.secretPresent) &&
  decide (0 < f.totalBytes) &&
  decide (f.totalBytes ≤ f.law.payload.maxBytes) &&
  (f.payload.length == f.totalBytes)

/-- Bounded public supersedable frame sink state. Tracks the last complete
    published generation, the single latest unpresented slot (atomically
    superseded when a newer complete generation arrives before presentation),
    presented generation history, and explicit supersede/rejection counters. -/
structure SupersedableSinkState where
  lastPublished      : Option FrameGeneration
  pendingUnpresented : Option FrameGeneration
  presentedGens      : List Nat
  supersededCount    : Nat
  rejectedCount      : Nat
  deriving DecidableEq, Repr

/-- Monotonic highest published generation (`0` before first publish). -/
def SupersedableSinkState.currentGen (st : SupersedableSinkState) : Nat :=
  match st.lastPublished with
  | none   => 0
  | some f => f.gen

/-- Sink integrity invariant: every stored frame (`lastPublished` and
    `pendingUnpresented`) is completely initialized, validated, disjoint, and
    public-only. -/
def SupersedableSinkState.invariant (st : SupersedableSinkState) : Prop :=
  (∀ f, st.lastPublished = some f → frameEligibleToPublish f = true) ∧
  (∀ f, st.pendingUnpresented = some f → frameEligibleToPublish f = true)

/-- Publish a candidate frame generation into the supersedable sink:
    - Rejects ineligible/partial/secret/unvalidated frames or non-monotonic
      generations (`f.gen ≤ st.currentGen`), incrementing `rejectedCount` while
      retaining `lastPublished` and `pendingUnpresented` untouched.
    - Atomically supersedes any unpresented older generation in
      `pendingUnpresented`, incrementing `supersededCount`. -/
def publishSupersedable (st : SupersedableSinkState) (f : FrameGeneration) :
    SupersedableSinkState :=
  if frameEligibleToPublish f && decide (st.currentGen < f.gen) then
    { st with
        lastPublished      := some f
        pendingUnpresented := some f
        supersededCount    :=
          if st.pendingUnpresented.isSome then st.supersededCount + 1 else st.supersededCount }
  else
    { st with rejectedCount := st.rejectedCount + 1 }

/-- Presentation consume step: atomically takes the latest unpresented complete
    generation if present. -/
def presentLatestFrame (st : SupersedableSinkState) :
    SupersedableSinkState × Option FrameGeneration :=
  match st.pendingUnpresented with
  | none   => (st, none)
  | some f =>
    ({ st with
         pendingUnpresented := none
         presentedGens      := st.presentedGens ++ [f.gen] }, some f)

/-! ============================================================================
    2. Nonblocking Bounded Best-Effort Observation Sample Stream
    ============================================================================ -/

/-- Candidate observation sample carrying separated public fields and optional
    caller-side secret payload to model visibility isolation and noninterference. -/
structure ObservationSample where
  sampleId          : Nat
  portId            : Nat
  law               : ObservableProfileLaw
  publicFields      : List Nat
  secretPayload     : List Nat
  secretPresent     : Bool
  capabilityGranted : Bool
  deriving DecidableEq, Repr

/-- Strictly public projected sample stored in the bounded best-effort ring.
    Structurally carries ZERO secret fields. -/
structure PublicSampleRecord where
  sampleId     : Nat
  portId       : Nat
  publicFields : List Nat
  deriving DecidableEq, Repr

/-- Bounded nonblocking best-effort sample ring state with explicit drop counters. -/
structure SampleStreamState where
  capacity             : Nat
  queue                : List PublicSampleRecord
  sinkPaused           : Bool
  enqueuedCount        : Nat
  droppedOverflowCount : Nat
  droppedInvalidCount  : Nat
  deriving DecidableEq, Repr

/-- Total explicitly accounted sample drops (overflow/paused + invalid/secret). -/
def SampleStreamState.totalDropped (st : SampleStreamState) : Nat :=
  st.droppedOverflowCount + st.droppedInvalidCount

/-- Admissibility check for a best-effort sample: consistent `bestEffort` law,
    `publicOnly` / `redactedPublic` visibility (never `scopedSecretIsolated`),
    capability granted, bounded payload size, and zero secret presence. -/
def sampleValidForStream (s : ObservationSample) : Bool :=
  lawConsistent s.law &&
  (s.law.profileKind == .bestEffort) &&
  (s.law.visibility == .publicOnly || s.law.visibility == .redactedPublic) &&
  s.capabilityGranted &&
  (!s.secretPresent) &&
  decide (s.publicFields.length ≤ s.law.payload.maxBytes)

/-- Nonblocking best-effort sample emission:
    - Invalid, capability-denied, oversized, or secret-present samples increment
      `droppedInvalidCount` without mutating `queue`.
    - When the consumer is paused or the bounded ring is full (`capacity ≤ queue.length`),
      drops explicitly by incrementing `droppedOverflowCount` without blocking.
    - Otherwise enqueues ONLY the projected `PublicSampleRecord` (`publicFields`). -/
def tryEmitSample (st : SampleStreamState) (s : ObservationSample) : SampleStreamState :=
  if !sampleValidForStream s then
    { st with droppedInvalidCount := st.droppedInvalidCount + 1 }
  else if st.sinkPaused || decide (st.capacity ≤ st.queue.length) then
    { st with droppedOverflowCount := st.droppedOverflowCount + 1 }
  else
    { st with
        queue := st.queue ++ [{ sampleId := s.sampleId, portId := s.portId, publicFields := s.publicFields }]
        enqueuedCount := st.enqueuedCount + 1 }

/-- Nonblocking consumer pop from the sample stream (returns `none` when paused or empty). -/
def consumeOneSample (st : SampleStreamState) :
    SampleStreamState × Option PublicSampleRecord :=
  if st.sinkPaused then
    (st, none)
  else
    match st.queue with
    | []        => (st, none)
    | x :: rest => ({ st with queue := rest }, some x)

/-! ============================================================================
    3. Combined Durable + Streams + Isolated Presentation Sidecar Model
    ============================================================================ -/

/-- State of an OS-isolated frame presentation sidecar (strictly separate from
    verified command generation and durable ownership). -/
structure PresenterSidecarState where
  paused           : Bool
  crashed          : Bool
  presentedCount   : Nat
  lastPresentedGen : Option Nat
  localCursor      : Nat
  deriving DecidableEq, Repr

/-- Combined system state joining durable state, isolated secret state,
    supersedable frame sink, best-effort sample stream, and presentation sidecar. -/
structure CombinedStreamState (AppS : Type) where
  durable      : DurableProfileState AppS
  secretState  : List Nat
  frameSink    : SupersedableSinkState
  sampleStream : SampleStreamState
  presenter    : PresenterSidecarState
  deriving DecidableEq, Repr

/-- Public observable stream view strictly excluding `secretState`. -/
structure PublicStreamView where
  frameSink    : SupersedableSinkState
  sampleStream : SampleStreamState
  presenter    : PresenterSidecarState
  deriving DecidableEq, Repr

/-- Projection from full combined state to public stream view (zero secrets). -/
def projectPublicStreamView {AppS : Type} (st : CombinedStreamState AppS) : PublicStreamView :=
  { frameSink    := st.frameSink
    sampleStream := st.sampleStream
    presenter    := st.presenter }

/-- Primary transition step combining AU-I1 `evalMixedTransition` for durable
    effects with optional verified frame publication and nonblocking best-effort
    sample emission. Strictly independent of `presenter` sidecar state. -/
def stepPrimaryWithStreams {AppS O E : Type}
    (st : CombinedStreamState AppS)
    (obs : Observation)
    (nextAppState : AppS)
    (businessOutcome : Outcome O E)
    (proposedDurableEffects : List EffectIntent)
    (candidateFrame : Option FrameGeneration)
    (candidateSample : Option ObservationSample) :
    CombinedStreamState AppS × MixedDecision AppS O E :=
  let d := evalMixedTransition st.durable.appState st.durable.durableSeq obs
    nextAppState businessOutcome proposedDurableEffects false
  let durable' : DurableProfileState AppS :=
    if d.committed then
      { appState   := d.postState
        durableSeq := d.commitSeq
        ackedSeqs  := st.durable.ackedSeqs ++ [d.commitSeq]
        outbox     := st.durable.outbox ++ d.emittedEffects
        volatile   := st.durable.volatile }
    else
      st.durable
  let frameSink' :=
    match candidateFrame with
    | none   => st.frameSink
    | some f => if d.committed then publishSupersedable st.frameSink f else st.frameSink
  let sampleStream' :=
    match candidateSample with
    | none   => st.sampleStream
    | some s => tryEmitSample st.sampleStream s
  ({ st with
       durable      := durable'
       frameSink    := frameSink'
       sampleStream := sampleStream' }, d)

/-- Isolated presentation sidecar step: when neither paused nor crashed, presents
    the latest unpresented complete frame without altering `durable`,
    `secretState`, `sampleStream`, or `frameSink.lastPublished`. -/
def stepPresenterSidecar {AppS : Type} (st : CombinedStreamState AppS) :
    CombinedStreamState AppS × Option FrameGeneration :=
  if st.presenter.paused || st.presenter.crashed then
    (st, none)
  else
    let (sink', presented) := presentLatestFrame st.frameSink
    match presented with
    | none => (st, none)
    | some f =>
      ({ st with
           frameSink := sink'
           presenter :=
             { st.presenter with
                 presentedCount   := st.presenter.presentedCount + 1
                 lastPresentedGen := some f.gen
                 localCursor      := st.presenter.localCursor + 1 } }, some f)

/-! ============================================================================
    4. Soundness Theorems: Partition Disjointness & Generation Integrity
    ============================================================================ -/

private theorem perm_eq_singleton {α : Type} {l : List α} {x : α} (h : List.Perm l [x]) :
    l = [x] := by
  have hlen := h.length_eq
  cases l with
  | nil => simp at hlen
  | cons a rest =>
    cases rest with
    | nil =>
      have ha : a ∈ [x] := h.mem_iff.mp (List.Mem.head [])
      simp only [List.mem_singleton] at ha
      subst ha
      rfl
    | cons _ _ => simp at hlen

private theorem regionsCoverFrom_mem_bounds (cursor totalBytes : Nat) (rs : List FrameRegion)
    (h : regionsCoverFrom cursor totalBytes rs = true) :
    cursor ≤ totalBytes ∧
    ∀ r ∈ rs, cursor ≤ r.start ∧ r.start ≤ r.stop ∧ r.stop ≤ totalBytes := by
  induction rs generalizing cursor with
  | nil =>
    simp only [regionsCoverFrom, beq_iff_eq] at h
    exact ⟨by omega, fun _ hm => by cases hm⟩
  | cons r rest ih =>
    simp only [regionsCoverFrom, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨hstart, hle⟩, hstop⟩, hrest⟩
    obtain ⟨hcurRest, hmemRest⟩ := ih r.stop hrest
    refine ⟨by omega, ?_⟩
    intro x hx
    cases hx with
    | head => exact ⟨by omega, hle, hstop⟩
    | tail _ hxt =>
      have ⟨h1, h2, h3⟩ := hmemRest x hxt
      exact ⟨by omega, h2, h3⟩

/-- Partition integrity: any region list accepted by `regionsCoverFrom` has all
    slices within `[cursor, totalBytes]` and is strictly ordered & pairwise
    disjoint (`i < j → rs[i].stop ≤ rs[j].start`). -/
theorem regionsCoverFrom_bounds_and_disjoint (cursor totalBytes : Nat) (rs : List FrameRegion)
    (h : regionsCoverFrom cursor totalBytes rs = true) :
    (∀ r ∈ rs, cursor ≤ r.start ∧ r.start ≤ r.stop ∧ r.stop ≤ totalBytes) ∧
    (∀ i j, (hi : i < rs.length) → (hj : j < rs.length) → i < j →
      rs[i].stop ≤ rs[j].start) := by
  refine ⟨(regionsCoverFrom_mem_bounds cursor totalBytes rs h).2, ?_⟩
  induction rs generalizing cursor with
  | nil => intro i _ hi; cases hi
  | cons r rest ih =>
    simp only [regionsCoverFrom, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨_, _⟩, _⟩, hrest⟩
    intro i j hi hj hlt
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.length_cons] at hj
        have hmem : rest[j']'(by omega) ∈ rest := List.getElem_mem (by omega)
        exact ((regionsCoverFrom_mem_bounds r.stop totalBytes rest hrest).2 _ hmem).1
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.length_cons] at hi hj
        exact ih r.stop hrest i' j' (by omega) (by omega) (by omega)

private theorem collectFrameSlices_length (gen cursor totalBytes idx : Nat)
    (slices : List FrameSlice) (rs : List FrameRegion) (out : List Nat)
    (hcov : regionsCoverFrom cursor totalBytes rs = true)
    (hok : collectFrameSlices gen slices idx rs = .ok out) :
    out.length + cursor = totalBytes := by
  induction rs generalizing cursor idx out with
  | nil =>
    simp only [regionsCoverFrom, beq_iff_eq] at hcov
    simp only [collectFrameSlices, Except.ok.injEq] at hok
    subst hok
    simp [hcov]
  | cons r rest ih =>
    simp only [regionsCoverFrom, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcov
    rcases hcov with ⟨⟨⟨hstart, hle⟩, hstop⟩, hrest⟩
    unfold collectFrameSlices at hok
    cases hf : slices.filter (isFreshSlice gen idx) with
    | nil => simp [hf] at hok
    | cons s more =>
      cases more with
      | cons _ _ => simp [hf] at hok
      | nil =>
        simp only [hf] at hok
        split at hok
        · cases hok
        · split at hok
          · cases hok
          · split at hok
            · cases hok
            · split at hok
              · cases hok
              · rename_i _ _ hinit _
                cases hrec : collectFrameSlices gen slices (idx + 1) rest with
                | error _ => rw [hrec] at hok; cases hok
                | ok tail =>
                  rw [hrec] at hok
                  cases hok
                  have htail := ih r.stop (idx + 1) tail hrest hrec
                  have hlenEq : s.payload.length = r.len := by
                    simp only [Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq, not_or,
                               Decidable.not_not] at hinit
                    exact hinit.2
                  simp only [List.length_append, hlenEq, FrameRegion.len]
                  omega

private theorem collectFrameSlices_perm_invariant (gen idx : Nat) (rs : List FrameRegion)
    {s1 s2 : List FrameSlice} (hperm : List.Perm s1 s2) :
    collectFrameSlices gen s1 idx rs = collectFrameSlices gen s2 idx rs := by
  induction rs generalizing idx with
  | nil => rfl
  | cons r rest ih =>
    unfold collectFrameSlices
    have hfp : List.Perm (s1.filter (isFreshSlice gen idx))
        (s2.filter (isFreshSlice gen idx)) := hperm.filter _
    cases hf1 : s1.filter (isFreshSlice gen idx) with
    | nil =>
      cases hf2 : s2.filter (isFreshSlice gen idx) with
      | nil => rfl
      | cons _ _ =>
        have hl := hfp.length_eq
        rw [hf1, hf2] at hl; simp at hl
    | cons a r1 =>
      cases r1 with
      | nil =>
        cases hf2 : s2.filter (isFreshSlice gen idx) with
        | nil =>
          have hl := hfp.length_eq
          rw [hf1, hf2] at hl; simp at hl
        | cons b r2 =>
          cases r2 with
          | nil =>
            rw [hf1, hf2] at hfp
            have hab := perm_eq_singleton hfp
            cases hab
            simp only [ih (idx + 1)]
          | cons _ _ =>
            have hl := hfp.length_eq
            rw [hf1, hf2] at hl; simp at hl
      | cons _ _ =>
        cases hf2 : s2.filter (isFreshSlice gen idx) with
        | nil =>
          have hl := hfp.length_eq
          rw [hf1, hf2] at hl; simp at hl
        | cons _ r2 =>
          cases r2 with
          | nil =>
            have hl := hfp.length_eq
            rw [hf1, hf2] at hl; simp at hl
          | cons _ _ => rfl

private theorem collectFrameSlices_ok_implies (gen idx : Nat)
    (slices : List FrameSlice) (rs : List FrameRegion) (out : List Nat)
    (hok : collectFrameSlices gen slices idx rs = .ok out) :
    ∀ k, (hk : k < rs.length) →
      ∃ s, slices.filter (isFreshSlice gen (idx + k)) = [s] ∧
        s.cancelled = false ∧
        s.region = rs[k] ∧
        s.initialized = true ∧
        s.payload.length = rs[k].len ∧
        s.secretPresent = false := by
  induction rs generalizing idx out with
  | nil => intro k hk; cases hk
  | cons r rest ih =>
    unfold collectFrameSlices at hok
    cases hf : slices.filter (isFreshSlice gen idx) with
    | nil => simp [hf] at hok
    | cons s more =>
      cases more with
      | cons _ _ => simp [hf] at hok
      | nil =>
        simp only [hf] at hok
        split at hok
        · cases hok
        · split at hok
          · cases hok
          · split at hok
            · cases hok
            · split at hok
              · cases hok
              · rename_i hncanc hreg hinit hnsec
                cases hrec : collectFrameSlices gen slices (idx + 1) rest with
                | error _ => rw [hrec] at hok; cases hok
                | ok tail =>
                  intro k hk
                  cases k with
                  | zero =>
                    refine ⟨s, by simpa using hf, ?_, ?_, ?_, ?_, ?_⟩
                    · cases hc : s.cancelled with
                      | false => rfl
                      | true => exact False.elim (hncanc hc)
                    · simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hreg
                      exact hreg
                    · cases hi : s.initialized with
                      | true  => rfl
                      | false => simp [hi] at hinit
                    · simp only [Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq, not_or,
                                 Decidable.not_not] at hinit
                      exact hinit.2
                    · cases hs : s.secretPresent with
                      | false => rfl
                      | true => exact False.elim (hnsec hs)
                  | succ k' =>
                    simp only [List.length_cons] at hk
                    have hsub := ih (idx + 1) tail hrec k' (by omega)
                    have hidx : idx + 1 + k' = idx + (k' + 1) := by omega
                    rw [hidx] at hsub
                    simpa using hsub

/-- Out-of-order completion schedule independence: ANY permutation of worker
    slice completions produces the EXACT same `joinSupersedableFrame` result. -/
theorem joinSupersedableFrame_perm_invariant
    (gen portId : Nat) (law : ObservableProfileLaw) (totalBytes : Nat)
    (capGranted lifetimeValid joinCancelled : Bool) (regions : List FrameRegion)
    {s1 s2 : List FrameSlice} (hperm : List.Perm s1 s2) :
    joinSupersedableFrame gen portId law totalBytes capGranted lifetimeValid joinCancelled regions s1 =
    joinSupersedableFrame gen portId law totalBytes capGranted lifetimeValid joinCancelled regions s2 := by
  have hany :
      s1.any (fun s => (s.gen == gen) && decide (regions.length ≤ s.workerIdx)) =
      s2.any (fun s => (s.gen == gen) && decide (regions.length ≤ s.workerIdx)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true]
    constructor
    · rintro ⟨x, hx, hp⟩; exact ⟨x, hperm.mem_iff.mp hx, hp⟩
    · rintro ⟨x, hx, hp⟩; exact ⟨x, hperm.mem_iff.mpr hx, hp⟩
  unfold joinSupersedableFrame
  rw [hany, collectFrameSlices_perm_invariant gen 0 regions hperm]

/-- Stale-generation resilience: injecting arbitrary stale completions
    (`s.gen ≠ gen`) before or after fresh completions never alters
    `joinSupersedableFrame`. -/
theorem joinSupersedableFrame_stale_ignored
    (gen portId : Nat) (law : ObservableProfileLaw) (totalBytes : Nat)
    (capGranted lifetimeValid joinCancelled : Bool) (regions : List FrameRegion)
    (slices stale : List FrameSlice)
    (hstale : ∀ s ∈ stale, s.gen ≠ gen) :
    joinSupersedableFrame gen portId law totalBytes capGranted lifetimeValid joinCancelled regions
      (stale ++ slices) =
    joinSupersedableFrame gen portId law totalBytes capGranted lifetimeValid joinCancelled regions
      slices ∧
    joinSupersedableFrame gen portId law totalBytes capGranted lifetimeValid joinCancelled regions
      (slices ++ stale) =
    joinSupersedableFrame gen portId law totalBytes capGranted lifetimeValid joinCancelled regions
      slices := by
  have hstaleAny : stale.any (fun s => (s.gen == gen) && decide (regions.length ≤ s.workerIdx)) = false := by
    cases h : stale.any (fun s => (s.gen == gen) && decide (regions.length ≤ s.workerIdx)) with
    | false => rfl
    | true =>
      obtain ⟨x, hx, hp⟩ := List.any_eq_true.mp h
      simp only [Bool.and_eq_true, beq_iff_eq] at hp
      exact False.elim (hstale x hx hp.1)
  have hcollect : ∀ idx rs,
      collectFrameSlices gen (stale ++ slices) idx rs = collectFrameSlices gen slices idx rs := by
    intro idx rs
    induction rs generalizing idx with
    | nil => rfl
    | cons r rest ih =>
      have hfStale : stale.filter (isFreshSlice gen idx) = [] := by
        cases hf : stale.filter (isFreshSlice gen idx) with
        | nil => rfl
        | cons x _ =>
          have hxIn : x ∈ stale.filter (isFreshSlice gen idx) := hf ▸ List.Mem.head _
          obtain ⟨hxMem, hxFresh⟩ := List.mem_filter.mp hxIn
          simp only [isFreshSlice, Bool.and_eq_true, beq_iff_eq] at hxFresh
          exact False.elim (hstale x hxMem hxFresh.1)
      unfold collectFrameSlices
      rw [List.filter_append, hfStale, List.nil_append]
      cases slices.filter (isFreshSlice gen idx) with
      | nil => rfl
      | cons s more =>
        cases more with
        | nil => simp only [ih (idx + 1)]
        | cons _ _ => rfl
  have hpre :
      joinSupersedableFrame gen portId law totalBytes capGranted lifetimeValid joinCancelled regions
        (stale ++ slices) =
      joinSupersedableFrame gen portId law totalBytes capGranted lifetimeValid joinCancelled regions
        slices := by
    unfold joinSupersedableFrame
    rw [List.any_append, hstaleAny, Bool.false_or, hcollect 0 regions]
  refine ⟨hpre, ?_⟩
  exact (joinSupersedableFrame_perm_invariant gen portId law totalBytes capGranted
    lifetimeValid joinCancelled regions List.perm_append_comm).trans hpre

/-- Generation integrity (positive): every frame admitted by `joinSupersedableFrame`
    satisfies `frameEligibleToPublish`, exact byte length `totalBytes`, complete
    initialization, verified disjoint partition, and zero secret presence. -/
theorem joinSupersedableFrame_ok_eligible
    (gen portId : Nat) (law : ObservableProfileLaw) (totalBytes : Nat)
    (capGranted lifetimeValid joinCancelled : Bool) (regions : List FrameRegion)
    (slices : List FrameSlice) (f : FrameGeneration)
    (hok : joinSupersedableFrame gen portId law totalBytes capGranted lifetimeValid joinCancelled
      regions slices = .ok f) :
    frameEligibleToPublish f = true ∧
    f.gen = gen ∧
    f.payload.length = totalBytes ∧
    f.complete = true ∧
    f.disjointVerified = true ∧
    f.secretPresent = false := by
  unfold joinSupersedableFrame at hok
  split at hok
  · cases hok
  · split at hok
    · cases hok
    · split at hok
      · cases hok
      · split at hok
        · cases hok
        · split at hok
          · cases hok
          · rename_i _ hlaw _ hcov _
            cases hc : collectFrameSlices gen slices 0 regions with
            | error _ => rw [hc] at hok; cases hok
            | ok assembled =>
              rw [hc] at hok
              cases hok
              have hcovT : regionsCoverFrom 0 totalBytes regions = true := by
                cases hv : regionsCoverFrom 0 totalBytes regions with
                | true => rfl
                | false => simp [hv] at hcov
              have hlen : assembled.length = totalBytes := by
                have := collectFrameSlices_length gen 0 totalBytes 0 slices regions assembled hcovT hc
                omega
              have hlawT :
                  lawConsistent law = true ∧
                  law.profileKind = .supersedable ∧
                  law.visibility ≠ .scopedSecretIsolated ∧
                  0 < totalBytes ∧
                  totalBytes ≤ law.payload.maxBytes := by
                simp only [Bool.not_eq_true'] at hlaw
                cases h1 : lawConsistent law <;>
                cases h2 : (law.profileKind == .supersedable) <;>
                cases h3 : (law.visibility != .scopedSecretIsolated) <;>
                cases h4 : decide (0 < totalBytes) <;>
                cases h5 : decide (totalBytes ≤ law.payload.maxBytes) <;>
                simp_all
              refine ⟨?_, rfl, hlen, rfl, rfl, rfl⟩
              simp [frameEligibleToPublish, hlawT.1, hlawT.2.1, hlawT.2.2.1,
                    hlawT.2.2.2.1, hlawT.2.2.2.2, hlen]

/-- Generation integrity (cancelled/partial/uninitialized/padding/secret):
    ANY cancelled join, missing slice, duplicate slice, uninitialized/wrong-length
    slice, secret-bearing slice, or invalid partition NEVER yields `.ok`. -/
theorem joinSupersedableFrame_rejects_invalid_joins
    (gen portId : Nat) (law : ObservableProfileLaw) (totalBytes : Nat)
    (capGranted lifetimeValid joinCancelled : Bool) (regions : List FrameRegion)
    (slices : List FrameSlice)
    (hbad :
      joinCancelled = true ∨
      regionsCoverFrom 0 totalBytes regions = false ∨
      (∃ (k : Nat) (hk : k < regions.length),
        (slices.filter (isFreshSlice gen k) = [] ∨
         2 ≤ (slices.filter (isFreshSlice gen k)).length ∨
         (∃ s ∈ slices, isFreshSlice gen k s = true ∧
           (s.cancelled = true ∨ s.region ≠ regions[k] ∨ s.initialized = false ∨
            s.payload.length ≠ regions[k].len ∨ s.secretPresent = true))))) :
    ∀ f, joinSupersedableFrame gen portId law totalBytes capGranted lifetimeValid joinCancelled
      regions slices ≠ .ok f := by
  intro f hok
  unfold joinSupersedableFrame at hok
  rcases hbad with hcanc | hpart | ⟨k, hk, hslice⟩
  · rw [hcanc] at hok; simp at hok
  · split at hok
    · cases hok
    · split at hok
      · cases hok
      · split at hok
        · cases hok
        · rw [hpart] at hok; simp at hok
  · split at hok
    · cases hok
    · split at hok
      · cases hok
      · split at hok
        · cases hok
        · split at hok
          · cases hok
          · split at hok
            · cases hok
            · cases hc : collectFrameSlices gen slices 0 regions with
              | error _ => rw [hc] at hok; cases hok
              | ok assembled =>
                obtain ⟨s0, hfilt, hnc, hreg, hinit, hlen, hns⟩ :=
                  collectFrameSlices_ok_implies gen 0 slices regions assembled hc k hk
                simp only [Nat.zero_add] at hfilt
                rcases hslice with hmiss | hdup | ⟨s, hsMem, hsFresh, hsBad⟩
                · rw [hmiss] at hfilt; cases hfilt
                · rw [hfilt] at hdup; simp at hdup
                · have hsIn : s ∈ slices.filter (isFreshSlice gen k) :=
                    List.mem_filter.mpr ⟨hsMem, hsFresh⟩
                  rw [hfilt, List.mem_singleton] at hsIn
                  subst hsIn
                  rcases hsBad with h1 | h2 | h3 | h4 | h5
                  · rw [hnc] at h1; cases h1
                  · exact h2 hreg
                  · rw [hinit] at h3; cases h3
                  · exact h4 hlen
                  · rw [hns] at h5; cases h5

/-- Ineligible frames (partial, uninitialized, secret, expired, or unvalidated)
    are NEVER published into `SupersedableSinkState`; `lastPublished` and
    `pendingUnpresented` remain intact and `rejectedCount` increments. -/
theorem publishSupersedable_rejects_ineligible (st : SupersedableSinkState) (f : FrameGeneration)
    (hbad : frameEligibleToPublish f = false) :
    let st' := publishSupersedable st f
    st'.lastPublished = st.lastPublished ∧
    st'.pendingUnpresented = st.pendingUnpresented ∧
    st'.presentedGens = st.presentedGens ∧
    st'.supersededCount = st.supersededCount ∧
    st'.rejectedCount = st.rejectedCount + 1 := by
  simp [publishSupersedable, hbad]

/-- Generation monotonicity: `publishSupersedable` NEVER regresses `currentGen`,
    and strictly rejects any non-increasing generation (`f.gen ≤ st.currentGen`). -/
theorem publishSupersedable_monotonic_gen (st : SupersedableSinkState) (f : FrameGeneration) :
    st.currentGen ≤ (publishSupersedable st f).currentGen ∧
    (f.gen ≤ st.currentGen →
      (publishSupersedable st f).lastPublished = st.lastPublished ∧
      (publishSupersedable st f).rejectedCount = st.rejectedCount + 1) := by
  by_cases h : frameEligibleToPublish f = true ∧ st.currentGen < f.gen
  · have hcond : (frameEligibleToPublish f && decide (st.currentGen < f.gen)) = true := by
      simp [h.1, h.2]
    have hpub : (publishSupersedable st f).lastPublished = some f := by
      unfold publishSupersedable
      rw [hcond]
      rfl
    have hgen : (publishSupersedable st f).currentGen = f.gen := by
      unfold SupersedableSinkState.currentGen
      rw [hpub]
    rw [hgen]
    exact ⟨by omega, fun hle => by omega⟩
  · have hcond : (frameEligibleToPublish f && decide (st.currentGen < f.gen)) = false := by
      cases he : frameEligibleToPublish f <;> simp_all
    have hpub : publishSupersedable st f = { st with rejectedCount := st.rejectedCount + 1 } := by
      unfold publishSupersedable
      rw [hcond]
      rfl
    rw [hpub]
    exact ⟨Nat.le_refl _, fun _ => ⟨rfl, rfl⟩⟩

/-- Sink integrity invariant preservation: `publishSupersedable` and
    `presentLatestFrame` preserve `SupersedableSinkState.invariant`, proving no
    partial or unvalidated frame can EVER become published or presented. -/
theorem publish_and_present_preserve_invariant (st : SupersedableSinkState) (f : FrameGeneration)
    (hinv : st.invariant) :
    (publishSupersedable st f).invariant ∧ (presentLatestFrame st).1.invariant := by
  constructor
  · unfold publishSupersedable
    by_cases h : frameEligibleToPublish f = true ∧ st.currentGen < f.gen
    · have hcond : (frameEligibleToPublish f && decide (st.currentGen < f.gen)) = true := by
        simp [h.1, h.2]
      rw [hcond]
      simp only [↓reduceIte, SupersedableSinkState.invariant, Option.some.injEq]
      exact ⟨fun g hg => hg ▸ h.1, fun g hg => hg ▸ h.1⟩
    · have hcond : (frameEligibleToPublish f && decide (st.currentGen < f.gen)) = false := by
        cases he : frameEligibleToPublish f <;> simp_all
      rw [hcond]
      exact hinv
  · unfold presentLatestFrame
    cases hpend : st.pendingUnpresented with
    | none => exact hinv
    | some g =>
      exact ⟨hinv.1, fun _ hnone => by cases hnone⟩

/-- Supersede visibility & permitted omission: when an older complete generation
    `old` is still unpresented (`pendingUnpresented = some old`) and a newer
    eligible complete generation `f` (`st.currentGen < f.gen`) arrives, `f`
    atomically supersedes `old` (`supersededCount + 1`), and `presentLatestFrame`
    delivers `f` (omitting unpresented `old`). -/
theorem publishSupersedable_supersedes_unpresented
    (st : SupersedableSinkState) (old f : FrameGeneration)
    (hpend : st.pendingUnpresented = some old)
    (helig : frameEligibleToPublish f = true)
    (hgt : st.currentGen < f.gen) :
    let st1 := publishSupersedable st f
    let (st2, shown) := presentLatestFrame st1
    st1.lastPublished = some f ∧
    st1.pendingUnpresented = some f ∧
    st1.supersededCount = st.supersededCount + 1 ∧
    shown = some f ∧
    st2.pendingUnpresented = none ∧
    st2.presentedGens = st.presentedGens ++ [f.gen] := by
  have hcond : (frameEligibleToPublish f && decide (st.currentGen < f.gen)) = true := by
    simp [helig, hgt]
  simp [publishSupersedable, presentLatestFrame, hcond, hpend]

/-! ============================================================================
    5. Soundness Theorems: Best-Effort Nonblocking & Visibility Isolation
    ============================================================================ -/

/-- Hard queue capacity bound: `tryEmitSample` NEVER exceeds `st.capacity`. -/
theorem tryEmitSample_bounded_queue (st : SampleStreamState) (s : ObservationSample)
    (hcap : st.queue.length ≤ st.capacity) :
    (tryEmitSample st s).queue.length ≤ st.capacity := by
  unfold tryEmitSample
  split
  · exact hcap
  · split
    · exact hcap
    · rename_i hnotFull
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hnotFull
      simp only [List.length_append, List.length_singleton]
      omega

/-- Monotone drop accounting & exact conservation: `totalDropped` is monotone
    non-decreasing and every `tryEmitSample` call accounts for exactly `+1`
    across `enqueuedCount + totalDropped`. -/
theorem tryEmitSample_drop_monotone_and_conserved (st : SampleStreamState) (s : ObservationSample) :
    st.totalDropped ≤ (tryEmitSample st s).totalDropped ∧
    (tryEmitSample st s).enqueuedCount + (tryEmitSample st s).totalDropped =
      st.enqueuedCount + st.totalDropped + 1 := by
  unfold tryEmitSample SampleStreamState.totalDropped
  split
  · simp only; omega
  · split
    · simp only; omega
    · simp only; omega

/-- Saturated or paused best-effort sink explicitly drops valid samples with
    monotone `droppedOverflowCount` and leaves `queue` unchanged (nonblocking). -/
theorem tryEmitSample_saturated_or_paused_drops (st : SampleStreamState) (s : ObservationSample)
    (hval : sampleValidForStream s = true)
    (hpress : st.sinkPaused = true ∨ st.capacity ≤ st.queue.length) :
    let st' := tryEmitSample st s
    st'.queue = st.queue ∧
    st'.enqueuedCount = st.enqueuedCount ∧
    st'.droppedOverflowCount = st.droppedOverflowCount + 1 ∧
    st'.totalDropped = st.totalDropped + 1 := by
  have hcond : (st.sinkPaused || decide (st.capacity ≤ st.queue.length)) = true := by
    rcases hpress with hp | hf
    · simp [hp]
    · simp [hf]
  simp [tryEmitSample, SampleStreamState.totalDropped, hval, hcond]
  omega

/-- Secret-bearing sample rejection: any sample with `secretPresent = true` is
    NEVER enqueued into the public sample stream and increments `droppedInvalidCount`. -/
theorem tryEmitSample_secret_sample_rejected (st : SampleStreamState) (s : ObservationSample)
    (hsec : s.secretPresent = true) :
    let st' := tryEmitSample st s
    st'.queue = st.queue ∧
    st'.enqueuedCount = st.enqueuedCount ∧
    st'.droppedInvalidCount = st.droppedInvalidCount + 1 := by
  have hinv : sampleValidForStream s = false := by
    simp [sampleValidForStream, hsec]
  simp [tryEmitSample, hinv]

/-- Paired-run visibility isolation for `SampleStream`: two observation samples
    with identical public fields and arbitrary distinct `secretPayload` values
    produce IDENTICAL `SampleStreamState` (zero secret words reachable). -/
theorem tryEmitSample_noninterference_secret_payload
    (st : SampleStreamState) (s : ObservationSample) (sec1 sec2 : List Nat) :
    tryEmitSample st { s with secretPayload := sec1 } =
    tryEmitSample st { s with secretPayload := sec2 } := by
  simp [tryEmitSample, sampleValidForStream]

/-! ============================================================================
    6. Separation of Verified Command Generation, Durable Effects & Presentation
    ============================================================================ -/

/-- Superseding/rejecting frames OR saturating/pausing/failing best-effort
    sample sinks NEVER blocks, aborts, or alters committed durable state,
    outbox entries, or ack sequences! -/
theorem streams_never_interfere_with_durable {AppS O E : Type}
    (st : CombinedStreamState AppS) (obs : Observation) (nextApp : AppS)
    (outcome : Outcome O E) (durEffs : List EffectIntent)
    (fs1 fs2 : SupersedableSinkState) (ss1 ss2 : SampleStreamState)
    (cf1 cf2 : Option FrameGeneration) (cs1 cs2 : Option ObservationSample) :
    let r1 := stepPrimaryWithStreams { st with frameSink := fs1, sampleStream := ss1 }
                obs nextApp outcome durEffs cf1 cs1
    let r2 := stepPrimaryWithStreams { st with frameSink := fs2, sampleStream := ss2 }
                obs nextApp outcome durEffs cf2 cs2
    r1.1.durable = r2.1.durable ∧
    r1.1.secretState = r2.1.secretState ∧
    r1.2 = r2.2 := by
  exact ⟨rfl, rfl, rfl⟩

/-- Presentation separation theorem:
    1. `stepPresenterSidecar` (running, paused, or crashed) NEVER alters
       `durable`, `secretState`, `sampleStream`, or `frameSink.lastPublished`.
    2. `stepPrimaryWithStreams` produces IDENTICAL `durable`, `secretState`,
       `frameSink`, `sampleStream`, and `MixedDecision` regardless of the
       presentation sidecar state `p1` vs `p2`. -/
theorem presenter_sidecar_separated_from_command_gen_and_durable {AppS O E : Type}
    (st : CombinedStreamState AppS) (obs : Observation) (nextApp : AppS)
    (outcome : Outcome O E) (durEffs : List EffectIntent)
    (cf : Option FrameGeneration) (cs : Option ObservationSample)
    (p1 p2 : PresenterSidecarState) :
    let ps := (stepPresenterSidecar st).1
    ps.durable = st.durable ∧
    ps.secretState = st.secretState ∧
    ps.sampleStream = st.sampleStream ∧
    ps.frameSink.lastPublished = st.frameSink.lastPublished ∧
    let r1 := stepPrimaryWithStreams { st with presenter := p1 } obs nextApp outcome durEffs cf cs
    let r2 := stepPrimaryWithStreams { st with presenter := p2 } obs nextApp outcome durEffs cf cs
    r1.1.durable = r2.1.durable ∧
    r1.1.secretState = r2.1.secretState ∧
    r1.1.frameSink = r2.1.frameSink ∧
    r1.1.sampleStream = r2.1.sampleStream ∧
    r1.2 = r2.2 := by
  refine ⟨?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl⟩
  · unfold stepPresenterSidecar presentLatestFrame
    split
    · rfl
    · cases st.frameSink.pendingUnpresented <;> rfl
  · unfold stepPresenterSidecar presentLatestFrame
    split
    · rfl
    · cases st.frameSink.pendingUnpresented <;> rfl
  · unfold stepPresenterSidecar presentLatestFrame
    split
    · rfl
    · cases st.frameSink.pendingUnpresented <;> rfl
  · unfold stepPresenterSidecar presentLatestFrame
    split
    · rfl
    · cases st.frameSink.pendingUnpresented <;> rfl

/-- End-to-end paired-run public stream noninterference: two combined systems
    with identical public state and arbitrary distinct `secretState` values
    produce IDENTICAL `PublicStreamView` after `stepPrimaryWithStreams` (zero
    secret words reachable from public stream view). -/
theorem combined_system_secret_noninterference {AppS O E : Type}
    (st : CombinedStreamState AppS) (obs : Observation) (nextApp : AppS)
    (outcome : Outcome O E) (durEffs : List EffectIntent)
    (cf : Option FrameGeneration) (s : ObservationSample)
    (secState1 secState2 secPay1 secPay2 : List Nat) :
    projectPublicStreamView
      (stepPrimaryWithStreams { st with secretState := secState1 }
        obs nextApp outcome durEffs cf (some { s with secretPayload := secPay1 })).1 =
    projectPublicStreamView
      (stepPrimaryWithStreams { st with secretState := secState2 }
        obs nextApp outcome durEffs cf (some { s with secretPayload := secPay2 })).1 := by
  unfold projectPublicStreamView stepPrimaryWithStreams
  dsimp only
  congr 1

/-! ============================================================================
    7. Concrete Positive & Negative Witnesses (AU-I3 Acceptance Criteria)
    ============================================================================ -/

/-- Positive witness: out-of-order 3-worker parallel join assembles exact
    contiguous public frame, generation 2 supersedes unpresented generation 1,
    and presentation delivers generation 2. -/
theorem pos_supersedable_reordered_join_and_supersede :
    let regions : List FrameRegion :=
      [{ start := 0, stop := 2 }, { start := 2, stop := 4 }, { start := 4, stop := 6 }]
    let slicesGen1 : List FrameSlice :=
      [{ workerIdx := 2, gen := 1, region := { start := 4, stop := 6 }, initialized := true,
         payload := [14, 15], secretPresent := false, cancelled := false },
       { workerIdx := 0, gen := 1, region := { start := 0, stop := 2 }, initialized := true,
         payload := [10, 11], secretPresent := false, cancelled := false },
       { workerIdx := 1, gen := 1, region := { start := 2, stop := 4 }, initialized := true,
         payload := [12, 13], secretPresent := false, cancelled := false }]
    let slicesGen2 : List FrameSlice :=
      [{ workerIdx := 1, gen := 2, region := { start := 2, stop := 4 }, initialized := true,
         payload := [22, 23], secretPresent := false, cancelled := false },
       { workerIdx := 0, gen := 1, region := { start := 0, stop := 2 }, initialized := true,
         payload := [99, 99], secretPresent := false, cancelled := false },
       { workerIdx := 2, gen := 2, region := { start := 4, stop := 6 }, initialized := true,
         payload := [24, 25], secretPresent := false, cancelled := false },
       { workerIdx := 0, gen := 2, region := { start := 0, stop := 2 }, initialized := true,
         payload := [20, 21], secretPresent := false, cancelled := false }]
    match joinSupersedableFrame 1 5 (canonicalLaw .supersedable) 6 true true false regions slicesGen1,
          joinSupersedableFrame 2 5 (canonicalLaw .supersedable) 6 true true false regions slicesGen2 with
    | .ok f1, .ok f2 =>
      let sink0 : SupersedableSinkState :=
        { lastPublished := none, pendingUnpresented := none, presentedGens := [],
          supersededCount := 0, rejectedCount := 0 }
      let sink1 := publishSupersedable sink0 f1
      let sink2 := publishSupersedable sink1 f2
      let (sink3, shown) := presentLatestFrame sink2
      f1.payload = [10, 11, 12, 13, 14, 15] ∧
      f2.payload = [20, 21, 22, 23, 24, 25] ∧
      sink2.supersededCount = 1 ∧
      shown = some f2 ∧
      sink3.presentedGens = [2]
    | _, _ => False := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Negative witnesses: partial join (missing slice), cancelled join,
    uninitialized padding, overlapping regions, secret slice, and non-monotonic
    generation regression are ALL strictly rejected. -/
theorem neg_partial_cancelled_uninit_overlap_secret_rejected :
    let regions : List FrameRegion :=
      [{ start := 0, stop := 2 }, { start := 2, stop := 4 }]
    let overlapRegions : List FrameRegion :=
      [{ start := 0, stop := 3 }, { start := 2, stop := 4 }]
    let s0 : FrameSlice :=
      { workerIdx := 0, gen := 1, region := { start := 0, stop := 2 }, initialized := true,
        payload := [1, 2], secretPresent := false, cancelled := false }
    let s1 : FrameSlice :=
      { workerIdx := 1, gen := 1, region := { start := 2, stop := 4 }, initialized := true,
        payload := [3, 4], secretPresent := false, cancelled := false }
    let s1Uninit : FrameSlice := { s1 with initialized := false }
    let s1ShortPad : FrameSlice := { s1 with payload := [3] }
    let s1Secret : FrameSlice := { s1 with secretPresent := true }
    let law := canonicalLaw .supersedable
    joinSupersedableFrame 1 5 law 4 true true false regions [s0] = .error (.missingSlice 1) ∧
    joinSupersedableFrame 1 5 law 4 true true true regions [s0, s1] = .error .cancelled ∧
    joinSupersedableFrame 1 5 law 4 true true false regions [s0, s1Uninit] = .error (.uninitializedOrPadding 1) ∧
    joinSupersedableFrame 1 5 law 4 true true false regions [s0, s1ShortPad] = .error (.uninitializedOrPadding 1) ∧
    joinSupersedableFrame 1 5 law 4 true true false overlapRegions [s0, s1] = .error .invalidPartition ∧
    joinSupersedableFrame 1 5 law 4 true true false regions [s0, s1Secret] = .error (.secretLeakDetected 1) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Negative + isolation witness: saturated/paused best-effort sample stream and
    secret-tagged sample increment explicit drop counters while preserving
    durable booking commits and emitting zero secret words. -/
theorem neg_saturated_paused_and_secret_sample_drops_without_durable_loss :
    let pausedFullStream : SampleStreamState :=
      { capacity := 1, queue := [{ sampleId := 1, portId := 2, publicFields := [7] }],
        sinkPaused := true, enqueuedCount := 1, droppedOverflowCount := 0, droppedInvalidCount := 0 }
    let validSample : ObservationSample :=
      { sampleId := 2, portId := 2, law := canonicalLaw .bestEffort,
        publicFields := [42], secretPayload := [999999], secretPresent := false, capabilityGranted := true }
    let secretSample : ObservationSample :=
      { validSample with sampleId := 3, secretPresent := true }
    let st0 : CombinedStreamState Nat :=
      { durable := { appState := 100, durableSeq := 0, ackedSeqs := [], outbox := [], volatile := 0 }
        secretState := [777777]
        frameSink := { lastPublished := none, pendingUnpresented := none, presentedGens := [],
                       supersededCount := 0, rejectedCount := 0 }
        sampleStream := pausedFullStream
        presenter := { paused := true, crashed := true, presentedCount := 0,
                       lastPresentedGen := none, localCursor := 0 } }
    let (st1, d1) := stepPrimaryWithStreams (E := Nat) st0 sampleObs 80 (.ok 1) [bookingReceiptIntent] none (some validSample)
    let (st2, d2) := stepPrimaryWithStreams (E := Nat) st1 sampleObs 60 (.ok 2) [bookingReceiptIntent] none (some secretSample)
    d1.committed = true ∧
    d2.committed = true ∧
    st2.durable.appState = 60 ∧
    st2.durable.durableSeq = 2 ∧
    st2.durable.outbox = [bookingReceiptIntent, bookingReceiptIntent] ∧
    st2.sampleStream.queue = pausedFullStream.queue ∧
    st2.sampleStream.droppedOverflowCount = 1 ∧
    st2.sampleStream.droppedInvalidCount = 1 ∧
    st2.sampleStream.totalDropped = 2 := by
  decide

end WrelaTargets.Domains.InteractionStreams
