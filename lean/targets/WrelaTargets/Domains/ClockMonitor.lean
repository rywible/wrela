/-
  WrelaTargets.Domains.ClockMonitor: Formal Clock/Epoch Port &
  Restart-Safe Bounded Temporal Trace Monitor Semantics.

  Builds directly on `WrelaCore.Core.TracesAndDist` (`ClockSample`, `ClockEpochState`,
  `WithinTicks`, `MonitorVerdict`, `ResponseMonitorSpec`) as a Tier 0B domain module.

  Provides:
  1. Durable Clock & Monotonic Epoch Policy (`DurableClockState`, `clockStep`,
     `clockRestartSameBoot`, `clockHostRebootOrMigrate`, `clockRevalidateEpoch`,
     `clockAuthorizeLeaseChecked`, `clockElapsedSameEpoch`, `clockSkewWithin`):
     - Persists `lastAuthorizedEpoch` and `maxObservedEpoch` to enforce a strict
       monotonic epoch floor: any epoch rollback (`sample.epoch < maxObservedEpoch`
       or `< epoch`) is strictly rejected with `ClockErr.epochRollback`, preventing
       `1 -> 2 -> 1` expired-lease resurrection.
     - Identical same-epoch samples (`sample == lastSample`) accepted as `.stalled`
       with zero elapsed time claimed.
     - Advancing same-epoch samples (`sample > lastSample`) advance boot ticks.
     - Same-epoch regressions (`sample < lastSample`) strictly rejected with
       `ClockErr.sameEpochRegression` (never clamped to claim elapsed time).
     - Same-boot process restart resumes cleanly preserving deadlines and authority.
     - Host reboot or migration (`newEpoch > maxObservedEpoch`) advances
       `maxObservedEpoch` and immediately suspends time-based authority
       (`authorityValid := false`) until explicit `clockRevalidateEpoch` recovery
       verifies `st.epoch > st.lastAuthorizedEpoch` AND `st.epoch == st.maxObservedEpoch`
       plus quorum/drain evidence (failed revalidation forces `authorityValid := false`).
  2. Restart-Persistent Bounded Temporal Monitor (`PersistentTemporalMonitor`):
     - Lossless canonical serialization (`serializeMonitor` / `deserializeMonitor`)
       with proved round-trip `deserialize_serialize` and invariant-checked loader
       `deserializeMonitorChecked`.
     - Clean retirement of prior-epoch deadlines on epoch change (`.epochChanged`,
       `.hostReboot`, `.hostMigrate`) incrementing `abortedByEpochChange` so lost
       pre-reboot deadlines stay auditable without wedging `maxOpenRequests`, blocking
       `corrId` reuse, or freezing `guaranteeVerdict = .pending`, while same-boot
       `.processRestart` preserves `activeDeadlines` 100% intact.
     - Strict 5-axis diagnostic separation (`missingClock`, `assumptionViolated`,
       `guaranteeVerdict`, `operationalFault`, `activeDeadlines ≤ maxOpenRequests`).
  3. Machine-checked soundness theorems:
     - `same_boot_restart_preserves_deadlines`
     - `epoch_change_revokes_authority_until_revalidate`
     - `epoch_rollback_rejected`
     - `monitor_violation_sound_for_inf_trace` (proved by step-invariant induction
       against the independent declarative specification `InfTraceWithinDeadlines`!)
     - `stalled_clock_never_proves_eventually`
     - `monitor_memory_bounded_by_active_deadlines`
     - `deserializeMonitorChecked_sound` & `deserializeMonitorChecked_serialize`
     - Core bridges to `WrelaCore.Core.TracesAndDist.clockAdvance` and `WithinTicks`.

  Soundness discipline: strictly standard Lean foundations (`propext`, `Quot.sound`,
  `Classical.choice`), pure total definitions, zero floating-point arithmetic.
-/
import WrelaCore.Core.TracesAndDist

namespace WrelaTargets.Domains.ClockMonitor

open WrelaCore.Core.TracesAndDist

/-! ============================================================================
    1. Durable Clock & Monotonic Epoch Policy
    ============================================================================ -/

/-- Explicit error domain for durable clock transitions, epoch recovery, and
    cross-epoch timestamp guards. -/
inductive ClockErr where
  | sameEpochRegression
  | epochRollback
  | authoritySuspended
  | missingClock
  | invalidEpochZero
  | revalidationFailed
  | crossEpochComparisonForbidden
  deriving DecidableEq, BEq, Repr

/-- Classification of an accepted clock step. -/
inductive ClockTransitionKind where
  | stalled
  | advanced (delta : Nat)
  | epochChanged (oldEpoch newEpoch : Nat)
  deriving DecidableEq, BEq, Repr

/-- Explicit proof-carrying evidence required to re-establish time-based authority
    after a host reboot or migration (`newEpoch > lastAuthorizedEpoch`). -/
structure EpochRevalidationEvidence where
  expectedEpoch      : Nat
  quorumAttested     : Bool
  epochMonotoneProof : Bool
  drainCompleted     : Bool
  deriving DecidableEq, BEq, Repr

/-- Durable clock and monotonic epoch state persisted atomically with service state.
    `lastAuthorizedEpoch` and `maxObservedEpoch` enforce a strict monotonic epoch floor
    that blocks epoch rollback (`1 -> 2 -> 1`) and older-epoch revalidation (`5 -> 3`). -/
structure DurableClockState where
  epoch               : Nat
  lastAuthorizedEpoch : Nat
  maxObservedEpoch    : Nat
  lastSample          : ClockSample
  authorityValid      : Bool
  totalTicksInBoot    : Nat
  stallCount          : Nat
  deriving DecidableEq, BEq, Repr

namespace DurableClockState

/-- Initialize durable clock state at a given `(epoch, ticks)`.
    Authority is granted only when `epoch > 0`. -/
def init (epoch ticks : Nat) : DurableClockState :=
  { epoch               := epoch
    lastAuthorizedEpoch := epoch
    maxObservedEpoch    := epoch
    lastSample          := { epoch := epoch, ticks := ticks }
    authorityValid      := decide (0 < epoch)
    totalTicksInBoot    := 0
    stallCount          := 0 }

/-- Well-formedness invariant for durable monotonic clock state:
    - `lastSample.epoch = epoch` and `0 < epoch`
    - `epoch = maxObservedEpoch`
    - `lastAuthorizedEpoch ≤ maxObservedEpoch`
    - `authorityValid = true → lastAuthorizedEpoch = epoch`. -/
def WellFormed (st : DurableClockState) : Prop :=
  st.lastSample.epoch = st.epoch ∧
  0 < st.epoch ∧
  st.epoch = st.maxObservedEpoch ∧
  st.lastAuthorizedEpoch ≤ st.maxObservedEpoch ∧
  (st.authorityValid = true → st.lastAuthorizedEpoch = st.epoch)

/-- Project `DurableClockState` onto the Tier 0A `WrelaCore.Core.TracesAndDist.ClockEpochState`. -/
def toCore (st : DurableClockState) : ClockEpochState :=
  { lastEpoch      := st.epoch
    lastTicks      := st.lastSample.ticks
    authorityValid := st.authorityValid }

end DurableClockState

/-- Absolute difference on `Nat`. -/
def natAbsDiff (a b : Nat) : Nat :=
  if a ≤ b then b - a else a - b

/-- Checked elapsed-tick computation strictly within a single clock epoch.
    NEVER compares monotonic timestamps from distinct epochs and NEVER clamps regressions. -/
def clockElapsedSameEpoch (earlier later : ClockSample) : Except ClockErr Nat :=
  if earlier.epoch != later.epoch then
    .error .crossEpochComparisonForbidden
  else if later.ticks < earlier.ticks then
    .error .sameEpochRegression
  else
    .ok (later.ticks - earlier.ticks)

/-- Checked skew bound between a local authoritative clock sample and a peer sample.
    Rejects cross-epoch comparisons outright. -/
def clockSkewWithin (localSample peerSample : ClockSample) (maxSkew : Nat) :
    Except ClockErr Bool :=
  if localSample.epoch != peerSample.epoch then
    .error .crossEpochComparisonForbidden
  else
    .ok (decide (natAbsDiff localSample.ticks peerSample.ticks ≤ maxSkew))

/-- Checked durable clock progression (monotonic epoch & tick advancement policy):
    1. `sample.epoch == 0` -> rejected with `.invalidEpochZero`.
    2. `sample.epoch < st.maxObservedEpoch || sample.epoch < st.epoch` -> strictly
       rejected with `.epochRollback` (blocks expired-lease resurrection!).
    3. Same epoch, `sample.ticks < st.lastSample.ticks` -> rejected with `.sameEpochRegression`
       (never clamped to claim elapsed time).
    4. Same epoch, `sample.ticks == st.lastSample.ticks` -> accepted as `.stalled`
       with zero elapsed time added (`totalTicksInBoot` unchanged, `stallCount + 1`).
    5. Same epoch, `sample.ticks > st.lastSample.ticks` -> accepted as `.advanced delta`,
       advancing `totalTicksInBoot` by `delta = sample.ticks - st.lastSample.ticks`.
    6. Forward epoch (`sample.epoch > st.epoch` and `≥ st.maxObservedEpoch`) ->
       accepted as `.epochChanged`, updating `maxObservedEpoch := sample.epoch`,
       IMMEDIATELY suspending time-based authority (`authorityValid := false`), and
       resetting boot-local counters until `clockRevalidateEpoch` succeeds. -/
def clockStep (st : DurableClockState) (sample : ClockSample) :
    Except ClockErr (DurableClockState × ClockTransitionKind) :=
  if sample.epoch == 0 then
    .error .invalidEpochZero
  else if sample.epoch < st.maxObservedEpoch || sample.epoch < st.epoch then
    .error .epochRollback
  else if sample.epoch == st.epoch then
    if sample.ticks < st.lastSample.ticks then
      .error .sameEpochRegression
    else if sample.ticks == st.lastSample.ticks then
      .ok ({ st with
              lastSample := sample
              stallCount := st.stallCount + 1 }, .stalled)
    else
      let delta := sample.ticks - st.lastSample.ticks
      .ok ({ st with
              lastSample       := sample
              totalTicksInBoot := st.totalTicksInBoot + delta
              stallCount       := 0 }, .advanced delta)
  else
    .ok ({ epoch               := sample.epoch
           lastAuthorizedEpoch := st.lastAuthorizedEpoch
           maxObservedEpoch    := sample.epoch
           lastSample          := sample
           authorityValid      := false
           totalTicksInBoot    := 0
           stallCount          := 0 }, .epochChanged st.epoch sample.epoch)

/-- Process restart during the same boot: resumes cleanly from persisted `DurableClockState`
    preserving `authorityValid`, `totalTicksInBoot`, and `stallCount` when resuming at the
    persisted sample, advancing cleanly if `resumeSample.ticks > persisted.lastSample.ticks`,
    rejecting same-epoch regressions and epoch rollbacks, and failing closed (suspending
    authority) if the observed epoch strictly advanced across the restart. -/
def clockRestartSameBoot (persisted : DurableClockState) (resumeSample : ClockSample) :
    Except ClockErr (DurableClockState × ClockTransitionKind) :=
  if resumeSample.epoch == 0 then
    .error .invalidEpochZero
  else if resumeSample.epoch < persisted.maxObservedEpoch || resumeSample.epoch < persisted.epoch then
    .error .epochRollback
  else if resumeSample.epoch == persisted.epoch && resumeSample.ticks == persisted.lastSample.ticks then
    .ok (persisted, .stalled)
  else
    clockStep persisted resumeSample

/-- Explicit host reboot or live migration onto a strictly newer clock epoch
    (`newEpoch > persisted.epoch` and `newEpoch ≥ persisted.maxObservedEpoch`).
    Rejects epoch `0` and any epoch rollback (`newEpoch < maxObservedEpoch`),
    advances `maxObservedEpoch`, and immediately suspends authority (`authorityValid := false`). -/
def clockHostRebootOrMigrate (persisted : DurableClockState) (newEpoch newTicks : Nat) :
    Except ClockErr DurableClockState :=
  if newEpoch == 0 then
    .error .invalidEpochZero
  else if newEpoch < persisted.maxObservedEpoch || newEpoch < persisted.epoch then
    .error .epochRollback
  else if newEpoch == persisted.epoch then
    .error .revalidationFailed
  else
    .ok { epoch               := newEpoch
          lastAuthorizedEpoch := persisted.lastAuthorizedEpoch
          maxObservedEpoch    := newEpoch
          lastSample          := { epoch := newEpoch, ticks := newTicks }
          authorityValid      := false
          totalTicksInBoot    := 0
          stallCount          := 0 }

/-- Explicit monotonic epoch revalidation policy restoring time-based authority after
    reboot/migration ONLY when:
    - `st.epoch > 0`
    - `st.epoch > st.lastAuthorizedEpoch` (enforced directly on persisted state, never
      relying solely on an unchecked boolean `ev.epochMonotoneProof`!)
    - `st.epoch == st.maxObservedEpoch` (active epoch is the highest ever observed)
    - all recovery evidence bits hold for `st.epoch`.
    On success, sets `authorityValid := true` and advances `lastAuthorizedEpoch := st.epoch`. -/
def clockRevalidateEpoch (st : DurableClockState) (ev : EpochRevalidationEvidence) :
    Except ClockErr DurableClockState :=
  if st.epoch > 0 &&
     st.epoch > st.lastAuthorizedEpoch &&
     st.epoch == st.maxObservedEpoch &&
     ev.expectedEpoch == st.epoch &&
     ev.quorumAttested &&
     ev.epochMonotoneProof &&
     ev.drainCompleted then
    .ok { st with
            authorityValid      := true
            lastAuthorizedEpoch := st.epoch }
  else
    .error .revalidationFailed

/-- Checked time-based lease authorization:
    - Fails closed with `.authoritySuspended` whenever `authorityValid == false`,
      `epoch == 0`, or epoch floor invariants (`epoch == lastAuthorizedEpoch == maxObservedEpoch`)
      do not hold.
    - Fails closed with `.crossEpochComparisonForbidden` if `leaseEpoch ≠ st.epoch`.
    - Otherwise authorizes inclusively iff `st.lastSample.ticks ≤ leaseExpiryTicks`. -/
def clockAuthorizeLeaseChecked (st : DurableClockState) (leaseEpoch leaseExpiryTicks : Nat) :
    Except ClockErr Bool :=
  if !st.authorityValid || st.epoch == 0 ||
     st.epoch != st.lastAuthorizedEpoch || st.epoch != st.maxObservedEpoch then
    .error .authoritySuspended
  else if leaseEpoch != st.epoch then
    .error .crossEpochComparisonForbidden
  else
    .ok (decide (st.lastSample.ticks ≤ leaseExpiryTicks))

/-! ### Proved Durable Clock & Monotonic Epoch Theorems -/

theorem clockElapsedSameEpoch_rejects_cross_epoch (a b : ClockSample)
    (hne : a.epoch ≠ b.epoch) :
    clockElapsedSameEpoch a b = .error .crossEpochComparisonForbidden := by
  unfold clockElapsedSameEpoch
  have h : (a.epoch != b.epoch) = true := by
    simp [bne, hne]
  simp [h]

theorem clockElapsedSameEpoch_rejects_regression (a b : ClockSample)
    (heq : a.epoch = b.epoch) (hlt : b.ticks < a.ticks) :
    clockElapsedSameEpoch a b = .error .sameEpochRegression := by
  unfold clockElapsedSameEpoch
  simp [heq, hlt]

theorem clockSkewWithin_rejects_cross_epoch (a b : ClockSample) (maxSkew : Nat)
    (hne : a.epoch ≠ b.epoch) :
    clockSkewWithin a b maxSkew = .error .crossEpochComparisonForbidden := by
  unfold clockSkewWithin
  have h : (a.epoch != b.epoch) = true := by
    simp [bne, hne]
  simp [h]

theorem clockStep_rejects_epoch_rollback (st : DurableClockState) (sample : ClockSample)
    (hpos : 0 < sample.epoch)
    (hroll : sample.epoch < st.maxObservedEpoch ∨ sample.epoch < st.epoch) :
    clockStep st sample = .error .epochRollback := by
  unfold clockStep
  have hnz : (sample.epoch == 0) = false := by simp; omega
  have hrb : (decide (sample.epoch < st.maxObservedEpoch) || decide (sample.epoch < st.epoch)) = true := by
    cases hroll with
    | inl h => simp [h]
    | inr h => simp [h]
  simp [hnz, hrb]

theorem clockHostRebootOrMigrate_rejects_epoch_rollback (st : DurableClockState)
    (newEpoch newTicks : Nat) (hpos : 0 < newEpoch)
    (hroll : newEpoch < st.maxObservedEpoch ∨ newEpoch < st.epoch) :
    clockHostRebootOrMigrate st newEpoch newTicks = .error .epochRollback := by
  unfold clockHostRebootOrMigrate
  have hnz : (newEpoch == 0) = false := by simp; omega
  have hrb : (decide (newEpoch < st.maxObservedEpoch) || decide (newEpoch < st.epoch)) = true := by
    cases hroll with
    | inl h => simp [h]
    | inr h => simp [h]
  simp [hnz, hrb]

theorem clockRevalidateEpoch_rejects_non_advancing_epoch (st : DurableClockState)
    (ev : EpochRevalidationEvidence)
    (hle : st.epoch ≤ st.lastAuthorizedEpoch) :
    clockRevalidateEpoch st ev = .error .revalidationFailed := by
  unfold clockRevalidateEpoch
  have hnotgt : ¬ (st.epoch > st.lastAuthorizedEpoch) := by omega
  simp [hnotgt]

theorem clockRevalidateEpoch_rejects_stale_epoch (st : DurableClockState)
    (ev : EpochRevalidationEvidence)
    (hne : st.epoch ≠ st.maxObservedEpoch) :
    clockRevalidateEpoch st ev = .error .revalidationFailed := by
  unfold clockRevalidateEpoch
  have hbeq : (st.epoch == st.maxObservedEpoch) = false := beq_false_of_ne hne
  simp [hbeq]

theorem clockStep_identical_sample_stalled (st : DurableClockState) (hpos : 0 < st.epoch)
    (heq : st.lastSample.epoch = st.epoch) (hfloor : st.maxObservedEpoch ≤ st.epoch) :
    clockStep st st.lastSample =
      .ok ({ st with stallCount := st.stallCount + 1 }, .stalled) := by
  unfold clockStep
  have hnz : (st.lastSample.epoch == 0) = false := by
    rw [heq]; simp; omega
  have hnrb1 : ¬ (st.lastSample.epoch < st.maxObservedEpoch) := by omega
  have hnrb2 : ¬ (st.lastSample.epoch < st.epoch) := by omega
  have hsame : (st.lastSample.epoch == st.epoch) = true := by
    simp [heq]
  simp [hnz, hnrb1, hnrb2, hsame]

theorem clockStep_advancing_sample_ok (st : DurableClockState) (sample : ClockSample)
    (hpos : 0 < st.epoch) (heq : sample.epoch = st.epoch)
    (hfloor : st.maxObservedEpoch ≤ st.epoch)
    (hgt : st.lastSample.ticks < sample.ticks) :
    ∃ delta,
      0 < delta ∧
      delta = sample.ticks - st.lastSample.ticks ∧
      clockStep st sample =
        .ok ({ st with
                lastSample       := sample
                totalTicksInBoot := st.totalTicksInBoot + delta
                stallCount       := 0 }, .advanced delta) := by
  refine ⟨sample.ticks - st.lastSample.ticks, by omega, rfl, ?_⟩
  unfold clockStep
  have hnz : (sample.epoch == 0) = false := by rw [heq]; simp; omega
  have hnrb1 : ¬ (sample.epoch < st.maxObservedEpoch) := by omega
  have hnrb2 : ¬ (sample.epoch < st.epoch) := by omega
  have hsame : (sample.epoch == st.epoch) = true := by simp [heq]
  have hnlt : ¬ (sample.ticks < st.lastSample.ticks) := by omega
  have hne : (sample.ticks == st.lastSample.ticks) = false := by simp; omega
  simp [hnz, hnrb1, hnrb2, hsame, hnlt, hne]

theorem clockStep_rejects_same_epoch_regression (st : DurableClockState) (sample : ClockSample)
    (hpos : 0 < st.epoch) (heq : sample.epoch = st.epoch)
    (hfloor : st.maxObservedEpoch ≤ st.epoch)
    (hreg : sample.ticks < st.lastSample.ticks) :
    clockStep st sample = .error .sameEpochRegression := by
  unfold clockStep
  have hnz : (sample.epoch == 0) = false := by rw [heq]; simp; omega
  have hnrb1 : ¬ (sample.epoch < st.maxObservedEpoch) := by omega
  have hnrb2 : ¬ (sample.epoch < st.epoch) := by omega
  have hsame : (sample.epoch == st.epoch) = true := by simp [heq]
  simp [hnz, hnrb1, hnrb2, hsame, hreg]

/-- Direct bridge to Tier 0A `WrelaCore.Core.TracesAndDist.clockAdvance`:
    every accepted `clockStep` agrees with `clockAdvance` on `toCore`. -/
theorem clockStep_toCore_matches_core_clockAdvance (st st' : DurableClockState)
    (sample : ClockSample) (kind : ClockTransitionKind)
    (hstep : clockStep st sample = .ok (st', kind)) :
    clockAdvance st.toCore sample = .ok st'.toCore := by
  unfold clockStep at hstep
  by_cases hz : sample.epoch = 0
  · simp [hz] at hstep
  · have hzf : (sample.epoch == 0) = false := beq_false_of_ne hz
    simp only [hzf, Bool.false_eq_true, ↓reduceIte] at hstep
    by_cases hrb : (decide (sample.epoch < st.maxObservedEpoch) || decide (sample.epoch < st.epoch)) = true
    · simp [hrb] at hstep
    · simp only [hrb, Bool.false_eq_true, ↓reduceIte] at hstep
      by_cases heq : sample.epoch = st.epoch
      · have heqt : (sample.epoch == st.epoch) = true := by simp [heq]
        simp only [heqt, ↓reduceIte] at hstep
        by_cases hlt : sample.ticks < st.lastSample.ticks
        · simp [hlt] at hstep
        · simp only [hlt, ↓reduceIte] at hstep
          by_cases hteq : sample.ticks = st.lastSample.ticks
          · have hteqt : (sample.ticks == st.lastSample.ticks) = true := by simp [hteq]
            simp only [hteqt, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hstep
            rcases hstep with ⟨rfl, _⟩
            unfold clockAdvance DurableClockState.toCore
            simp [heq, hlt]
          · have hteqf : (sample.ticks == st.lastSample.ticks) = false := beq_false_of_ne hteq
            simp only [hteqf, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hstep
            rcases hstep with ⟨rfl, _⟩
            unfold clockAdvance DurableClockState.toCore
            simp [heq, hlt]
      · have heqf : (sample.epoch == st.epoch) = false := beq_false_of_ne heq
        simp only [heqf, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hstep
        rcases hstep with ⟨rfl, _⟩
        unfold clockAdvance DurableClockState.toCore
        simp [heqf]

/-- Once authority is suspended (`authorityValid = false`), no sequence of `clockStep`s
    can ever restore authority without an explicit `clockRevalidateEpoch` call! -/
theorem clockStep_preserves_suspended_authority (st st' : DurableClockState)
    (sample : ClockSample) (kind : ClockTransitionKind)
    (hsusp : st.authorityValid = false)
    (hstep : clockStep st sample = .ok (st', kind)) :
    st'.authorityValid = false := by
  unfold clockStep at hstep
  by_cases hz : sample.epoch = 0
  · simp [hz] at hstep
  · have hzf : (sample.epoch == 0) = false := beq_false_of_ne hz
    simp only [hzf, Bool.false_eq_true, ↓reduceIte] at hstep
    by_cases hrb : (decide (sample.epoch < st.maxObservedEpoch) || decide (sample.epoch < st.epoch)) = true
    · simp [hrb] at hstep
    · simp only [hrb, Bool.false_eq_true, ↓reduceIte] at hstep
      by_cases heq : sample.epoch = st.epoch
      · have heqt : (sample.epoch == st.epoch) = true := by simp [heq]
        simp only [heqt, ↓reduceIte] at hstep
        by_cases hlt : sample.ticks < st.lastSample.ticks
        · simp [hlt] at hstep
        · simp only [hlt, ↓reduceIte] at hstep
          by_cases hteq : sample.ticks = st.lastSample.ticks
          · have hteqt : (sample.ticks == st.lastSample.ticks) = true := by simp [hteq]
            simp only [hteqt, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hstep
            rcases hstep with ⟨rfl, _⟩
            exact hsusp
          · have hteqf : (sample.ticks == st.lastSample.ticks) = false := beq_false_of_ne hteq
            simp only [hteqf, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hstep
            rcases hstep with ⟨rfl, _⟩
            exact hsusp
      · have heqf : (sample.epoch == st.epoch) = false := beq_false_of_ne heq
        simp only [heqf, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hstep
        rcases hstep with ⟨rfl, _⟩
        rfl

/-- `clockStep` never decreases `maxObservedEpoch` or `epoch`. -/
theorem clockStep_epoch_monotone (st st' : DurableClockState)
    (sample : ClockSample) (kind : ClockTransitionKind)
    (hstep : clockStep st sample = .ok (st', kind)) :
    st.maxObservedEpoch ≤ st'.maxObservedEpoch ∧
    st.epoch ≤ st'.epoch ∧
    st'.lastAuthorizedEpoch = st.lastAuthorizedEpoch := by
  unfold clockStep at hstep
  by_cases hz : sample.epoch = 0
  · simp [hz] at hstep
  · have hzf : (sample.epoch == 0) = false := beq_false_of_ne hz
    simp only [hzf, Bool.false_eq_true, ↓reduceIte] at hstep
    by_cases hrb : (decide (sample.epoch < st.maxObservedEpoch) || decide (sample.epoch < st.epoch)) = true
    · simp [hrb] at hstep
    · simp only [hrb, Bool.false_eq_true, ↓reduceIte] at hstep
      have hge1 : st.maxObservedEpoch ≤ sample.epoch :=
        Nat.le_of_not_lt (fun hlt => by simp [hlt] at hrb)
      have hge2 : st.epoch ≤ sample.epoch :=
        Nat.le_of_not_lt (fun hlt => by simp [hlt] at hrb)
      by_cases heq : sample.epoch = st.epoch
      · have heqt : (sample.epoch == st.epoch) = true := by simp [heq]
        simp only [heqt, ↓reduceIte] at hstep
        by_cases hlt : sample.ticks < st.lastSample.ticks
        · simp [hlt] at hstep
        · simp only [hlt, ↓reduceIte] at hstep
          by_cases hteq : sample.ticks = st.lastSample.ticks
          · have hteqt : (sample.ticks == st.lastSample.ticks) = true := by simp [hteq]
            simp only [hteqt, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hstep
            rcases hstep with ⟨rfl, _⟩
            exact ⟨Nat.le_refl _, Nat.le_refl _, rfl⟩
          · have hteqf : (sample.ticks == st.lastSample.ticks) = false := beq_false_of_ne hteq
            simp only [hteqf, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hstep
            rcases hstep with ⟨rfl, _⟩
            exact ⟨Nat.le_refl _, Nat.le_refl _, rfl⟩
      · have heqf : (sample.epoch == st.epoch) = false := beq_false_of_ne heq
        simp only [heqf, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hstep
        rcases hstep with ⟨rfl, _⟩
        exact ⟨hge1, hge2, rfl⟩

/-- Applying a list of clock samples while skipping rejected regressions / rollbacks. -/
def applyClockSamples (st : DurableClockState) : List ClockSample → DurableClockState
  | [] => st
  | s :: rest =>
    match clockStep st s with
    | .ok (st', _) => applyClockSamples st' rest
    | .error _     => applyClockSamples st rest

theorem applyClockSamples_preserves_suspended (st : DurableClockState) (samples : List ClockSample)
    (hsusp : st.authorityValid = false) :
    (applyClockSamples st samples).authorityValid = false := by
  induction samples generalizing st with
  | nil => exact hsusp
  | cons s rest ih =>
    unfold applyClockSamples
    cases h : clockStep st s with
    | error _ => exact ih st hsusp
    | ok p =>
      rcases p with ⟨st', k⟩
      exact ih st' (clockStep_preserves_suspended_authority st st' s k hsusp h)

theorem applyClockSamples_epoch_monotone (st : DurableClockState) (samples : List ClockSample) :
    st.maxObservedEpoch ≤ (applyClockSamples st samples).maxObservedEpoch ∧
    st.epoch ≤ (applyClockSamples st samples).epoch := by
  induction samples generalizing st with
  | nil => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | cons s rest ih =>
    unfold applyClockSamples
    cases h : clockStep st s with
    | error _ => exact ih st
    | ok p =>
      rcases p with ⟨st', k⟩
      have hm := clockStep_epoch_monotone st st' s k h
      have ir := ih st'
      exact ⟨Nat.le_trans hm.1 ir.1, Nat.le_trans hm.2.1 ir.2⟩

/-- **Flagship Soundness Theorem 1 (`epoch_change_revokes_authority_until_revalidate`):**
    Any reboot or migration to a strictly newer epoch (`st.epoch < sample.epoch` and
    `st.maxObservedEpoch ≤ sample.epoch`) immediately sets `authorityValid = false`,
    advances `maxObservedEpoch := sample.epoch`, rejects any subsequent rollback to
    `oldEpoch < sample.epoch` with `.epochRollback`, causes BOTH checked lease
    authorization and Tier 0A `clockAuthorizeLease` to fail closed with
    `.authoritySuspended` across ALL subsequent `clockStep`s (zero silent recovery!),
    and restores authority ONLY when explicit `clockRevalidateEpoch` verifies
    `st'.epoch > st'.lastAuthorizedEpoch` and `st'.epoch == st'.maxObservedEpoch` plus
    recovery evidence. -/
theorem epoch_change_revokes_authority_until_revalidate
    (st : DurableClockState) (sample : ClockSample)
    (hgt : st.epoch < sample.epoch) (hfloor : st.maxObservedEpoch ≤ sample.epoch) :
    ∃ st',
      clockStep st sample = .ok (st', .epochChanged st.epoch sample.epoch) ∧
      clockHostRebootOrMigrate st sample.epoch sample.ticks = .ok st' ∧
      st'.authorityValid = false ∧
      st'.maxObservedEpoch = sample.epoch ∧
      (∀ (oldSample : ClockSample),
        0 < oldSample.epoch → oldSample.epoch < sample.epoch →
        clockStep st' oldSample = .error .epochRollback) ∧
      (∀ (samples : List ClockSample) (leaseEp expiry : Nat),
        let stLater := applyClockSamples st' samples
        stLater.authorityValid = false ∧
        clockAuthorizeLeaseChecked stLater leaseEp expiry = .error .authoritySuspended ∧
        clockAuthorizeLease stLater.toCore expiry = .error .authoritySuspended) ∧
      (∀ (ev : EpochRevalidationEvidence) (stRec : DurableClockState),
        clockRevalidateEpoch st' ev = .ok stRec →
        stRec.authorityValid = true ∧
        stRec.epoch = sample.epoch ∧
        stRec.lastAuthorizedEpoch = sample.epoch ∧
        st.lastAuthorizedEpoch < stRec.lastAuthorizedEpoch) := by
  let st' : DurableClockState :=
    { epoch               := sample.epoch
      lastAuthorizedEpoch := st.lastAuthorizedEpoch
      maxObservedEpoch    := sample.epoch
      lastSample          := sample
      authorityValid      := false
      totalTicksInBoot    := 0
      stallCount          := 0 }
  have hnz : (sample.epoch == 0) = false := by simp; omega
  have hnrb1 : ¬ (sample.epoch < st.maxObservedEpoch) := by omega
  have hnrb2 : ¬ (sample.epoch < st.epoch) := by omega
  have hneB : (sample.epoch == st.epoch) = false := by simp; omega
  refine ⟨st', ?_, ?_, rfl, rfl, ?_, ?_, ?_⟩
  · unfold clockStep
    simp [hnz, hnrb1, hnrb2, hneB, st']
  · unfold clockHostRebootOrMigrate
    simp [hnz, hnrb1, hnrb2, hneB, st']
  · intro oldSample hposOld hltOld
    exact clockStep_rejects_epoch_rollback st' oldSample hposOld (Or.inl hltOld)
  · intro samples leaseEp expiry
    dsimp only
    have hs : (applyClockSamples st' samples).authorityValid = false :=
      applyClockSamples_preserves_suspended st' samples rfl
    refine ⟨hs, ?_, ?_⟩
    · unfold clockAuthorizeLeaseChecked
      simp [hs]
    · unfold clockAuthorizeLease DurableClockState.toCore
      simp [hs]
  · intro ev stRec hrec
    unfold clockRevalidateEpoch at hrec
    by_cases hcond :
        (decide (st'.epoch > 0) && decide (st'.epoch > st'.lastAuthorizedEpoch) &&
         (st'.epoch == st'.maxObservedEpoch) && (ev.expectedEpoch == st'.epoch) &&
         ev.quorumAttested && ev.epochMonotoneProof && ev.drainCompleted) = true
    · simp only [hcond, ↓reduceIte, Except.ok.injEq] at hrec
      subst hrec
      have hgtAuth : st.lastAuthorizedEpoch < sample.epoch := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        exact hcond.1.1.1.1.1.2
      exact ⟨rfl, rfl, rfl, hgtAuth⟩
    · simp [hcond] at hrec

/-! ============================================================================
    2. Restart-Persistent Bounded Temporal Monitor (`PersistentTemporalMonitor`)
    ============================================================================ -/

/-- Single active deadline record tracked in the bounded monitor table. -/
structure DeadlineEntry where
  corrId      : Nat
  triggerTick : Nat
  deadlineK   : Nat
  epoch       : Nat
  triggerStep : Nat
  deriving DecidableEq, BEq, Repr

/-- Configuration bounds for `PersistentTemporalMonitor`. -/
structure MonitorConfig where
  defaultDeadlineK  : Nat
  maxOpenRequests   : Nat
  maxAllowedStall   : Nat
  rejectActiveReuse : Bool := true
  deriving DecidableEq, BEq, Repr

/-- Complete chronological event alphabet for the bounded temporal monitor. -/
inductive MonitorEvent where
  | clockTick (sample : ClockSample) (envOk : Bool := true)
  | missingClockStep
  | trigger (corrId : Nat) (deadlineK : Option Nat := none) (sample : Option ClockSample := none)
  | response (corrId : Nat) (sample : Option ClockSample := none)
  | cancel (corrId : Nat) (sample : Option ClockSample := none)
  | envAssumptionFail (sample : Option ClockSample := none)
  | networkPartition (durationTicks : Nat) (sample : Option ClockSample := none)
  | processRestart (resumeSample : ClockSample)
  | hostReboot (newEpoch : Nat) (newTicks : Nat)
  | hostMigrate (newEpoch : Nat) (newTicks : Nat)
  | revalidateEpoch (ev : EpochRevalidationEvidence)
  | operationalError
  deriving DecidableEq, BEq, Repr

/-- Strict 5-axis diagnostic report:
    separates `missingClock`, `assumptionViolated`, `guaranteeVerdict`, `operationalFault`,
    and bounded `activeDeadlines` count, alongside `authorityValid` and auditable
    `abortedByEpochChange`. -/
structure MonitorDiagnostics where
  missingClock         : Bool
  assumptionViolated   : Bool
  guaranteeVerdict     : MonitorVerdict
  operationalFault     : Bool
  activeDeadlines      : Nat
  authorityValid       : Bool
  abortedByEpochChange : Nat := 0
  deriving DecidableEq, BEq, Repr

/-- Restart-persistent bounded temporal monitor state (`O(active)` memory). -/
structure PersistentTemporalMonitor where
  clock                : DurableClockState
  stepCount            : Nat
  activeDeadlines      : List DeadlineEntry
  abortedByEpochChange : Nat
  guaranteeViolated    : Bool
  missingClock         : Bool
  assumptionViolated   : Bool
  operationalFault     : Bool
  deriving DecidableEq, BEq, Repr

namespace PersistentTemporalMonitor

/-- Clean initial monitor state starting from an initial `DurableClockState`. -/
def init (clk : DurableClockState) : PersistentTemporalMonitor :=
  { clock                := clk
    stepCount            := 0
    activeDeadlines      := []
    abortedByEpochChange := 0
    guaranteeViolated    := false
    missingClock         := false
    assumptionViolated   := false
    operationalFault     := false }

/-- 3-valued guarantee verdict (Contract B §2.2):
    `.violated` is permanent; `.pending` is NEVER reported as `.satisfied`. -/
def guaranteeVerdict (m : PersistentTemporalMonitor) : MonitorVerdict :=
  if m.guaranteeViolated then .violated
  else if m.activeDeadlines.isEmpty then .satisfied
  else .pending

/-- Extract full 5-axis diagnostics. -/
def diagnostics (m : PersistentTemporalMonitor) : MonitorDiagnostics :=
  { missingClock         := m.missingClock
    assumptionViolated   := m.assumptionViolated
    guaranteeVerdict     := m.guaranteeVerdict
    operationalFault     := m.operationalFault
    activeDeadlines      := m.activeDeadlines.length
    authorityValid       := m.clock.authorityValid
    abortedByEpochChange := m.abortedByEpochChange }

end PersistentTemporalMonitor

/-! ### Lossless Canonical Serialization, Deserialization & Checked Loader -/

def MONITOR_WIRE_VERSION : Nat := 1

inductive MonitorWireErr where
  | truncatedHeader
  | unsupportedVersion (ver : Nat)
  | invalidBoolTag (tag : Nat)
  | truncatedEntries
  | trailingWords
  | invalidClockInvariant
  | activeDeadlinesExceedLimit
  deriving DecidableEq, BEq, Repr

def boolToNat (b : Bool) : Nat := if b then 1 else 0

def natToBool : Nat → Except MonitorWireErr Bool
  | 0 => .ok false
  | 1 => .ok true
  | n => .error (.invalidBoolTag n)

private theorem natToBool_boolToNat (b : Bool) : natToBool (boolToNat b) = .ok b := by
  cases b <;> rfl

def serializeEntry (e : DeadlineEntry) : List Nat :=
  [e.corrId, e.triggerTick, e.deadlineK, e.epoch, e.triggerStep]

def serializeEntries : List DeadlineEntry → List Nat
  | []      => []
  | e :: es => serializeEntry e ++ serializeEntries es

def deserializeEntries : Nat → List Nat → Except MonitorWireErr (List DeadlineEntry)
  | 0, [] => .ok []
  | 0, _ :: _ => .error .trailingWords
  | n + 1, cid :: tt :: dk :: ep :: ts :: rest => do
      let tail ← deserializeEntries n rest
      pure ({ corrId := cid, triggerTick := tt, deadlineK := dk, epoch := ep, triggerStep := ts } :: tail)
  | _ + 1, _ => .error .truncatedEntries

private theorem deserializeEntries_serializeEntries (es : List DeadlineEntry) :
    deserializeEntries es.length (serializeEntries es) = .ok es := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.length_cons, serializeEntries, serializeEntry, List.cons_append, List.nil_append,
               deserializeEntries, ih, bind, Except.bind, pure, Except.pure]

/-- Canonical lossless encoding of `PersistentTemporalMonitor` for durable persistence
    across process restarts, including `lastAuthorizedEpoch`, `maxObservedEpoch`, and
    `abortedByEpochChange`. -/
def serializeMonitor (m : PersistentTemporalMonitor) : List Nat :=
  [ MONITOR_WIRE_VERSION
  , m.clock.epoch
  , m.clock.lastAuthorizedEpoch
  , m.clock.maxObservedEpoch
  , m.clock.lastSample.epoch
  , m.clock.lastSample.ticks
  , boolToNat m.clock.authorityValid
  , m.clock.totalTicksInBoot
  , m.clock.stallCount
  , m.stepCount
  , m.abortedByEpochChange
  , boolToNat m.guaranteeViolated
  , boolToNat m.missingClock
  , boolToNat m.assumptionViolated
  , boolToNat m.operationalFault
  , m.activeDeadlines.length
  ] ++ serializeEntries m.activeDeadlines

/-- Canonical decoder for persisted `PersistentTemporalMonitor` snapshots. -/
def deserializeMonitor (words : List Nat) : Except MonitorWireErr PersistentTemporalMonitor :=
  match words with
  | ver :: ep :: lastAuthEp :: maxObsEp :: lsEp :: lsTicks :: authW :: totTicks :: stallC ::
      stepC :: abortedC :: violW :: missW :: assumeW :: opW :: count :: rest =>
    if ver != MONITOR_WIRE_VERSION then
      .error (.unsupportedVersion ver)
    else do
      let auth ← natToBool authW
      let viol ← natToBool violW
      let miss ← natToBool missW
      let assm ← natToBool assumeW
      let opf  ← natToBool opW
      let entries ← deserializeEntries count rest
      pure { clock := { epoch               := ep
                        lastAuthorizedEpoch := lastAuthEp
                        maxObservedEpoch    := maxObsEp
                        lastSample          := { epoch := lsEp, ticks := lsTicks }
                        authorityValid      := auth
                        totalTicksInBoot    := totTicks
                        stallCount          := stallC }
             stepCount            := stepC
             activeDeadlines      := entries
             abortedByEpochChange := abortedC
             guaranteeViolated    := viol
             missingClock         := miss
             assumptionViolated   := assm
             operationalFault     := opf }
  | _ => .error .truncatedHeader

/-- **Proved Serialization Round-Trip (`deserialize_serialize`):**
    Persisting and restoring `PersistentTemporalMonitor` is bit-exact lossless! -/
theorem deserialize_serialize (m : PersistentTemporalMonitor) :
    deserializeMonitor (serializeMonitor m) = .ok m := by
  rcases m with ⟨⟨ep, lae, moe, ⟨lsEp, lsTicks⟩, auth, tot, stall⟩, sc, dl, ab, gv, mc, av, of⟩
  unfold serializeMonitor deserializeMonitor
  simp only [List.cons_append, List.nil_append, MONITOR_WIRE_VERSION, bne_self_eq_false,
             Bool.false_eq_true, ↓reduceIte, natToBool_boolToNat,
             deserializeEntries_serializeEntries, bind, Except.bind, pure, Except.pure]

/-- Boolean validation predicate enforcing all persisted `DurableClockState` invariants
    on untrusted wire snapshots. -/
def clockSnapshotValid (clk : DurableClockState) : Bool :=
  (clk.lastSample.epoch == clk.epoch) &&
  decide (0 < clk.epoch) &&
  (clk.epoch == clk.maxObservedEpoch) &&
  decide (clk.lastAuthorizedEpoch ≤ clk.maxObservedEpoch) &&
  (!(clk.epoch == 0) || !clk.authorityValid) &&
  (!clk.authorityValid || clk.lastAuthorizedEpoch == clk.epoch)

/-- Invariant-checked snapshot decoder: decodes the canonical wire format AND strictly
    enforces `DurableClockState.WellFormed`, `epoch = 0 → authorityValid = false`,
    `lastAuthorizedEpoch ≤ maxObservedEpoch`, and `activeDeadlines.length ≤ cfg.maxOpenRequests`. -/
def deserializeMonitorChecked (cfg : MonitorConfig) (words : List Nat) :
    Except MonitorWireErr PersistentTemporalMonitor := do
  let m ← deserializeMonitor words
  if !clockSnapshotValid m.clock then
    .error .invalidClockInvariant
  else if cfg.maxOpenRequests < m.activeDeadlines.length then
    .error .activeDeadlinesExceedLimit
  else
    .ok m

theorem deserializeMonitorChecked_sound (cfg : MonitorConfig) (words : List Nat)
    (m : PersistentTemporalMonitor)
    (hok : deserializeMonitorChecked cfg words = .ok m) :
    m.clock.WellFormed ∧
    (m.clock.epoch = 0 → m.clock.authorityValid = false) ∧
    m.clock.lastAuthorizedEpoch ≤ m.clock.maxObservedEpoch ∧
    m.activeDeadlines.length ≤ cfg.maxOpenRequests := by
  unfold deserializeMonitorChecked at hok
  cases hdes : deserializeMonitor words with
  | error e => simp [hdes, bind, Except.bind] at hok
  | ok m0 =>
    simp only [hdes, bind, Except.bind] at hok
    cases hvalid : clockSnapshotValid m0.clock with
    | false => simp [hvalid] at hok
    | true =>
      simp only [hvalid, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
      by_cases hlim : cfg.maxOpenRequests < m0.activeDeadlines.length
      · simp [hlim] at hok
      · simp only [hlim, ↓reduceIte, Except.ok.injEq] at hok
        subst hok
        unfold clockSnapshotValid at hvalid
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
                   beq_iff_eq, decide_eq_true_eq] at hvalid
        rcases hvalid with ⟨⟨⟨⟨⟨hls, hpos⟩, heqMax⟩, hleAuth⟩, _⟩, hauth⟩
        refine ⟨⟨hls, hpos, heqMax, hleAuth, ?_⟩, ?_, hleAuth, by omega⟩
        · intro ha
          cases hauth with
          | inl hf => rw [ha] at hf; cases hf
          | inr he => exact he
        · intro hz
          omega

theorem deserializeMonitorChecked_serialize (cfg : MonitorConfig)
    (m : PersistentTemporalMonitor)
    (hwf : m.clock.WellFormed)
    (hbound : m.activeDeadlines.length ≤ cfg.maxOpenRequests) :
    deserializeMonitorChecked cfg (serializeMonitor m) = .ok m := by
  rcases hwf with ⟨hls, hpos, heqMax, hleAuth, hauth⟩
  unfold deserializeMonitorChecked
  rw [deserialize_serialize]
  have hvalid : clockSnapshotValid m.clock = true := by
    unfold clockSnapshotValid
    have hnz : (m.clock.epoch == 0) = false := by simp; omega
    have hmaxEq : (m.clock.epoch == m.clock.maxObservedEpoch) = true := by simp [heqMax]
    have ha : (!m.clock.authorityValid || (m.clock.lastAuthorizedEpoch == m.clock.epoch)) = true := by
      cases hval : m.clock.authorityValid with
      | false => simp
      | true => simp [hauth hval]
    simp [hls, hpos, hmaxEq, hleAuth, hnz, ha]
  have hnlim : ¬ (cfg.maxOpenRequests < m.activeDeadlines.length) := by omega
  simp [bind, Except.bind, hvalid, hnlim]

/-! ### Bounded Monitor Transition Function (`stepPersistentMonitor`) -/

/-- Test whether an active deadline entry has strictly exceeded its inclusive deadline `K`
    at the current clock `(epoch, ticks)`.
    NEVER compares across unrelated epochs (`e.epoch == clk.epoch` required!). -/
def entryExpiredAt (clk : DurableClockState) (e : DeadlineEntry) : Bool :=
  e.epoch == clk.epoch && decide (e.triggerTick + e.deadlineK < clk.lastSample.ticks)

/-- Apply a clock sample to a monitor state, updating clock, stall assumption check,
    expiring same-epoch deadlines whose elapsed ticks exceed `deadlineK`, and cleanly
    retiring prior-epoch deadlines on epoch change (incrementing `abortedByEpochChange`).
    Returns `(updatedMonitor, sampleAccepted)`. -/
def applyClockSampleToMonitor (cfg : MonitorConfig) (m : PersistentTemporalMonitor)
    (sample : ClockSample) : PersistentTemporalMonitor × Bool :=
  match clockStep m.clock sample with
  | .error .sameEpochRegression =>
    ({ m with assumptionViolated := true }, false)
  | .error .epochRollback =>
    ({ m with assumptionViolated := true, operationalFault := true }, false)
  | .error _ =>
    ({ m with operationalFault := true }, false)
  | .ok (clk', .stalled) =>
    let stallViol := decide (cfg.maxAllowedStall < clk'.stallCount)
    ({ m with
        clock              := clk'
        assumptionViolated := m.assumptionViolated || stallViol }, true)
  | .ok (clk', .advanced _) =>
    let anyExpired := m.activeDeadlines.any (entryExpiredAt clk')
    let remaining := m.activeDeadlines.filter (fun e => !entryExpiredAt clk' e)
    ({ m with
        clock             := clk'
        activeDeadlines   := remaining
        guaranteeViolated := m.guaranteeViolated || anyExpired }, true)
  | .ok (clk', .epochChanged _ _) =>
    -- Epoch changed: immediately suspend authority and cleanly retire prior-epoch
    -- deadlines (incrementing `abortedByEpochChange`) so pre-reboot entries never
    -- wedge `maxOpenRequests`, block `corrId` reuse, or freeze `.pending`!
    ({ m with
        clock                := clk'
        activeDeadlines      := []
        abortedByEpochChange := m.abortedByEpochChange + m.activeDeadlines.length }, true)

/-- Apply an optional clock sample before handling an event. -/
def applyOptSample (cfg : MonitorConfig) (m : PersistentTemporalMonitor)
    (sampleOpt : Option ClockSample) : PersistentTemporalMonitor × Bool :=
  match sampleOpt with
  | none   => (m, true)
  | some s => applyClockSampleToMonitor cfg m s

/-- Single chronological step of `PersistentTemporalMonitor`. -/
def stepPersistentMonitor (cfg : MonitorConfig) (m : PersistentTemporalMonitor)
    (ev : MonitorEvent) : PersistentTemporalMonitor :=
  let mNext : PersistentTemporalMonitor :=
    match ev with
    | .clockTick sample envOk =>
      let (m1, _) := applyClockSampleToMonitor cfg m sample
      { m1 with assumptionViolated := m1.assumptionViolated || !envOk }
    | .missingClockStep =>
      { m with missingClock := true }
    | .trigger corrId deadlineOpt sampleOpt =>
      let (m1, ok) := applyOptSample cfg m sampleOpt
      if !ok then
        m1
      else if m1.clock.epoch == 0 then
        { m1 with missingClock := true }
      else if cfg.rejectActiveReuse && m1.activeDeadlines.any (fun e => e.corrId == corrId) then
        { m1 with operationalFault := true }
      else if cfg.maxOpenRequests ≤ m1.activeDeadlines.length then
        { m1 with operationalFault := true }
      else
        let entry : DeadlineEntry :=
          { corrId      := corrId
            triggerTick := m1.clock.lastSample.ticks
            deadlineK   := deadlineOpt.getD cfg.defaultDeadlineK
            epoch       := m1.clock.epoch
            triggerStep := m.stepCount }
        { m1 with activeDeadlines := m1.activeDeadlines ++ [entry] }
    | .response corrId sampleOpt =>
      let (m1, ok) := applyOptSample cfg m sampleOpt
      if !ok then
        m1
      else
        let remaining := m1.activeDeadlines.filter (fun e => !(e.corrId == corrId && e.epoch == m1.clock.epoch))
        { m1 with activeDeadlines := remaining }
    | .cancel corrId sampleOpt =>
      let (m1, ok) := applyOptSample cfg m sampleOpt
      if !ok then
        m1
      else
        let remaining := m1.activeDeadlines.filter (fun e => !(e.corrId == corrId && e.epoch == m1.clock.epoch))
        { m1 with activeDeadlines := remaining }
    | .envAssumptionFail sampleOpt =>
      let (m1, _) := applyOptSample cfg m sampleOpt
      { m1 with assumptionViolated := true }
    | .networkPartition durationTicks sampleOpt =>
      let sample : ClockSample :=
        match sampleOpt with
        | some s => s
        | none   => { epoch := m.clock.epoch, ticks := m.clock.lastSample.ticks + durationTicks }
      let (m1, _) := applyClockSampleToMonitor cfg m sample
      m1
    | .processRestart resumeSample =>
      -- Persists full state across process restart (`serializeMonitor` -> `deserializeMonitor`)
      -- and resumes cleanly via `clockRestartSameBoot` preserving `activeDeadlines` 100%
      -- intact on same-boot restart (retiring them only if an actual epoch change occurred).
      let restored :=
        match deserializeMonitor (serializeMonitor m) with
        | .ok mRest => mRest
        | .error _  => { m with operationalFault := true }
      match clockRestartSameBoot restored.clock resumeSample with
      | .error .sameEpochRegression =>
        { restored with assumptionViolated := true }
      | .error .epochRollback =>
        { restored with assumptionViolated := true, operationalFault := true }
      | .error _ =>
        { restored with operationalFault := true }
      | .ok (clk', .stalled) =>
        { restored with clock := clk' }
      | .ok (clk', .advanced _) =>
        let anyExpired := restored.activeDeadlines.any (entryExpiredAt clk')
        let remaining := restored.activeDeadlines.filter (fun e => !entryExpiredAt clk' e)
        { restored with
            clock             := clk'
            activeDeadlines   := remaining
            guaranteeViolated := restored.guaranteeViolated || anyExpired }
      | .ok (clk', .epochChanged _ _) =>
        { restored with
            clock                := clk'
            activeDeadlines      := []
            abortedByEpochChange := restored.abortedByEpochChange + restored.activeDeadlines.length }
    | .hostReboot newEpoch newTicks =>
      match clockHostRebootOrMigrate m.clock newEpoch newTicks with
      | .ok clk' =>
        { m with
            clock                := clk'
            activeDeadlines      := []
            abortedByEpochChange := m.abortedByEpochChange + m.activeDeadlines.length }
      | .error .epochRollback =>
        { m with assumptionViolated := true, operationalFault := true }
      | .error _ =>
        { m with operationalFault := true }
    | .hostMigrate newEpoch newTicks =>
      match clockHostRebootOrMigrate m.clock newEpoch newTicks with
      | .ok clk' =>
        { m with
            clock                := clk'
            activeDeadlines      := []
            abortedByEpochChange := m.abortedByEpochChange + m.activeDeadlines.length }
      | .error .epochRollback =>
        { m with assumptionViolated := true, operationalFault := true }
      | .error _ =>
        { m with operationalFault := true }
    | .revalidateEpoch evRec =>
      match clockRevalidateEpoch m.clock evRec with
      | .ok clk' => { m with clock := clk' }
      | .error _ =>
        -- Fail-closed on bad revalidation: force `authorityValid := false` and flag fault.
        { m with
            clock            := { m.clock with authorityValid := false }
            operationalFault := true }
    | .operationalError =>
      { m with operationalFault := true }
  { mNext with stepCount := m.stepCount + 1 }

/-- Run the bounded temporal monitor from a given starting state over a trace. -/
def runMonitorFrom (cfg : MonitorConfig) (m0 : PersistentTemporalMonitor)
    (trace : FinTrace MonitorEvent) : PersistentTemporalMonitor :=
  trace.foldl (stepPersistentMonitor cfg) m0

/-- Run the bounded temporal monitor from an initial `DurableClockState`. -/
def runMonitor (cfg : MonitorConfig) (initClk : DurableClockState)
    (trace : FinTrace MonitorEvent) : PersistentTemporalMonitor :=
  runMonitorFrom cfg (PersistentTemporalMonitor.init initClk) trace

/-! ============================================================================
    3. Flagship Soundness Theorems (Bounded Memory, Restart, Stalled Clock,
       Non-Circular Infinite-Trace Violation Soundness & Core Bridge)
    ============================================================================ -/

/-! ### 3.1 Bounded Memory Theorem (`monitor_memory_bounded_by_active_deadlines`) -/

private theorem applyClockSampleToMonitor_len_le (cfg : MonitorConfig)
    (m : PersistentTemporalMonitor) (sample : ClockSample) :
    (applyClockSampleToMonitor cfg m sample).1.activeDeadlines.length ≤
      m.activeDeadlines.length := by
  unfold applyClockSampleToMonitor
  cases h : clockStep m.clock sample with
  | error e => cases e <;> simp
  | ok p =>
    rcases p with ⟨clk', kind⟩
    cases kind with
    | stalled => simp
    | advanced _ =>
      dsimp only
      exact List.length_filter_le _ _
    | epochChanged _ _ => simp

private theorem applyOptSample_len_le (cfg : MonitorConfig)
    (m : PersistentTemporalMonitor) (sampleOpt : Option ClockSample) :
    (applyOptSample cfg m sampleOpt).1.activeDeadlines.length ≤
      m.activeDeadlines.length := by
  cases sampleOpt with
  | none => exact Nat.le_refl _
  | some s => exact applyClockSampleToMonitor_len_le cfg m s

theorem stepPersistentMonitor_active_len_le (cfg : MonitorConfig)
    (m : PersistentTemporalMonitor) (ev : MonitorEvent)
    (hbound : m.activeDeadlines.length ≤ cfg.maxOpenRequests) :
    (stepPersistentMonitor cfg m ev).activeDeadlines.length ≤ cfg.maxOpenRequests := by
  cases ev with
  | clockTick s envOk =>
    unfold stepPersistentMonitor
    dsimp only
    exact Nat.le_trans (applyClockSampleToMonitor_len_le cfg m s) hbound
  | missingClockStep =>
    unfold stepPersistentMonitor
    dsimp only
    exact hbound
  | trigger corrId dkOpt sOpt =>
    unfold stepPersistentMonitor
    dsimp only
    have h1 := applyOptSample_len_le cfg m sOpt
    cases hok : (applyOptSample cfg m sOpt).2 with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      exact Nat.le_trans h1 hbound
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases hzero : ((applyOptSample cfg m sOpt).1.clock.epoch == 0) with
      | true =>
        simp only [↓reduceIte]
        exact Nat.le_trans h1 hbound
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases hreuse : (cfg.rejectActiveReuse &&
            (applyOptSample cfg m sOpt).1.activeDeadlines.any (fun e => e.corrId == corrId)) with
        | true =>
          simp only [↓reduceIte]
          exact Nat.le_trans h1 hbound
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hcap : cfg.maxOpenRequests ≤ (applyOptSample cfg m sOpt).1.activeDeadlines.length
          · simp only [hcap, ↓reduceIte]
            exact Nat.le_trans h1 hbound
          · simp only [hcap, ↓reduceIte, List.length_append, List.length_singleton]
            omega
  | response corrId sOpt =>
    unfold stepPersistentMonitor
    dsimp only
    have h1 := applyOptSample_len_le cfg m sOpt
    cases hok : (applyOptSample cfg m sOpt).2 with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      exact Nat.le_trans h1 hbound
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_trans h1 hbound)
  | cancel corrId sOpt =>
    unfold stepPersistentMonitor
    dsimp only
    have h1 := applyOptSample_len_le cfg m sOpt
    cases hok : (applyOptSample cfg m sOpt).2 with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      exact Nat.le_trans h1 hbound
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_trans h1 hbound)
  | envAssumptionFail sOpt =>
    unfold stepPersistentMonitor
    dsimp only
    exact Nat.le_trans (applyOptSample_len_le cfg m sOpt) hbound
  | networkPartition dur sOpt =>
    unfold stepPersistentMonitor
    dsimp only
    exact Nat.le_trans (applyClockSampleToMonitor_len_le cfg m _) hbound
  | processRestart s =>
    unfold stepPersistentMonitor
    dsimp only
    rw [deserialize_serialize]
    dsimp only
    cases h : clockRestartSameBoot m.clock s with
    | error e => cases e <;> exact hbound
    | ok p =>
      rcases p with ⟨clk', kind⟩
      cases kind with
      | stalled => exact hbound
      | advanced _ =>
        dsimp only
        exact Nat.le_trans (List.length_filter_le _ _) hbound
      | epochChanged _ _ => exact Nat.zero_le _
  | hostReboot ep tk =>
    unfold stepPersistentMonitor
    dsimp only
    cases h : clockHostRebootOrMigrate m.clock ep tk with
    | ok _ => exact Nat.zero_le _
    | error e => cases e <;> exact hbound
  | hostMigrate ep tk =>
    unfold stepPersistentMonitor
    dsimp only
    cases h : clockHostRebootOrMigrate m.clock ep tk with
    | ok _ => exact Nat.zero_le _
    | error e => cases e <;> exact hbound
  | revalidateEpoch evRec =>
    unfold stepPersistentMonitor
    dsimp only
    cases h : clockRevalidateEpoch m.clock evRec <;> exact hbound
  | operationalError =>
    unfold stepPersistentMonitor
    dsimp only
    exact hbound

/-- **Flagship Soundness Theorem 2 (`monitor_memory_bounded_by_active_deadlines`):**
    The active deadline table length is ALWAYS bounded strictly by `cfg.maxOpenRequests`
    for ANY trace of ANY length `T` (strictly `O(active)` memory independent of `T`!). -/
theorem monitor_memory_bounded_by_active_deadlines (cfg : MonitorConfig)
    (m0 : PersistentTemporalMonitor) (trace : FinTrace MonitorEvent)
    (hinit : m0.activeDeadlines.length ≤ cfg.maxOpenRequests) :
    (runMonitorFrom cfg m0 trace).activeDeadlines.length ≤ cfg.maxOpenRequests := by
  induction trace generalizing m0 with
  | nil => exact hinit
  | cons ev rest ih =>
    unfold runMonitorFrom
    simp only [List.foldl_cons]
    exact ih (stepPersistentMonitor cfg m0 ev)
      (stepPersistentMonitor_active_len_le cfg m0 ev hinit)

theorem runMonitor_memory_bounded (cfg : MonitorConfig) (initClk : DurableClockState)
    (trace : FinTrace MonitorEvent) :
    (runMonitor cfg initClk trace).activeDeadlines.length ≤ cfg.maxOpenRequests :=
  monitor_memory_bounded_by_active_deadlines cfg (PersistentTemporalMonitor.init initClk) trace
    (Nat.zero_le _)

/-! ### 3.2 Same-Boot Restart Equivalence (`same_boot_restart_preserves_deadlines`) -/

/-- Pointwise list relation (self-contained without Mathlib). -/
private inductive ListRel {α : Type} (R : α → α → Prop) : List α → List α → Prop
  | nil : ListRel R [] []
  | cons {a b : α} {xs ys : List α} : R a b → ListRel R xs ys → ListRel R (a :: xs) (b :: ys)

/-- Exact equivalence of two monitor states up to the `stepCount` / `triggerStep` audit counter. -/
private def DeadlineEquivModStep (e1 e2 : DeadlineEntry) : Prop :=
  e1.corrId = e2.corrId ∧
  e1.triggerTick = e2.triggerTick ∧
  e1.deadlineK = e2.deadlineK ∧
  e1.epoch = e2.epoch

private def MonitorEquivModStep (m1 m2 : PersistentTemporalMonitor) : Prop :=
  m1.clock = m2.clock ∧
  ListRel DeadlineEquivModStep m1.activeDeadlines m2.activeDeadlines ∧
  m1.abortedByEpochChange = m2.abortedByEpochChange ∧
  m1.guaranteeViolated = m2.guaranteeViolated ∧
  m1.missingClock = m2.missingClock ∧
  m1.assumptionViolated = m2.assumptionViolated ∧
  m1.operationalFault = m2.operationalFault

private theorem forall2_length_eq {α : Type} {R : α → α → Prop} {xs ys : List α}
    (h : ListRel R xs ys) : xs.length = ys.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

private theorem forall2_any_eq {α : Type} {R : α → α → Prop} {p : α → Bool}
    (hpres : ∀ a b, R a b → p a = p b) {xs ys : List α}
    (h : ListRel R xs ys) : xs.any p = ys.any p := by
  induction h with
  | nil => rfl
  | cons hab _ ih => simp [hpres _ _ hab, ih]

private theorem forall2_filter {α : Type} {R : α → α → Prop} {p : α → Bool}
    (hpres : ∀ a b, R a b → p a = p b) {xs ys : List α}
    (h : ListRel R xs ys) : ListRel R (xs.filter p) (ys.filter p) := by
  induction h with
  | nil => exact ListRel.nil
  | cons hab _ ih =>
    simp only [List.filter_cons, hpres _ _ hab]
    split
    · exact ListRel.cons hab ih
    · exact ih

private theorem forall2_append {α : Type} {R : α → α → Prop} {xs1 ys1 xs2 ys2 : List α}
    (h1 : ListRel R xs1 ys1) (h2 : ListRel R xs2 ys2) :
    ListRel R (xs1 ++ xs2) (ys1 ++ ys2) := by
  induction h1 with
  | nil => exact h2
  | cons hab _ ih => exact ListRel.cons hab ih

private theorem deadlineEquiv_refl (es : List DeadlineEntry) :
    ListRel DeadlineEquivModStep es es := by
  induction es with
  | nil => exact ListRel.nil
  | cons e rest ih => exact ListRel.cons ⟨rfl, rfl, rfl, rfl⟩ ih

private theorem applyClockSample_preserves_equiv (cfg : MonitorConfig)
    {m1 m2 : PersistentTemporalMonitor} (heq : MonitorEquivModStep m1 m2) (s : ClockSample) :
    MonitorEquivModStep (applyClockSampleToMonitor cfg m1 s).1
                        (applyClockSampleToMonitor cfg m2 s).1 ∧
    (applyClockSampleToMonitor cfg m1 s).2 = (applyClockSampleToMonitor cfg m2 s).2 := by
  rcases heq with ⟨hclk, hdl, hab, hgv, hmc, hav, hof⟩
  unfold applyClockSampleToMonitor
  rw [hclk]
  cases hcs : clockStep m2.clock s with
  | error e =>
    cases e <;>
      exact ⟨⟨rfl, hdl, hab, hgv, hmc, by first | rfl | exact hav, by first | rfl | exact hof⟩, rfl⟩
  | ok p =>
    rcases p with ⟨clk', kind⟩
    cases kind with
    | stalled =>
      exact ⟨⟨rfl, hdl, hab, hgv, hmc, by simp [hav], hof⟩, rfl⟩
    | advanced _ =>
      have hexp : ∀ a b, DeadlineEquivModStep a b → entryExpiredAt clk' a = entryExpiredAt clk' b := by
        intro a b ⟨_, htt, hdk, hep⟩; unfold entryExpiredAt; rw [htt, hdk, hep]
      have hany := forall2_any_eq hexp hdl
      have hflt := forall2_filter (p := fun e => !entryExpiredAt clk' e) (fun a b hab => by rw [hexp a b hab]) hdl
      exact ⟨⟨rfl, hflt, hab, by dsimp only; rw [hgv, hany], hmc, hav, hof⟩, rfl⟩
    | epochChanged _ _ =>
      exact ⟨⟨rfl, ListRel.nil, by rw [hab, forall2_length_eq hdl], hgv, hmc, hav, hof⟩, rfl⟩

private theorem applyOptSample_preserves_equiv (cfg : MonitorConfig)
    {m1 m2 : PersistentTemporalMonitor} (heq : MonitorEquivModStep m1 m2) (sOpt : Option ClockSample) :
    MonitorEquivModStep (applyOptSample cfg m1 sOpt).1 (applyOptSample cfg m2 sOpt).1 ∧
    (applyOptSample cfg m1 sOpt).2 = (applyOptSample cfg m2 sOpt).2 := by
  cases sOpt with
  | none => exact ⟨heq, rfl⟩
  | some s => exact applyClockSample_preserves_equiv cfg heq s

private theorem stepPersistentMonitor_preserves_equiv (cfg : MonitorConfig)
    {m1 m2 : PersistentTemporalMonitor} (heq : MonitorEquivModStep m1 m2) (ev : MonitorEvent) :
    MonitorEquivModStep (stepPersistentMonitor cfg m1 ev) (stepPersistentMonitor cfg m2 ev) := by
  cases ev with
  | clockTick s envOk =>
    unfold stepPersistentMonitor; dsimp only
    have ⟨h1, _⟩ := applyClockSample_preserves_equiv cfg heq s
    rcases h1 with ⟨hc, hd, hab, hg, hm, ha, ho⟩
    exact ⟨hc, hd, hab, hg, hm, by simp [ha], ho⟩
  | missingClockStep =>
    unfold stepPersistentMonitor; dsimp only
    rcases heq with ⟨hc, hd, hab, hg, _, ha, ho⟩
    exact ⟨hc, hd, hab, hg, rfl, ha, ho⟩
  | trigger corrId dkOpt sOpt =>
    unfold stepPersistentMonitor; dsimp only
    have ⟨h1, hokEq⟩ := applyOptSample_preserves_equiv cfg heq sOpt
    rw [hokEq]
    cases hok : (applyOptSample cfg m2 sOpt).2 with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      exact h1
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rcases h1 with ⟨hc, hd, hab, hg, hm, ha, ho⟩
      rw [hc]
      cases hzero : ((applyOptSample cfg m2 sOpt).1.clock.epoch == 0) with
      | true =>
        simp only [↓reduceIte]
        exact ⟨rfl, hd, hab, hg, rfl, ha, ho⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hany := forall2_any_eq (p := fun e : DeadlineEntry => e.corrId == corrId)
          (fun a b hab => by rw [hab.1]) hd
        rw [hany]
        cases hre : (cfg.rejectActiveReuse &&
            (applyOptSample cfg m2 sOpt).1.activeDeadlines.any (fun e => e.corrId == corrId)) with
        | true =>
          simp only [↓reduceIte]
          exact ⟨rfl, hd, hab, hg, hm, ha, rfl⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [forall2_length_eq hd]
          by_cases hcap : cfg.maxOpenRequests ≤ (applyOptSample cfg m2 sOpt).1.activeDeadlines.length
          · simp only [hcap, ↓reduceIte]
            exact ⟨rfl, hd, hab, hg, hm, ha, rfl⟩
          · simp only [hcap, ↓reduceIte]
            refine ⟨rfl, forall2_append hd (ListRel.cons ?_ ListRel.nil), hab, hg, hm, ha, ho⟩
            exact ⟨rfl, rfl, rfl, rfl⟩
  | response corrId sOpt =>
    unfold stepPersistentMonitor; dsimp only
    have ⟨h1, hokEq⟩ := applyOptSample_preserves_equiv cfg heq sOpt
    rw [hokEq]
    cases hok : (applyOptSample cfg m2 sOpt).2 with
    | false => simp only [Bool.not_false, ↓reduceIte]; exact h1
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rcases h1 with ⟨hc, hd, hab, hg, hm, ha, ho⟩
      rw [hc]
      have hflt := forall2_filter
        (p := fun e : DeadlineEntry => !(e.corrId == corrId && e.epoch == (applyOptSample cfg m2 sOpt).1.clock.epoch))
        (fun a b hab => by rw [hab.1, hab.2.2.2]) hd
      exact ⟨rfl, hflt, hab, hg, hm, ha, ho⟩
  | cancel corrId sOpt =>
    unfold stepPersistentMonitor; dsimp only
    have ⟨h1, hokEq⟩ := applyOptSample_preserves_equiv cfg heq sOpt
    rw [hokEq]
    cases hok : (applyOptSample cfg m2 sOpt).2 with
    | false => simp only [Bool.not_false, ↓reduceIte]; exact h1
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rcases h1 with ⟨hc, hd, hab, hg, hm, ha, ho⟩
      rw [hc]
      have hflt := forall2_filter
        (p := fun e : DeadlineEntry => !(e.corrId == corrId && e.epoch == (applyOptSample cfg m2 sOpt).1.clock.epoch))
        (fun a b hab => by rw [hab.1, hab.2.2.2]) hd
      exact ⟨rfl, hflt, hab, hg, hm, ha, ho⟩
  | envAssumptionFail sOpt =>
    unfold stepPersistentMonitor; dsimp only
    have ⟨h1, _⟩ := applyOptSample_preserves_equiv cfg heq sOpt
    rcases h1 with ⟨hc, hd, hab, hg, hm, _, ho⟩
    exact ⟨hc, hd, hab, hg, hm, rfl, ho⟩
  | networkPartition dur sOpt =>
    unfold stepPersistentMonitor; dsimp only
    rw [heq.1]
    exact (applyClockSample_preserves_equiv cfg heq _).1
  | processRestart s =>
    unfold stepPersistentMonitor; dsimp only
    rw [deserialize_serialize, deserialize_serialize]; dsimp only
    rcases heq with ⟨hc, hd, hab, hg, hm, ha, ho⟩
    rw [hc]
    cases hcr : clockRestartSameBoot m2.clock s with
    | error e =>
      cases e <;>
        exact ⟨rfl, hd, hab, hg, hm, by first | rfl | exact ha, by first | rfl | exact ho⟩
    | ok p =>
      rcases p with ⟨clk', kind⟩
      cases kind with
      | stalled => exact ⟨rfl, hd, hab, hg, hm, ha, ho⟩
      | advanced _ =>
        have hexp : ∀ a b, DeadlineEquivModStep a b → entryExpiredAt clk' a = entryExpiredAt clk' b := by
          intro a b ⟨_, htt, hdk, hep⟩; unfold entryExpiredAt; rw [htt, hdk, hep]
        have hany := forall2_any_eq hexp hd
        have hflt := forall2_filter (p := fun e => !entryExpiredAt clk' e) (fun a b hab => by rw [hexp a b hab]) hd
        exact ⟨rfl, hflt, hab, by dsimp only; rw [hg, hany], hm, ha, ho⟩
      | epochChanged _ _ =>
        exact ⟨rfl, ListRel.nil, by rw [hab, forall2_length_eq hd], hg, hm, ha, ho⟩
  | hostReboot ep tk =>
    unfold stepPersistentMonitor; dsimp only
    rcases heq with ⟨hc, hd, hab, hg, hm, ha, ho⟩
    rw [hc]
    cases clockHostRebootOrMigrate m2.clock ep tk with
    | ok _ => exact ⟨rfl, ListRel.nil, by rw [hab, forall2_length_eq hd], hg, hm, ha, ho⟩
    | error e =>
      cases e <;>
        exact ⟨rfl, hd, hab, hg, hm, by first | rfl | exact ha, by first | rfl | exact ho⟩
  | hostMigrate ep tk =>
    unfold stepPersistentMonitor; dsimp only
    rcases heq with ⟨hc, hd, hab, hg, hm, ha, ho⟩
    rw [hc]
    cases clockHostRebootOrMigrate m2.clock ep tk with
    | ok _ => exact ⟨rfl, ListRel.nil, by rw [hab, forall2_length_eq hd], hg, hm, ha, ho⟩
    | error e =>
      cases e <;>
        exact ⟨rfl, hd, hab, hg, hm, by first | rfl | exact ha, by first | rfl | exact ho⟩
  | revalidateEpoch evRec =>
    unfold stepPersistentMonitor; dsimp only
    rcases heq with ⟨hc, hd, hab, hg, hm, ha, ho⟩
    rw [hc]
    cases clockRevalidateEpoch m2.clock evRec with
    | ok _ => exact ⟨rfl, hd, hab, hg, hm, ha, ho⟩
    | error _ => exact ⟨rfl, hd, hab, hg, hm, ha, rfl⟩
  | operationalError =>
    unfold stepPersistentMonitor; dsimp only
    rcases heq with ⟨hc, hd, hab, hg, hm, ha, _⟩
    exact ⟨hc, hd, hab, hg, hm, ha, rfl⟩

private theorem runMonitorFrom_preserves_equiv (cfg : MonitorConfig)
    (suffix : FinTrace MonitorEvent) {m1 m2 : PersistentTemporalMonitor}
    (heq : MonitorEquivModStep m1 m2) :
    MonitorEquivModStep (runMonitorFrom cfg m1 suffix) (runMonitorFrom cfg m2 suffix) := by
  induction suffix generalizing m1 m2 with
  | nil => exact heq
  | cons ev rest ih =>
    unfold runMonitorFrom; simp only [List.foldl_cons]
    exact ih (stepPersistentMonitor_preserves_equiv cfg heq ev)

private theorem listRel_isEmpty_eq {α : Type} {R : α → α → Prop} {xs ys : List α}
    (h : ListRel R xs ys) : xs.isEmpty = ys.isEmpty := by
  cases h <;> rfl

private theorem monitorEquiv_diagnostics_eq {m1 m2 : PersistentTemporalMonitor}
    (heq : MonitorEquivModStep m1 m2) :
    m1.guaranteeVerdict = m2.guaranteeVerdict ∧ m1.diagnostics = m2.diagnostics := by
  rcases heq with ⟨hc, hd, hab, hg, hm, ha, ho⟩
  have hlen := forall2_length_eq hd
  have hemp := listRel_isEmpty_eq hd
  have hgv : m1.guaranteeVerdict = m2.guaranteeVerdict := by
    unfold PersistentTemporalMonitor.guaranteeVerdict
    rw [hg, hemp]
  refine ⟨hgv, ?_⟩
  unfold PersistentTemporalMonitor.diagnostics
  rw [hm, ha, hgv, ho, hlen, hc, hab]

private theorem stepPersistentMonitor_processRestart_same_sample
    (cfg : MonitorConfig) (m : PersistentTemporalMonitor)
    (hpos : 0 < m.clock.epoch) (heq : m.clock.lastSample.epoch = m.clock.epoch)
    (hfloor : m.clock.maxObservedEpoch ≤ m.clock.epoch) :
    stepPersistentMonitor cfg m (.processRestart m.clock.lastSample) =
      { m with stepCount := m.stepCount + 1 } := by
  unfold stepPersistentMonitor
  dsimp only
  rw [deserialize_serialize]
  dsimp only
  unfold clockRestartSameBoot
  have hnz : (m.clock.lastSample.epoch == 0) = false := by rw [heq]; simp; omega
  have hnrb1 : ¬ (m.clock.lastSample.epoch < m.clock.maxObservedEpoch) := by omega
  have hnrb2 : ¬ (m.clock.lastSample.epoch < m.clock.epoch) := by omega
  have hsame : (m.clock.lastSample.epoch == m.clock.epoch) = true := by simp [heq]
  simp [hnz, hnrb1, hnrb2, hsame]

/-- **Flagship Soundness Theorem 3 (`same_boot_restart_preserves_deadlines`):**
    1. Serializing a monitor state `m` (persisting `(clock, activeDeadlines, abortedByEpochChange, flags)`)
       and restoring it via `deserializeMonitor` yields the EXACT same state, active
       deadlines, and `guaranteeVerdict` across ANY subsequent event suffix `suffix` as
       uninterrupted execution without restart!
    2. Furthermore, an explicit `.processRestart m.clock.lastSample` event during the
       same boot preserves every single active deadline, correlation key, clock epoch,
       authority bit, and produces the EXACT same `guaranteeVerdict` AND full 5-axis
       `diagnostics` across ANY subsequent suffix trace `suffix` as uninterrupted execution! -/
theorem same_boot_restart_preserves_deadlines
    (cfg : MonitorConfig) (m : PersistentTemporalMonitor) (suffix : FinTrace MonitorEvent)
    (hpos : 0 < m.clock.epoch) (heq : m.clock.lastSample.epoch = m.clock.epoch)
    (hfloor : m.clock.maxObservedEpoch ≤ m.clock.epoch) :
    (∃ mRestored,
      deserializeMonitor (serializeMonitor m) = .ok mRestored ∧
      runMonitorFrom cfg mRestored suffix = runMonitorFrom cfg m suffix ∧
      (runMonitorFrom cfg mRestored suffix).activeDeadlines =
        (runMonitorFrom cfg m suffix).activeDeadlines ∧
      (runMonitorFrom cfg mRestored suffix).guaranteeVerdict =
        (runMonitorFrom cfg m suffix).guaranteeVerdict) ∧
    (let mRestart := stepPersistentMonitor cfg m (.processRestart m.clock.lastSample)
     mRestart.activeDeadlines = m.activeDeadlines ∧
     mRestart.clock = m.clock ∧
     (runMonitorFrom cfg mRestart suffix).guaranteeVerdict =
       (runMonitorFrom cfg m suffix).guaranteeVerdict ∧
     (runMonitorFrom cfg mRestart suffix).diagnostics =
       (runMonitorFrom cfg m suffix).diagnostics) := by
  have hproc := stepPersistentMonitor_processRestart_same_sample cfg m hpos heq hfloor
  have heqv0 : MonitorEquivModStep (stepPersistentMonitor cfg m (.processRestart m.clock.lastSample)) m := by
    rw [hproc]
    exact ⟨rfl, deadlineEquiv_refl m.activeDeadlines, rfl, rfl, rfl, rfl, rfl⟩
  have heqvSuf := runMonitorFrom_preserves_equiv cfg suffix heqv0
  have ⟨hgv, hdiag⟩ := monitorEquiv_diagnostics_eq heqvSuf
  refine ⟨⟨m, deserialize_serialize m, rfl, rfl, rfl⟩, ?_⟩
  dsimp only
  refine ⟨by rw [hproc], by rw [hproc], hgv, hdiag⟩

/-! ### 3.3 Stalled Clock Never Proves Eventually (`stalled_clock_never_proves_eventually`) -/

/-- `n` repeated identical (stalled) clock ticks at `sample`. -/
def stalledTicks (sample : ClockSample) (n : Nat) : FinTrace MonitorEvent :=
  List.replicate n (.clockTick sample true)

/-- **Flagship Soundness Theorem 4 (`stalled_clock_never_proves_eventually`):**
    Under ANY number `n` of stalled clock samples (`sample == m.clock.lastSample`),
    if there is at least one active pending deadline (`m.activeDeadlines ≠ []`):
    1. All pending deadlines remain open (`activeDeadlines` is unchanged).
    2. `guaranteeVerdict` NEVER becomes `.satisfied` (it remains `.pending` when not
       already `.violated`).
    3. Zero elapsed boot time is claimed (`totalTicksInBoot` is unchanged).
    4. Connecting to `WrelaCore.Core.TracesAndDist.ResponseMonitorSpec.monitorEventually`:
       any non-empty stalled prefix without a response yields `.pending` and admits an
       infinite trace extension where `¬ Eventually (response)`! -/
theorem stalled_clock_never_proves_eventually
    (cfg : MonitorConfig) (m : PersistentTemporalMonitor) (n : Nat)
    (hpos : 0 < m.clock.epoch) (heq : m.clock.lastSample.epoch = m.clock.epoch)
    (hfloor : m.clock.maxObservedEpoch ≤ m.clock.epoch)
    (hne : m.activeDeadlines ≠ []) :
    let m' := runMonitorFrom cfg m (stalledTicks m.clock.lastSample n)
    m'.activeDeadlines = m.activeDeadlines ∧
    m'.clock.totalTicksInBoot = m.clock.totalTicksInBoot ∧
    m'.guaranteeVerdict ≠ .satisfied ∧
    (m.guaranteeViolated = false → m'.guaranteeVerdict = .pending) ∧
    (∃ tr : InfTrace MonitorEvent,
      IsPrefix (stalledTicks m.clock.lastSample n) tr ∧
      ¬ Eventually (fun s t =>
        (match s t with | .response _ _ => true | _ => false) = true) tr) := by
  have hloop : ∀ (k : Nat) (st : PersistentTemporalMonitor),
      0 < st.clock.epoch →
      st.clock.lastSample.epoch = st.clock.epoch →
      st.clock.maxObservedEpoch ≤ st.clock.epoch →
      let st' := runMonitorFrom cfg st (stalledTicks st.clock.lastSample k)
      st'.activeDeadlines = st.activeDeadlines ∧
      st'.clock.epoch = st.clock.epoch ∧
      st'.clock.lastSample = st.clock.lastSample ∧
      st'.clock.totalTicksInBoot = st.clock.totalTicksInBoot ∧
      st'.guaranteeViolated = st.guaranteeViolated := by
    intro k
    induction k with
    | zero =>
      intro st _ _ _
      simp [stalledTicks, runMonitorFrom]
    | succ k ih =>
      intro st hstPos hstEq hstFloor
      simp only [stalledTicks, List.replicate_succ, runMonitorFrom, List.foldl_cons]
      have hstep : stepPersistentMonitor cfg st (.clockTick st.clock.lastSample true) =
          { st with
            clock := { st.clock with stallCount := st.clock.stallCount + 1 }
            stepCount := st.stepCount + 1
            assumptionViolated :=
              st.assumptionViolated || decide (cfg.maxAllowedStall < st.clock.stallCount + 1) } := by
        unfold stepPersistentMonitor
        dsimp only
        unfold applyClockSampleToMonitor
        rw [clockStep_identical_sample_stalled st.clock hstPos hstEq hstFloor]
        simp
      rw [hstep]
      have ihRes := ih
        { st with
          clock := { st.clock with stallCount := st.clock.stallCount + 1 }
          stepCount := st.stepCount + 1
          assumptionViolated :=
            st.assumptionViolated || decide (cfg.maxAllowedStall < st.clock.stallCount + 1) }
        hstPos hstEq hstFloor
      simpa [stalledTicks, runMonitorFrom] using ihRes
  have hres := hloop n m hpos heq hfloor
  dsimp only at hres ⊢
  refine ⟨hres.1, hres.2.2.2.1, ?_, ?_, ?_⟩
  · unfold PersistentTemporalMonitor.guaranteeVerdict
    rw [hres.1]
    cases hgv : (runMonitorFrom cfg m (stalledTicks m.clock.lastSample n)).guaranteeViolated with
    | true => simp
    | false =>
      have hemp : m.activeDeadlines.isEmpty = false := by
        cases hdl : m.activeDeadlines with
        | nil => exact absurd hdl hne
        | cons _ _ => rfl
      simp [hemp]
  · intro hnotv
    unfold PersistentTemporalMonitor.guaranteeVerdict
    rw [hres.2.2.2.2, hnotv, hres.1]
    have hemp : m.activeDeadlines.isEmpty = false := by
      cases hdl : m.activeDeadlines with
      | nil => exact absurd hdl hne
      | cons _ _ => rfl
    simp [hemp]
  · apply ResponseMonitorSpec.monitorEventually_pending_not_proved
      (fun e => match e with | .response _ _ => true | _ => false)
      (stalledTicks m.clock.lastSample n)
      ?_
      (.clockTick m.clock.lastSample true)
      rfl
    unfold ResponseMonitorSpec.monitorEventually stalledTicks
    have hnone : (List.replicate n (MonitorEvent.clockTick m.clock.lastSample true)).any
        (fun e => match e with | .response _ _ => true | _ => false) = false := by
      induction n with
      | zero => rfl
      | succ k ih => simp [List.replicate_succ]
    simp [hnone]

/-! ### 3.4 Non-Circular Independent Infinite-Trace Violation Soundness
        (`InfTraceWithinDeadlines` & `monitor_violation_sound_for_inf_trace`) -/

private theorem applyClockSampleToMonitor_viol_mono (cfg : MonitorConfig)
    (m : PersistentTemporalMonitor) (sample : ClockSample)
    (hv : m.guaranteeViolated = true) :
    (applyClockSampleToMonitor cfg m sample).1.guaranteeViolated = true := by
  unfold applyClockSampleToMonitor
  cases h : clockStep m.clock sample with
  | error e => cases e <;> exact hv
  | ok p =>
    rcases p with ⟨clk', kind⟩
    cases kind with
    | stalled => exact hv
    | advanced _ => simp [hv]
    | epochChanged _ _ => exact hv

private theorem applyOptSample_viol_mono (cfg : MonitorConfig)
    (m : PersistentTemporalMonitor) (sampleOpt : Option ClockSample)
    (hv : m.guaranteeViolated = true) :
    (applyOptSample cfg m sampleOpt).1.guaranteeViolated = true := by
  cases sampleOpt with
  | none => exact hv
  | some s => exact applyClockSampleToMonitor_viol_mono cfg m s hv

/-- Violation monotonicity: once `guaranteeViolated = true`, it remains permanently `true`
    under every single `stepPersistentMonitor` transition. -/
theorem stepPersistentMonitor_viol_mono (cfg : MonitorConfig)
    (m : PersistentTemporalMonitor) (ev : MonitorEvent)
    (hv : m.guaranteeViolated = true) :
    (stepPersistentMonitor cfg m ev).guaranteeViolated = true := by
  cases ev with
  | clockTick s envOk =>
    unfold stepPersistentMonitor
    dsimp only
    exact applyClockSampleToMonitor_viol_mono cfg m s hv
  | missingClockStep =>
    unfold stepPersistentMonitor
    dsimp only
    exact hv
  | trigger corrId dkOpt sOpt =>
    unfold stepPersistentMonitor
    dsimp only
    have h1 := applyOptSample_viol_mono cfg m sOpt hv
    cases hok : (applyOptSample cfg m sOpt).2 with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      exact h1
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      split <;> try exact h1
      split <;> try exact h1
      split <;> exact h1
  | response corrId sOpt =>
    unfold stepPersistentMonitor
    dsimp only
    have h1 := applyOptSample_viol_mono cfg m sOpt hv
    split <;> exact h1
  | cancel corrId sOpt =>
    unfold stepPersistentMonitor
    dsimp only
    have h1 := applyOptSample_viol_mono cfg m sOpt hv
    split <;> exact h1
  | envAssumptionFail sOpt =>
    unfold stepPersistentMonitor
    dsimp only
    exact applyOptSample_viol_mono cfg m sOpt hv
  | networkPartition dur sOpt =>
    unfold stepPersistentMonitor
    dsimp only
    exact applyClockSampleToMonitor_viol_mono cfg m _ hv
  | processRestart s =>
    unfold stepPersistentMonitor
    dsimp only
    rw [deserialize_serialize]
    dsimp only
    cases h : clockRestartSameBoot m.clock s with
    | error e => cases e <;> exact hv
    | ok p =>
      rcases p with ⟨clk', kind⟩
      cases kind with
      | stalled => exact hv
      | advanced _ => simp [hv]
      | epochChanged _ _ => exact hv
  | hostReboot ep tk =>
    unfold stepPersistentMonitor
    dsimp only
    cases h : clockHostRebootOrMigrate m.clock ep tk with
    | ok _ => exact hv
    | error e => cases e <;> exact hv
  | hostMigrate ep tk =>
    unfold stepPersistentMonitor
    dsimp only
    cases h : clockHostRebootOrMigrate m.clock ep tk with
    | ok _ => exact hv
    | error e => cases e <;> exact hv
  | revalidateEpoch evRec =>
    unfold stepPersistentMonitor
    dsimp only
    cases h : clockRevalidateEpoch m.clock evRec <;> exact hv
  | operationalError =>
    unfold stepPersistentMonitor
    dsimp only
    exact hv

theorem runMonitorFrom_viol_mono (cfg : MonitorConfig) (m : PersistentTemporalMonitor)
    (suffix : FinTrace MonitorEvent) (hv : m.guaranteeViolated = true) :
    (runMonitorFrom cfg m suffix).guaranteeViolated = true := by
  induction suffix generalizing m with
  | nil => exact hv
  | cons ev rest ih =>
    unfold runMonitorFrom
    simp only [List.foldl_cons]
    exact ih (stepPersistentMonitor cfg m ev) (stepPersistentMonitor_viol_mono cfg m ev hv)

/-- Extract the finite prefix of length `n` from an infinite trace `tr`. -/
def takeInfPrefix {Ev : Type} (tr : InfTrace Ev) : Nat → FinTrace Ev
  | 0     => []
  | n + 1 => takeInfPrefix tr n ++ [tr n]

private theorem takeInfPrefix_length {Ev : Type} (tr : InfTrace Ev) (n : Nat) :
    (takeInfPrefix tr n).length = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [takeInfPrefix, ih]

private theorem takeInfPrefix_eq_of_isPrefix {Ev : Type} (pref : FinTrace Ev) (tr : InfTrace Ev)
    (hpref : IsPrefix pref tr) :
    takeInfPrefix tr pref.length = pref := by
  apply List.ext_getElem
  · exact takeInfPrefix_length tr pref.length
  · intro i hi1 hi2
    have hget : ∀ (m : Nat) (j : Nat) (hj : j < (takeInfPrefix tr m).length),
        (takeInfPrefix tr m)[j] = tr j := by
      intro m
      induction m with
      | zero => intro j hj; simp [takeInfPrefix] at hj
      | succ k ih =>
        intro j hj
        have hlen : (takeInfPrefix tr k).length = k := takeInfPrefix_length tr k
        simp only [takeInfPrefix] at hj ⊢
        by_cases hlt : j < k
        · rw [List.getElem_append_left (by omega)]
          exact ih j (by omega)
        · have heq : j = k := by
            rw [List.length_append, hlen, List.length_singleton] at hj
            omega
          subst heq
          rw [List.getElem_append_right (by omega)]
          simp [hlen]
    rw [hget pref.length i hi1, (hpref i hi2).symm]

private theorem takeInfPrefix_add {Ev : Type} (tr : InfTrace Ev) (m k : Nat) :
    takeInfPrefix tr (m + k) =
      takeInfPrefix tr m ++ (List.range k).map (fun i => tr (m + i)) := by
  induction k with
  | zero => simp
  | succ j ih =>
    rw [show m + (j + 1) = (m + j) + 1 by omega]
    simp only [takeInfPrefix, ih, List.range_succ, List.map_append, List.map_singleton,
               List.append_assoc]

/-- Pure standalone clock-port step semantics for a `MonitorEvent`, completely
    independent of `PersistentTemporalMonitor`, `activeDeadlines`, `MonitorConfig`,
    and `runMonitor`. Returns `(nextClock, clockTransitionAccepted)`. -/
def traceClockStep (clk : DurableClockState) (ev : MonitorEvent) :
    DurableClockState × Bool :=
  match ev with
  | .clockTick sample _ =>
    match clockStep clk sample with
    | .ok (clk', _) => (clk', true)
    | .error _      => (clk, false)
  | .missingClockStep => (clk, true)
  | .trigger _ _ sampleOpt
  | .response _ sampleOpt
  | .cancel _ sampleOpt
  | .envAssumptionFail sampleOpt =>
    match sampleOpt with
    | none   => (clk, true)
    | some s =>
      match clockStep clk s with
      | .ok (clk', _) => (clk', true)
      | .error _      => (clk, false)
  | .networkPartition dur sampleOpt =>
    let s := match sampleOpt with
      | some s => s
      | none   => { epoch := clk.epoch, ticks := clk.lastSample.ticks + dur }
    match clockStep clk s with
    | .ok (clk', _) => (clk', true)
    | .error _      => (clk, false)
  | .processRestart resumeSample =>
    match clockRestartSameBoot clk resumeSample with
    | .ok (clk', _) => (clk', true)
    | .error _      => (clk, false)
  | .hostReboot newEp newTk
  | .hostMigrate newEp newTk =>
    match clockHostRebootOrMigrate clk newEp newTk with
    | .ok clk' => (clk', true)
    | .error _ => (clk, false)
  | .revalidateEpoch evRec =>
    match clockRevalidateEpoch clk evRec with
    | .ok clk' => (clk', true)
    | .error _ => ({ clk with authorityValid := false }, false)
  | .operationalError => (clk, true)

/-- Clock state along an infinite trace `tr` immediately BEFORE step `t`. -/
def traceClockAt (initClk : DurableClockState) (tr : InfTrace MonitorEvent) :
    Nat → DurableClockState
  | 0     => initClk
  | t + 1 => (traceClockStep (traceClockAt initClk tr t) (tr t)).1

/-- Whether step `t` of `tr` had an accepted clock transition. -/
def traceStepClockAccepted (initClk : DurableClockState) (tr : InfTrace MonitorEvent)
    (t : Nat) : Bool :=
  (traceClockStep (traceClockAt initClk tr t) (tr t)).2

/-- Declarative predicate: step `t0` of `tr` is an accepted trigger for `corrId`
    at `(epoch, triggerTick)` with inclusive deadline `deadlineK`. -/
def TraceAcceptedTrigger (defaultDeadlineK : Nat) (initClk : DurableClockState)
    (tr : InfTrace MonitorEvent) (t0 corrId triggerTick deadlineK epoch : Nat) : Prop :=
  ∃ dlOpt sOpt,
    tr t0 = .trigger corrId dlOpt sOpt ∧
    traceStepClockAccepted initClk tr t0 = true ∧
    (traceClockAt initClk tr (t0 + 1)).epoch = epoch ∧
    0 < epoch ∧
    (traceClockAt initClk tr (t0 + 1)).lastSample.ticks = triggerTick ∧
    dlOpt.getD defaultDeadlineK = deadlineK

/-- Declarative predicate: step `t_r` of `tr` is an accepted `.response` or `.cancel`
    resolving `(corrId, epoch)`. -/
def TraceAcceptedResolution (initClk : DurableClockState) (tr : InfTrace MonitorEvent)
    (t_r corrId epoch : Nat) : Prop :=
  (∃ sOpt, tr t_r = .response corrId sOpt ∨ tr t_r = .cancel corrId sOpt) ∧
  traceStepClockAccepted initClk tr t_r = true ∧
  (traceClockAt initClk tr (t_r + 1)).epoch = epoch

/-- Declarative predicate: no epoch boundary is crossed along `tr` throughout
    steps `[t0 + 1, t1 + 1]`. -/
def SameEpochInterval (initClk : DurableClockState) (tr : InfTrace MonitorEvent)
    (t0 t1 epoch : Nat) : Prop :=
  ∀ k, t0 + 1 ≤ k → k ≤ t1 + 1 → (traceClockAt initClk tr k).epoch = epoch

/-- **Independent Declarative Infinite-Trace Bounded-Tick Specification
    (`InfTraceWithinDeadlines`):**
    Defined directly on `tr : InfTrace MonitorEvent` using ONLY the standalone clock
    projection (`traceClockAt`), with ZERO reference to `PersistentTemporalMonitor`,
    `stepPersistentMonitor`, `runMonitor`, or `activeDeadlines`:
    Every accepted trigger `(corrId, triggerTick, deadlineK, epoch)` at step `t0` that
    does not cross an epoch boundary before a same-epoch clock advance at `t1 > t0` to
    `ticks > triggerTick + deadlineK` MUST have an accepted `.response` or `.cancel`
    for `(corrId, epoch)` at some `t_r ∈ [t0, t1)`. -/
def InfTraceWithinDeadlines (cfg : MonitorConfig) (initClk : DurableClockState)
    (tr : InfTrace MonitorEvent) : Prop :=
  ∀ (t0 t1 corrId triggerTick deadlineK epoch : Nat),
    TraceAcceptedTrigger cfg.defaultDeadlineK initClk tr t0 corrId triggerTick deadlineK epoch →
    t0 < t1 →
    SameEpochInterval initClk tr t0 t1 epoch →
    (traceClockAt initClk tr t1).lastSample.ticks <
      (traceClockAt initClk tr (t1 + 1)).lastSample.ticks →
    triggerTick + deadlineK < (traceClockAt initClk tr (t1 + 1)).lastSample.ticks →
    ∃ t_r, t0 ≤ t_r ∧ t_r < t1 ∧ TraceAcceptedResolution initClk tr t_r corrId epoch

/-! #### Inductive Step-Invariant Proof for `monitor_violation_sound_for_inf_trace` -/

private theorem clockStep_stalled_props {st st' : DurableClockState} {s : ClockSample}
    (h : clockStep st s = .ok (st', .stalled)) :
    st'.epoch = st.epoch := by
  unfold clockStep at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · split at h
        · cases h
        · split at h
          · simp only [Except.ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, _⟩; rfl
          · simp only [Except.ok.injEq, Prod.mk.injEq] at h
            cases h.2
      · simp only [Except.ok.injEq, Prod.mk.injEq] at h
        cases h.2

private theorem clockStep_advanced_props {st st' : DurableClockState} {s : ClockSample} {d : Nat}
    (h : clockStep st s = .ok (st', .advanced d)) :
    st'.epoch = st.epoch ∧ st.lastSample.ticks < st'.lastSample.ticks := by
  unfold clockStep at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · split at h
        · cases h
        · split at h
          · simp only [Except.ok.injEq, Prod.mk.injEq] at h
            cases h.2
          · next hlt hne =>
            simp only [Except.ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, _⟩
            have hneq : s.ticks ≠ st.lastSample.ticks := by
              intro heq; simp [heq] at hne
            dsimp only
            exact ⟨rfl, by omega⟩
      · simp only [Except.ok.injEq, Prod.mk.injEq] at h
        cases h.2

private theorem clockRestartSameBoot_stalled_props {st st' : DurableClockState} {s : ClockSample}
    (h : clockRestartSameBoot st s = .ok (st', .stalled)) :
    st'.epoch = st.epoch := by
  unfold clockRestartSameBoot at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · simp only [Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, _⟩; rfl
      · exact clockStep_stalled_props h

private theorem clockRestartSameBoot_advanced_props {st st' : DurableClockState} {s : ClockSample} {d : Nat}
    (h : clockRestartSameBoot st s = .ok (st', .advanced d)) :
    st'.epoch = st.epoch ∧ st.lastSample.ticks < st'.lastSample.ticks := by
  unfold clockRestartSameBoot at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · simp only [Except.ok.injEq, Prod.mk.injEq] at h
        cases h.2
      · exact clockStep_advanced_props h

private theorem clockRevalidateEpoch_epoch_eq {st st' : DurableClockState}
    {ev : EpochRevalidationEvidence}
    (h : clockRevalidateEpoch st ev = .ok st') :
    st'.epoch = st.epoch := by
  unfold clockRevalidateEpoch at h
  split at h
  · simp only [Except.ok.injEq] at h; subst h; rfl
  · cases h

private def EntrySound (cfg : MonitorConfig) (initClk : DurableClockState)
    (tr : InfTrace MonitorEvent) (t : Nat) (e : DeadlineEntry) : Prop :=
  e.triggerStep < t ∧
  TraceAcceptedTrigger cfg.defaultDeadlineK initClk tr
    e.triggerStep e.corrId e.triggerTick e.deadlineK e.epoch ∧
  (∀ k, e.triggerStep + 1 ≤ k → k ≤ t → (traceClockAt initClk tr k).epoch = e.epoch) ∧
  (∀ j, e.triggerStep ≤ j → j < t → ¬ TraceAcceptedResolution initClk tr j e.corrId e.epoch)

private def MonitorSoundInv (cfg : MonitorConfig) (initClk : DurableClockState)
    (tr : InfTrace MonitorEvent) (t : Nat) (m : PersistentTemporalMonitor) : Prop :=
  m.stepCount = t ∧
  m.clock = traceClockAt initClk tr t ∧
  (∀ e ∈ m.activeDeadlines, EntrySound cfg initClk tr t e) ∧
  (m.guaranteeViolated = true → ¬ InfTraceWithinDeadlines cfg initClk tr)

private theorem entrySound_step_extend {cfg : MonitorConfig} {initClk : DurableClockState}
    {tr : InfTrace MonitorEvent} {t : Nat} {e : DeadlineEntry}
    (hs : EntrySound cfg initClk tr t e)
    (hepoch : (traceClockAt initClk tr (t + 1)).epoch = e.epoch)
    (hnores : ¬ TraceAcceptedResolution initClk tr t e.corrId e.epoch) :
    EntrySound cfg initClk tr (t + 1) e := by
  rcases hs with ⟨hlt, htrig, hsame, hnr⟩
  refine ⟨by omega, htrig, ?_, ?_⟩
  · intro k hk1 hk2
    by_cases hkt : k ≤ t
    · exact hsame k hk1 hkt
    · have hkEq : k = t + 1 := by omega
      subst hkEq
      exact hepoch
  · intro j hj1 hj2
    by_cases hjt : j < t
    · exact hnr j hj1 hjt
    · have hjEq : j = t := by omega
      subst hjEq
      exact hnores

private theorem expired_entry_refutes_withinDeadlines
    {cfg : MonitorConfig} {initClk : DurableClockState}
    {tr : InfTrace MonitorEvent} {t : Nat} {clk' : DurableClockState}
    {es : List DeadlineEntry}
    (hes : ∀ e ∈ es, EntrySound cfg initClk tr t e)
    (hclk' : clk' = traceClockAt initClk tr (t + 1))
    (hadv : (traceClockAt initClk tr t).lastSample.ticks < clk'.lastSample.ticks)
    (hany : es.any (entryExpiredAt clk') = true) :
    ¬ InfTraceWithinDeadlines cfg initClk tr := by
  rw [List.any_eq_true] at hany
  rcases hany with ⟨e, hmem, hexp⟩
  unfold entryExpiredAt at hexp
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hexp
  rcases hexp with ⟨hepEq, htickGt⟩
  rcases hes e hmem with ⟨hlt, htrig, hsame, hnores⟩
  intro hspec
  have hsameInt : SameEpochInterval initClk tr e.triggerStep t e.epoch := by
    intro k hk1 hk2
    by_cases hkt : k ≤ t
    · exact hsame k hk1 hkt
    · have hkEq : k = t + 1 := by omega
      subst hkEq
      rw [← hclk']
      exact hepEq.symm
  have hres := hspec e.triggerStep t e.corrId e.triggerTick e.deadlineK e.epoch
    htrig hlt hsameInt (by rw [← hclk']; exact hadv) (by rw [← hclk']; exact htickGt)
  rcases hres with ⟨t_r, hge, hltR, hacc⟩
  exact hnores t_r hge hltR hacc

private theorem applyClockSample_step_sound
    {cfg : MonitorConfig} {initClk : DurableClockState}
    {tr : InfTrace MonitorEvent} {t : Nat} {m : PersistentTemporalMonitor}
    {s : ClockSample}
    (hclk : m.clock = traceClockAt initClk tr t)
    (hes : ∀ e ∈ m.activeDeadlines, EntrySound cfg initClk tr t e)
    (hviol : m.guaranteeViolated = true → ¬ InfTraceWithinDeadlines cfg initClk tr)
    (htrClk : traceClockStep (traceClockAt initClk tr t) (tr t) =
      match clockStep m.clock s with
      | .ok (clk', _) => (clk', true)
      | .error _      => (m.clock, false)) :
    let (m1, ok) := applyClockSampleToMonitor cfg m s
    m1.clock = traceClockAt initClk tr (t + 1) ∧
    ok = traceStepClockAccepted initClk tr t ∧
    (m1.guaranteeViolated = true → ¬ InfTraceWithinDeadlines cfg initClk tr) ∧
    (∀ e ∈ m1.activeDeadlines,
      e ∈ m.activeDeadlines ∧ (traceClockAt initClk tr (t + 1)).epoch = e.epoch) := by
  have hNextDef : traceClockAt initClk tr (t + 1) = (traceClockStep (traceClockAt initClk tr t) (tr t)).1 := rfl
  have hAccDef : traceStepClockAccepted initClk tr t = (traceClockStep (traceClockAt initClk tr t) (tr t)).2 := rfl
  unfold applyClockSampleToMonitor
  cases hcs : clockStep m.clock s with
  | error err =>
    have hclk1 : traceClockAt initClk tr (t + 1) = m.clock := by
      rw [hNextDef, htrClk, hcs]
    have hacc1 : traceStepClockAccepted initClk tr t = false := by
      rw [hAccDef, htrClk, hcs]
    cases err <;>
    · dsimp only
      refine ⟨hclk1.symm, hacc1.symm, hviol, ?_⟩
      intro e hmem
      refine ⟨hmem, ?_⟩
      rw [hclk1, hclk]
      have hs := hes e hmem
      exact hs.2.2.1 t hs.1 (Nat.le_refl _)
  | ok p =>
    rcases p with ⟨clk', kind⟩
    have hclk1 : traceClockAt initClk tr (t + 1) = clk' := by
      rw [hNextDef, htrClk, hcs]
    have hacc1 : traceStepClockAccepted initClk tr t = true := by
      rw [hAccDef, htrClk, hcs]
    cases kind with
    | stalled =>
      have hep : clk'.epoch = m.clock.epoch := clockStep_stalled_props hcs
      dsimp only
      refine ⟨hclk1.symm, hacc1.symm, hviol, ?_⟩
      intro e hmem
      refine ⟨hmem, ?_⟩
      rw [hclk1, hep, hclk]
      have hs := hes e hmem
      exact hs.2.2.1 t hs.1 (Nat.le_refl _)
    | advanced d =>
      have ⟨hep, hadv⟩ := clockStep_advanced_props hcs
      dsimp only
      refine ⟨hclk1.symm, hacc1.symm, ?_, ?_⟩
      · intro hv
        simp only [Bool.or_eq_true] at hv
        cases hv with
        | inl hvOld => exact hviol hvOld
        | inr hany =>
          exact expired_entry_refutes_withinDeadlines hes hclk1.symm (by rw [← hclk]; exact hadv) hany
      · intro e hmem
        have hmem0 : e ∈ m.activeDeadlines := (List.mem_filter.mp hmem).1
        refine ⟨hmem0, ?_⟩
        rw [hclk1, hep, hclk]
        have hs := hes e hmem0
        exact hs.2.2.1 t hs.1 (Nat.le_refl _)
    | epochChanged oldEp newEp =>
      dsimp only
      refine ⟨hclk1.symm, hacc1.symm, hviol, ?_⟩
      intro e hmem
      cases hmem

private theorem applyOptSample_step_sound
    {cfg : MonitorConfig} {initClk : DurableClockState}
    {tr : InfTrace MonitorEvent} {t : Nat} {m : PersistentTemporalMonitor}
    {sOpt : Option ClockSample}
    (hclk : m.clock = traceClockAt initClk tr t)
    (hes : ∀ e ∈ m.activeDeadlines, EntrySound cfg initClk tr t e)
    (hviol : m.guaranteeViolated = true → ¬ InfTraceWithinDeadlines cfg initClk tr)
    (htrClk : traceClockStep (traceClockAt initClk tr t) (tr t) =
      match sOpt with
      | none   => (m.clock, true)
      | some s =>
        match clockStep m.clock s with
        | .ok (clk', _) => (clk', true)
        | .error _      => (m.clock, false)) :
    let (m1, ok) := applyOptSample cfg m sOpt
    m1.clock = traceClockAt initClk tr (t + 1) ∧
    ok = traceStepClockAccepted initClk tr t ∧
    (m1.guaranteeViolated = true → ¬ InfTraceWithinDeadlines cfg initClk tr) ∧
    (∀ e ∈ m1.activeDeadlines,
      e ∈ m.activeDeadlines ∧ (traceClockAt initClk tr (t + 1)).epoch = e.epoch) := by
  cases sOpt with
  | none =>
    have hclk1 : traceClockAt initClk tr (t + 1) = m.clock := by
      show (traceClockStep (traceClockAt initClk tr t) (tr t)).1 = m.clock
      rw [htrClk]
    have hacc1 : traceStepClockAccepted initClk tr t = true := by
      show (traceClockStep (traceClockAt initClk tr t) (tr t)).2 = true
      rw [htrClk]
    dsimp only [applyOptSample]
    refine ⟨hclk1.symm, hacc1.symm, hviol, ?_⟩
    intro e hmem
    refine ⟨hmem, ?_⟩
    rw [hclk1, hclk]
    have hs := hes e hmem
    exact hs.2.2.1 t hs.1 (Nat.le_refl _)
  | some s =>
    exact applyClockSample_step_sound hclk hes hviol htrClk

private theorem stepPersistentMonitor_sound_inv
    (cfg : MonitorConfig) (initClk : DurableClockState)
    (tr : InfTrace MonitorEvent) (t : Nat) (m : PersistentTemporalMonitor)
    (hinv : MonitorSoundInv cfg initClk tr t m) :
    MonitorSoundInv cfg initClk tr (t + 1) (stepPersistentMonitor cfg m (tr t)) := by
  rcases hinv with ⟨hstepC, hclk, hes, hviol⟩
  have htrStep : ∀ ev, tr t = ev →
      traceClockStep (traceClockAt initClk tr t) (tr t) = traceClockStep m.clock ev := by
    intro ev hev; rw [hev, ← hclk]
  cases hev : tr t with
  | clockTick s envOk =>
    have hsub := applyClockSample_step_sound (s := s) hclk hes hviol (by
      rw [htrStep _ hev]; rfl)
    dsimp only at hsub
    rcases hsub with ⟨hc1, _, hv1, he1⟩
    unfold stepPersistentMonitor
    dsimp only
    refine ⟨by dsimp only; omega, hc1, ?_, hv1⟩
    intro e hmem
    have ⟨hmem0, hep⟩ := he1 e hmem
    refine entrySound_step_extend (hes e hmem0) hep ?_
    rintro ⟨⟨sOpt, hrc⟩, _, _⟩
    rcases hrc with h | h <;> rw [hev] at h <;> cases h
  | missingClockStep =>
    have hclk1 : traceClockAt initClk tr (t + 1) = m.clock := by
      show (traceClockStep (traceClockAt initClk tr t) (tr t)).1 = m.clock
      rw [htrStep _ hev]; rfl
    unfold stepPersistentMonitor
    dsimp only
    refine ⟨by dsimp only; omega, hclk1.symm, ?_, hviol⟩
    intro e hmem
    have hs := hes e hmem
    refine entrySound_step_extend hs (by rw [hclk1, hclk]; exact hs.2.2.1 t hs.1 (Nat.le_refl _)) ?_
    rintro ⟨⟨sOpt, hrc⟩, _, _⟩
    rcases hrc with h | h <;> rw [hev] at h <;> cases h
  | trigger corrId dlOpt sOpt =>
    have hsub := applyOptSample_step_sound (sOpt := sOpt) hclk hes hviol (by
      rw [htrStep _ hev]; rfl)
    dsimp only at hsub
    rcases hsub with ⟨hc1, hok1, hv1, he1⟩
    have hnores : ∀ cid ep, ¬ TraceAcceptedResolution initClk tr t cid ep := by
      intro cid ep
      rintro ⟨⟨so, hrc⟩, _, _⟩
      rcases hrc with h | h <;> rw [hev] at h <;> cases h
    unfold stepPersistentMonitor
    dsimp only
    cases hok : (applyOptSample cfg m sOpt).2 with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      refine ⟨by dsimp only; omega, hc1, ?_, hv1⟩
      intro e hmem
      have ⟨hmem0, hep⟩ := he1 e hmem
      exact entrySound_step_extend (hes e hmem0) hep (hnores _ _)
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases hzero : ((applyOptSample cfg m sOpt).1.clock.epoch == 0) with
      | true =>
        simp only [↓reduceIte]
        refine ⟨by dsimp only; omega, hc1, ?_, hv1⟩
        intro e hmem
        have ⟨hmem0, hep⟩ := he1 e hmem
        exact entrySound_step_extend (hes e hmem0) hep (hnores _ _)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases hre : (cfg.rejectActiveReuse &&
            (applyOptSample cfg m sOpt).1.activeDeadlines.any (fun e => e.corrId == corrId)) with
        | true =>
          simp only [↓reduceIte]
          refine ⟨by dsimp only; omega, hc1, ?_, hv1⟩
          intro e hmem
          have ⟨hmem0, hep⟩ := he1 e hmem
          exact entrySound_step_extend (hes e hmem0) hep (hnores _ _)
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hcap : cfg.maxOpenRequests ≤ (applyOptSample cfg m sOpt).1.activeDeadlines.length
          · simp only [hcap, ↓reduceIte]
            refine ⟨by dsimp only; omega, hc1, ?_, hv1⟩
            intro e hmem
            have ⟨hmem0, hep⟩ := he1 e hmem
            exact entrySound_step_extend (hes e hmem0) hep (hnores _ _)
          · simp only [hcap, ↓reduceIte]
            refine ⟨by dsimp only; omega, hc1, ?_, hv1⟩
            intro e hmem
            rw [List.mem_append, List.mem_singleton] at hmem
            cases hmem with
            | inl hmem1 =>
              have ⟨hmem0, hep⟩ := he1 e hmem1
              exact entrySound_step_extend (hes e hmem0) hep (hnores _ _)
            | inr hnew =>
              subst hnew
              have hposEp : 0 < (applyOptSample cfg m sOpt).1.clock.epoch := by
                have hne0 : (applyOptSample cfg m sOpt).1.clock.epoch ≠ 0 := by
                  intro hz; simp [hz] at hzero
                omega
              have haccT : traceStepClockAccepted initClk tr t = true := by
                rw [← hok1]; exact hok
              refine ⟨by dsimp only; omega, ?_, ?_, ?_⟩
              · rw [hstepC]
                refine ⟨dlOpt, sOpt, hev, haccT, hc1.symm ▸ rfl, hposEp, hc1.symm ▸ rfl, rfl⟩
              · intro k hk1 hk2
                dsimp only at hk1
                have hkEq : k = t + 1 := by omega
                subst hkEq
                rw [← hc1]
              · intro j hj1 hj2
                dsimp only at hj1
                have hjEq : j = t := by omega
                subst hjEq
                exact hnores _ _
  | response corrId sOpt =>
    have hsub := applyOptSample_step_sound (sOpt := sOpt) hclk hes hviol (by
      rw [htrStep _ hev]; rfl)
    dsimp only at hsub
    rcases hsub with ⟨hc1, hok1, hv1, he1⟩
    unfold stepPersistentMonitor
    dsimp only
    cases hok : (applyOptSample cfg m sOpt).2 with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      refine ⟨by dsimp only; omega, hc1, ?_, hv1⟩
      intro e hmem
      have ⟨hmem0, hep⟩ := he1 e hmem
      refine entrySound_step_extend (hes e hmem0) hep ?_
      rintro ⟨_, hacc, _⟩
      rw [← hok1, hok] at hacc
      cases hacc
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      refine ⟨by dsimp only; omega, hc1, ?_, hv1⟩
      intro e hmem
      have ⟨hmem1, hkeep⟩ := List.mem_filter.mp hmem
      have ⟨hmem0, hep⟩ := he1 e hmem1
      refine entrySound_step_extend (hes e hmem0) hep ?_
      rintro ⟨⟨so, hrc⟩, _, hepRes⟩
      have hcid : e.corrId = corrId := by
        rcases hrc with hr | hc
        · rw [hev] at hr; cases hr; rfl
        · rw [hev] at hc; cases hc
      have hepM : e.epoch = (applyOptSample cfg m sOpt).1.clock.epoch := by
        rw [hc1]; exact hepRes.symm
      simp [hcid, hepM] at hkeep
  | cancel corrId sOpt =>
    have hsub := applyOptSample_step_sound (sOpt := sOpt) hclk hes hviol (by
      rw [htrStep _ hev]; rfl)
    dsimp only at hsub
    rcases hsub with ⟨hc1, hok1, hv1, he1⟩
    unfold stepPersistentMonitor
    dsimp only
    cases hok : (applyOptSample cfg m sOpt).2 with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      refine ⟨by dsimp only; omega, hc1, ?_, hv1⟩
      intro e hmem
      have ⟨hmem0, hep⟩ := he1 e hmem
      refine entrySound_step_extend (hes e hmem0) hep ?_
      rintro ⟨_, hacc, _⟩
      rw [← hok1, hok] at hacc
      cases hacc
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      refine ⟨by dsimp only; omega, hc1, ?_, hv1⟩
      intro e hmem
      have ⟨hmem1, hkeep⟩ := List.mem_filter.mp hmem
      have ⟨hmem0, hep⟩ := he1 e hmem1
      refine entrySound_step_extend (hes e hmem0) hep ?_
      rintro ⟨⟨so, hrc⟩, _, hepRes⟩
      have hcid : e.corrId = corrId := by
        rcases hrc with hr | hc
        · rw [hev] at hr; cases hr
        · rw [hev] at hc; cases hc; rfl
      have hepM : e.epoch = (applyOptSample cfg m sOpt).1.clock.epoch := by
        rw [hc1]; exact hepRes.symm
      simp [hcid, hepM] at hkeep
  | envAssumptionFail sOpt =>
    have hsub := applyOptSample_step_sound (sOpt := sOpt) hclk hes hviol (by
      rw [htrStep _ hev]; rfl)
    dsimp only at hsub
    rcases hsub with ⟨hc1, _, hv1, he1⟩
    unfold stepPersistentMonitor
    dsimp only
    refine ⟨by dsimp only; omega, hc1, ?_, hv1⟩
    intro e hmem
    have ⟨hmem0, hep⟩ := he1 e hmem
    refine entrySound_step_extend (hes e hmem0) hep ?_
    rintro ⟨⟨so, hrc⟩, _, _⟩
    rcases hrc with h | h <;> rw [hev] at h <;> cases h
  | networkPartition dur sOpt =>
    let s := match sOpt with
      | some s => s
      | none   => { epoch := m.clock.epoch, ticks := m.clock.lastSample.ticks + dur }
    have hsub := applyClockSample_step_sound (s := s) hclk hes hviol (by
      rw [htrStep _ hev]; rfl)
    dsimp only at hsub
    rcases hsub with ⟨hc1, _, hv1, he1⟩
    unfold stepPersistentMonitor
    dsimp only
    refine ⟨by dsimp only; omega, hc1, ?_, hv1⟩
    intro e hmem
    have ⟨hmem0, hep⟩ := he1 e hmem
    refine entrySound_step_extend (hes e hmem0) hep ?_
    rintro ⟨⟨so, hrc⟩, _, _⟩
    rcases hrc with h | h <;> rw [hev] at h <;> cases h
  | processRestart resumeSample =>
    have hnores : ∀ cid ep, ¬ TraceAcceptedResolution initClk tr t cid ep := by
      intro cid ep; rintro ⟨⟨so, hrc⟩, _, _⟩
      rcases hrc with h | h <;> rw [hev] at h <;> cases h
    unfold stepPersistentMonitor
    dsimp only
    rw [deserialize_serialize]
    dsimp only
    cases hcr : clockRestartSameBoot m.clock resumeSample with
    | error err =>
      have hclk1 : traceClockAt initClk tr (t + 1) = m.clock := by
        show (traceClockStep (traceClockAt initClk tr t) (tr t)).1 = m.clock
        rw [htrStep _ hev]; dsimp only [traceClockStep]; rw [hcr]
      cases err <;>
      · dsimp only
        refine ⟨by dsimp only; omega, hclk1.symm, ?_, hviol⟩
        intro e hmem
        have hs := hes e hmem
        exact entrySound_step_extend hs
          (by rw [hclk1, hclk]; exact hs.2.2.1 t hs.1 (Nat.le_refl _)) (hnores _ _)
    | ok p =>
      rcases p with ⟨clk', kind⟩
      have hclk1 : traceClockAt initClk tr (t + 1) = clk' := by
        show (traceClockStep (traceClockAt initClk tr t) (tr t)).1 = clk'
        rw [htrStep _ hev]; dsimp only [traceClockStep]; rw [hcr]
      cases kind with
      | stalled =>
        have hep : clk'.epoch = m.clock.epoch := clockRestartSameBoot_stalled_props hcr
        dsimp only
        refine ⟨by dsimp only; omega, hclk1.symm, ?_, hviol⟩
        intro e hmem
        have hs := hes e hmem
        exact entrySound_step_extend hs
          (by rw [hclk1, hep, hclk]; exact hs.2.2.1 t hs.1 (Nat.le_refl _)) (hnores _ _)
      | advanced d =>
        have ⟨hep, hadv⟩ := clockRestartSameBoot_advanced_props hcr
        dsimp only
        refine ⟨by dsimp only; omega, hclk1.symm, ?_, ?_⟩
        · intro e hmem
          have hmem0 : e ∈ m.activeDeadlines := (List.mem_filter.mp hmem).1
          have hs := hes e hmem0
          exact entrySound_step_extend hs
            (by rw [hclk1, hep, hclk]; exact hs.2.2.1 t hs.1 (Nat.le_refl _)) (hnores _ _)
        · intro hv
          simp only [Bool.or_eq_true] at hv
          cases hv with
          | inl hvOld => exact hviol hvOld
          | inr hany =>
            exact expired_entry_refutes_withinDeadlines hes hclk1.symm (by rw [← hclk]; exact hadv) hany
      | epochChanged _ _ =>
        dsimp only
        refine ⟨by dsimp only; omega, hclk1.symm, ?_, hviol⟩
        intro e hmem; cases hmem
  | hostReboot newEp newTk =>
    have hnores : ∀ cid ep, ¬ TraceAcceptedResolution initClk tr t cid ep := by
      intro cid ep; rintro ⟨⟨so, hrc⟩, _, _⟩
      rcases hrc with h | h <;> rw [hev] at h <;> cases h
    unfold stepPersistentMonitor
    dsimp only
    cases hreb : clockHostRebootOrMigrate m.clock newEp newTk with
    | ok clk' =>
      have hclk1 : traceClockAt initClk tr (t + 1) = clk' := by
        show (traceClockStep (traceClockAt initClk tr t) (tr t)).1 = clk'
        rw [htrStep _ hev]; dsimp only [traceClockStep]; rw [hreb]
      dsimp only
      refine ⟨by dsimp only; omega, hclk1.symm, ?_, hviol⟩
      intro e hmem; cases hmem
    | error err =>
      have hclk1 : traceClockAt initClk tr (t + 1) = m.clock := by
        show (traceClockStep (traceClockAt initClk tr t) (tr t)).1 = m.clock
        rw [htrStep _ hev]; dsimp only [traceClockStep]; rw [hreb]
      cases err <;>
      · dsimp only
        refine ⟨by dsimp only; omega, hclk1.symm, ?_, hviol⟩
        intro e hmem
        have hs := hes e hmem
        exact entrySound_step_extend hs
          (by rw [hclk1, hclk]; exact hs.2.2.1 t hs.1 (Nat.le_refl _)) (hnores _ _)
  | hostMigrate newEp newTk =>
    have hnores : ∀ cid ep, ¬ TraceAcceptedResolution initClk tr t cid ep := by
      intro cid ep; rintro ⟨⟨so, hrc⟩, _, _⟩
      rcases hrc with h | h <;> rw [hev] at h <;> cases h
    unfold stepPersistentMonitor
    dsimp only
    cases hreb : clockHostRebootOrMigrate m.clock newEp newTk with
    | ok clk' =>
      have hclk1 : traceClockAt initClk tr (t + 1) = clk' := by
        show (traceClockStep (traceClockAt initClk tr t) (tr t)).1 = clk'
        rw [htrStep _ hev]; dsimp only [traceClockStep]; rw [hreb]
      dsimp only
      refine ⟨by dsimp only; omega, hclk1.symm, ?_, hviol⟩
      intro e hmem; cases hmem
    | error err =>
      have hclk1 : traceClockAt initClk tr (t + 1) = m.clock := by
        show (traceClockStep (traceClockAt initClk tr t) (tr t)).1 = m.clock
        rw [htrStep _ hev]; dsimp only [traceClockStep]; rw [hreb]
      cases err <;>
      · dsimp only
        refine ⟨by dsimp only; omega, hclk1.symm, ?_, hviol⟩
        intro e hmem
        have hs := hes e hmem
        exact entrySound_step_extend hs
          (by rw [hclk1, hclk]; exact hs.2.2.1 t hs.1 (Nat.le_refl _)) (hnores _ _)
  | revalidateEpoch evRec =>
    have hnores : ∀ cid ep, ¬ TraceAcceptedResolution initClk tr t cid ep := by
      intro cid ep; rintro ⟨⟨so, hrc⟩, _, _⟩
      rcases hrc with h | h <;> rw [hev] at h <;> cases h
    unfold stepPersistentMonitor
    dsimp only
    cases hrev : clockRevalidateEpoch m.clock evRec with
    | ok clk' =>
      have hclk1 : traceClockAt initClk tr (t + 1) = clk' := by
        show (traceClockStep (traceClockAt initClk tr t) (tr t)).1 = clk'
        rw [htrStep _ hev]; dsimp only [traceClockStep]; rw [hrev]
      have hep : clk'.epoch = m.clock.epoch := clockRevalidateEpoch_epoch_eq hrev
      dsimp only
      refine ⟨by dsimp only; omega, hclk1.symm, ?_, hviol⟩
      intro e hmem
      have hs := hes e hmem
      exact entrySound_step_extend hs
        (by rw [hclk1, hep, hclk]; exact hs.2.2.1 t hs.1 (Nat.le_refl _)) (hnores _ _)
    | error _ =>
      have hclk1 : traceClockAt initClk tr (t + 1) = { m.clock with authorityValid := false } := by
        show (traceClockStep (traceClockAt initClk tr t) (tr t)).1 = _
        rw [htrStep _ hev]; dsimp only [traceClockStep]; rw [hrev]
      dsimp only
      refine ⟨by dsimp only; omega, hclk1.symm, ?_, hviol⟩
      intro e hmem
      have hs := hes e hmem
      exact entrySound_step_extend hs
        (by rw [hclk1]; dsimp only; rw [hclk]; exact hs.2.2.1 t hs.1 (Nat.le_refl _)) (hnores _ _)
  | operationalError =>
    have hclk1 : traceClockAt initClk tr (t + 1) = m.clock := by
      show (traceClockStep (traceClockAt initClk tr t) (tr t)).1 = m.clock
      rw [htrStep _ hev]; rfl
    unfold stepPersistentMonitor
    dsimp only
    refine ⟨by dsimp only; omega, hclk1.symm, ?_, hviol⟩
    intro e hmem
    have hs := hes e hmem
    refine entrySound_step_extend hs (by rw [hclk1, hclk]; exact hs.2.2.1 t hs.1 (Nat.le_refl _)) ?_
    rintro ⟨⟨so, hrc⟩, _, _⟩
    rcases hrc with h | h <;> rw [hev] at h <;> cases h

private theorem runMonitor_takeInfPrefix_sound_inv
    (cfg : MonitorConfig) (initClk : DurableClockState)
    (tr : InfTrace MonitorEvent) (n : Nat) :
    MonitorSoundInv cfg initClk tr n (runMonitor cfg initClk (takeInfPrefix tr n)) := by
  induction n with
  | zero =>
    refine ⟨rfl, rfl, ?_, ?_⟩
    · intro e hmem; cases hmem
    · intro hv; cases hv
  | succ k ih =>
    have hfold : runMonitor cfg initClk (takeInfPrefix tr (k + 1)) =
        stepPersistentMonitor cfg (runMonitor cfg initClk (takeInfPrefix tr k)) (tr k) := by
      simp only [runMonitor, runMonitorFrom, takeInfPrefix, List.foldl_append,
                 List.foldl_cons, List.foldl_nil]
    rw [hfold]
    exact stepPersistentMonitor_sound_inv cfg initClk tr k _ ih

/-- **Flagship Soundness Theorem 5 (`monitor_violation_sound_for_inf_trace`):**
    Proved genuinely by step-invariant induction over `PersistentTemporalMonitor`
    against the independent declarative specification `InfTraceWithinDeadlines`:
    If `PersistentTemporalMonitor` reports `.violated` on finite prefix `pref`, then:
    1. EVERY infinite trace `tr` extending `pref` (`IsPrefix pref tr`) VIOLATES
       the independent declarative specification `InfTraceWithinDeadlines cfg initClk tr`
       (non-circular soundness: there truly exists an accepted trigger in `tr` that crossed
       its inclusive deadline `triggerTick + deadlineK` in the same epoch with no prior
       accepted `.response` or `.cancel`!).
    2. For EVERY horizon `n ≥ pref.length`, `runMonitor cfg initClk (takeInfPrefix tr n)`
       permanently reports `.violated`.
    3. For EVERY finite suffix `suffix`, `runMonitor cfg initClk (pref ++ suffix)`
       permanently reports `.violated`. -/
theorem monitor_violation_sound_for_inf_trace
    (cfg : MonitorConfig) (initClk : DurableClockState)
    (pref : FinTrace MonitorEvent) (tr : InfTrace MonitorEvent)
    (hpref : IsPrefix pref tr)
    (hviol : (runMonitor cfg initClk pref).guaranteeVerdict = .violated) :
    ¬ InfTraceWithinDeadlines cfg initClk tr ∧
    (∀ n, pref.length ≤ n →
      (runMonitor cfg initClk (takeInfPrefix tr n)).guaranteeVerdict = .violated) ∧
    (∀ suffix : FinTrace MonitorEvent,
      (runMonitor cfg initClk (pref ++ suffix)).guaranteeVerdict = .violated) := by
  have hgv : (runMonitor cfg initClk pref).guaranteeViolated = true := by
    unfold PersistentTemporalMonitor.guaranteeVerdict at hviol
    cases hv : (runMonitor cfg initClk pref).guaranteeViolated with
    | true => rfl
    | false =>
      simp only [hv, Bool.false_eq_true, ↓reduceIte] at hviol
      cases hemp : (runMonitor cfg initClk pref).activeDeadlines.isEmpty <;> simp [hemp] at hviol
  have hAllSuffix : ∀ suffix : FinTrace MonitorEvent,
      (runMonitor cfg initClk (pref ++ suffix)).guaranteeVerdict = .violated := by
    intro suffix
    have hfold : runMonitor cfg initClk (pref ++ suffix) =
        runMonitorFrom cfg (runMonitor cfg initClk pref) suffix := by
      unfold runMonitor runMonitorFrom
      exact List.foldl_append
    rw [hfold]
    have hvs := runMonitorFrom_viol_mono cfg (runMonitor cfg initClk pref) suffix hgv
    unfold PersistentTemporalMonitor.guaranteeVerdict
    simp [hvs]
  have hAllN : ∀ n, pref.length ≤ n →
      (runMonitor cfg initClk (takeInfPrefix tr n)).guaranteeVerdict = .violated := by
    intro n hle
    have hk : n = pref.length + (n - pref.length) := by omega
    rw [hk, takeInfPrefix_add, takeInfPrefix_eq_of_isPrefix pref tr hpref]
    exact hAllSuffix _
  have hNotWithin : ¬ InfTraceWithinDeadlines cfg initClk tr := by
    have hinv := runMonitor_takeInfPrefix_sound_inv cfg initClk tr pref.length
    rw [takeInfPrefix_eq_of_isPrefix pref tr hpref] at hinv
    exact hinv.2.2.2 hgv
  exact ⟨hNotWithin, hAllN, hAllSuffix⟩

/-- Non-vacuity witness for `InfTraceWithinDeadlines`: a genuinely advancing-clock
    infinite trace where every 3-step cycle triggers `k`, resolves `k` via `.response`,
    and advances the clock by `+1` tick satisfies `InfTraceWithinDeadlines` (every
    trigger's future deadline crossing at `t1 > t0` is discharged by `t_r = t0 + 1`). -/
theorem infTraceWithinDeadlines_nonvacuous (cfg : MonitorConfig)
    (initClk : DurableClockState) :
    let tr : InfTrace MonitorEvent := fun t =>
      if t % 3 = 0 then .trigger (t / 3) (some 1) none
      else if t % 3 = 1 then .response (t / 3) none
      else .clockTick { epoch := initClk.epoch, ticks := initClk.lastSample.ticks + (t / 3) + 1 } true
    InfTraceWithinDeadlines cfg initClk tr := by
  intro tr t0 t1 corrId triggerTick deadlineK epoch htrig hlt hsame hadv _
  rcases htrig with ⟨dlOpt, sOpt, htr0, _, _, _, _, _⟩
  have hm0 : t0 % 3 = 0 := by
    dsimp only [tr] at htr0
    split at htr0
    · assumption
    · split at htr0 <;> cases htr0
  have hcid : corrId = t0 / 3 := by
    dsimp only [tr] at htr0
    simp only [hm0, ↓reduceIte, MonitorEvent.trigger.injEq] at htr0
    exact htr0.1.symm
  have hm1 : t1 % 3 = 2 := by
    have hne0 : t1 % 3 ≠ 0 := by
      intro h0
      have hclkEq : traceClockAt initClk tr (t1 + 1) = traceClockAt initClk tr t1 := by
        show (traceClockStep (traceClockAt initClk tr t1) (tr t1)).1 = _
        dsimp only [tr]; simp [h0, traceClockStep]
      rw [hclkEq] at hadv; omega
    have hne1 : t1 % 3 ≠ 1 := by
      intro h1
      have hclkEq : traceClockAt initClk tr (t1 + 1) = traceClockAt initClk tr t1 := by
        show (traceClockStep (traceClockAt initClk tr t1) (tr t1)).1 = _
        dsimp only [tr]; simp [h1, traceClockStep]
      rw [hclkEq] at hadv; omega
    omega
  refine ⟨t0 + 1, by omega, by omega, ?_, ?_, ?_⟩
  · refine ⟨none, Or.inl ?_⟩
    dsimp only [tr]
    have hmod : (t0 + 1) % 3 = 1 := by omega
    have hdiv : (t0 + 1) / 3 = t0 / 3 := by omega
    simp [hmod, hdiv, hcid]
  · show (traceClockStep (traceClockAt initClk tr (t0 + 1)) (tr (t0 + 1))).2 = true
    dsimp only [tr]
    have hmod : (t0 + 1) % 3 = 1 := by omega
    simp [hmod, traceClockStep]
  · exact hsame (t0 + 2) (by omega) (by omega)

/-- Direct Tier 0A bridge: any `.violated` verdict from `WrelaCore.Core.TracesAndDist.ResponseMonitorSpec`
    implies `¬ spec.toWithinTicks tr` on every infinite extension `tr`. -/
theorem core_response_monitor_violation_sound {Ev Id : Type} [DecidableEq Id]
    (spec : ResponseMonitorSpec Ev Id) (pref : FinTrace Ev) (tr : InfTrace Ev)
    (hpref : IsPrefix pref tr)
    (hviol : (spec.evalPrefix pref).verdict = .violated) :
    ¬ spec.toWithinTicks tr :=
  spec.monitor_violated_implies_inf_violated pref tr hpref hviol

end WrelaTargets.Domains.ClockMonitor
