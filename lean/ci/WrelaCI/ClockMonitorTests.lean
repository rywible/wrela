/-
  WrelaCI.ClockMonitorTests: Comprehensive Machine-Checked
  Positive & Negative Test Suite for `WrelaTargets.Domains.ClockMonitor`.

  Exercises every clock/epoch & bounded temporal monitor scenario with machine-checked Lean theorems:
  1.  Identical samples & stalled clock (accepted as `.stalled`, zero elapsed time,
      open deadline stays `.pending`, `stalled_clock_never_proves_eventually`).
  2.  Same-epoch clock regression (strictly rejected with `.sameEpochRegression`,
      never clamped, sets `assumptionViolated = true` without corrupting state).
  3.  Clock skew (same-epoch within/exceeds skew, cross-epoch skew & elapsed rejected).
  4.  Out-of-order and duplicated replies (idempotent resolution, zero corruption).
  5.  Exact inclusive deadline `K` (`.satisfied`) vs `K + 1` (`.violated` +
      non-circular `monitor_violation_sound_for_inf_trace` against `InfTraceWithinDeadlines`!).
  6.  Unrelated correlation ID ignored (`id = 2` does not discharge `id = 1`).
  7.  Trigger ID reuse after resolution (allowed) vs active conflict (`operationalFault`).
  8.  Network partition (short partition recovers vs long partition violates).
  9.  Kill/restart preserving open deadlines (`deserialize_serialize`, `deserializeMonitorChecked`,
      `same_boot_restart_preserves_deadlines` + negative wire & invariant corruption checks).
  10. Host reboot & migration suspending authority until explicit monotonic revalidation
      (`epoch_change_revokes_authority_until_revalidate`, bad vs valid revalidation,
      failed revalidation forcing `authorityValid = false`, old-epoch lease rejection).
  11. Strict 5-axis diagnostic separation (`missingClock`, `assumptionViolated`,
      `guaranteeVerdict`, `operationalFault`, `activeDeadlines`) including actual
      violation witness, pending eventuality witness, and inadmissible environment.
  12. `O(active)` memory bound over a 1,000-tick trace (`2,000` events, `totalTicksInBoot = 1000`,
      `activeDeadlines.length ≤ 4` at every prefix independent of trace length `T`).
  13. Epoch rollback & expired-lease resurrection refutation (`1 -> 2 -> 1` rejected with
      `.epochRollback`, older-epoch revalidation `5 -> 3` rejected even when
      `ev.epochMonotoneProof = true`, failed revalidation forces `authorityValid = false`).
  14. Prior-epoch deadline retirement on reboot/migration preventing monitor DoS:
      4 open triggers (`maxOpenRequests`) in epoch 1 -> `.hostReboot 2 0` -> `.revalidateEpoch`
      -> reusing `corrId = 1` in epoch 2 succeeds with `operationalFault = false`,
      `activeDeadlines.length = 1`, `abortedByEpochChange = 4`.

  Soundness discipline: strictly standard Lean foundations (`propext`, `Quot.sound`,
  `Classical.choice`), pure total definitions, zero floating-point arithmetic.
-/
import WrelaTargets.Domains.ClockMonitor

namespace WrelaCI.ClockMonitorTests

open WrelaCore.Core.TracesAndDist
open WrelaTargets.Domains.ClockMonitor

/-! ============================================================================
    Shared Monitor Configuration & Initial Clock
    ============================================================================ -/

def cfgStd : MonitorConfig where
  defaultDeadlineK  := 3
  maxOpenRequests   := 4
  maxAllowedStall   := 2
  rejectActiveReuse := true

def clk0 : DurableClockState := DurableClockState.init 1 10

/-! ============================================================================
    1. Identical Samples & Stalled Time (Never Proves Eventually)
    ============================================================================ -/

def prefStalledOpen : FinTrace MonitorEvent :=
  [ .trigger 1 (some 3) none
  , .clockTick { epoch := 1, ticks := 10 } true
  , .clockTick { epoch := 1, ticks := 10 } true
  , .clockTick { epoch := 1, ticks := 10 } true
  ]

theorem pos_identical_samples_and_stalled_time :
    let m0 := runMonitor cfgStd clk0 [.trigger 1 (some 3) none]
    let mStall := runMonitor cfgStd clk0 prefStalledOpen
    clockStep clk0 { epoch := 1, ticks := 10 } =
      .ok ({ clk0 with stallCount := 1 }, .stalled) ∧
    mStall.clock.totalTicksInBoot = 0 ∧
    mStall.clock.stallCount = 3 ∧
    mStall.guaranteeVerdict = .pending ∧
    mStall.assumptionViolated = true ∧
    mStall.activeDeadlines.length = 1 ∧
    -- General theorem: ANY number of stalled ticks keeps pending deadline `.pending`!
    (∀ n : Nat,
      let mN := runMonitorFrom cfgStd m0 (stalledTicks m0.clock.lastSample n)
      mN.guaranteeVerdict = .pending ∧
      mN.guaranteeVerdict ≠ .satisfied ∧
      mN.clock.totalTicksInBoot = 0) ∧
    -- Pending eventuality witness: infinite extension exists where response NEVER occurs!
    (∃ tr : InfTrace MonitorEvent,
      IsPrefix (stalledTicks m0.clock.lastSample 3) tr ∧
      ¬ Eventually (fun s t => (match s t with | .response _ _ => true | _ => false) = true) tr) := by
  dsimp only
  refine ⟨clockStep_identical_sample_stalled clk0 (by decide) rfl (by decide),
          rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro n
    have hst := stalled_clock_never_proves_eventually cfgStd
      (runMonitor cfgStd clk0 [.trigger 1 (some 3) none]) n
      (by decide) rfl (by decide) (by decide)
    exact ⟨hst.2.2.2.1 rfl, hst.2.2.1, hst.2.1⟩
  · have hst := stalled_clock_never_proves_eventually cfgStd
      (runMonitor cfgStd clk0 [.trigger 1 (some 3) none]) 3
      (by decide) rfl (by decide) (by decide)
    exact hst.2.2.2.2

/-! ============================================================================
    2. Same-Epoch Clock Regression Rejected (Never Clamped!)
    ============================================================================ -/

def prefRegression : FinTrace MonitorEvent :=
  [ .trigger 1 (some 2) none
  , .clockTick { epoch := 1, ticks := 11 } true
  , .clockTick { epoch := 1, ticks := 9 } true
  , .response 1 (some { epoch := 1, ticks := 8 })
  ]

theorem neg_same_epoch_regression_rejected :
    clockStep clk0 { epoch := 1, ticks := 9 } = .error .sameEpochRegression ∧
    clockElapsedSameEpoch { epoch := 1, ticks := 10 } { epoch := 1, ticks := 9 } =
      .error .sameEpochRegression ∧
    (let m := runMonitor cfgStd clk0 prefRegression
     m.clock.lastSample = { epoch := 1, ticks := 11 } ∧
     m.assumptionViolated = true ∧
     m.guaranteeVerdict = .pending ∧
     m.activeDeadlines.length = 1) := by
  refine ⟨clockStep_rejects_same_epoch_regression clk0 { epoch := 1, ticks := 9 }
            (by decide) rfl (by decide) (by decide),
          clockElapsedSameEpoch_rejects_regression _ _ rfl (by decide),
          rfl, rfl, rfl, rfl⟩

/-! ============================================================================
    3. Clock Skew & Cross-Epoch Comparison Rejection
    ============================================================================ -/

theorem pos_neg_clock_skew :
    clockSkewWithin { epoch := 1, ticks := 100 } { epoch := 1, ticks := 102 } 2 = .ok true ∧
    clockSkewWithin { epoch := 1, ticks := 100 } { epoch := 1, ticks := 98 } 2 = .ok true ∧
    clockSkewWithin { epoch := 1, ticks := 100 } { epoch := 1, ticks := 105 } 2 = .ok false ∧
    clockSkewWithin { epoch := 1, ticks := 100 } { epoch := 2, ticks := 100 } 2 =
      .error .crossEpochComparisonForbidden ∧
    clockElapsedSameEpoch { epoch := 1, ticks := 100 } { epoch := 2, ticks := 105 } =
      .error .crossEpochComparisonForbidden :=
  ⟨ rfl, rfl, rfl
  , clockSkewWithin_rejects_cross_epoch _ _ 2 (by decide)
  , clockElapsedSameEpoch_rejects_cross_epoch _ _ (by decide) ⟩

/-! ============================================================================
    4. Out-of-Order & Duplicated Replies
    ============================================================================ -/

def prefOutOfOrderDup : FinTrace MonitorEvent :=
  [ .trigger 1 (some 3) none
  , .trigger 2 (some 3) none
  , .trigger 3 (some 3) none
  , .clockTick { epoch := 1, ticks := 11 } true
  , .response 3 none
  , .response 1 none
  , .response 3 none
  , .response 1 none
  , .clockTick { epoch := 1, ticks := 12 } true
  , .response 2 none
  , .response 2 none
  ]

theorem pos_out_of_order_and_duplicated_replies :
    let mMid := runMonitor cfgStd clk0 (prefOutOfOrderDup.take 8)
    let mEnd := runMonitor cfgStd clk0 prefOutOfOrderDup
    mMid.activeDeadlines.length = 1 ∧
    mMid.guaranteeVerdict = .pending ∧
    mEnd.activeDeadlines = [] ∧
    mEnd.diagnostics =
      { missingClock         := false
        assumptionViolated   := false
        guaranteeVerdict     := .satisfied
        operationalFault     := false
        activeDeadlines      := 0
        authorityValid       := true
        abortedByEpochChange := 0 } :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ============================================================================
    5. Exact Inclusive Deadline `K` (`.satisfied`) vs `K + 1` (`.violated`)
       & Non-Circular Infinite-Trace Violation Soundness (`InfTraceWithinDeadlines`)
    ============================================================================ -/

def prefExactDeadlineK : FinTrace MonitorEvent :=
  [ .trigger 10 (some 3) none
  , .clockTick { epoch := 1, ticks := 11 } true
  , .clockTick { epoch := 1, ticks := 12 } true
  , .clockTick { epoch := 1, ticks := 13 } true
  , .response 10 none
  ]

def prefDeadlineKPlus1 : FinTrace MonitorEvent :=
  [ .trigger 10 (some 3) none
  , .clockTick { epoch := 1, ticks := 11 } true
  , .clockTick { epoch := 1, ticks := 12 } true
  , .clockTick { epoch := 1, ticks := 13 } true
  , .clockTick { epoch := 1, ticks := 14 } true
  , .response 10 none
  ]

theorem pos_neg_exact_deadline_K_vs_K_plus_1 :
    (runMonitor cfgStd clk0 prefExactDeadlineK).guaranteeVerdict = .satisfied ∧
    (runMonitor cfgStd clk0 prefExactDeadlineK).activeDeadlines = [] ∧
    (runMonitor cfgStd clk0 prefDeadlineKPlus1).guaranteeVerdict = .violated ∧
    (∀ tr : InfTrace MonitorEvent,
      IsPrefix prefDeadlineKPlus1 tr →
      ¬ InfTraceWithinDeadlines cfgStd clk0 tr ∧
      ∀ n, prefDeadlineKPlus1.length ≤ n →
        (runMonitor cfgStd clk0 (takeInfPrefix tr n)).guaranteeVerdict = .violated) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro tr hpref
  have hsound := monitor_violation_sound_for_inf_trace cfgStd clk0 prefDeadlineKPlus1 tr hpref rfl
  exact ⟨hsound.1, hsound.2.1⟩

/-! ============================================================================
    6. Unrelated Correlation ID Ignored
    ============================================================================ -/

def prefUnrelatedId : FinTrace MonitorEvent :=
  [ .trigger 1 (some 2) none
  , .clockTick { epoch := 1, ticks := 11 } true
  , .response 2 none
  , .clockTick { epoch := 1, ticks := 12 } true
  , .response 999 none
  , .clockTick { epoch := 1, ticks := 13 } true
  ]

theorem neg_unrelated_correlation_id_ignored :
    (runMonitor cfgStd clk0 (prefUnrelatedId.take 5)).activeDeadlines.length = 1 ∧
    (runMonitor cfgStd clk0 (prefUnrelatedId.take 5)).guaranteeVerdict = .pending ∧
    (runMonitor cfgStd clk0 prefUnrelatedId).guaranteeVerdict = .violated :=
  ⟨rfl, rfl, rfl⟩

/-! ============================================================================
    7. Trigger ID Reuse After Resolution vs Active Conflict
    ============================================================================ -/

def prefTriggerConflict : FinTrace MonitorEvent :=
  [ .trigger 7 (some 2) none
  , .clockTick { epoch := 1, ticks := 11 } true
  , .trigger 7 (some 5) none
  ]

def prefTriggerReuseAfterResolve : FinTrace MonitorEvent :=
  [ .trigger 7 (some 2) none
  , .clockTick { epoch := 1, ticks := 11 } true
  , .response 7 none
  , .clockTick { epoch := 1, ticks := 12 } true
  , .trigger 7 (some 2) none
  , .clockTick { epoch := 1, ticks := 14 } true
  , .response 7 none
  ]

theorem pos_neg_trigger_id_reuse_vs_active_conflict :
    (let mC := runMonitor cfgStd clk0 prefTriggerConflict
     mC.operationalFault = true ∧
     mC.activeDeadlines.length = 1 ∧
     mC.guaranteeVerdict = .pending) ∧
    (let mR := runMonitor cfgStd clk0 prefTriggerReuseAfterResolve
     mR.operationalFault = false ∧
     mR.activeDeadlines = [] ∧
     mR.guaranteeVerdict = .satisfied) :=
  ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩

/-! ============================================================================
    8. Network Partition (Short Recovery vs Long Violation)
    ============================================================================ -/

def prefShortPartition : FinTrace MonitorEvent :=
  [ .trigger 5 (some 3) none
  , .networkPartition 2 none
  , .clockTick { epoch := 1, ticks := 13 } true
  , .response 5 none
  ]

def prefLongPartition : FinTrace MonitorEvent :=
  [ .trigger 5 (some 3) none
  , .networkPartition 5 none
  , .response 5 none
  ]

theorem pos_neg_network_partition :
    (runMonitor cfgStd clk0 prefShortPartition).guaranteeVerdict = .satisfied ∧
    (runMonitor cfgStd clk0 prefLongPartition).guaranteeVerdict = .violated ∧
    (∀ tr : InfTrace MonitorEvent,
      IsPrefix prefLongPartition tr → ¬ InfTraceWithinDeadlines cfgStd clk0 tr) := by
  refine ⟨rfl, rfl, ?_⟩
  intro tr hpref
  exact (monitor_violation_sound_for_inf_trace cfgStd clk0 prefLongPartition tr hpref rfl).1

/-! ============================================================================
    9. Kill / Restart Preserving Open Deadlines, Serialization Round-Trip
       & Checked Snapshot Deserialization (`deserializeMonitorChecked`)
    ============================================================================ -/

def prefBeforeRestart : FinTrace MonitorEvent :=
  [ .trigger 42 (some 3) none
  , .clockTick { epoch := 1, ticks := 11 } true
  ]

def suffixSatisfiesAfterRestart : FinTrace MonitorEvent :=
  [ .clockTick { epoch := 1, ticks := 13 } true
  , .response 42 none
  ]

def suffixViolatesAfterRestart : FinTrace MonitorEvent :=
  [ .clockTick { epoch := 1, ticks := 14 } true
  , .response 42 none
  ]

/-- Corrupt snapshot: `epoch = 0` with `authorityValid = true`. -/
def corruptSnapEpochZeroAuth : List Nat :=
  [1, 0, 0, 0, 0, 10, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- Corrupt snapshot: `lastAuthorizedEpoch = 5 > maxObservedEpoch = 2`. -/
def corruptSnapAuthGtMax : List Nat :=
  [1, 2, 5, 2, 2, 10, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- Corrupt snapshot: 5 active deadlines when `cfgStd.maxOpenRequests = 4`. -/
def corruptSnapExceedsCap : List Nat :=
  [1, 1, 1, 1, 1, 10, 1, 0, 0, 0, 0, 0, 0, 0, 0, 5] ++
    [1, 10, 3, 1, 0,  2, 10, 3, 1, 1,  3, 10, 3, 1, 2,  4, 10, 3, 1, 3,  5, 10, 3, 1, 4]

theorem pos_neg_kill_restart_and_wire_codec :
    let mPre := runMonitor cfgStd clk0 prefBeforeRestart
    let mAfterRestartEv := stepPersistentMonitor cfgStd mPre (.processRestart { epoch := 1, ticks := 11 })
    -- 1. Lossless serialization round-trip (both raw & checked)!
    deserializeMonitor (serializeMonitor mPre) = .ok mPre ∧
    deserializeMonitorChecked cfgStd (serializeMonitor mPre) = .ok mPre ∧
    -- 2. Same-boot restart preserves deadlines & produces identical verdicts on BOTH suffixes!
    mAfterRestartEv.activeDeadlines = mPre.activeDeadlines ∧
    mAfterRestartEv.clock.authorityValid = true ∧
    (runMonitorFrom cfgStd mAfterRestartEv suffixSatisfiesAfterRestart).guaranteeVerdict = .satisfied ∧
    (runMonitorFrom cfgStd mPre suffixSatisfiesAfterRestart).guaranteeVerdict = .satisfied ∧
    (runMonitorFrom cfgStd mAfterRestartEv suffixViolatesAfterRestart).guaranteeVerdict = .violated ∧
    (runMonitorFrom cfgStd mPre suffixViolatesAfterRestart).guaranteeVerdict = .violated ∧
    -- 3. General theorem instantiation for arbitrary suffix traces (both serialize/deserialize
    --    AND explicit `.processRestart` event)!
    (∀ suffix : FinTrace MonitorEvent,
      (∃ mRest,
        deserializeMonitor (serializeMonitor mPre) = .ok mRest ∧
        (runMonitorFrom cfgStd mRest suffix).guaranteeVerdict =
          (runMonitorFrom cfgStd mPre suffix).guaranteeVerdict) ∧
      (runMonitorFrom cfgStd mAfterRestartEv suffix).guaranteeVerdict =
        (runMonitorFrom cfgStd mPre suffix).guaranteeVerdict ∧
      (runMonitorFrom cfgStd mAfterRestartEv suffix).diagnostics =
        (runMonitorFrom cfgStd mPre suffix).diagnostics) ∧
    -- 4. Negative wire corruptions & semantic invariant violations strictly rejected!
    deserializeMonitor [1, 2, 3] = .error .truncatedHeader ∧
    deserializeMonitor (99 :: (serializeMonitor mPre).tail) = .error (.unsupportedVersion 99) ∧
    deserializeMonitor (serializeMonitor mPre ++ [777]) = .error .trailingWords ∧
    deserializeMonitor [1, 1, 1, 1, 1, 10, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0] = .error (.invalidBoolTag 2) ∧
    deserializeMonitor [1, 1, 1, 1, 1, 10, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 42, 10] = .error .truncatedEntries ∧
    deserializeMonitorChecked cfgStd corruptSnapEpochZeroAuth = .error .invalidClockInvariant ∧
    deserializeMonitorChecked cfgStd corruptSnapAuthGtMax = .error .invalidClockInvariant ∧
    deserializeMonitorChecked cfgStd corruptSnapExceedsCap = .error .activeDeadlinesExceedLimit := by
  dsimp only
  refine ⟨deserialize_serialize _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  intro suffix
  have h := same_boot_restart_preserves_deadlines cfgStd
    (runMonitor cfgStd clk0 prefBeforeRestart) suffix (by decide) rfl (by decide)
  obtain ⟨⟨mRest, hdes, _, _, hv⟩, ⟨_, _, hv2, hd2⟩⟩ := h
  exact ⟨⟨mRest, hdes, hv⟩, hv2, hd2⟩

/-! ============================================================================
    10. Host Reboot & Migration Suspending Authority Until Monotonic Revalidation
    ============================================================================ -/

def badRevalNoQuorum : EpochRevalidationEvidence where
  expectedEpoch      := 2
  quorumAttested     := false
  epochMonotoneProof := true
  drainCompleted     := true

def goodRevalEpoch2 : EpochRevalidationEvidence where
  expectedEpoch      := 2
  quorumAttested     := true
  epochMonotoneProof := true
  drainCompleted     := true

def goodRevalEpoch3 : EpochRevalidationEvidence where
  expectedEpoch      := 3
  quorumAttested     := true
  epochMonotoneProof := true
  drainCompleted     := true

def prefRebootAndMigrate : FinTrace MonitorEvent :=
  [ .trigger 1 (some 3) none
  , .hostReboot 2 0
  , .clockTick { epoch := 2, ticks := 50 } true
  , .revalidateEpoch badRevalNoQuorum
  , .revalidateEpoch goodRevalEpoch2
  , .hostMigrate 3 0
  , .revalidateEpoch goodRevalEpoch3
  ]

theorem pos_neg_host_reboot_and_migration :
    let mAfterReboot := runMonitor cfgStd clk0 (prefRebootAndMigrate.take 3)
    let mAfterBadRev := runMonitor cfgStd clk0 (prefRebootAndMigrate.take 4)
    let mAfterGood2  := runMonitor cfgStd clk0 (prefRebootAndMigrate.take 5)
    let mAfterMig    := runMonitor cfgStd clk0 (prefRebootAndMigrate.take 6)
    let mAfterGood3  := runMonitor cfgStd clk0 prefRebootAndMigrate
    -- Reboot immediately suspends authority, retires epoch-1 deadline, and NEVER violates!
    mAfterReboot.clock.authorityValid = false ∧
    mAfterReboot.guaranteeViolated = false ∧
    mAfterReboot.activeDeadlines = [] ∧
    mAfterReboot.abortedByEpochChange = 1 ∧
    clockAuthorizeLeaseChecked mAfterReboot.clock 2 100 = .error .authoritySuspended ∧
    clockAuthorizeLease mAfterReboot.clock.toCore 100 = .error .authoritySuspended ∧
    -- Failed revalidation keeps authority suspended and flags operationalFault!
    mAfterBadRev.clock.authorityValid = false ∧
    mAfterBadRev.operationalFault = true ∧
    -- Valid revalidation restores authority & advances lastAuthorizedEpoch := 2,
    -- while STILL blocking epoch-1 leases!
    mAfterGood2.clock.authorityValid = true ∧
    mAfterGood2.clock.lastAuthorizedEpoch = 2 ∧
    clockAuthorizeLeaseChecked mAfterGood2.clock 2 100 = .ok true ∧
    clockAuthorizeLeaseChecked mAfterGood2.clock 1 100 = .error .crossEpochComparisonForbidden ∧
    -- Migration to epoch 3 immediately suspends authority again until epoch-3 revalidation!
    mAfterMig.clock.authorityValid = false ∧
    clockAuthorizeLeaseChecked mAfterMig.clock 3 100 = .error .authoritySuspended ∧
    mAfterGood3.clock.authorityValid = true ∧
    mAfterGood3.clock.lastAuthorizedEpoch = 3 ∧
    clockAuthorizeLeaseChecked mAfterGood3.clock 3 100 = .ok true ∧
    -- Flagship general theorem check across arbitrary post-reboot sample sequences!
    (∃ st',
      clockHostRebootOrMigrate clk0 2 0 = .ok st' ∧
      st'.authorityValid = false ∧
      ∀ (samples : List ClockSample) (ep exp : Nat),
        clockAuthorizeLeaseChecked (applyClockSamples st' samples) ep exp = .error .authoritySuspended) := by
  dsimp only
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  obtain ⟨st', _, hreb, hauth, _, _, hall, _⟩ :=
    epoch_change_revokes_authority_until_revalidate clk0 { epoch := 2, ticks := 0 } (by decide) (by decide)
  exact ⟨st', hreb, hauth, fun samples ep exp => (hall samples ep exp).2.1⟩

/-! ============================================================================
    11. Strict 5-Axis Diagnostic Separation & Inadmissible Environment
    ============================================================================ -/

def prefMissingClock : FinTrace MonitorEvent :=
  [.missingClockStep]

def prefInadmissibleEnvSatisfied : FinTrace MonitorEvent :=
  [ .trigger 1 (some 3) none
  , .envAssumptionFail none
  , .clockTick { epoch := 1, ticks := 11 } false
  , .response 1 none
  ]

def prefInadmissibleEnvPending : FinTrace MonitorEvent :=
  [ .trigger 1 (some 3) none
  , .envAssumptionFail none
  ]

def prefCapacityFault : FinTrace MonitorEvent :=
  [ .trigger 1 (some 3) none
  , .trigger 2 (some 3) none
  , .trigger 3 (some 3) none
  , .trigger 4 (some 3) none
  , .trigger 5 (some 3) none
  ]

theorem pos_neg_five_axis_diagnostics :
    -- Axis 1: missingClock isolated
    (runMonitor cfgStd clk0 prefMissingClock).diagnostics =
      { missingClock := true, assumptionViolated := false, guaranteeVerdict := .satisfied,
        operationalFault := false, activeDeadlines := 0, authorityValid := true,
        abortedByEpochChange := 0 } ∧
    -- Axis 2: inadmissible environment separated from guarantee `.satisfied`
    (runMonitor cfgStd clk0 prefInadmissibleEnvSatisfied).diagnostics =
      { missingClock := false, assumptionViolated := true, guaranteeVerdict := .satisfied,
        operationalFault := false, activeDeadlines := 0, authorityValid := true,
        abortedByEpochChange := 0 } ∧
    -- Axis 2 + 3: inadmissible environment separated from guarantee `.pending`
    (runMonitor cfgStd clk0 prefInadmissibleEnvPending).diagnostics =
      { missingClock := false, assumptionViolated := true, guaranteeVerdict := .pending,
        operationalFault := false, activeDeadlines := 1, authorityValid := true,
        abortedByEpochChange := 0 } ∧
    -- Axis 4 + 5: capacity overflow sets operationalFault while preserving `activeDeadlines ≤ 4`!
    (runMonitor cfgStd clk0 prefCapacityFault).diagnostics =
      { missingClock := false, assumptionViolated := false, guaranteeVerdict := .pending,
        operationalFault := true, activeDeadlines := 4, authorityValid := true,
        abortedByEpochChange := 0 } :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ============================================================================
    12. `O(active)` Memory Bound Over a 1,000-Tick Trace (2,000 Events!)
    ============================================================================ -/

/-- One clean 2-tick request/response cycle starting at `(reqId, startTick)`:
    trigger -> tick (+1) -> tick (+2) -> response. -/
def mkOneCycle (reqId startTick : Nat) : FinTrace MonitorEvent :=
  [ .trigger reqId (some 3) none
  , .clockTick { epoch := 1, ticks := startTick + 1 } true
  , .clockTick { epoch := 1, ticks := startTick + 2 } true
  , .response reqId none
  ]

/-- `n` sequential 2-tick cycles (`2 * n` logical ticks, `4 * n` trace events). -/
def mkCycleTrace (startId startTick : Nat) : Nat → FinTrace MonitorEvent
  | 0     => []
  | n + 1 => mkOneCycle startId startTick ++ mkCycleTrace (startId + 1) (startTick + 2) n

/-- Concrete 1,000-tick trace (`500` cycles × `2` ticks = `1,000` ticks, `2,000` events). -/
def trace1000Ticks : FinTrace MonitorEvent := mkCycleTrace 1 0 500

private theorem mkCycleTrace_length (startId startTick n : Nat) :
    (mkCycleTrace startId startTick n).length = 4 * n := by
  induction n generalizing startId startTick with
  | zero => rfl
  | succ k ih =>
    simp only [mkCycleTrace, mkOneCycle, List.length_append, List.length_cons, List.length_nil, ih]
    omega

private theorem runOneCycle_clean (reqId startTick tot stepC : Nat) :
    let m0 : PersistentTemporalMonitor :=
      { clock := { epoch := 1, lastAuthorizedEpoch := 1, maxObservedEpoch := 1,
                   lastSample := { epoch := 1, ticks := startTick },
                   authorityValid := true, totalTicksInBoot := tot, stallCount := 0 }
        stepCount := stepC
        activeDeadlines := []
        abortedByEpochChange := 0
        guaranteeViolated := false
        missingClock := false
        assumptionViolated := false
        operationalFault := false }
    runMonitorFrom cfgStd m0 (mkOneCycle reqId startTick) =
      { clock := { epoch := 1, lastAuthorizedEpoch := 1, maxObservedEpoch := 1,
                   lastSample := { epoch := 1, ticks := startTick + 2 },
                   authorityValid := true, totalTicksInBoot := tot + 2, stallCount := 0 }
        stepCount := stepC + 4
        activeDeadlines := []
        abortedByEpochChange := 0
        guaranteeViolated := false
        missingClock := false
        assumptionViolated := false
        operationalFault := false } := by
  dsimp only [mkOneCycle, runMonitorFrom, List.foldl_cons, List.foldl_nil]
  unfold stepPersistentMonitor applyOptSample applyClockSampleToMonitor clockStep entryExpiredAt cfgStd
  simp only [beq_self_eq_true, Bool.false_eq_true, Bool.true_and, Bool.and_true, Bool.or_false,
             Bool.not_true, Bool.not_false, ↓reduceIte, Option.getD_some,
             List.any_nil, List.nil_append, List.length_nil, List.any_cons, List.filter_cons,
             List.filter_nil,
             show ¬ (4 ≤ 0) by decide,
             show (1 == 0) = false by decide,
             show ¬ (1 < 1) by decide,
             show ¬ (startTick + 1 < startTick) by omega,
             show (startTick + 1 == startTick) = false by simp,
             show ¬ (startTick + 3 < startTick + 1) by omega,
             show ¬ (startTick + 2 < startTick + 1) by omega,
             show (startTick + 2 == startTick + 1) = false by simp,
             show ¬ (startTick + 3 < startTick + 2) by omega,
             show startTick + 1 - startTick = 1 by omega,
             show startTick + 2 - (startTick + 1) = 1 by omega,
             decide_false]

private theorem runCycleTrace_clean (n startId startTick tot stepC : Nat) :
    let m0 : PersistentTemporalMonitor :=
      { clock := { epoch := 1, lastAuthorizedEpoch := 1, maxObservedEpoch := 1,
                   lastSample := { epoch := 1, ticks := startTick },
                   authorityValid := true, totalTicksInBoot := tot, stallCount := 0 }
        stepCount := stepC
        activeDeadlines := []
        abortedByEpochChange := 0
        guaranteeViolated := false
        missingClock := false
        assumptionViolated := false
        operationalFault := false }
    runMonitorFrom cfgStd m0 (mkCycleTrace startId startTick n) =
      { clock := { epoch := 1, lastAuthorizedEpoch := 1, maxObservedEpoch := 1,
                   lastSample := { epoch := 1, ticks := startTick + 2 * n },
                   authorityValid := true, totalTicksInBoot := tot + 2 * n, stallCount := 0 }
        stepCount := stepC + 4 * n
        activeDeadlines := []
        abortedByEpochChange := 0
        guaranteeViolated := false
        missingClock := false
        assumptionViolated := false
        operationalFault := false } := by
  induction n generalizing startId startTick tot stepC with
  | zero =>
    simp [mkCycleTrace, runMonitorFrom]
  | succ k ih =>
    dsimp only [mkCycleTrace]
    have hfold : ∀ (m : PersistentTemporalMonitor) (a b : FinTrace MonitorEvent),
        runMonitorFrom cfgStd m (a ++ b) = runMonitorFrom cfgStd (runMonitorFrom cfgStd m a) b := by
      intro m a b; unfold runMonitorFrom; exact List.foldl_append
    rw [hfold, runOneCycle_clean, ih (startId + 1) (startTick + 2) (tot + 2) (stepC + 4)]
    have h1 : startTick + 2 + 2 * k = startTick + 2 * (k + 1) := by omega
    have h2 : tot + 2 + 2 * k = tot + 2 * (k + 1) := by omega
    have h3 : stepC + 4 + 4 * k = stepC + 4 * (k + 1) := by omega
    rw [h1, h2, h3]

/-- **1,000-Tick Bounded-Memory Theorem (`pos_memory_bounded_1000_tick_trace`):**
    Proves over a concrete 1,000-tick (`2,000`-event) trace that:
    1. Total elapsed ticks = `1,000` across `2,000` chronological events.
    2. Final verdict = `.satisfied`, `activeDeadlines = []`.
    3. For EVERY prefix `k : Nat`, `activeDeadlines.length ≤ 4` (`cfgStd.maxOpenRequests`),
       proving `O(active)` memory strictly independent of trace length `T = 1,000`! -/
theorem pos_memory_bounded_1000_tick_trace :
    trace1000Ticks.length = 2000 ∧
    (let mFinal := runMonitor cfgStd (DurableClockState.init 1 0) trace1000Ticks
     mFinal.clock.totalTicksInBoot = 1000 ∧
     mFinal.clock.lastSample = { epoch := 1, ticks := 1000 } ∧
     mFinal.stepCount = 2000 ∧
     mFinal.activeDeadlines = [] ∧
     mFinal.guaranteeVerdict = .satisfied ∧
     mFinal.assumptionViolated = false ∧
     mFinal.operationalFault = false) ∧
    (∀ k : Nat,
      (runMonitor cfgStd (DurableClockState.init 1 0) (trace1000Ticks.take k)).activeDeadlines.length ≤
        cfgStd.maxOpenRequests) := by
  have hlen : trace1000Ticks.length = 2000 := mkCycleTrace_length 1 0 500
  have hrun := runCycleTrace_clean 500 1 0 0 0
  have hinit : PersistentTemporalMonitor.init (DurableClockState.init 1 0) =
      { clock := { epoch := 1, lastAuthorizedEpoch := 1, maxObservedEpoch := 1,
                   lastSample := { epoch := 1, ticks := 0 },
                   authorityValid := true, totalTicksInBoot := 0, stallCount := 0 }
        stepCount := 0
        activeDeadlines := []
        abortedByEpochChange := 0
        guaranteeViolated := false
        missingClock := false
        assumptionViolated := false
        operationalFault := false } := rfl
  refine ⟨hlen, ?_, ?_⟩
  · dsimp only [runMonitor, trace1000Ticks]
    rw [hinit, hrun]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro k
    exact runMonitor_memory_bounded cfgStd (DurableClockState.init 1 0) (trace1000Ticks.take k)

/-! ============================================================================
    13. Blocking #1 Refutation Tests: Epoch Rollback (`1 -> 2 -> 1`) Lease
        Resurrection & Older-Epoch Revalidation (`5 -> 3`) Rejected
    ============================================================================ -/

def forgedRevalEpoch1 : EpochRevalidationEvidence where
  expectedEpoch      := 1
  quorumAttested     := true
  epochMonotoneProof := true
  drainCompleted     := true

def forgedRevalEpoch3 : EpochRevalidationEvidence where
  expectedEpoch      := 3
  quorumAttested     := true
  epochMonotoneProof := true
  drainCompleted     := true

def prefLeaseResurrectionAttack : FinTrace MonitorEvent :=
  [ .hostReboot 2 0
  , .revalidateEpoch goodRevalEpoch2
  , .clockTick { epoch := 1, ticks := 5 } true
  , .hostReboot 1 5
  , .revalidateEpoch forgedRevalEpoch1
  ]

/-- **Negative Refutation Theorem (`neg_epoch_rollback_and_lease_resurrection_rejected`):**
    1. `1 -> 2 -> 1` expired-lease resurrection via BOTH `clockStep` and
       `clockHostRebootOrMigrate` is strictly rejected with `.error .epochRollback`,
       keeping `epoch = 2`, `maxObservedEpoch = 2`, and rejecting epoch-1 leases.
    2. Older-epoch revalidation (`5 -> 3`) is strictly rejected with `.error .revalidationFailed`
       EVEN WHEN `ev.epochMonotoneProof = true`!
    3. Failed revalidation inside `stepPersistentMonitor` forces `authorityValid = false`
       even if authority was previously `true`! -/
theorem neg_epoch_rollback_and_lease_resurrection_rejected :
    -- 1. Direct `1 -> 2 -> 1` rollback rejected at the clock API level
    (let stEp2 : DurableClockState :=
       { epoch := 2, lastAuthorizedEpoch := 2, maxObservedEpoch := 2,
         lastSample := { epoch := 2, ticks := 0 }, authorityValid := true,
         totalTicksInBoot := 0, stallCount := 0 }
     clockStep stEp2 { epoch := 1, ticks := 5 } = .error .epochRollback ∧
     clockHostRebootOrMigrate stEp2 1 5 = .error .epochRollback ∧
     clockRestartSameBoot stEp2 { epoch := 1, ticks := 5 } = .error .epochRollback ∧
     clockAuthorizeLeaseChecked stEp2 1 100 = .error .crossEpochComparisonForbidden) ∧
    -- 2. End-to-end monitor trace: `1 -> 2 -> 1` + forged revalidation fails closed!
    (let mAtk := runMonitor cfgStd clk0 prefLeaseResurrectionAttack
     mAtk.clock.epoch = 2 ∧
     mAtk.clock.maxObservedEpoch = 2 ∧
     mAtk.clock.authorityValid = false ∧
     mAtk.assumptionViolated = true ∧
     mAtk.operationalFault = true ∧
     clockAuthorizeLeaseChecked mAtk.clock 1 100 = .error .authoritySuspended) ∧
    -- 3. Older-epoch revalidation (`5 -> 3`) rejected even with forged `epochMonotoneProof = true`!
    (let stOld5to3 : DurableClockState :=
       { epoch := 3, lastAuthorizedEpoch := 5, maxObservedEpoch := 5,
         lastSample := { epoch := 3, ticks := 0 }, authorityValid := false,
         totalTicksInBoot := 0, stallCount := 0 }
     clockRevalidateEpoch stOld5to3 forgedRevalEpoch3 = .error .revalidationFailed ∧
     -- Even if `maxObservedEpoch` were somehow stale, `epoch ≤ lastAuthorizedEpoch` STILL blocks it!
     clockRevalidateEpoch { stOld5to3 with maxObservedEpoch := 3 } forgedRevalEpoch3 =
       .error .revalidationFailed) ∧
    -- 4. Failed revalidation on an already-authorized state forces `authorityValid = false`!
    (let mAuth := PersistentTemporalMonitor.init clk0
     let mBad := stepPersistentMonitor cfgStd mAuth (.revalidateEpoch forgedRevalEpoch1)
     mAuth.clock.authorityValid = true ∧
     mBad.clock.authorityValid = false ∧
     mBad.operationalFault = true) := by
  refine ⟨⟨clockStep_rejects_epoch_rollback _ _ (by decide) (Or.inl (by decide)),
           clockHostRebootOrMigrate_rejects_epoch_rollback _ _ _ (by decide) (Or.inl (by decide)),
           rfl, rfl⟩,
          ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
          ⟨clockRevalidateEpoch_rejects_non_advancing_epoch _ _ (by decide),
           clockRevalidateEpoch_rejects_non_advancing_epoch _ _ (by decide)⟩,
          ⟨rfl, rfl, rfl⟩⟩

/-! ============================================================================
    14. Blocking #2 Positive Regression: Reboot Retires Prior-Epoch Deadlines
        Preventing Monitor DoS & Enabling Clean `corrId` Reuse in New Epoch
    ============================================================================ -/

def prefFullCapRebootAndReuse : FinTrace MonitorEvent :=
  [ .trigger 1 (some 3) none
  , .trigger 2 (some 3) none
  , .trigger 3 (some 3) none
  , .trigger 4 (some 3) none
  , .hostReboot 2 0
  , .revalidateEpoch goodRevalEpoch2
  , .trigger 1 (some 3) none
  ]

/-- **Positive Regression Theorem (`pos_reboot_retires_prior_deadlines_no_dos`):**
    Opening `maxOpenRequests` (`4`) triggers in epoch 1 -> `.hostReboot 2 0` ->
    `.revalidateEpoch goodRevalEpoch2` -> opening a new trigger reusing `corrId = 1`
    in epoch 2 succeeds cleanly with `operationalFault = false`,
    `activeDeadlines.length = 1`, `abortedByEpochChange = 4`, and clean resolution
    to `.satisfied`! -/
theorem pos_reboot_retires_prior_deadlines_no_dos :
    let mFull    := runMonitor cfgStd clk0 (prefFullCapRebootAndReuse.take 4)
    let mReboot  := runMonitor cfgStd clk0 (prefFullCapRebootAndReuse.take 5)
    let mReused  := runMonitor cfgStd clk0 prefFullCapRebootAndReuse
    let mDone    := runMonitorFrom cfgStd mReused
      [.clockTick { epoch := 2, ticks := 2 } true, .response 1 none]
    mFull.activeDeadlines.length = 4 ∧
    mFull.operationalFault = false ∧
    mReboot.activeDeadlines = [] ∧
    mReboot.abortedByEpochChange = 4 ∧
    mReboot.guaranteeVerdict = .satisfied ∧
    mReboot.operationalFault = false ∧
    mReused.operationalFault = false ∧
    mReused.activeDeadlines.length = 1 ∧
    mReused.abortedByEpochChange = 4 ∧
    mReused.clock.epoch = 2 ∧
    mReused.clock.authorityValid = true ∧
    mDone.guaranteeVerdict = .satisfied ∧
    mDone.activeDeadlines = [] ∧
    mDone.operationalFault = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ============================================================================
    Aggregate Sanity Theorem for `WrelaCI.All` Axiom Closure
    ============================================================================ -/

/-- Bundled proposition covering every ClockMonitor positive, negative, and flagship theorem
    so `#print axioms WrelaCI.All.wrela_all_sanity_check` audits the entire transitive
    closure in one kernel query. -/
def ClockMonitorSanityProp : Prop :=
  -- 1. Identical samples & stalled time
  (let m0 := runMonitor cfgStd clk0 [.trigger 1 (some 3) none]
   let mStall := runMonitor cfgStd clk0 prefStalledOpen
   clockStep clk0 { epoch := 1, ticks := 10 } =
     .ok ({ clk0 with stallCount := 1 }, .stalled) ∧
   mStall.clock.totalTicksInBoot = 0 ∧
   mStall.clock.stallCount = 3 ∧
   mStall.guaranteeVerdict = .pending ∧
   mStall.assumptionViolated = true ∧
   mStall.activeDeadlines.length = 1 ∧
   (∀ n : Nat,
     let mN := runMonitorFrom cfgStd m0 (stalledTicks m0.clock.lastSample n)
     mN.guaranteeVerdict = .pending ∧
     mN.guaranteeVerdict ≠ .satisfied ∧
     mN.clock.totalTicksInBoot = 0) ∧
   (∃ tr : InfTrace MonitorEvent,
     IsPrefix (stalledTicks m0.clock.lastSample 3) tr ∧
     ¬ Eventually (fun s t => (match s t with | .response _ _ => true | _ => false) = true) tr)) ∧
  -- 2. Same-epoch regression rejected
  (clockStep clk0 { epoch := 1, ticks := 9 } = .error .sameEpochRegression ∧
   clockElapsedSameEpoch { epoch := 1, ticks := 10 } { epoch := 1, ticks := 9 } =
     .error .sameEpochRegression ∧
   (let m := runMonitor cfgStd clk0 prefRegression
    m.clock.lastSample = { epoch := 1, ticks := 11 } ∧
    m.assumptionViolated = true ∧
    m.guaranteeVerdict = .pending ∧
    m.activeDeadlines.length = 1)) ∧
  -- 3. Clock skew & cross-epoch guard
  (clockSkewWithin { epoch := 1, ticks := 100 } { epoch := 1, ticks := 102 } 2 = .ok true ∧
   clockSkewWithin { epoch := 1, ticks := 100 } { epoch := 1, ticks := 98 } 2 = .ok true ∧
   clockSkewWithin { epoch := 1, ticks := 100 } { epoch := 1, ticks := 105 } 2 = .ok false ∧
   clockSkewWithin { epoch := 1, ticks := 100 } { epoch := 2, ticks := 100 } 2 =
     .error .crossEpochComparisonForbidden ∧
   clockElapsedSameEpoch { epoch := 1, ticks := 100 } { epoch := 2, ticks := 105 } =
     .error .crossEpochComparisonForbidden) ∧
  -- 4. Out-of-order & duplicated replies
  (let mMid := runMonitor cfgStd clk0 (prefOutOfOrderDup.take 8)
   let mEnd := runMonitor cfgStd clk0 prefOutOfOrderDup
   mMid.activeDeadlines.length = 1 ∧
   mMid.guaranteeVerdict = .pending ∧
   mEnd.activeDeadlines = [] ∧
   mEnd.diagnostics =
     { missingClock         := false
       assumptionViolated   := false
       guaranteeVerdict     := .satisfied
       operationalFault     := false
       activeDeadlines      := 0
       authorityValid       := true
       abortedByEpochChange := 0 }) ∧
  -- 5. Exact deadline K vs K + 1 & non-circular infinite-trace violation soundness
  ((runMonitor cfgStd clk0 prefExactDeadlineK).guaranteeVerdict = .satisfied ∧
   (runMonitor cfgStd clk0 prefExactDeadlineK).activeDeadlines = [] ∧
   (runMonitor cfgStd clk0 prefDeadlineKPlus1).guaranteeVerdict = .violated ∧
   (∀ tr : InfTrace MonitorEvent,
     IsPrefix prefDeadlineKPlus1 tr →
     ¬ InfTraceWithinDeadlines cfgStd clk0 tr ∧
     ∀ n, prefDeadlineKPlus1.length ≤ n →
       (runMonitor cfgStd clk0 (takeInfPrefix tr n)).guaranteeVerdict = .violated)) ∧
  -- 6. Unrelated correlation ID ignored
  ((runMonitor cfgStd clk0 (prefUnrelatedId.take 5)).activeDeadlines.length = 1 ∧
   (runMonitor cfgStd clk0 (prefUnrelatedId.take 5)).guaranteeVerdict = .pending ∧
   (runMonitor cfgStd clk0 prefUnrelatedId).guaranteeVerdict = .violated) ∧
  -- 7. Trigger reuse vs active conflict
  ((let mC := runMonitor cfgStd clk0 prefTriggerConflict
    mC.operationalFault = true ∧
    mC.activeDeadlines.length = 1 ∧
    mC.guaranteeVerdict = .pending) ∧
   (let mR := runMonitor cfgStd clk0 prefTriggerReuseAfterResolve
    mR.operationalFault = false ∧
    mR.activeDeadlines = [] ∧
    mR.guaranteeVerdict = .satisfied)) ∧
  -- 8. Network partition
  ((runMonitor cfgStd clk0 prefShortPartition).guaranteeVerdict = .satisfied ∧
   (runMonitor cfgStd clk0 prefLongPartition).guaranteeVerdict = .violated ∧
   (∀ tr : InfTrace MonitorEvent,
     IsPrefix prefLongPartition tr → ¬ InfTraceWithinDeadlines cfgStd clk0 tr)) ∧
  -- 9. Kill/restart, lossless serialization & checked deserialization
  (let mPre := runMonitor cfgStd clk0 prefBeforeRestart
   let mAfterRestartEv := stepPersistentMonitor cfgStd mPre (.processRestart { epoch := 1, ticks := 11 })
   deserializeMonitor (serializeMonitor mPre) = .ok mPre ∧
   deserializeMonitorChecked cfgStd (serializeMonitor mPre) = .ok mPre ∧
   mAfterRestartEv.activeDeadlines = mPre.activeDeadlines ∧
   mAfterRestartEv.clock.authorityValid = true ∧
   (runMonitorFrom cfgStd mAfterRestartEv suffixSatisfiesAfterRestart).guaranteeVerdict = .satisfied ∧
   (runMonitorFrom cfgStd mPre suffixSatisfiesAfterRestart).guaranteeVerdict = .satisfied ∧
   (runMonitorFrom cfgStd mAfterRestartEv suffixViolatesAfterRestart).guaranteeVerdict = .violated ∧
   (runMonitorFrom cfgStd mPre suffixViolatesAfterRestart).guaranteeVerdict = .violated ∧
   (∀ suffix : FinTrace MonitorEvent,
     (∃ mRest,
       deserializeMonitor (serializeMonitor mPre) = .ok mRest ∧
       (runMonitorFrom cfgStd mRest suffix).guaranteeVerdict =
         (runMonitorFrom cfgStd mPre suffix).guaranteeVerdict) ∧
     (runMonitorFrom cfgStd mAfterRestartEv suffix).guaranteeVerdict =
       (runMonitorFrom cfgStd mPre suffix).guaranteeVerdict ∧
     (runMonitorFrom cfgStd mAfterRestartEv suffix).diagnostics =
       (runMonitorFrom cfgStd mPre suffix).diagnostics) ∧
   deserializeMonitor [1, 2, 3] = .error .truncatedHeader ∧
   deserializeMonitor (99 :: (serializeMonitor mPre).tail) = .error (.unsupportedVersion 99) ∧
   deserializeMonitor (serializeMonitor mPre ++ [777]) = .error .trailingWords ∧
   deserializeMonitor [1, 1, 1, 1, 1, 10, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0] = .error (.invalidBoolTag 2) ∧
   deserializeMonitor [1, 1, 1, 1, 1, 10, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 42, 10] = .error .truncatedEntries ∧
   deserializeMonitorChecked cfgStd corruptSnapEpochZeroAuth = .error .invalidClockInvariant ∧
   deserializeMonitorChecked cfgStd corruptSnapAuthGtMax = .error .invalidClockInvariant ∧
   deserializeMonitorChecked cfgStd corruptSnapExceedsCap = .error .activeDeadlinesExceedLimit) ∧
  -- 10. Host reboot & migration suspending authority until monotonic revalidation
  (let mAfterReboot := runMonitor cfgStd clk0 (prefRebootAndMigrate.take 3)
   let mAfterBadRev := runMonitor cfgStd clk0 (prefRebootAndMigrate.take 4)
   let mAfterGood2  := runMonitor cfgStd clk0 (prefRebootAndMigrate.take 5)
   let mAfterMig    := runMonitor cfgStd clk0 (prefRebootAndMigrate.take 6)
   let mAfterGood3  := runMonitor cfgStd clk0 prefRebootAndMigrate
   mAfterReboot.clock.authorityValid = false ∧
   mAfterReboot.guaranteeViolated = false ∧
   mAfterReboot.activeDeadlines = [] ∧
   mAfterReboot.abortedByEpochChange = 1 ∧
   clockAuthorizeLeaseChecked mAfterReboot.clock 2 100 = .error .authoritySuspended ∧
   clockAuthorizeLease mAfterReboot.clock.toCore 100 = .error .authoritySuspended ∧
   mAfterBadRev.clock.authorityValid = false ∧
   mAfterBadRev.operationalFault = true ∧
   mAfterGood2.clock.authorityValid = true ∧
   mAfterGood2.clock.lastAuthorizedEpoch = 2 ∧
   clockAuthorizeLeaseChecked mAfterGood2.clock 2 100 = .ok true ∧
   clockAuthorizeLeaseChecked mAfterGood2.clock 1 100 = .error .crossEpochComparisonForbidden ∧
   mAfterMig.clock.authorityValid = false ∧
   clockAuthorizeLeaseChecked mAfterMig.clock 3 100 = .error .authoritySuspended ∧
   mAfterGood3.clock.authorityValid = true ∧
   mAfterGood3.clock.lastAuthorizedEpoch = 3 ∧
   clockAuthorizeLeaseChecked mAfterGood3.clock 3 100 = .ok true ∧
   (∃ st',
     clockHostRebootOrMigrate clk0 2 0 = .ok st' ∧
     st'.authorityValid = false ∧
     ∀ (samples : List ClockSample) (ep exp : Nat),
       clockAuthorizeLeaseChecked (applyClockSamples st' samples) ep exp = .error .authoritySuspended)) ∧
  -- 11. 5-axis diagnostic separation & inadmissible environment
  ((runMonitor cfgStd clk0 prefMissingClock).diagnostics =
     { missingClock := true, assumptionViolated := false, guaranteeVerdict := .satisfied,
       operationalFault := false, activeDeadlines := 0, authorityValid := true,
       abortedByEpochChange := 0 } ∧
   (runMonitor cfgStd clk0 prefInadmissibleEnvSatisfied).diagnostics =
     { missingClock := false, assumptionViolated := true, guaranteeVerdict := .satisfied,
       operationalFault := false, activeDeadlines := 0, authorityValid := true,
       abortedByEpochChange := 0 } ∧
   (runMonitor cfgStd clk0 prefInadmissibleEnvPending).diagnostics =
     { missingClock := false, assumptionViolated := true, guaranteeVerdict := .pending,
       operationalFault := false, activeDeadlines := 1, authorityValid := true,
       abortedByEpochChange := 0 } ∧
   (runMonitor cfgStd clk0 prefCapacityFault).diagnostics =
     { missingClock := false, assumptionViolated := false, guaranteeVerdict := .pending,
       operationalFault := true, activeDeadlines := 4, authorityValid := true,
       abortedByEpochChange := 0 }) ∧
  -- 12. 1,000-tick O(active) memory bound
  (trace1000Ticks.length = 2000 ∧
   (let mFinal := runMonitor cfgStd (DurableClockState.init 1 0) trace1000Ticks
    mFinal.clock.totalTicksInBoot = 1000 ∧
    mFinal.clock.lastSample = { epoch := 1, ticks := 1000 } ∧
    mFinal.stepCount = 2000 ∧
    mFinal.activeDeadlines = [] ∧
    mFinal.guaranteeVerdict = .satisfied ∧
    mFinal.assumptionViolated = false ∧
    mFinal.operationalFault = false) ∧
   (∀ k : Nat,
     (runMonitor cfgStd (DurableClockState.init 1 0) (trace1000Ticks.take k)).activeDeadlines.length ≤
       cfgStd.maxOpenRequests)) ∧
  -- 13. Epoch rollback & lease resurrection refutation (`1 -> 2 -> 1`, `5 -> 3`)
  ((let stEp2 : DurableClockState :=
      { epoch := 2, lastAuthorizedEpoch := 2, maxObservedEpoch := 2,
        lastSample := { epoch := 2, ticks := 0 }, authorityValid := true,
        totalTicksInBoot := 0, stallCount := 0 }
    clockStep stEp2 { epoch := 1, ticks := 5 } = .error .epochRollback ∧
    clockHostRebootOrMigrate stEp2 1 5 = .error .epochRollback ∧
    clockRestartSameBoot stEp2 { epoch := 1, ticks := 5 } = .error .epochRollback ∧
    clockAuthorizeLeaseChecked stEp2 1 100 = .error .crossEpochComparisonForbidden) ∧
   (let mAtk := runMonitor cfgStd clk0 prefLeaseResurrectionAttack
    mAtk.clock.epoch = 2 ∧
    mAtk.clock.maxObservedEpoch = 2 ∧
    mAtk.clock.authorityValid = false ∧
    mAtk.assumptionViolated = true ∧
    mAtk.operationalFault = true ∧
    clockAuthorizeLeaseChecked mAtk.clock 1 100 = .error .authoritySuspended) ∧
   (let stOld5to3 : DurableClockState :=
      { epoch := 3, lastAuthorizedEpoch := 5, maxObservedEpoch := 5,
        lastSample := { epoch := 3, ticks := 0 }, authorityValid := false,
        totalTicksInBoot := 0, stallCount := 0 }
    clockRevalidateEpoch stOld5to3 forgedRevalEpoch3 = .error .revalidationFailed ∧
    clockRevalidateEpoch { stOld5to3 with maxObservedEpoch := 3 } forgedRevalEpoch3 =
      .error .revalidationFailed) ∧
   (let mAuth := PersistentTemporalMonitor.init clk0
    let mBad := stepPersistentMonitor cfgStd mAuth (.revalidateEpoch forgedRevalEpoch1)
    mAuth.clock.authorityValid = true ∧
    mBad.clock.authorityValid = false ∧
    mBad.operationalFault = true)) ∧
  -- 14. Prior-epoch deadline retirement on reboot preventing monitor DoS
  (let mFull    := runMonitor cfgStd clk0 (prefFullCapRebootAndReuse.take 4)
   let mReboot  := runMonitor cfgStd clk0 (prefFullCapRebootAndReuse.take 5)
   let mReused  := runMonitor cfgStd clk0 prefFullCapRebootAndReuse
   let mDone    := runMonitorFrom cfgStd mReused
     [.clockTick { epoch := 2, ticks := 2 } true, .response 1 none]
   mFull.activeDeadlines.length = 4 ∧
   mFull.operationalFault = false ∧
   mReboot.activeDeadlines = [] ∧
   mReboot.abortedByEpochChange = 4 ∧
   mReboot.guaranteeVerdict = .satisfied ∧
   mReboot.operationalFault = false ∧
   mReused.operationalFault = false ∧
   mReused.activeDeadlines.length = 1 ∧
   mReused.abortedByEpochChange = 4 ∧
   mReused.clock.epoch = 2 ∧
   mReused.clock.authorityValid = true ∧
   mDone.guaranteeVerdict = .satisfied ∧
   mDone.activeDeadlines = [] ∧
   mDone.operationalFault = false) ∧
  -- 15. Core clockStep <-> clockAdvance bridge + checked deserializer soundness + non-vacuity
  ((∀ st st' sample kind,
     clockStep st sample = .ok (st', kind) →
     clockAdvance st.toCore sample = .ok st'.toCore) ∧
   (∀ cfg words m,
     deserializeMonitorChecked cfg words = .ok m →
     m.clock.WellFormed ∧
     (m.clock.epoch = 0 → m.clock.authorityValid = false) ∧
     m.clock.lastAuthorizedEpoch ≤ m.clock.maxObservedEpoch ∧
     m.activeDeadlines.length ≤ cfg.maxOpenRequests) ∧
   InfTraceWithinDeadlines cfgStd clk0 (fun t =>
     if t % 3 = 0 then .trigger (t / 3) (some 1) none
     else if t % 3 = 1 then .response (t / 3) none
     else .clockTick { epoch := clk0.epoch, ticks := clk0.lastSample.ticks + (t / 3) + 1 } true))

theorem clock_monitor_sanity_check : ClockMonitorSanityProp :=
  ⟨ pos_identical_samples_and_stalled_time
  , neg_same_epoch_regression_rejected
  , pos_neg_clock_skew
  , pos_out_of_order_and_duplicated_replies
  , pos_neg_exact_deadline_K_vs_K_plus_1
  , neg_unrelated_correlation_id_ignored
  , pos_neg_trigger_id_reuse_vs_active_conflict
  , pos_neg_network_partition
  , pos_neg_kill_restart_and_wire_codec
  , pos_neg_host_reboot_and_migration
  , pos_neg_five_axis_diagnostics
  , pos_memory_bounded_1000_tick_trace
  , neg_epoch_rollback_and_lease_resurrection_rejected
  , pos_reboot_retires_prior_deadlines_no_dos
  , ⟨ fun st st' sample kind h => clockStep_toCore_matches_core_clockAdvance st st' sample kind h
    , fun cfg words m h => deserializeMonitorChecked_sound cfg words m h
    , infTraceWithinDeadlines_nonvacuous cfgStd clk0 ⟩
  ⟩

end WrelaCI.ClockMonitorTests
