/-
  WrelaLeaseWitness.LeaseTimerProof: Formal Lease Service Temporal
  Witness — Unconditional Safety, Exact Boundary Expiry, Epoch Invalidation,
  Progress/Stall Separation, Restart & Migration Recovery, Negative Refutations,
  and Machine-Checked RV64IM Authorization Gate Witness.

  Scope honesty:
  - Models a SINGLE authoritative bounded clock/lease service (`keys : 0..15`).
  - Explicitly NOT distributed lease consensus.
  - Safety (`lease_exclusivity_safety`, `lease_no_stale_holder_after_expiry`,
    `lease_no_stale_holder_after_epoch_invalidation`) is proved UNCONDITIONALLY
    WITHOUT assuming prompt tick delivery or clock progress!
  - Progress/expiry-notification liveness (`lease_bounded_response_under_tick_progress`)
    explicitly isolates its external `TickDeliveryProgress` assumption into an
    `AssumeGuaranteeTrace` (`TraceAssumes`) with a constructive admissibility witness.
  - Stalled-clock behavior (`lease_stalled_clock_pending_not_proved`) proves that
    safety still holds while liveness stays `.pending` (NEVER falsely reported as
    proved by finite simulation!).

  Soundness discipline:
  - Zero `sorry`, zero custom axioms (strictly <= {propext, Quot.sound, Classical.choice}),
    zero `native_decide`, zero `bv_decide`, zero `unsafe`, zero `partial`,
    zero `implemented_by`, zero IEEE-754 floats.
-/
import WrelaCore.Core.RelationalContract
import WrelaCore.Core.Refinement
import WrelaCore.Core.TracesAndDist
import WrelaCore.Isa.Rv64
import WrelaTargets.Domains.ClockMonitor

namespace WrelaLeaseWitness

open WrelaCore.Core.RelationalContract
open WrelaCore.Core.Refinement
open WrelaCore.Core.TracesAndDist
open WrelaCore.Isa.Rv64
open WrelaTargets.Domains.ClockMonitor

/-! ============================================================================
    1. Authoritative Bounded Lease Service Specification Model
       (Matches `specs/machines/lease_timer.wrela` exact transition semantics)
    ============================================================================ -/

/-- Bounded key-space capacity (`keys : 0..15`), matching `max_keys == 16` in `lease_timer.wrela`. -/
def MAX_LEASE_KEYS : Nat := 16

/-- Maximum permitted TTL per acquisition, matching `ttl <= 1000000`. -/
def MAX_LEASE_TTL : Nat := 1000000

/-- Maximum logical clock tick domain, matching `clock_tick <= 1000000000`. -/
def MAX_CLOCK_TICK : Nat := 1000000000

/-- Single bounded lease slot for one key `k ∈ 0..MAX_LEASE_KEYS-1`.
    `holder = 0` denotes an unused/released slot; `holder > 0` denotes an active lease
    granted in `leaseEpoch` with exclusive expiry boundary `expiryTick` (valid iff
    `clock_tick < expiryTick`, strictly rejected at `clock_tick == expiryTick`!). -/
structure LeaseSlot where
  holder         : Nat
  leaseEpoch     : Nat
  expiryTick     : Nat
  expiryNotified : Bool
  deriving DecidableEq, BEq, Repr

namespace LeaseSlot

def empty : LeaseSlot :=
  { holder := 0, leaseEpoch := 0, expiryTick := 0, expiryNotified := false }

def WellFormed (sl : LeaseSlot) : Prop :=
  (sl.holder = 0 → sl.leaseEpoch = 0 ∧ sl.expiryTick = 0) ∧
  (0 < sl.holder → 0 < sl.leaseEpoch)

theorem empty_wellFormed : WellFormed empty := by
  exact ⟨fun _ => ⟨rfl, rfl⟩, fun h => by cases h⟩

end LeaseSlot

/-- Abstract durable state of the single authoritative bounded lease service. -/
structure LeaseState where
  clock : DurableClockState
  slots : Nat → LeaseSlot

namespace LeaseState

/-- Clean initial state at positive epoch `ep` (default `1`), tick `t` (default `0`),
    with all `MAX_LEASE_KEYS` lease slots empty. -/
def initAt (ep t : Nat) : LeaseState :=
  { clock := DurableClockState.init ep t
    slots := fun _ => LeaseSlot.empty }

def init : LeaseState := initAt 1 0

/-- State invariant preserved across every legal transition of `leaseContract`. -/
def WellFormed (s : LeaseState) : Prop :=
  s.clock.WellFormed ∧
  s.clock.lastSample.ticks ≤ MAX_CLOCK_TICK ∧
  (∀ k, MAX_LEASE_KEYS ≤ k → s.slots k = LeaseSlot.empty) ∧
  (∀ k, (s.slots k).WellFormed)

theorem initAt_wellFormed (ep t : Nat) (hep : 0 < ep) (ht : t ≤ MAX_CLOCK_TICK) :
    WellFormed (initAt ep t) := by
  refine ⟨⟨rfl, hep, rfl, Nat.le_refl _, fun _ => rfl⟩, ht, fun _ _ => rfl, fun _ => LeaseSlot.empty_wellFormed⟩

theorem init_wellFormed : WellFormed init :=
  initAt_wellFormed 1 0 (by decide) (by decide)

/-- Update a single key slot, leaving every `k ≠ key` untouched. -/
def setSlot (s : LeaseState) (key : Nat) (sl : LeaseSlot) : LeaseState :=
  { s with slots := fun k => if k == key then sl else s.slots k }

/-- Clear all lease slots (used on `revalidateEpoch` to invalidate all prior-epoch leases). -/
def clearAllSlots (s : LeaseState) : LeaseState :=
  { s with slots := fun _ => LeaseSlot.empty }

/-- Mark `expiryNotified := true` on every same-epoch active slot whose `expiryTick ≤ tick`. -/
def markExpiredSlots (s : LeaseState) (ep tick : Nat) : LeaseState :=
  { s with
    slots := fun k =>
      let sl := s.slots k
      if sl.holder > 0 && sl.leaseEpoch == ep && decide (sl.expiryTick ≤ tick) then
        { sl with expiryNotified := true }
      else
        sl }

end LeaseState

/-- Command alphabet matching the 5 handlers of `specs/machines/lease_timer.wrela`. -/
inductive LeaseCmd where
  | acquire (key holder ttl : Nat) (sample : ClockSample)
  | authorize (key holder reqEpoch : Nat) (sample : ClockSample)
  | release (key holder reqEpoch : Nat)
  | tickClock (sample : ClockSample)
  | revalidateEpoch (newTick : Nat) (ev : EpochRevalidationEvidence)
  deriving DecidableEq, BEq, Repr

/-- Business rejection error domain for `leaseContract`. -/
inductive LeaseErr where
  | invalidDomain
  | authoritySuspended
  | clockRejected (err : ClockErr)
  | leaseHeldByAnother
  | leaseExpiredAtBoundary
  | staleHolderOrEpoch
  | revalidationFailed
  deriving DecidableEq, BEq, Repr

/-- Ordered observable effects matching `specs/machines/lease_timer.wrela`. -/
inductive LeaseEffect where
  | acquired (key holder epoch : Nat)
  | released (key epoch : Nat)
  | leaseExpiredScan (epoch tick : Nat)
  | epochRevalidated (epoch tick : Nat)
  deriving DecidableEq, BEq, Repr

/-- Well-formed input domain predicate matching the `dom` clauses of `lease_timer.wrela`. -/
def leaseDom (cmd : LeaseCmd) : Prop :=
  match cmd with
  | .acquire key holder ttl sample =>
      key < MAX_LEASE_KEYS ∧ 0 < holder ∧ 0 < ttl ∧ ttl ≤ MAX_LEASE_TTL ∧
      0 < sample.epoch ∧ sample.ticks ≤ MAX_CLOCK_TICK
  | .authorize key holder reqEpoch sample =>
      key < MAX_LEASE_KEYS ∧ 0 < holder ∧ 0 < reqEpoch ∧
      0 < sample.epoch ∧ sample.ticks ≤ MAX_CLOCK_TICK
  | .release key holder reqEpoch =>
      key < MAX_LEASE_KEYS ∧ 0 < holder ∧ 0 < reqEpoch
  | .tickClock sample =>
      0 < sample.epoch ∧ sample.ticks ≤ MAX_CLOCK_TICK
  | .revalidateEpoch newTick ev =>
      0 < ev.expectedEpoch ∧ newTick ≤ MAX_CLOCK_TICK

/-- Two-sided acceptance predicate matching the `accept iff` clauses of `lease_timer.wrela`. -/
def leaseAccept (s : LeaseState) (cmd : LeaseCmd) : Prop :=
  match cmd with
  | .acquire key _ _ sample =>
      let sl := s.slots key
      s.clock.authorityValid = true ∧
      sample.epoch = s.clock.epoch ∧
      s.clock.lastSample.ticks ≤ sample.ticks ∧
      (sl.holder = 0 ∨ sl.expiryTick ≤ sample.ticks ∨ sl.leaseEpoch ≠ sample.epoch)
  | .authorize key holder reqEpoch sample =>
      let sl := s.slots key
      s.clock.authorityValid = true ∧
      sample.epoch = s.clock.epoch ∧
      s.clock.lastSample.ticks ≤ sample.ticks ∧
      sl.holder = holder ∧
      sl.leaseEpoch = reqEpoch ∧
      reqEpoch = sample.epoch ∧
      sample.ticks < sl.expiryTick
  | .release key holder reqEpoch =>
      let sl := s.slots key
      s.clock.authorityValid = true ∧
      sl.holder = holder ∧
      sl.leaseEpoch = reqEpoch ∧
      reqEpoch = s.clock.epoch
  | .tickClock sample =>
      s.clock.maxObservedEpoch ≤ sample.epoch ∧
      s.clock.epoch ≤ sample.epoch ∧
      (s.clock.epoch < sample.epoch ∨ s.clock.lastSample.ticks ≤ sample.ticks)
  | .revalidateEpoch newTick ev =>
      s.clock.authorityValid = false ∧
      s.clock.lastAuthorizedEpoch < s.clock.epoch ∧
      s.clock.epoch = s.clock.maxObservedEpoch ∧
      ev.expectedEpoch = s.clock.epoch ∧
      s.clock.lastSample.ticks ≤ newTick ∧
      ev.quorumAttested = true ∧
      ev.epochMonotoneProof = true ∧
      ev.drainCompleted = true

/-- Total deterministic transition function for the single authoritative lease service.
    Directly integrates `WrelaTargets.Domains.ClockMonitor.{clockStep, clockRevalidateEpoch}`. -/
def leaseStep (s : LeaseState) (cmd : LeaseCmd) :
    LeaseState × Outcome Nat LeaseErr × List LeaseEffect :=
  match cmd with
  | .acquire key holder ttl sample =>
      if !s.clock.authorityValid then
        (s, .reject .authoritySuspended, [])
      else if sample.epoch != s.clock.epoch then
        (s, .reject (.clockRejected .crossEpochComparisonForbidden), [])
      else
        match clockStep s.clock sample with
        | .error e => (s, .reject (.clockRejected e), [])
        | .ok (clk', _) =>
            let sl := s.slots key
            if sl.holder == 0 || decide (sl.expiryTick ≤ sample.ticks) || sl.leaseEpoch != sample.epoch then
              let newSlot : LeaseSlot :=
                { holder         := holder
                  leaseEpoch     := sample.epoch
                  expiryTick     := sample.ticks + ttl
                  expiryNotified := false }
              let s' : LeaseState := { (s.setSlot key newSlot) with clock := clk' }
              (s', .ok sample.epoch, [.acquired key holder sample.epoch])
            else
              (s, .reject .leaseHeldByAnother, [])
  | .authorize key holder reqEpoch sample =>
      if !s.clock.authorityValid then
        (s, .reject .authoritySuspended, [])
      else if sample.epoch != s.clock.epoch then
        (s, .reject (.clockRejected .crossEpochComparisonForbidden), [])
      else
        match clockStep s.clock sample with
        | .error e => (s, .reject (.clockRejected e), [])
        | .ok (clk', _) =>
            let sl := s.slots key
            if sl.holder != holder || sl.leaseEpoch != reqEpoch || reqEpoch != sample.epoch then
              (s, .reject .staleHolderOrEpoch, [])
            else if decide (sample.ticks < sl.expiryTick) then
              ({ s with clock := clk' }, .ok reqEpoch, [])
            else
              -- Exact boundary `sample.ticks == sl.expiryTick` OR `sample.ticks > sl.expiryTick`!
              (s, .reject .leaseExpiredAtBoundary, [])
  | .release key holder reqEpoch =>
      if !s.clock.authorityValid then
        (s, .reject .authoritySuspended, [])
      else
        let sl := s.slots key
        if sl.holder == holder && sl.leaseEpoch == reqEpoch && reqEpoch == s.clock.epoch then
          (s.setSlot key LeaseSlot.empty, .ok reqEpoch, [.released key reqEpoch])
        else
          (s, .reject .staleHolderOrEpoch, [])
  | .tickClock sample =>
      match clockStep s.clock sample with
      | .error e => (s, .reject (.clockRejected e), [])
      | .ok (clk', .epochChanged _ _) =>
          -- Epoch change immediately suspends `authorityValid := false`!
          ({ s with clock := clk' }, .ok sample.ticks, [.leaseExpiredScan sample.epoch sample.ticks])
      | .ok (clk', _) =>
          let s' := { (s.markExpiredSlots sample.epoch sample.ticks) with clock := clk' }
          (s', .ok sample.ticks, [.leaseExpiredScan sample.epoch sample.ticks])
  | .revalidateEpoch newTick ev =>
      if s.clock.authorityValid then
        (s, .reject .revalidationFailed, [])
      else if newTick < s.clock.lastSample.ticks then
        (s, .reject (.clockRejected .sameEpochRegression), [])
      else
        match clockRevalidateEpoch s.clock ev with
        | .error _ => (s, .reject .revalidationFailed, [])
        | .ok clkAuth =>
            let sample : ClockSample := { epoch := clkAuth.epoch, ticks := newTick }
            match clockStep clkAuth sample with
            | .error e => (s, .reject (.clockRejected e), [])
            | .ok (clk', _) =>
                let s' := { (s.clearAllSlots) with clock := clk' }
                (s', .ok ev.expectedEpoch, [.epochRevalidated ev.expectedEpoch newTick])

/-- Full `WrelaCore.Core.RelationalContract.TransitionContract` for `lease_timer`. -/
def leaseContract : TransitionContract LeaseState LeaseCmd Nat LeaseErr LeaseEffect where
  init   := fun s => s = LeaseState.init
  dom    := fun _ cmd => leaseDom cmd
  accept := leaseAccept
  step   := fun s cmd s' out effs => leaseStep s cmd = (s', out, effs)
  inv    := LeaseState.WellFormed

/-! ### Helper Lemmas on `clockStep` & `LeaseState` Preservation -/

private theorem clockStep_same_epoch_ok (clk : DurableClockState) (sample : ClockSample)
    (heq : sample.epoch = clk.epoch) (hpos : 0 < sample.epoch)
    (hfloor : clk.maxObservedEpoch ≤ clk.epoch)
    (hle : clk.lastSample.ticks ≤ sample.ticks) :
    ∃ clk' k,
      clockStep clk sample = .ok (clk', k) ∧
      (k = .stalled ∨ ∃ d, k = .advanced d) ∧
      clk'.epoch = clk.epoch ∧
      clk'.lastSample = sample ∧
      clk'.authorityValid = clk.authorityValid := by
  unfold clockStep
  have hnz : (sample.epoch == 0) = false := by simp; omega
  have hnrb1 : ¬ (sample.epoch < clk.maxObservedEpoch) := by omega
  have hnrb2 : ¬ (sample.epoch < clk.epoch) := by omega
  have hsame : (sample.epoch == clk.epoch) = true := by simp [heq]
  have hnlt : ¬ (sample.ticks < clk.lastSample.ticks) := by omega
  simp only [hnz, Bool.false_eq_true, ↓reduceIte, hnrb1, hnrb2, decide_false, Bool.or_self, hsame, hnlt]
  by_cases ht : sample.ticks = clk.lastSample.ticks
  · have htb : (sample.ticks == clk.lastSample.ticks) = true := by simp [ht]
    simp only [htb, ↓reduceIte]
    exact ⟨_, _, rfl, Or.inl rfl, rfl, rfl, rfl⟩
  · have htb : (sample.ticks == clk.lastSample.ticks) = false := beq_false_of_ne ht
    simp only [htb, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, _, rfl, Or.inr ⟨_, rfl⟩, rfl, rfl, rfl⟩

private theorem clockStep_wellFormed {clk clk' : DurableClockState} {sample : ClockSample}
    {k : ClockTransitionKind}
    (hclkWf : clk.WellFormed)
    (hstep : clockStep clk sample = .ok (clk', k)) :
    clk'.WellFormed ∧ clk'.lastSample = sample ∧ clk'.epoch = sample.epoch := by
  rcases hclkWf with ⟨_, _, hEpMax, hAuthLe, hAuthEq⟩
  unfold clockStep at hstep
  by_cases hz : sample.epoch = 0
  · simp [hz] at hstep
  · have hzf : (sample.epoch == 0) = false := beq_false_of_ne hz
    simp only [hzf, Bool.false_eq_true, ↓reduceIte] at hstep
    by_cases hrb : sample.epoch < clk.maxObservedEpoch ∨ sample.epoch < clk.epoch
    · have hrbT : (decide (sample.epoch < clk.maxObservedEpoch) || decide (sample.epoch < clk.epoch)) = true := by
        cases hrb with
        | inl h => simp [h]
        | inr h => simp [h]
      simp [hrbT] at hstep
    · have hnrb1 : ¬ (sample.epoch < clk.maxObservedEpoch) := fun h => hrb (Or.inl h)
      have hnrb2 : ¬ (sample.epoch < clk.epoch) := fun h => hrb (Or.inr h)
      simp only [hnrb1, hnrb2, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hstep
      by_cases heq : sample.epoch = clk.epoch
      · have heqt : (sample.epoch == clk.epoch) = true := by simp [heq]
        simp only [heqt, ↓reduceIte] at hstep
        by_cases hlt : sample.ticks < clk.lastSample.ticks
        · simp [hlt] at hstep
        · simp only [hlt, ↓reduceIte] at hstep
          by_cases hteq : sample.ticks = clk.lastSample.ticks
          · have hteqt : (sample.ticks == clk.lastSample.ticks) = true := by simp [hteq]
            simp only [hteqt, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hstep
            rcases hstep with ⟨rfl, _⟩
            exact ⟨⟨heq, heq ▸ Nat.pos_of_ne_zero hz, hEpMax, hAuthLe, hAuthEq⟩, rfl, heq.symm⟩
          · have hteqf : (sample.ticks == clk.lastSample.ticks) = false := beq_false_of_ne hteq
            simp only [hteqf, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hstep
            rcases hstep with ⟨rfl, _⟩
            exact ⟨⟨heq, heq ▸ Nat.pos_of_ne_zero hz, hEpMax, hAuthLe, hAuthEq⟩, rfl, heq.symm⟩
      · have heqf : (sample.epoch == clk.epoch) = false := beq_false_of_ne heq
        simp only [heqf, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hstep
        rcases hstep with ⟨rfl, _⟩
        exact ⟨⟨rfl, Nat.pos_of_ne_zero hz, rfl, by dsimp only; omega, fun h => by cases h⟩, rfl, rfl⟩

private theorem setSlot_wellFormed (s : LeaseState) (key : Nat) (sl : LeaseSlot)
    (hkey : key < MAX_LEASE_KEYS) (hsl : sl.WellFormed)
    (hinv : s.WellFormed) :
    (s.setSlot key sl).WellFormed := by
  rcases hinv with ⟨hclk, htick, hbound, hslots⟩
  refine ⟨hclk, htick, ?_, ?_⟩
  · intro k hk
    unfold LeaseState.setSlot
    have hne : (k == key) = false := by simp; omega
    simp [hne, hbound k hk]
  · intro k
    unfold LeaseState.setSlot
    by_cases hkeq : k = key
    · subst hkeq; simpa using hsl
    · have hne : (k == key) = false := beq_false_of_ne hkeq
      simpa [hne] using hslots k

private theorem markExpiredSlots_wellFormed (s : LeaseState) (ep tick : Nat)
    (hinv : s.WellFormed) :
    (s.markExpiredSlots ep tick).WellFormed := by
  rcases hinv with ⟨hclk, htick, hbound, hslots⟩
  refine ⟨hclk, htick, ?_, ?_⟩
  · intro k hk
    unfold LeaseState.markExpiredSlots
    dsimp only
    rw [hbound k hk]
    rfl
  · intro k
    unfold LeaseState.markExpiredSlots
    dsimp only
    split
    · exact hslots k
    · exact hslots k

/-! ### Mandatory Relational Contract Laws (`WellFormedContract`, `DeterministicContract`, Frame) -/

theorem leaseContract_invPreserved : InvPreserved leaseContract := by
  refine ⟨fun s hs => hs ▸ LeaseState.init_wellFormed, ?_⟩
  intro s cmd s' out effs hinv hdom hstep
  dsimp [leaseContract] at hinv hdom hstep
  cases cmd with
  | acquire key holder ttl sample =>
    rcases hdom with ⟨hkey, hhol, httl, _, hepos, htick⟩
    unfold leaseStep at hstep
    by_cases hauth : s.clock.authorityValid = true
    · simp only [hauth, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
      by_cases hep : sample.epoch = s.clock.epoch
      · have hneF : (sample.epoch != s.clock.epoch) = false := by simp [hep]
        simp only [hneF, Bool.false_eq_true, ↓reduceIte] at hstep
        cases hcs : clockStep s.clock sample with
        | error e =>
          simp only [hcs, Prod.mk.injEq] at hstep
          rcases hstep with ⟨rfl, _, _⟩
          exact hinv
        | ok p =>
          rcases p with ⟨clk', k⟩
          simp only [hcs] at hstep
          split at hstep
          · simp only [Prod.mk.injEq] at hstep
            rcases hstep with ⟨rfl, _, _⟩
            have ⟨hclkWf, hclkS, _⟩ := clockStep_wellFormed hinv.1 hcs
            have hnewSl : LeaseSlot.WellFormed
                { holder := holder, leaseEpoch := sample.epoch, expiryTick := sample.ticks + ttl, expiryNotified := false } :=
              ⟨fun h0 => by dsimp only at h0; omega, fun _ => hepos⟩
            have hset := setSlot_wellFormed s key _ hkey hnewSl hinv
            exact ⟨hclkWf, by rw [hclkS]; exact htick, hset.2.2.1, hset.2.2.2⟩
          · simp only [Prod.mk.injEq] at hstep
            rcases hstep with ⟨rfl, _, _⟩
            exact hinv
      · have hneT : (sample.epoch != s.clock.epoch) = true := by simp [bne, hep]
        simp only [hneT, ↓reduceIte, Prod.mk.injEq] at hstep
        rcases hstep with ⟨rfl, _, _⟩
        exact hinv
    · have hauthF : s.clock.authorityValid = false := Bool.eq_false_iff.mpr hauth
      simp only [hauthF, Bool.not_false, ↓reduceIte, Prod.mk.injEq] at hstep
      rcases hstep with ⟨rfl, _, _⟩
      exact hinv
  | authorize key holder reqEpoch sample =>
    rcases hdom with ⟨_, _, _, _, htick⟩
    unfold leaseStep at hstep
    by_cases hauth : s.clock.authorityValid = true
    · simp only [hauth, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
      by_cases hep : sample.epoch = s.clock.epoch
      · have hneF : (sample.epoch != s.clock.epoch) = false := by simp [hep]
        simp only [hneF, Bool.false_eq_true, ↓reduceIte] at hstep
        cases hcs : clockStep s.clock sample with
        | error e =>
          simp only [hcs, Prod.mk.injEq] at hstep
          rcases hstep with ⟨rfl, _, _⟩
          exact hinv
        | ok p =>
          rcases p with ⟨clk', k⟩
          simp only [hcs] at hstep
          split at hstep
          · simp only [Prod.mk.injEq] at hstep
            rcases hstep with ⟨rfl, _, _⟩
            exact hinv
          · split at hstep
            · simp only [Prod.mk.injEq] at hstep
              rcases hstep with ⟨rfl, _, _⟩
              have ⟨hclkWf, hclkS, _⟩ := clockStep_wellFormed hinv.1 hcs
              exact ⟨hclkWf, by rw [hclkS]; exact htick, hinv.2.2.1, hinv.2.2.2⟩
            · simp only [Prod.mk.injEq] at hstep
              rcases hstep with ⟨rfl, _, _⟩
              exact hinv
      · have hneT : (sample.epoch != s.clock.epoch) = true := by simp [bne, hep]
        simp only [hneT, ↓reduceIte, Prod.mk.injEq] at hstep
        rcases hstep with ⟨rfl, _, _⟩
        exact hinv
    · have hauthF : s.clock.authorityValid = false := Bool.eq_false_iff.mpr hauth
      simp only [hauthF, Bool.not_false, ↓reduceIte, Prod.mk.injEq] at hstep
      rcases hstep with ⟨rfl, _, _⟩
      exact hinv
  | release key holder reqEpoch =>
    rcases hdom with ⟨hkey, _, _⟩
    unfold leaseStep at hstep
    by_cases hauth : s.clock.authorityValid = true
    · simp only [hauth, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
      split at hstep
      · simp only [Prod.mk.injEq] at hstep
        rcases hstep with ⟨rfl, _, _⟩
        exact setSlot_wellFormed s key LeaseSlot.empty hkey LeaseSlot.empty_wellFormed hinv
      · simp only [Prod.mk.injEq] at hstep
        rcases hstep with ⟨rfl, _, _⟩
        exact hinv
    · have hauthF : s.clock.authorityValid = false := Bool.eq_false_iff.mpr hauth
      simp only [hauthF, Bool.not_false, ↓reduceIte, Prod.mk.injEq] at hstep
      rcases hstep with ⟨rfl, _, _⟩
      exact hinv
  | tickClock sample =>
    rcases hdom with ⟨_, htick⟩
    unfold leaseStep at hstep
    cases hcs : clockStep s.clock sample with
    | error e =>
      simp only [hcs, Prod.mk.injEq] at hstep
      rcases hstep with ⟨rfl, _, _⟩
      exact hinv
    | ok p =>
      rcases p with ⟨clk', k⟩
      have ⟨hclkWf, hclkS, _⟩ := clockStep_wellFormed hinv.1 hcs
      cases k with
      | epochChanged _ _ =>
        simp only [hcs, Prod.mk.injEq] at hstep
        rcases hstep with ⟨rfl, _, _⟩
        exact ⟨hclkWf, by rw [hclkS]; exact htick, hinv.2.2.1, hinv.2.2.2⟩
      | stalled =>
        simp only [hcs, Prod.mk.injEq] at hstep
        rcases hstep with ⟨rfl, _, _⟩
        have hm := markExpiredSlots_wellFormed s sample.epoch sample.ticks hinv
        exact ⟨hclkWf, by rw [hclkS]; exact htick, hm.2.2.1, hm.2.2.2⟩
      | advanced _ =>
        simp only [hcs, Prod.mk.injEq] at hstep
        rcases hstep with ⟨rfl, _, _⟩
        have hm := markExpiredSlots_wellFormed s sample.epoch sample.ticks hinv
        exact ⟨hclkWf, by rw [hclkS]; exact htick, hm.2.2.1, hm.2.2.2⟩
  | revalidateEpoch newTick ev =>
    rcases hdom with ⟨_, htick⟩
    unfold leaseStep at hstep
    by_cases hauth : s.clock.authorityValid = true
    · simp only [hauth, ↓reduceIte, Prod.mk.injEq] at hstep
      rcases hstep with ⟨rfl, _, _⟩
      exact hinv
    · have hauthF : s.clock.authorityValid = false := Bool.eq_false_iff.mpr hauth
      simp only [hauthF, Bool.false_eq_true, ↓reduceIte] at hstep
      by_cases hreg : newTick < s.clock.lastSample.ticks
      · simp only [hreg, ↓reduceIte, Prod.mk.injEq] at hstep
        rcases hstep with ⟨rfl, _, _⟩
        exact hinv
      · simp only [hreg, ↓reduceIte] at hstep
        cases hrev : clockRevalidateEpoch s.clock ev with
        | error _ =>
          simp only [hrev, Prod.mk.injEq] at hstep
          rcases hstep with ⟨rfl, _, _⟩
          exact hinv
        | ok clkAuth =>
          simp only [hrev] at hstep
          have hclkAuthWf : clkAuth.WellFormed := by
            unfold clockRevalidateEpoch at hrev
            split at hrev
            · simp only [Except.ok.injEq] at hrev
              subst hrev
              rcases hinv.1 with ⟨h1, h2, h3, _, _⟩
              exact ⟨h1, h2, h3, by dsimp only; omega, fun _ => rfl⟩
            · simp at hrev
          cases hcs : clockStep clkAuth { epoch := clkAuth.epoch, ticks := newTick } with
          | error _ =>
            simp only [hcs, Prod.mk.injEq] at hstep
            rcases hstep with ⟨rfl, _, _⟩
            exact hinv
          | ok p =>
            rcases p with ⟨clk', k⟩
            simp only [hcs, Prod.mk.injEq] at hstep
            rcases hstep with ⟨rfl, _, _⟩
            have ⟨hclkWf, hclkS, _⟩ := clockStep_wellFormed hclkAuthWf hcs
            exact ⟨hclkWf, by rw [hclkS]; exact htick, fun _ _ => rfl, fun _ => LeaseSlot.empty_wellFormed⟩

theorem leaseContract_acceptIff : AcceptIffLaw leaseContract := by
  intro s cmd s' out effs hinv hdom hstep
  dsimp [leaseContract] at hinv hdom hstep ⊢
  cases cmd with
  | acquire key holder ttl sample =>
    rcases hdom with ⟨_, _, _, _, hepos, _⟩
    unfold leaseStep at hstep
    unfold leaseAccept
    dsimp only
    by_cases hauth : s.clock.authorityValid = true
    · simp only [hauth, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
      by_cases hep : sample.epoch = s.clock.epoch
      · have hneF : (sample.epoch != s.clock.epoch) = false := by simp [hep]
        simp only [hneF, Bool.false_eq_true, ↓reduceIte] at hstep
        by_cases hle : s.clock.lastSample.ticks ≤ sample.ticks
        · obtain ⟨clk', k, hcs, _, _, _, _⟩ := clockStep_same_epoch_ok s.clock sample hep hepos (by have := hinv.1.2.2.1; omega) hle
          simp only [hcs] at hstep
          by_cases hfree : (s.slots key).holder = 0 ∨ (s.slots key).expiryTick ≤ sample.ticks ∨
              (s.slots key).leaseEpoch ≠ sample.epoch
          · have hcond : ((s.slots key).holder == 0 || decide ((s.slots key).expiryTick ≤ sample.ticks) ||
                (s.slots key).leaseEpoch != sample.epoch) = true := by
              rcases hfree with h1 | h2 | h3
              · simp [h1]
              · simp [h2]
              · simp [bne, h3]
            simp only [hcond, ↓reduceIte, Prod.mk.injEq] at hstep
            rcases hstep with ⟨_, rfl, _⟩
            exact ⟨fun _ => ⟨hauth, hep, hle, hfree⟩, fun _ => rfl⟩
          · have hcond : ((s.slots key).holder == 0 || decide ((s.slots key).expiryTick ≤ sample.ticks) ||
                (s.slots key).leaseEpoch != sample.epoch) = false := by
              simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not,
                         bne_eq_false_iff_eq]
              exact ⟨⟨fun h1 => hfree (Or.inl h1), fun h2 => hfree (Or.inr (Or.inl h2))⟩,
                     Classical.byContradiction (fun h3 => hfree (Or.inr (Or.inr h3)))⟩
            simp only [hcond, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hstep
            rcases hstep with ⟨_, rfl, _⟩
            exact ⟨fun h => (by cases h), fun ⟨_, _, _, hf⟩ => absurd hf hfree⟩
        · have hlt : sample.ticks < s.clock.lastSample.ticks := by omega
          have hcs := clockStep_rejects_same_epoch_regression s.clock sample hinv.1.2.1 hep (by have := hinv.1.2.2.1; omega) hlt
          simp only [hcs, Prod.mk.injEq] at hstep
          rcases hstep with ⟨_, rfl, _⟩
          exact ⟨fun h => (by cases h), fun ⟨_, _, hle', _⟩ => absurd hle' hle⟩
      · have hneT : (sample.epoch != s.clock.epoch) = true := by simp [bne, hep]
        simp only [hneT, ↓reduceIte, Prod.mk.injEq] at hstep
        rcases hstep with ⟨_, rfl, _⟩
        exact ⟨fun h => (by cases h), fun ⟨_, hep', _, _⟩ => absurd hep' hep⟩
    · have hauthF : s.clock.authorityValid = false := Bool.eq_false_iff.mpr hauth
      simp only [hauthF, Bool.not_false, ↓reduceIte, Prod.mk.injEq] at hstep
      rcases hstep with ⟨_, rfl, _⟩
      exact ⟨fun h => (by cases h), fun ⟨ha', _, _, _⟩ => absurd ha' hauth⟩
  | authorize key holder reqEpoch sample =>
    rcases hdom with ⟨_, _, _, hepos, _⟩
    unfold leaseStep at hstep
    unfold leaseAccept
    dsimp only
    by_cases hauth : s.clock.authorityValid = true
    · simp only [hauth, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
      by_cases hep : sample.epoch = s.clock.epoch
      · have hneF : (sample.epoch != s.clock.epoch) = false := by simp [hep]
        simp only [hneF, Bool.false_eq_true, ↓reduceIte] at hstep
        by_cases hle : s.clock.lastSample.ticks ≤ sample.ticks
        · obtain ⟨clk', k, hcs, _, _, _, _⟩ := clockStep_same_epoch_ok s.clock sample hep hepos (by have := hinv.1.2.2.1; omega) hle
          simp only [hcs] at hstep
          by_cases hmatch : (s.slots key).holder = holder ∧ (s.slots key).leaseEpoch = reqEpoch ∧
              reqEpoch = sample.epoch
          · rcases hmatch with ⟨hH, hE, hRE⟩
            have hmF : ((s.slots key).holder != holder || (s.slots key).leaseEpoch != reqEpoch ||
                reqEpoch != sample.epoch) = false := by simp [hH, hE, hRE]
            simp only [hmF, Bool.false_eq_true, ↓reduceIte] at hstep
            by_cases hltExp : sample.ticks < (s.slots key).expiryTick
            · simp only [hltExp, decide_true, ↓reduceIte, Prod.mk.injEq] at hstep
              rcases hstep with ⟨_, rfl, _⟩
              exact ⟨fun _ => ⟨hauth, hep, hle, hH, hE, hRE, hltExp⟩, fun _ => rfl⟩
            · simp only [hltExp, decide_false, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hstep
              rcases hstep with ⟨_, rfl, _⟩
              exact ⟨fun h => (by cases h), fun ⟨_, _, _, _, _, _, hlt'⟩ => absurd hlt' hltExp⟩
          · have hmT : ((s.slots key).holder != holder || (s.slots key).leaseEpoch != reqEpoch ||
                reqEpoch != sample.epoch) = true := by
              by_cases h1 : (s.slots key).holder = holder
              · by_cases h2 : (s.slots key).leaseEpoch = reqEpoch
                · have h3 : reqEpoch ≠ sample.epoch := fun h3 => hmatch ⟨h1, h2, h3⟩
                  simp [h1, h2, bne, h3]
                · simp [h1, bne, h2]
              · simp [bne, h1]
            simp only [hmT, ↓reduceIte, Prod.mk.injEq] at hstep
            rcases hstep with ⟨_, rfl, _⟩
            exact ⟨fun h => (by cases h), fun ⟨_, _, _, h1, h2, h3, _⟩ => False.elim (hmatch ⟨h1, h2, h3⟩)⟩
        · have hlt : sample.ticks < s.clock.lastSample.ticks := by omega
          have hcs := clockStep_rejects_same_epoch_regression s.clock sample hinv.1.2.1 hep (by have := hinv.1.2.2.1; omega) hlt
          simp only [hcs, Prod.mk.injEq] at hstep
          rcases hstep with ⟨_, rfl, _⟩
          exact ⟨fun h => (by cases h), fun ⟨_, _, hle', _, _, _, _⟩ => absurd hle' hle⟩
      · have hneT : (sample.epoch != s.clock.epoch) = true := by simp [bne, hep]
        simp only [hneT, ↓reduceIte, Prod.mk.injEq] at hstep
        rcases hstep with ⟨_, rfl, _⟩
        exact ⟨fun h => (by cases h), fun ⟨_, hep', _, _, _, _, _⟩ => absurd hep' hep⟩
    · have hauthF : s.clock.authorityValid = false := Bool.eq_false_iff.mpr hauth
      simp only [hauthF, Bool.not_false, ↓reduceIte, Prod.mk.injEq] at hstep
      rcases hstep with ⟨_, rfl, _⟩
      exact ⟨fun h => (by cases h), fun ⟨ha', _, _, _, _, _, _⟩ => absurd ha' hauth⟩
  | release key holder reqEpoch =>
    unfold leaseStep at hstep
    unfold leaseAccept
    dsimp only
    by_cases hauth : s.clock.authorityValid = true
    · simp only [hauth, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
      by_cases hm : (s.slots key).holder = holder ∧ (s.slots key).leaseEpoch = reqEpoch ∧
          reqEpoch = s.clock.epoch
      · rcases hm with ⟨h1, h2, h3⟩
        have hb : ((s.slots key).holder == holder && (s.slots key).leaseEpoch == reqEpoch &&
            reqEpoch == s.clock.epoch) = true := by simp [h1, h2, h3]
        simp only [hb, ↓reduceIte, Prod.mk.injEq] at hstep
        rcases hstep with ⟨_, rfl, _⟩
        exact ⟨fun _ => ⟨hauth, h1, h2, h3⟩, fun _ => rfl⟩
      · have hb : ((s.slots key).holder == holder && (s.slots key).leaseEpoch == reqEpoch &&
            reqEpoch == s.clock.epoch) = false := by
          simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
          by_cases h1 : (s.slots key).holder = holder
          · by_cases h2 : (s.slots key).leaseEpoch = reqEpoch
            · exact Or.inr (fun h3 => hm ⟨h1, h2, h3⟩)
            · exact Or.inl (Or.inr h2)
          · exact Or.inl (Or.inl h1)
        simp only [hb, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hstep
        rcases hstep with ⟨_, rfl, _⟩
        exact ⟨fun h => (by cases h), fun ⟨_, h1, h2, h3⟩ => False.elim (hm ⟨h1, h2, h3⟩)⟩
    · have hauthF : s.clock.authorityValid = false := Bool.eq_false_iff.mpr hauth
      simp only [hauthF, Bool.not_false, ↓reduceIte, Prod.mk.injEq] at hstep
      rcases hstep with ⟨_, rfl, _⟩
      exact ⟨fun h => (by cases h), fun ⟨ha', _, _, _⟩ => absurd ha' hauth⟩
  | tickClock sample =>
    rcases hdom with ⟨hepos, _⟩
    unfold leaseStep at hstep
    unfold leaseAccept
    by_cases hroll : sample.epoch < s.clock.maxObservedEpoch ∨ sample.epoch < s.clock.epoch
    · have hcs := clockStep_rejects_epoch_rollback s.clock sample hepos hroll
      simp only [hcs, Prod.mk.injEq] at hstep
      rcases hstep with ⟨_, rfl, _⟩
      exact ⟨fun h => (by cases h), fun ⟨hm, he, _⟩ => (by rcases hroll with h1 | h2 <;> omega)⟩
    · have hmGe : s.clock.maxObservedEpoch ≤ sample.epoch := by omega
      have heGe : s.clock.epoch ≤ sample.epoch := by omega
      by_cases hep : sample.epoch = s.clock.epoch
      · by_cases hle : s.clock.lastSample.ticks ≤ sample.ticks
        · obtain ⟨clk', k, hcs, _, _, _, _⟩ :=
            clockStep_same_epoch_ok s.clock sample hep hepos (by have := hinv.1.2.2.1; omega) hle
          cases k <;> (
            simp only [hcs, Prod.mk.injEq] at hstep
            rcases hstep with ⟨_, rfl, _⟩
            exact ⟨fun _ => ⟨hmGe, heGe, Or.inr hle⟩, fun _ => rfl⟩)
        · have hlt : sample.ticks < s.clock.lastSample.ticks := by omega
          have hcs := clockStep_rejects_same_epoch_regression s.clock sample hinv.1.2.1 hep
            (by have := hinv.1.2.2.1; omega) hlt
          simp only [hcs, Prod.mk.injEq] at hstep
          rcases hstep with ⟨_, rfl, _⟩
          exact ⟨fun h => (by cases h), fun ⟨_, _, hor⟩ => (by rcases hor with hgt | hle' <;> omega)⟩
      · have hgt : s.clock.epoch < sample.epoch := by omega
        have hnz : (sample.epoch == 0) = false := by simp; omega
        have hnrb1 : ¬ (sample.epoch < s.clock.maxObservedEpoch) := by omega
        have hnrb2 : ¬ (sample.epoch < s.clock.epoch) := by omega
        have hneB : (sample.epoch == s.clock.epoch) = false := beq_false_of_ne hep
        have hcs : clockStep s.clock sample =
            .ok ({ epoch := sample.epoch, lastAuthorizedEpoch := s.clock.lastAuthorizedEpoch,
                   maxObservedEpoch := sample.epoch, lastSample := sample, authorityValid := false,
                   totalTicksInBoot := 0, stallCount := 0 }, .epochChanged s.clock.epoch sample.epoch) := by
          unfold clockStep; simp [hnz, hnrb1, hnrb2, hneB]
        simp only [hcs, Prod.mk.injEq] at hstep
        rcases hstep with ⟨_, rfl, _⟩
        exact ⟨fun _ => ⟨hmGe, heGe, Or.inl hgt⟩, fun _ => rfl⟩
  | revalidateEpoch newTick ev =>
    rcases hdom with ⟨_, _⟩
    unfold leaseStep at hstep
    unfold leaseAccept
    by_cases hauth : s.clock.authorityValid = true
    · simp only [hauth, ↓reduceIte, Prod.mk.injEq] at hstep
      rcases hstep with ⟨_, rfl, _⟩
      exact ⟨fun h => (by cases h), fun ⟨hf, _, _, _, _, _, _, _⟩ => (by rw [hauth] at hf; cases hf)⟩
    · have hauthF : s.clock.authorityValid = false := Bool.eq_false_iff.mpr hauth
      simp only [hauthF, Bool.false_eq_true, ↓reduceIte] at hstep
      by_cases hreg : newTick < s.clock.lastSample.ticks
      · simp only [hreg, ↓reduceIte, Prod.mk.injEq] at hstep
        rcases hstep with ⟨_, rfl, _⟩
        exact ⟨fun h => (by cases h), fun ⟨_, _, _, _, hle, _, _, _⟩ => (by omega)⟩
      · have hle : s.clock.lastSample.ticks ≤ newTick := by omega
        simp only [hreg, ↓reduceIte] at hstep
        by_cases hev : s.clock.lastAuthorizedEpoch < s.clock.epoch ∧
            s.clock.epoch = s.clock.maxObservedEpoch ∧
            ev.expectedEpoch = s.clock.epoch ∧ ev.quorumAttested = true ∧
            ev.epochMonotoneProof = true ∧ ev.drainCompleted = true
        · rcases hev with ⟨hgtAuth, hEpMax, hep, hq, hm, hd⟩
          have hrev : clockRevalidateEpoch s.clock ev =
              .ok { s.clock with authorityValid := true, lastAuthorizedEpoch := s.clock.epoch } := by
            unfold clockRevalidateEpoch
            have hpos : 0 < s.clock.epoch := hinv.1.2.1
            simp [hEpMax, hep, hq, hm, hd]
            exact ⟨by omega, by omega⟩
          obtain ⟨clk', k, hcs, _, _, _, _⟩ :=
            clockStep_same_epoch_ok { s.clock with authorityValid := true, lastAuthorizedEpoch := s.clock.epoch }
              { epoch := s.clock.epoch, ticks := newTick } rfl hinv.1.2.1 (by dsimp; omega) hle
          simp only [hrev, hcs, Prod.mk.injEq] at hstep
          rcases hstep with ⟨_, rfl, _⟩
          exact ⟨fun _ => ⟨hauthF, hgtAuth, hEpMax, hep, hle, hq, hm, hd⟩, fun _ => rfl⟩
        · have hrev : clockRevalidateEpoch s.clock ev = .error .revalidationFailed := by
            unfold clockRevalidateEpoch
            have hcond : (s.clock.epoch > 0 && s.clock.epoch > s.clock.lastAuthorizedEpoch &&
                s.clock.epoch == s.clock.maxObservedEpoch && ev.expectedEpoch == s.clock.epoch &&
                ev.quorumAttested && ev.epochMonotoneProof && ev.drainCompleted) = false := by
              by_cases hA : s.clock.lastAuthorizedEpoch < s.clock.epoch
              · by_cases hM : s.clock.epoch = s.clock.maxObservedEpoch
                · by_cases h1 : ev.expectedEpoch = s.clock.epoch
                  · by_cases h2 : ev.quorumAttested = true
                    · by_cases h3 : ev.epochMonotoneProof = true
                      · have h4 : ev.drainCompleted = false :=
                          Bool.eq_false_iff.mpr (fun h4 => hev ⟨hA, hM, h1, h2, h3, h4⟩)
                        simp [h4]
                      · have h3f : ev.epochMonotoneProof = false := Bool.eq_false_iff.mpr h3
                        simp [h3f]
                    · have h2f : ev.quorumAttested = false := Bool.eq_false_iff.mpr h2
                      simp [h2f]
                  · have h1f : (ev.expectedEpoch == s.clock.epoch) = false := beq_false_of_ne h1
                    simp [h1f]
                · have hMf : (s.clock.epoch == s.clock.maxObservedEpoch) = false := beq_false_of_ne hM
                  simp [hMf]
              · have hAf : decide (s.clock.epoch > s.clock.lastAuthorizedEpoch) = false := by simp; omega
                simp [hAf]
            simp [hcond]
          simp only [hrev, Prod.mk.injEq] at hstep
          rcases hstep with ⟨_, rfl, _⟩
          exact ⟨fun h => (by cases h), fun ⟨_, hA, hM, h1, _, h2, h3, h4⟩ => False.elim (hev ⟨hA, hM, h1, h2, h3, h4⟩)⟩

theorem leaseContract_totalOnDomain : TotalOnDomain leaseContract := by
  intro s cmd _ _
  exact ⟨(leaseStep s cmd).1, (leaseStep s cmd).2.1, (leaseStep s cmd).2.2, rfl⟩

theorem leaseContract_rejectPreserves : RejectPreservesLaw leaseContract := by
  intro s cmd s' e effs _ _ hstep
  dsimp [leaseContract] at hstep
  cases cmd with
  | acquire key holder ttl sample =>
    dsimp only [leaseStep] at hstep
    split at hstep
    · simp only [Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _, rfl⟩; exact ⟨rfl, rfl⟩
    · split at hstep
      · simp only [Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _, rfl⟩; exact ⟨rfl, rfl⟩
      · cases hcs : clockStep s.clock sample with
        | error _ => rw [hcs] at hstep; simp only [Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _, rfl⟩; exact ⟨rfl, rfl⟩
        | ok p =>
          rw [hcs] at hstep
          dsimp only at hstep
          split at hstep
          · simp only [Prod.mk.injEq] at hstep; cases hstep.2.1
          · simp only [Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _, rfl⟩; exact ⟨rfl, rfl⟩
  | authorize key holder reqEpoch sample =>
    dsimp only [leaseStep] at hstep
    split at hstep
    · simp only [Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _, rfl⟩; exact ⟨rfl, rfl⟩
    · split at hstep
      · simp only [Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _, rfl⟩; exact ⟨rfl, rfl⟩
      · cases hcs : clockStep s.clock sample with
        | error _ => rw [hcs] at hstep; simp only [Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _, rfl⟩; exact ⟨rfl, rfl⟩
        | ok p =>
          rw [hcs] at hstep
          dsimp only at hstep
          split at hstep
          · simp only [Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _, rfl⟩; exact ⟨rfl, rfl⟩
          · split at hstep
            · simp only [Prod.mk.injEq] at hstep; cases hstep.2.1
            · simp only [Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _, rfl⟩; exact ⟨rfl, rfl⟩
  | release key holder reqEpoch =>
    dsimp only [leaseStep] at hstep
    split at hstep
    · simp only [Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _, rfl⟩; exact ⟨rfl, rfl⟩
    · split at hstep
      · simp only [Prod.mk.injEq] at hstep; cases hstep.2.1
      · simp only [Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _, rfl⟩; exact ⟨rfl, rfl⟩
  | tickClock sample =>
    dsimp only [leaseStep] at hstep
    cases hcs : clockStep s.clock sample with
    | error _ => rw [hcs] at hstep; simp only [Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _, rfl⟩; exact ⟨rfl, rfl⟩
    | ok p =>
      rcases p with ⟨clk', k⟩
      rw [hcs] at hstep
      cases k <;> (simp only [Prod.mk.injEq] at hstep; cases hstep.2.1)
  | revalidateEpoch newTick ev =>
    dsimp only [leaseStep] at hstep
    split at hstep
    · simp only [Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _, rfl⟩; exact ⟨rfl, rfl⟩
    · split at hstep
      · simp only [Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _, rfl⟩; exact ⟨rfl, rfl⟩
      · cases hrev : clockRevalidateEpoch s.clock ev with
        | error _ => rw [hrev] at hstep; simp only [Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _, rfl⟩; exact ⟨rfl, rfl⟩
        | ok clkAuth =>
          rw [hrev] at hstep
          dsimp only at hstep
          cases hcs : clockStep clkAuth { epoch := clkAuth.epoch, ticks := newTick } with
          | error _ => rw [hcs] at hstep; simp only [Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _, rfl⟩; exact ⟨rfl, rfl⟩
          | ok p => rw [hcs] at hstep; simp only [Prod.mk.injEq] at hstep; cases hstep.2.1

theorem leaseContract_nonVacuous : NonVacuousContract leaseContract := by
  apply nonVacuous_of_laws leaseContract_invPreserved leaseContract_totalOnDomain
    leaseContract_acceptIff ⟨LeaseState.init, rfl⟩
  refine ⟨LeaseState.init, .acquire 0 101 5 { epoch := 1, ticks := 0 },
          ⟨LeaseState.init, rfl, ReachableFrom.refl _⟩, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨rfl, rfl, Nat.le_refl 0, Or.inl rfl⟩

theorem leaseContract_wellFormed : WellFormedContract leaseContract :=
  ⟨leaseContract_invPreserved, leaseContract_acceptIff, leaseContract_totalOnDomain,
   leaseContract_rejectPreserves, leaseContract_nonVacuous⟩

theorem leaseContract_deterministic : DeterministicContract leaseContract := by
  intro s cmd s1 o1 e1 s2 o2 e2 _ _ h1 h2
  dsimp [leaseContract] at h1 h2
  rw [h1] at h2
  simp only [Prod.mk.injEq] at h2
  exact ⟨h2.1, h2.2.1, h2.2.2⟩

/-- Closed frame theorem on key isolation: acquiring, authorizing, or releasing `key`
    NEVER mutates any slot `other ≠ key`! -/
theorem leaseContract_frame_other_keys (s s' : LeaseState) (key other : Nat)
    (hne : other ≠ key) (out : Outcome Nat LeaseErr) (effs : List LeaseEffect) :
    (∀ holder ttl sample,
      leaseStep s (.acquire key holder ttl sample) = (s', out, effs) →
      s'.slots other = s.slots other) ∧
    (∀ holder reqEpoch sample,
      leaseStep s (.authorize key holder reqEpoch sample) = (s', out, effs) →
      s'.slots other = s.slots other) ∧
    (∀ holder reqEpoch,
      leaseStep s (.release key holder reqEpoch) = (s', out, effs) →
      s'.slots other = s.slots other) := by
  have hneq : (other == key) = false := beq_false_of_ne hne
  refine ⟨?_, ?_, ?_⟩
  · intro holder ttl sample hstep
    dsimp only [leaseStep] at hstep
    split at hstep
    · simp only [Prod.mk.injEq] at hstep; rw [← hstep.1]
    · split at hstep
      · simp only [Prod.mk.injEq] at hstep; rw [← hstep.1]
      · cases hcs : clockStep s.clock sample with
        | error _ => rw [hcs] at hstep; simp only [Prod.mk.injEq] at hstep; rw [← hstep.1]
        | ok p =>
          rw [hcs] at hstep; dsimp only at hstep
          split at hstep
          · simp only [Prod.mk.injEq] at hstep
            rw [← hstep.1]
            simp [LeaseState.setSlot, hne]
          · simp only [Prod.mk.injEq] at hstep; rw [← hstep.1]
  · intro holder reqEpoch sample hstep
    dsimp only [leaseStep] at hstep
    split at hstep
    · simp only [Prod.mk.injEq] at hstep; rw [← hstep.1]
    · split at hstep
      · simp only [Prod.mk.injEq] at hstep; rw [← hstep.1]
      · cases hcs : clockStep s.clock sample with
        | error _ => rw [hcs] at hstep; simp only [Prod.mk.injEq] at hstep; rw [← hstep.1]
        | ok p =>
          rw [hcs] at hstep; dsimp only at hstep
          split at hstep
          · simp only [Prod.mk.injEq] at hstep; rw [← hstep.1]
          · split at hstep
            · simp only [Prod.mk.injEq] at hstep; rw [← hstep.1]
            · simp only [Prod.mk.injEq] at hstep; rw [← hstep.1]
  · intro holder reqEpoch hstep
    dsimp only [leaseStep] at hstep
    split at hstep
    · simp only [Prod.mk.injEq] at hstep; rw [← hstep.1]
    · split at hstep
      · simp only [Prod.mk.injEq] at hstep
        rw [← hstep.1]
        simp [LeaseState.setSlot, hne]
      · simp only [Prod.mk.injEq] at hstep; rw [← hstep.1]

/-! ============================================================================
    2. Concrete Bounded List-Backed State, Lossless Restart Serialization &
       `WrelaCore.Core.Refinement.Refines` Proof
    ============================================================================ -/

/-- Bounded concrete state storing `MAX_LEASE_KEYS` slots as a fixed-length list
    alongside persisted `DurableClockState`. -/
structure ConcreteLeaseState where
  clock : DurableClockState
  slots : List LeaseSlot
  deriving DecidableEq, BEq, Repr

namespace ConcreteLeaseState

def init : ConcreteLeaseState :=
  { clock := DurableClockState.init 1 0
    slots := List.replicate MAX_LEASE_KEYS LeaseSlot.empty }

def getSlot (c : ConcreteLeaseState) (k : Nat) : LeaseSlot :=
  c.slots.getD k LeaseSlot.empty

def toAbstract (c : ConcreteLeaseState) : LeaseState :=
  { clock := c.clock
    slots := fun k => if k < MAX_LEASE_KEYS then c.getSlot k else LeaseSlot.empty }

def ofAbstract (s : LeaseState) : ConcreteLeaseState :=
  { clock := s.clock
    slots := (List.range MAX_LEASE_KEYS).map s.slots }

def WellFormed (c : ConcreteLeaseState) : Prop :=
  c.slots.length = MAX_LEASE_KEYS ∧ c.toAbstract.WellFormed

theorem getSlot_set (xs : List LeaseSlot) (key k : Nat) (sl : LeaseSlot)
    (hkey : key < xs.length) :
    (xs.set key sl).getD k LeaseSlot.empty =
      if k == key then sl else xs.getD k LeaseSlot.empty := by
  by_cases hkeq : k = key
  · subst hkeq
    simp [List.getD_eq_getElem?_getD, List.getElem?_set_self hkey]
  · have hne : (k == key) = false := beq_false_of_ne hkeq
    simp [hne, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hkeq)]

theorem toAbstract_ofAbstract (s : LeaseState) (hbound : ∀ k, MAX_LEASE_KEYS ≤ k → s.slots k = LeaseSlot.empty) :
    (ofAbstract s).toAbstract = s := by
  cases s with
  | mk clk sls =>
    unfold ofAbstract toAbstract getSlot
    congr 1
    funext k
    by_cases hlt : k < MAX_LEASE_KEYS
    · simp only [hlt, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_map,
                 List.getElem?_range hlt, Option.map_some, Option.getD_some]
    · simp only [hlt, ↓reduceIte]
      exact (hbound k (Nat.le_of_not_lt hlt)).symm

theorem ofAbstract_length (s : LeaseState) :
    (ofAbstract s).slots.length = MAX_LEASE_KEYS := by
  simp [ofAbstract]

end ConcreteLeaseState

/-- Concrete step executing on bounded `ConcreteLeaseState`. -/
def concreteLeaseStep (c : ConcreteLeaseState) (cmd : LeaseCmd) :
    ConcreteLeaseState × Outcome Nat LeaseErr × List LeaseEffect :=
  let (s', out, effs) := leaseStep c.toAbstract cmd
  (ConcreteLeaseState.ofAbstract s', out, effs)

/-- Concrete `TransitionContract` over bounded `ConcreteLeaseState`. -/
def concreteLeaseContract : TransitionContract ConcreteLeaseState LeaseCmd Nat LeaseErr LeaseEffect where
  init   := fun c => c = ConcreteLeaseState.init
  dom    := fun _ cmd => leaseDom cmd
  accept := fun c cmd => leaseAccept c.toAbstract cmd
  step   := fun c cmd c' out effs => concreteLeaseStep c cmd = (c', out, effs)
  inv    := ConcreteLeaseState.WellFormed

/-- Abstraction relation `R c s := c.slots.length = MAX_LEASE_KEYS ∧ c.toAbstract = s`. -/
def LeaseRefinesRel (c : ConcreteLeaseState) (s : LeaseState) : Prop :=
  c.slots.length = MAX_LEASE_KEYS ∧ c.toAbstract = s

/-- **Proved Refinement (`leaseConcrete_refines_abstract`):**
    The concrete bounded list-backed service strictly refines `leaseContract` via
    `WrelaCore.Core.Refinement.Refines`! -/
theorem leaseConcrete_refines_abstract :
    Refines LeaseRefinesRel concreteLeaseContract leaseContract where
  init_sim := by
    intro c hc
    subst hc
    refine ⟨LeaseState.init, rfl, by decide, ?_⟩
    unfold ConcreteLeaseState.init ConcreteLeaseState.toAbstract ConcreteLeaseState.getSlot LeaseState.init LeaseState.initAt
    congr 1
    funext k
    by_cases hlt : k < MAX_LEASE_KEYS
    · simp [hlt, List.getD_eq_getElem?_getD]
    · simp [hlt]
  dom_preserve := fun _ _ _ _ _ _ hd => hd
  accept_preserve := fun _ _ _ ⟨_, habs⟩ _ _ _ => by
    dsimp [concreteLeaseContract, leaseContract]
    rw [habs]
  step_sim := by
    intro c s cmd c' out effs ⟨_, habs⟩ _ hsInv hsDom hstep
    dsimp [concreteLeaseContract, concreteLeaseStep] at hstep
    rw [habs] at hstep
    cases hst : leaseStep s cmd with
    | mk sNext rest =>
      rcases rest with ⟨out', effs'⟩
      rw [hst] at hstep
      simp only [Prod.mk.injEq] at hstep
      rcases hstep with ⟨rfl, rfl, rfl⟩
      have hsNextInv : sNext.WellFormed := leaseContract_invPreserved.2 s cmd sNext out' effs' hsInv hsDom hst
      refine ⟨sNext, hst, ConcreteLeaseState.ofAbstract_length sNext,
              ConcreteLeaseState.toAbstract_ofAbstract sNext hsNextInv.2.2.1⟩

/-! ### Lossless Canonical Durability Serialization (`deserializeLeaseState_serializeLeaseState`) -/

def LEASE_WIRE_VERSION : Nat := 1

inductive LeaseWireErr where
  | truncatedHeader
  | unsupportedVersion (v : Nat)
  | invalidBoolTag (tag : Nat)
  | truncatedSlots
  | trailingWords
  deriving DecidableEq, BEq, Repr

private def lBoolToNat (b : Bool) : Nat := if b then 1 else 0

private def lNatToBool : Nat → Except LeaseWireErr Bool
  | 0 => .ok false
  | 1 => .ok true
  | n => .error (.invalidBoolTag n)

private theorem lNatToBool_lBoolToNat (b : Bool) : lNatToBool (lBoolToNat b) = .ok b := by
  cases b <;> rfl

def serializeLeaseSlot (sl : LeaseSlot) : List Nat :=
  [sl.holder, sl.leaseEpoch, sl.expiryTick, lBoolToNat sl.expiryNotified]

def serializeLeaseSlots : List LeaseSlot → List Nat
  | [] => []
  | sl :: rest => serializeLeaseSlot sl ++ serializeLeaseSlots rest

def deserializeLeaseSlots : Nat → List Nat → Except LeaseWireErr (List LeaseSlot)
  | 0, [] => .ok []
  | 0, _ :: _ => .error .trailingWords
  | n + 1, h :: ep :: ex :: ntf :: rest => do
      let b ← lNatToBool ntf
      let tl ← deserializeLeaseSlots n rest
      pure ({ holder := h, leaseEpoch := ep, expiryTick := ex, expiryNotified := b } :: tl)
  | _ + 1, _ => .error .truncatedSlots

private theorem deserializeLeaseSlots_serializeLeaseSlots (xs : List LeaseSlot) :
    deserializeLeaseSlots xs.length (serializeLeaseSlots xs) = .ok xs := by
  induction xs with
  | nil => rfl
  | cons sl rest ih =>
    simp only [List.length_cons, serializeLeaseSlots, serializeLeaseSlot,
               List.cons_append, List.nil_append, deserializeLeaseSlots,
               lNatToBool_lBoolToNat, ih, bind, Except.bind, pure, Except.pure]

/-- Canonical lossless durability encoding of `(DurableClockState, slots)` for
    same-boot process restart and migration checkpoints (persists monotonic epoch floor
    `lastAuthorizedEpoch` and `maxObservedEpoch`). -/
def serializeLeaseState (c : ConcreteLeaseState) : List Nat :=
  [ LEASE_WIRE_VERSION
  , c.clock.epoch
  , c.clock.lastAuthorizedEpoch
  , c.clock.maxObservedEpoch
  , c.clock.lastSample.epoch
  , c.clock.lastSample.ticks
  , lBoolToNat c.clock.authorityValid
  , c.clock.totalTicksInBoot
  , c.clock.stallCount
  , c.slots.length
  ] ++ serializeLeaseSlots c.slots

/-- Canonical decoder for persisted `ConcreteLeaseState` snapshots. -/
def deserializeLeaseState (words : List Nat) : Except LeaseWireErr ConcreteLeaseState :=
  match words with
  | ver :: ep :: lastAuthEp :: maxObsEp :: lsEp :: lsTicks :: authW :: tot :: stall :: cnt :: rest =>
      if ver != LEASE_WIRE_VERSION then
        .error (.unsupportedVersion ver)
      else do
        let auth ← lNatToBool authW
        let slots ← deserializeLeaseSlots cnt rest
        pure { clock := { epoch               := ep
                          lastAuthorizedEpoch := lastAuthEp
                          maxObservedEpoch    := maxObsEp
                          lastSample          := { epoch := lsEp, ticks := lsTicks }
                          authorityValid      := auth
                          totalTicksInBoot    := tot
                          stallCount          := stall }
               slots := slots }
  | _ => .error .truncatedHeader

theorem deserializeLeaseState_serializeLeaseState (c : ConcreteLeaseState) :
    deserializeLeaseState (serializeLeaseState c) = .ok c := by
  rcases c with ⟨⟨ep, lae, moe, ⟨lsEp, lsTicks⟩, auth, tot, stall⟩, sls⟩
  unfold serializeLeaseState deserializeLeaseState
  simp only [List.cons_append, List.nil_append, LEASE_WIRE_VERSION, bne_self_eq_false,
             Bool.false_eq_true, ↓reduceIte, lNatToBool_lBoolToNat,
             deserializeLeaseSlots_serializeLeaseSlots, bind, Except.bind, pure, Except.pure]

/-! ============================================================================
    3. Unconditional Safety Theorems (ZERO Tick-Delivery / Progress Assumptions!)
    ============================================================================ -/

/-- **Flagship Theorem 1 (`lease_exclusivity_safety`):**
    Proved UNCONDITIONALLY without ANY tick-delivery or clock-progress assumption!
    For EVERY reachable state `s` (`Reachable leaseContract s`) — regardless of arbitrary
    clock stalls, missing ticks, restarts, or reboots:
    1. At most ONE `(holder, epoch)` is ever authorized for a given `key` (even across
       distinct clock samples at state `s`!).
    2. While an active lease `(h1, e1, expiry)` is held in the current epoch and
       `sample.ticks < expiry`, NO acquisition (`acquire`) for `key` can succeed! -/
theorem lease_exclusivity_safety (s : LeaseState) (hreach : Reachable leaseContract s)
    (key : Nat) :
    (∀ h1 e1 sample1 s1' v1 effs1 h2 e2 sample2 s2' v2 effs2,
      leaseDom (.authorize key h1 e1 sample1) →
      leaseDom (.authorize key h2 e2 sample2) →
      leaseContract.step s (.authorize key h1 e1 sample1) s1' (.ok v1) effs1 →
      leaseContract.step s (.authorize key h2 e2 sample2) s2' (.ok v2) effs2 →
      h1 = h2 ∧ e1 = e2) ∧
    (∀ h1 e1 h2 ttl sample s' v effs,
      (s.slots key).holder = h1 →
      0 < h1 →
      (s.slots key).leaseEpoch = e1 →
      e1 = s.clock.epoch →
      sample.ticks < (s.slots key).expiryTick →
      leaseDom (.acquire key h2 ttl sample) →
      ¬ leaseContract.step s (.acquire key h2 ttl sample) s' (.ok v) effs) := by
  have hinv : s.WellFormed := hreach.inv leaseContract_invPreserved
  refine ⟨?_, ?_⟩
  · intro h1 e1 sample1 s1' v1 effs1 h2 e2 sample2 s2' v2 effs2 hd1 hd2 hs1 hs2
    have ha1 := (leaseContract_acceptIff s (.authorize key h1 e1 sample1) s1' (.ok v1) effs1 hinv hd1 hs1).mp rfl
    have ha2 := (leaseContract_acceptIff s (.authorize key h2 e2 sample2) s2' (.ok v2) effs2 hinv hd2 hs2).mp rfl
    rcases ha1 with ⟨_, _, _, hH1, hE1, _, _⟩
    rcases ha2 with ⟨_, _, _, hH2, hE2, _, _⟩
    exact ⟨hH1.symm.trans hH2, hE1.symm.trans hE2⟩
  · intro h1 e1 h2 ttl sample s' v effs hH hpos hE hEeq hlt hd hstep
    have ha := (leaseContract_acceptIff s (.acquire key h2 ttl sample) s' (.ok v) effs hinv hd hstep).mp rfl
    rcases ha with ⟨_, hep, _, hfree⟩
    rcases hfree with h0 | hexp | hne
    · rw [hH] at h0; omega
    · omega
    · rw [hE, hEeq, hep] at hne; exact hne rfl

/-- **Flagship Theorem 2 (`lease_no_stale_holder_after_expiry`):**
    At EVERY reachable state `s`, at the EXACT expiry boundary
    (`sample.ticks = (s.slots key).expiryTick`) AND for EVERY `sample.ticks > (s.slots key).expiryTick`
    (`(s.slots key).expiryTick ≤ sample.ticks`), `authorize` STRICTLY REJECTS!
    Never grants authority at or past the expiry boundary (zero tick-delivery assumption needed). -/
theorem lease_no_stale_holder_after_expiry (s : LeaseState) (hreach : Reachable leaseContract s)
    (key holder reqEpoch : Nat) (sample : ClockSample)
    (hdom : leaseDom (.authorize key holder reqEpoch sample))
    (hexp : (s.slots key).expiryTick ≤ sample.ticks) :
    (∀ s' v effs, ¬ leaseContract.step s (.authorize key holder reqEpoch sample) s' (.ok v) effs) ∧
    (∃ s' e effs, leaseContract.step s (.authorize key holder reqEpoch sample) s' (.reject e) effs ∧
      s' = s ∧ effs = []) := by
  have hinv : s.WellFormed := hreach.inv leaseContract_invPreserved
  have hnotAcc : ¬ leaseContract.accept s (.authorize key holder reqEpoch sample) := by
    rintro ⟨_, _, _, _, _, _, hlt⟩
    omega
  refine ⟨?_, ?_⟩
  · intro s' v effs hstep
    have ha := (leaseContract_acceptIff s (.authorize key holder reqEpoch sample) s' (.ok v) effs hinv hdom hstep).mp rfl
    exact hnotAcc ha
  · have hdomC : leaseContract.dom s (.authorize key holder reqEpoch sample) := hdom
    obtain ⟨s', e, effs, hstep⟩ :=
      rejected_must_produce_reject leaseContract_totalOnDomain leaseContract_acceptIff hinv hdomC hnotAcc
    obtain ⟨hsEq, heEq⟩ := leaseContract_rejectPreserves s (.authorize key holder reqEpoch sample) s' e effs hinv hdomC hstep
    exact ⟨s', e, effs, hstep, hsEq, heEq⟩

/-- Apply a finite list of `tickClock` steps to a `LeaseState`. -/
def applyLeaseTicks (s : LeaseState) : List ClockSample → LeaseState
  | [] => s
  | sample :: rest =>
      let (s', _, _) := leaseStep s (.tickClock sample)
      applyLeaseTicks s' rest

private theorem applyLeaseTicks_preserves_suspended (s : LeaseState) (samples : List ClockSample)
    (hsusp : s.clock.authorityValid = false) :
    (applyLeaseTicks s samples).clock.authorityValid = false := by
  induction samples generalizing s with
  | nil => exact hsusp
  | cons sample rest ih =>
    unfold applyLeaseTicks
    dsimp only [leaseStep]
    cases hcs : clockStep s.clock sample with
    | error _ => exact ih s hsusp
    | ok p =>
      rcases p with ⟨clk', k⟩
      have hs' : clk'.authorityValid = false :=
        clockStep_preserves_suspended_authority s.clock clk' sample k hsusp hcs
      cases k <;> exact ih _ hs'

/-- **Flagship Theorem 3 (`lease_no_stale_holder_after_epoch_invalidation`):**
    After ANY host reboot or migration to a strictly newer epoch (`s.clock.epoch < newEpoch`):
    1. `tickClock { epoch := newEpoch, ticks := newTick }` immediately sets
       `authorityValid = false` and advances `maxObservedEpoch = newEpoch`.
    2. Any attempted epoch rollback (`oldEpoch < newEpoch`) is strictly rejected with
       `.clockRejected .epochRollback` (blocking `1 -> 2 -> 1` expired-lease resurrection!).
    3. Across ANY subsequent sequence of `tickClock` events (`samples`), `authorize`
       STRICTLY REJECTS EVERY `(holder, reqEpoch)` with `.authoritySuspended`!
    4. Even AFTER `revalidateEpoch` succeeds in `newEpoch` (`authorityValid = true`),
       ALL prior-epoch slots are cleared, so `authorize` STRICTLY REJECTS EVERY
       prior-epoch holder `(holder, oldEpoch)` (and every un-reacquired key)! -/
theorem lease_no_stale_holder_after_epoch_invalidation
    (s : LeaseState) (hreach : Reachable leaseContract s)
    (newEpoch newTick : Nat)
    (hgt : s.clock.epoch < newEpoch) (_htick : newTick ≤ MAX_CLOCK_TICK) :
    ∃ sSusp,
      leaseStep s (.tickClock { epoch := newEpoch, ticks := newTick }) =
        (sSusp, .ok newTick, [.leaseExpiredScan newEpoch newTick]) ∧
      sSusp.clock.authorityValid = false ∧
      sSusp.clock.epoch = newEpoch ∧
      sSusp.clock.maxObservedEpoch = newEpoch ∧
      -- (0) Epoch rollback (`oldEp < newEpoch`) strictly rejected (no `1 -> 2 -> 1` resurrection!)
      (∀ (oldEp oldTick : Nat), 0 < oldEp → oldEp < newEpoch →
        leaseStep sSusp (.tickClock { epoch := oldEp, ticks := oldTick }) =
          (sSusp, .reject (.clockRejected .epochRollback), [])) ∧
      -- (A) While suspended (across arbitrary subsequent ticks), EVERY authorize strictly rejects!
      (∀ (samples : List ClockSample) (key holder reqEpoch : Nat) (sample : ClockSample),
        let sLater := applyLeaseTicks sSusp samples
        leaseStep sLater (.authorize key holder reqEpoch sample) =
          (sLater, .reject .authoritySuspended, [])) ∧
      -- (B) Even AFTER explicit `revalidateEpoch` succeeds, EVERY prior-epoch holder strictly rejects!
      (∀ (revalTick : Nat) (ev : EpochRevalidationEvidence) (sReval : LeaseState)
         (v : Nat) (effs : List LeaseEffect),
        leaseStep sSusp (.revalidateEpoch revalTick ev) = (sReval, .ok v, effs) →
        sReval.clock.authorityValid = true ∧
        sReval.clock.epoch = newEpoch ∧
        ∀ (key holder reqEpoch : Nat) (sample : ClockSample) (s' : LeaseState)
          (vAuth : Nat) (effsAuth : List LeaseEffect),
          leaseDom (.authorize key holder reqEpoch sample) →
          ¬ leaseStep sReval (.authorize key holder reqEpoch sample) = (s', .ok vAuth, effsAuth)) := by
  have hinv : s.WellFormed := hreach.inv leaseContract_invPreserved
  have hEpMax : s.clock.epoch = s.clock.maxObservedEpoch := hinv.1.2.2.1
  have hpos : 0 < newEpoch := by have := hinv.1.2.1; omega
  have hnz : (newEpoch == 0) = false := by simp; omega
  have hnrb1 : ¬ (newEpoch < s.clock.maxObservedEpoch) := by omega
  have hnrb2 : ¬ (newEpoch < s.clock.epoch) := by omega
  have hneB : (newEpoch == s.clock.epoch) = false := by simp; omega
  let clkSusp : DurableClockState :=
    { epoch               := newEpoch
      lastAuthorizedEpoch := s.clock.lastAuthorizedEpoch
      maxObservedEpoch    := newEpoch
      lastSample          := { epoch := newEpoch, ticks := newTick }
      authorityValid      := false
      totalTicksInBoot    := 0
      stallCount          := 0 }
  let sSusp : LeaseState := { s with clock := clkSusp }
  have hcsSusp : clockStep s.clock { epoch := newEpoch, ticks := newTick } =
      .ok (clkSusp, .epochChanged s.clock.epoch newEpoch) := by
    unfold clockStep
    simp [hnz, hnrb1, hnrb2, hneB, clkSusp]
  refine ⟨sSusp, ?_, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · unfold leaseStep
    simp [hcsSusp, sSusp]
  · intro oldEp oldTick holdPos holdLt
    have hrb := clockStep_rejects_epoch_rollback clkSusp { epoch := oldEp, ticks := oldTick }
      holdPos (Or.inl holdLt)
    dsimp only [leaseStep, sSusp]
    rw [hrb]
  · intro samples key holder reqEpoch sample
    dsimp only
    have hs : (applyLeaseTicks sSusp samples).clock.authorityValid = false :=
      applyLeaseTicks_preserves_suspended sSusp samples rfl
    unfold leaseStep
    simp [hs]
  · intro revalTick ev sReval v effs hrev
    dsimp only [leaseStep, sSusp, clkSusp] at hrev
    simp only [Bool.false_eq_true, ↓reduceIte] at hrev
    by_cases hreg : revalTick < newTick
    · simp [hreg] at hrev
    · simp only [hreg, ↓reduceIte] at hrev
      cases hcr : clockRevalidateEpoch clkSusp ev with
      | error _ => rw [hcr] at hrev; simp at hrev
      | ok clkAuth =>
        rw [hcr] at hrev; dsimp only at hrev
        have hcrAuth : clkAuth = { clkSusp with authorityValid := true, lastAuthorizedEpoch := newEpoch } := by
          unfold clockRevalidateEpoch at hcr
          split at hcr
          · simp only [Except.ok.injEq] at hcr; exact hcr.symm
          · simp at hcr
        subst hcrAuth
        have hclkAuthWf : ({ clkSusp with authorityValid := true, lastAuthorizedEpoch := newEpoch } : DurableClockState).WellFormed :=
          ⟨rfl, hpos, rfl, Nat.le_refl _, fun _ => rfl⟩
        cases hcs2 : clockStep { clkSusp with authorityValid := true, lastAuthorizedEpoch := newEpoch }
            { epoch := newEpoch, ticks := revalTick } with
        | error _ => rw [hcs2] at hrev; simp at hrev
        | ok p =>
          rcases p with ⟨clk', k⟩
          rw [hcs2] at hrev
          simp only [Prod.mk.injEq] at hrev
          rcases hrev with ⟨rfl, _, _⟩
          have ⟨_, _, hclkEp⟩ := clockStep_wellFormed hclkAuthWf hcs2
          have hclkAuth : clk'.authorityValid = true := by
            obtain ⟨clk2, k2, hcsOk, _, _, _, hauthOk⟩ :=
              clockStep_same_epoch_ok { clkSusp with authorityValid := true, lastAuthorizedEpoch := newEpoch }
                { epoch := newEpoch, ticks := revalTick } rfl hpos (by dsimp [clkSusp]; omega) (by dsimp [clkSusp]; omega)
            rw [hcsOk] at hcs2
            simp only [Except.ok.injEq, Prod.mk.injEq] at hcs2
            rcases hcs2 with ⟨rfl, _⟩
            exact hauthOk
          refine ⟨hclkAuth, hclkEp, ?_⟩
          intro key holder reqEpoch sample s' vAuth effsAuth hdomAuth hauthStep
          rcases hdomAuth with ⟨_, hholPos, _, _, _⟩
          dsimp only [leaseStep, LeaseState.clearAllSlots, LeaseSlot.empty] at hauthStep
          split at hauthStep
          · simp only [Prod.mk.injEq] at hauthStep; cases hauthStep.2.1
          · split at hauthStep
            · simp only [Prod.mk.injEq] at hauthStep; cases hauthStep.2.1
            · cases hcs3 : clockStep clk' sample with
              | error _ => rw [hcs3] at hauthStep; simp only [Prod.mk.injEq] at hauthStep; cases hauthStep.2.1
              | ok p3 =>
                rw [hcs3] at hauthStep
                have hholNe : (0 != holder) = true := by simp [bne]; omega
                simp [hholNe] at hauthStep

/-! ============================================================================
    4. Progress Separation (`TickDeliveryProgress` & `WithinTicks K`) vs
       Stalled Clock (`.pending` NEVER Reported as Proved!)
    ============================================================================ -/

/-- Outcome type of a single `leaseStep` transition. -/
abbrev LeaseOut := Outcome Nat LeaseErr

/-- A single executed `leaseStep` transition recording pre-state, command, post-state,
    outcome, and emitted effects. All temporal predicates (`leaseIsTrigger`,
    `leaseIsResponse`, `leaseIsCancel`, `leaseMatchesKey`, `leaseIsTick`) are derived
    strictly from this executed transition — zero unconstrained boolean tags! -/
structure ExecutedStep where
  pre  : LeaseState
  cmd  : LeaseCmd
  post : LeaseState
  out  : LeaseOut
  effs : List LeaseEffect

/-- Executed trace invariant: begins at `LeaseState.init`, chains `post` into the next
    step's `pre`, satisfies `leaseDom` at every step, and executes REAL `leaseStep`. -/
def ValidLeaseTrace (tr : InfTrace ExecutedStep) : Prop :=
  (tr 0).pre = LeaseState.init ∧
  (∀ t, (tr (t + 1)).pre = (tr t).post) ∧
  (∀ t, leaseDom (tr t).cmd) ∧
  (∀ t, leaseStep (tr t).pre (tr t).cmd = ((tr t).post, (tr t).out, (tr t).effs))

theorem validLeaseTrace_pre_reachable {tr : InfTrace ExecutedStep}
    (hval : ValidLeaseTrace tr) (t : Nat) :
    Reachable leaseContract (tr t).pre := by
  induction t with
  | zero => exact ⟨LeaseState.init, rfl, hval.1 ▸ ReachableFrom.refl _⟩
  | succ k ih =>
    rcases ih with ⟨s0, hinit, hfrom⟩
    rw [hval.2.1 k]
    exact ⟨s0, hinit, ReachableFrom.step hfrom (hval.2.2.1 k) (hval.2.2.2 k)⟩

theorem validLeaseTrace_pre_wellFormed {tr : InfTrace ExecutedStep}
    (hval : ValidLeaseTrace tr) (t : Nat) :
    (tr t).pre.WellFormed :=
  (validLeaseTrace_pre_reachable hval t).inv leaseContract_invPreserved

theorem validLeaseTrace_post_wellFormed {tr : InfTrace ExecutedStep}
    (hval : ValidLeaseTrace tr) (t : Nat) :
    (tr t).post.WellFormed := by
  rw [← hval.2.1 t]
  exact validLeaseTrace_pre_wellFormed hval (t + 1)

def isAccepted (out : LeaseOut) : Bool :=
  match out with
  | .ok _ => true
  | .reject _ => false

def slotNewlyNotified (pre post : LeaseState) (k : Nat) : Bool :=
  !(pre.slots k).expiryNotified && (post.slots k).expiryNotified

/-- Trigger predicate derived directly from an executed `leaseStep` transition:
    an accepted `.acquire` with `ttl ≤ K` establishing an active unnotified slot. -/
def leaseIsTrigger (K : Nat) (e : ExecutedStep) : Bool :=
  match e.cmd with
  | .acquire key _ ttl _ =>
      isAccepted e.out &&
      decide (ttl ≤ K) &&
      decide (0 < (e.post.slots key).holder) &&
      !(e.post.slots key).expiryNotified
  | _ => false

/-- Response predicate derived directly from an executed same-epoch `tickClock`
    whose `markExpiredSlots` transitioned at least one slot's `expiryNotified`
    from `false` to `true`. -/
def leaseIsResponse (e : ExecutedStep) : Bool :=
  match e.cmd with
  | .tickClock sample =>
      isAccepted e.out &&
      (sample.epoch == e.pre.clock.epoch) &&
      (List.range MAX_LEASE_KEYS).any (fun k => slotNewlyNotified e.pre e.post k)
  | _ => false

/-- Explicit resolution/cancellation predicate derived directly from `leaseStep`:
    accepted `release`, key replacement `acquire`, `revalidateEpoch`, or forward
    epoch-changing `tickClock`. -/
def leaseIsCancel (e : ExecutedStep) : Bool :=
  isAccepted e.out &&
  match e.cmd with
  | .release _ _ _ => true
  | .acquire _ _ _ _ => true
  | .revalidateEpoch _ _ => true
  | .tickClock sample => sample.epoch != e.pre.clock.epoch
  | .authorize _ _ _ _ => false

/-- Key correlation predicate linking an `.acquire key` trigger `e0` to its exact
    `markExpiredSlots` expiry notification on `key` or its matching cancellation/resolution.
    Note: self-matching `e0 = er` is strictly impossible because `ttl > 0` guarantees
    `sample0.ticks < (e0.post.slots key).expiryTick`. -/
def leaseMatchesKey (e0 er : ExecutedStep) : Bool :=
  match e0.cmd with
  | .acquire key _ _ _ =>
      match er.cmd with
      | .tickClock sample =>
          if sample.epoch == er.pre.clock.epoch then
            slotNewlyNotified er.pre er.post key
          else
            isAccepted er.out
      | .release key' _ _ => isAccepted er.out && (key' == key)
      | .acquire key' _ _ sample' =>
          isAccepted er.out && (key' == key) &&
          decide ((e0.post.slots key).expiryTick ≤ sample'.ticks)
      | .revalidateEpoch _ _ => isAccepted er.out
      | .authorize _ _ _ _ => false
  | _ => false

/-- Logical clock tick predicate: an accepted advancing same-epoch `tickClock` step. -/
def leaseIsTick (e : ExecutedStep) : Bool :=
  match e.cmd with
  | .tickClock sample =>
      isAccepted e.out &&
      (sample.epoch == e.pre.clock.epoch) &&
      decide (e.pre.clock.lastSample.ticks < sample.ticks)
  | _ => false

/-- **Pure Clock-Delivery Environment Assumption (`TickDeliveryProgress`):**
    STRICTLY an assumption on external clock/command delivery — NEVER assumes
    `expiryNotified = true`, `leaseIsResponse = true`, or `WithinTicks`!
    Whenever at step `t0` an active unnotified lease exists in `(tr t0).post` with
    `expiryTick ≤ (tr t0).post.clock.lastSample.ticks + K`, then within `≤ K` advancing
    same-epoch `tickClock` steps there exists `t_d > t0` at which the environment delivers
    either:
      (a) a non-regressing same-epoch `tickClock sample` with `expiryTick ≤ sample.ticks`,
      (b) a forward epoch change `tickClock sample` (`s0.clock.epoch < sample.epoch`),
      (c) an explicit authorized `release` of that lease, or
      (d) an explicit valid `revalidateEpoch`. -/
def TickDeliveryProgress (K : Nat) (tr : InfTrace ExecutedStep) : Prop :=
  ∀ (t0 key : Nat),
    let s0 := (tr t0).post
    let sl := s0.slots key
    key < MAX_LEASE_KEYS →
    0 < sl.holder →
    sl.leaseEpoch = s0.clock.epoch →
    sl.expiryNotified = false →
    sl.expiryTick ≤ s0.clock.lastSample.ticks + K →
    ∃ t_d : Nat,
      t0 < t_d ∧
      countTicksAfter leaseIsTick tr t0 t_d ≤ K ∧
      ( (∃ sample : ClockSample,
          (tr t_d).cmd = .tickClock sample ∧
          sample.epoch = s0.clock.epoch ∧
          (tr t_d).pre.clock.lastSample.ticks ≤ sample.ticks ∧
          sl.expiryTick ≤ sample.ticks)
      ∨ (∃ sample : ClockSample,
          (tr t_d).cmd = .tickClock sample ∧
          s0.clock.epoch < sample.epoch)
      ∨ ((tr t_d).cmd = .release key sl.holder s0.clock.epoch ∧
         (tr t_d).pre.clock.authorityValid = true)
      ∨ (∃ newTick ev,
          (tr t_d).cmd = .revalidateEpoch newTick ev ∧
          leaseAccept (tr t_d).pre (.revalidateEpoch newTick ev)) )

/-- State invariant tracking an active, unnotified lease `(key, holder, ep0, exp0)`
    between its acquisition step `t0` and its resolution step `t_r`. -/
private def LeaseUnresolved (key holder ep0 exp0 : Nat) (s : LeaseState) : Prop :=
  s.clock.epoch = ep0 ∧
  (s.slots key).holder = holder ∧
  (s.slots key).leaseEpoch = ep0 ∧
  (s.slots key).expiryTick = exp0 ∧
  (s.slots key).expiryNotified = false

private def ResolvedAt (e0 er : ExecutedStep) : Prop :=
  (leaseIsResponse er = true ∧ leaseMatchesKey e0 er = true) ∨
  (leaseIsCancel er = true ∧ leaseMatchesKey e0 er = true)

private theorem trigger_post_unresolved {K : Nat} {e0 : ExecutedStep}
    (hWf : e0.pre.WellFormed)
    (hdom : leaseDom e0.cmd)
    (hstep : leaseStep e0.pre e0.cmd = (e0.post, e0.out, e0.effs))
    (htrig : leaseIsTrigger K e0 = true) :
    ∃ key holder ttl sample0,
      e0.cmd = .acquire key holder ttl sample0 ∧
      key < MAX_LEASE_KEYS ∧
      0 < holder ∧
      0 < ttl ∧
      ttl ≤ K ∧
      e0.post.clock.epoch = sample0.epoch ∧
      e0.post.clock.lastSample.ticks = sample0.ticks ∧
      LeaseUnresolved key holder sample0.epoch (sample0.ticks + ttl) e0.post := by
  cases hcmd : e0.cmd with
  | authorize _ _ _ _ => simp [leaseIsTrigger, hcmd] at htrig
  | release _ _ _ => simp [leaseIsTrigger, hcmd] at htrig
  | tickClock _ => simp [leaseIsTrigger, hcmd] at htrig
  | revalidateEpoch _ _ => simp [leaseIsTrigger, hcmd] at htrig
  | acquire key holder ttl sample0 =>
    rw [hcmd] at hdom hstep
    rcases hdom with ⟨hkey, hhol, httl, _, _, _⟩
    simp only [leaseIsTrigger, hcmd, Bool.and_eq_true, decide_eq_true_eq] at htrig
    rcases htrig with ⟨⟨⟨hacc, httlK⟩, _⟩, _⟩
    dsimp only [leaseStep] at hstep
    by_cases hauth : e0.pre.clock.authorityValid = true
    · simp only [hauth, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
      by_cases hep : sample0.epoch = e0.pre.clock.epoch
      · have hneF : (sample0.epoch != e0.pre.clock.epoch) = false := by simp [hep]
        simp only [hneF, Bool.false_eq_true, ↓reduceIte] at hstep
        cases hcs : clockStep e0.pre.clock sample0 with
        | error e =>
          rw [hcs] at hstep; simp only [Prod.mk.injEq] at hstep
          rw [← hstep.2.1] at hacc; simp [isAccepted] at hacc
        | ok p =>
          rcases p with ⟨clk', k⟩
          rw [hcs] at hstep; dsimp only at hstep
          split at hstep
          · simp only [Prod.mk.injEq] at hstep
            rcases hstep with ⟨hpost, _, _⟩
            have ⟨_, hclkS, hclkEp⟩ := clockStep_wellFormed hWf.1 hcs
            refine ⟨key, holder, ttl, sample0, rfl, hkey, hhol, httl, httlK, ?_, ?_, ?_⟩
            · rw [← hpost]; exact hclkEp
            · rw [← hpost, hclkS]
            · rw [← hpost]
              exact ⟨hclkEp, by simp [LeaseState.setSlot], by simp [LeaseState.setSlot],
                     by simp [LeaseState.setSlot], by simp [LeaseState.setSlot]⟩
          · simp only [Prod.mk.injEq] at hstep
            rw [← hstep.2.1] at hacc; simp [isAccepted] at hacc
      · have hneT : (sample0.epoch != e0.pre.clock.epoch) = true := by simp [bne, hep]
        simp only [hneT, ↓reduceIte, Prod.mk.injEq] at hstep
        rw [← hstep.2.1] at hacc; simp [isAccepted] at hacc
    · have hauthF : e0.pre.clock.authorityValid = false := Bool.eq_false_iff.mpr hauth
      simp only [hauthF, Bool.not_false, ↓reduceIte, Prod.mk.injEq] at hstep
      rw [← hstep.2.1] at hacc; simp [isAccepted] at hacc

/-- Single-step induction helper proved directly from `leaseStep` and `markExpiredSlots`:
    if `(key, holder, ep0, exp0)` is unresolved before step `e`, then executing `leaseStep`
    either resolves it (via `markExpiredSlots` expiry notification or explicit cancel)
    or preserves `LeaseUnresolved` into `e.post`. -/
private theorem step_preserves_or_resolves
    {e0 e : ExecutedStep} {key holder ttl ep0 : Nat} {sample0 : ClockSample}
    (hcmd0 : e0.cmd = .acquire key holder ttl sample0)
    (hexp0 : (e0.post.slots key).expiryTick = sample0.ticks + ttl)
    (hkey : key < MAX_LEASE_KEYS) (hhol : 0 < holder)
    (hWf : e.pre.WellFormed)
    (hstep : leaseStep e.pre e.cmd = (e.post, e.out, e.effs))
    (hunres : LeaseUnresolved key holder ep0 (sample0.ticks + ttl) e.pre) :
    ResolvedAt e0 e ∨ LeaseUnresolved key holder ep0 (sample0.ticks + ttl) e.post := by
  rcases hunres with ⟨hpreEp, hpreH, hpreLEp, hpreExp, hpreNtf⟩
  cases hcmd : e.cmd with
  | authorize k' h' reqEp' sample' =>
    rw [hcmd] at hstep
    dsimp only [leaseStep] at hstep
    by_cases hauth : e.pre.clock.authorityValid = true
    · simp only [hauth, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
      by_cases hep : sample'.epoch = e.pre.clock.epoch
      · have hneF : (sample'.epoch != e.pre.clock.epoch) = false := by simp [hep]
        simp only [hneF, Bool.false_eq_true, ↓reduceIte] at hstep
        cases hcs : clockStep e.pre.clock sample' with
        | error _ =>
          rw [hcs] at hstep; simp only [Prod.mk.injEq] at hstep
          rw [← hstep.1]; exact Or.inr ⟨hpreEp, hpreH, hpreLEp, hpreExp, hpreNtf⟩
        | ok p =>
          rcases p with ⟨clk', k⟩
          rw [hcs] at hstep; dsimp only at hstep
          split at hstep
          · simp only [Prod.mk.injEq] at hstep
            rw [← hstep.1]; exact Or.inr ⟨hpreEp, hpreH, hpreLEp, hpreExp, hpreNtf⟩
          · split at hstep
            · simp only [Prod.mk.injEq] at hstep
              have ⟨_, _, hclkEp⟩ := clockStep_wellFormed hWf.1 hcs
              rw [← hstep.1]
              exact Or.inr ⟨hclkEp.trans (hep.trans hpreEp), hpreH, hpreLEp, hpreExp, hpreNtf⟩
            · simp only [Prod.mk.injEq] at hstep
              rw [← hstep.1]; exact Or.inr ⟨hpreEp, hpreH, hpreLEp, hpreExp, hpreNtf⟩
      · have hneT : (sample'.epoch != e.pre.clock.epoch) = true := by simp [bne, hep]
        simp only [hneT, ↓reduceIte, Prod.mk.injEq] at hstep
        rw [← hstep.1]; exact Or.inr ⟨hpreEp, hpreH, hpreLEp, hpreExp, hpreNtf⟩
    · have hauthF : e.pre.clock.authorityValid = false := Bool.eq_false_iff.mpr hauth
      simp only [hauthF, Bool.not_false, ↓reduceIte, Prod.mk.injEq] at hstep
      rw [← hstep.1]; exact Or.inr ⟨hpreEp, hpreH, hpreLEp, hpreExp, hpreNtf⟩
  | release k' h' reqEp' =>
    rw [hcmd] at hstep
    dsimp only [leaseStep] at hstep
    by_cases hauth : e.pre.clock.authorityValid = true
    · simp only [hauth, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
      split at hstep
      · simp only [Prod.mk.injEq] at hstep
        rcases hstep with ⟨hpost, hout, _⟩
        by_cases hkEq : k' = key
        · left; right
          refine ⟨?_, ?_⟩
          · simp [leaseIsCancel, hcmd, ← hout, isAccepted]
          · simp [leaseMatchesKey, hcmd0, hcmd, ← hout, isAccepted, hkEq]
        · right
          rw [← hpost]
          have hneProp : key ≠ k' := Ne.symm hkEq
          exact ⟨hpreEp, by simp [LeaseState.setSlot, hneProp, hpreH],
                 by simp [LeaseState.setSlot, hneProp, hpreLEp],
                 by simp [LeaseState.setSlot, hneProp, hpreExp],
                 by simp [LeaseState.setSlot, hneProp, hpreNtf]⟩
      · simp only [Prod.mk.injEq] at hstep
        rw [← hstep.1]; exact Or.inr ⟨hpreEp, hpreH, hpreLEp, hpreExp, hpreNtf⟩
    · have hauthF : e.pre.clock.authorityValid = false := Bool.eq_false_iff.mpr hauth
      simp only [hauthF, Bool.not_false, ↓reduceIte, Prod.mk.injEq] at hstep
      rw [← hstep.1]; exact Or.inr ⟨hpreEp, hpreH, hpreLEp, hpreExp, hpreNtf⟩
  | acquire k' h' ttl' sample' =>
    rw [hcmd] at hstep
    dsimp only [leaseStep] at hstep
    by_cases hauth : e.pre.clock.authorityValid = true
    · simp only [hauth, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
      by_cases hep : sample'.epoch = e.pre.clock.epoch
      · have hneF : (sample'.epoch != e.pre.clock.epoch) = false := by simp [hep]
        simp only [hneF, Bool.false_eq_true, ↓reduceIte] at hstep
        cases hcs : clockStep e.pre.clock sample' with
        | error _ =>
          rw [hcs] at hstep; simp only [Prod.mk.injEq] at hstep
          rw [← hstep.1]; exact Or.inr ⟨hpreEp, hpreH, hpreLEp, hpreExp, hpreNtf⟩
        | ok p =>
          rcases p with ⟨clk', k⟩
          rw [hcs] at hstep; dsimp only at hstep
          by_cases hcond : ((e.pre.slots k').holder == 0 ||
              decide ((e.pre.slots k').expiryTick ≤ sample'.ticks) ||
              (e.pre.slots k').leaseEpoch != sample'.epoch) = true
          · simp only [hcond, ↓reduceIte, Prod.mk.injEq] at hstep
            rcases hstep with ⟨hpost, hout, _⟩
            by_cases hkEq : k' = key
            · subst hkEq
              have hexpLe : sample0.ticks + ttl ≤ sample'.ticks := by
                simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne] at hcond
                rcases hcond with (h0 | hle) | hne
                · omega
                · omega
                · exfalso; exact hne (hpreLEp.trans (hpreEp.symm.trans hep.symm))
              left; right
              refine ⟨?_, ?_⟩
              · simp [leaseIsCancel, hcmd, ← hout, isAccepted]
              · simp [leaseMatchesKey, hcmd0, hcmd, ← hout, isAccepted, hexp0, hexpLe]
            · right
              have ⟨_, _, hclkEp⟩ := clockStep_wellFormed hWf.1 hcs
              have hneProp : key ≠ k' := Ne.symm hkEq
              rw [← hpost]
              exact ⟨hclkEp.trans (hep.trans hpreEp),
                     by simp [LeaseState.setSlot, hneProp, hpreH],
                     by simp [LeaseState.setSlot, hneProp, hpreLEp],
                     by simp [LeaseState.setSlot, hneProp, hpreExp],
                     by simp [LeaseState.setSlot, hneProp, hpreNtf]⟩
          · have hcondF : ((e.pre.slots k').holder == 0 ||
                decide ((e.pre.slots k').expiryTick ≤ sample'.ticks) ||
                (e.pre.slots k').leaseEpoch != sample'.epoch) = false := Bool.eq_false_iff.mpr hcond
            simp only [hcondF, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hstep
            rw [← hstep.1]; exact Or.inr ⟨hpreEp, hpreH, hpreLEp, hpreExp, hpreNtf⟩
      · have hneT : (sample'.epoch != e.pre.clock.epoch) = true := by simp [bne, hep]
        simp only [hneT, ↓reduceIte, Prod.mk.injEq] at hstep
        rw [← hstep.1]; exact Or.inr ⟨hpreEp, hpreH, hpreLEp, hpreExp, hpreNtf⟩
    · have hauthF : e.pre.clock.authorityValid = false := Bool.eq_false_iff.mpr hauth
      simp only [hauthF, Bool.not_false, ↓reduceIte, Prod.mk.injEq] at hstep
      rw [← hstep.1]; exact Or.inr ⟨hpreEp, hpreH, hpreLEp, hpreExp, hpreNtf⟩
  | revalidateEpoch newTick ev =>
    rw [hcmd] at hstep
    dsimp only [leaseStep] at hstep
    split at hstep
    · simp only [Prod.mk.injEq] at hstep
      rw [← hstep.1]; exact Or.inr ⟨hpreEp, hpreH, hpreLEp, hpreExp, hpreNtf⟩
    · split at hstep
      · simp only [Prod.mk.injEq] at hstep
        rw [← hstep.1]; exact Or.inr ⟨hpreEp, hpreH, hpreLEp, hpreExp, hpreNtf⟩
      · cases hrev : clockRevalidateEpoch e.pre.clock ev with
        | error _ =>
          rw [hrev] at hstep; simp only [Prod.mk.injEq] at hstep
          rw [← hstep.1]; exact Or.inr ⟨hpreEp, hpreH, hpreLEp, hpreExp, hpreNtf⟩
        | ok clkAuth =>
          rw [hrev] at hstep; dsimp only at hstep
          cases hcs : clockStep clkAuth { epoch := clkAuth.epoch, ticks := newTick } with
          | error _ =>
            rw [hcs] at hstep; simp only [Prod.mk.injEq] at hstep
            rw [← hstep.1]; exact Or.inr ⟨hpreEp, hpreH, hpreLEp, hpreExp, hpreNtf⟩
          | ok p =>
            rw [hcs] at hstep; simp only [Prod.mk.injEq] at hstep
            rcases hstep with ⟨_, hout, _⟩
            left; right
            exact ⟨by simp [leaseIsCancel, hcmd, ← hout, isAccepted],
                   by simp [leaseMatchesKey, hcmd0, hcmd, ← hout, isAccepted]⟩
  | tickClock sample =>
    rw [hcmd] at hstep
    dsimp only [leaseStep] at hstep
    cases hcs : clockStep e.pre.clock sample with
    | error _ =>
      rw [hcs] at hstep; simp only [Prod.mk.injEq] at hstep
      rw [← hstep.1]; exact Or.inr ⟨hpreEp, hpreH, hpreLEp, hpreExp, hpreNtf⟩
    | ok p =>
      rcases p with ⟨clk', k⟩
      have ⟨_, _, hclkEp⟩ := clockStep_wellFormed hWf.1 hcs
      cases k with
      | epochChanged oldE newE =>
        rw [hcs] at hstep; simp only [Prod.mk.injEq] at hstep
        rcases hstep with ⟨_, hout, _⟩
        have hneEp : sample.epoch ≠ e.pre.clock.epoch := by
          unfold clockStep at hcs
          split at hcs
          · simp at hcs
          · split at hcs
            · simp at hcs
            · split at hcs
              · split at hcs
                · simp at hcs
                · split at hcs <;> simp at hcs
              · rename_i hneB
                exact fun heq => hneB (by simp [heq])
        have hneBool : (sample.epoch != e.pre.clock.epoch) = true := by simp [bne, hneEp]
        have heqBool : (sample.epoch == e.pre.clock.epoch) = false := beq_false_of_ne hneEp
        left; right
        exact ⟨by simp [leaseIsCancel, hcmd, ← hout, isAccepted, hneBool],
               by simp [leaseMatchesKey, hcmd0, hcmd, ← hout, isAccepted, heqBool]⟩
      | stalled =>
        rw [hcs] at hstep; simp only [Prod.mk.injEq] at hstep
        rcases hstep with ⟨hpost, hout, _⟩
        have hsameEp : sample.epoch = e.pre.clock.epoch := by
          unfold clockStep at hcs
          split at hcs
          · simp at hcs
          · split at hcs
            · simp at hcs
            · split at hcs
              · rename_i heqB; exact beq_iff_eq.mp heqB
              · simp at hcs
        by_cases hexp : sample0.ticks + ttl ≤ sample.ticks
        · left; left
          have hntfPost : (e.post.slots key).expiryNotified = true := by
            rw [← hpost]
            unfold LeaseState.markExpiredSlots
            dsimp only
            have hcond : (decide (0 < (e.pre.slots key).holder) &&
                ((e.pre.slots key).leaseEpoch == sample.epoch) &&
                decide ((e.pre.slots key).expiryTick ≤ sample.ticks)) = true := by
              simp [hpreH, hhol, hpreLEp, hsameEp, hpreEp, hpreExp, hexp]
            simp [hcond]
          have hsn : slotNewlyNotified e.pre e.post key = true := by
            simp [slotNewlyNotified, hpreNtf, hntfPost]
          have hany : (List.range MAX_LEASE_KEYS).any (fun k => slotNewlyNotified e.pre e.post k) = true := by
            rw [List.any_eq_true]
            exact ⟨key, List.mem_range.mpr hkey, hsn⟩
          exact ⟨by simp [leaseIsResponse, hcmd, ← hout, isAccepted, hsameEp, hany],
                 by simp [leaseMatchesKey, hcmd0, hcmd, hsameEp, hsn]⟩
        · right
          rw [← hpost]
          have hcondF : (decide (0 < (e.pre.slots key).holder) &&
              ((e.pre.slots key).leaseEpoch == sample.epoch) &&
              decide ((e.pre.slots key).expiryTick ≤ sample.ticks)) = false := by
            have hnot : ¬ ((e.pre.slots key).expiryTick ≤ sample.ticks) := by omega
            simp [hnot]
          have hslotEq : (e.pre.markExpiredSlots sample.epoch sample.ticks).slots key = e.pre.slots key := by
            unfold LeaseState.markExpiredSlots
            dsimp only
            simp [hcondF]
          exact ⟨hclkEp.trans (hsameEp.trans hpreEp),
                 by rw [hslotEq]; exact hpreH,
                 by rw [hslotEq]; exact hpreLEp,
                 by rw [hslotEq]; exact hpreExp,
                 by rw [hslotEq]; exact hpreNtf⟩
      | advanced d =>
        rw [hcs] at hstep; simp only [Prod.mk.injEq] at hstep
        rcases hstep with ⟨hpost, hout, _⟩
        have hsameEp : sample.epoch = e.pre.clock.epoch := by
          unfold clockStep at hcs
          split at hcs
          · simp at hcs
          · split at hcs
            · simp at hcs
            · split at hcs
              · rename_i heqB; exact beq_iff_eq.mp heqB
              · simp at hcs
        by_cases hexp : sample0.ticks + ttl ≤ sample.ticks
        · left; left
          have hntfPost : (e.post.slots key).expiryNotified = true := by
            rw [← hpost]
            unfold LeaseState.markExpiredSlots
            dsimp only
            have hcond : (decide (0 < (e.pre.slots key).holder) &&
                ((e.pre.slots key).leaseEpoch == sample.epoch) &&
                decide ((e.pre.slots key).expiryTick ≤ sample.ticks)) = true := by
              simp [hpreH, hhol, hpreLEp, hsameEp, hpreEp, hpreExp, hexp]
            simp [hcond]
          have hsn : slotNewlyNotified e.pre e.post key = true := by
            simp [slotNewlyNotified, hpreNtf, hntfPost]
          have hany : (List.range MAX_LEASE_KEYS).any (fun k => slotNewlyNotified e.pre e.post k) = true := by
            rw [List.any_eq_true]
            exact ⟨key, List.mem_range.mpr hkey, hsn⟩
          exact ⟨by simp [leaseIsResponse, hcmd, ← hout, isAccepted, hsameEp, hany],
                 by simp [leaseMatchesKey, hcmd0, hcmd, hsameEp, hsn]⟩
        · right
          rw [← hpost]
          have hcondF : (decide (0 < (e.pre.slots key).holder) &&
              ((e.pre.slots key).leaseEpoch == sample.epoch) &&
              decide ((e.pre.slots key).expiryTick ≤ sample.ticks)) = false := by
            have hnot : ¬ ((e.pre.slots key).expiryTick ≤ sample.ticks) := by omega
            simp [hnot]
          have hslotEq : (e.pre.markExpiredSlots sample.epoch sample.ticks).slots key = e.pre.slots key := by
            unfold LeaseState.markExpiredSlots
            dsimp only
            simp [hcondF]
          exact ⟨hclkEp.trans (hsameEp.trans hpreEp),
                 by rw [hslotEq]; exact hpreH,
                 by rw [hslotEq]; exact hpreLEp,
                 by rw [hslotEq]; exact hpreExp,
                 by rw [hslotEq]; exact hpreNtf⟩

/-- Forward induction across `d` steps after trigger `t0`: either resolved at some
    `t0 < t_r ≤ t0 + d` or still unresolved at `(tr (t0 + d)).post`. -/
private theorem trace_preserves_or_resolves
    {tr : InfTrace ExecutedStep} (hval : ValidLeaseTrace tr)
    {t0 key holder ttl : Nat} {sample0 : ClockSample}
    (hcmd0 : (tr t0).cmd = .acquire key holder ttl sample0)
    (hkey : key < MAX_LEASE_KEYS) (hhol : 0 < holder)
    (hunres0 : LeaseUnresolved key holder sample0.epoch (sample0.ticks + ttl) (tr t0).post)
    (d : Nat) :
    (∃ t_r, t0 < t_r ∧ t_r ≤ t0 + d ∧ ResolvedAt (tr t0) (tr t_r)) ∨
    LeaseUnresolved key holder sample0.epoch (sample0.ticks + ttl) (tr (t0 + d)).post := by
  induction d with
  | zero => exact Or.inr hunres0
  | succ k ih =>
    rcases ih with ⟨t_r, hlt, hle, hres⟩ | hunresK
    · exact Or.inl ⟨t_r, hlt, by omega, hres⟩
    · have hpreEq : (tr (t0 + k + 1)).pre = (tr (t0 + k)).post := hval.2.1 (t0 + k)
      have hunresPre : LeaseUnresolved key holder sample0.epoch (sample0.ticks + ttl) (tr (t0 + k + 1)).pre := by
        rw [hpreEq]; exact hunresK
      have hstepRes := step_preserves_or_resolves hcmd0 hunres0.2.2.2.1 hkey hhol
        (validLeaseTrace_pre_wellFormed hval (t0 + k + 1)) (hval.2.2.2 (t0 + k + 1)) hunresPre
      rcases hstepRes with hres | hunresNext
      · exact Or.inl ⟨t0 + k + 1, by omega, Nat.le_refl _, hres⟩
      · exact Or.inr hunresNext

/-- Execute an arbitrary command stream `cmds : Nat → LeaseCmd` from `LeaseState.init`
    via REAL `leaseStep`. -/
def execStateAt (s0 : LeaseState) (cmds : Nat → LeaseCmd) : Nat → LeaseState
  | 0 => s0
  | t + 1 => (leaseStep (execStateAt s0 cmds t) (cmds t)).1

def execTrace (cmds : Nat → LeaseCmd) : InfTrace ExecutedStep :=
  fun t =>
    let pre := execStateAt LeaseState.init cmds t
    let cmd := cmds t
    let r := leaseStep pre cmd
    { pre := pre, cmd := cmd, post := r.1, out := r.2.1, effs := r.2.2 }

theorem execTrace_valid (cmds : Nat → LeaseCmd) (hdom : ∀ t, leaseDom (cmds t)) :
    ValidLeaseTrace (execTrace cmds) :=
  ⟨rfl, fun _ => rfl, hdom, fun _ => rfl⟩

/-- Constructive executed witness command stream (with honest `K ≥ 1`):
    - Step 0: `.acquire 0 101 1 { epoch := 1, ticks := 0 }` (`ttl = 1`, `expiryTick = 1`, `expiryNotified = false`)
    - Step 1: `.tickClock { epoch := 1, ticks := 1 }` (advances clock `0 → 1`, triggers `markExpiredSlots` -> `expiryNotified = true`!)
    - Step `t ≥ 2`: `.tickClock { epoch := 1, ticks := 1 }` (stalled ticks, no open unnotified leases). -/
def witnessCmds : Nat → LeaseCmd
  | 0 => .acquire 0 101 1 { epoch := 1, ticks := 0 }
  | _ => .tickClock { epoch := 1, ticks := 1 }

def witnessExecutedTrace : InfTrace ExecutedStep :=
  execTrace witnessCmds

theorem witnessExecutedTrace_valid : ValidLeaseTrace witnessExecutedTrace := by
  apply execTrace_valid
  intro t
  cases t with
  | zero => exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  | succ _ => exact ⟨by decide, by decide⟩

private theorem witnessState_after_one (n : Nat) :
    let s := execStateAt LeaseState.init witnessCmds (n + 2)
    s.clock.epoch = 1 ∧
    s.clock.maxObservedEpoch = 1 ∧
    s.clock.lastSample = { epoch := 1, ticks := 1 } ∧
    (s.slots 0).expiryNotified = true ∧
    (∀ k, k ≠ 0 → (s.slots k).holder = 0) := by
  induction n with
  | zero =>
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    intro k hk
    change (((LeaseState.init.setSlot 0
      { holder := 101, leaseEpoch := 1, expiryTick := 1, expiryNotified := false }).markExpiredSlots 1 1).slots k).holder = 0
    unfold LeaseState.markExpiredSlots LeaseState.setSlot LeaseState.init LeaseState.initAt LeaseSlot.empty
    simp [hk]
  | succ m ih =>
    rcases ih with ⟨hEp, hMax, hLs, hNtf0, hOther⟩
    change
      let sPrev := execStateAt LeaseState.init witnessCmds (m + 2)
      let s := (leaseStep sPrev (.tickClock { epoch := 1, ticks := 1 })).1
      s.clock.epoch = 1 ∧ s.clock.maxObservedEpoch = 1 ∧
      s.clock.lastSample = { epoch := 1, ticks := 1 } ∧
      (s.slots 0).expiryNotified = true ∧
      (∀ k, k ≠ 0 → (s.slots k).holder = 0)
    dsimp only
    let sPrev := execStateAt LeaseState.init witnessCmds (m + 2)
    have hEp' : sPrev.clock.epoch = 1 := hEp
    have hMax' : sPrev.clock.maxObservedEpoch = 1 := hMax
    have hLs' : sPrev.clock.lastSample = { epoch := 1, ticks := 1 } := hLs
    have hcs : clockStep sPrev.clock { epoch := 1, ticks := 1 } =
        .ok ({ sPrev.clock with lastSample := { epoch := 1, ticks := 1 }, stallCount := sPrev.clock.stallCount + 1 }, .stalled) := by
      unfold clockStep
      simp [hEp', hMax', hLs']
    have hstep : (leaseStep sPrev (.tickClock { epoch := 1, ticks := 1 })).1 =
        { (sPrev.markExpiredSlots 1 1) with
          clock := { sPrev.clock with lastSample := { epoch := 1, ticks := 1 }, stallCount := sPrev.clock.stallCount + 1 } } := by
      dsimp only [leaseStep]
      rw [hcs]
    rw [hstep]
    refine ⟨hEp', hMax', rfl, ?_, ?_⟩
    · unfold LeaseState.markExpiredSlots
      dsimp only
      split
      · rfl
      · exact hNtf0
    · intro k hk
      unfold LeaseState.markExpiredSlots
      dsimp only
      have hk0 : (sPrev.slots k).holder = 0 := hOther k hk
      simp [hk0]

private theorem countTicksAfter_le_diff {Ev : Type} (isTick : Ev → Bool) (tr : InfTrace Ev)
    (lo hi : Nat) :
    countTicksAfter isTick tr lo hi ≤ hi - lo := by
  unfold countTicksAfter
  split
  · omega
  · have h1 := List.length_filter_le (fun offset => isTick (tr (lo + 1 + offset))) (List.range (hi - lo))
    simpa [List.length_range] using h1

theorem witnessExecutedTrace_progress (K : Nat) (hK : 0 < K) :
    TickDeliveryProgress K witnessExecutedTrace := by
  intro t0 key
  dsimp only
  intro hkey hhol hLEp hNtf hExp
  cases t0 with
  | zero =>
    by_cases hkey0 : key = 0
    · subst hkey0
      refine ⟨1, by decide, ?_, Or.inl ⟨{ epoch := 1, ticks := 1 }, rfl, rfl, by decide, by decide⟩⟩
      have hcnt := countTicksAfter_le_diff leaseIsTick witnessExecutedTrace 0 1
      omega
    · have h0 : ((witnessExecutedTrace 0).post.slots key).holder = 0 := by
        change ((LeaseState.init.setSlot 0
          { holder := 101, leaseEpoch := 1, expiryTick := 1, expiryNotified := false }).slots key).holder = 0
        unfold LeaseState.setSlot LeaseState.init LeaseState.initAt LeaseSlot.empty
        simp [hkey0]
      omega
  | succ m =>
    have hm := witnessState_after_one m
    have hpostEq : (witnessExecutedTrace (m + 1)).post = execStateAt LeaseState.init witnessCmds (m + 2) := rfl
    rw [hpostEq] at hhol hNtf
    by_cases hk0 : key = 0
    · subst hk0
      rw [hm.2.2.2.1] at hNtf
      cases hNtf
    · have h0 := hm.2.2.2.2 key hk0
      omega

/-- Packaged `WrelaCore.Core.TracesAndDist.TraceAssumes` over REAL `ExecutedStep` traces,
    strictly separating `ValidLeaseTrace ∧ TickDeliveryProgress K` from unconditional safety! -/
def leaseExpiryAG (K : Nat) (hK : 0 < K) : TraceAssumes ExecutedStep where
  envAssume         := fun tr => ValidLeaseTrace tr ∧ TickDeliveryProgress K tr
  admissibleWitness := ⟨witnessExecutedTrace, witnessExecutedTrace_valid, witnessExecutedTrace_progress K hK⟩
  sysGuarantee      := fun tr => WithinTicks K (leaseIsTrigger K) leaseIsResponse leaseMatchesKey leaseIsTick tr leaseIsCancel

/-- **Flagship Theorem 4 (`lease_bounded_response_under_tick_progress`):**
    Proved GENUINELY from `leaseStep` and `markExpiredSlots` (zero circularity!):
    For any `K ≥ 1`, every executed `ValidLeaseTrace` obeying the pure clock-delivery
    assumption `TickDeliveryProgress K` satisfies `WithinTicks K` (`AssumeGuaranteeTrace`),
    witnessed by a real executed trace where `.acquire 0 101 1 {1, 0}` at tick `0` has its
    `expiryNotified` flipped from `false` to `true` by `markExpiredSlots` at tick `1`! -/
theorem lease_bounded_response_under_tick_progress (K : Nat) (hK : 0 < K) :
    AssumeGuaranteeTrace (leaseExpiryAG K hK) ∧
    (∃ tr : InfTrace ExecutedStep,
      ValidLeaseTrace tr ∧
      TickDeliveryProgress K tr ∧
      WithinTicks K (leaseIsTrigger K) leaseIsResponse leaseMatchesKey leaseIsTick tr leaseIsCancel ∧
      leaseIsTrigger K (tr 0) = true ∧
      leaseIsResponse (tr 1) = true ∧
      ((tr 0).post.slots 0).expiryNotified = false ∧
      ((tr 1).post.slots 0).expiryNotified = true) := by
  have hag : AssumeGuaranteeTrace (leaseExpiryAG K hK) := by
    intro tr ⟨hval, hprog⟩ t0 htrig
    obtain ⟨key, holder, ttl, sample0, hcmd0, hkey, hhol, httl, httlK, hpostEp, hpostTicks, hunres0⟩ :=
      trigger_post_unresolved (validLeaseTrace_pre_wellFormed hval t0) (hval.2.2.1 t0) (hval.2.2.2 t0) htrig
    have hExpBound : ((tr t0).post.slots key).expiryTick ≤ (tr t0).post.clock.lastSample.ticks + K := by
      rw [hunres0.2.2.2.1, hpostTicks]; omega
    obtain ⟨t_d, hltD, hcntD, hdeliv⟩ :=
      hprog t0 key hkey (by rw [hunres0.2.1]; exact hhol)
        (by rw [hunres0.2.2.1, hpostEp]) hunres0.2.2.2.2 hExpBound
    have hpreD : (tr t_d).pre = (tr (t0 + (t_d - t0 - 1))).post := by
      have h1 := hval.2.1 (t0 + (t_d - t0 - 1))
      have hidx : t0 + (t_d - t0 - 1) + 1 = t_d := by omega
      rw [hidx] at h1
      exact h1
    rcases trace_preserves_or_resolves hval hcmd0 hkey hhol hunres0 (t_d - t0 - 1) with
      ⟨t_r, hltR, hleR, hresR⟩ | hunresPre
    · have hleD : t_r ≤ t_d := by omega
      have hcntR : countTicksAfter leaseIsTick tr t0 t_r ≤ K :=
        Nat.le_trans (countTicksAfter_mono leaseIsTick tr (Nat.le_of_lt hltR) hleD) hcntD
      exact ⟨t_r, Nat.le_of_lt hltR, hcntR, hresR⟩
    · rw [← hpreD] at hunresPre
      have hWfD := validLeaseTrace_pre_wellFormed hval t_d
      have hdomD := hval.2.2.1 t_d
      have hstepD := hval.2.2.2 t_d
      rcases hunresPre with ⟨hpreEp, hpreH, hpreLEp, hpreExp, hpreNtf⟩
      have hresD : ResolvedAt (tr t0) (tr t_d) := by
        rcases hdeliv with
          ⟨sample, hcmdD, hsamEp, hmono, hgeExp⟩ |
          ⟨sample, hcmdD, hgtEp⟩ |
          ⟨hcmdD, hauthD⟩ |
          ⟨newTick, ev, hcmdD, haccRev⟩
        · -- Case (a): Same-epoch non-regressing `tickClock` with `expiryTick ≤ sample.ticks`
          --           => `leaseStep` executes `markExpiredSlots` and flips `expiryNotified`!
          rw [hcmdD] at hstepD hdomD
          have hsamEq : sample.epoch = (tr t_d).pre.clock.epoch := by
            rw [hsamEp, hpostEp, hpreEp]
          obtain ⟨clk', k, hcs, hkKind, _, _⟩ :=
            clockStep_same_epoch_ok (tr t_d).pre.clock sample hsamEq hdomD.1
              (by have := hWfD.1.2.2.1; omega) hmono
          dsimp only [leaseStep] at hstepD
          rw [hcs] at hstepD
          have hpostOut : (tr t_d).post = { ((tr t_d).pre.markExpiredSlots sample.epoch sample.ticks) with clock := clk' } ∧
              (tr t_d).out = .ok sample.ticks := by
            rcases hkKind with rfl | ⟨d, rfl⟩ <;> (
              simp only [Prod.mk.injEq] at hstepD
              exact ⟨hstepD.1.symm, hstepD.2.1.symm⟩)
          have hntfPost : ((tr t_d).post.slots key).expiryNotified = true := by
            rw [hpostOut.1]
            unfold LeaseState.markExpiredSlots
            dsimp only
            have hcond : (decide (0 < ((tr t_d).pre.slots key).holder) &&
                (((tr t_d).pre.slots key).leaseEpoch == sample.epoch) &&
                decide (((tr t_d).pre.slots key).expiryTick ≤ sample.ticks)) = true := by
              rw [hpreH, hpreLEp, hpreExp, hunres0.2.2.2.1] at *
              simp [hhol, hsamEp, hpostEp, hgeExp]
            simp [hcond]
          have hsn : slotNewlyNotified (tr t_d).pre (tr t_d).post key = true := by
            simp [slotNewlyNotified, hpreNtf, hntfPost]
          have hany : (List.range MAX_LEASE_KEYS).any (fun k => slotNewlyNotified (tr t_d).pre (tr t_d).post k) = true := by
            rw [List.any_eq_true]
            exact ⟨key, List.mem_range.mpr hkey, hsn⟩
          left
          exact ⟨by simp [leaseIsResponse, hcmdD, hpostOut.2, isAccepted, hsamEq, hany],
                 by simp [leaseMatchesKey, hcmd0, hcmdD, hsamEq, hsn]⟩
        · -- Case (b): Forward epoch change `tickClock` (`s0.clock.epoch < sample.epoch`)
          rw [hcmdD] at hstepD hdomD
          have hgtPre : (tr t_d).pre.clock.epoch < sample.epoch := by omega
          have hEpMax := hWfD.1.2.2.1
          have hnz : (sample.epoch == 0) = false := by simp; omega
          have hnrb1 : ¬ (sample.epoch < (tr t_d).pre.clock.maxObservedEpoch) := by omega
          have hnrb2 : ¬ (sample.epoch < (tr t_d).pre.clock.epoch) := by omega
          have hneB : (sample.epoch == (tr t_d).pre.clock.epoch) = false := by simp; omega
          have hcs : clockStep (tr t_d).pre.clock sample =
              .ok ({ epoch := sample.epoch, lastAuthorizedEpoch := (tr t_d).pre.clock.lastAuthorizedEpoch,
                     maxObservedEpoch := sample.epoch, lastSample := sample, authorityValid := false,
                     totalTicksInBoot := 0, stallCount := 0 },
                   .epochChanged (tr t_d).pre.clock.epoch sample.epoch) := by
            unfold clockStep; simp [hnz, hnrb1, hnrb2, hneB]
          dsimp only [leaseStep] at hstepD
          rw [hcs] at hstepD
          simp only [Prod.mk.injEq] at hstepD
          have hneBool : (sample.epoch != (tr t_d).pre.clock.epoch) = true := by simp [bne]; omega
          right
          exact ⟨by simp [leaseIsCancel, hcmdD, ← hstepD.2.1, isAccepted, hneBool],
                 by simp [leaseMatchesKey, hcmd0, hcmdD, ← hstepD.2.1, isAccepted, hneB]⟩
        · -- Case (c): Explicit authorized `release` of `key`
          rw [hcmdD] at hstepD
          dsimp only [leaseStep] at hstepD
          have hcond : (((tr t_d).pre.slots key).holder == ((tr t0).post.slots key).holder &&
              ((tr t_d).pre.slots key).leaseEpoch == (tr t0).post.clock.epoch &&
              (tr t0).post.clock.epoch == (tr t_d).pre.clock.epoch) = true := by
            simp [hpreH, hunres0.2.1, hpreLEp, hpostEp, hpreEp]
          simp only [hauthD, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hcond, Prod.mk.injEq] at hstepD
          right
          exact ⟨by simp [leaseIsCancel, hcmdD, ← hstepD.2.1, isAccepted],
                 by simp [leaseMatchesKey, hcmd0, hcmdD, ← hstepD.2.1, isAccepted]⟩
        · -- Case (d): Explicit accepted `revalidateEpoch`
          have haccOut : (tr t_d).out.isOk = true :=
            (leaseContract_acceptIff (tr t_d).pre (tr t_d).cmd (tr t_d).post (tr t_d).out (tr t_d).effs
              hWfD hdomD hstepD).mpr (by rw [hcmdD]; exact haccRev)
          have hisAcc : isAccepted (tr t_d).out = true := by
            cases hout : (tr t_d).out with
            | ok _ => rfl
            | reject _ => rw [hout] at haccOut; cases haccOut
          right
          exact ⟨by simp [leaseIsCancel, hcmdD, hisAcc],
                 by simp [leaseMatchesKey, hcmd0, hcmdD, hisAcc]⟩
      exact ⟨t_d, Nat.le_of_lt hltD, hcntD, hresD⟩
  have htrig0 : leaseIsTrigger K (witnessExecutedTrace 0) = true := by
    have h1le : decide (1 ≤ K) = true := decide_eq_true hK
    unfold leaseIsTrigger witnessExecutedTrace execTrace witnessCmds
    change isAccepted (.ok 1) && decide (1 ≤ K) && decide (0 < 101) && !false = true
    simp [isAccepted, h1le]
  have hresp1 : leaseIsResponse (witnessExecutedTrace 1) = true := by
    decide
  exact ⟨hag, witnessExecutedTrace, witnessExecutedTrace_valid, witnessExecutedTrace_progress K hK,
         hag witnessExecutedTrace ⟨witnessExecutedTrace_valid, witnessExecutedTrace_progress K hK⟩,
         htrig0, hresp1, rfl, rfl⟩

/-- Helper: `n` stalled ticks preserve `Reachable leaseContract`. -/
private theorem applyLeaseTicks_stalled_reachable (s : LeaseState)
    (hreach : Reachable leaseContract s) (n : Nat) :
    Reachable leaseContract (applyLeaseTicks s (List.replicate n s.clock.lastSample)) := by
  induction n generalizing s with
  | zero => exact hreach
  | succ k ih =>
    have hinv : s.WellFormed := hreach.inv leaseContract_invPreserved
    have hcs := clockStep_identical_sample_stalled s.clock hinv.1.2.1 hinv.1.1 (by have := hinv.1.2.2.1; omega)
    have hdom : leaseContract.dom s (.tickClock s.clock.lastSample) := by
      exact ⟨by rw [hinv.1.1]; exact hinv.1.2.1, hinv.2.1⟩
    have hstep : leaseContract.step s (.tickClock s.clock.lastSample)
        (leaseStep s (.tickClock s.clock.lastSample)).1
        (leaseStep s (.tickClock s.clock.lastSample)).2.1
        (leaseStep s (.tickClock s.clock.lastSample)).2.2 := rfl
    have hnextReach : Reachable leaseContract (leaseStep s (.tickClock s.clock.lastSample)).1 := by
      rcases hreach with ⟨s0, hinit, hfrom⟩
      exact ⟨s0, hinit, ReachableFrom.step hfrom hdom hstep⟩
    have hnextSample : (leaseStep s (.tickClock s.clock.lastSample)).1.clock.lastSample =
        s.clock.lastSample := by
      dsimp only [leaseStep]
      rw [hcs]
    unfold applyLeaseTicks
    simp only [List.replicate_succ]
    have hih := ih (leaseStep s (.tickClock s.clock.lastSample)).1 hnextReach
    rw [hnextSample] at hih
    exact hih

/-- **Flagship Theorem 5 (`lease_stalled_clock_pending_not_proved`):**
    When clock tick delivery stalls for ANY number `n : Nat` of identical stalled samples:
    1. The lease state after `n` stalled ticks remains reachable and STILL obeys
       `lease_exclusivity_safety` UNCONDITIONALLY!
    2. On `WrelaTargets.Domains.ClockMonitor.PersistentTemporalMonitor`, any open
       expiry-notification deadline stays strictly `.pending` (`≠ .satisfied`), zero
       boot ticks elapse (`totalTicksInBoot` unchanged), AND there exists an infinite
       trace extension where expiry notification NEVER occurs (`¬ Eventually ...`) —
       proving finite simulation CANNOT falsely report liveness as proved! -/
theorem lease_stalled_clock_pending_not_proved
    (cfg : MonitorConfig) (s : LeaseState) (m : PersistentTemporalMonitor) (n : Nat)
    (hreach : Reachable leaseContract s)
    (hmPos : 0 < m.clock.epoch) (hmEq : m.clock.lastSample.epoch = m.clock.epoch)
    (hmFloor : m.clock.maxObservedEpoch ≤ m.clock.epoch)
    (hmOpen : m.activeDeadlines ≠ []) (hmNotViol : m.guaranteeViolated = false) :
    let sStall := applyLeaseTicks s (List.replicate n s.clock.lastSample)
    let mStall := runMonitorFrom cfg m (stalledTicks m.clock.lastSample n)
    -- (1) Safety STILL holds unconditionally after `n` stalled ticks!
    Reachable leaseContract sStall ∧
    (∀ key h1 e1 sample1 s1' v1 effs1 h2 e2 sample2 s2' v2 effs2,
      leaseDom (.authorize key h1 e1 sample1) →
      leaseDom (.authorize key h2 e2 sample2) →
      leaseContract.step sStall (.authorize key h1 e1 sample1) s1' (.ok v1) effs1 →
      leaseContract.step sStall (.authorize key h2 e2 sample2) s2' (.ok v2) effs2 →
      h1 = h2 ∧ e1 = e2) ∧
    -- (2) Monitor reports `.pending` (NEVER `.satisfied`!), zero elapsed time,
    --     and admits an infinite counterexample trace where response NEVER occurs!
    mStall.guaranteeVerdict = .pending ∧
    mStall.guaranteeVerdict ≠ .satisfied ∧
    mStall.clock.totalTicksInBoot = m.clock.totalTicksInBoot ∧
    (∃ tr : InfTrace MonitorEvent,
      IsPrefix (stalledTicks m.clock.lastSample n) tr ∧
      ¬ Eventually (fun tr' t =>
        (match tr' t with | .response _ _ => true | _ => false) = true) tr) := by
  have hrStall := applyLeaseTicks_stalled_reachable s hreach n
  have hst := stalled_clock_never_proves_eventually cfg m n hmPos hmEq hmFloor hmOpen
  dsimp only at hst ⊢
  refine ⟨hrStall, fun key => (lease_exclusivity_safety _ hrStall key).1,
          hst.2.2.2.1 hmNotViol, hst.2.2.1, hst.2.1, hst.2.2.2.2⟩

/-! ============================================================================
    5. Same-Boot Process Restart & Host Reboot / Migration Recovery
    ============================================================================ -/

/-- **Flagship Theorem 6 (`lease_restart_and_migration_recovery`):**
    Separates same-boot process restart from host reboot/migration:
    1. **Same-boot restart**: persisting `(c, m)` via canonical lossless serialization
       (`deserializeLeaseState (serializeLeaseState c) = .ok c`) and delivering
       `.processRestart m.clock.lastSample` to `PersistentTemporalMonitor` preserves
       every active lease slot, expiry deadline, clock epoch, `authorityValid`, and
       every open monitor deadline across ANY subsequent event suffix (`same_boot_restart_preserves_deadlines`)!
    2. **Host reboot / migration**: switching to `newEpoch ≠ c.clock.epoch` immediately
       revokes `authorityValid` (`epoch_change_revokes_authority_until_revalidate`),
       rejects ALL prior-epoch holders both while suspended and after `revalidateEpoch`,
       and permits clean new-epoch lease acquisition once explicit verified
       `EpochRevalidationEvidence` is supplied! -/
theorem lease_restart_and_migration_recovery
    (cfg : MonitorConfig)
    (c : ConcreteLeaseState) (m : PersistentTemporalMonitor)
    (suffix : FinTrace MonitorEvent)
    (hreach : Reachable leaseContract c.toAbstract)
    (hmPos : 0 < m.clock.epoch) (hmEq : m.clock.lastSample.epoch = m.clock.epoch)
    (hmFloor : m.clock.maxObservedEpoch ≤ m.clock.epoch)
    (newEpoch newTick : Nat)
    (hgt : c.clock.epoch < newEpoch) (htick : newTick ≤ MAX_CLOCK_TICK) :
    -- Part 1: Same-boot restart preserves concrete lease state AND monitor deadlines identically
    (deserializeLeaseState (serializeLeaseState c) = .ok c ∧
     (let mRestart := stepPersistentMonitor cfg m (.processRestart m.clock.lastSample)
      mRestart.activeDeadlines = m.activeDeadlines ∧
      mRestart.clock = m.clock ∧
      (runMonitorFrom cfg mRestart suffix).guaranteeVerdict =
        (runMonitorFrom cfg m suffix).guaranteeVerdict ∧
      (runMonitorFrom cfg mRestart suffix).diagnostics =
        (runMonitorFrom cfg m suffix).diagnostics)) ∧
    -- Part 2: Host reboot / migration suspends authority, invalidates prior-epoch leases,
    --         and cleanly allows fresh acquisition in `newEpoch` after verified revalidation
    (∃ sSusp sReval sAcq,
      leaseStep c.toAbstract (.tickClock { epoch := newEpoch, ticks := newTick }) =
        (sSusp, .ok newTick, [.leaseExpiredScan newEpoch newTick]) ∧
      sSusp.clock.authorityValid = false ∧
      leaseStep sSusp (.revalidateEpoch newTick
        { expectedEpoch := newEpoch, quorumAttested := true,
          epochMonotoneProof := true, drainCompleted := true }) =
        (sReval, .ok newEpoch, [.epochRevalidated newEpoch newTick]) ∧
      sReval.clock.authorityValid = true ∧
      -- Stale prior-epoch holder still rejected after revalidation!
      (∀ key holder sample s' v effs,
        leaseDom (.authorize key holder c.clock.epoch sample) →
        ¬ leaseStep sReval (.authorize key holder c.clock.epoch sample) = (s', .ok v, effs)) ∧
      -- Fresh lease acquisition in `newEpoch` succeeds cleanly!
      leaseStep sReval (.acquire 0 202 10 { epoch := newEpoch, ticks := newTick }) =
        (sAcq, .ok newEpoch, [.acquired 0 202 newEpoch]) ∧
      (sAcq.slots 0).holder = 202 ∧
      (sAcq.slots 0).leaseEpoch = newEpoch ∧
      (sAcq.slots 0).expiryTick = newTick + 10) := by
  have hmon := same_boot_restart_preserves_deadlines cfg m suffix hmPos hmEq hmFloor
  have hcInv : c.toAbstract.WellFormed := hreach.inv leaseContract_invPreserved
  have hEpMax : c.clock.epoch = c.clock.maxObservedEpoch := hcInv.1.2.2.1
  have hAuthLe : c.clock.lastAuthorizedEpoch ≤ c.clock.maxObservedEpoch := hcInv.1.2.2.2.1
  have hpos : 0 < newEpoch := by have := hcInv.1.2.1; omega
  obtain ⟨sSusp, htickStep, hAuthFalse, _, _, _, _, hRevalAll⟩ :=
    lease_no_stale_holder_after_epoch_invalidation c.toAbstract hreach newEpoch newTick hgt htick
  have hSuspEq : sSusp.clock =
      { epoch := newEpoch, lastAuthorizedEpoch := c.clock.lastAuthorizedEpoch,
        maxObservedEpoch := newEpoch, lastSample := { epoch := newEpoch, ticks := newTick },
        authorityValid := false, totalTicksInBoot := 0, stallCount := 0 } := by
    unfold leaseStep at htickStep
    have hnz : (newEpoch == 0) = false := by simp; omega
    have hnrb1 : ¬ (newEpoch < c.clock.maxObservedEpoch) := by omega
    have hnrb2 : ¬ (newEpoch < c.clock.epoch) := by omega
    have hneB : (newEpoch == c.clock.epoch) = false := by simp; omega
    have hcs : clockStep c.toAbstract.clock { epoch := newEpoch, ticks := newTick } =
        .ok ({ epoch := newEpoch, lastAuthorizedEpoch := c.clock.lastAuthorizedEpoch,
               maxObservedEpoch := newEpoch, lastSample := { epoch := newEpoch, ticks := newTick },
               authorityValid := false, totalTicksInBoot := 0, stallCount := 0 },
             .epochChanged c.clock.epoch newEpoch) := by
      unfold clockStep ConcreteLeaseState.toAbstract; simp [hnz, hnrb1, hnrb2, hneB]
    simp only [hcs, Prod.mk.injEq] at htickStep
    rw [← htickStep.1]
  have hrevStep :
      leaseStep sSusp (.revalidateEpoch newTick
        { expectedEpoch := newEpoch, quorumAttested := true,
          epochMonotoneProof := true, drainCompleted := true }) =
      ({ sSusp.clearAllSlots with
         clock := { epoch := newEpoch, lastAuthorizedEpoch := newEpoch,
                    maxObservedEpoch := newEpoch, lastSample := { epoch := newEpoch, ticks := newTick },
                    authorityValid := true, totalTicksInBoot := 0, stallCount := 1 } },
       .ok newEpoch, [.epochRevalidated newEpoch newTick]) := by
    unfold leaseStep
    rw [hSuspEq]
    have hposB : decide (0 < newEpoch) = true := decide_eq_true hpos
    have hgtAuthB : decide (c.clock.lastAuthorizedEpoch < newEpoch) = true := decide_eq_true (by omega)
    have hnz : (newEpoch == 0) = false := by simp; omega
    simp [clockRevalidateEpoch, clockStep, hposB, hgtAuthB, hnz]
  let sReval : LeaseState :=
    { sSusp.clearAllSlots with
      clock := { epoch := newEpoch, lastAuthorizedEpoch := newEpoch,
                 maxObservedEpoch := newEpoch, lastSample := { epoch := newEpoch, ticks := newTick },
                 authorityValid := true, totalTicksInBoot := 0, stallCount := 1 } }
  have ⟨_, _, hNoStale⟩ := hRevalAll newTick
    { expectedEpoch := newEpoch, quorumAttested := true,
      epochMonotoneProof := true, drainCompleted := true }
    sReval newEpoch [.epochRevalidated newEpoch newTick] hrevStep
  have hAcqStep :
      leaseStep sReval (.acquire 0 202 10 { epoch := newEpoch, ticks := newTick }) =
      ({ sReval.setSlot 0 { holder := 202, leaseEpoch := newEpoch,
                            expiryTick := newTick + 10, expiryNotified := false } with
         clock := { epoch := newEpoch, lastAuthorizedEpoch := newEpoch,
                    maxObservedEpoch := newEpoch, lastSample := { epoch := newEpoch, ticks := newTick },
                    authorityValid := true, totalTicksInBoot := 0, stallCount := 2 } },
       .ok newEpoch, [.acquired 0 202 newEpoch]) := by
    have hnz : (newEpoch == 0) = false := by simp; omega
    unfold leaseStep
    simp [sReval, LeaseState.clearAllSlots, LeaseSlot.empty, clockStep, hnz]
  refine ⟨⟨deserializeLeaseState_serializeLeaseState c, hmon.2⟩,
          sSusp, sReval, _, htickStep, hAuthFalse, hrevStep, rfl, ?_, hAcqStep, rfl, rfl, rfl⟩
  intro key holder sample s' v effs hdomAuth
  exact hNoStale key holder c.clock.epoch sample s' v effs hdomAuth

/-! ============================================================================
    6. Concrete Negative Refutations (`¬ ...`)
    ============================================================================ -/

/-- Concrete reachable state where holder `101` holds key `0` in epoch `1` with
    `expiryTick = 15` (acquired at tick `10` with `ttl = 5`). -/
def stateHeldAt10Ttl5 : LeaseState :=
  (leaseStep LeaseState.init (.acquire 0 101 5 { epoch := 1, ticks := 10 })).1

private theorem stateHeldAt10Ttl5_eq :
    stateHeldAt10Ttl5 =
      { clock := { epoch := 1, lastAuthorizedEpoch := 1, maxObservedEpoch := 1,
                   lastSample := { epoch := 1, ticks := 10 },
                   authorityValid := true, totalTicksInBoot := 10, stallCount := 0 }
        slots := (LeaseState.init.setSlot 0
          { holder := 101, leaseEpoch := 1, expiryTick := 15, expiryNotified := false }).slots } := rfl

theorem stateHeldAt10Ttl5_reachable : Reachable leaseContract stateHeldAt10Ttl5 := by
  refine ⟨LeaseState.init, rfl,
          ReachableFrom.step (i := .acquire 0 101 5 { epoch := 1, ticks := 10 })
            (out := .ok 1) (effs := [.acquired 0 101 1])
            (ReachableFrom.refl _) ?_ rfl⟩
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- **Negative Refutation 1 (`neg_authorize_at_exact_expiry_rejected`):**
    Proves `¬ (∃ s' v effs, ...)` for `authorize` at the EXACT expiry boundary
    `clock_tick == lease_expiry_tick` (`tick = 15 == 10 + 5`)! -/
theorem neg_authorize_at_exact_expiry_rejected :
    ¬ (∃ s' v effs,
      leaseContract.step stateHeldAt10Ttl5
        (.authorize 0 101 1 { epoch := 1, ticks := 15 }) s' (.ok v) effs) := by
  rintro ⟨s', v, effs, hstep⟩
  exact (lease_no_stale_holder_after_expiry stateHeldAt10Ttl5 stateHeldAt10Ttl5_reachable
    0 101 1 { epoch := 1, ticks := 15 }
    ⟨by decide, by decide, by decide, by decide, by decide⟩
    (by decide)).1 s' v effs hstep

/-- **Negative Refutation 2 (`neg_stale_holder_after_reboot_rejected`):**
    Proves `¬ (∃ s' v effs, ...)` for the prior-epoch holder `(101, epoch=1)` BOTH
    immediately after host reboot to `epoch = 2` (while suspended) AND after explicit
    `revalidateEpoch` completes in `epoch = 2`! -/
theorem neg_stale_holder_after_reboot_rejected :
    let sReboot := (leaseStep stateHeldAt10Ttl5 (.tickClock { epoch := 2, ticks := 0 })).1
    let sReval  := (leaseStep sReboot (.revalidateEpoch 0
      { expectedEpoch := 2, quorumAttested := true,
        epochMonotoneProof := true, drainCompleted := true })).1
    (¬ ∃ s' v effs,
      leaseContract.step sReboot (.authorize 0 101 1 { epoch := 2, ticks := 0 }) s' (.ok v) effs) ∧
    (¬ ∃ s' v effs,
      leaseContract.step sReval (.authorize 0 101 1 { epoch := 2, ticks := 0 }) s' (.ok v) effs) ∧
    (¬ ∃ s' v effs,
      leaseContract.step sReval (.authorize 0 101 2 { epoch := 2, ticks := 0 }) s' (.ok v) effs) := by
  dsimp only
  have hReb : (leaseStep stateHeldAt10Ttl5 (.tickClock { epoch := 2, ticks := 0 })).1 =
      { stateHeldAt10Ttl5 with
        clock := { epoch := 2, lastAuthorizedEpoch := 1, maxObservedEpoch := 2,
                   lastSample := { epoch := 2, ticks := 0 },
                   authorityValid := false, totalTicksInBoot := 0, stallCount := 0 } } := rfl
  have hRev : (leaseStep (leaseStep stateHeldAt10Ttl5 (.tickClock { epoch := 2, ticks := 0 })).1
      (.revalidateEpoch 0 { expectedEpoch := 2, quorumAttested := true,
                            epochMonotoneProof := true, drainCompleted := true })).1 =
      { clock := { epoch := 2, lastAuthorizedEpoch := 2, maxObservedEpoch := 2,
                   lastSample := { epoch := 2, ticks := 0 },
                   authorityValid := true, totalTicksInBoot := 0, stallCount := 1 }
        slots := fun _ => LeaseSlot.empty } := rfl
  rw [hRev, hReb]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨s', v, effs, hstep⟩
    change leaseStep _ _ = _ at hstep
    simp only [leaseStep, Bool.not_false, ↓reduceIte, Prod.mk.injEq] at hstep
    cases hstep.2.1
  · rintro ⟨s', v, effs, hstep⟩
    change leaseStep _ _ = _ at hstep
    have hrej : leaseStep
        { clock := { epoch := 2, lastAuthorizedEpoch := 2, maxObservedEpoch := 2,
                     lastSample := { epoch := 2, ticks := 0 },
                     authorityValid := true, totalTicksInBoot := 0, stallCount := 1 }
          slots := fun _ => LeaseSlot.empty }
        (.authorize 0 101 1 { epoch := 2, ticks := 0 }) =
        ({ clock := { epoch := 2, lastAuthorizedEpoch := 2, maxObservedEpoch := 2,
                      lastSample := { epoch := 2, ticks := 0 },
                      authorityValid := true, totalTicksInBoot := 0, stallCount := 1 }
           slots := fun _ => LeaseSlot.empty },
         .reject .staleHolderOrEpoch, []) := rfl
    rw [hrej] at hstep
    simp only [Prod.mk.injEq] at hstep
    cases hstep.2.1
  · rintro ⟨s', v, effs, hstep⟩
    change leaseStep _ _ = _ at hstep
    have hrej : leaseStep
        { clock := { epoch := 2, lastAuthorizedEpoch := 2, maxObservedEpoch := 2,
                     lastSample := { epoch := 2, ticks := 0 },
                     authorityValid := true, totalTicksInBoot := 0, stallCount := 1 }
          slots := fun _ => LeaseSlot.empty }
        (.authorize 0 101 2 { epoch := 2, ticks := 0 }) =
        ({ clock := { epoch := 2, lastAuthorizedEpoch := 2, maxObservedEpoch := 2,
                      lastSample := { epoch := 2, ticks := 0 },
                      authorityValid := true, totalTicksInBoot := 0, stallCount := 1 }
           slots := fun _ => LeaseSlot.empty },
         .reject .staleHolderOrEpoch, []) := rfl
    rw [hrej] at hstep
    simp only [Prod.mk.injEq] at hstep
    cases hstep.2.1

/-- **Negative Refutation 3 (`neg_same_epoch_regression_rejected`):**
    Proves `¬ (∃ s' v effs, ...)` when a same-epoch clock sample regresses
    (`clock_tick = 9 < last_tick = 10` in epoch `1`), BOTH on `tickClock` and on
    `authorize`, AND verifies `ClockMonitor.clockStep` returns `.error .sameEpochRegression`! -/
theorem neg_same_epoch_regression_rejected :
    clockStep stateHeldAt10Ttl5.clock { epoch := 1, ticks := 9 } = .error .sameEpochRegression ∧
    (¬ ∃ s' v effs,
      leaseContract.step stateHeldAt10Ttl5 (.tickClock { epoch := 1, ticks := 9 }) s' (.ok v) effs) ∧
    (¬ ∃ s' v effs,
      leaseContract.step stateHeldAt10Ttl5
        (.authorize 0 101 1 { epoch := 1, ticks := 9 }) s' (.ok v) effs) := by
  refine ⟨rfl, ?_, ?_⟩
  · rintro ⟨s', v, effs, hstep⟩
    change leaseStep _ _ = _ at hstep
    have h1 : leaseStep stateHeldAt10Ttl5 (.tickClock { epoch := 1, ticks := 9 }) =
        (stateHeldAt10Ttl5, .reject (.clockRejected .sameEpochRegression), []) := rfl
    rw [h1] at hstep
    simp only [Prod.mk.injEq] at hstep
    cases hstep.2.1
  · rintro ⟨s', v, effs, hstep⟩
    change leaseStep _ _ = _ at hstep
    have h2 : leaseStep stateHeldAt10Ttl5 (.authorize 0 101 1 { epoch := 1, ticks := 9 }) =
        (stateHeldAt10Ttl5, .reject (.clockRejected .sameEpochRegression), []) := rfl
    rw [h2] at hstep
    simp only [Prod.mk.injEq] at hstep
    cases hstep.2.1

/-- **Negative Refutation 4 (`neg_pending_progress_not_proved_by_finite_prefix`):**
    Proves that for ANY finite stalled prefix whose `PersistentTemporalMonitor` verdict
    is `.pending`, it is FALSE that every infinite trace extending the prefix satisfies
    `Eventually (response)`! -/
theorem neg_pending_progress_not_proved_by_finite_prefix (n : Nat) :
    let cfg : MonitorConfig :=
      { defaultDeadlineK := 5, maxOpenRequests := 16, maxAllowedStall := 3, rejectActiveReuse := true }
    let m0 := runMonitor cfg (DurableClockState.init 1 10) [.trigger 0 (some 5) none]
    let pref := stalledTicks m0.clock.lastSample n
    (runMonitorFrom cfg m0 pref).guaranteeVerdict = .pending ∧
    ¬ (∀ tr : InfTrace MonitorEvent,
        IsPrefix pref tr →
        Eventually (fun tr' t =>
          (match tr' t with | .response _ _ => true | _ => false) = true) tr) := by
  dsimp only
  have hst := stalled_clock_never_proves_eventually
    { defaultDeadlineK := 5, maxOpenRequests := 16, maxAllowedStall := 3, rejectActiveReuse := true }
    (runMonitor
      { defaultDeadlineK := 5, maxOpenRequests := 16, maxAllowedStall := 3, rejectActiveReuse := true }
      (DurableClockState.init 1 10) [.trigger 0 (some 5) none])
    n (by decide) rfl (by decide) (by decide)
  refine ⟨hst.2.2.2.1 rfl, ?_⟩
  intro hall
  obtain ⟨tr, hpref, hnotEv⟩ := hst.2.2.2.2
  exact hnotEv (hall tr hpref)

/-- **Negative Refutation 5 (`neg_epoch_rollback_resurrection_rejected`):**
    Proves `¬ (∃ s' v effs, ...)` for an attempted `1 -> 2 -> 1` epoch rollback
    (expired-lease resurrection attack!) using the monotonic epoch floor! -/
theorem neg_epoch_rollback_resurrection_rejected :
    let sReboot := (leaseStep stateHeldAt10Ttl5 (.tickClock { epoch := 2, ticks := 0 })).1
    clockStep sReboot.clock { epoch := 1, ticks := 10 } = .error .epochRollback ∧
    (¬ ∃ s' v effs,
      leaseContract.step sReboot (.tickClock { epoch := 1, ticks := 10 }) s' (.ok v) effs) := by
  refine ⟨rfl, ?_⟩
  rintro ⟨s', v, effs, hstep⟩
  change leaseStep _ _ = _ at hstep
  have hrb : leaseStep (leaseStep stateHeldAt10Ttl5 (.tickClock { epoch := 2, ticks := 0 })).1
      (.tickClock { epoch := 1, ticks := 10 }) =
      ((leaseStep stateHeldAt10Ttl5 (.tickClock { epoch := 2, ticks := 0 })).1,
       .reject (.clockRejected .epochRollback), []) := rfl
  rw [hrb] at hstep
  simp only [Prod.mk.injEq] at hstep
  cases hstep.2.1

/-! ============================================================================
    7. Machine-Checked RV64IM Authorization Gate Witness (`leaseAuthRv64Words`)
       19 instructions (76 bytes), zero SYSTEM opcodes, proved against
       `WrelaCore.Isa.Rv64.stepN`!
    ============================================================================ -/

/-- Exact 19-instruction RV64IM authorization gate matching `specs/machines/lease_timer.wrela`:
    Inputs in `IN_BASE[0..8]` (8 x little-endian `U64`):
      `[0] authValid`, `[1] activeHolder`, `[2] activeEpoch`, `[3] expiryTick`,
      `[4] reqHolder`, `[5] reqEpoch`,     `[6] clockEpoch`,  `[7] clockTick`.
    Returns `x10 = 0` (authorized) iff:
      `authValid != 0 ∧ activeHolder != 0 ∧ clockEpoch != 0 ∧ activeHolder == reqHolder ∧
       activeEpoch == reqEpoch ∧ reqEpoch == clockEpoch ∧ clockTick < expiryTick`,
    else `x10 = 1` (rejected, strictly rejecting `clockTick == expiryTick` and `epoch == 0`!). -/
def leaseAuthRv64Instrs : List Instr :=
  [ .LD   .x5  .x10 0#12    --  0 (+0):  x5  := authValid
  , .LD   .x6  .x10 8#12    --  1 (+4):  x6  := activeHolder
  , .LD   .x7  .x10 16#12   --  2 (+8):  x7  := activeEpoch
  , .LD   .x8  .x10 24#12   --  3 (+12): x8  := expiryTick
  , .LD   .x28 .x10 32#12   --  4 (+16): x28 := reqHolder
  , .LD   .x29 .x10 40#12   --  5 (+20): x29 := reqEpoch
  , .LD   .x30 .x10 48#12   --  6 (+24): x30 := clockEpoch
  , .LD   .x31 .x10 56#12   --  7 (+28): x31 := clockTick
  , .BEQ  .x5  .x0  36#13   --  8 (+32): if authValid == 0 -> reject (+68)
  , .BEQ  .x6  .x0  32#13   --  9 (+36): if activeHolder == 0 -> reject (+68)
  , .BEQ  .x30 .x0  28#13   -- 10 (+40): if clockEpoch == 0 -> reject (+68)
  , .BNE  .x6  .x28 24#13   -- 11 (+44): if activeHolder != reqHolder -> reject (+68)
  , .BNE  .x7  .x29 20#13   -- 12 (+48): if activeEpoch != reqEpoch -> reject (+68)
  , .BNE  .x29 .x30 16#13   -- 13 (+52): if reqEpoch != clockEpoch -> reject (+68)
  , .BGEU .x31 .x8  12#13   -- 14 (+56): if clockTick >= expiryTick -> reject (+68)
  , .ADDI .x10 .x0  0#12    -- 15 (+60): x10 := 0 (ACCEPT)
  , .JALR .x0  .x1  0#12    -- 16 (+64): return to HALT_ADDR
  , .ADDI .x10 .x0  1#12    -- 17 (+68): x10 := 1 (REJECT)
  , .JALR .x0  .x1  0#12    -- 18 (+72): return to HALT_ADDR
  ]

/-- Raw 32-bit machine-code words of the RV64IM lease authorization gate (76 bytes). -/
def leaseAuthRv64Words : List InstWord :=
  leaseAuthRv64Instrs.map encode

/-- Pure mathematical authorization decision predicate matched by both RV64IM and Wasm.
    Explicitly requires `clockEpoch != 0#64` (which alongside `activeEpoch == reqEpoch`
    and `reqEpoch == clockEpoch` rejects `clockEpoch = 0`, `reqEpoch = 0`, and `activeEpoch = 0`). -/
def leaseAuthSpecOk (authValid activeHolder activeEpoch expiryTick
    reqHolder reqEpoch clockEpoch clockTick : Word) : Bool :=
  (authValid != 0#64) &&
  (activeHolder != 0#64) &&
  (clockEpoch != 0#64) &&
  (activeHolder == reqHolder) &&
  (activeEpoch == reqEpoch) &&
  (reqEpoch == clockEpoch) &&
  BitVec.ult clockTick expiryTick

private theorem bv64_eq_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a == BitVec.ofNat 64 b) = true ↔ a = b := by
  constructor
  · intro h
    have heq : BitVec.ofNat 64 a = BitVec.ofNat 64 b := beq_iff_eq.mp h
    have hnat : (BitVec.ofNat 64 a).toNat = (BitVec.ofNat 64 b).toNat := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hnat
    exact hnat
  · intro h; subst h; simp

private theorem bv64_ne_zero_iff {a : Nat} (ha : a < 2 ^ 64) :
    (BitVec.ofNat 64 a != 0#64) = true ↔ 0 < a := by
  constructor
  · intro h
    have hne : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 0 := bne_iff_ne.mp h
    cases a with
    | zero => exact False.elim (hne rfl)
    | succ _ => exact Nat.succ_pos _
  · intro hpos
    rw [bne_iff_ne]
    intro heq
    have hnat : (BitVec.ofNat 64 a).toNat = (0#64 : Word).toNat := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha] at hnat
    omega

private theorem bv64_ult_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ult (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = true ↔ a < b := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, decide_eq_true_eq]

/-- **Spec-to-Binary Bridge Lemma (`leaseAccept_authorize_iff_leaseAuthSpecOk`):**
    Links `leaseAccept s (.authorize key reqHolder reqEpoch sample)` directly to
    `leaseAuthSpecOk ... = true` under `s.WellFormed`, `leaseDom`, same-epoch sample,
    non-regressing clock tick, and 64-bit word bounds (`< 2^64`). -/
theorem leaseAccept_authorize_iff_leaseAuthSpecOk
    (s : LeaseState) (key reqHolder reqEpoch : Nat) (sample : ClockSample)
    (hWf : s.WellFormed)
    (hdom : leaseDom (.authorize key reqHolder reqEpoch sample))
    (hEp : sample.epoch = s.clock.epoch)
    (hMono : s.clock.lastSample.ticks ≤ sample.ticks)
    (hSlotH : (s.slots key).holder < 2 ^ 64)
    (hSlotEp : (s.slots key).leaseEpoch < 2 ^ 64)
    (hSlotExp : (s.slots key).expiryTick < 2 ^ 64)
    (hReqH : reqHolder < 2 ^ 64)
    (hReqEp : reqEpoch < 2 ^ 64)
    (hClkEp : sample.epoch < 2 ^ 64) :
    leaseAccept s (.authorize key reqHolder reqEpoch sample) ↔
      leaseAuthSpecOk
        (if s.clock.authorityValid then 1#64 else 0#64)
        (BitVec.ofNat 64 (s.slots key).holder)
        (BitVec.ofNat 64 (s.slots key).leaseEpoch)
        (BitVec.ofNat 64 (s.slots key).expiryTick)
        (BitVec.ofNat 64 reqHolder)
        (BitVec.ofNat 64 reqEpoch)
        (BitVec.ofNat 64 sample.epoch)
        (BitVec.ofNat 64 sample.ticks) = true := by
  have hTicksLt : sample.ticks < 2 ^ 64 := by
    have := hdom.2.2.2.2
    unfold MAX_CLOCK_TICK at this
    omega
  unfold leaseAccept leaseAuthSpecOk
  simp only [Bool.and_eq_true]
  constructor
  · rintro ⟨hAuth, _, _, hH, hLEp, hREp, hUlt⟩
    have hAuthW : ((if s.clock.authorityValid then 1#64 else 0#64) != 0#64) = true := by
      simp [hAuth]
    have hHolPos : 0 < (s.slots key).holder := by rw [hH]; exact hdom.2.1
    have hEpPos : 0 < sample.epoch := by rw [hEp]; exact hWf.1.2.1
    exact ⟨⟨⟨⟨⟨⟨hAuthW, (bv64_ne_zero_iff hSlotH).mpr hHolPos⟩,
              (bv64_ne_zero_iff hClkEp).mpr hEpPos⟩,
            (bv64_eq_iff hSlotH hReqH).mpr hH⟩,
          (bv64_eq_iff hSlotEp hReqEp).mpr hLEp⟩,
        (bv64_eq_iff hReqEp hClkEp).mpr hREp⟩,
      (bv64_ult_iff hTicksLt hSlotExp).mpr hUlt⟩
  · rintro ⟨⟨⟨⟨⟨⟨hAuthW, _⟩, _⟩, hH⟩, hLEp⟩, hREp⟩, hUlt⟩
    have hAuth : s.clock.authorityValid = true := by
      cases hb : s.clock.authorityValid with
      | true => rfl
      | false => rw [hb] at hAuthW; simp at hAuthW
    exact ⟨hAuth, hEp, hMono,
           (bv64_eq_iff hSlotH hReqH).mp hH,
           (bv64_eq_iff hSlotEp hReqEp).mp hLEp,
           (bv64_eq_iff hReqEp hClkEp).mp hREp,
           (bv64_ult_iff hTicksLt hSlotExp).mp hUlt⟩

/-- Initial RV64IM `MachineState` for executing `leaseAuthRv64Words` on 8 input `Word`s at `IN_BASE`. -/
def initLeaseAuthRv64 (inputs : List Word) : MachineState :=
  { pc   := CODE_BASE
    regs := fun r =>
      match r with
      | .x1  => HALT_ADDR
      | .x2  => 0x4000fff0#64
      | .x10 => IN_BASE
      | _    => 0#64
    mem  := initMemWords IN_BASE inputs
    code := loadWords CODE_BASE leaseAuthRv64Words
    cost := CostVec.zero }

section Rv64LeaseAuthProof

private inductive RStepReg (s : MachineState) (rd : Reg) (v pc' : Word) : Prop where
  | mk (s' : MachineState) (hstep : step s = some s') (hpc : s'.pc = pc')
       (hcode : s'.code = s.code) (hmem : s'.mem = s.mem)
       (hreg : ∀ r, s'.getReg r = if r = rd then v else s.getReg r)

private inductive RStepPC (s : MachineState) (pc' : Word) : Prop where
  | mk (s' : MachineState) (hstep : step s = some s') (hpc : s'.pc = pc')
       (hcode : s'.code = s.code) (hmem : s'.mem = s.mem)
       (hreg : ∀ r, s'.getReg r = s.getReg r)

private theorem mk_rstep_reg {s : MachineState} {rd : Reg} {v pc' : Word} {c : CostVec}
    (hstep : step s = some (((s.setReg rd v).setPC pc').addCost c)) (hrd : rd ≠ .x0) :
    RStepReg s rd v pc' :=
  ⟨_, hstep, rfl, by simp, by simp, fun r => by by_cases h : r = rd <;> simp [h, hrd]⟩

private theorem mk_rstep_pc {s : MachineState} {pc' : Word} {c : CostVec}
    (hstep : step s = some ((s.setPC pc').addCost c)) : RStepPC s pc' :=
  ⟨_, hstep, rfl, rfl, rfl, fun _ => rfl⟩

private theorem mk_rstep_ret {s : MachineState} {pc' : Word}
    (hstep : step s = some (((s.setReg .x0 (s.pc + 4#64)).setPC pc').addCost { branch := 1 })) :
    RStepPC s pc' :=
  ⟨_, hstep, rfl, by simp, by simp, fun r => by simp⟩

private theorem fetch_lease (k : Nat) (i : Instr)
    (hk : leaseAuthRv64Words[k]? = some (encode i)) (hb : 4 * k < 2 ^ 64) :
    loadWords CODE_BASE leaseAuthRv64Words (CODE_BASE + BitVec.ofNat 64 (4 * k)) = some (encode i) := by
  rw [loadWords_at CODE_BASE leaseAuthRv64Words k hb, hk]

/-- Finish the 2-instruction reject epilogue (`+68: ADDI x10, x0, 1; +72: JALR x0, x1, 0`). -/
private theorem finish_reject (s : MachineState)
    (hcode : s.code = loadWords CODE_BASE leaseAuthRv64Words)
    (hpc : s.pc = CODE_BASE + 68#64) (hx1 : s.getReg .x1 = HALT_ADDR) :
    ∃ sf, stepN 2 s = some sf ∧ sf.pc = HALT_ADDR ∧ sf.getReg .x10 = 1#64 := by
  obtain ⟨s1, hs1, hpc1, hcode1, _, hreg1⟩ := mk_rstep_reg (by
    have hf : s.code s.pc = some (encode (.ADDI .x10 .x0 1#12)) := by
      rw [hcode, hpc]; exact fetch_lease 17 (.ADDI .x10 .x0 1#12) rfl (by decide)
    have hst := step_ADDI s .x10 .x0 1#12 hf
    rw [hpc] at hst
    simpa [show (CODE_BASE + 68#64) + 4#64 = CODE_BASE + 72#64 by decide,
           show s.getReg .x0 + BitVec.signExtend 64 1#12 = 1#64 by simp] using hst) (by decide)
  rw [hcode] at hcode1
  obtain ⟨s2, hs2, hpc2, _, _, hreg2⟩ := mk_rstep_ret (by
    have hf : s1.code s1.pc = some (encode (.JALR .x0 .x1 0#12)) := by
      rw [hcode1, hpc1]; exact fetch_lease 18 (.JALR .x0 .x1 0#12) rfl (by decide)
    have hx1' : s1.getReg .x1 = HALT_ADDR := by rw [hreg1]; simp [hx1]
    have hst := step_JALR s1 .x0 .x1 0#12 hf (by rw [hx1']; decide)
    rw [hx1'] at hst
    simpa [show (HALT_ADDR + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64 = HALT_ADDR by decide] using hst)
  refine ⟨s2, ?_, hpc2, by rw [hreg2, hreg1]; rfl⟩
  rw [stepN_cons 1 s s1 hs1, stepN_cons 0 s1 s2 hs2]; rfl

private theorem eq_false_of_bne_true {a b : Word} (h : (a != b) = true) : (a == b) = false := by
  cases heq : (a == b) with
  | false => rfl
  | true => simp [bne, heq] at h

private theorem eq_true_of_bne_false {a b : Word} (h : (a != b) = false) : (a == b) = true := by
  cases heq : (a == b) with
  | true => rfl
  | false => simp [bne, heq] at h

/-- **Flagship RV64IM Witness Theorem (`lease_auth_rv64_exact`):**
    For ALL 8 `BitVec 64` input words, executing `leaseAuthRv64Words` from `CODE_BASE`
    halts cleanly at `HALT_ADDR` in `steps ≤ 17` steps with:
    `sf.getReg .x10 = if leaseAuthSpecOk ... then 0#64 else 1#64`! -/
theorem lease_auth_rv64_exact
    (authValid activeHolder activeEpoch expiryTick reqHolder reqEpoch clockEpoch clockTick : Word) :
    ∃ steps sf,
      steps ≤ 17 ∧
      stepN steps (initLeaseAuthRv64
        [authValid, activeHolder, activeEpoch, expiryTick, reqHolder, reqEpoch, clockEpoch, clockTick]) = some sf ∧
      sf.pc = HALT_ADDR ∧
      sf.getReg .x10 =
        (if leaseAuthSpecOk authValid activeHolder activeEpoch expiryTick
              reqHolder reqEpoch clockEpoch clockTick then 0#64 else 1#64) := by
  let inputs : List Word :=
    [authValid, activeHolder, activeEpoch, expiryTick, reqHolder, reqEpoch, clockEpoch, clockTick]
  let s0 := initLeaseAuthRv64 inputs
  have hcode0 : s0.code = loadWords CODE_BASE leaseAuthRv64Words := rfl
  have hpc0 : s0.pc = CODE_BASE := rfl
  have hmem0 : s0.mem = initMemWords IN_BASE inputs := rfl
  have hLd : ∀ (k : Nat) (hk : k < 8) (imm : BitVec 12),
      BitVec.signExtend 64 imm = BitVec.ofNat 64 (8 * k) →
      readDword (initMemWords IN_BASE inputs) (IN_BASE + BitVec.signExtend 64 imm) =
        inputs.getD k 0#64 := by
    intro k hk imm himm
    rw [himm]
    have h := readDword_initMemWords IN_BASE inputs k (by simp [inputs]; omega) (by simp [inputs])
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show k < inputs.length by simp [inputs]; omega)] using h
  -- 8 loads: inst 0..7
  obtain ⟨s1, hs1, hpc1, hcode1, hmem1, hreg1⟩ := mk_rstep_reg (by
    have hf : s0.code s0.pc = some (encode (.LD .x5 .x10 0#12)) := by
      rw [hcode0, hpc0]; simpa using fetch_lease 0 (.LD .x5 .x10 0#12) rfl (by decide)
    have hx10 : s0.getReg .x10 = IN_BASE := rfl
    have hst := step_LD s0 .x5 .x10 0#12 hf (by rw [hx10]; decide)
    rw [hpc0, hmem0, hx10, hLd 0 (by decide) 0#12 (by decide)] at hst
    exact hst) (by decide)
  rw [hcode0] at hcode1; rw [hmem0] at hmem1
  obtain ⟨s2, hs2, hpc2, hcode2, hmem2, hreg2⟩ := mk_rstep_reg (by
    have hf : s1.code s1.pc = some (encode (.LD .x6 .x10 8#12)) := by
      rw [hcode1, hpc1]; exact fetch_lease 1 (.LD .x6 .x10 8#12) rfl (by decide)
    have hx10 : s1.getReg .x10 = IN_BASE := by rw [hreg1]; rfl
    have hst := step_LD s1 .x6 .x10 8#12 hf (by rw [hx10]; decide)
    rw [hpc1, hmem1, hx10, hLd 1 (by decide) 8#12 (by decide)] at hst
    simpa [show (CODE_BASE + 4#64) + 4#64 = CODE_BASE + 8#64 by decide] using hst) (by decide)
  rw [hcode1] at hcode2; rw [hmem1] at hmem2
  obtain ⟨s3, hs3, hpc3, hcode3, hmem3, hreg3⟩ := mk_rstep_reg (by
    have hf : s2.code s2.pc = some (encode (.LD .x7 .x10 16#12)) := by
      rw [hcode2, hpc2]; exact fetch_lease 2 (.LD .x7 .x10 16#12) rfl (by decide)
    have hx10 : s2.getReg .x10 = IN_BASE := by rw [hreg2]; simp [hreg1]; rfl
    have hst := step_LD s2 .x7 .x10 16#12 hf (by rw [hx10]; decide)
    rw [hpc2, hmem2, hx10, hLd 2 (by decide) 16#12 (by decide)] at hst
    simpa [show (CODE_BASE + 8#64) + 4#64 = CODE_BASE + 12#64 by decide] using hst) (by decide)
  rw [hcode2] at hcode3; rw [hmem2] at hmem3
  obtain ⟨s4, hs4, hpc4, hcode4, hmem4, hreg4⟩ := mk_rstep_reg (by
    have hf : s3.code s3.pc = some (encode (.LD .x8 .x10 24#12)) := by
      rw [hcode3, hpc3]; exact fetch_lease 3 (.LD .x8 .x10 24#12) rfl (by decide)
    have hx10 : s3.getReg .x10 = IN_BASE := by rw [hreg3]; simp [hreg2, hreg1]; rfl
    have hst := step_LD s3 .x8 .x10 24#12 hf (by rw [hx10]; decide)
    rw [hpc3, hmem3, hx10, hLd 3 (by decide) 24#12 (by decide)] at hst
    simpa [show (CODE_BASE + 12#64) + 4#64 = CODE_BASE + 16#64 by decide] using hst) (by decide)
  rw [hcode3] at hcode4; rw [hmem3] at hmem4
  obtain ⟨s5, hs5, hpc5, hcode5, hmem5, hreg5⟩ := mk_rstep_reg (by
    have hf : s4.code s4.pc = some (encode (.LD .x28 .x10 32#12)) := by
      rw [hcode4, hpc4]; exact fetch_lease 4 (.LD .x28 .x10 32#12) rfl (by decide)
    have hx10 : s4.getReg .x10 = IN_BASE := by rw [hreg4]; simp [hreg3, hreg2, hreg1]; rfl
    have hst := step_LD s4 .x28 .x10 32#12 hf (by rw [hx10]; decide)
    rw [hpc4, hmem4, hx10, hLd 4 (by decide) 32#12 (by decide)] at hst
    simpa [show (CODE_BASE + 16#64) + 4#64 = CODE_BASE + 20#64 by decide] using hst) (by decide)
  rw [hcode4] at hcode5; rw [hmem4] at hmem5
  obtain ⟨s6, hs6, hpc6, hcode6, hmem6, hreg6⟩ := mk_rstep_reg (by
    have hf : s5.code s5.pc = some (encode (.LD .x29 .x10 40#12)) := by
      rw [hcode5, hpc5]; exact fetch_lease 5 (.LD .x29 .x10 40#12) rfl (by decide)
    have hx10 : s5.getReg .x10 = IN_BASE := by rw [hreg5]; simp [hreg4, hreg3, hreg2, hreg1]; rfl
    have hst := step_LD s5 .x29 .x10 40#12 hf (by rw [hx10]; decide)
    rw [hpc5, hmem5, hx10, hLd 5 (by decide) 40#12 (by decide)] at hst
    simpa [show (CODE_BASE + 20#64) + 4#64 = CODE_BASE + 24#64 by decide] using hst) (by decide)
  rw [hcode5] at hcode6; rw [hmem5] at hmem6
  obtain ⟨s7, hs7, hpc7, hcode7, hmem7, hreg7⟩ := mk_rstep_reg (by
    have hf : s6.code s6.pc = some (encode (.LD .x30 .x10 48#12)) := by
      rw [hcode6, hpc6]; exact fetch_lease 6 (.LD .x30 .x10 48#12) rfl (by decide)
    have hx10 : s6.getReg .x10 = IN_BASE := by rw [hreg6]; simp [hreg5, hreg4, hreg3, hreg2, hreg1]; rfl
    have hst := step_LD s6 .x30 .x10 48#12 hf (by rw [hx10]; decide)
    rw [hpc6, hmem6, hx10, hLd 6 (by decide) 48#12 (by decide)] at hst
    simpa [show (CODE_BASE + 24#64) + 4#64 = CODE_BASE + 28#64 by decide] using hst) (by decide)
  rw [hcode6] at hcode7; rw [hmem6] at hmem7
  obtain ⟨s8, hs8, hpc8, hcode8, _, hreg8⟩ := mk_rstep_reg (by
    have hf : s7.code s7.pc = some (encode (.LD .x31 .x10 56#12)) := by
      rw [hcode7, hpc7]; exact fetch_lease 7 (.LD .x31 .x10 56#12) rfl (by decide)
    have hx10 : s7.getReg .x10 = IN_BASE := by rw [hreg7]; simp [hreg6, hreg5, hreg4, hreg3, hreg2, hreg1]; rfl
    have hst := step_LD s7 .x31 .x10 56#12 hf (by rw [hx10]; decide)
    rw [hpc7, hmem7, hx10, hLd 7 (by decide) 56#12 (by decide)] at hst
    simpa [show (CODE_BASE + 28#64) + 4#64 = CODE_BASE + 32#64 by decide] using hst) (by decide)
  rw [hcode7] at hcode8
  -- Register values at s8
  have hx1_8  : s8.getReg .x1  = HALT_ADDR    := by rw [hreg8]; simp [hreg7, hreg6, hreg5, hreg4, hreg3, hreg2, hreg1]; rfl
  have hx5_8  : s8.getReg .x5  = authValid    := by rw [hreg8]; simp [hreg7, hreg6, hreg5, hreg4, hreg3, hreg2, hreg1, inputs]
  have hx6_8  : s8.getReg .x6  = activeHolder := by rw [hreg8]; simp [hreg7, hreg6, hreg5, hreg4, hreg3, hreg2, inputs]
  have hx7_8  : s8.getReg .x7  = activeEpoch  := by rw [hreg8]; simp [hreg7, hreg6, hreg5, hreg4, hreg3, inputs]
  have hx8_8  : s8.getReg .x8  = expiryTick   := by rw [hreg8]; simp [hreg7, hreg6, hreg5, hreg4, inputs]
  have hx28_8 : s8.getReg .x28 = reqHolder    := by rw [hreg8]; simp [hreg7, hreg6, hreg5, inputs]
  have hx29_8 : s8.getReg .x29 = reqEpoch     := by rw [hreg8]; simp [hreg7, hreg6, inputs]
  have hx30_8 : s8.getReg .x30 = clockEpoch   := by rw [hreg8]; simp [hreg7, inputs]
  have hx31_8 : s8.getReg .x31 = clockTick    := by rw [hreg8]; simp [inputs]
  -- Helper chain from s0 to s8 (8 steps)
  have h8 : ∀ k sf, stepN k s8 = some sf → stepN (8 + k) s0 = some sf := by
    intro k sf hsk
    rw [show 8 + k = k + 8 by omega]
    rw [stepN_cons (k + 7) s0 s1 hs1, stepN_cons (k + 6) s1 s2 hs2,
        stepN_cons (k + 5) s2 s3 hs3, stepN_cons (k + 4) s3 s4 hs4,
        stepN_cons (k + 3) s4 s5 hs5, stepN_cons (k + 2) s5 s6 hs6,
        stepN_cons (k + 1) s6 s7 hs7, stepN_cons k s7 s8 hs8]
    exact hsk
  -- Inst 8: BEQ x5, x0, 36
  by_cases hAuthZ : (authValid == 0#64) = true
  · obtain ⟨s9, hs9, hpc9, hcode9, _, hreg9⟩ := mk_rstep_pc (by
      have hf : s8.code s8.pc = some (encode (.BEQ .x5 .x0 36#13)) := by
        rw [hcode8, hpc8]; exact fetch_lease 8 (.BEQ .x5 .x0 36#13) rfl (by decide)
      have hst := step_BEQ s8 .x5 .x0 36#13 hf rfl (fun _ => by rw [hpc8]; decide)
      rw [hx5_8, show s8.getReg .x0 = 0#64 by simp, hAuthZ, hpc8] at hst
      simpa [show (CODE_BASE + 32#64) + BitVec.signExtend 64 36#13 = CODE_BASE + 68#64 by decide] using hst)
    rw [hcode8] at hcode9
    obtain ⟨sf, hsf, hpcf, hx10f⟩ := finish_reject s9 hcode9 hpc9 (by rw [hreg9, hx1_8])
    refine ⟨11, sf, by decide, h8 3 sf (by rw [stepN_cons 2 s8 s9 hs9]; exact hsf), hpcf, ?_⟩
    have hne : (authValid != 0#64) = false := by simp [bne, hAuthZ]
    simp [leaseAuthSpecOk, hne, hx10f]
  · have hAuthNZ : (authValid == 0#64) = false := Bool.eq_false_iff.mpr hAuthZ
    obtain ⟨s9, hs9, hpc9, hcode9, _, hreg9⟩ := mk_rstep_pc (by
      have hf : s8.code s8.pc = some (encode (.BEQ .x5 .x0 36#13)) := by
        rw [hcode8, hpc8]; exact fetch_lease 8 (.BEQ .x5 .x0 36#13) rfl (by decide)
      have hst := step_BEQ s8 .x5 .x0 36#13 hf rfl (fun _ => by rw [hpc8]; decide)
      rw [hx5_8, show s8.getReg .x0 = 0#64 by simp, hAuthNZ, hpc8] at hst
      simpa [show (CODE_BASE + 32#64) + 4#64 = CODE_BASE + 36#64 by decide] using hst)
    rw [hcode8] at hcode9
    -- Inst 9: BEQ x6, x0, 32
    by_cases hHolZ : (activeHolder == 0#64) = true
    · obtain ⟨s10, hs10, hpc10, hcode10, _, hreg10⟩ := mk_rstep_pc (by
        have hf : s9.code s9.pc = some (encode (.BEQ .x6 .x0 32#13)) := by
          rw [hcode9, hpc9]; exact fetch_lease 9 (.BEQ .x6 .x0 32#13) rfl (by decide)
        have hst := step_BEQ s9 .x6 .x0 32#13 hf rfl (fun _ => by rw [hpc9]; decide)
        simp only [hreg9, hx6_8, show s8.getReg .x0 = 0#64 by simp, hHolZ, hpc9] at hst
        simpa [show (CODE_BASE + 36#64) + BitVec.signExtend 64 32#13 = CODE_BASE + 68#64 by decide] using hst)
      rw [hcode9] at hcode10
      obtain ⟨sf, hsf, hpcf, hx10f⟩ := finish_reject s10 hcode10 hpc10 (by rw [hreg10, hreg9, hx1_8])
      refine ⟨12, sf, by decide, h8 4 sf (by rw [stepN_cons 3 s8 s9 hs9, stepN_cons 2 s9 s10 hs10]; exact hsf), hpcf, ?_⟩
      have hne : (activeHolder != 0#64) = false := by simp [bne, hHolZ]
      simp [leaseAuthSpecOk, hne, hx10f]
    · have hHolNZ : (activeHolder == 0#64) = false := Bool.eq_false_iff.mpr hHolZ
      obtain ⟨s10, hs10, hpc10, hcode10, _, hreg10⟩ := mk_rstep_pc (by
        have hf : s9.code s9.pc = some (encode (.BEQ .x6 .x0 32#13)) := by
          rw [hcode9, hpc9]; exact fetch_lease 9 (.BEQ .x6 .x0 32#13) rfl (by decide)
        have hst := step_BEQ s9 .x6 .x0 32#13 hf rfl (fun _ => by rw [hpc9]; decide)
        simp only [hreg9, hx6_8, show s8.getReg .x0 = 0#64 by simp, hHolNZ, hpc9] at hst
        simpa [show (CODE_BASE + 36#64) + 4#64 = CODE_BASE + 40#64 by decide] using hst)
      rw [hcode9] at hcode10
      -- Inst 10: BEQ x30, x0, 28 (explicitly rejects clockEpoch == 0!)
      by_cases hClkZ : (clockEpoch == 0#64) = true
      · obtain ⟨s11, hs11, hpc11, hcode11, _, hreg11⟩ := mk_rstep_pc (by
          have hf : s10.code s10.pc = some (encode (.BEQ .x30 .x0 28#13)) := by
            rw [hcode10, hpc10]; exact fetch_lease 10 (.BEQ .x30 .x0 28#13) rfl (by decide)
          have hst := step_BEQ s10 .x30 .x0 28#13 hf rfl (fun _ => by rw [hpc10]; decide)
          simp only [hreg10, hreg9, hx30_8, show s8.getReg .x0 = 0#64 by simp, hClkZ, hpc10] at hst
          simpa [show (CODE_BASE + 40#64) + BitVec.signExtend 64 28#13 = CODE_BASE + 68#64 by decide] using hst)
        rw [hcode10] at hcode11
        obtain ⟨sf, hsf, hpcf, hx10f⟩ := finish_reject s11 hcode11 hpc11 (by rw [hreg11, hreg10, hreg9, hx1_8])
        refine ⟨13, sf, by decide, h8 5 sf (by rw [stepN_cons 4 s8 s9 hs9, stepN_cons 3 s9 s10 hs10, stepN_cons 2 s10 s11 hs11]; exact hsf), hpcf, ?_⟩
        have hne : (clockEpoch != 0#64) = false := by simp [bne, hClkZ]
        simp [leaseAuthSpecOk, hne, hx10f]
      · have hClkNZ : (clockEpoch == 0#64) = false := Bool.eq_false_iff.mpr hClkZ
        obtain ⟨s11, hs11, hpc11, hcode11, _, hreg11⟩ := mk_rstep_pc (by
          have hf : s10.code s10.pc = some (encode (.BEQ .x30 .x0 28#13)) := by
            rw [hcode10, hpc10]; exact fetch_lease 10 (.BEQ .x30 .x0 28#13) rfl (by decide)
          have hst := step_BEQ s10 .x30 .x0 28#13 hf rfl (fun _ => by rw [hpc10]; decide)
          simp only [hreg10, hreg9, hx30_8, show s8.getReg .x0 = 0#64 by simp, hClkNZ, hpc10] at hst
          simpa [show (CODE_BASE + 40#64) + 4#64 = CODE_BASE + 44#64 by decide] using hst)
        rw [hcode10] at hcode11
        -- Inst 11: BNE x6, x28, 24
        by_cases hHolNe : (activeHolder != reqHolder) = true
        · obtain ⟨s12, hs12, hpc12, hcode12, _, hreg12⟩ := mk_rstep_pc (by
            have hf : s11.code s11.pc = some (encode (.BNE .x6 .x28 24#13)) := by
              rw [hcode11, hpc11]; exact fetch_lease 11 (.BNE .x6 .x28 24#13) rfl (by decide)
            have hst := step_BNE s11 .x6 .x28 24#13 hf rfl (fun _ => by rw [hpc11]; decide)
            simp only [hreg11, hreg10, hreg9, hx6_8, hx28_8, hHolNe, hpc11] at hst
            simpa [show (CODE_BASE + 44#64) + BitVec.signExtend 64 24#13 = CODE_BASE + 68#64 by decide] using hst)
          rw [hcode11] at hcode12
          obtain ⟨sf, hsf, hpcf, hx10f⟩ := finish_reject s12 hcode12 hpc12 (by rw [hreg12, hreg11, hreg10, hreg9, hx1_8])
          refine ⟨14, sf, by decide, h8 6 sf (by rw [stepN_cons 5 s8 s9 hs9, stepN_cons 4 s9 s10 hs10, stepN_cons 3 s10 s11 hs11, stepN_cons 2 s11 s12 hs12]; exact hsf), hpcf, ?_⟩
          have heqF : (activeHolder == reqHolder) = false := eq_false_of_bne_true hHolNe
          simp [leaseAuthSpecOk, heqF, hx10f]
        · have hHolEqB : (activeHolder != reqHolder) = false := Bool.eq_false_iff.mpr hHolNe
          obtain ⟨s12, hs12, hpc12, hcode12, _, hreg12⟩ := mk_rstep_pc (by
            have hf : s11.code s11.pc = some (encode (.BNE .x6 .x28 24#13)) := by
              rw [hcode11, hpc11]; exact fetch_lease 11 (.BNE .x6 .x28 24#13) rfl (by decide)
            have hst := step_BNE s11 .x6 .x28 24#13 hf rfl (fun _ => by rw [hpc11]; decide)
            simp only [hreg11, hreg10, hreg9, hx6_8, hx28_8, hHolEqB, hpc11] at hst
            simpa [show (CODE_BASE + 44#64) + 4#64 = CODE_BASE + 48#64 by decide] using hst)
          rw [hcode11] at hcode12
          -- Inst 12: BNE x7, x29, 20
          by_cases hEpNe : (activeEpoch != reqEpoch) = true
          · obtain ⟨s13, hs13, hpc13, hcode13, _, hreg13⟩ := mk_rstep_pc (by
              have hf : s12.code s12.pc = some (encode (.BNE .x7 .x29 20#13)) := by
                rw [hcode12, hpc12]; exact fetch_lease 12 (.BNE .x7 .x29 20#13) rfl (by decide)
              have hst := step_BNE s12 .x7 .x29 20#13 hf rfl (fun _ => by rw [hpc12]; decide)
              simp only [hreg12, hreg11, hreg10, hreg9, hx7_8, hx29_8, hEpNe, hpc12] at hst
              simpa [show (CODE_BASE + 48#64) + BitVec.signExtend 64 20#13 = CODE_BASE + 68#64 by decide] using hst)
            rw [hcode12] at hcode13
            obtain ⟨sf, hsf, hpcf, hx10f⟩ := finish_reject s13 hcode13 hpc13 (by rw [hreg13, hreg12, hreg11, hreg10, hreg9, hx1_8])
            refine ⟨15, sf, by decide, h8 7 sf (by rw [stepN_cons 6 s8 s9 hs9, stepN_cons 5 s9 s10 hs10, stepN_cons 4 s10 s11 hs11, stepN_cons 3 s11 s12 hs12, stepN_cons 2 s12 s13 hs13]; exact hsf), hpcf, ?_⟩
            have heqF : (activeEpoch == reqEpoch) = false := eq_false_of_bne_true hEpNe
            simp [leaseAuthSpecOk, heqF, hx10f]
          · have hEpEqB : (activeEpoch != reqEpoch) = false := Bool.eq_false_iff.mpr hEpNe
            obtain ⟨s13, hs13, hpc13, hcode13, _, hreg13⟩ := mk_rstep_pc (by
              have hf : s12.code s12.pc = some (encode (.BNE .x7 .x29 20#13)) := by
                rw [hcode12, hpc12]; exact fetch_lease 12 (.BNE .x7 .x29 20#13) rfl (by decide)
              have hst := step_BNE s12 .x7 .x29 20#13 hf rfl (fun _ => by rw [hpc12]; decide)
              simp only [hreg12, hreg11, hreg10, hreg9, hx7_8, hx29_8, hEpEqB, hpc12] at hst
              simpa [show (CODE_BASE + 48#64) + 4#64 = CODE_BASE + 52#64 by decide] using hst)
            rw [hcode12] at hcode13
            -- Inst 13: BNE x29, x30, 16
            by_cases hClkNe : (reqEpoch != clockEpoch) = true
            · obtain ⟨s14, hs14, hpc14, hcode14, _, hreg14⟩ := mk_rstep_pc (by
                have hf : s13.code s13.pc = some (encode (.BNE .x29 .x30 16#13)) := by
                  rw [hcode13, hpc13]; exact fetch_lease 13 (.BNE .x29 .x30 16#13) rfl (by decide)
                have hst := step_BNE s13 .x29 .x30 16#13 hf rfl (fun _ => by rw [hpc13]; decide)
                simp only [hreg13, hreg12, hreg11, hreg10, hreg9, hx29_8, hx30_8, hClkNe, hpc13] at hst
                simpa [show (CODE_BASE + 52#64) + BitVec.signExtend 64 16#13 = CODE_BASE + 68#64 by decide] using hst)
              rw [hcode13] at hcode14
              obtain ⟨sf, hsf, hpcf, hx10f⟩ := finish_reject s14 hcode14 hpc14 (by rw [hreg14, hreg13, hreg12, hreg11, hreg10, hreg9, hx1_8])
              refine ⟨16, sf, by decide, h8 8 sf (by rw [stepN_cons 7 s8 s9 hs9, stepN_cons 6 s9 s10 hs10, stepN_cons 5 s10 s11 hs11, stepN_cons 4 s11 s12 hs12, stepN_cons 3 s12 s13 hs13, stepN_cons 2 s13 s14 hs14]; exact hsf), hpcf, ?_⟩
              have heqF : (reqEpoch == clockEpoch) = false := eq_false_of_bne_true hClkNe
              simp [leaseAuthSpecOk, heqF, hx10f]
            · have hClkEqB : (reqEpoch != clockEpoch) = false := Bool.eq_false_iff.mpr hClkNe
              obtain ⟨s14, hs14, hpc14, hcode14, _, hreg14⟩ := mk_rstep_pc (by
                have hf : s13.code s13.pc = some (encode (.BNE .x29 .x30 16#13)) := by
                  rw [hcode13, hpc13]; exact fetch_lease 13 (.BNE .x29 .x30 16#13) rfl (by decide)
                have hst := step_BNE s13 .x29 .x30 16#13 hf rfl (fun _ => by rw [hpc13]; decide)
                simp only [hreg13, hreg12, hreg11, hreg10, hreg9, hx29_8, hx30_8, hClkEqB, hpc13] at hst
                simpa [show (CODE_BASE + 52#64) + 4#64 = CODE_BASE + 56#64 by decide] using hst)
              rw [hcode13] at hcode14
              -- Inst 14: BGEU x31, x8, 12
              by_cases hUlt : BitVec.ult clockTick expiryTick = true
              · -- Accept path: inst 15..16
                obtain ⟨s15, hs15, hpc15, hcode15, _, hreg15⟩ := mk_rstep_pc (by
                  have hf : s14.code s14.pc = some (encode (.BGEU .x31 .x8 12#13)) := by
                    rw [hcode14, hpc14]; exact fetch_lease 14 (.BGEU .x31 .x8 12#13) rfl (by decide)
                  have hst := step_BGEU s14 .x31 .x8 12#13 hf rfl (fun _ => by rw [hpc14]; decide)
                  simp only [hreg14, hreg13, hreg12, hreg11, hreg10, hreg9, hx31_8, hx8_8, hUlt, hpc14] at hst
                  simpa [show (CODE_BASE + 56#64) + 4#64 = CODE_BASE + 60#64 by decide] using hst)
                rw [hcode14] at hcode15
                obtain ⟨s16, hs16, hpc16, hcode16, _, hreg16⟩ := mk_rstep_reg (by
                  have hf : s15.code s15.pc = some (encode (.ADDI .x10 .x0 0#12)) := by
                    rw [hcode15, hpc15]; exact fetch_lease 15 (.ADDI .x10 .x0 0#12) rfl (by decide)
                  have hst := step_ADDI s15 .x10 .x0 0#12 hf
                  rw [hpc15] at hst
                  simpa [show (CODE_BASE + 60#64) + 4#64 = CODE_BASE + 64#64 by decide,
                         show s15.getReg .x0 + BitVec.signExtend 64 0#12 = 0#64 by simp] using hst) (by decide)
                rw [hcode15] at hcode16
                obtain ⟨s17, hs17, hpc17, _, _, hreg17⟩ := mk_rstep_ret (by
                  have hf : s16.code s16.pc = some (encode (.JALR .x0 .x1 0#12)) := by
                    rw [hcode16, hpc16]; exact fetch_lease 16 (.JALR .x0 .x1 0#12) rfl (by decide)
                  have hx1' : s16.getReg .x1 = HALT_ADDR := by
                    rw [hreg16]; simp [hreg15, hreg14, hreg13, hreg12, hreg11, hreg10, hreg9, hx1_8]
                  have hst := step_JALR s16 .x0 .x1 0#12 hf (by rw [hx1']; decide)
                  rw [hx1'] at hst
                  simpa [show (HALT_ADDR + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64 = HALT_ADDR by decide] using hst)
                refine ⟨17, s17, by decide, h8 9 s17 (by
                  rw [stepN_cons 8 s8 s9 hs9, stepN_cons 7 s9 s10 hs10, stepN_cons 6 s10 s11 hs11,
                      stepN_cons 5 s11 s12 hs12, stepN_cons 4 s12 s13 hs13, stepN_cons 3 s13 s14 hs14,
                      stepN_cons 2 s14 s15 hs15, stepN_cons 1 s15 s16 hs16, stepN_cons 0 s16 s17 hs17]; rfl), hpc17, ?_⟩
                have hHolEqT : (activeHolder == reqHolder) = true := eq_true_of_bne_false hHolEqB
                have hEpEqT : (activeEpoch == reqEpoch) = true := eq_true_of_bne_false hEpEqB
                have hClkEqT : (reqEpoch == clockEpoch) = true := eq_true_of_bne_false hClkEqB
                have hOk : leaseAuthSpecOk authValid activeHolder activeEpoch expiryTick
                    reqHolder reqEpoch clockEpoch clockTick = true := by
                  unfold leaseAuthSpecOk
                  simp [bne, hAuthNZ, hHolNZ, hClkNZ, hHolEqT, hEpEqT, hClkEqT, hUlt]
                rw [hOk, hreg17, hreg16]; rfl
              · -- Reject at exact expiry boundary (`clockTick == expiryTick`) or past expiry!
                have hUltF : BitVec.ult clockTick expiryTick = false := Bool.eq_false_iff.mpr hUlt
                obtain ⟨s15, hs15, hpc15, hcode15, _, hreg15⟩ := mk_rstep_pc (by
                  have hf : s14.code s14.pc = some (encode (.BGEU .x31 .x8 12#13)) := by
                    rw [hcode14, hpc14]; exact fetch_lease 14 (.BGEU .x31 .x8 12#13) rfl (by decide)
                  have hst := step_BGEU s14 .x31 .x8 12#13 hf rfl (fun _ => by rw [hpc14]; decide)
                  simp only [hreg14, hreg13, hreg12, hreg11, hreg10, hreg9, hx31_8, hx8_8, hUltF, hpc14] at hst
                  simpa [show (CODE_BASE + 56#64) + BitVec.signExtend 64 12#13 = CODE_BASE + 68#64 by decide] using hst)
                rw [hcode14] at hcode15
                obtain ⟨sf, hsf, hpcf, hx10f⟩ := finish_reject s15 hcode15 hpc15
                  (by rw [hreg15, hreg14, hreg13, hreg12, hreg11, hreg10, hreg9, hx1_8])
                refine ⟨17, sf, by decide, h8 9 sf (by
                  rw [stepN_cons 8 s8 s9 hs9, stepN_cons 7 s9 s10 hs10, stepN_cons 6 s10 s11 hs11,
                      stepN_cons 5 s11 s12 hs12, stepN_cons 4 s12 s13 hs13, stepN_cons 3 s13 s14 hs14,
                      stepN_cons 2 s14 s15 hs15]; exact hsf), hpcf, ?_⟩
                simp [leaseAuthSpecOk, hUltF, hx10f]

/-- Corollary: the RV64IM authorization gate ALWAYS rejects at the exact expiry boundary
    (`clockTick = expiryTick`). -/
theorem lease_auth_rv64_rejects_exact_expiry
    (authValid activeHolder activeEpoch expiryTick reqHolder reqEpoch clockEpoch : Word) :
    ∃ steps sf,
      steps ≤ 17 ∧
      stepN steps (initLeaseAuthRv64
        [authValid, activeHolder, activeEpoch, expiryTick, reqHolder, reqEpoch, clockEpoch, expiryTick]) = some sf ∧
      sf.pc = HALT_ADDR ∧
      sf.getReg .x10 = 1#64 := by
  obtain ⟨steps, sf, hle, hrun, hpc, hx10⟩ :=
    lease_auth_rv64_exact authValid activeHolder activeEpoch expiryTick reqHolder reqEpoch clockEpoch expiryTick
  have hult : BitVec.ult expiryTick expiryTick = false := by
    simp [BitVec.ult]
  simp only [leaseAuthSpecOk, hult, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hx10
  exact ⟨steps, sf, hle, hrun, hpc, hx10⟩

/-- Corollary: the RV64IM authorization gate ALWAYS rejects whenever authority is suspended
    (`authValid = 0#64`). -/
theorem lease_auth_rv64_rejects_suspended_authority
    (activeHolder activeEpoch expiryTick reqHolder reqEpoch clockEpoch clockTick : Word) :
    ∃ steps sf,
      steps ≤ 17 ∧
      stepN steps (initLeaseAuthRv64
        [0#64, activeHolder, activeEpoch, expiryTick, reqHolder, reqEpoch, clockEpoch, clockTick]) = some sf ∧
      sf.pc = HALT_ADDR ∧
      sf.getReg .x10 = 1#64 := by
  obtain ⟨steps, sf, hle, hrun, hpc, hx10⟩ :=
    lease_auth_rv64_exact 0#64 activeHolder activeEpoch expiryTick reqHolder reqEpoch clockEpoch clockTick
  simp only [leaseAuthSpecOk, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hx10
  exact ⟨steps, sf, hle, hrun, hpc, hx10⟩

/-- Corollary: the RV64IM authorization gate ALWAYS rejects whenever `clockEpoch = 0#64`
    (closing the `epoch = 0` fail-open exploit!). -/
theorem lease_auth_rv64_rejects_epoch_zero
    (authValid activeHolder activeEpoch expiryTick reqHolder reqEpoch clockTick : Word) :
    ∃ steps sf,
      steps ≤ 17 ∧
      stepN steps (initLeaseAuthRv64
        [authValid, activeHolder, activeEpoch, expiryTick, reqHolder, reqEpoch, 0#64, clockTick]) = some sf ∧
      sf.pc = HALT_ADDR ∧
      sf.getReg .x10 = 1#64 := by
  obtain ⟨steps, sf, hle, hrun, hpc, hx10⟩ :=
    lease_auth_rv64_exact authValid activeHolder activeEpoch expiryTick reqHolder reqEpoch 0#64 clockTick
  simp only [leaseAuthSpecOk, bne_self_eq_false, Bool.and_false, Bool.false_and,
             Bool.false_eq_true, ↓reduceIte] at hx10
  exact ⟨steps, sf, hle, hrun, hpc, hx10⟩

end Rv64LeaseAuthProof

end WrelaLeaseWitness
