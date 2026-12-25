/-
  Wrela.Constitution.Defaults: Ambient constitutional guarantees matching
  `wrela/defaults.wrela`. Depends only on `Wrela.Semantics` (zero ISA dependence).
-/
import Wrela.Semantics

namespace Wrela.Constitution

open Wrela.Semantics

/-- Ambient constitutional defaults matching `wrela/defaults.wrela`. -/
structure ConstitutionalDefaults where
  deterministicTotal      : Bool
  noSilentOverflow        : Bool
  atomicSnapshot          : Bool
  exactEffectOrder        : Bool
  verifiedReplacementOnly : Bool
  nonVacuousRequired      : Bool
  durableOnAck            : Bool
  bitExactViews           : Bool
  deriving DecidableEq, BEq, Repr

/-- Default v1 Wrela constitution (`wrela/defaults.wrela`): all guarantees active. -/
def wrelaV1Defaults : ConstitutionalDefaults :=
  { deterministicTotal      := true
    noSilentOverflow        := true
    atomicSnapshot          := true
    exactEffectOrder        := true
    verifiedReplacementOnly := true
    nonVacuousRequired      := true
    durableOnAck            := true
    bitExactViews           := true }

/-- Predicate asserting that all six mandatory core constitutional guarantees are active. -/
def coreDefaultsEnforced (d : ConstitutionalDefaults) : Prop :=
  d.deterministicTotal = true ∧
  d.noSilentOverflow = true ∧
  d.atomicSnapshot = true ∧
  d.exactEffectOrder = true ∧
  d.verifiedReplacementOnly = true ∧
  d.nonVacuousRequired = true

theorem wrelaV1Defaults_core_enforced : coreDefaultsEnforced wrelaV1Defaults :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Constitutional guarantee: any rejected stateful machine transition leaves
    the state bit-for-bit identical to the pre-state. -/
def AtomicRollbackOnReject (task : MachineTask) : Prop :=
  ∀ (st : List U64) (cmd a0 a1 a2 : U64) (out : MachineOutput),
    machineDomain task st →
    denoteMachineValid task st cmd a0 a1 a2 out →
    out.status = 1#64 →
    out.postState = st

/-- Constitutional guarantee: any valid stateful machine transition preserves
    the machine's domain invariants. -/
def DomainPreserved (task : MachineTask) : Prop :=
  ∀ (st : List U64) (cmd a0 a1 a2 : U64) (out : MachineOutput),
    machineDomain task st →
    denoteMachineValid task st cmd a0 a1 a2 out →
    machineDomain task out.postState

private theorem singleton_getD_eq {α : Type} (xs : List α) (d : α) (h : xs.length = 1) :
    [xs.getD 0 d] = xs := by
  cases xs with
  | nil => simp at h
  | cons x rest =>
    cases rest with
    | nil => rfl
    | cons _ _ => simp at h

/-- `seats` enforces atomic rollback on every rejected transition. -/
theorem seats_atomic_rollback (cap : Nat) : AtomicRollbackOnReject (.seats cap) := by
  intro st cmd a0 _ _ out hdom hstep hrej
  have hpost := seats_reject_atomic cap (st.getD 0 0#64) cmd a0 out hstep hrej
  rw [hpost]
  exact singleton_getD_eq st 0#64 hdom.2.2.1

/-- `ledger` enforces atomic rollback on every rejected transition. -/
theorem ledger_atomic_rollback (accounts : Nat) : AtomicRollbackOnReject (.ledger accounts) := by
  intro st cmd a0 a1 a2 out _ hstep hrej
  exact ledger_reject_atomic accounts st cmd a0 a1 a2 out hstep hrej

/-- Every built-in Wrela machine enforces atomic rollback on rejection. -/
theorem machine_atomic_rollback (task : MachineTask) : AtomicRollbackOnReject task := by
  cases task with
  | seats cap => exact seats_atomic_rollback cap
  | ledger accounts => exact ledger_atomic_rollback accounts

/-- `seats` preserves its domain invariants on every valid transition. -/
theorem seats_domain_preserved (cap : Nat) : DomainPreserved (.seats cap) := by
  intro st cmd a0 _ _ out hdom hstep
  exact seats_preserves_domain cap st cmd a0 out hdom hstep

/-- `ledger` preserves its domain invariants on every valid transition. -/
theorem ledger_domain_preserved (accounts : Nat) : DomainPreserved (.ledger accounts) := by
  intro st cmd a0 a1 a2 out hdom hstep
  exact ledger_preserves_domain accounts st cmd a0 a1 a2 out hdom hstep

/-- Every built-in Wrela machine preserves its domain invariants. -/
theorem machine_domain_preserved (task : MachineTask) : DomainPreserved task := by
  cases task with
  | seats cap => exact seats_domain_preserved cap
  | ledger accounts => exact ledger_domain_preserved accounts

/-- Constitutional guarantee: every valid `ledger` transition conserves the
    total balance across all accounts (both accepted transfers and rejected rollbacks). -/
def LedgerConservesTotal (accounts : Nat) : Prop :=
  ∀ (bal : List U64) (cmd src dst amt : U64) (out : MachineOutput),
    machineDomain (.ledger accounts) bal →
    denoteMachineValid (.ledger accounts) bal cmd src dst amt out →
    out.postState.foldl (· + ·) 0#64 = bal.foldl (· + ·) 0#64

/-- `ledger` conserves total balance across every valid transition. -/
theorem ledger_conserves_total (accounts : Nat) : LedgerConservesTotal accounts := by
  intro bal cmd src dst amt out hdom hstep
  exact ledger_preserves_sum accounts bal cmd src dst amt out hdom hstep

/-- Constitutional guarantee: every valid `ledger` transition conserves the exact
    unbounded natural-number sum of balances across all accounts (ruling out
    modular 64-bit underflow or overflow). -/
def LedgerConservesNatTotal (accounts : Nat) : Prop :=
  ∀ (bal : List U64) (cmd src dst amt : U64) (out : MachineOutput),
    machineDomain (.ledger accounts) bal →
    denoteMachineValid (.ledger accounts) bal cmd src dst amt out →
    (out.postState.map BitVec.toNat).sum = (bal.map BitVec.toNat).sum

/-- `ledger` conserves the exact unbounded `Nat` total balance across every valid transition. -/
theorem ledger_conserves_nat_total (accounts : Nat) : LedgerConservesNatTotal accounts := by
  intro bal cmd src dst amt out hdom hstep
  exact ledger_preserves_nat_sum accounts bal cmd src dst amt out hdom hstep

end Wrela.Constitution
