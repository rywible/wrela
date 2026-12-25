/-
  Wrela.Constitution.Defaults: Ambient constitutional guarantees for Wrela v2
  matching `wrela/defaults.wrela`. Depends only on `Wrela.Semantics`
  (zero target-ISA dependence).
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

/-- Default v2 Wrela constitution (`wrela/defaults.wrela`): all guarantees active. -/
def wrelaV2Defaults : ConstitutionalDefaults :=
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

theorem wrelaV2Defaults_core_enforced : coreDefaultsEnforced wrelaV2Defaults :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Universal Constitutional Theorems Over Open-World Semantics -/

/-- Universal atomic snapshot & zero-effect guarantee for every open-world `machine`:
    whenever a valid transition does not accept (`out.status ≠ 0`), it MUST return
    canonical rejection (`status = 1`, `reply = 0`), leave `postState` bit-for-bit
    identical to `st`, and emit strictly `[]`. -/
theorem machine_reject_atomic_zero_effects (d : MachineSpecDef) (st : List U64)
    (cmd a0 a1 a2 : U64) (out : MachineOutput)
    (hstep : denoteMachineValid d st cmd a0 a1 a2 out)
    (hne : out.status ≠ 0#64) :
    out.status = 1#64 ∧ out.reply = 0#64 ∧ out.postState = st ∧ out.effects = [] := by
  unfold denoteMachineValid at hstep
  cases hlu : lookupHandler d.handlers cmd.toNat with
  | none =>
    simp only [hlu] at hstep
    rw [hstep]
    exact ⟨rfl, rfl, rfl, rfl⟩
  | some h =>
    simp only [hlu] at hstep
    unfold denoteHandlerStep at hstep
    dsimp only at hstep
    cases hpk : h.pick with
    | none =>
      rw [hpk] at hstep
      rcases hstep with ⟨_, hst, _⟩ | ⟨_, hrej⟩
      · exact absurd hst hne
      · rw [hrej]; exact ⟨rfl, rfl, rfl, rfl⟩
    | some pk =>
      rw [hpk] at hstep
      rcases hstep with ⟨_, _, _, _, _, hst, _⟩ | ⟨_, hrej⟩
      · exact absurd hst hne
      · rw [hrej]; exact ⟨rfl, rfl, rfl, rfl⟩

/-- Universal bounded-effect guarantee for every open-world `machine`:
    every valid transition (accepting or rejecting) emits at most `d.maxEffects` records. -/
theorem machine_accept_effects_bounded (d : MachineSpecDef) (st : List U64)
    (cmd a0 a1 a2 : U64) (out : MachineOutput)
    (hstep : denoteMachineValid d st cmd a0 a1 a2 out) :
    out.effects.length ≤ d.maxEffects := by
  unfold denoteMachineValid at hstep
  cases hlu : lookupHandler d.handlers cmd.toNat with
  | none =>
    simp only [hlu] at hstep
    rw [hstep]
    exact Nat.zero_le _
  | some h =>
    simp only [hlu] at hstep
    unfold denoteHandlerStep at hstep
    dsimp only at hstep
    cases hpk : h.pick with
    | none =>
      rw [hpk] at hstep
      rcases hstep with ⟨⟨_, _, heffLen⟩, _, _, heffs, _⟩ | ⟨_, hrej⟩
      · rw [heffs, evalEmits_length]
        exact heffLen
      · rw [hrej]
        exact Nat.zero_le _
    | some pk =>
      rw [hpk] at hstep
      rcases hstep with ⟨_, heffLen, _, _, _, _, _, heffs, _⟩ | ⟨_, hrej⟩
      · rw [heffs, evalEmits_length]
        exact heffLen
      · rw [hrej]
        exact Nat.zero_le _

/-- Universal atomic snapshot & zero-effect guarantee for every open-world `compose`:
    whenever a valid composite transition does not accept (`out.status ≠ 0`) — including
    initial child rejection, routed child rejection, hop overflow, or effect-budget
    overflow — it MUST return canonical rejection (`status = 1`, `reply = 0`), roll back
    all child states atomically to `st`, and emit strictly `[]`. -/
theorem compose_reject_atomic_zero_effects (d : ComposeSpecDef) (st : List U64)
    (cmd a0 a1 a2 : U64) (out : MachineOutput)
    (hstep : denoteComposeValid d st cmd a0 a1 a2 out)
    (hne : out.status ≠ 0#64) :
    out.status = 1#64 ∧ out.reply = 0#64 ∧ out.postState = st ∧ out.effects = [] := by
  unfold denoteComposeValid at hstep
  cases heh : lookupExposedHandler d.exposedHandlers cmd.toNat with
  | none =>
    simp only [heh] at hstep
    rw [hstep]
    exact ⟨rfl, rfl, rfl, rfl⟩
  | some eh =>
    simp only [heh] at hstep
    cases hc : d.children[eh.dstChild]? with
    | none =>
      simp only [hc] at hstep
      rw [hstep]
      exact ⟨rfl, rfl, rfl, rfl⟩
    | some child =>
      simp only [hc] at hstep
      obtain ⟨initOut, _, hcont⟩ := hstep
      split at hcont
      · obtain ⟨qRes, _, hout⟩ := hcont
        cases qRes with
        | none =>
          rw [hout]
          exact ⟨rfl, rfl, rfl, rfl⟩
        | some pair =>
          rcases pair with ⟨finalSt, extEffs⟩
          dsimp only at hout
          split at hout
          · rw [hout] at hne
            exact absurd rfl hne
          · rw [hout]
            exact ⟨rfl, rfl, rfl, rfl⟩
      · rw [hcont]
        exact ⟨rfl, rfl, rfl, rfl⟩

/-- Universal bounded-effect guarantee for every open-world `compose`:
    every valid composite transition emits at most `d.maxEffects` external records. -/
theorem compose_accept_effects_bounded (d : ComposeSpecDef) (st : List U64)
    (cmd a0 a1 a2 : U64) (out : MachineOutput)
    (hstep : denoteComposeValid d st cmd a0 a1 a2 out) :
    out.effects.length ≤ d.maxEffects := by
  unfold denoteComposeValid at hstep
  cases heh : lookupExposedHandler d.exposedHandlers cmd.toNat with
  | none =>
    simp only [heh] at hstep
    rw [hstep]
    exact Nat.zero_le _
  | some eh =>
    simp only [heh] at hstep
    cases hc : d.children[eh.dstChild]? with
    | none =>
      simp only [hc] at hstep
      rw [hstep]
      exact Nat.zero_le _
    | some child =>
      simp only [hc] at hstep
      obtain ⟨initOut, _, hcont⟩ := hstep
      split at hcont
      · obtain ⟨qRes, _, hout⟩ := hcont
        cases qRes with
        | none =>
          rw [hout]
          exact Nat.zero_le _
        | some pair =>
          rcases pair with ⟨finalSt, extEffs⟩
          dsimp only at hout
          split at hout
          · next hlen =>
            rw [hout]
            exact hlen
          · rw [hout]
            exact Nat.zero_le _
      · rw [hcont]
        exact Nat.zero_le _

/-- Constitutional property: atomic rollback and zero effects on rejection for machine `d`. -/
def AtomicRollbackOnReject (d : MachineSpecDef) : Prop :=
  ∀ (st : List U64) (cmd a0 a1 a2 : U64) (out : MachineOutput),
    denoteMachineValid d st cmd a0 a1 a2 out →
    out.status ≠ 0#64 →
    out.status = 1#64 ∧ out.reply = 0#64 ∧ out.postState = st ∧ out.effects = []

/-- Constitutional property: atomic rollback and zero effects on rejection for composition `d`. -/
def ComposeAtomicRollbackOnReject (d : ComposeSpecDef) : Prop :=
  ∀ (st : List U64) (cmd a0 a1 a2 : U64) (out : MachineOutput),
    denoteComposeValid d st cmd a0 a1 a2 out →
    out.status ≠ 0#64 →
    out.status = 1#64 ∧ out.reply = 0#64 ∧ out.postState = st ∧ out.effects = []

theorem machine_atomic_rollback (d : MachineSpecDef) : AtomicRollbackOnReject d :=
  fun st cmd a0 a1 a2 out hstep hne =>
    machine_reject_atomic_zero_effects d st cmd a0 a1 a2 out hstep hne

theorem compose_atomic_rollback (d : ComposeSpecDef) : ComposeAtomicRollbackOnReject d :=
  fun st cmd a0 a1 a2 out hstep hne =>
    compose_reject_atomic_zero_effects d st cmd a0 a1 a2 out hstep hne

/-- Universal inductive invariant preservation on rejection for every open-world `machine`:
    any valid rejecting transition (`out.status ≠ 0`) leaves `machineDomain d` preserved. -/
theorem machine_reject_preserves_domain (d : MachineSpecDef) (st : List U64)
    (cmd a0 a1 a2 : U64) (out : MachineOutput)
    (hdom : machineDomain d st)
    (hstep : denoteMachineValid d st cmd a0 a1 a2 out)
    (hne : out.status ≠ 0#64) :
    machineDomain d out.postState := by
  have ⟨_, _, hpost, _⟩ := machine_reject_atomic_zero_effects d st cmd a0 a1 a2 out hstep hne
  rw [hpost]
  exact hdom

/-- Universal inductive invariant preservation on rejection for every open-world `compose`:
    any valid rejecting composite transition (`out.status ≠ 0`) leaves `composeDomain d` preserved. -/
theorem compose_reject_preserves_domain (d : ComposeSpecDef) (st : List U64)
    (cmd a0 a1 a2 : U64) (out : MachineOutput)
    (hdom : composeDomain d st)
    (hstep : denoteComposeValid d st cmd a0 a1 a2 out)
    (hne : out.status ≠ 0#64) :
    composeDomain d out.postState := by
  have ⟨_, _, hpost, _⟩ := compose_reject_atomic_zero_effects d st cmd a0 a1 a2 out hstep hne
  rw [hpost]
  exact hdom

end Wrela.Constitution
