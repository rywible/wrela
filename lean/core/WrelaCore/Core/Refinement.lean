/-
  WrelaCore.Core.Refinement: Wave 1 (PX-11) relational refinement calculus.

  Provides the five refinement layers of the Wrela architectural spine:
  1. Standard functional simulation (`Refines`) with proved reflexivity, relational
     transitivity (`relComp` / `relCompInv`), and frame / conservation / acceptance /
     rejection preservation theorems.
  2. Well-founded stuttering & hiding simulation (`StutterSystem`, `StutterRefines`,
     `StutterRefinesSys`, `StutterRefinesRel`) with `ofRefines`, `refl`, lexicographic
     `trans`, and impossibility of infinite silent stuttering / self-loops.
  3. Paired-run hyperproperty preservation (`HyperRefines`) proving that concrete
     implementations inherit `DeclassifyingNI` under their declared observation model
     without comparing literal cross-ISA PCs.
  4. Exact rational finite-distribution pushforward refinement (`DistRefines`) connecting
     directly to `WrelaCore.Core.HyperProbReflect.FinDist` / `probOf` / `tvDistance`,
     with composition and a proved counterexample showing identical support alone does
     NOT imply `DistRefines`.
  5. Crash & recovery refinement (`DurableSystem`, `CrashRecoveryRefines`) preserving
     abstraction `R`, acknowledged durable facts, and pending outbox effects across
     every legal crash cut and subsequent execution.

  Soundness discipline:
  - Zero `sorry`, zero custom axioms (strictly `{propext, Quot.sound, Classical.choice}`),
    zero `native_decide` / `bv_decide`, zero `unsafe` / `partial` / `implemented_by`,
    zero IEEE-754 floats.
  - Pure `WrelaCore` Tier 0A module: zero imports from `WrelaTargets` or `WrelaCI`.
-/
import WrelaCore.Core.RelationalContract
import WrelaCore.Core.HyperProbReflect

namespace WrelaCore.Core.Refinement

open WrelaCore.Core.RelationalContract
open WrelaCore.Core.HyperProbReflect

/-! ============================================================================
    1. Standard Functional Simulation (`Refines`)
    ============================================================================ -/

/-- Pure relational composition `(R1 ; R2) sc sa := ∃ sm, R1 sc sm ∧ R2 sm sa`. -/
def relComp {Sc Sm Sa : Type} (R1 : Sc → Sm → Prop) (R2 : Sm → Sa → Prop) : Sc → Sa → Prop :=
  fun sc sa => ∃ sm, R1 sc sm ∧ R2 sm sa

/-- Invariant-carrying relational composition `(R1 ;_inv R2) sc sa := ∃ sm, invM sm ∧ R1 sc sm ∧ R2 sm sa`. -/
def relCompInv {Sc Sm Sa : Type} (invM : Sm → Prop)
    (R1 : Sc → Sm → Prop) (R2 : Sm → Sa → Prop) : Sc → Sa → Prop :=
  fun sc sa => ∃ sm, invM sm ∧ R1 sc sm ∧ R2 sm sa

/-- Standard functional simulation `Refines R impl spec`:
    - `init_sim`        : every concrete initial state simulates some abstract initial state.
    - `dom_preserve`    : `impl` never narrows the declared domain (`spec.dom → impl.dom`).
    - `accept_preserve` : `impl` agrees two-sidedly on acceptance (`impl.accept ↔ spec.accept`),
                          blocking both over-rejection and over-acceptance.
    - `step_sim`        : every concrete step matches an abstract step preserving `R`,
                          exact observable reply `out`, and exact ordered effects `effs`. -/
structure Refines {Sc Sa I O E Eff : Type}
    (R : Sc → Sa → Prop)
    (impl : TransitionContract Sc I O E Eff)
    (spec : TransitionContract Sa I O E Eff) : Prop where
  init_sim        : ∀ sc, impl.init sc → ∃ sa, spec.init sa ∧ R sc sa
  dom_preserve    : ∀ sc sa i, R sc sa → impl.inv sc → spec.inv sa →
    spec.dom sa i → impl.dom sc i
  accept_preserve : ∀ sc sa i, R sc sa → impl.inv sc → spec.inv sa →
    spec.dom sa i → (impl.accept sc i ↔ spec.accept sa i)
  step_sim        : ∀ sc sa i sc' out effs,
    R sc sa → impl.inv sc → spec.inv sa → spec.dom sa i →
    impl.step sc i sc' out effs →
    ∃ sa', spec.step sa i sa' out effs ∧ R sc' sa'

namespace Refines

/-- Reflexivity of functional simulation. -/
theorem refl {S I O E Eff : Type} (c : TransitionContract S I O E Eff) :
    Refines Eq c c where
  init_sim        := fun s hi => ⟨s, hi, rfl⟩
  dom_preserve    := fun _ _ _ heq _ _ hd => heq ▸ hd
  accept_preserve := fun _ _ _ heq _ _ _ => by subst heq; exact Iff.rfl
  step_sim        := fun _ _ _ s' _ _ heq _ _ _ hs => ⟨s', heq ▸ hs, rfl⟩

/-- Transitivity of functional simulation composing `R1` and `R2` with intermediate
    invariant witness `relCompInv mid.inv R1 R2`. -/
theorem trans {Sc Sm Sa I O E Eff : Type}
    {R1 : Sc → Sm → Prop} {R2 : Sm → Sa → Prop}
    {impl : TransitionContract Sc I O E Eff}
    {mid  : TransitionContract Sm I O E Eff}
    {spec : TransitionContract Sa I O E Eff}
    (hmidInv : InvPreserved mid)
    (h1 : Refines R1 impl mid)
    (h2 : Refines R2 mid spec) :
    Refines (relCompInv mid.inv R1 R2) impl spec where
  init_sim := by
    intro sc hi
    obtain ⟨sm, hmi, hr1⟩ := h1.init_sim sc hi
    have hmInv : mid.inv sm := hmidInv.1 sm hmi
    obtain ⟨sa, hsi, hr2⟩ := h2.init_sim sm hmi
    exact ⟨sa, hsi, sm, hmInv, hr1, hr2⟩
  dom_preserve := by
    intro sc sa i ⟨sm, hmInv, hr1, hr2⟩ hcInv hsInv hsDom
    have hmDom := h2.dom_preserve sm sa i hr2 hmInv hsInv hsDom
    exact h1.dom_preserve sc sm i hr1 hcInv hmInv hmDom
  accept_preserve := by
    intro sc sa i ⟨sm, hmInv, hr1, hr2⟩ hcInv hsInv hsDom
    have hmDom := h2.dom_preserve sm sa i hr2 hmInv hsInv hsDom
    exact (h1.accept_preserve sc sm i hr1 hcInv hmInv hmDom).trans
      (h2.accept_preserve sm sa i hr2 hmInv hsInv hsDom)
  step_sim := by
    intro sc sa i sc' out effs ⟨sm, hmInv, hr1, hr2⟩ hcInv hsInv hsDom hstep
    have hmDom := h2.dom_preserve sm sa i hr2 hmInv hsInv hsDom
    obtain ⟨sm', hstepM, hr1'⟩ := h1.step_sim sc sm i sc' out effs hr1 hcInv hmInv hmDom hstep
    have hmInv' := hmidInv.2 sm i sm' out effs hmInv hmDom hstepM
    obtain ⟨sa', hstepS, hr2'⟩ := h2.step_sim sm sa i sm' out effs hr2 hmInv hsInv hsDom hstepM
    exact ⟨sa', hstepS, sm', hmInv', hr1', hr2'⟩

/-- Plain `relComp` transitivity when `R1` already implies `mid.inv`. -/
theorem trans_plain {Sc Sm Sa I O E Eff : Type}
    {R1 : Sc → Sm → Prop} {R2 : Sm → Sa → Prop}
    {impl : TransitionContract Sc I O E Eff}
    {mid  : TransitionContract Sm I O E Eff}
    {spec : TransitionContract Sa I O E Eff}
    (hr1Inv : ∀ sc sm, R1 sc sm → mid.inv sm)
    (h1 : Refines R1 impl mid)
    (h2 : Refines R2 mid spec) :
    Refines (relComp R1 R2) impl spec where
  init_sim := by
    intro sc hi
    obtain ⟨sm, hmi, hr1⟩ := h1.init_sim sc hi
    obtain ⟨sa, hsi, hr2⟩ := h2.init_sim sm hmi
    exact ⟨sa, hsi, sm, hr1, hr2⟩
  dom_preserve := by
    intro sc sa i ⟨sm, hr1, hr2⟩ hcInv hsInv hsDom
    have hmInv := hr1Inv sc sm hr1
    have hmDom := h2.dom_preserve sm sa i hr2 hmInv hsInv hsDom
    exact h1.dom_preserve sc sm i hr1 hcInv hmInv hmDom
  accept_preserve := by
    intro sc sa i ⟨sm, hr1, hr2⟩ hcInv hsInv hsDom
    have hmInv := hr1Inv sc sm hr1
    have hmDom := h2.dom_preserve sm sa i hr2 hmInv hsInv hsDom
    exact (h1.accept_preserve sc sm i hr1 hcInv hmInv hmDom).trans
      (h2.accept_preserve sm sa i hr2 hmInv hsInv hsDom)
  step_sim := by
    intro sc sa i sc' out effs ⟨sm, hr1, hr2⟩ hcInv hsInv hsDom hstep
    have hmInv := hr1Inv sc sm hr1
    have hmDom := h2.dom_preserve sm sa i hr2 hmInv hsInv hsDom
    obtain ⟨sm', hstepM, hr1'⟩ := h1.step_sim sc sm i sc' out effs hr1 hcInv hmInv hmDom hstep
    obtain ⟨sa', hstepS, hr2'⟩ := h2.step_sim sm sa i sm' out effs hr2 hmInv hsInv hsDom hstepM
    exact ⟨sa', hstepS, sm', hr1', hr2'⟩

/-- Compatible frame preservation under refinement: if `spec` preserves `absFrame` and
    `concFrame` agrees with `absFrame` across `R`, then every concrete step preserves `concFrame`. -/
theorem preserves_frame {Sc Sa I O E Eff F : Type}
    {R : Sc → Sa → Prop}
    {impl : TransitionContract Sc I O E Eff}
    {spec : TransitionContract Sa I O E Eff}
    {concFrame : Sc → F} {absFrame : Sa → F}
    (href : Refines R impl spec)
    (hframe : FrameClosed spec absFrame)
    (hcompat : ∀ sc sa, R sc sa → concFrame sc = absFrame sa)
    {sc sc' : Sc} {sa : Sa} {i : I} {out : Outcome O E} {effs : List Eff}
    (hr : R sc sa) (hcInv : impl.inv sc) (hsInv : spec.inv sa) (hsDom : spec.dom sa i)
    (hstep : impl.step sc i sc' out effs) :
    concFrame sc' = concFrame sc := by
  obtain ⟨sa', hstepS, hr'⟩ := href.step_sim sc sa i sc' out effs hr hcInv hsInv hsDom hstep
  rw [hcompat sc' sa' hr', hframe sa i sa' out effs hsInv hsDom hstepS, ← hcompat sc sa hr]

/-- Compatible input-parameterized frame preservation under refinement. -/
theorem preserves_inputFrame {Sc Sa I O E Eff F : Type}
    {R : Sc → Sa → Prop}
    {impl : TransitionContract Sc I O E Eff}
    {spec : TransitionContract Sa I O E Eff}
    {concFrame : I → Sc → F} {absFrame : I → Sa → F}
    (href : Refines R impl spec)
    (hframe : InputFrameClosed spec absFrame)
    (hcompat : ∀ i sc sa, R sc sa → concFrame i sc = absFrame i sa)
    {sc sc' : Sc} {sa : Sa} {i : I} {out : Outcome O E} {effs : List Eff}
    (hr : R sc sa) (hcInv : impl.inv sc) (hsInv : spec.inv sa) (hsDom : spec.dom sa i)
    (hstep : impl.step sc i sc' out effs) :
    concFrame i sc' = concFrame i sc := by
  obtain ⟨sa', hstepS, hr'⟩ := href.step_sim sc sa i sc' out effs hr hcInv hsInv hsDom hstep
  rw [hcompat i sc' sa' hr', hframe sa i sa' out effs hsInv hsDom hstepS, ← hcompat i sc sa hr]

/-- Conservation preservation under refinement: if `spec` conserves `absMeas` and `concMeas`
    agrees with `absMeas` across `R`, then `impl` preserves `concMeas`. -/
theorem preserves_conserves {Sc Sa I O E Eff : Type}
    {R : Sc → Sa → Prop}
    {impl : TransitionContract Sc I O E Eff}
    {spec : TransitionContract Sa I O E Eff}
    {concMeas : Sc → Int} {absMeas : Sa → Int}
    (href : Refines R impl spec)
    (hcons : Conserves absMeas spec)
    (hcompat : ∀ sc sa, R sc sa → concMeas sc = absMeas sa)
    {sc sc' : Sc} {sa : Sa} {i : I} {out : Outcome O E} {effs : List Eff}
    (hr : R sc sa) (hcInv : impl.inv sc) (hsInv : spec.inv sa) (hsDom : spec.dom sa i)
    (hstep : impl.step sc i sc' out effs) :
    concMeas sc' = concMeas sc :=
  href.preserves_frame hcons hcompat hr hcInv hsInv hsDom hstep

/-- Two-sided `AcceptIffLaw` transfer across refinement on related states. -/
theorem preserves_acceptIff {Sc Sa I O E Eff : Type}
    {R : Sc → Sa → Prop}
    {impl : TransitionContract Sc I O E Eff}
    {spec : TransitionContract Sa I O E Eff}
    (href : Refines R impl spec)
    (hacc : AcceptIffLaw spec)
    {sc sc' : Sc} {sa : Sa} {i : I} {out : Outcome O E} {effs : List Eff}
    (hr : R sc sa) (hcInv : impl.inv sc) (hsInv : spec.inv sa) (hsDom : spec.dom sa i)
    (hstep : impl.step sc i sc' out effs) :
    out.isOk = true ↔ impl.accept sc i := by
  obtain ⟨sa', hstepS, _⟩ := href.step_sim sc sa i sc' out effs hr hcInv hsInv hsDom hstep
  exact (hacc sa i sa' out effs hsInv hsDom hstepS).trans
    (href.accept_preserve sc sa i hr hcInv hsInv hsDom).symm

/-- Rejection preservation across refinement: any concrete rejection emits zero effects and
    keeps the abstract state unchanged (still related to `sc'`). -/
theorem preserves_reject {Sc Sa I O E Eff : Type}
    {R : Sc → Sa → Prop}
    {impl : TransitionContract Sc I O E Eff}
    {spec : TransitionContract Sa I O E Eff}
    (href : Refines R impl spec)
    (hrej : RejectPreservesLaw spec)
    {sc sc' : Sc} {sa : Sa} {i : I} {e : E} {effs : List Eff}
    (hr : R sc sa) (hcInv : impl.inv sc) (hsInv : spec.inv sa) (hsDom : spec.dom sa i)
    (hstep : impl.step sc i sc' (.reject e) effs) :
    R sc' sa ∧ effs = [] := by
  obtain ⟨sa', hstepS, hr'⟩ := href.step_sim sc sa i sc' (.reject e) effs hr hcInv hsInv hsDom hstep
  obtain ⟨rfl, rfl⟩ := hrej sa i sa' e effs hsInv hsDom hstepS
  exact ⟨hr', rfl⟩

end Refines

/-- Total refinement pairing forward simulation `Refines R impl spec` with
    `WellFormedContract impl`. Precludes empty-step vacuity (`impl.step := False`)
    because `WellFormedContract impl` enforces `TotalOnDomain impl`, `AcceptIffLaw impl`,
    and reachable `NonVacuousContract impl`. -/
def TotalRefines {Sc Sa I O E Eff : Type}
    (R : Sc → Sa → Prop)
    (impl : TransitionContract Sc I O E Eff)
    (spec : TransitionContract Sa I O E Eff) : Prop :=
  WellFormedContract impl ∧ Refines R impl spec

namespace TotalRefines

/-- Reflexivity of `TotalRefines` for any well-formed contract `c`. -/
theorem refl {S I O E Eff : Type} {c : TransitionContract S I O E Eff}
    (hwf : WellFormedContract c) :
    TotalRefines Eq c c :=
  ⟨hwf, Refines.refl c⟩

/-- Transitivity of `TotalRefines` across an intermediate well-formed contract `mid`. -/
theorem trans {Sc Sm Sa I O E Eff : Type}
    {R1 : Sc → Sm → Prop} {R2 : Sm → Sa → Prop}
    {impl : TransitionContract Sc I O E Eff}
    {mid  : TransitionContract Sm I O E Eff}
    {spec : TransitionContract Sa I O E Eff}
    (h1 : TotalRefines R1 impl mid)
    (h2 : TotalRefines R2 mid spec) :
    TotalRefines (relCompInv mid.inv R1 R2) impl spec :=
  ⟨h1.1, Refines.trans h2.1.1 h1.2 h2.2⟩

end TotalRefines

/-! ============================================================================
    2. Stuttering & Hiding Simulation (`StutterRefines`)
    ============================================================================ -/

/-- A transition contract equipped with internal (hidden) silent steps `silent : Sc → Sc → Prop`
    that preserve the concrete invariant. -/
structure StutterSystem (Sc I O E Eff : Type) where
  contract   : TransitionContract Sc I O E Eff
  silent     : Sc → Sc → Prop
  silent_inv : ∀ sc sc', contract.inv sc → silent sc sc' → contract.inv sc'

/-- Embed an ordinary `TransitionContract` as a `StutterSystem` with no silent steps. -/
def StutterSystem.ofContract {S I O E Eff : Type} (c : TransitionContract S I O E Eff) :
    StutterSystem S I O E Eff where
  contract   := c
  silent     := fun _ _ => False
  silent_inv := fun _ _ _ h => False.elim h

/-- Well-founded stuttering simulation `StutterRefines R lt rank impl spec`:
    - Every internal hidden step `impl.silent sc sc'` preserves `R sc' sa` and strictly
      decreases the well-founded rank `lt (rank sc') (rank sc)` (ruling out divergence!).
    - Every visible step matches `spec` with exact observable reply and effects. -/
structure StutterRefines {Sc Sa I O E Eff α : Type}
    (R : Sc → Sa → Prop)
    (lt : α → α → Prop)
    (rank : Sc → α)
    (impl : StutterSystem Sc I O E Eff)
    (spec : TransitionContract Sa I O E Eff) : Prop where
  wf              : WellFounded lt
  init_sim        : ∀ sc, impl.contract.init sc → ∃ sa, spec.init sa ∧ R sc sa
  dom_preserve    : ∀ sc sa i, R sc sa → impl.contract.inv sc → spec.inv sa →
    spec.dom sa i → impl.contract.dom sc i
  accept_preserve : ∀ sc sa i, R sc sa → impl.contract.inv sc → spec.inv sa →
    spec.dom sa i → (impl.contract.accept sc i ↔ spec.accept sa i)
  silent_sim      : ∀ sc sa sc', R sc sa → impl.contract.inv sc → spec.inv sa →
    impl.silent sc sc' → R sc' sa ∧ lt (rank sc') (rank sc)
  visible_sim     : ∀ sc sa i sc' out effs,
    R sc sa → impl.contract.inv sc → spec.inv sa → spec.dom sa i →
    impl.contract.step sc i sc' out effs →
    ∃ sa', spec.step sa i sa' out effs ∧ R sc' sa'

/-- Convenience alias for natural-number ranked stuttering refinement (`rank : Sc → Nat`). -/
abbrev StutterRefinesNat {Sc Sa I O E Eff : Type}
    (R : Sc → Sa → Prop)
    (rank : Sc → Nat)
    (impl : StutterSystem Sc I O E Eff)
    (spec : TransitionContract Sa I O E Eff) : Prop :=
  StutterRefines R (· < ·) rank impl spec

/-- System-to-system stuttering simulation where an internal step of `impl` either stutters
    against `spec` with strictly decreasing `rank`, or simulates a silent step of `spec`. -/
structure StutterRefinesSys {Sc Sa I O E Eff α : Type}
    (R : Sc → Sa → Prop)
    (lt : α → α → Prop)
    (rank : Sc → α)
    (impl : StutterSystem Sc I O E Eff)
    (spec : StutterSystem Sa I O E Eff) : Prop where
  wf              : WellFounded lt
  init_sim        : ∀ sc, impl.contract.init sc → ∃ sa, spec.contract.init sa ∧ R sc sa
  dom_preserve    : ∀ sc sa i, R sc sa → impl.contract.inv sc → spec.contract.inv sa →
    spec.contract.dom sa i → impl.contract.dom sc i
  accept_preserve : ∀ sc sa i, R sc sa → impl.contract.inv sc → spec.contract.inv sa →
    spec.contract.dom sa i → (impl.contract.accept sc i ↔ spec.contract.accept sa i)
  silent_sim      : ∀ sc sa sc', R sc sa → impl.contract.inv sc → spec.contract.inv sa →
    impl.silent sc sc' →
    (R sc' sa ∧ lt (rank sc') (rank sc)) ∨ (∃ sa', spec.silent sa sa' ∧ R sc' sa')
  visible_sim     : ∀ sc sa i sc' out effs,
    R sc sa → impl.contract.inv sc → spec.contract.inv sa → spec.contract.dom sa i →
    impl.contract.step sc i sc' out effs →
    ∃ sa', spec.contract.step sa i sa' out effs ∧ R sc' sa'

/-- Rank-indexed stuttering simulation supporting unconditional relational lexicographic
    composition without requiring a functional projection `Sc → Sm`. -/
structure StutterRefinesRel {Sc Sa I O E Eff α : Type}
    (R : α → Sc → Sa → Prop)
    (lt : α → α → Prop)
    (impl : StutterSystem Sc I O E Eff)
    (spec : TransitionContract Sa I O E Eff) : Prop where
  wf              : WellFounded lt
  init_sim        : ∀ sc, impl.contract.init sc → ∃ r sa, spec.init sa ∧ R r sc sa
  dom_preserve    : ∀ r sc sa i, R r sc sa → impl.contract.inv sc → spec.inv sa →
    spec.dom sa i → impl.contract.dom sc i
  accept_preserve : ∀ r sc sa i, R r sc sa → impl.contract.inv sc → spec.inv sa →
    spec.dom sa i → (impl.contract.accept sc i ↔ spec.accept sa i)
  silent_sim      : ∀ r sc sa sc', R r sc sa → impl.contract.inv sc → spec.inv sa →
    impl.silent sc sc' → ∃ r', lt r' r ∧ R r' sc' sa
  visible_sim     : ∀ r sc sa i sc' out effs,
    R r sc sa → impl.contract.inv sc → spec.inv sa → spec.dom sa i →
    impl.contract.step sc i sc' out effs →
    ∃ r' sa', spec.step sa i sa' out effs ∧ R r' sc' sa'

namespace StutterRefines

/-- Every standard `Refines` lifts directly into `StutterRefinesNat` with zero silent steps. -/
theorem ofRefines {Sc Sa I O E Eff : Type}
    {R : Sc → Sa → Prop}
    {impl : TransitionContract Sc I O E Eff}
    {spec : TransitionContract Sa I O E Eff}
    (href : Refines R impl spec) :
    StutterRefinesNat R (fun _ => 0) (StutterSystem.ofContract impl) spec where
  wf              := Nat.lt_wfRel.wf
  init_sim        := href.init_sim
  dom_preserve    := href.dom_preserve
  accept_preserve := href.accept_preserve
  silent_sim      := fun _ _ _ _ _ _ h => False.elim h
  visible_sim     := href.step_sim

/-- Reflexivity of `StutterRefinesNat`. -/
theorem refl {S I O E Eff : Type} (c : TransitionContract S I O E Eff) :
    StutterRefinesNat Eq (fun _ => 0) (StutterSystem.ofContract c) c :=
  ofRefines (Refines.refl c)

/-- Every `StutterRefines` forgets silent steps to yield a standard `Refines` on visible steps. -/
theorem toRefines {Sc Sa I O E Eff α : Type}
    {R : Sc → Sa → Prop} {lt : α → α → Prop} {rank : Sc → α}
    {impl : StutterSystem Sc I O E Eff} {spec : TransitionContract Sa I O E Eff}
    (hs : StutterRefines R lt rank impl spec) :
    Refines R impl.contract spec where
  init_sim        := hs.init_sim
  dom_preserve    := hs.dom_preserve
  accept_preserve := hs.accept_preserve
  step_sim        := hs.visible_sim

/-- Composing a stuttering refinement with a functional refinement preserves well-founded rank. -/
theorem trans_contract {Sc Sm Sa I O E Eff α : Type}
    {R1 : Sc → Sm → Prop} {R2 : Sm → Sa → Prop}
    {lt : α → α → Prop} {rank : Sc → α}
    {impl : StutterSystem Sc I O E Eff}
    {mid  : TransitionContract Sm I O E Eff}
    {spec : TransitionContract Sa I O E Eff}
    (hmidInv : InvPreserved mid)
    (h1 : StutterRefines R1 lt rank impl mid)
    (h2 : Refines R2 mid spec) :
    StutterRefines (relCompInv mid.inv R1 R2) lt rank impl spec where
  wf := h1.wf
  init_sim := by
    intro sc hi
    obtain ⟨sm, hmi, hr1⟩ := h1.init_sim sc hi
    obtain ⟨sa, hsi, hr2⟩ := h2.init_sim sm hmi
    exact ⟨sa, hsi, sm, hmidInv.1 sm hmi, hr1, hr2⟩
  dom_preserve := by
    intro sc sa i ⟨sm, hmInv, hr1, hr2⟩ hcInv hsInv hsDom
    exact h1.dom_preserve sc sm i hr1 hcInv hmInv (h2.dom_preserve sm sa i hr2 hmInv hsInv hsDom)
  accept_preserve := by
    intro sc sa i ⟨sm, hmInv, hr1, hr2⟩ hcInv hsInv hsDom
    have hmDom := h2.dom_preserve sm sa i hr2 hmInv hsInv hsDom
    exact (h1.accept_preserve sc sm i hr1 hcInv hmInv hmDom).trans
      (h2.accept_preserve sm sa i hr2 hmInv hsInv hsDom)
  silent_sim := by
    intro sc sa sc' ⟨sm, hmInv, hr1, hr2⟩ hcInv _ hsil
    obtain ⟨hr1', hlt⟩ := h1.silent_sim sc sm sc' hr1 hcInv hmInv hsil
    exact ⟨⟨sm, hmInv, hr1', hr2⟩, hlt⟩
  visible_sim := by
    intro sc sa i sc' out effs ⟨sm, hmInv, hr1, hr2⟩ hcInv hsInv hsDom hstep
    have hmDom := h2.dom_preserve sm sa i hr2 hmInv hsInv hsDom
    obtain ⟨sm', hstepM, hr1'⟩ := h1.visible_sim sc sm i sc' out effs hr1 hcInv hmInv hmDom hstep
    have hmInv' := hmidInv.2 sm i sm' out effs hmInv hmDom hstepM
    obtain ⟨sa', hstepS, hr2'⟩ := h2.step_sim sm sa i sm' out effs hr2 hmInv hsInv hsDom hstepM
    exact ⟨sa', hstepS, sm', hmInv', hr1', hr2'⟩

/-- Well-foundedness of lexicographic product order `Prod.Lex ra rb`. -/
theorem prod_lex_wf {α β : Type} {ra : α → α → Prop} {rb : β → β → Prop}
    (ha : WellFounded ra) (hb : WellFounded rb) : WellFounded (Prod.Lex ra rb) := by
  refine ⟨fun ⟨a, b⟩ => ?_⟩
  induction ha.apply a generalizing b with
  | intro a _ iha =>
    induction hb.apply b with
    | intro b _ ihb =>
      refine Acc.intro (a, b) ?_
      intro p hlt
      cases hlt with
      | left _ _ h => exact iha _ h _
      | right _ h  => exact ihb _ h

/-- Lexicographic transitivity (`Prod.Lex lt2 lt1`) when `impl` stutters into `mid` with
    functional projection `toMid : Sc → Sm` and `mid` stutters into `spec`. -/
theorem trans {Sc Sm Sa I O E Eff α1 α2 : Type}
    {R1 : Sc → Sm → Prop} {R2 : Sm → Sa → Prop}
    {lt1 : α1 → α1 → Prop} {lt2 : α2 → α2 → Prop}
    {rank1 : Sc → α1} {rank2 : Sm → α2}
    {impl : StutterSystem Sc I O E Eff}
    {mid  : StutterSystem Sm I O E Eff}
    {spec : TransitionContract Sa I O E Eff}
    (hmidInv : InvPreserved mid.contract)
    (toMid : Sc → Sm)
    (hproj : ∀ sc sm, R1 sc sm → sm = toMid sc)
    (h1 : StutterRefinesSys R1 lt1 rank1 impl mid)
    (h2 : StutterRefines R2 lt2 rank2 mid spec) :
    StutterRefines
      (relCompInv mid.contract.inv R1 R2)
      (Prod.Lex lt2 lt1)
      (fun sc => (rank2 (toMid sc), rank1 sc))
      impl spec where
  wf := prod_lex_wf h2.wf h1.wf
  init_sim := by
    intro sc hi
    obtain ⟨sm, hmi, hr1⟩ := h1.init_sim sc hi
    obtain ⟨sa, hsi, hr2⟩ := h2.init_sim sm hmi
    exact ⟨sa, hsi, sm, hmidInv.1 sm hmi, hr1, hr2⟩
  dom_preserve := by
    intro sc sa i ⟨sm, hmInv, hr1, hr2⟩ hcInv hsInv hsDom
    exact h1.dom_preserve sc sm i hr1 hcInv hmInv (h2.dom_preserve sm sa i hr2 hmInv hsInv hsDom)
  accept_preserve := by
    intro sc sa i ⟨sm, hmInv, hr1, hr2⟩ hcInv hsInv hsDom
    have hmDom := h2.dom_preserve sm sa i hr2 hmInv hsInv hsDom
    exact (h1.accept_preserve sc sm i hr1 hcInv hmInv hmDom).trans
      (h2.accept_preserve sm sa i hr2 hmInv hsInv hsDom)
  silent_sim := by
    intro sc sa sc' ⟨sm, hmInv, hr1, hr2⟩ hcInv hsInv hsil
    have hsmEq : sm = toMid sc := hproj sc sm hr1
    rcases h1.silent_sim sc sm sc' hr1 hcInv hmInv hsil with
      ⟨hr1', hlt1⟩ | ⟨sm', hsilM, hr1'⟩
    · have hsmEq' : sm = toMid sc' := hproj sc' sm hr1'
      refine ⟨⟨sm, hmInv, hr1', hr2⟩, ?_⟩
      rw [← hsmEq', ← hsmEq]
      exact Prod.Lex.right _ hlt1
    · obtain ⟨hr2', hlt2⟩ := h2.silent_sim sm sa sm' hr2 hmInv hsInv hsilM
      have hmInv' := mid.silent_inv sm sm' hmInv hsilM
      have hsmEq' : sm' = toMid sc' := hproj sc' sm' hr1'
      refine ⟨⟨sm', hmInv', hr1', hr2'⟩, ?_⟩
      rw [← hsmEq', ← hsmEq]
      exact Prod.Lex.left _ _ hlt2
  visible_sim := by
    intro sc sa i sc' out effs ⟨sm, hmInv, hr1, hr2⟩ hcInv hsInv hsDom hstep
    have hmDom := h2.dom_preserve sm sa i hr2 hmInv hsInv hsDom
    obtain ⟨sm', hstepM, hr1'⟩ := h1.visible_sim sc sm i sc' out effs hr1 hcInv hmInv hmDom hstep
    have hmInv' := hmidInv.2 sm i sm' out effs hmInv hmDom hstepM
    obtain ⟨sa', hstepS, hr2'⟩ := h2.visible_sim sm sa i sm' out effs hr2 hmInv hsInv hsDom hstepM
    exact ⟨sa', hstepS, sm', hmInv', hr1', hr2'⟩

/-- Unconditional relational lexicographic transitivity (zero functional projection required):
    composes `StutterRefinesSys` and `StutterRefines` into a rank-indexed `StutterRefinesRel`
    ordered by `Prod.Lex lt2 lt1`. -/
theorem trans_rel {Sc Sm Sa I O E Eff α1 α2 : Type}
    {R1 : Sc → Sm → Prop} {R2 : Sm → Sa → Prop}
    {lt1 : α1 → α1 → Prop} {lt2 : α2 → α2 → Prop}
    {rank1 : Sc → α1} {rank2 : Sm → α2}
    {impl : StutterSystem Sc I O E Eff}
    {mid  : StutterSystem Sm I O E Eff}
    {spec : TransitionContract Sa I O E Eff}
    (hmidInv : InvPreserved mid.contract)
    (h1 : StutterRefinesSys R1 lt1 rank1 impl mid)
    (h2 : StutterRefines R2 lt2 rank2 mid spec) :
    StutterRefinesRel
      (fun (p : α2 × α1) sc sa =>
        ∃ sm, mid.contract.inv sm ∧ R1 sc sm ∧ R2 sm sa ∧ p = (rank2 sm, rank1 sc))
      (Prod.Lex lt2 lt1)
      impl spec where
  wf := prod_lex_wf h2.wf h1.wf
  init_sim := by
    intro sc hi
    obtain ⟨sm, hmi, hr1⟩ := h1.init_sim sc hi
    obtain ⟨sa, hsi, hr2⟩ := h2.init_sim sm hmi
    exact ⟨(rank2 sm, rank1 sc), sa, hsi, sm, hmidInv.1 sm hmi, hr1, hr2, rfl⟩
  dom_preserve := by
    intro p sc sa i ⟨sm, hmInv, hr1, hr2, _⟩ hcInv hsInv hsDom
    exact h1.dom_preserve sc sm i hr1 hcInv hmInv (h2.dom_preserve sm sa i hr2 hmInv hsInv hsDom)
  accept_preserve := by
    intro p sc sa i ⟨sm, hmInv, hr1, hr2, _⟩ hcInv hsInv hsDom
    have hmDom := h2.dom_preserve sm sa i hr2 hmInv hsInv hsDom
    exact (h1.accept_preserve sc sm i hr1 hcInv hmInv hmDom).trans
      (h2.accept_preserve sm sa i hr2 hmInv hsInv hsDom)
  silent_sim := by
    intro p sc sa sc' ⟨sm, hmInv, hr1, hr2, hp⟩ hcInv hsInv hsil
    subst hp
    rcases h1.silent_sim sc sm sc' hr1 hcInv hmInv hsil with
      ⟨hr1', hlt1⟩ | ⟨sm', hsilM, hr1'⟩
    · exact ⟨(rank2 sm, rank1 sc'), Prod.Lex.right _ hlt1, sm, hmInv, hr1', hr2, rfl⟩
    · obtain ⟨hr2', hlt2⟩ := h2.silent_sim sm sa sm' hr2 hmInv hsInv hsilM
      have hmInv' := mid.silent_inv sm sm' hmInv hsilM
      exact ⟨(rank2 sm', rank1 sc'), Prod.Lex.left _ _ hlt2, sm', hmInv', hr1', hr2', rfl⟩
  visible_sim := by
    intro p sc sa i sc' out effs ⟨sm, hmInv, hr1, hr2, _⟩ hcInv hsInv hsDom hstep
    have hmDom := h2.dom_preserve sm sa i hr2 hmInv hsInv hsDom
    obtain ⟨sm', hstepM, hr1'⟩ := h1.visible_sim sc sm i sc' out effs hr1 hcInv hmInv hmDom hstep
    have hmInv' := hmidInv.2 sm i sm' out effs hmInv hmDom hstepM
    obtain ⟨sa', hstepS, hr2'⟩ := h2.visible_sim sm sa i sm' out effs hr2 hmInv hsInv hsDom hstepM
    exact ⟨(rank2 sm', rank1 sc'), sa', hstepS, sm', hmInv', hr1', hr2', rfl⟩

/-- Impossibility of infinite silent stuttering (livelock): well-founded `StutterRefines`
    mathematically rules out any infinite sequence `f : Nat → Sc` of silent steps. -/
theorem no_infinite_silent_stutter {Sc Sa I O E Eff α : Type}
    {R : Sc → Sa → Prop} {lt : α → α → Prop} {rank : Sc → α}
    {impl : StutterSystem Sc I O E Eff} {spec : TransitionContract Sa I O E Eff}
    (hs : StutterRefines R lt rank impl spec)
    (sa : Sa) (hsInv : spec.inv sa)
    (f : Nat → Sc)
    (h0R : R (f 0) sa) (h0Inv : impl.contract.inv (f 0))
    (hsteps : ∀ k, impl.silent (f k) (f (k + 1))) : False := by
  suffices ∀ (a : α) (k : Nat),
      rank (f k) = a → R (f k) sa → impl.contract.inv (f k) → False by
    exact this (rank (f 0)) 0 rfl h0R h0Inv
  intro a
  refine hs.wf.induction
    (C := fun x => ∀ k, rank (f k) = x → R (f k) sa → impl.contract.inv (f k) → False) a ?_
  intro a ih k hrank hr hinv
  obtain ⟨hr', hlt⟩ := hs.silent_sim (f k) sa (f (k + 1)) hr hinv hsInv (hsteps k)
  rw [hrank] at hlt
  have hinv' := impl.silent_inv (f k) (f (k + 1)) hinv (hsteps k)
  exact ih (rank (f (k + 1))) hlt (k + 1) rfl hr' hinv'

/-- Any self-looping silent step `impl.silent sc sc` on a related valid state is strictly
    incompatible with well-founded `StutterRefines`. -/
theorem no_silent_self_loop {Sc Sa I O E Eff α : Type}
    {R : Sc → Sa → Prop} {lt : α → α → Prop} {rank : Sc → α}
    {impl : StutterSystem Sc I O E Eff} {spec : TransitionContract Sa I O E Eff}
    {sc : Sc} {sa : Sa}
    (hr : R sc sa) (hcInv : impl.contract.inv sc) (hsInv : spec.inv sa)
    (hloop : impl.silent sc sc) :
    ¬ StutterRefines R lt rank impl spec := by
  intro hs
  exact hs.no_infinite_silent_stutter sa hsInv (fun _ => sc) hr hcInv (fun _ => hloop)

end StutterRefines

/-! ============================================================================
    3. Paired-Run Hyperproperty Preservation (`HyperRefines`)
    ============================================================================ -/

/-- Paired-run hyperproperty simulation `HyperRefines` lifting `DeclassifyingNI` from an
    abstract specification to a concrete implementation under its own observation type `ObsC`
    (never comparing literal cross-ISA PCs or requiring `ObsC = ObsA`!). -/
structure HyperRefines {Sc Sa I O E Eff ObsC ObsA PS_C PS_A PI_C PI_A PO_C PO_A PEff_C PEff_A R_rel : Type}
    (R : Sc → Sa → Prop)
    (impl : TransitionContract Sc I O E Eff)
    (spec : TransitionContract Sa I O E Eff)
    (runC : ObservedRun Sc I O E Eff ObsC)
    (runA : ObservedRun Sa I O E Eff ObsA)
    (viewC : PublicView Sc I O E Eff PS_C PI_C PO_C PEff_C)
    (viewA : PublicView Sa I O E Eff PS_A PI_A PO_A PEff_A)
    (polC : ReleasePolicy Sc I O E R_rel)
    (polA : ReleasePolicy Sa I O E R_rel) : Prop where
  refines : Refines R impl spec
  -- Every valid concrete state/domain has a related valid abstract state/domain
  inv_cover : ∀ sc, impl.inv sc → ∃ sa, spec.inv sa ∧ R sc sa
  dom_reflect : ∀ sc sa i, R sc sa → impl.inv sc → spec.inv sa →
    impl.dom sc i → spec.dom sa i
  -- Public projection compatibility across `R`
  pub_state_fwd  : ∀ sc1 sc2 sa1 sa2, R sc1 sa1 → R sc2 sa2 →
    viewC.pubState sc1 = viewC.pubState sc2 → viewA.pubState sa1 = viewA.pubState sa2
  pub_in_fwd     : ∀ i1 i2, viewC.pubIn i1 = viewC.pubIn i2 → viewA.pubIn i1 = viewA.pubIn i2
  pub_state_back : ∀ sc1 sc2 sa1 sa2, R sc1 sa1 → R sc2 sa2 →
    viewA.pubState sa1 = viewA.pubState sa2 → viewC.pubState sc1 = viewC.pubState sc2
  pub_out_back   : ∀ o1 o2, viewA.pubOut o1 = viewA.pubOut o2 → viewC.pubOut o1 = viewC.pubOut o2
  pub_eff_back   : ∀ e1 e2, viewA.pubEff e1 = viewA.pubEff e2 → viewC.pubEff e1 = viewC.pubEff e2
  -- Authorization & permitted-release correspondence
  auth_iff       : ∀ sc sa i o, R sc sa → (polC.authorized sc i o ↔ polA.authorized sa i o)
  release_fwd    : ∀ sc1 sa1 i1 o1 sc2 sa2 i2 o2,
    R sc1 sa1 → R sc2 sa2 →
    polC.EffectiveEq sc1 i1 o1 sc2 i2 o2 → polA.EffectiveEq sa1 i1 o1 sa2 i2 o2
  -- Single-run observed execution simulation (termination + exact outcome/effects)
  run_sim        : ∀ sc sa i, R sc sa → impl.inv sc → spec.inv sa → spec.dom sa i →
    ((runC sc i).isSome ↔ (runA sa i).isSome) ∧
    (∀ sc' out effs obsC, runC sc i = some (sc', out, effs, obsC) →
      ∃ sa' obsA, runA sa i = some (sa', out, effs, obsA) ∧ R sc' sa')
  -- Paired-run observation preservation guarded by public equivalence and permitted release
  -- (no literal cross-ISA `ObsC = ObsA` equality, and specs with `ObsA = Unit` can have
  -- distinct concrete cycle counts on distinct public inputs!)
  paired_obs_sim : ∀ sc1 sa1 sc2 sa2 i1 i2 sc1' sc2' sa1' sa2' o1 o2 eff1 eff2
    obsC1 obsC2 obsA1 obsA2,
    R sc1 sa1 → R sc2 sa2 → impl.inv sc1 → impl.inv sc2 → spec.inv sa1 → spec.inv sa2 →
    spec.dom sa1 i1 → spec.dom sa2 i2 →
    viewC.pubState sc1 = viewC.pubState sc2 →
    viewC.pubIn i1 = viewC.pubIn i2 →
    polC.EffectiveEq sc1 i1 o1 sc2 i2 o2 →
    runC sc1 i1 = some (sc1', o1, eff1, obsC1) →
    runC sc2 i2 = some (sc2', o2, eff2, obsC2) →
    runA sa1 i1 = some (sa1', o1, eff1, obsA1) →
    runA sa2 i2 = some (sa2', o2, eff2, obsA2) →
    obsA1 = obsA2 → obsC1 = obsC2

namespace HyperRefines

private theorem map_eq_of_pointwise {α β γ : Type} {f : α → β} {g : α → γ}
    (h : ∀ x y, f x = f y → g x = g y) :
    ∀ {xs ys : List α}, xs.map f = ys.map f → xs.map g = ys.map g
  | [], [], _ => rfl
  | _ :: _, [], heq => by cases heq
  | [], _ :: _, heq => by cases heq
  | x :: xs, y :: ys, heq => by
    simp only [List.map_cons, List.cons.injEq] at heq ⊢
    exact ⟨h x y heq.1, map_eq_of_pointwise h heq.2⟩

/-- Flagship paired-run hyperproperty transfer theorem:
    if `impl` satisfies `HyperRefines` over an abstract `spec` that satisfies `DeclassifyingNI`,
    then `impl` inherits `DeclassifyingNI` under its own declared observation model! -/
theorem preserves_declassifyingNI
    {Sc Sa I O E Eff ObsC ObsA PS_C PS_A PI_C PI_A PO_C PO_A PEff_C PEff_A R_rel : Type}
    {R : Sc → Sa → Prop}
    {impl : TransitionContract Sc I O E Eff}
    {spec : TransitionContract Sa I O E Eff}
    {runC : ObservedRun Sc I O E Eff ObsC}
    {runA : ObservedRun Sa I O E Eff ObsA}
    {viewC : PublicView Sc I O E Eff PS_C PI_C PO_C PEff_C}
    {viewA : PublicView Sa I O E Eff PS_A PI_A PO_A PEff_A}
    {polC : ReleasePolicy Sc I O E R_rel}
    {polA : ReleasePolicy Sa I O E R_rel}
    (hhr : HyperRefines R impl spec runC runA viewC viewA polC polA)
    (hni : DeclassifyingNI spec runA viewA polA) :
    DeclassifyingNI impl runC viewC polC := by
  intro sc1 sc2 i1 i2 hcInv1 hcInv2 hcDom1 hcDom2 hpubS hpubI
  obtain ⟨sa1, haInv1, hr1⟩ := hhr.inv_cover sc1 hcInv1
  obtain ⟨sa2, haInv2, hr2⟩ := hhr.inv_cover sc2 hcInv2
  have haDom1 := hhr.dom_reflect sc1 sa1 i1 hr1 hcInv1 haInv1 hcDom1
  have haDom2 := hhr.dom_reflect sc2 sa2 i2 hr2 hcInv2 haInv2 hcDom2
  have hpubSA := hhr.pub_state_fwd sc1 sc2 sa1 sa2 hr1 hr2 hpubS
  have hpubIA := hhr.pub_in_fwd i1 i2 hpubI
  have hniPair := hni sa1 sa2 i1 i2 haInv1 haInv2 haDom1 haDom2 hpubSA hpubIA
  have hsim1 := hhr.run_sim sc1 sa1 i1 hr1 hcInv1 haInv1 haDom1
  have hsim2 := hhr.run_sim sc2 sa2 i2 hr2 hcInv2 haInv2 haDom2
  constructor
  · exact hsim1.1.trans (hniPair.1.trans hsim2.1.symm)
  · intro sc1' o1 eff1 obsC1 sc2' o2 eff2 obsC2 hrunC1 hrunC2
    obtain ⟨sa1', obsA1, hrunA1, hr1'⟩ := hsim1.2 sc1' o1 eff1 obsC1 hrunC1
    obtain ⟨sa2', obsA2, hrunA2, hr2'⟩ := hsim2.2 sc2' o2 eff2 obsC2 hrunC2
    obtain ⟨hokEq, hauthA, hrelImplies⟩ :=
      hniPair.2 sa1' o1 eff1 obsA1 sa2' o2 eff2 obsA2 hrunA1 hrunA2
    refine ⟨hokEq, ?_, ?_⟩
    · exact (hhr.auth_iff sc1 sa1 i1 o1 hr1).trans
        (hauthA.trans (hhr.auth_iff sc2 sa2 i2 o2 hr2).symm)
    · intro hrelC
      have hrelA := hhr.release_fwd sc1 sa1 i1 o1 sc2 sa2 i2 o2 hr1 hr2 hrelC
      obtain ⟨hstA, houtA, heffA, hobsA⟩ := hrelImplies hrelA
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact hhr.pub_state_back sc1' sc2' sa1' sa2' hr1' hr2' hstA
      · exact hhr.pub_out_back o1 o2 houtA
      · exact map_eq_of_pointwise hhr.pub_eff_back heffA
      · exact hhr.paired_obs_sim sc1 sa1 sc2 sa2 i1 i2 sc1' sc2' sa1' sa2' o1 o2 eff1 eff2
          obsC1 obsC2 obsA1 obsA2 hr1 hr2 hcInv1 hcInv2 haInv1 haInv2 haDom1 haDom2
          hpubS hpubI hrelC hrunC1 hrunC2 hrunA1 hrunA2 hobsA

/-- Reflexivity of `HyperRefines`. -/
theorem refl {S I O E Eff Obs PS PI PO PEff R_rel : Type}
    (c : TransitionContract S I O E Eff)
    (run : ObservedRun S I O E Eff Obs)
    (view : PublicView S I O E Eff PS PI PO PEff)
    (pol : ReleasePolicy S I O E R_rel) :
    HyperRefines Eq c c run run view view pol pol where
  refines        := Refines.refl c
  inv_cover      := fun s hi => ⟨s, hi, rfl⟩
  dom_reflect    := fun _ _ _ heq _ _ hd => heq ▸ hd
  pub_state_fwd  := fun _ _ _ _ h1 h2 hp => by subst h1; subst h2; exact hp
  pub_in_fwd     := fun _ _ hp => hp
  pub_state_back := fun _ _ _ _ h1 h2 hp => by subst h1; subst h2; exact hp
  pub_out_back   := fun _ _ hp => hp
  pub_eff_back   := fun _ _ hp => hp
  auth_iff       := fun _ _ _ _ heq => by subst heq; exact Iff.rfl
  release_fwd    := fun _ _ _ _ _ _ _ _ h1 h2 hr => by subst h1; subst h2; exact hr
  run_sim        := fun _ _ _ heq _ _ _ => by
    subst heq
    exact ⟨Iff.rfl, fun s' out effs obs hr => ⟨s', obs, hr, rfl⟩⟩
  paired_obs_sim := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 _ _ _ _ _ _ _ _ _ hc1 hc2 ha1 ha2 hobs => by
    subst h1; subst h2
    rw [hc1] at ha1; rw [hc2] at ha2
    cases ha1; cases ha2
    exact hobs

/-- Transitivity of `HyperRefines` composing two paired-run simulations. -/
theorem trans
    {Sc Sm Sa I O E Eff ObsC ObsM ObsA PS_C PS_M PS_A PI_C PI_M PI_A PO_C PO_M PO_A
      PEff_C PEff_M PEff_A R_rel : Type}
    {R1 : Sc → Sm → Prop} {R2 : Sm → Sa → Prop}
    {impl : TransitionContract Sc I O E Eff}
    {mid  : TransitionContract Sm I O E Eff}
    {spec : TransitionContract Sa I O E Eff}
    {runC : ObservedRun Sc I O E Eff ObsC}
    {runM : ObservedRun Sm I O E Eff ObsM}
    {runA : ObservedRun Sa I O E Eff ObsA}
    {viewC : PublicView Sc I O E Eff PS_C PI_C PO_C PEff_C}
    {viewM : PublicView Sm I O E Eff PS_M PI_M PO_M PEff_M}
    {viewA : PublicView Sa I O E Eff PS_A PI_A PO_A PEff_A}
    {polC : ReleasePolicy Sc I O E R_rel}
    {polM : ReleasePolicy Sm I O E R_rel}
    {polA : ReleasePolicy Sa I O E R_rel}
    (hmidInv : InvPreserved mid)
    (hrunMSound : ObservedRunSound mid runM)
    (h1 : HyperRefines R1 impl mid runC runM viewC viewM polC polM)
    (h2 : HyperRefines R2 mid spec runM runA viewM viewA polM polA) :
    HyperRefines (relCompInv mid.inv R1 R2) impl spec runC runA viewC viewA polC polA where
  refines := Refines.trans hmidInv h1.refines h2.refines
  inv_cover := by
    intro sc hcInv
    obtain ⟨sm, hmInv, hr1⟩ := h1.inv_cover sc hcInv
    obtain ⟨sa, haInv, hr2⟩ := h2.inv_cover sm hmInv
    exact ⟨sa, haInv, sm, hmInv, hr1, hr2⟩
  dom_reflect := by
    intro sc sa i ⟨sm, hmInv, hr1, hr2⟩ hcInv haInv hcDom
    have hmDom := h1.dom_reflect sc sm i hr1 hcInv hmInv hcDom
    exact h2.dom_reflect sm sa i hr2 hmInv haInv hmDom
  pub_state_fwd := by
    intro sc1 sc2 sa1 sa2 ⟨sm1, _, hr11, hr21⟩ ⟨sm2, _, hr12, hr22⟩ hp
    exact h2.pub_state_fwd sm1 sm2 sa1 sa2 hr21 hr22
      (h1.pub_state_fwd sc1 sc2 sm1 sm2 hr11 hr12 hp)
  pub_in_fwd := fun i1 i2 hp => h2.pub_in_fwd i1 i2 (h1.pub_in_fwd i1 i2 hp)
  pub_state_back := by
    intro sc1 sc2 sa1 sa2 ⟨sm1, _, hr11, hr21⟩ ⟨sm2, _, hr12, hr22⟩ hp
    exact h1.pub_state_back sc1 sc2 sm1 sm2 hr11 hr12
      (h2.pub_state_back sm1 sm2 sa1 sa2 hr21 hr22 hp)
  pub_out_back := fun o1 o2 hp => h1.pub_out_back o1 o2 (h2.pub_out_back o1 o2 hp)
  pub_eff_back := fun e1 e2 hp => h1.pub_eff_back e1 e2 (h2.pub_eff_back e1 e2 hp)
  auth_iff := by
    intro sc sa i o ⟨sm, _, hr1, hr2⟩
    exact (h1.auth_iff sc sm i o hr1).trans (h2.auth_iff sm sa i o hr2)
  release_fwd := by
    intro sc1 sa1 i1 o1 sc2 sa2 i2 o2 ⟨sm1, _, hr11, hr21⟩ ⟨sm2, _, hr12, hr22⟩ hrel
    exact h2.release_fwd sm1 sa1 i1 o1 sm2 sa2 i2 o2 hr21 hr22
      (h1.release_fwd sc1 sm1 i1 o1 sc2 sm2 i2 o2 hr11 hr12 hrel)
  run_sim := by
    intro sc sa i ⟨sm, hmInv, hr1, hr2⟩ hcInv haInv haDom
    have hmDom := h2.refines.dom_preserve sm sa i hr2 hmInv haInv haDom
    have hsim1 := h1.run_sim sc sm i hr1 hcInv hmInv hmDom
    have hsim2 := h2.run_sim sm sa i hr2 hmInv haInv haDom
    refine ⟨hsim1.1.trans hsim2.1, ?_⟩
    intro sc' out effs obsC hrunC
    obtain ⟨sm', obsM, hrunM, hr1'⟩ := hsim1.2 sc' out effs obsC hrunC
    have hmInv' := hmidInv.2 sm i sm' out effs hmInv hmDom (hrunMSound sm i sm' out effs obsM hmInv hmDom hrunM)
    obtain ⟨sa', obsA, hrunA, hr2'⟩ := hsim2.2 sm' out effs obsM hrunM
    exact ⟨sa', obsA, hrunA, sm', hmInv', hr1', hr2'⟩
  paired_obs_sim := by
    intro sc1 sa1 sc2 sa2 i1 i2 sc1' sc2' sa1' sa2' o1 o2 eff1 eff2 obsC1 obsC2 obsA1 obsA2
      ⟨sm1, hmInv1, hr11, hr21⟩ ⟨sm2, hmInv2, hr12, hr22⟩ hcInv1 hcInv2 haInv1 haInv2
      haDom1 haDom2 hpubSC hpubIC hrelC hrunC1 hrunC2 hrunA1 hrunA2 hobsA
    have hmDom1 := h2.refines.dom_preserve sm1 sa1 i1 hr21 hmInv1 haInv1 haDom1
    have hmDom2 := h2.refines.dom_preserve sm2 sa2 i2 hr22 hmInv2 haInv2 haDom2
    have hpubSM := h1.pub_state_fwd sc1 sc2 sm1 sm2 hr11 hr12 hpubSC
    have hpubIM := h1.pub_in_fwd i1 i2 hpubIC
    have hrelM := h1.release_fwd sc1 sm1 i1 o1 sc2 sm2 i2 o2 hr11 hr12 hrelC
    obtain ⟨sm1', obsM1, hrunM1, _⟩ := (h1.run_sim sc1 sm1 i1 hr11 hcInv1 hmInv1 hmDom1).2 sc1' o1 eff1 obsC1 hrunC1
    obtain ⟨sm2', obsM2, hrunM2, _⟩ := (h1.run_sim sc2 sm2 i2 hr12 hcInv2 hmInv2 hmDom2).2 sc2' o2 eff2 obsC2 hrunC2
    have hobsM : obsM1 = obsM2 :=
      h2.paired_obs_sim sm1 sa1 sm2 sa2 i1 i2 sm1' sm2' sa1' sa2' o1 o2 eff1 eff2 obsM1 obsM2 obsA1 obsA2
        hr21 hr22 hmInv1 hmInv2 haInv1 haInv2 haDom1 haDom2 hpubSM hpubIM hrelM hrunM1 hrunM2 hrunA1 hrunA2 hobsA
    exact h1.paired_obs_sim sc1 sm1 sc2 sm2 i1 i2 sc1' sc2' sm1' sm2' o1 o2 eff1 eff2 obsC1 obsC2 obsM1 obsM2
      hr11 hr12 hcInv1 hcInv2 hmInv1 hmInv2 hmDom1 hmDom2 hpubSC hpubIC hrelC hrunC1 hrunC2 hrunM1 hrunM2 hobsM

end HyperRefines

/-! ============================================================================
    4. Finite Distribution Pushforward Refinement (`DistRefines`)
    ============================================================================ -/

/-- Exact rational pushforward refinement between finite distributions (`FinDist` from
    `WrelaCore.Core.HyperProbReflect`): pushing `dImpl` through `proj : A → B` induces the
    EXACT same rational probability mass as `dSpec` on every boolean event `event : B → Bool`. -/
def DistRefines {A B : Type} (proj : A → B) (dImpl : FinDist A) (dSpec : FinDist B) : Prop :=
  ∀ event : B → Bool,
    NNRat.equiv (probOf (FinDist.map proj dImpl) event) (probOf dSpec event)

namespace DistRefines

/-- Reflexivity of pushforward distribution refinement. -/
theorem refl {A : Type} (d : FinDist A) : DistRefines id d d := by
  intro event
  rw [probOf_map]
  exact NNRat.equiv_refl _

/-- Transitivity / composition of pushforward distribution refinement. -/
theorem trans {A B C : Type} {f : A → B} {g : B → C}
    {d1 : FinDist A} {d2 : FinDist B} {d3 : FinDist C}
    (h1 : DistRefines f d1 d2) (h2 : DistRefines g d2 d3) :
    DistRefines (g ∘ f) d1 d3 := by
  intro event
  have h1' := h1 (fun b => event (g b))
  have h2' := h2 event
  rw [probOf_map] at h1' h2' ⊢
  exact NNRat.equiv_trans h1' h2'

/-- Exact rational pushforward refinement implies zero Total Variation distance (`TV = 0`). -/
theorem tvDistance_zero {A B : Type} [DecidableEq B] {proj : A → B}
    {dImpl : FinDist A} {dSpec : FinDist B}
    (hd : DistRefines proj dImpl dSpec) :
    NNRat.equiv (tvDistance (FinDist.map proj dImpl) dSpec) NNRat.zero := by
  apply tvDistance_zero_of_pointwise
  intro b
  exact hd (fun x => decide (x = b))

/-- Exact pushforward refinement preserves exact support (positive rational mass). -/
theorem preserves_support {A B : Type} [DecidableEq B] {proj : A → B}
    {dImpl : FinDist A} {dSpec : FinDist B}
    (hd : DistRefines proj dImpl dSpec) (b : B) :
    0 < (massAt (FinDist.map proj dImpl) b).num ↔ 0 < (massAt dSpec b).num := by
  have heq : NNRat.equiv (massAt (FinDist.map proj dImpl) b) (massAt dSpec b) :=
    hd (fun x => decide (x = b))
  unfold NNRat.equiv at heq
  have hpos1 := (massAt (FinDist.map proj dImpl) b).denPos
  have hpos2 := (massAt dSpec b).denPos
  constructor
  · intro h
    have hmul : 0 < (massAt dSpec b).num * (massAt (FinDist.map proj dImpl) b).den := by
      rw [← heq]
      exact Nat.mul_pos h hpos2
    exact Nat.pos_of_mul_pos_right hmul
  · intro h
    have hmul : 0 < (massAt (FinDist.map proj dImpl) b).num * (massAt dSpec b).den := by
      rw [heq]
      exact Nat.mul_pos h hpos1
    exact Nat.pos_of_mul_pos_right hmul

/-- Fair coin `1/2, 1/2` over `Bool`. -/
def fairCoin : FinDist Bool where
  entries := [(true, ⟨1, 2, by decide⟩), (false, ⟨1, 2, by decide⟩)]
  sumOne  := by decide

/-- Biased coin `1/4, 3/4` over `Bool` — identical support `{true, false}` to `fairCoin`,
    different exact rational measure! -/
def biasedCoin : FinDist Bool where
  entries := [(true, ⟨1, 4, by decide⟩), (false, ⟨3, 4, by decide⟩)]
  sumOne  := by decide

/-- Fundamental counterexample: identical support does NOT imply `DistRefines`!
    `biasedCoin` and `fairCoin` share the exact same support `{true, false}`, yet
    `¬ DistRefines id biasedCoin fairCoin`. -/
theorem same_support_not_distRefines :
    (∀ b : Bool, 0 < (massAt biasedCoin b).num ↔ 0 < (massAt fairCoin b).num) ∧
    ¬ DistRefines id biasedCoin fairCoin := by
  constructor
  · intro b
    cases b <;> decide
  · intro hd
    have htrue := hd (fun b => b)
    have hne : ¬ NNRat.equiv (probOf (FinDist.map id biasedCoin) (fun b => b))
        (probOf fairCoin (fun b => b)) := by decide
    exact hne htrue

end DistRefines

/-! ============================================================================
    5. Crash & Recovery Refinement (`CrashRecoveryRefines`)
    ============================================================================ -/

/-- Durable persistence and crash-recovery interface for a state machine:
    - `durableOf` : projection of state persisted to durable storage
    - `ackOf`     : externally acknowledged durable facts
    - `outboxOf`  : pending durable outbox effects
    - `crashCut`  : legal durable snapshot reachable at a crash boundary from state `s`
    - `recover`   : bounded deterministic state recovery from a durable snapshot. -/
structure DurableSystem (S Durable Ack Outbox : Type) where
  durableOf : S → Durable
  ackOf     : S → Ack
  outboxOf  : S → Outbox
  crashCut  : S → Durable → Prop
  recover   : Durable → S

/-- Crash & recovery refinement `CrashRecoveryRefines`:
    1. Standard functional simulation `Refines R impl spec`.
    2. Related states agree on acknowledged durable facts and pending outbox effects.
    3. Non-vacuity of crash cuts: the clean durable snapshot is ALWAYS an admissible crash
       cut for both `durC` and `durA` (blocks vacuous `crashCut := False` cheats!).
    4. Every legal concrete crash cut recovers into a valid concrete invariant state.
    5. Concrete recovery simulates an ACTUAL abstract crash cut `dA` and recovery
       `durA.recover dA`, re-establishing `R`, both invariants, and preserving both
       concrete and abstract acknowledged durable facts and pending outbox effects! -/
structure CrashRecoveryRefines {Sc Sa I O E Eff DurableC DurableA Ack Outbox : Type}
    (R : Sc → Sa → Prop)
    (impl : TransitionContract Sc I O E Eff)
    (spec : TransitionContract Sa I O E Eff)
    (durC : DurableSystem Sc DurableC Ack Outbox)
    (durA : DurableSystem Sa DurableA Ack Outbox) : Prop where
  refines                : Refines R impl spec
  durable_agree          : ∀ sc sa, R sc sa → impl.inv sc → spec.inv sa →
    durC.ackOf sc = durA.ackOf sa ∧ durC.outboxOf sc = durA.outboxOf sa
  clean_cut_admissible_c : ∀ sc, impl.inv sc → durC.crashCut sc (durC.durableOf sc)
  clean_cut_admissible_a : ∀ sa, spec.inv sa → durA.crashCut sa (durA.durableOf sa)
  crash_cut_valid        : ∀ sc dC, impl.inv sc → durC.crashCut sc dC →
    impl.inv (durC.recover dC)
  recover_sim            : ∀ sc sa dC, R sc sa → impl.inv sc → spec.inv sa →
    durC.crashCut sc dC →
    ∃ dA,
      durA.crashCut sa dA ∧
      impl.inv (durC.recover dC) ∧
      spec.inv (durA.recover dA) ∧
      R (durC.recover dC) (durA.recover dA) ∧
      durC.ackOf (durC.recover dC) = durC.ackOf sc ∧
      durC.outboxOf (durC.recover dC) = durC.outboxOf sc ∧
      durA.ackOf (durA.recover dA) = durA.ackOf sa ∧
      durA.outboxOf (durA.recover dA) = durA.outboxOf sa

namespace CrashRecoveryRefines

/-- Recovery theorem: after any legal concrete crash cut `dC`, concrete recovery
    re-establishes `impl.inv`, simulates an actual abstract crash cut `dA` and recovery
    `durA.recover dA` via `R`, and preserves both acknowledged durable facts and pending
    outbox effects! -/
theorem preserves_ack_and_outbox {Sc Sa I O E Eff DurableC DurableA Ack Outbox : Type}
    {R : Sc → Sa → Prop}
    {impl : TransitionContract Sc I O E Eff}
    {spec : TransitionContract Sa I O E Eff}
    {durC : DurableSystem Sc DurableC Ack Outbox}
    {durA : DurableSystem Sa DurableA Ack Outbox}
    (hcr : CrashRecoveryRefines R impl spec durC durA)
    {sc : Sc} {sa : Sa} {dC : DurableC}
    (hr : R sc sa) (hcInv : impl.inv sc) (hsInv : spec.inv sa)
    (hcut : durC.crashCut sc dC) :
    ∃ dA,
      durA.crashCut sa dA ∧
      impl.inv (durC.recover dC) ∧
      spec.inv (durA.recover dA) ∧
      R (durC.recover dC) (durA.recover dA) ∧
      durC.ackOf (durC.recover dC) = durC.ackOf sc ∧
      durC.outboxOf (durC.recover dC) = durC.outboxOf sc ∧
      durA.ackOf (durA.recover dA) = durA.ackOf sa ∧
      durA.outboxOf (durA.recover dA) = durA.outboxOf sa :=
  hcr.recover_sim sc sa dC hr hcInv hsInv hcut

/-- Post-recovery continuation theorem: after a concrete crash cut and recovery, any valid
    next step on the recovered concrete state continues to simulate `spec` from the
    correspondingly recovered abstract crash cut `durA.recover dA`. -/
theorem continue_after_recovery {Sc Sa I O E Eff DurableC DurableA Ack Outbox : Type}
    {R : Sc → Sa → Prop}
    {impl : TransitionContract Sc I O E Eff}
    {spec : TransitionContract Sa I O E Eff}
    {durC : DurableSystem Sc DurableC Ack Outbox}
    {durA : DurableSystem Sa DurableA Ack Outbox}
    (hcr : CrashRecoveryRefines R impl spec durC durA)
    {sc scNext : Sc} {sa : Sa} {dC : DurableC} {i : I} {out : Outcome O E} {effs : List Eff}
    (hr : R sc sa) (hcInv : impl.inv sc) (hsInv : spec.inv sa)
    (hcut : durC.crashCut sc dC)
    (hdomAfter : ∀ dA, durA.crashCut sa dA → spec.inv (durA.recover dA) →
      R (durC.recover dC) (durA.recover dA) → spec.dom (durA.recover dA) i)
    (hstep : impl.step (durC.recover dC) i scNext out effs) :
    ∃ dA saNext,
      durA.crashCut sa dA ∧
      spec.inv (durA.recover dA) ∧ R (durC.recover dC) (durA.recover dA) ∧
      spec.step (durA.recover dA) i saNext out effs ∧ R scNext saNext := by
  obtain ⟨dA, hcutA, hrecInv, hsaInv', hr', _, _, _, _⟩ :=
    hcr.preserves_ack_and_outbox hr hcInv hsInv hcut
  have hdom' := hdomAfter dA hcutA hsaInv' hr'
  obtain ⟨saNext, hstepA, hrNext⟩ :=
    hcr.refines.step_sim (durC.recover dC) (durA.recover dA) i scNext out effs
      hr' hrecInv hsaInv' hdom' hstep
  exact ⟨dA, saNext, hcutA, hsaInv', hr', hstepA, hrNext⟩

/-- Reflexivity of `CrashRecoveryRefines` for any self-consistent `DurableSystem`. -/
theorem refl {S I O E Eff Durable Ack Outbox : Type}
    (c : TransitionContract S I O E Eff)
    (dur : DurableSystem S Durable Ack Outbox)
    (hclean : ∀ s, c.inv s → dur.crashCut s (dur.durableOf s))
    (hcutInv : ∀ s d, c.inv s → dur.crashCut s d → c.inv (dur.recover d))
    (hcutPres : ∀ s d, c.inv s → dur.crashCut s d →
      dur.ackOf (dur.recover d) = dur.ackOf s ∧ dur.outboxOf (dur.recover d) = dur.outboxOf s) :
    CrashRecoveryRefines Eq c c dur dur where
  refines                := Refines.refl c
  durable_agree          := fun _ _ heq _ _ => by subst heq; exact ⟨rfl, rfl⟩
  clean_cut_admissible_c := hclean
  clean_cut_admissible_a := hclean
  crash_cut_valid        := hcutInv
  recover_sim            := fun s _ d heq hinv _ hcut => by
    subst heq
    have ⟨ha, ho⟩ := hcutPres s d hinv hcut
    exact ⟨d, hcut, hcutInv s d hinv hcut, hcutInv s d hinv hcut, rfl, ha, ho, ha, ho⟩

/-- Pure compositional transitivity of `CrashRecoveryRefines` across an intermediate durable
    system `mid`, directly composing `h1.recover_sim` and `h2.recover_sim` with zero external
    helper assumptions! -/
theorem trans {Sc Sm Sa I O E Eff DurableC DurableM DurableA Ack Outbox : Type}
    {R1 : Sc → Sm → Prop} {R2 : Sm → Sa → Prop}
    {impl : TransitionContract Sc I O E Eff}
    {mid  : TransitionContract Sm I O E Eff}
    {spec : TransitionContract Sa I O E Eff}
    {durC : DurableSystem Sc DurableC Ack Outbox}
    {durM : DurableSystem Sm DurableM Ack Outbox}
    {durA : DurableSystem Sa DurableA Ack Outbox}
    (hmidInv : InvPreserved mid)
    (h1 : CrashRecoveryRefines R1 impl mid durC durM)
    (h2 : CrashRecoveryRefines R2 mid spec durM durA) :
    CrashRecoveryRefines (relCompInv mid.inv R1 R2) impl spec durC durA where
  refines := Refines.trans hmidInv h1.refines h2.refines
  durable_agree := by
    intro sc sa ⟨sm, hmInv, hr1, hr2⟩ hcInv hsInv
    have ⟨ha1, ho1⟩ := h1.durable_agree sc sm hr1 hcInv hmInv
    have ⟨ha2, ho2⟩ := h2.durable_agree sm sa hr2 hmInv hsInv
    exact ⟨ha1.trans ha2, ho1.trans ho2⟩
  clean_cut_admissible_c := h1.clean_cut_admissible_c
  clean_cut_admissible_a := h2.clean_cut_admissible_a
  crash_cut_valid        := h1.crash_cut_valid
  recover_sim := by
    intro sc sa dC ⟨sm, hmInv, hr1, hr2⟩ hcInv hsInv hcutC
    obtain ⟨dM, hcutM, hcInv', hmInv', hr1', haC, hoC, _, _⟩ :=
      h1.recover_sim sc sm dC hr1 hcInv hmInv hcutC
    obtain ⟨dA, hcutA, _, hsInv', hr2', _, _, haA, hoA⟩ :=
      h2.recover_sim sm sa dM hr2 hmInv hsInv hcutM
    exact ⟨dA, hcutA, hcInv', hsInv', ⟨durM.recover dM, hmInv', hr1', hr2'⟩,
      haC, hoC, haA, hoA⟩

end CrashRecoveryRefines

end WrelaCore.Core.Refinement
