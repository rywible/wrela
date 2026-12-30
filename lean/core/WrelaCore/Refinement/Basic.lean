/-
  WrelaCore.Refinement.Basic: Target-neutral unified refinement calculus (AU-R1).

  Factors G4's initialization, domain, step, two-sided acceptance, framing,
  observation projection `π`, additive unit-compatible cost bounds, environment
  assumptions `A`, well-founded hidden-work termination (`WFStutter`), and
  crash/recovery obligations into a single unified judgment:

      Concrete ──[R, π, A, L = deriveLawSet profile]──► Abstract

  Architectural invariants:
  - Target-neutral Tier 0A foundation: imports ONLY `WrelaCore.Core.RelationalContract`
    (zero import path to `WrelaCore.Isa.Rv64`, `WrelaTargets`, or `WrelaCI`).
    Exact bidirectional `↔` correspondence theorems to legacy G4 `WrelaCore.Core.Refinement`
    (`Refines`, `TotalRefines`, `StutterRefines`, `CrashRecoveryRefines`) are machine-checked
    in `WrelaCI.AuRefinementTests` so this core module stays strictly decoupled from
    `WrelaCore.Core.HyperProbReflect` / `WrelaCore.Isa.Rv64`.
  - Contract-derived law set (`deriveLawSet : ContractProfile → LawSet`): core laws
    (initialization, domain, two-sided acceptance, step & observation projection) are
    unconditionally mandatory and cannot be weakened by a producer flag; framing,
    hidden-work termination, unit-compatible cost bounds, environment assumptions,
    and durability are mandated strictly by the contract profile.
  - Nominal unit-tagged cost algebras (`CostUnit`, `CostAlgebra`, `CostBridge`)
    structurally forbid raw cross-ISA cost addition.
  - Pure Lean 4 soundness discipline: strictly `{propext, Quot.sound, Classical.choice}`;
    zero `sorry`, custom axioms, `native_decide`, `bv_decide`, `unsafe`, `partial`,
    `implemented_by`, or floating-point operations.
-/
import WrelaCore.Core.RelationalContract

namespace WrelaCore.Refinement

open WrelaCore.Core.RelationalContract

/-! ============================================================================
    1. Invariant-Carrying Relational Composition
    ============================================================================ -/

/-- Invariant-carrying relational composition `(R1 ;_inv R2) sc sa := ∃ sm, invM sm ∧ R1 sc sm ∧ R2 sm sa`. -/
def relCompInv {Sc Sm Sa : Type} (invM : Sm → Prop)
    (R1 : Sc → Sm → Prop) (R2 : Sm → Sa → Prop) : Sc → Sa → Prop :=
  fun sc sa => ∃ sm, invM sm ∧ R1 sc sm ∧ R2 sm sa

/-! ============================================================================
    2. Contract-Derived Law Set (`ContractProfile → LawSet`)
    ============================================================================ -/

/-- Structural profile declared by the abstract contract and target (never an
    optional producer knob). Determines the mandatory preservation law set `L`. -/
structure ContractProfile where
  hasFraming       : Bool := false
  hasHiddenWork    : Bool := false
  hasCostBound     : Bool := false
  hasEnvAssumption : Bool := false
  hasDurability    : Bool := false
  deriving DecidableEq, BEq, Repr

/-- Pointwise strength ordering on contract profiles (`p1 ≤ p2` iff every feature
    declared by `p1` is also declared by `p2`). -/
def ContractProfile.le (p1 p2 : ContractProfile) : Prop :=
  (p1.hasFraming = true → p2.hasFraming = true) ∧
  (p1.hasHiddenWork = true → p2.hasHiddenWork = true) ∧
  (p1.hasCostBound = true → p2.hasCostBound = true) ∧
  (p1.hasEnvAssumption = true → p2.hasEnvAssumption = true) ∧
  (p1.hasDurability = true → p2.hasDurability = true)

/-- Profile induced by composing `C → B` (under `p1`) with `B → S` (under `p2`),
    parameterized by whether the remaining external premise after discharge is
    unconditionally satisfied (`remUnconditional`).
    Hidden work (`hasHiddenWork := p1.hasHiddenWork`) tracks `C` directly: when
    `p1.hasHiddenWork = false`, `h1.stutter_discipline` forbids silent steps on `C`'s
    invariant states; when `p1.hasHiddenWork = true` and `p2.hasHiddenWork = false`,
    `h2.stutter_discipline` gives `WFStutter` on `B`'s invariant states so `WFStutter.comp`
    composes unconditionally. -/
def ContractProfile.compose (p1 p2 : ContractProfile) (remUnconditional : Bool) :
    ContractProfile where
  hasFraming       := p1.hasFraming && p2.hasFraming
  hasHiddenWork    := p1.hasHiddenWork
  hasCostBound     := p1.hasCostBound && p2.hasCostBound
  hasEnvAssumption := p1.hasEnvAssumption || !remUnconditional
  hasDurability    := p1.hasDurability && p2.hasDurability

/-- Complete preservation law set `L` enforced by `RefinementJudgment`. -/
structure LawSet where
  requireInit          : Bool
  requireDomain        : Bool
  requireTwoSidedAcc   : Bool
  requireStep          : Bool
  requireObsProjection : Bool
  requireFraming       : Bool
  requireWFStutter     : Bool
  requireCostBound     : Bool
  requireEnvAssumption : Bool
  requireCrashRecovery : Bool
  deriving DecidableEq, BEq, Repr

/-- Contract-derived mandatory law set `L := deriveLawSet profile`.
    Core functional and observation laws are ALWAYS `true`; extended obligations
    are derived directly from `profile`. -/
def deriveLawSet (profile : ContractProfile) : LawSet where
  requireInit          := true
  requireDomain        := true
  requireTwoSidedAcc   := true
  requireStep          := true
  requireObsProjection := true
  requireFraming       := profile.hasFraming
  requireWFStutter     := profile.hasHiddenWork
  requireCostBound     := profile.hasCostBound
  requireEnvAssumption := profile.hasEnvAssumption
  requireCrashRecovery := profile.hasDurability

/-- Pointwise inclusion ordering on law sets (`L1 ≤ L2` iff `L2` enforces every
    obligation required by `L1`). -/
def LawSet.le (L1 L2 : LawSet) : Prop :=
  (L1.requireInit = true → L2.requireInit = true) ∧
  (L1.requireDomain = true → L2.requireDomain = true) ∧
  (L1.requireTwoSidedAcc = true → L2.requireTwoSidedAcc = true) ∧
  (L1.requireStep = true → L2.requireStep = true) ∧
  (L1.requireObsProjection = true → L2.requireObsProjection = true) ∧
  (L1.requireFraming = true → L2.requireFraming = true) ∧
  (L1.requireWFStutter = true → L2.requireWFStutter = true) ∧
  (L1.requireCostBound = true → L2.requireCostBound = true) ∧
  (L1.requireEnvAssumption = true → L2.requireEnvAssumption = true) ∧
  (L1.requireCrashRecovery = true → L2.requireCrashRecovery = true)

/-- Core refinement laws are unconditionally mandatory for EVERY `ContractProfile`. -/
theorem deriveLawSet_core_mandatory (profile : ContractProfile) :
    (deriveLawSet profile).requireInit = true ∧
    (deriveLawSet profile).requireDomain = true ∧
    (deriveLawSet profile).requireTwoSidedAcc = true ∧
    (deriveLawSet profile).requireStep = true ∧
    (deriveLawSet profile).requireObsProjection = true :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- `deriveLawSet` is monotone with respect to contract profile strength. -/
theorem deriveLawSet_monotone {p1 p2 : ContractProfile} (hle : ContractProfile.le p1 p2) :
    LawSet.le (deriveLawSet p1) (deriveLawSet p2) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
   hle.1, hle.2.1, hle.2.2.1, hle.2.2.2.1, hle.2.2.2.2⟩

/-- Anti-weakening theorem (core laws): any candidate law set `L'` that drops ANY core
    obligation (`init`, `domain`, `two-sided accept`, `step`, or `obs projection`)
    strictly fails `LawSet.le (deriveLawSet profile) L'`. -/
theorem deriveLawSet_cannot_weaken_core (profile : ContractProfile) (L' : LawSet)
    (hdrop : L'.requireInit = false ∨ L'.requireDomain = false ∨
             L'.requireTwoSidedAcc = false ∨ L'.requireStep = false ∨
             L'.requireObsProjection = false) :
    ¬ LawSet.le (deriveLawSet profile) L' := by
  intro hle
  rcases hdrop with h | h | h | h | h
  · have := hle.1 rfl; rw [h] at this; cases this
  · have := hle.2.1 rfl; rw [h] at this; cases this
  · have := hle.2.2.1 rfl; rw [h] at this; cases this
  · have := hle.2.2.2.1 rfl; rw [h] at this; cases this
  · have := hle.2.2.2.2.1 rfl; rw [h] at this; cases this

/-- Anti-weakening theorem (profile laws): if the contract profile mandates framing,
    hidden-work termination, cost bounds, environment assumptions, or durability, any
    candidate law set `L'` dropping that obligation strictly fails `LawSet.le`. -/
theorem deriveLawSet_cannot_weaken_profile (profile : ContractProfile) (L' : LawSet)
    (hdrop :
      (profile.hasFraming = true ∧ L'.requireFraming = false) ∨
      (profile.hasHiddenWork = true ∧ L'.requireWFStutter = false) ∨
      (profile.hasCostBound = true ∧ L'.requireCostBound = false) ∨
      (profile.hasEnvAssumption = true ∧ L'.requireEnvAssumption = false) ∨
      (profile.hasDurability = true ∧ L'.requireCrashRecovery = false)) :
    ¬ LawSet.le (deriveLawSet profile) L' := by
  intro hle
  rcases hdrop with ⟨hp, hd⟩ | ⟨hp, hd⟩ | ⟨hp, hd⟩ | ⟨hp, hd⟩ | ⟨hp, hd⟩
  · have := hle.2.2.2.2.2.1 hp; rw [hd] at this; cases this
  · have := hle.2.2.2.2.2.2.1 hp; rw [hd] at this; cases this
  · have := hle.2.2.2.2.2.2.2.1 hp; rw [hd] at this; cases this
  · have := hle.2.2.2.2.2.2.2.2.1 hp; rw [hd] at this; cases this
  · have := hle.2.2.2.2.2.2.2.2.2 hp; rw [hd] at this; cases this

/-! ============================================================================
    3. Observation Projection `π` (`ObsMap`)
    ============================================================================ -/

/-- Typed observation projection `π` mapping concrete outcomes and effect traces to
    abstract public observations while preserving accept/reject polarity, event order,
    duplicates, and commit boundaries (`EventProj`). -/
structure ObsMap (OC EC EffC OA EA EffA : Type) where
  mapOk   : OC → OA
  mapErr  : EC → EA
  effProj : EventProj EffC EffA

namespace ObsMap

/-- Project an outcome across `π`, structurally preserving `.ok` vs `.reject`. -/
def mapOutcome {OC EC EffC OA EA EffA : Type}
    (π : ObsMap OC EC EffC OA EA EffA) : Outcome OC EC → Outcome OA EA
  | .ok v     => .ok (π.mapOk v)
  | .reject e => .reject (π.mapErr e)

/-- Project a chronological effect sequence across `π` while hiding internal events
    and preserving exact order and commit boundaries. -/
def projectEffs {OC EC EffC OA EA EffA : Type}
    (π : ObsMap OC EC EffC OA EA EffA) (es : List EffC) : List EffA :=
  π.effProj.projectTrace es

/-- Identity observation map. -/
def id (O E Eff : Type) : ObsMap O E Eff O E Eff where
  mapOk   := fun v => v
  mapErr  := fun e => e
  effProj := ⟨some⟩

/-- Arrow-order composition `π1 ; π2` of observation maps (`C → B → S`). -/
def comp {OC EC EffC OM EM EffM OA EA EffA : Type}
    (π1 : ObsMap OC EC EffC OM EM EffM)
    (π2 : ObsMap OM EM EffM OA EA EffA) :
    ObsMap OC EC EffC OA EA EffA where
  mapOk   := fun v => π2.mapOk (π1.mapOk v)
  mapErr  := fun e => π2.mapErr (π1.mapErr e)
  effProj := π1.effProj.comp π2.effProj

@[simp]
theorem mapOutcome_isOk {OC EC EffC OA EA EffA : Type}
    (π : ObsMap OC EC EffC OA EA EffA) (out : Outcome OC EC) :
    (π.mapOutcome out).isOk = out.isOk := by
  cases out <;> rfl

@[simp]
theorem id_mapOutcome {O E Eff : Type} (out : Outcome O E) :
    (ObsMap.id O E Eff).mapOutcome out = out := by
  cases out <;> rfl

@[simp]
theorem id_projectEffs {O E Eff : Type} (es : List Eff) :
    (ObsMap.id O E Eff).projectEffs es = es := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    unfold projectEffs EventProj.projectTrace ObsMap.id at ih ⊢
    simp [ih]

theorem comp_mapOutcome {OC EC EffC OM EM EffM OA EA EffA : Type}
    (π1 : ObsMap OC EC EffC OM EM EffM)
    (π2 : ObsMap OM EM EffM OA EA EffA)
    (out : Outcome OC EC) :
    (π1.comp π2).mapOutcome out = π2.mapOutcome (π1.mapOutcome out) := by
  cases out <;> rfl

theorem comp_projectEffs {OC EC EffC OM EM EffM OA EA EffA : Type}
    (π1 : ObsMap OC EC EffC OM EM EffM)
    (π2 : ObsMap OM EM EffM OA EA EffA)
    (es : List EffC) :
    (π1.comp π2).projectEffs es = π2.projectEffs (π1.projectEffs es) :=
  EventProj.projectTrace_comp π1.effProj π2.effProj es

theorem projectEffs_append {OC EC EffC OA EA EffA : Type}
    (π : ObsMap OC EC EffC OA EA EffA) (es1 es2 : List EffC) :
    π.projectEffs (es1 ++ es2) = π.projectEffs es1 ++ π.projectEffs es2 :=
  EventProj.projectTrace_append π.effProj es1 es2

theorem comp_assoc
    {O1 E1 Eff1 O2 E2 Eff2 O3 E3 Eff3 O4 E4 Eff4 : Type}
    (π1 : ObsMap O1 E1 Eff1 O2 E2 Eff2)
    (π2 : ObsMap O2 E2 Eff2 O3 E3 Eff3)
    (π3 : ObsMap O3 E3 Eff3 O4 E4 Eff4) :
    (π1.comp π2).comp π3 = π1.comp (π2.comp π3) := by
  cases π1; cases π2; cases π3
  simp only [comp, EventProj.comp]
  congr 1
  congr 1
  funext e
  cases ‹EventProj Eff1 Eff2›.project e <;> rfl

theorem id_comp {OC EC EffC OA EA EffA : Type}
    (π : ObsMap OC EC EffC OA EA EffA) :
    (ObsMap.id OC EC EffC).comp π = π := by
  cases π with
  | mk f g p =>
    cases p
    rfl

theorem comp_id {OC EC EffC OA EA EffA : Type}
    (π : ObsMap OC EC EffC OA EA EffA) :
    π.comp (ObsMap.id OA EA EffA) = π := by
  cases π with
  | mk f g p =>
    cases p with
    | mk proj =>
      simp only [comp, ObsMap.id, EventProj.comp]
      congr 1
      congr 1
      funext e
      cases proj e <;> rfl

end ObsMap

/-! ============================================================================
    4. Environment Assumptions `A(environment, history, input)`
    ============================================================================ -/

/-- Named environment assumption predicate over environment `Env`, chronological
    prior effect history `List Eff`, and arriving input `I`.
    `admissible` structurally blocks vacuous `pred := False` assumption cheats! -/
structure EnvAssumption (Env Eff I : Type) where
  name       : String
  pred       : Env → List Eff → I → Prop
  admissible : ∃ env i, pred env [] i

namespace EnvAssumption

/-- Unconditional environment assumption (requires an inhabited `(Env, I)` witness
    for non-vacuity). -/
def trivial {Env Eff I : Type} (env0 : Env) (i0 : I) : EnvAssumption Env Eff I where
  name       := "unconditional"
  pred       := fun _ _ _ => True
  admissible := ⟨env0, i0, True.intro⟩

/-- Composed external assumption retaining `A1` on concrete history plus any
    undischarged residual `A_rem` pulled back along observation map `π1`. -/
def compose {Env EffC EffM I : Type}
    (A1 : EnvAssumption Env EffC I)
    (proj : EventProj EffC EffM)
    (A_rem : EnvAssumption Env EffM I)
    (hadm : ∃ env i, A1.pred env [] i ∧ A_rem.pred env [] i) :
    EnvAssumption Env EffC I where
  name       := A1.name ++ " ∧ " ++ A_rem.name
  pred       := fun env hist i => A1.pred env hist i ∧ A_rem.pred env (proj.projectTrace hist) i
  admissible := by
    obtain ⟨env, i, h1, h2⟩ := hadm
    exact ⟨env, i, h1, h2⟩

end EnvAssumption

/-- Discharge obligation for composing `C --[π1, A1]--> B --[π2, A2]--> S`:
    under `A1` and remaining external residual `A_rem`, step 1 supplies every premise
    of step 2 (`A2`) on the projected intermediate history `π1.projectEffs hist`. -/
def EnvDischarges {Env EffC EffM I : Type}
    (A1 : EnvAssumption Env EffC I)
    (proj : EventProj EffC EffM)
    (A_rem : EnvAssumption Env EffM I)
    (A2 : EnvAssumption Env EffM I) : Prop :=
  ∀ env hist i,
    A1.pred env hist i →
    A_rem.pred env (proj.projectTrace hist) i →
    A2.pred env (proj.projectTrace hist) i

/-! ============================================================================
    5. Nominal Unit-Compatible Cost Algebras (`CostUnit`, `CostAlgebra`, `CostBridge`)
    ============================================================================ -/

/-- Nominal cost-unit tag identifying an execution or abstract cost domain
    (e.g. `"seat_ops"`, `"sum_ops"`, `"rv64_4axis"`, `"wasm_5axis"`). -/
structure CostUnit where
  tag : String
  deriving DecidableEq, BEq, Repr

/-- Law-carrying additive monotone cost algebra indexed by its nominal `CostUnit`.
    Separates distinct cost models so raw cross-ISA costs can NEVER be added. -/
structure CostAlgebra (u : CostUnit) (Cost : Type) where
  zero         : Cost
  add          : Cost → Cost → Cost
  le           : Cost → Cost → Prop
  le_refl      : ∀ c, le c c
  le_trans     : ∀ a b c, le a b → le b c → le a c
  zero_add     : ∀ c, add zero c = c
  add_zero     : ∀ c, add c zero = c
  add_assoc    : ∀ a b c, add (add a b) c = add a (add b c)
  add_mono     : ∀ a1 a2 b1 b2, le a1 a2 → le b1 b2 → le (add a1 b1) (add a2 b2)
  le_add_right : ∀ a b, le a (add a b)

namespace CostAlgebra

/-- Trivial `Unit` cost algebra for contracts without cost bounds. -/
def unitTrivial : CostAlgebra ⟨"unit_trivial"⟩ Unit where
  zero         := ()
  add          := fun _ _ => ()
  le           := fun _ _ => True
  le_refl      := fun _ => trivial
  le_trans     := fun _ _ _ _ _ => trivial
  zero_add     := fun _ => rfl
  add_zero     := fun _ => rfl
  add_assoc    := fun _ _ _ => rfl
  add_mono     := fun _ _ _ _ _ _ => trivial
  le_add_right := fun _ _ => trivial

/-- Standard additive `Nat` cost algebra tagged with nominal unit `u`. -/
def nat (u : CostUnit) : CostAlgebra u Nat where
  zero         := 0
  add          := Nat.add
  le           := Nat.le
  le_refl      := Nat.le_refl
  le_trans     := fun _ _ _ h1 h2 => Nat.le_trans h1 h2
  zero_add     := Nat.zero_add
  add_zero     := Nat.add_zero
  add_assoc    := Nat.add_assoc
  add_mono     := fun _ _ _ _ h1 h2 => Nat.add_le_add h1 h2
  le_add_right := Nat.le_add_right

end CostAlgebra

/-- Unit-compatible additive order-reflecting cost bridge with bounded overhead from
    `algC` to `algA`. The mandatory witness `unitEq : uC = uA` structurally forbids
    comparing or adding raw costs across incompatible ISA units, and `trans_reflect`
    structurally blocks vacuous zero-collapse or axis-dropping translations. -/
structure CostBridge {uC uA : CostUnit} {CostC CostA : Type}
    (algC : CostAlgebra uC CostC) (algA : CostAlgebra uA CostA) where
  unitEq        : uC = uA
  translate     : CostC → CostA
  trans_zero    : translate algC.zero = algA.zero
  trans_add     : ∀ x y, translate (algC.add x y) = algA.add (translate x) (translate y)
  trans_mono    : ∀ x y, algC.le x y → algA.le (translate x) (translate y)
  trans_reflect : ∀ x y, algA.le (translate x) (translate y) → algC.le x y
  overhead      : CostA

namespace CostBridge

/-- Zero-overhead identity cost bridge. -/
def id {u : CostUnit} {Cost : Type} (alg : CostAlgebra u Cost) : CostBridge alg alg where
  unitEq        := rfl
  translate     := fun c => c
  trans_zero    := rfl
  trans_add     := fun _ _ => rfl
  trans_mono    := fun _ _ h => h
  trans_reflect := fun _ _ h => h
  overhead      := alg.zero

/-- Same-algebra cost bridge with explicit additive overhead `ov`. -/
def ofSameAlg {u : CostUnit} {Cost : Type} (alg : CostAlgebra u Cost) (ov : Cost) :
    CostBridge alg alg where
  unitEq        := rfl
  translate     := fun c => c
  trans_zero    := rfl
  trans_add     := fun _ _ => rfl
  trans_mono    := fun _ _ h => h
  trans_reflect := fun _ _ h => h
  overhead      := ov

/-- Compose two compatible-unit cost bridges, summing overheads in `algA`. -/
def comp {uC uM uA : CostUnit} {CostC CostM CostA : Type}
    {algC : CostAlgebra uC CostC}
    {algM : CostAlgebra uM CostM}
    {algA : CostAlgebra uA CostA}
    (b1 : CostBridge algC algM)
    (b2 : CostBridge algM algA) :
    CostBridge algC algA where
  unitEq        := b1.unitEq.trans b2.unitEq
  translate     := fun c => b2.translate (b1.translate c)
  trans_zero    := by rw [b1.trans_zero, b2.trans_zero]
  trans_add     := fun x y => by rw [b1.trans_add, b2.trans_add]
  trans_mono    := fun x y h => b2.trans_mono _ _ (b1.trans_mono x y h)
  trans_reflect := fun x y h => b1.trans_reflect x y (b2.trans_reflect _ _ h)
  overhead      := algA.add b2.overhead (b2.translate b1.overhead)

/-- Raw cross-ISA / cross-unit cost bridging is mathematically impossible whenever `uC ≠ uA`. -/
theorem cross_unit_impossible {uC uA : CostUnit} {CostC CostA : Type}
    {algC : CostAlgebra uC CostC} {algA : CostAlgebra uA CostA}
    (hne : uC ≠ uA) : CostBridge algC algA → False :=
  fun b => hne b.unitEq

end CostBridge

/-! ============================================================================
    6. Durability Interface & Unified Layer System
    ============================================================================ -/

/-- Target-neutral durable persistence and crash-recovery interface for a layer. -/
structure DurableInterface (S Durable Ack Outbox : Type) where
  durableOf : S → Durable
  ackOf     : S → Ack
  outboxOf  : S → Outbox
  crashCut  : S → Durable → Prop
  recover   : Durable → S

/-- Trivial self-consistent durable interface for non-durable layers. -/
def DurableInterface.trivial (S : Type) : DurableInterface S S Unit Unit where
  durableOf := fun s => s
  ackOf     := fun _ => ()
  outboxOf  := fun _ => ()
  crashCut  := fun s d => d = s
  recover   := fun d => d

/-- Unified target-neutral layer specification bundling a `TransitionContract`,
    internal silent steps, input-parameterized frame projection, unit-tagged cost
    measure, and durable crash/recovery interface. -/
structure LayerSystem (u : CostUnit) (Cost S I O E Eff F Durable Ack Outbox : Type) where
  contract   : TransitionContract S I O E Eff
  silent     : S → S → Prop
  silent_inv : ∀ s s', contract.inv s → silent s s' → contract.inv s'
  frameOf    : I → S → F
  costAlg    : CostAlgebra u Cost
  costOf     : S → I → Cost
  durable    : DurableInterface S Durable Ack Outbox

/-- Lift a plain `TransitionContract` into a `LayerSystem` with zero silent steps,
    unit frame, trivial cost, and trivial durability. -/
def LayerSystem.ofContract {S I O E Eff : Type} (c : TransitionContract S I O E Eff) :
    LayerSystem ⟨"unit_trivial"⟩ Unit S I O E Eff Unit S Unit Unit where
  contract   := c
  silent     := fun _ _ => False
  silent_inv := fun _ _ _ h => False.elim h
  frameOf    := fun _ _ => ()
  costAlg    := CostAlgebra.unitTrivial
  costOf     := fun _ _ => ()
  durable    := DurableInterface.trivial S

/-! ============================================================================
    7. Profile-Derived Preservation Laws (`WFStutter`, `FrameLaw`, `CostBoundLaw`, `CrashRecoveryLaw`)
    ============================================================================ -/

/-- Well-founded hidden-work termination (`WFStutter`):
    every internal silent step of `impl` either preserves `R` while strictly decreasing
    a well-founded rank (blocking infinite internal stutter / livelock), or simulates
    an internal silent step of `spec`. Packaging `(α, lt, Rrank)` existentially in
    `Prop` yields unconditional relational composition without requiring functional
    intermediate state projections. -/
structure WFStutter
    {uC uA : CostUnit} {CostC CostA Sc Sa I OC EC EffC OA EA EffA F DC DA Ack Out : Type}
    (R : Sc → Sa → Prop)
    (impl : LayerSystem uC CostC Sc I OC EC EffC F DC Ack Out)
    (spec : LayerSystem uA CostA Sa I OA EA EffA F DA Ack Out) : Prop where
  exists_rank :
    ∃ (α : Type) (lt : α → α → Prop) (Rrank : α → Sc → Sa → Prop),
      WellFounded lt ∧
      (∀ sc sa, R sc sa ↔ ∃ r, Rrank r sc sa) ∧
      (∀ r sc sa sc',
        Rrank r sc sa → impl.contract.inv sc → spec.contract.inv sa →
        impl.silent sc sc' →
        (∃ r', lt r' r ∧ Rrank r' sc' sa) ∨
        (∃ sa' r', spec.silent sa sa' ∧ Rrank r' sc' sa'))

namespace WFStutter

/-- Construct `WFStutter` from a functional rank `rank : Sc → α` and well-founded
    order `lt` (direct correspondence with G4 `StutterRefines` / `StutterRefinesSys`). -/
theorem ofRankFn
    {uC uA : CostUnit} {CostC CostA Sc Sa I OC EC EffC OA EA EffA F DC DA Ack Out α : Type}
    {R : Sc → Sa → Prop}
    {impl : LayerSystem uC CostC Sc I OC EC EffC F DC Ack Out}
    {spec : LayerSystem uA CostA Sa I OA EA EffA F DA Ack Out}
    (lt : α → α → Prop) (rank : Sc → α) (wf : WellFounded lt)
    (hsil : ∀ sc sa sc', R sc sa → impl.contract.inv sc → spec.contract.inv sa →
      impl.silent sc sc' →
      (R sc' sa ∧ lt (rank sc') (rank sc)) ∨ (∃ sa', spec.silent sa sa' ∧ R sc' sa')) :
    WFStutter R impl spec := by
  refine ⟨⟨α, lt, fun r sc sa => R sc sa ∧ r = rank sc, wf, ?_, ?_⟩⟩
  · intro sc sa
    exact ⟨fun hr => ⟨rank sc, hr, rfl⟩, fun ⟨_, hr, _⟩ => hr⟩
  · intro r sc sa sc' ⟨hr, hreq⟩ hcInv hsInv hstep
    subst hreq
    rcases hsil sc sa sc' hr hcInv hsInv hstep with ⟨hr', hlt⟩ | ⟨sa', hsilA, hr'⟩
    · exact Or.inl ⟨rank sc', hlt, hr', rfl⟩
    · exact Or.inr ⟨sa', rank sc', hsilA, hr', rfl⟩

/-- Any concrete layer with zero silent steps trivially satisfies `WFStutter`. -/
theorem ofNoSilent
    {uC uA : CostUnit} {CostC CostA Sc Sa I OC EC EffC OA EA EffA F DC DA Ack Out : Type}
    {R : Sc → Sa → Prop}
    {impl : LayerSystem uC CostC Sc I OC EC EffC F DC Ack Out}
    {spec : LayerSystem uA CostA Sa I OA EA EffA F DA Ack Out}
    (hno : ∀ sc sc', ¬ impl.silent sc sc') :
    WFStutter R impl spec :=
  ofRankFn (· < ·) (fun _ => (0 : Nat)) Nat.lt_wfRel.wf
    (fun sc _ sc' _ _ _ h => False.elim (hno sc sc' h))

/-- Impossibility of infinite hidden stuttering (livelock): whenever `spec` has no
    silent steps, `WFStutter` mathematically rules out ANY infinite chain `f : Nat → Sc`
    of concrete silent transitions from a related invariant state. -/
theorem no_infinite_silent
    {uC uA : CostUnit} {CostC CostA Sc Sa I OC EC EffC OA EA EffA F DC DA Ack Out : Type}
    {R : Sc → Sa → Prop}
    {impl : LayerSystem uC CostC Sc I OC EC EffC F DC Ack Out}
    {spec : LayerSystem uA CostA Sa I OA EA EffA F DA Ack Out}
    (hwf : WFStutter R impl spec)
    (hnoSpec : ∀ sa sa', ¬ spec.silent sa sa')
    (sa : Sa) (hsInv : spec.contract.inv sa)
    (f : Nat → Sc)
    (h0R : R (f 0) sa) (h0Inv : impl.contract.inv (f 0))
    (hsteps : ∀ k, impl.silent (f k) (f (k + 1))) : False := by
  obtain ⟨α, lt, Rrank, wf, hiff, hsil⟩ := hwf.exists_rank
  obtain ⟨r0, hr0⟩ := (hiff (f 0) sa).mp h0R
  suffices ∀ (a : α) (k : Nat), Rrank a (f k) sa → impl.contract.inv (f k) → False by
    exact this r0 0 hr0 h0Inv
  intro a
  refine wf.induction
    (C := fun x => ∀ k, Rrank x (f k) sa → impl.contract.inv (f k) → False) a ?_
  intro x ih k hrx hinvk
  rcases hsil x (f k) sa (f (k + 1)) hrx hinvk hsInv (hsteps k) with
    ⟨r', hlt, hr'⟩ | ⟨sa', _, hsilA, _⟩
  · exact ih r' hlt (k + 1) hr' (impl.silent_inv (f k) (f (k + 1)) hinvk (hsteps k))
  · exact hnoSpec sa sa' hsilA

/-- Any silent self-loop on a related invariant state refutes `WFStutter` when `spec`
    has no silent steps. -/
theorem no_silent_self_loop
    {uC uA : CostUnit} {CostC CostA Sc Sa I OC EC EffC OA EA EffA F DC DA Ack Out : Type}
    {R : Sc → Sa → Prop}
    {impl : LayerSystem uC CostC Sc I OC EC EffC F DC Ack Out}
    {spec : LayerSystem uA CostA Sa I OA EA EffA F DA Ack Out}
    (hnoSpec : ∀ sa sa', ¬ spec.silent sa sa')
    {sc : Sc} {sa : Sa}
    (hr : R sc sa) (hcInv : impl.contract.inv sc) (hsInv : spec.contract.inv sa)
    (hloop : impl.silent sc sc) :
    ¬ WFStutter R impl spec := by
  intro hwf
  exact hwf.no_infinite_silent hnoSpec sa hsInv (fun _ => sc) hr hcInv (fun _ => hloop)

/-- Reflexive-transitive closure of a layer's internal hidden steps (`impl.silent`). -/
inductive SilentStar
    {u : CostUnit} {Cost S I O E Eff F D Ack Out : Type}
    (sys : LayerSystem u Cost S I O E Eff F D Ack Out) : S → S → Prop where
  | refl (s : S) : SilentStar sys s s
  | step {s s1 s2 : S} : sys.silent s s1 → SilentStar sys s1 s2 → SilentStar sys s s2

/-- Hidden-work termination & progress theorem: whenever `spec` has no silent steps,
    every related invariant state of `impl` reaches a quiescent state `sc*` (where no
    further hidden work is enabled) in finitely many silent steps while preserving `R`
    and `impl.contract.inv` — formally justifying that hidden work cannot starve visible
    progress under weak fairness. -/
theorem reaches_quiescent
    {uC uA : CostUnit} {CostC CostA Sc Sa I OC EC EffC OA EA EffA F DC DA Ack Out : Type}
    {R : Sc → Sa → Prop}
    {impl : LayerSystem uC CostC Sc I OC EC EffC F DC Ack Out}
    {spec : LayerSystem uA CostA Sa I OA EA EffA F DA Ack Out}
    (hwf : WFStutter R impl spec)
    (hnoSpec : ∀ sa sa', ¬ spec.silent sa sa')
    {sc : Sc} {sa : Sa}
    (hr : R sc sa) (hcInv : impl.contract.inv sc) (hsInv : spec.contract.inv sa) :
    ∃ sc', SilentStar impl sc sc' ∧ impl.contract.inv sc' ∧ R sc' sa ∧
      ∀ sc'', ¬ impl.silent sc' sc'' := by
  obtain ⟨α, lt, Rrank, wf, hiff, hsil⟩ := hwf.exists_rank
  obtain ⟨r0, hr0⟩ := (hiff sc sa).mp hr
  suffices ∀ (a : α) (s : Sc), Rrank a s sa → impl.contract.inv s →
      ∃ s', SilentStar impl s s' ∧ impl.contract.inv s' ∧ R s' sa ∧
        ∀ s'', ¬ impl.silent s' s'' by
    exact this r0 sc hr0 hcInv
  intro a
  refine wf.induction
    (C := fun x => ∀ s, Rrank x s sa → impl.contract.inv s →
      ∃ s', SilentStar impl s s' ∧ impl.contract.inv s' ∧ R s' sa ∧
        ∀ s'', ¬ impl.silent s' s'') a ?_
  intro x ih s hrx hinvS
  by_cases hen : ∃ s1, impl.silent s s1
  · obtain ⟨s1, hstep⟩ := hen
    rcases hsil x s sa s1 hrx hinvS hsInv hstep with
      ⟨r', hlt, hr'⟩ | ⟨sa', _, hsilA, _⟩
    · have hinv1 := impl.silent_inv s s1 hinvS hstep
      obtain ⟨s', hstar, hinv', hr', hquiesc⟩ := ih r' hlt s1 hr' hinv1
      exact ⟨s', SilentStar.step hstep hstar, hinv', hr', hquiesc⟩
    · exact False.elim (hnoSpec sa sa' hsilA)
  · refine ⟨s, SilentStar.refl s, hinvS, (hiff s sa).mpr ⟨x, hrx⟩, ?_⟩
    intro s'' hst
    exact hen ⟨s'', hst⟩

end WFStutter

/-- Compatible framing obligation: concrete and abstract frames agree across `R` and
    every covered concrete step preserves the frame untouched. -/
def FrameLaw {Sc Sa I OC EC EffC OA EA EffA F Env : Type}
    (R : Sc → Sa → Prop)
    (A : EnvAssumption Env EffC I)
    (impl : TransitionContract Sc I OC EC EffC)
    (spec : TransitionContract Sa I OA EA EffA)
    (frameC : I → Sc → F)
    (frameA : I → Sa → F) : Prop :=
  (∀ sc sa i, R sc sa → impl.inv sc → spec.inv sa → frameC i sc = frameA i sa) ∧
  (∀ env hist sc sa i sc' outC effsC,
    A.pred env hist i → R sc sa → impl.inv sc → spec.inv sa → spec.dom sa i →
    impl.step sc i sc' outC effsC → frameC i sc' = frameC i sc)

/-- Unit-compatible additive cost bound obligation: under `A`, translated concrete
    step cost is bounded by abstract step cost plus bounded additive overhead. -/
def CostBoundLaw {uC uA : CostUnit} {CostC CostA Sc Sa I OC EC EffC OA EA EffA Env : Type}
    (R : Sc → Sa → Prop)
    (A : EnvAssumption Env EffC I)
    (impl : TransitionContract Sc I OC EC EffC)
    (spec : TransitionContract Sa I OA EA EffA)
    {algC : CostAlgebra uC CostC} {algA : CostAlgebra uA CostA}
    (costC : Sc → I → CostC) (costA : Sa → I → CostA)
    (bridge : CostBridge algC algA) : Prop :=
  ∀ env hist sc sa i,
    A.pred env hist i → R sc sa → impl.inv sc → spec.inv sa → spec.dom sa i →
    algA.le (bridge.translate (costC sc i)) (algA.add (costA sa i) bridge.overhead)

/-- Crash & recovery simulation obligation preserving abstraction `R`, invariants,
    non-vacuous crash cuts, acknowledged durable facts, and pending outbox effects. -/
structure CrashRecoveryLaw {Sc Sa I OC EC EffC OA EA EffA DurableC DurableA Ack Outbox : Type}
    (R : Sc → Sa → Prop)
    (impl : TransitionContract Sc I OC EC EffC)
    (spec : TransitionContract Sa I OA EA EffA)
    (durC : DurableInterface Sc DurableC Ack Outbox)
    (durA : DurableInterface Sa DurableA Ack Outbox) : Prop where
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

/-! ============================================================================
    8. The Unified Refinement Judgment (`RefinementJudgment` & `TotalRefinementJudgment`)
    ============================================================================ -/

/-- Unified target-neutral refinement judgment:
      `impl ──[R, π, A, L = deriveLawSet profile]──► spec`

    Parameterizes all preservation obligations by the contract-derived law set
    `deriveLawSet profile`. Core laws (`init`, `dom`, two-sided `accept`, `step` with
    observation projection `π`) are unconditionally enforced; `env_discipline` prevents
    smuggling unapproved environment assumptions when `profile.hasEnvAssumption = false`;
    framing, well-founded hidden work, unit-compatible cost bounds, and crash recovery
    are enforced whenever `deriveLawSet profile` mandates them. -/
structure RefinementJudgment
    {uC uA : CostUnit} {CostC CostA Sc Sa I OC EC EffC OA EA EffA F DC DA Ack Out Env : Type}
    (profile : ContractProfile)
    (R : Sc → Sa → Prop)
    (π : ObsMap OC EC EffC OA EA EffA)
    (A : EnvAssumption Env EffC I)
    (impl : LayerSystem uC CostC Sc I OC EC EffC F DC Ack Out)
    (spec : LayerSystem uA CostA Sa I OA EA EffA F DA Ack Out)
    (costBridge : CostBridge impl.costAlg spec.costAlg) : Prop where
  init_sim :
    (deriveLawSet profile).requireInit = true →
    ∀ sc, impl.contract.init sc → ∃ sa, spec.contract.init sa ∧ R sc sa
  dom_preserve :
    (deriveLawSet profile).requireDomain = true →
    ∀ env hist sc sa i,
      A.pred env hist i → R sc sa → impl.contract.inv sc → spec.contract.inv sa →
      spec.contract.dom sa i → impl.contract.dom sc i
  accept_preserve :
    (deriveLawSet profile).requireTwoSidedAcc = true →
    ∀ env hist sc sa i,
      A.pred env hist i → R sc sa → impl.contract.inv sc → spec.contract.inv sa →
      spec.contract.dom sa i → (impl.contract.accept sc i ↔ spec.contract.accept sa i)
  step_sim :
    (deriveLawSet profile).requireStep = true →
    (deriveLawSet profile).requireObsProjection = true →
    ∀ env hist sc sa i sc' outC effsC,
      A.pred env hist i → R sc sa → impl.contract.inv sc → spec.contract.inv sa →
      spec.contract.dom sa i → impl.contract.step sc i sc' outC effsC →
      ∃ sa', spec.contract.step sa i sa' (π.mapOutcome outC) (π.projectEffs effsC) ∧ R sc' sa'
  env_discipline :
    (deriveLawSet profile).requireEnvAssumption = false →
    ∀ env hist i, A.pred env hist i
  frame_law :
    (deriveLawSet profile).requireFraming = true →
    FrameLaw R A impl.contract spec.contract impl.frameOf spec.frameOf
  stutter_law :
    (deriveLawSet profile).requireWFStutter = true →
    WFStutter R impl spec
  stutter_discipline :
    (deriveLawSet profile).requireWFStutter = false →
    ∀ sc sc', impl.contract.inv sc → ¬ impl.silent sc sc'
  cost_law :
    (deriveLawSet profile).requireCostBound = true →
    CostBoundLaw R A impl.contract spec.contract impl.costOf spec.costOf costBridge
  recovery_law :
    (deriveLawSet profile).requireCrashRecovery = true →
    CrashRecoveryLaw R impl.contract spec.contract impl.durable spec.durable

/-- Total unified refinement judgment pairing `WellFormedContract impl.contract` with
    `RefinementJudgment`. Eliminates empty-step and Garden-of-Eden vacuity by enforcing
    `InvPreserved`, `AcceptIffLaw`, `TotalOnDomain`, `RejectPreservesLaw`, and reachable
    `NonVacuousContract` on `impl`. -/
def TotalRefinementJudgment
    {uC uA : CostUnit} {CostC CostA Sc Sa I OC EC EffC OA EA EffA F DC DA Ack Out Env : Type}
    (profile : ContractProfile)
    (R : Sc → Sa → Prop)
    (π : ObsMap OC EC EffC OA EA EffA)
    (A : EnvAssumption Env EffC I)
    (impl : LayerSystem uC CostC Sc I OC EC EffC F DC Ack Out)
    (spec : LayerSystem uA CostA Sa I OA EA EffA F DA Ack Out)
    (costBridge : CostBridge impl.costAlg spec.costAlg) : Prop :=
  WellFormedContract impl.contract ∧ RefinementJudgment profile R π A impl spec costBridge

/-! ============================================================================
    9. Direct Refutation Principles on `RefinementJudgment`
    ============================================================================ -/

namespace RefinementJudgment

/-- Any concrete narrowing of the abstract domain (on an admissible assumption point)
    strictly refutes `RefinementJudgment`. -/
theorem refute_narrowed_domain
    {uC uA : CostUnit} {CostC CostA Sc Sa I OC EC EffC OA EA EffA F DC DA Ack Out Env : Type}
    {profile : ContractProfile} {R : Sc → Sa → Prop} {π : ObsMap OC EC EffC OA EA EffA}
    {A : EnvAssumption Env EffC I}
    {impl : LayerSystem uC CostC Sc I OC EC EffC F DC Ack Out}
    {spec : LayerSystem uA CostA Sa I OA EA EffA F DA Ack Out}
    {costBridge : CostBridge impl.costAlg spec.costAlg}
    {env : Env} {hist : List EffC} {sc : Sc} {sa : Sa} {i : I}
    (hA : A.pred env hist i) (hR : R sc sa)
    (hcInv : impl.contract.inv sc) (hsInv : spec.contract.inv sa)
    (hsDom : spec.contract.dom sa i) (hnotDom : ¬ impl.contract.dom sc i) :
    ¬ RefinementJudgment profile R π A impl spec costBridge := by
  intro hj
  exact hnotDom (hj.dom_preserve rfl env hist sc sa i hA hR hcInv hsInv hsDom)

/-- Any invented rejection (concrete `¬ impl.accept` where abstract `spec.accept` holds)
    strictly refutes `RefinementJudgment`. -/
theorem refute_invented_rejection
    {uC uA : CostUnit} {CostC CostA Sc Sa I OC EC EffC OA EA EffA F DC DA Ack Out Env : Type}
    {profile : ContractProfile} {R : Sc → Sa → Prop} {π : ObsMap OC EC EffC OA EA EffA}
    {A : EnvAssumption Env EffC I}
    {impl : LayerSystem uC CostC Sc I OC EC EffC F DC Ack Out}
    {spec : LayerSystem uA CostA Sa I OA EA EffA F DA Ack Out}
    {costBridge : CostBridge impl.costAlg spec.costAlg}
    {env : Env} {hist : List EffC} {sc : Sc} {sa : Sa} {i : I}
    (hA : A.pred env hist i) (hR : R sc sa)
    (hcInv : impl.contract.inv sc) (hsInv : spec.contract.inv sa)
    (hsDom : spec.contract.dom sa i)
    (hsAcc : spec.contract.accept sa i) (hnotAcc : ¬ impl.contract.accept sc i) :
    ¬ RefinementJudgment profile R π A impl spec costBridge := by
  intro hj
  exact hnotAcc ((hj.accept_preserve rfl env hist sc sa i hA hR hcInv hsInv hsDom).mpr hsAcc)

/-- Any concrete step whose projected effects `π.projectEffs effsC` fail to match every
    admissible abstract step (e.g. a dropped visible event) strictly refutes `RefinementJudgment`. -/
theorem refute_lost_visible_event
    {uC uA : CostUnit} {CostC CostA Sc Sa I OC EC EffC OA EA EffA F DC DA Ack Out Env : Type}
    {profile : ContractProfile} {R : Sc → Sa → Prop} {π : ObsMap OC EC EffC OA EA EffA}
    {A : EnvAssumption Env EffC I}
    {impl : LayerSystem uC CostC Sc I OC EC EffC F DC Ack Out}
    {spec : LayerSystem uA CostA Sa I OA EA EffA F DA Ack Out}
    {costBridge : CostBridge impl.costAlg spec.costAlg}
    {env : Env} {hist : List EffC} {sc sc' : Sc} {sa : Sa} {i : I}
    {outC : Outcome OC EC} {effsC : List EffC}
    (hA : A.pred env hist i) (hR : R sc sa)
    (hcInv : impl.contract.inv sc) (hsInv : spec.contract.inv sa)
    (hsDom : spec.contract.dom sa i) (hstep : impl.contract.step sc i sc' outC effsC)
    (hnoMatch : ∀ sa', ¬ spec.contract.step sa i sa' (π.mapOutcome outC) (π.projectEffs effsC)) :
    ¬ RefinementJudgment profile R π A impl spec costBridge := by
  intro hj
  obtain ⟨sa', hstepA, _⟩ := hj.step_sim rfl rfl env hist sc sa i sc' outC effsC hA hR hcInv hsInv hsDom hstep
  exact hnoMatch sa' hstepA

/-- Any infinite hidden stutter sequence (whenever `spec` has no silent steps) strictly
    refutes `RefinementJudgment` for EVERY `ContractProfile`:
    - when `profile.hasHiddenWork = true`, `stutter_law` (`WFStutter`) forbids infinite
      silent chains;
    - when `profile.hasHiddenWork = false`, `stutter_discipline` forbids any silent step
      on invariant concrete states. -/
theorem refute_hidden_nontermination
    {uC uA : CostUnit} {CostC CostA Sc Sa I OC EC EffC OA EA EffA F DC DA Ack Out Env : Type}
    {profile : ContractProfile} {R : Sc → Sa → Prop} {π : ObsMap OC EC EffC OA EA EffA}
    {A : EnvAssumption Env EffC I}
    {impl : LayerSystem uC CostC Sc I OC EC EffC F DC Ack Out}
    {spec : LayerSystem uA CostA Sa I OA EA EffA F DA Ack Out}
    {costBridge : CostBridge impl.costAlg spec.costAlg}
    (hnoSpec : ∀ sa sa', ¬ spec.silent sa sa')
    {sa : Sa} (hsInv : spec.contract.inv sa)
    (f : Nat → Sc) (h0R : R (f 0) sa) (h0Inv : impl.contract.inv (f 0))
    (hsteps : ∀ k, impl.silent (f k) (f (k + 1))) :
    ¬ RefinementJudgment profile R π A impl spec costBridge := by
  intro hj
  cases hp : profile.hasHiddenWork with
  | true =>
    exact (hj.stutter_law hp).no_infinite_silent hnoSpec sa hsInv f h0R h0Inv hsteps
  | false =>
    exact hj.stutter_discipline hp (f 0) (f 1) h0Inv (hsteps 0)

/-- When `profile.hasEnvAssumption = false`, a producer cannot smuggle an unapproved
    environment restriction `A`: any point `(env, hist, i)` rejected by `A` refutes
    `RefinementJudgment`. -/
theorem refute_smuggled_assumption
    {uC uA : CostUnit} {CostC CostA Sc Sa I OC EC EffC OA EA EffA F DC DA Ack Out Env : Type}
    {profile : ContractProfile} {R : Sc → Sa → Prop} {π : ObsMap OC EC EffC OA EA EffA}
    {A : EnvAssumption Env EffC I}
    {impl : LayerSystem uC CostC Sc I OC EC EffC F DC Ack Out}
    {spec : LayerSystem uA CostA Sa I OA EA EffA F DA Ack Out}
    {costBridge : CostBridge impl.costAlg spec.costAlg}
    (hnoEnv : profile.hasEnvAssumption = false)
    {env : Env} {hist : List EffC} {i : I}
    (hnotA : ¬ A.pred env hist i) :
    ¬ RefinementJudgment profile R π A impl spec costBridge := by
  intro hj
  exact hnotA (hj.env_discipline hnoEnv env hist i)

end RefinementJudgment

end WrelaCore.Refinement
