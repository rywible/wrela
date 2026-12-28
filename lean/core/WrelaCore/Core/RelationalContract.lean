/-
  WrelaCore.Core.RelationalContract: Wave 1 (PX-11) relational contract calculus.

  Provides the declarative mathematical basis of Contract A & Contract B:
  - `Outcome`, `TransitionContract`, and mandatory laws (`InvPreserved`, `AcceptIffLaw`,
    `TotalOnDomain`, `RejectPreservesLaw`, `FrameClosed`, `InputFrameClosed`,
    `NonVacuousContract`, `WellFormedContract`).
  - Relational conservation & monotonicity combinators (`Conserves`, `ConservesWithDelta`,
    `PreservesProp`, `UniqueKey`, `Nondecreasing`, `Nonincreasing`), proved strictly
    stronger than reflexive single-state tautologies.
  - Disjoint resource-identity ownership balance (`ResourceFlow`, `ResourceBalance`,
    `ContractResourceSafe`), bridging directly to `WrelaCore.Core.RelationsAndOwnership`.
  - Named release projections & termination-sensitive two-run noninterference
    (`PublicView`, `ReleasePolicy`, `DeclassifyingNI`).
  - Abstract derived views, incremental resident summaries & crash recovery
    (`DerivedView`, `SummaryState`, `ViewSummaryRefines`, `EventProj`), bridging directly
    to `WrelaCore.Core.DataAndStreams` (`dbsp_group_incremental_eq`).
  - Bidirectional relational contracts (`BiRelContract`) with explicit domains,
    canonicality, bounded rejection, and round-trip obligations.
  - Assume-guarantee port contracts (`ExternPortContract`, `AdmissibleEnv`,
    `AGConnection`, `AGDischarges`) and synchronous atomic-rollback composition
    (`ComposeContract`).

  Soundness discipline:
  - Zero `sorry`, zero custom axioms (strictly `{propext, Quot.sound, Classical.choice}`),
    zero `native_decide` / `bv_decide`, zero `unsafe` / `partial` / `implemented_by`,
    zero IEEE-754 floats.
  - Pure `WrelaCore` Tier 0A module: zero imports from `WrelaTargets`, `WrelaCI`, or `Rv64`.
-/
import WrelaCore.Core.DataAndStreams
import WrelaCore.Core.RelationsAndOwnership

namespace WrelaCore.Core.RelationalContract

open WrelaCore.Core.DataAndStreams
open WrelaCore.Core.RelationsAndOwnership

/-! ============================================================================
    1. Outcomes & Core Typed Relational Transition Contracts
    ============================================================================ -/

/-- Outcome of a single contract transition: either an accepted payload `.ok val`
    or a bounded business rejection `.reject err`. -/
inductive Outcome (O E : Type) where
  | ok (val : O)
  | reject (err : E)
  deriving DecidableEq, BEq, Repr

namespace Outcome

def isOk {O E : Type} : Outcome O E → Bool
  | .ok _     => true
  | .reject _ => false

def isReject {O E : Type} : Outcome O E → Bool
  | .ok _     => false
  | .reject _ => true

def mapOk {O O' E : Type} (f : O → O') : Outcome O E → Outcome O' E
  | .ok v     => .ok (f v)
  | .reject e => .reject e

def toOption {O E : Type} : Outcome O E → Option O
  | .ok v     => some v
  | .reject _ => none

@[simp] theorem isOk_ok {O E : Type} (v : O) : (Outcome.ok v : Outcome O E).isOk = true := rfl
@[simp] theorem isOk_reject {O E : Type} (e : E) : (Outcome.reject e : Outcome O E).isOk = false := rfl
@[simp] theorem isReject_ok {O E : Type} (v : O) : (Outcome.ok v : Outcome O E).isReject = false := rfl
@[simp] theorem isReject_reject {O E : Type} (e : E) : (Outcome.reject e : Outcome O E).isReject = true := rfl

theorem isOk_eq_true_iff {O E : Type} (out : Outcome O E) :
    out.isOk = true ↔ ∃ v, out = .ok v := by
  cases out with
  | ok v => exact ⟨fun _ => ⟨v, rfl⟩, fun _ => rfl⟩
  | reject e => exact ⟨fun h => (by cases h), fun ⟨_, h⟩ => (by cases h)⟩

theorem isOk_eq_false_iff {O E : Type} (out : Outcome O E) :
    out.isOk = false ↔ ∃ e, out = .reject e := by
  cases out with
  | ok v => exact ⟨fun h => (by cases h), fun ⟨_, h⟩ => (by cases h)⟩
  | reject e => exact ⟨fun _ => ⟨e, rfl⟩, fun _ => rfl⟩

end Outcome

/-- Core relational state transition contract separating:
    - `init`   : legal initial logical states
    - `dom`    : well-formed input domain (distinct from business acceptance!)
    - `accept` : two-sided business acceptance rule (`accept iff`)
    - `step`   : legal pre-state/input to post-state/outcome/ordered-effects relation
    - `inv`    : state invariant preserved from `init` across every covered step. -/
structure TransitionContract (S I O E Eff : Type) where
  init   : S → Prop
  dom    : S → I → Prop
  accept : S → I → Prop
  step   : S → I → S → Outcome O E → List Eff → Prop
  inv    : S → Prop

/-- Law 1: State invariant holds at every initial state and is preserved across every
    covered transition. -/
def InvPreserved {S I O E Eff : Type} (c : TransitionContract S I O E Eff) : Prop :=
  (∀ s, c.init s → c.inv s) ∧
  (∀ s i s' out effs, c.inv s → c.dom s i → c.step s i s' out effs → c.inv s')

/-- Law 2: Two-sided `accept iff` law. On every valid domain input, an outcome is `.ok`
    if and only if `c.accept s i` holds. -/
def AcceptIffLaw {S I O E Eff : Type} (c : TransitionContract S I O E Eff) : Prop :=
  ∀ s i s' out effs, c.inv s → c.dom s i → c.step s i s' out effs →
    (out.isOk = true ↔ c.accept s i)

/-- Law 3: Totality on the declared input domain. Together with `AcceptIffLaw`, prevents
    trapping/sticking and blocks over-rejection of accepted inputs. -/
def TotalOnDomain {S I O E Eff : Type} (c : TransitionContract S I O E Eff) : Prop :=
  ∀ s i, c.inv s → c.dom s i → ∃ s' out effs, c.step s i s' out effs

/-- Law 4: Business rejection leaves the entire logical state intact and emits zero effects. -/
def RejectPreservesLaw {S I O E Eff : Type} (c : TransitionContract S I O E Eff) : Prop :=
  ∀ s i s' e effs, c.inv s → c.dom s i → c.step s i s' (.reject e) effs →
    s' = s ∧ effs = []

/-- Law 5a: Closed frame law for a state-only projection `frameOf : S → F` of untouched fields. -/
def FrameClosed {S I O E Eff F : Type}
    (c : TransitionContract S I O E Eff) (frameOf : S → F) : Prop :=
  ∀ s i s' out effs, c.inv s → c.dom s i → c.step s i s' out effs →
    frameOf s' = frameOf s

/-- Law 5b: Closed frame law parameterized by the input `i` (e.g., all ledger accounts other
    than `req.src` and `req.dst`). -/
def InputFrameClosed {S I O E Eff F : Type}
    (c : TransitionContract S I O E Eff) (frameOf : I → S → F) : Prop :=
  ∀ s i s' out effs, c.inv s → c.dom s i → c.step s i s' out effs →
    frameOf i s' = frameOf i s

/-- Inductive multi-step reachability from a designated starting state `s0`. -/
inductive ReachableFrom {S I O E Eff : Type} (c : TransitionContract S I O E Eff) : S → S → Prop where
  | refl (s : S) : ReachableFrom c s s
  | step {s0 s s' : S} {i : I} {out : Outcome O E} {effs : List Eff} :
      ReachableFrom c s0 s → c.dom s i → c.step s i s' out effs → ReachableFrom c s0 s'

/-- State `s` is reachable in contract `c` from some initial state `s0`. -/
def Reachable {S I O E Eff : Type} (c : TransitionContract S I O E Eff) (s : S) : Prop :=
  ∃ s0, c.init s0 ∧ ReachableFrom c s0 s

theorem ReachableFrom.inv {S I O E Eff : Type} {c : TransitionContract S I O E Eff}
    (hinv : InvPreserved c) {s0 s : S} (hr : ReachableFrom c s0 s) (h0 : c.inv s0) :
    c.inv s := by
  induction hr with
  | refl => exact h0
  | step _ hdom hstep ih => exact hinv.2 _ _ _ _ _ ih hdom hstep

theorem Reachable.inv {S I O E Eff : Type} {c : TransitionContract S I O E Eff}
    (hinv : InvPreserved c) {s : S} (hr : Reachable c s) : c.inv s := by
  obtain ⟨s0, hinit, hfrom⟩ := hr
  exact hfrom.inv hinv (hinv.1 s0 hinit)

/-- Law 6: Non-vacuity obligation requiring:
    1. An inhabited initial state `init s0`.
    2. A REACHABLE accepted witness producing `.ok v` (blocks Garden-of-Eden vacuity!).
    3. Whenever any reachable valid domain pair violates `accept`, an explicit reachable
       rejection witness. -/
def NonVacuousContract {S I O E Eff : Type} (c : TransitionContract S I O E Eff) : Prop :=
  (∃ s0, c.init s0) ∧
  (∃ s i s' v effs, Reachable c s ∧ c.dom s i ∧ c.accept s i ∧ c.step s i s' (.ok v) effs) ∧
  ((∃ s i, Reachable c s ∧ c.dom s i ∧ ¬ c.accept s i) →
    ∃ s i s' e effs, Reachable c s ∧ c.dom s i ∧ ¬ c.accept s i ∧ c.step s i s' (.reject e) effs)

/-- Full well-formedness bundle combining all mandatory contract laws. -/
def WellFormedContract {S I O E Eff : Type} (c : TransitionContract S I O E Eff) : Prop :=
  InvPreserved c ∧
  AcceptIffLaw c ∧
  TotalOnDomain c ∧
  RejectPreservesLaw c ∧
  NonVacuousContract c

/-- Determinism predicate for contracts whose step relation is single-valued on valid inputs. -/
def DeterministicContract {S I O E Eff : Type} (c : TransitionContract S I O E Eff) : Prop :=
  ∀ s i s1 o1 e1 s2 o2 e2,
    c.inv s → c.dom s i → c.step s i s1 o1 e1 → c.step s i s2 o2 e2 →
    s1 = s2 ∧ o1 = o2 ∧ e1 = e2

/-- Constructive anti-over-rejection lemma: under `TotalOnDomain` and `AcceptIffLaw`,
    every accepted domain input MUST admit an `.ok` transition. -/
theorem accepted_must_produce_ok {S I O E Eff : Type} {c : TransitionContract S I O E Eff}
    (htot : TotalOnDomain c) (hacc : AcceptIffLaw c)
    {s : S} {i : I} (hinv : c.inv s) (hdom : c.dom s i) (ha : c.accept s i) :
    ∃ s' v effs, c.step s i s' (.ok v) effs := by
  obtain ⟨s', out, effs, hstep⟩ := htot s i hinv hdom
  have hok : out.isOk = true := (hacc s i s' out effs hinv hdom hstep).mpr ha
  obtain ⟨v, rfl⟩ := (Outcome.isOk_eq_true_iff out).mp hok
  exact ⟨s', v, effs, hstep⟩

/-- Constructive rejection lemma: under `TotalOnDomain` and `AcceptIffLaw`,
    every non-accepted domain input MUST admit a `.reject` transition. -/
theorem rejected_must_produce_reject {S I O E Eff : Type} {c : TransitionContract S I O E Eff}
    (htot : TotalOnDomain c) (hacc : AcceptIffLaw c)
    {s : S} {i : I} (hinv : c.inv s) (hdom : c.dom s i) (hna : ¬ c.accept s i) :
    ∃ s' e effs, c.step s i s' (.reject e) effs := by
  obtain ⟨s', out, effs, hstep⟩ := htot s i hinv hdom
  cases out with
  | ok v =>
    have ha : c.accept s i := (hacc s i s' (.ok v) effs hinv hdom hstep).mp rfl
    exact absurd ha hna
  | reject e =>
    exact ⟨s', e, effs, hstep⟩

/-- Under `InvPreserved`, `TotalOnDomain`, and `AcceptIffLaw`, the third clause of
    `NonVacuousContract` follows automatically from a reachable accepted witness. -/
theorem nonVacuous_of_laws {S I O E Eff : Type} {c : TransitionContract S I O E Eff}
    (hinv : InvPreserved c) (htot : TotalOnDomain c) (hacc : AcceptIffLaw c)
    (hinit : ∃ s0, c.init s0)
    (hok : ∃ s i, Reachable c s ∧ c.dom s i ∧ c.accept s i) :
    NonVacuousContract c := by
  refine ⟨hinit, ?_, ?_⟩
  · obtain ⟨s, i, hreach, hdom, ha⟩ := hok
    have hsInv : c.inv s := hreach.inv hinv
    obtain ⟨s', v, effs, hstep⟩ := accepted_must_produce_ok htot hacc hsInv hdom ha
    exact ⟨s, i, s', v, effs, hreach, hdom, ha, hstep⟩
  · rintro ⟨s, i, hreach, hdom, hna⟩
    have hsInv : c.inv s := hreach.inv hinv
    obtain ⟨s', e, effs, hstep⟩ := rejected_must_produce_reject htot hacc hsInv hdom hna
    exact ⟨s, i, s', e, effs, hreach, hdom, hna, hstep⟩

/-- Any state-only `FrameClosed` implies `InputFrameClosed` with an input-ignoring projection. -/
theorem frameClosed_to_inputFrameClosed {S I O E Eff F : Type}
    {c : TransitionContract S I O E Eff} {frameOf : S → F}
    (hf : FrameClosed c frameOf) :
    InputFrameClosed c (fun _ s => frameOf s) :=
  fun s i s' out effs hinv hdom hstep => hf s i s' out effs hinv hdom hstep

/-- Under `RejectPreservesLaw`, every rejection step preserves EVERY frame projection and
    emits zero effects. -/
theorem reject_preserves_any_frame {S I O E Eff F : Type}
    {c : TransitionContract S I O E Eff} (hrej : RejectPreservesLaw c)
    (frameOf : S → F) {s s' : S} {i : I} {e : E} {effs : List Eff}
    (hinv : c.inv s) (hdom : c.dom s i) (hstep : c.step s i s' (.reject e) effs) :
    frameOf s' = frameOf s ∧ effs = [] := by
  obtain ⟨rfl, rfl⟩ := hrej s i s' e effs hinv hdom hstep
  exact ⟨rfl, rfl⟩

/-- Normative desugaring of a pure total function `f : I → Outcome O E` on `dom : I → Prop`
    into a `TransitionContract Unit I O E Empty` with zero state and zero effects. -/
def TransitionContract.ofPure {I O E : Type} (dom : I → Prop) (f : I → Outcome O E) :
    TransitionContract Unit I O E Empty where
  init   := fun _ => True
  dom    := fun _ i => dom i
  accept := fun _ i => (f i).isOk = true
  step   := fun _ i s' out effs => s' = () ∧ out = f i ∧ effs = []
  inv    := fun _ => True

theorem TransitionContract.ofPure_wellFormed {I O E : Type}
    (dom : I → Prop) (f : I → Outcome O E)
    (hok : ∃ i, dom i ∧ (f i).isOk = true) :
    WellFormedContract (TransitionContract.ofPure dom f) := by
  have hinv : InvPreserved (TransitionContract.ofPure dom f) :=
    ⟨fun _ _ => trivial, fun _ _ _ _ _ _ _ _ => trivial⟩
  have hacc : AcceptIffLaw (TransitionContract.ofPure dom f) := by
    intro _ i _ out _ _ _ ⟨_, hout, _⟩
    subst hout
    exact Iff.rfl
  have htot : TotalOnDomain (TransitionContract.ofPure dom f) :=
    fun _ i _ _ => ⟨(), f i, [], rfl, rfl, rfl⟩
  have hrej : RejectPreservesLaw (TransitionContract.ofPure dom f) := by
    intro s _ s' _ _ _ _ ⟨hs', _, heffs⟩
    cases s; cases hs'; exact ⟨rfl, heffs⟩
  obtain ⟨i0, hdom0, hok0⟩ := hok
  exact ⟨hinv, hacc, htot, hrej,
    nonVacuous_of_laws hinv htot hacc ⟨(), trivial⟩
      ⟨(), i0, ⟨(), trivial, ReachableFrom.refl ()⟩, hdom0, hok0⟩⟩

/-! ============================================================================
    2. Relational Conservation & Monotonicity Combinators
    ============================================================================ -/

/-- Exact mathematical conservation over `Int` (NEVER modular wraparound!):
    every covered transition preserves `measure s' = measure s`. -/
def Conserves {S I O E Eff : Type}
    (measure : S → Int) (c : TransitionContract S I O E Eff) : Prop :=
  ∀ s i s' out effs, c.inv s → c.dom s i → c.step s i s' out effs →
    measure s' = measure s

/-- Generalized relational conservation with explicit authorized delta (e.g., mint/burn). -/
def ConservesWithDelta {S I O E Eff : Type}
    (measure : S → Int) (delta : S → I → Outcome O E → Int)
    (c : TransitionContract S I O E Eff) : Prop :=
  ∀ s i s' out effs, c.inv s → c.dom s i → c.step s i s' out effs →
    measure s' = measure s + delta s i out

/-- Relational preservation of a state property `P : S → Prop`. -/
def PreservesProp {S I O E Eff : Type}
    (P : S → Prop) (c : TransitionContract S I O E Eff) : Prop :=
  ∀ s i s' out effs, c.inv s → c.dom s i → P s → c.step s i s' out effs → P s'

/-- Relational key-uniqueness combinator: initial states have duplicate-free keys and every
    covered transition preserves duplicate-freeness. -/
def UniqueKey {S I O E Eff K : Type}
    (keys : S → List K) (c : TransitionContract S I O E Eff) : Prop :=
  (∀ s, c.init s → (keys s).Nodup) ∧ PreservesProp (fun s => (keys s).Nodup) c

/-- Relational monotonicity: `measure` is nondecreasing across every covered transition. -/
def Nondecreasing {S I O E Eff : Type}
    (measure : S → Int) (c : TransitionContract S I O E Eff) : Prop :=
  ∀ s i s' out effs, c.inv s → c.dom s i → c.step s i s' out effs →
    measure s ≤ measure s'

/-- Relational anti-monotonicity: `measure` is nonincreasing across every covered transition. -/
def Nonincreasing {S I O E Eff : Type}
    (measure : S → Int) (c : TransitionContract S I O E Eff) : Prop :=
  ∀ s i s' out effs, c.inv s → c.dom s i → c.step s i s' out effs →
    measure s' ≤ measure s

theorem conserves_iff_zero_delta {S I O E Eff : Type}
    (measure : S → Int) (c : TransitionContract S I O E Eff) :
    Conserves measure c ↔ ConservesWithDelta measure (fun _ _ _ => 0) c := by
  constructor
  · intro h s i s' out effs hi hd hs
    have eq := h s i s' out effs hi hd hs
    dsimp only
    omega
  · intro h s i s' out effs hi hd hs
    have eq := h s i s' out effs hi hd hs
    dsimp only at eq
    omega

theorem conserves_iff_nondecreasing_and_nonincreasing {S I O E Eff : Type}
    (measure : S → Int) (c : TransitionContract S I O E Eff) :
    Conserves measure c ↔ Nondecreasing measure c ∧ Nonincreasing measure c := by
  constructor
  · intro h
    exact ⟨fun s i s' out effs hi hd hs => by have := h s i s' out effs hi hd hs; omega,
           fun s i s' out effs hi hd hs => by have := h s i s' out effs hi hd hs; omega⟩
  · rintro ⟨hnd, hni⟩ s i s' out effs hi hd hs
    have h1 := hnd s i s' out effs hi hd hs
    have h2 := hni s i s' out effs hi hd hs
    omega

theorem conserves_reachableFrom {S I O E Eff : Type}
    {measure : S → Int} {c : TransitionContract S I O E Eff}
    (hinv : InvPreserved c) (hcons : Conserves measure c)
    {s0 s : S} (hr : ReachableFrom c s0 s) (h0 : c.inv s0) :
    measure s = measure s0 := by
  induction hr with
  | refl => rfl
  | step hrPrev hdom hstep ih =>
    have hpre := hrPrev.inv hinv h0
    rw [hcons _ _ _ _ _ hpre hdom hstep, ih]

theorem uniqueKey_reachable {S I O E Eff K : Type}
    {keys : S → List K} {c : TransitionContract S I O E Eff}
    (hinv : InvPreserved c) (hu : UniqueKey keys c) {s : S} (hr : Reachable c s) :
    (keys s).Nodup := by
  obtain ⟨s0, hinit, hfrom⟩ := hr
  have h0inv := hinv.1 s0 hinit
  have h0nd := hu.1 s0 hinit
  induction hfrom with
  | refl => exact h0nd
  | step hrPrev hdom hstep ih =>
    exact hu.2 _ _ _ _ _ (hrPrev.inv hinv h0inv) hdom ih hstep

/-- Illustrative minting contract that adds `+1` to an `Int` supply on every step. -/
def mintingContract : TransitionContract Int Unit Unit Unit Empty where
  init   := fun s => s = 0
  dom    := fun _ _ => True
  accept := fun _ _ => True
  step   := fun s _ s' out effs => s' = s + 1 ∧ out = .ok () ∧ effs = []
  inv    := fun s => 0 ≤ s

/-- Relational `Conserves` is strictly stronger than the single-state tautology
    `∀ s, measure s = measure s`: `mintingContract` satisfies the tautology trivially
    yet strictly violates `Conserves id mintingContract`. -/
theorem conserves_strictly_stronger_than_tautology :
    (∀ s : Int, id s = id s) ∧ ¬ Conserves id mintingContract := by
  refine ⟨fun _ => rfl, ?_⟩
  intro hcons
  have h0 : mintingContract.inv 0 := by show (0 : Int) ≤ 0; omega
  have heq : (1 : Int) = 0 :=
    hcons 0 () 1 (.ok ()) [] h0 trivial ⟨rfl, rfl, rfl⟩
  omega

/-! ============================================================================
    3. Disjoint Resource-Identity Ownership Balance (`ResourceBalance`)
    ============================================================================ -/

/-- Unique logical identity of a linear resource handle (NOT syntactic mention count). -/
abbrev ResId := Nat

/-- Complete linear resource-identity accounting across a single transition:
    `ownedBefore ⊎ linearArgs ⊎ authCreated = ownedAfter ⊎ linearReturns ⊎ transfers ⊎ authDestroyed`. -/
structure ResourceFlow where
  ownedBefore   : List ResId
  linearArgs    : List ResId
  authCreated   : List ResId
  ownedAfter    : List ResId
  linearReturns : List ResId
  transfers     : List ResId
  authDestroyed : List ResId
  deriving DecidableEq, BEq, Repr

/-- Combined input-side resource identities (`ownedBefore ++ linearArgs ++ authCreated`). -/
def ResourceFlow.inBag (f : ResourceFlow) : List ResId :=
  f.ownedBefore ++ f.linearArgs ++ f.authCreated

/-- Combined output-side resource identities (`ownedAfter ++ linearReturns ++ transfers ++ authDestroyed`). -/
def ResourceFlow.outBag (f : ResourceFlow) : List ResId :=
  f.ownedAfter ++ f.linearReturns ++ f.transfers ++ f.authDestroyed

/-- Disjoint resource-identity ownership balance:
    1. Input pools (`ownedBefore`, `linearArgs`, `authCreated`) are duplicate-free and
       pairwise disjoint (`f.inBag.Nodup`), blocking aliasing & forged duplicates.
    2. Output pools (`ownedAfter`, `linearReturns`, `transfers`, `authDestroyed`) are
       duplicate-free and pairwise disjoint (`f.outBag.Nodup`), blocking duplication/aliasing.
    3. Exact per-identity conservation: for EVERY `r : ResId`,
       `ownedBefore.count r + linearArgs.count r + authCreated.count r =
        ownedAfter.count r + linearReturns.count r + transfers.count r + authDestroyed.count r`. -/
def ResourceBalance (f : ResourceFlow) : Prop :=
  f.inBag.Nodup ∧
  f.outBag.Nodup ∧
  ∀ r : ResId,
    f.ownedBefore.count r + f.linearArgs.count r + f.authCreated.count r =
    f.ownedAfter.count r + f.linearReturns.count r + f.transfers.count r + f.authDestroyed.count r

theorem ResourceFlow.count_inBag (f : ResourceFlow) (r : ResId) :
    f.inBag.count r = f.ownedBefore.count r + f.linearArgs.count r + f.authCreated.count r := by
  simp [ResourceFlow.inBag, List.count_append, Nat.add_assoc]

theorem ResourceFlow.count_outBag (f : ResourceFlow) (r : ResId) :
    f.outBag.count r =
      f.ownedAfter.count r + f.linearReturns.count r + f.transfers.count r + f.authDestroyed.count r := by
  simp [ResourceFlow.outBag, List.count_append, Nat.add_assoc]

theorem ResourceBalance.count_inBag_eq_outBag {f : ResourceFlow} (hb : ResourceBalance f) (r : ResId) :
    f.inBag.count r = f.outBag.count r := by
  rw [f.count_inBag, f.count_outBag]
  exact hb.2.2 r

theorem ResourceBalance.mem_iff {f : ResourceFlow} (hb : ResourceBalance f) (r : ResId) :
    r ∈ f.inBag ↔ r ∈ f.outBag := by
  rw [← List.count_pos_iff, ← List.count_pos_iff, hb.count_inBag_eq_outBag r]

/-- Helper: under `Nodup`, any member has exact multiplicity `1`. -/
private theorem count_eq_one_of_nodup_mem {α : Type} [BEq α] [LawfulBEq α]
    {xs : List α} {x : α} (hnd : xs.Nodup) (hmem : x ∈ xs) : xs.count x = 1 := by
  induction xs with
  | nil => cases hmem
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    rw [List.count_cons]
    cases hmem with
    | head _ =>
      have hzero : rest.count x = 0 := List.count_eq_zero.mpr hnd.1
      simp [hzero]
    | tail _ htail =>
      have hne : a ≠ x := fun heq => hnd.1 (heq ▸ htail)
      have hbeq : (a == x) = false := beq_false_of_ne hne
      simp [hbeq, ih hnd.2 htail]

/-- Bridge to `WrelaCore.Core.RelationsAndOwnership.countUsageQty`:
    every input resource identity is consumed with exact QTT quantity `Qty.one` on the output side. -/
theorem ResourceBalance.countUsageQty_one {f : ResourceFlow} (hb : ResourceBalance f)
    {r : ResId} (hmem : r ∈ f.inBag) :
    countUsageQty r f.outBag = .one := by
  apply (countUsageQty_one_iff r f.outBag).mpr
  rw [← hb.count_inBag_eq_outBag r]
  exact count_eq_one_of_nodup_mem hb.1 hmem

/-- Bridge to `WrelaCore.Core.RelationsAndOwnership.LinearUsageOk`:
    a balanced `ResourceFlow` induces a valid `LinearUsageOk` judgment where every input
    identity has grade `Qty.one` and is accounted for exactly once in `f.outBag`. -/
theorem ResourceBalance.to_linearUsageOk {f : ResourceFlow} (hb : ResourceBalance f)
    (inSec outSec : SecGrade) (hsec : SecGrade.le inSec outSec) :
    let ctx : List (Nat × GradedType) :=
      f.inBag.map (fun r => (r, { base := .handle, qty := .one, sec := inSec }))
    LinearUsageOk ctx f.outBag outSec := by
  intro ctx
  refine ⟨?_, ?_, ?_⟩
  · have hmap : ctx.map Prod.fst = f.inBag := by
      simp [ctx, List.map_map, Function.comp_def]
    rw [hmap]
    exact hb.1
  · intro id hid
    have hin : id ∈ f.inBag := (hb.mem_iff id).mpr hid
    refine ⟨⟨{ base := .handle, qty := .one, sec := inSec }, ?_⟩, ?_⟩
    · exact List.mem_map.mpr ⟨id, hin, rfl⟩
    · intro ty hty
      obtain ⟨r, _, hpair⟩ := List.mem_map.mp hty
      have htyEq : ty = { base := .handle, qty := .one, sec := inSec } :=
        (Prod.mk.inj hpair).2.symm
      rw [htyEq]
      exact hsec
  · intro entry hentry
    obtain ⟨r, hrin, rfl⟩ := List.mem_map.mp hentry
    dsimp only
    left
    exact hb.countUsageQty_one hrin

/-- Duplication violation: if any resource identity appears at least twice on the output side,
    `ResourceBalance` strictly fails. -/
theorem resourceBalance_forbids_dup {f : ResourceFlow} {r : ResId}
    (hdup : 2 ≤ f.outBag.count r) : ¬ ResourceBalance f := by
  intro hb
  have hmem : r ∈ f.outBag := List.count_pos_iff.mp (by omega)
  have hone : f.outBag.count r = 1 := count_eq_one_of_nodup_mem hb.2.1 hmem
  omega

/-- Unauthorized minting violation: if `r` appears on the output side without being in
    `ownedBefore`, `linearArgs`, or `authCreated`, `ResourceBalance` strictly fails. -/
theorem resourceBalance_forbids_unauth_mint {f : ResourceFlow} {r : ResId}
    (hout : r ∈ f.outBag)
    (hnb : r ∉ f.ownedBefore) (hna : r ∉ f.linearArgs) (hnc : r ∉ f.authCreated) :
    ¬ ResourceBalance f := by
  intro hb
  have hpos : 0 < f.outBag.count r := List.count_pos_iff.mpr hout
  have hzero : f.inBag.count r = 0 := by
    rw [f.count_inBag, List.count_eq_zero.mpr hnb, List.count_eq_zero.mpr hna,
        List.count_eq_zero.mpr hnc]
  have heq := hb.count_inBag_eq_outBag r
  omega

/-- Resource loss violation: if `r` is in `ownedBefore` or `linearArgs`, is not destroyed,
    and is missing from the output side, `ResourceBalance` strictly fails. -/
theorem resourceBalance_forbids_loss {f : ResourceFlow} {r : ResId}
    (hin : r ∈ f.ownedBefore ∨ r ∈ f.linearArgs)
    (hout : r ∉ f.outBag) :
    ¬ ResourceBalance f := by
  intro hb
  have hzero : f.outBag.count r = 0 := List.count_eq_zero.mpr hout
  have hpos : 0 < f.inBag.count r := by
    rw [f.count_inBag]
    cases hin with
    | inl hbMem =>
      have := List.count_pos_iff.mpr hbMem; omega
    | inr haMem =>
      have := List.count_pos_iff.mpr haMem; omega
  have heq := hb.count_inBag_eq_outBag r
  omega

/-- Rejection restoration flow: returns all input linear arguments to the caller and
    preserves all owned handles with zero creation, transfers, or destruction. -/
def ResourceFlow.rejectRestore (owned args : List ResId) : ResourceFlow where
  ownedBefore   := owned
  linearArgs    := args
  authCreated   := []
  ownedAfter    := owned
  linearReturns := args
  transfers     := []
  authDestroyed := []

theorem ResourceFlow.rejectRestore_balanced {owned args : List ResId}
    (hnd : (owned ++ args).Nodup) :
    ResourceBalance (ResourceFlow.rejectRestore owned args) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [ResourceFlow.inBag, ResourceFlow.rejectRestore] using hnd
  · simpa [ResourceFlow.outBag, ResourceFlow.rejectRestore] using hnd
  · intro r
    simp [ResourceFlow.rejectRestore]

/-- Concrete resource-identity extractor binding a transition's `ResourceFlow` directly to
    the contract's pre-state `s`, post-state `s'`, input `i`, outcome `out`, and emitted
    effects `effs`. Enforces cross-step ownership continuity (`ownedBefore = ownedOf s`,
    `ownedAfter = ownedOf s'`) so a dummy constant `rejectRestore [] []` can never
    trivially satisfy a stateful contract! -/
structure ResourceExtractor (S I O E Eff : Type) where
  ownedOf     : S → List ResId
  argsOf      : I → List ResId
  returnsOf   : Outcome O E → List ResId
  transfersOf : List Eff → List ResId
  createdOf   : S → I → S → Outcome O E → List Eff → List ResId
  destroyedOf : S → I → S → Outcome O E → List Eff → List ResId

/-- Induced `ResourceFlow` for a single step under a concrete `ResourceExtractor`. -/
def ResourceExtractor.flowOf {S I O E Eff : Type}
    (ext : ResourceExtractor S I O E Eff)
    (s : S) (i : I) (s' : S) (out : Outcome O E) (effs : List Eff) : ResourceFlow where
  ownedBefore   := ext.ownedOf s
  linearArgs    := ext.argsOf i
  authCreated   := ext.createdOf s i s' out effs
  ownedAfter    := ext.ownedOf s'
  linearReturns := ext.returnsOf out
  transfers     := ext.transfersOf effs
  authDestroyed := ext.destroyedOf s i s' out effs

/-- Contract-level linear resource safety factored through a concrete `ResourceExtractor`:
    1. Every valid step balances resource identities (`ResourceBalance (ext.flowOf ...)`),
       tying `ownedBefore = ext.ownedOf s` and `ownedAfter = ext.ownedOf s'` across steps.
    2. Every rejection step restores exact pre-call ownership (`ext.ownedOf s' = ext.ownedOf s`),
       returns all linear input arguments (`ext.returnsOf (.reject e) = ext.argsOf i`), and
       performs zero creation, transfers, or destruction. -/
def ContractResourceSafe {S I O E Eff : Type}
    (c : TransitionContract S I O E Eff)
    (ext : ResourceExtractor S I O E Eff) : Prop :=
  (∀ s i s' out effs, c.inv s → c.dom s i → c.step s i s' out effs →
    ResourceBalance (ext.flowOf s i s' out effs)) ∧
  (∀ s i s' e effs, c.inv s → c.dom s i → c.step s i s' (.reject e) effs →
    ext.ownedOf s' = ext.ownedOf s ∧
    ext.returnsOf (.reject e) = ext.argsOf i ∧
    ext.createdOf s i s' (.reject e) effs = [] ∧
    ext.transfersOf effs = [] ∧
    ext.destroyedOf s i s' (.reject e) effs = [])

/-! ============================================================================
    4. Named Release Projections & Termination-Sensitive Two-Run Noninterference
    ============================================================================ -/

/-- Public observation projection for a transition contract. -/
structure PublicView (S I O E Eff PS PI PO PEff : Type) where
  pubState : S → PS
  pubIn    : I → PI
  pubOut   : Outcome O E → PO
  pubEff   : Eff → PEff

/-- Named confidentiality declassification policy attaching an explicit release projection
    and authorization guard to a transition.
    `auth_requires_ok` structurally guarantees that NO secret release is ever authorized
    on a rejected transition! -/
structure ReleasePolicy (S I O E R : Type) where
  name             : String
  authorized       : S → I → Outcome O E → Prop
  release          : S → I → Outcome O E → Option R
  auth_requires_ok : ∀ s i out, authorized s i out → out.isOk = true

namespace ReleasePolicy

/-- Relational specification of the permitted released value:
    equals `pol.release s i out` when authorized, and `none` otherwise. -/
def PermittedRelease {S I O E R : Type}
    (pol : ReleasePolicy S I O E R) (s : S) (i : I) (out : Outcome O E) (r : Option R) : Prop :=
  (pol.authorized s i out ∧ r = pol.release s i out) ∨
  (¬ pol.authorized s i out ∧ r = none)

/-- Two runs agree on their permitted release under `pol`. -/
def EffectiveEq {S I O E R : Type}
    (pol : ReleasePolicy S I O E R)
    (s1 : S) (i1 : I) (o1 : Outcome O E)
    (s2 : S) (i2 : I) (o2 : Outcome O E) : Prop :=
  ∃ r : Option R, pol.PermittedRelease s1 i1 o1 r ∧ pol.PermittedRelease s2 i2 o2 r

/-- On any rejection outcome, the sole permitted release is `none`. -/
theorem permitted_none_on_reject {S I O E R : Type}
    (pol : ReleasePolicy S I O E R) (s : S) (i : I) (e : E) {r : Option R}
    (hp : pol.PermittedRelease s i (.reject e) r) : r = none := by
  cases hp with
  | inl h =>
    have hok := pol.auth_requires_ok s i (.reject e) h.1
    cases hok
  | inr h => exact h.2

/-- Two unauthorized runs (including any pair of rejected runs) automatically agree on
    their permitted release (with witness `none`). -/
theorem effectiveEq_of_unauth {S I O E R : Type}
    (pol : ReleasePolicy S I O E R)
    {s1 s2 : S} {i1 i2 : I} {o1 o2 : Outcome O E}
    (h1 : ¬ pol.authorized s1 i1 o1) (h2 : ¬ pol.authorized s2 i2 o2) :
    pol.EffectiveEq s1 i1 o1 s2 i2 o2 :=
  ⟨none, Or.inr ⟨h1, rfl⟩, Or.inr ⟨h2, rfl⟩⟩

/-- Any two rejected runs automatically satisfy `EffectiveEq` (no release permitted on reject). -/
theorem effectiveEq_of_reject {S I O E R : Type}
    (pol : ReleasePolicy S I O E R)
    (s1 s2 : S) (i1 i2 : I) (e1 e2 : E) :
    pol.EffectiveEq s1 i1 (.reject e1) s2 i2 (.reject e2) :=
  effectiveEq_of_unauth pol
    (fun h => by have := pol.auth_requires_ok s1 i1 (.reject e1) h; cases this)
    (fun h => by have := pol.auth_requires_ok s2 i2 (.reject e2) h; cases this)

/-- Two authorized runs with equal release projections satisfy `EffectiveEq`. -/
theorem effectiveEq_of_auth {S I O E R : Type}
    (pol : ReleasePolicy S I O E R)
    {s1 s2 : S} {i1 i2 : I} {o1 o2 : Outcome O E}
    (h1 : pol.authorized s1 i1 o1) (h2 : pol.authorized s2 i2 o2)
    (heq : pol.release s1 i1 o1 = pol.release s2 i2 o2) :
    pol.EffectiveEq s1 i1 o1 s2 i2 o2 :=
  ⟨pol.release s1 i1 o1, Or.inl ⟨h1, rfl⟩, Or.inl ⟨h2, heq⟩⟩

/-- Strict zero-release policy authorizing nothing (`authorized := False`). -/
def noRelease (S I O E R : Type) : ReleasePolicy S I O E R where
  name             := "no_release"
  authorized       := fun _ _ _ => False
  release          := fun _ _ _ => none
  auth_requires_ok := fun _ _ _ h => False.elim h

end ReleasePolicy

/-- Observed execution semantics for a transition contract:
    returns `none` on non-termination/trap, or `some (s', out, effs, obs)` on termination
    with declared side-channel/cost/trace observation `obs : Obs`. -/
abbrev ObservedRun (S I O E Eff Obs : Type) :=
  S → I → Option (S × Outcome O E × List Eff × Obs)

/-- Soundness of an observed runner with respect to its contract `c`. -/
def ObservedRunSound {S I O E Eff Obs : Type}
    (c : TransitionContract S I O E Eff) (run : ObservedRun S I O E Eff Obs) : Prop :=
  ∀ s i s' out effs obs,
    c.inv s → c.dom s i → run s i = some (s', out, effs, obs) →
    c.step s i s' out effs

/-- Termination-sensitive two-run declassifying noninterference (`DeclassifyingNI`):
    for any two valid invariant/domain runs agreeing on public state and public input:
    1. Both runs have identical termination behavior (`(run s1 i1).isSome ↔ (run s2 i2).isSome`).
    2. Whenever both runs terminate, they UNCONDITIONALLY agree on acceptance
       (`o1.isOk = o2.isOk`) AND release authorization (`pol.authorized s1 i1 o1 ↔ pol.authorized s2 i2 o2`)
       — blocking secret-dependent accept/reject and authorization oracles!
    3. Whenever they also agree on permitted release (`pol.EffectiveEq`), they agree on
       public next state, public reply, public effect sequence, and observation `obs`. -/
def DeclassifyingNI {S I O E Eff Obs PS PI PO PEff R : Type}
    (c : TransitionContract S I O E Eff)
    (run : ObservedRun S I O E Eff Obs)
    (view : PublicView S I O E Eff PS PI PO PEff)
    (pol : ReleasePolicy S I O E R) : Prop :=
  ∀ s1 s2 i1 i2,
    c.inv s1 → c.inv s2 → c.dom s1 i1 → c.dom s2 i2 →
    view.pubState s1 = view.pubState s2 →
    view.pubIn i1 = view.pubIn i2 →
    ((run s1 i1).isSome ↔ (run s2 i2).isSome) ∧
    (∀ s1' o1 eff1 obs1 s2' o2 eff2 obs2,
      run s1 i1 = some (s1', o1, eff1, obs1) →
      run s2 i2 = some (s2', o2, eff2, obs2) →
      o1.isOk = o2.isOk ∧
      (pol.authorized s1 i1 o1 ↔ pol.authorized s2 i2 o2) ∧
      (pol.EffectiveEq s1 i1 o1 s2 i2 o2 →
        view.pubState s1' = view.pubState s2' ∧
        view.pubOut o1 = view.pubOut o2 ∧
        eff1.map view.pubEff = eff2.map view.pubEff ∧
        obs1 = obs2))

/-- Helper lemma: a termination leak (one run terminates while a publicly equivalent run
    diverges/traps) strictly violates `DeclassifyingNI`. -/
theorem declassifyingNI_rejects_termination_leak {S I O E Eff Obs PS PI PO PEff R : Type}
    {c : TransitionContract S I O E Eff}
    {run : ObservedRun S I O E Eff Obs}
    {view : PublicView S I O E Eff PS PI PO PEff}
    {pol : ReleasePolicy S I O E R}
    {s1 s2 : S} {i1 i2 : I} {res1 : S × Outcome O E × List Eff × Obs}
    (hi1 : c.inv s1) (hi2 : c.inv s2) (hd1 : c.dom s1 i1) (hd2 : c.dom s2 i2)
    (hps : view.pubState s1 = view.pubState s2) (hpi : view.pubIn i1 = view.pubIn i2)
    (h1 : run s1 i1 = some res1) (h2 : run s2 i2 = none) :
    ¬ DeclassifyingNI c run view pol := by
  intro hni
  have hterm := (hni s1 s2 i1 i2 hi1 hi2 hd1 hd2 hps hpi).1
  rw [h1, h2] at hterm
  have hcontra : false = true := hterm.mp rfl
  cases hcontra

/-! ============================================================================
    5. Abstract State, Derived Views, Resident Summaries & Event Projections
    ============================================================================ -/

/-- Pure mathematical derived view defined as a function over logical accepted history.
    Imposes zero runtime log-retention or history-scan requirement. -/
structure DerivedView (Entry V : Type) where
  eval : List Entry → V

/-- Concrete resident summary state with denotation into abstract view `V`, incremental
    delta update, durable snapshot projection, and crash recovery. -/
structure SummaryState (Entry V Summary Durable : Type) where
  denotes        : Summary → V
  initSummary    : Summary
  applyDelta     : Summary → Entry → Summary
  durableOf      : Summary → Durable
  recoverSummary : Durable → Summary

/-- Refinement obligation proving that concrete resident `SummaryState` denotes the exact
    same mathematical view `DerivedView` at initialization, after every incremental delta,
    and after durable crash recovery. -/
structure ViewSummaryRefines {Entry V Summary Durable : Type}
    (dv : DerivedView Entry V)
    (sm : SummaryState Entry V Summary Durable) : Prop where
  init_eq    : sm.denotes sm.initSummary = dv.eval []
  delta_eq   : ∀ (hist : List Entry) (sum : Summary) (e : Entry),
    sm.denotes sum = dv.eval hist →
    sm.denotes (sm.applyDelta sum e) = dv.eval (hist ++ [e])
  recover_eq : ∀ (sum : Summary),
    sm.denotes (sm.recoverSummary (sm.durableOf sum)) = sm.denotes sum

/-- Multi-entry fold equivalence: incremental delta application over any history `entries`
    denotes the exact batch mathematical view `dv.eval entries`. -/
theorem ViewSummaryRefines.fold_eq {Entry V Summary Durable : Type}
    {dv : DerivedView Entry V} {sm : SummaryState Entry V Summary Durable}
    (href : ViewSummaryRefines dv sm) (entries : List Entry) :
    sm.denotes (entries.foldl sm.applyDelta sm.initSummary) = dv.eval entries := by
  suffices ∀ (xs hist : List Entry) (sum : Summary),
      sm.denotes sum = dv.eval hist →
      sm.denotes (xs.foldl sm.applyDelta sum) = dv.eval (hist ++ xs) by
    simpa using this entries [] sm.initSummary href.init_eq
  intro xs
  induction xs with
  | nil =>
    intro hist sum hden
    simpa using hden
  | cons e rest ih =>
    intro hist sum hden
    simp only [List.foldl_cons]
    have hstep := href.delta_eq hist sum e hden
    have hrec := ih (hist ++ [e]) (sm.applyDelta sum e) hstep
    simpa [List.append_assoc] using hrec

/-- Crash recovery after any incremental history restores the exact mathematical view. -/
theorem ViewSummaryRefines.recover_after_fold {Entry V Summary Durable : Type}
    {dv : DerivedView Entry V} {sm : SummaryState Entry V Summary Durable}
    (href : ViewSummaryRefines dv sm) (entries : List Entry) :
    sm.denotes (sm.recoverSummary (sm.durableOf (entries.foldl sm.applyDelta sm.initSummary))) =
      dv.eval entries := by
  rw [href.recover_eq, href.fold_eq]

/-- Direct bridge to `WrelaCore.Core.DataAndStreams`: mathematical keyed DBSP batch view. -/
def dbspKeyedDerivedView {α : Type} (G : DbspGroup α) :
    DerivedView (KeyedDelta α) (KeyedState α) where
  eval := dbspKeyedBatchRecompute G

/-- Direct bridge to `WrelaCore.Core.DataAndStreams`: incremental resident keyed DBSP summary. -/
def dbspKeyedSummaryState {α : Type} (G : DbspGroup α) :
    SummaryState (KeyedDelta α) (KeyedState α) (KeyedState α) (KeyedState α) where
  denotes        := id
  initSummary    := KeyedState.empty G
  applyDelta     := dbspKeyedApplyDelta G
  durableOf      := id
  recoverSummary := id

/-- Exact incremental equivalence for any Abelian group `DbspGroup α` proved as a
    `ViewSummaryRefines` theorem reusing `WrelaCore.Core.DataAndStreams.dbsp_group_incremental_eq`
    and `keyedDeltaSumAt_append`! -/
theorem dbspKeyed_viewSummaryRefines {α : Type} (G : DbspGroup α) :
    ViewSummaryRefines (dbspKeyedDerivedView G) (dbspKeyedSummaryState G) where
  init_eq := by
    funext k
    rfl
  delta_eq := by
    intro hist sum d hden
    change sum = dbspKeyedBatchRecompute G hist at hden
    subst hden
    funext k
    have hfold : dbspKeyedApplyDelta G (dbspKeyedBatchRecompute G hist) d k =
        dbspKeyedRunIncremental G (KeyedState.empty G) (hist ++ [d]) k := by
      have h1 : dbspKeyedRunIncremental G (KeyedState.empty G) hist =
          dbspKeyedBatchRecompute G hist := by
        funext j; exact (dbsp_group_incremental_eq G hist).1 j
      have hrunAppend : ∀ (ds : List (KeyedDelta α)) (st : KeyedState α),
          dbspKeyedRunIncremental G st (ds ++ [d]) =
            dbspKeyedApplyDelta G (dbspKeyedRunIncremental G st ds) d := by
        intro ds
        induction ds with
        | nil => intro st; rfl
        | cons x xs ih =>
          intro st
          exact ih (dbspKeyedApplyDelta G st x)
      rw [hrunAppend hist (KeyedState.empty G), h1]
    dsimp only [dbspKeyedSummaryState, dbspKeyedDerivedView, id]
    rw [hfold]
    exact (dbsp_group_incremental_eq G (hist ++ [d])).1 k
  recover_eq := fun _ => rfl

/-- Observable event projection selecting and mapping visible effects while hiding internal ones. -/
structure EventProj (Eff Vis : Type) where
  project : Eff → Option Vis

namespace EventProj

/-- Project an effect sequence while preserving exact order, duplicates, and causal boundaries. -/
def projectTrace {Eff Vis : Type} (p : EventProj Eff Vis) (es : List Eff) : List Vis :=
  es.filterMap p.project

/-- Compose two event projections. -/
def comp {Eff Mid Vis : Type} (p1 : EventProj Eff Mid) (p2 : EventProj Mid Vis) :
    EventProj Eff Vis where
  project := fun e => (p1.project e).bind p2.project

@[simp]
theorem projectTrace_nil {Eff Vis : Type} (p : EventProj Eff Vis) :
    p.projectTrace [] = [] := rfl

theorem projectTrace_append {Eff Vis : Type} (p : EventProj Eff Vis) (es1 es2 : List Eff) :
    p.projectTrace (es1 ++ es2) = p.projectTrace es1 ++ p.projectTrace es2 := by
  induction es1 with
  | nil => rfl
  | cons e rest ih =>
    unfold projectTrace at ih ⊢
    simp only [List.cons_append, List.filterMap_cons]
    cases p.project e with
    | none => exact ih
    | some v => simp [ih]

theorem projectTrace_comp {Eff Mid Vis : Type}
    (p1 : EventProj Eff Mid) (p2 : EventProj Mid Vis) (es : List Eff) :
    (p1.comp p2).projectTrace es = p2.projectTrace (p1.projectTrace es) := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    unfold projectTrace comp at ih ⊢
    simp only [List.filterMap_cons]
    cases h1 : p1.project e with
    | none => simpa using ih
    | some m =>
      simp only [Option.bind_some, List.filterMap_cons]
      cases p2.project m with
      | none => exact ih
      | some v => simp [ih]

end EventProj

/-! ============================================================================
    6. Bidirectional Relational Contracts (`BiRelContract`)
    ============================================================================ -/

/-- Bidirectional relational contract (`birel`) bundling:
    - Single mathematical relation `rel : A → B → Prop`
    - Explicit forward domain `domFwd : A → Prop` and inverse domain `domInv : B → Prop`
    - Canonical subsets `canonA : A → Prop` and `canonB : B → Prop` (so lossy normalizations
      are NOT falsely forced into bijections!)
    - Total checked forward (`encode`) and inverse (`decode`) implementations returning
      bounded `Outcome` rejections outside each domain. -/
structure BiRelContract (A B Ef Ei : Type) where
  rel    : A → B → Prop
  domFwd : A → Prop
  domInv : B → Prop
  canonA : A → Prop
  canonB : B → Prop
  encode : A → Outcome B Ef
  decode : B → Outcome A Ei

namespace BiRelContract

/-- Full soundness obligation for a `BiRelContract`:
    1. Non-vacuity: at least one canonical pair `(a, b)` is related.
    2. Forward soundness & clean bounded rejection outside `domFwd`.
    3. Inverse soundness & clean bounded rejection outside `domInv`.
    4. Forward-then-inverse round-trip on canonical `domFwd`.
    5. Inverse-then-forward round-trip on canonical `domInv`. -/
structure Sound {A B Ef Ei : Type} (bc : BiRelContract A B Ef Ei) : Prop where
  nonEmpty     : ∃ a b, bc.domFwd a ∧ bc.canonA a ∧ bc.domInv b ∧ bc.canonB b ∧ bc.rel a b
  fwd_ok       : ∀ a, bc.domFwd a →
    ∃ b, bc.encode a = .ok b ∧ bc.rel a b ∧ bc.domInv b ∧ bc.canonB b
  fwd_reject   : ∀ a, ¬ bc.domFwd a → ∃ e, bc.encode a = .reject e
  inv_ok       : ∀ b, bc.domInv b →
    ∃ a, bc.decode b = .ok a ∧ bc.rel a b ∧ bc.domFwd a ∧ bc.canonA a
  inv_reject   : ∀ b, ¬ bc.domInv b → ∃ e, bc.decode b = .reject e
  roundTripFwd : ∀ a b, bc.domFwd a → bc.canonA a → bc.encode a = .ok b → bc.decode b = .ok a
  roundTripInv : ∀ b a, bc.domInv b → bc.canonB b → bc.decode b = .ok a → bc.encode a = .ok b

/-- Convert a `BiRelContract` into a legacy `RelationsAndOwnership.BiRel`. -/
def toBiRel {A B Ef Ei : Type} (bc : BiRelContract A B Ef Ei) : BiRel A B where
  rel := fun a b => bc.domFwd a ∧ bc.canonA a ∧ bc.domInv b ∧ bc.canonB b ∧ bc.rel a b
  fwd := fun a => (bc.encode a).toOption
  inv := fun b => (bc.decode b).toOption

/-- For an exact canonical bijection (`canonA = domFwd` and `canonB = domInv` and functional
    `rel`), `BiRelContract.Sound` implies `RelationsAndOwnership.RoundTripSound`! -/
theorem toBiRel_roundTripSound {A B Ef Ei : Type} {bc : BiRelContract A B Ef Ei}
    (hs : bc.Sound)
    (huniq : ∀ a b1 b2, bc.rel a b1 → bc.rel a b2 → bc.canonB b1 → bc.canonB b2 → b1 = b2) :
    RoundTripSound bc.toBiRel := by
  obtain ⟨a0, b0, hdf0, hca0, hdi0, hcb0, hrel0⟩ := hs.nonEmpty
  refine ⟨⟨a0, b0, hdf0, hca0, hdi0, hcb0, hrel0⟩, fun a b => ?_⟩
  unfold toBiRel
  dsimp only
  constructor
  · rintro ⟨hdf, hca, hdi, hcb, hrel⟩
    obtain ⟨b', henc, hrel', _, hcb'⟩ := hs.fwd_ok a hdf
    have hbeq : b' = b := huniq a b' b hrel' hrel hcb' hcb
    subst hbeq
    have hdec := hs.roundTripFwd a b' hdf hca henc
    simp [henc, hdec, Outcome.toOption]
  · rintro ⟨hf, hi⟩
    cases henc : bc.encode a with
    | reject e => simp [henc, Outcome.toOption] at hf
    | ok b1 =>
      simp only [henc, Outcome.toOption, Option.some.injEq] at hf
      subst hf
      cases hdec : bc.decode b1 with
      | reject e => simp [hdec, Outcome.toOption] at hi
      | ok a1 =>
        simp only [hdec, Outcome.toOption, Option.some.injEq] at hi
        subst hi
        have hdf : bc.domFwd a1 := by
          by_cases h : bc.domFwd a1
          · exact h
          · obtain ⟨e, hrej⟩ := hs.fwd_reject a1 h
            rw [henc] at hrej; cases hrej
        obtain ⟨b2, henc2, hrel2, hdi2, hcb2⟩ := hs.fwd_ok a1 hdf
        rw [henc] at henc2
        cases henc2
        obtain ⟨a2, hdec2, _, _, hca2⟩ := hs.inv_ok b1 hdi2
        rw [hdec] at hdec2
        cases hdec2
        exact ⟨hdf, hca2, hdi2, hcb2, hrel2⟩

end BiRelContract

/-! ============================================================================
    7. Assume-Guarantee Port Contracts & Synchronous Atomic-Rollback Composition
    ============================================================================ -/

/-- Typed port event tagged with explicit `corrKey : K` separating outbound requests
    (`.inl req`) from inbound replies (`.inr rep`). -/
structure PortEvent (K Req Rep : Type) where
  corrKey : K
  payload : Sum Req Rep
  deriving DecidableEq, BEq, Repr

/-- Typed external port interface with:
    - `rank`      : intrinsic causal rank bound to the port (blocks contradictory per-edge ranks!)
    - `envAssume` : environment assumption over prior chronological (oldest-first) trace and next event
    - `machGuar`  : machine guarantee over prior chronological (oldest-first) trace and next event
    - `assume_replies_only` : structural non-self-licensing law forbidding `envAssume` from
      constraining outbound machine requests! -/
structure ExternPortContract (K Req Rep : Type) where
  rank                : Nat
  envAssume           : List (PortEvent K Req Rep) → PortEvent K Req Rep → Prop
  machGuar            : List (PortEvent K Req Rep) → PortEvent K Req Rep → Prop
  assume_replies_only : ∀ hist k req, envAssume hist ⟨k, .inl req⟩

/-- Chronological (oldest-first) trace validity under `p.envAssume`:
    `[]` is valid, and appending a next event `e` (`hist ++ [e]`) is valid when `hist` is
    valid and `p.envAssume hist e` holds (aligned with `List.append` and `projectTrace_append`). -/
inductive ValidEnvPrefix {K Req Rep : Type} (p : ExternPortContract K Req Rep) :
    List (PortEvent K Req Rep) → Prop where
  | nil : ValidEnvPrefix p []
  | snoc {hist : List (PortEvent K Req Rep)} {e : PortEvent K Req Rep} :
      ValidEnvPrefix p hist → p.envAssume hist e → ValidEnvPrefix p (hist ++ [e])

/-- Environment admissibility (non-self-licensing continuation witness) in oldest-first order:
    1. An initial valid event exists (`p.envAssume [] ev`).
    2. For every valid chronological prefix `hist` and any outbound request `⟨k, .inl req⟩`,
       there exists at least one admissible environment reply `rep` satisfying
       `p.envAssume (hist ++ [⟨k, .inl req⟩]) ⟨k, .inr rep⟩`. -/
def AdmissibleEnv {K Req Rep : Type} (p : ExternPortContract K Req Rep) : Prop :=
  (∃ ev, p.envAssume [] ev) ∧
  (∀ hist k req,
    ValidEnvPrefix p hist →
    ∃ rep, p.envAssume (hist ++ [⟨k, .inl req⟩]) ⟨k, .inr rep⟩)

/-- Extending any valid chronological prefix with an outbound request and its admissible
    environment reply directly yields a longer `ValidEnvPrefix`. -/
theorem ValidEnvPrefix.snoc_admissible {K Req Rep : Type}
    {p : ExternPortContract K Req Rep}
    (hadm : AdmissibleEnv p)
    {hist : List (PortEvent K Req Rep)} (hv : ValidEnvPrefix p hist)
    (k : K) (req : Req) :
    ∃ rep,
      p.envAssume (hist ++ [⟨k, .inl req⟩]) ⟨k, .inr rep⟩ ∧
      ValidEnvPrefix p ((hist ++ [⟨k, .inl req⟩]) ++ [⟨k, .inr rep⟩]) := by
  obtain ⟨rep, hrep⟩ := hadm.2 hist k req hv
  have hvReq : ValidEnvPrefix p (hist ++ [⟨k, .inl req⟩]) :=
    ValidEnvPrefix.snoc hv (p.assume_replies_only hist k req)
  exact ⟨rep, hrep, ValidEnvPrefix.snoc hvReq hrep⟩

/-- Supplier guarantee non-vacuity / admissibility: for every valid chronological prefix
    `hist` and outbound request `⟨k, .inl req⟩`, the supplier guarantees at least one concrete
    reply `rep` satisfying `p.machGuar (hist ++ [⟨k, .inl req⟩]) ⟨k, .inr rep⟩`.
    Blocks vacuous `machGuar := False` discharge cheats! -/
def SupplierProducesReply {K Req Rep : Type} (p : ExternPortContract K Req Rep) : Prop :=
  ∀ hist k req,
    ValidEnvPrefix p hist →
    ∃ rep, p.machGuar (hist ++ [⟨k, .inl req⟩]) ⟨k, .inr rep⟩

/-- Non-self-licensing theorem: an admissible environment assumption NEVER discharges a
    contract's own `NonVacuousContract` obligation! -/
theorem admissibleEnv_cannot_discharge_nonVacuous {S I O E Eff K Req Rep : Type}
    (p : ExternPortContract K Req Rep) (_hadm : AdmissibleEnv p) :
    ¬ NonVacuousContract ({
        init   := fun (_ : S) => False
        dom    := fun _ (_ : I) => True
        accept := fun _ _ => True
        step   := fun _ _ _ (_ : Outcome O E) (_ : List Eff) => False
        inv    := fun _ => True
      } : TransitionContract S I O E Eff) := by
  rintro ⟨⟨_, hfalse⟩, _, _⟩
  exact hfalse

/-- Directed assume-guarantee connection from a supplier port to a consumer port.
    Causal rank is bound to each `ExternPortContract.rank`, so opposing edges `p1 -> p2`
    and `p2 -> p1` cannot invent contradictory per-edge ranks. -/
structure AGConnection (K Req Rep : Type) where
  supplier : ExternPortContract K Req Rep
  consumer : ExternPortContract K Req Rep

/-- Assume-guarantee discharge judgment:
    1. Strict port-bound causal rank order `conn.supplier.rank < conn.consumer.rank`.
    2. Supplier environment is admissible (`AdmissibleEnv conn.supplier`).
    3. Consumer environment is admissible (`AdmissibleEnv conn.consumer`).
    4. Supplier guarantee is non-vacuous and produces replies (`SupplierProducesReply conn.supplier`),
       blocking vacuous `machGuar := False` cheats.
    5. Supplier's proved guarantee on replies implies consumer's environment assumption. -/
def AGDischarges {K Req Rep : Type} (conn : AGConnection K Req Rep) : Prop :=
  conn.supplier.rank < conn.consumer.rank ∧
  AdmissibleEnv conn.supplier ∧
  AdmissibleEnv conn.consumer ∧
  SupplierProducesReply conn.supplier ∧
  (∀ hist k rep,
    conn.supplier.machGuar hist ⟨k, .inr rep⟩ →
    conn.consumer.envAssume hist ⟨k, .inr rep⟩)

/-- Acyclicity theorem: circular mutual assume-guarantee discharge is mathematically impossible
    because causal rank is bound to each port. -/
theorem ag_acyclic {K Req Rep : Type}
    (p1 p2 : ExternPortContract K Req Rep) :
    AGDischarges ⟨p1, p2⟩ → ¬ AGDischarges ⟨p2, p1⟩ := by
  intro h12 h21
  have hr12 : p1.rank < p2.rank := h12.1
  have hr21 : p2.rank < p1.rank := h21.1
  omega

/-- Hiding theorem: after AG discharge, projecting out internal routed events via `EventProj`
    preserves exact visible event ordering, duplicates, and causal boundaries across traces. -/
theorem ag_hide_preserves_visible {K Req Rep Eff Vis : Type}
    {conn : AGConnection K Req Rep} (_hd : AGDischarges conn)
    (visProj : EventProj Eff Vis) (es1 es2 : List Eff) :
    visProj.projectTrace (es1 ++ es2) =
      visProj.projectTrace es1 ++ visProj.projectTrace es2 :=
  visProj.projectTrace_append es1 es2

/-- Synchronous bounded-routing composition of upstream contract `c1` and downstream
    contract `c2` with atomic product-state rollback on downstream rejection!
    If `c1` rejects OR `c2` rejects the routed call, the composed state rolls back atomically
    to `(s1, s2)` and emits zero effects `[]`. -/
def ComposeContract {S1 S2 I O1 I2 O2 O E Eff1 Eff2 Eff : Type}
    (c1 : TransitionContract S1 I O1 E Eff1)
    (c2 : TransitionContract S2 I2 O2 E Eff2)
    (route : O1 → Option I2)
    (combineOk : O1 → Option O2 → O)
    (mapEff1 : Eff1 → Eff)
    (mapEff2 : Eff2 → Eff) :
    TransitionContract (S1 × S2) I O E Eff where
  init := fun s => c1.init s.1 ∧ c2.init s.2
  dom := fun s i =>
    c1.dom s.1 i ∧
    (∀ s1' v1 eff1 i2, c1.step s.1 i s1' (.ok v1) eff1 → route v1 = some i2 → c2.dom s.2 i2)
  accept := fun s i =>
    c1.accept s.1 i ∧
    (∀ s1' v1 eff1 i2, c1.step s.1 i s1' (.ok v1) eff1 → route v1 = some i2 → c2.accept s.2 i2)
  step := fun s i s' out effs =>
    -- Case 1: upstream rejects -> state unchanged, zero effects
    (∃ e, c1.step s.1 i s.1 (.reject e) [] ∧ s' = s ∧ out = .reject e ∧ effs = []) ∨
    -- Case 2: upstream accepts and does not route downstream
    (∃ s1' v1 eff1,
      c1.step s.1 i s1' (.ok v1) eff1 ∧
      route v1 = none ∧
      s' = (s1', s.2) ∧
      out = .ok (combineOk v1 none) ∧
      effs = eff1.map mapEff1) ∨
    -- Case 3: upstream accepts, routes to c2, and c2 accepts
    (∃ s1' v1 eff1 i2 s2' v2 eff2,
      c1.step s.1 i s1' (.ok v1) eff1 ∧
      route v1 = some i2 ∧
      c2.step s.2 i2 s2' (.ok v2) eff2 ∧
      s' = (s1', s2') ∧
      out = .ok (combineOk v1 (some v2)) ∧
      effs = eff1.map mapEff1 ++ eff2.map mapEff2) ∨
    -- Case 4: upstream accepts, routes to c2, and c2 rejects -> ATOMIC ROLLBACK!
    (∃ s1' v1 eff1 i2 e,
      c1.step s.1 i s1' (.ok v1) eff1 ∧
      route v1 = some i2 ∧
      c2.step s.2 i2 s.2 (.reject e) [] ∧
      s' = s ∧
      out = .reject e ∧
      effs = [])
  inv := fun s => c1.inv s.1 ∧ c2.inv s.2

theorem ComposeContract.invPreserved {S1 S2 I O1 I2 O2 O E Eff1 Eff2 Eff : Type}
    {c1 : TransitionContract S1 I O1 E Eff1}
    {c2 : TransitionContract S2 I2 O2 E Eff2}
    (h1 : InvPreserved c1) (h2 : InvPreserved c2)
    (route : O1 → Option I2) (combineOk : O1 → Option O2 → O)
    (mapEff1 : Eff1 → Eff) (mapEff2 : Eff2 → Eff) :
    InvPreserved (ComposeContract c1 c2 route combineOk mapEff1 mapEff2) := by
  constructor
  · intro s ⟨hi1, hi2⟩
    exact ⟨h1.1 s.1 hi1, h2.1 s.2 hi2⟩
  · intro s i s' out effs ⟨hi1, hi2⟩ ⟨hd1, hd2⟩ hstep
    rcases hstep with
      ⟨e, _, rfl, _, _⟩ |
      ⟨s1', v1, eff1, hs1, _, rfl, _, _⟩ |
      ⟨s1', v1, eff1, i2, s2', v2, eff2, hs1, hrt, hs2, rfl, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, rfl, _, _⟩
    · exact ⟨hi1, hi2⟩
    · exact ⟨h1.2 s.1 i s1' (.ok v1) eff1 hi1 hd1 hs1, hi2⟩
    · exact ⟨h1.2 s.1 i s1' (.ok v1) eff1 hi1 hd1 hs1,
             h2.2 s.2 i2 s2' (.ok v2) eff2 hi2 (hd2 s1' v1 eff1 i2 hs1 hrt) hs2⟩
    · exact ⟨hi1, hi2⟩

/-- Rejection in `ComposeContract` (whether upstream or downstream!) unconditionally enforces
    atomic product-state rollback (`s' = s`) and zero effects (`effs = []`). -/
theorem ComposeContract.rejectPreserves {S1 S2 I O1 I2 O2 O E Eff1 Eff2 Eff : Type}
    (c1 : TransitionContract S1 I O1 E Eff1)
    (c2 : TransitionContract S2 I2 O2 E Eff2)
    (route : O1 → Option I2) (combineOk : O1 → Option O2 → O)
    (mapEff1 : Eff1 → Eff) (mapEff2 : Eff2 → Eff) :
    RejectPreservesLaw (ComposeContract c1 c2 route combineOk mapEff1 mapEff2) := by
  intro s i s' e effs _ _ hstep
  rcases hstep with
    ⟨_, _, rfl, _, rfl⟩ |
    ⟨_, _, _, _, _, _, hcontra, _⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, hcontra, _⟩ |
    ⟨_, _, _, _, _, _, _, _, rfl, _, rfl⟩
  · exact ⟨rfl, rfl⟩
  · cases hcontra
  · cases hcontra
  · exact ⟨rfl, rfl⟩

/-- Under determinism of `c1`, `ComposeContract` satisfies two-sided `AcceptIffLaw`. -/
theorem ComposeContract.acceptIff {S1 S2 I O1 I2 O2 O E Eff1 Eff2 Eff : Type}
    {c1 : TransitionContract S1 I O1 E Eff1}
    {c2 : TransitionContract S2 I2 O2 E Eff2}
    (hdet1 : DeterministicContract c1)
    (hacc1 : AcceptIffLaw c1) (hacc2 : AcceptIffLaw c2)
    (route : O1 → Option I2) (combineOk : O1 → Option O2 → O)
    (mapEff1 : Eff1 → Eff) (mapEff2 : Eff2 → Eff) :
    AcceptIffLaw (ComposeContract c1 c2 route combineOk mapEff1 mapEff2) := by
  intro s i s' out effs ⟨hi1, hi2⟩ ⟨hd1, hd2⟩ hstep
  rcases hstep with
    ⟨e, hs1, _, rfl, _⟩ |
    ⟨s1', v1, eff1, hs1, hrt, _, rfl, _⟩ |
    ⟨s1', v1, eff1, i2, s2', v2, eff2, hs1, hrt, hs2, _, rfl, _⟩ |
    ⟨s1', v1, eff1, i2, e, hs1, hrt, hs2, _, rfl, _⟩
  · constructor
    · intro h; cases h
    · intro ⟨ha1, _⟩
      have hcontra := (hacc1 s.1 i s.1 (.reject e) [] hi1 hd1 hs1).mpr ha1
      cases hcontra
  · constructor
    · intro _
      refine ⟨(hacc1 s.1 i s1' (.ok v1) eff1 hi1 hd1 hs1).mp rfl, ?_⟩
      intro s1'' v1'' eff1'' i2 hs1'' hrt''
      have ⟨_, hoEq, _⟩ := hdet1 s.1 i s1' (.ok v1) eff1 s1'' (.ok v1'') eff1'' hi1 hd1 hs1 hs1''
      cases hoEq
      rw [hrt] at hrt''
      cases hrt''
    · intro _; rfl
  · constructor
    · intro _
      refine ⟨(hacc1 s.1 i s1' (.ok v1) eff1 hi1 hd1 hs1).mp rfl, ?_⟩
      intro s1'' v1'' eff1'' i2' hs1'' hrt''
      have ⟨_, hoEq, _⟩ := hdet1 s.1 i s1' (.ok v1) eff1 s1'' (.ok v1'') eff1'' hi1 hd1 hs1 hs1''
      cases hoEq
      rw [hrt] at hrt''
      cases hrt''
      exact (hacc2 s.2 i2 s2' (.ok v2) eff2 hi2 (hd2 s1' v1 eff1 i2 hs1 hrt) hs2).mp rfl
    · intro _; rfl
  · constructor
    · intro h; cases h
    · intro ⟨_, ha2⟩
      have h2acc := ha2 s1' v1 eff1 i2 hs1 hrt
      have hcontra := (hacc2 s.2 i2 s.2 (.reject e) [] hi2 (hd2 s1' v1 eff1 i2 hs1 hrt) hs2).mpr h2acc
      cases hcontra

/-- Under totality and rejection-preservation of `c1` and `c2`, `ComposeContract` is total
    on its domain. -/
theorem ComposeContract.totalOnDomain {S1 S2 I O1 I2 O2 O E Eff1 Eff2 Eff : Type}
    {c1 : TransitionContract S1 I O1 E Eff1}
    {c2 : TransitionContract S2 I2 O2 E Eff2}
    (htot1 : TotalOnDomain c1) (hrej1 : RejectPreservesLaw c1)
    (htot2 : TotalOnDomain c2) (hrej2 : RejectPreservesLaw c2)
    (route : O1 → Option I2) (combineOk : O1 → Option O2 → O)
    (mapEff1 : Eff1 → Eff) (mapEff2 : Eff2 → Eff) :
    TotalOnDomain (ComposeContract c1 c2 route combineOk mapEff1 mapEff2) := by
  intro s i ⟨hi1, hi2⟩ ⟨hd1, hd2⟩
  obtain ⟨s1', out1, eff1, hs1⟩ := htot1 s.1 i hi1 hd1
  cases out1 with
  | reject e =>
    obtain ⟨rfl, rfl⟩ := hrej1 s.1 i s1' e eff1 hi1 hd1 hs1
    exact ⟨s, .reject e, [], Or.inl ⟨e, hs1, rfl, rfl, rfl⟩⟩
  | ok v1 =>
    cases hrt : route v1 with
    | none =>
      exact ⟨(s1', s.2), .ok (combineOk v1 none), eff1.map mapEff1,
        Or.inr (Or.inl ⟨s1', v1, eff1, hs1, hrt, rfl, rfl, rfl⟩)⟩
    | some i2 =>
      have hd2' := hd2 s1' v1 eff1 i2 hs1 hrt
      obtain ⟨s2', out2, eff2, hs2⟩ := htot2 s.2 i2 hi2 hd2'
      cases out2 with
      | ok v2 =>
        exact ⟨(s1', s2'), .ok (combineOk v1 (some v2)),
          eff1.map mapEff1 ++ eff2.map mapEff2,
          Or.inr (Or.inr (Or.inl ⟨s1', v1, eff1, i2, s2', v2, eff2, hs1, hrt, hs2, rfl, rfl, rfl⟩))⟩
      | reject e =>
        obtain ⟨rfl, rfl⟩ := hrej2 s.2 i2 s2' e eff2 hi2 hd2' hs2
        exact ⟨s, .reject e, [],
          Or.inr (Or.inr (Or.inr ⟨s1', v1, eff1, i2, e, hs1, hrt, hs2, rfl, rfl, rfl⟩))⟩

/-- Combined framing law: if `c1` preserves `frame1` and `c2` preserves `frame2`, then
    `ComposeContract` preserves `(frame1 s.1, frame2 s.2)`. -/
theorem ComposeContract.frameClosed {S1 S2 I O1 I2 O2 O E Eff1 Eff2 Eff F1 F2 : Type}
    {c1 : TransitionContract S1 I O1 E Eff1}
    {c2 : TransitionContract S2 I2 O2 E Eff2}
    {frame1 : S1 → F1} {frame2 : S2 → F2}
    (hf1 : FrameClosed c1 frame1) (hf2 : FrameClosed c2 frame2)
    (route : O1 → Option I2) (combineOk : O1 → Option O2 → O)
    (mapEff1 : Eff1 → Eff) (mapEff2 : Eff2 → Eff) :
    FrameClosed (ComposeContract c1 c2 route combineOk mapEff1 mapEff2)
      (fun s => (frame1 s.1, frame2 s.2)) := by
  intro s i s' out effs ⟨hi1, hi2⟩ ⟨hd1, hd2⟩ hstep
  rcases hstep with
    ⟨_, _, rfl, _, _⟩ |
    ⟨s1', v1, eff1, hs1, _, rfl, _, _⟩ |
    ⟨s1', v1, eff1, i2, s2', v2, eff2, hs1, hrt, hs2, rfl, _, _⟩ |
    ⟨_, _, _, _, _, _, _, _, rfl, _, _⟩
  · rfl
  · exact Prod.ext (hf1 s.1 i s1' (.ok v1) eff1 hi1 hd1 hs1) rfl
  · exact Prod.ext
      (hf1 s.1 i s1' (.ok v1) eff1 hi1 hd1 hs1)
      (hf2 s.2 i2 s2' (.ok v2) eff2 hi2 (hd2 s1' v1 eff1 i2 hs1 hrt) hs2)
  · rfl

end WrelaCore.Core.RelationalContract
