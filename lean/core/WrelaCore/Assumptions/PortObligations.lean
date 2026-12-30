/-
  WrelaCore.Assumptions.PortObligations: Canonical Port Obligation Model,
  Typed History Projections, Anti-Vacuity Laws, and Semantic Invariance
  (Design Contract C / Work Package AU-A1).

  Trust & Soundness Discipline:
  - Tier 0A foundational module with ZERO imports (strictly zero transitive
    dependencies on `WrelaCore.Isa.Rv64`, `WrelaTargets`, or `WrelaCI`).
  - Pure total definitions, zero floating-point arithmetic, zero `sorry`,
    zero custom axioms (strictly within `{propext, Quot.sound, Classical.choice}`).
  - Separates canonical semantic content (`PortObligationCore`) from non-semantic
    authoring/deployment annotations (`ObligationAnnotation`: human label,
    deployed provider name, source map).
  - Enforces Contract C's three anti-vacuity laws (`NonSelfSupporting`,
    `ReachableInputDomain`, `NonVacuousPremise`) over concrete projected
    execution histories.
-/

namespace WrelaCore.Assumptions.PortObligations

/-! ============================================================================
    1. Canonical Port Obligation Semantic Vocabulary
    ============================================================================ -/

/-- Role and trust classification of a port obligation.
    Explicitly separates:
    - `required`: requires a checked supplier discharge (`[REQUIRED SUPPLIER]`),
      failing closed if undischarged;
    - `guaranteed`: exported guarantee provided by a component/supplier (`[GUARANTEED]`);
    - `declaredExternal`: named environmental premise (`[DECLARED EXTERNAL]`),
      permitted only under explicit activation policy (never conflated with an
      unknown binding or an undischarged required supplier). -/
inductive PortDirection where
  | required
  | guaranteed
  | declaredExternal
  deriving DecidableEq, BEq, Repr

/-- Granularity/isolation scope of a port obligation. -/
inductive ScopeKind where
  | perCall
  | perKey (keySpace : String)
  | perSession
  | perEpoch
  | serviceWide
  deriving DecidableEq, BEq, Repr

/-- Canonical scope binding a port identifier, semantic domain, and isolation granularity. -/
structure PortScope where
  portId    : String
  domain    : String
  scopeKind : ScopeKind
  deriving DecidableEq, BEq, Repr

/-- Quantification discipline of an obligation predicate over projected histories. -/
inductive QuantifierKind where
  | universal
  | existential
  | boundedUniversal (bound : Nat)
  | conditionalResponse
  | safetyAlways
  deriving DecidableEq, BEq, Repr

/-- Bounded trigger/input domain of a port obligation.
    `upperInclusive = true` denotes `[lowerBound, upperBound]`;
    `upperInclusive = false` denotes `[lowerBound, upperBound)`. -/
structure TriggerDomain where
  triggerEventTag : String
  lowerBound      : Nat
  upperBound      : Nat
  upperInclusive  : Bool
  deriving DecidableEq, BEq, Repr

/-- Explicit environmental/provider failure model covering crash-stop, omission,
    duplicate delivery, reordering, and optional bounded clock skew / clock stall.
    `Option Nat` avoids non-canonical `(false, k)` encodings. -/
structure FailureModel where
  crashStop       : Bool
  omission        : Bool
  duplicate       : Bool
  reorder         : Bool
  clockSkewTicks  : Option Nat
  clockStallTicks : Option Nat
  deriving DecidableEq, BEq, Repr

/-- Clock/time domain over which temporal predicates are interpreted. -/
inductive TemporalDomain where
  | timeless
  | logicalTick
  | epochBound
  deriving DecidableEq, BEq, Repr

/-- Deadline window with explicit inclusive (`≤ ticks`) vs exclusive (`< ticks`) semantics. -/
inductive DeadlineBound where
  | none
  | within (ticks : Nat) (inclusive : Bool)
  deriving DecidableEq, BEq, Repr

/-- Temporal basis binding time domain, epoch fencing discipline, and deadline bound. -/
structure TemporalBasis where
  domain             : TemporalDomain
  epochFenceRequired : Bool
  deadline           : DeadlineBound
  deriving DecidableEq, BEq, Repr

/-! ============================================================================
    2. Full Execution Histories and Typed Port Projections
    ============================================================================ -/

/-- Authority/actor origin of an execution history event.
    Separating `consumer` from `supplier`/`environment` enforces `NonSelfSupporting`. -/
inductive EventActor where
  | consumer
  | supplier
  | environment
  deriving DecidableEq, BEq, Repr

/-- Event in a full system execution history prior to port projection. -/
structure HistoryEvent where
  actor             : EventActor
  portId            : String
  eventTag          : String
  correlationKey    : String
  correlationVal    : Nat
  epoch             : Nat
  tick              : Nat
  payloadDigest     : Nat
  isConsumerSuccess : Bool
  deriving DecidableEq, BEq, Repr

/-- Port-visible event produced by applying an `EventProjection` to a full history. -/
structure ProjectedEvent where
  actor          : EventActor
  eventTag       : String
  correlationVal : Nat
  epoch          : Nat
  tick           : Nat
  payloadDigest  : Nat
  deriving DecidableEq, BEq, Repr

/-- Typed projection descriptor mapping full execution histories onto port-visible
    events filtered by `portId`, `correlationKey`, and `visibleEventTags`. -/
structure EventProjection where
  portId            : String
  correlationKey    : String
  visibleEventTags  : List String
  preservesOrder    : Bool
  hidesPrivateState : Bool
  deriving DecidableEq, BEq, Repr

/-- Canonical predicate forms over projected port histories.
    Explicitly separates valid environment/supplier behavioral laws from
    forbidden self-supporting or vacuity-discharging forms. -/
inductive PredicateForm where
  | principalAuthentic (claimTag : String)
  | orderedPersistentFlush (writeTag flushAckTag : String)
  | idempotentDedup (effectTag commitTag : String)
  | boundedTickProgress (armTag tickTag : String)
  | correlatedResponse (reqTag respTag : String)
  | causalOrder (beforeTag afterTag : String)
  | consumerProgressSelf (targetTag : String)
  | consumerStateInvariantSelf (invariantName : String)
  | consumerSelfSuccess (goalName : String)
  | dischargeNonVacuity (specName : String)
  | contradictoryFalse
  deriving DecidableEq, BEq, Repr

/-! ============================================================================
    3. Canonical Semantic Core vs Non-Semantic Annotations
    ============================================================================ -/

/-- Canonical semantic descriptor of a port obligation.
    Contains ONLY meaning-bearing fields; excludes human labels, source maps,
    and deployed provider names. -/
structure PortObligationCore where
  direction     : PortDirection
  predicate     : PredicateForm
  scope         : PortScope
  quantifier    : QuantifierKind
  trigger       : TriggerDomain
  failureModel  : FailureModel
  temporalBasis : TemporalBasis
  projection    : EventProjection
  deriving DecidableEq, BEq, Repr

/-- Non-semantic authoring and deployment metadata attached to an obligation.
    Editing these fields MUST NOT change canonical obligation equivalence. -/
structure ObligationAnnotation where
  humanLabel           : String
  deployedProviderName : String
  sourceFile           : String
  sourceLine           : Nat
  sourceCol            : Nat
  deriving DecidableEq, BEq, Repr

/-- Port obligation pairing its canonical semantic core with non-semantic annotations. -/
structure PortObligation where
  core       : PortObligationCore
  annotation : ObligationAnnotation
  deriving DecidableEq, BEq, Repr

/-! ============================================================================
    4. Direction Predicates, Domains, Deadlines, Projections, and Semantics
    ============================================================================ -/

/-- True iff `d` is an assumption (`required` or `declaredExternal`), not a guarantee. -/
def PortDirection.isAssumption : PortDirection → Bool
  | .required         => true
  | .declaredExternal => true
  | .guaranteed       => false

/-- True iff `d` requires a checked supplier discharge. -/
def PortDirection.requiresSupplier : PortDirection → Bool
  | .required => true
  | _         => false

/-- True iff `d` is an explicit external environmental premise. -/
def PortDirection.isDeclaredExternal : PortDirection → Bool
  | .declaredExternal => true
  | _                 => false

/-- Membership of natural-number key/input `x` in `TriggerDomain`. -/
def TriggerDomain.contains (d : TriggerDomain) (x : Nat) : Prop :=
  d.lowerBound ≤ x ∧ (if d.upperInclusive then x ≤ d.upperBound else x < d.upperBound)

/-- A trigger domain is non-empty iff it names a non-empty event tag and contains
    at least one reachable input value `x`. -/
def TriggerDomain.nonEmpty (d : TriggerDomain) : Prop :=
  d.triggerEventTag ≠ "" ∧ ∃ x : Nat, d.contains x

/-- Satisfaction of a `DeadlineBound` by `elapsed` ticks.
    Distinguishes inclusive (`elapsed ≤ limit`) from exclusive (`elapsed < limit`). -/
def DeadlineBound.satisfiedBy (b : DeadlineBound) (elapsed : Nat) : Prop :=
  match b with
  | .none => True
  | .within limit true  => elapsed ≤ limit
  | .within limit false => elapsed < limit

/-- Decidable filter determining whether `EventProjection` exposes `ev` at the port boundary. -/
def EventProjection.acceptsEvent (p : EventProjection) (ev : HistoryEvent) : Bool :=
  decide (ev.portId = p.portId) &&
  decide (ev.correlationKey = p.correlationKey) &&
  p.visibleEventTags.contains ev.eventTag &&
  (!p.hidesPrivateState || !ev.isConsumerSuccess)

/-- Typed projection from a full execution history to port-visible events. -/
def EventProjection.project (p : EventProjection) (history : List HistoryEvent) :
    List ProjectedEvent :=
  history.filterMap fun ev =>
    if p.acceptsEvent ev then
      some
        { actor          := ev.actor
          eventTag       := ev.eventTag
          correlationVal := ev.correlationVal
          epoch          := ev.epoch
          tick           := ev.tick
          payloadDigest  := ev.payloadDigest }
    else
      none

/-- Denotational semantics of a `PredicateForm` over a projected port history under `basis`. -/
def PredicateForm.holdsOnProjected
    (pred : PredicateForm) (basis : TemporalBasis) (evs : List ProjectedEvent) : Prop :=
  match pred with
  | .principalAuthentic claimTag =>
      ∀ ev ∈ evs, ev.eventTag = claimTag → ev.actor ≠ .consumer ∧ 0 < ev.correlationVal
  | .orderedPersistentFlush writeTag flushAckTag =>
      ∀ (j : Nat) (ack : ProjectedEvent),
        evs[j]? = some ack →
        ack.eventTag = flushAckTag →
        ack.actor = .supplier →
        ∃ (i : Nat) (wr : ProjectedEvent),
          i < j ∧ evs[i]? = some wr ∧
          wr.eventTag = writeTag ∧ wr.correlationVal = ack.correlationVal
  | .idempotentDedup effectTag commitTag =>
      (∀ (j : Nat) (c : ProjectedEvent),
        evs[j]? = some c →
        c.eventTag = commitTag →
        ∃ (i : Nat) (e : ProjectedEvent),
          i < j ∧ evs[i]? = some e ∧
          e.eventTag = effectTag ∧ e.correlationVal = c.correlationVal) ∧
      (∀ (i j : Nat) (c1 c2 : ProjectedEvent),
        evs[i]? = some c1 →
        evs[j]? = some c2 →
        c1.eventTag = commitTag →
        c2.eventTag = commitTag →
        c1.correlationVal = c2.correlationVal →
        i = j)
  | .boundedTickProgress armTag tickTag =>
      ∀ (i : Nat) (a : ProjectedEvent),
        evs[i]? = some a →
        a.eventTag = armTag →
        ∃ (j : Nat) (t : ProjectedEvent),
          i < j ∧ evs[j]? = some t ∧
          t.eventTag = tickTag ∧
          t.correlationVal = a.correlationVal ∧
          (basis.epochFenceRequired = true → t.epoch = a.epoch) ∧
          a.tick < t.tick ∧
          basis.deadline.satisfiedBy (t.tick - a.tick)
  | .correlatedResponse reqTag respTag =>
      ∀ (i : Nat) (r : ProjectedEvent),
        evs[i]? = some r →
        r.eventTag = reqTag →
        ∃ (j : Nat) (p : ProjectedEvent),
          i < j ∧ evs[j]? = some p ∧
          p.eventTag = respTag ∧
          p.correlationVal = r.correlationVal ∧
          r.tick ≤ p.tick ∧
          basis.deadline.satisfiedBy (p.tick - r.tick)
  | .causalOrder beforeTag afterTag =>
      ∀ (j : Nat) (a : ProjectedEvent),
        evs[j]? = some a →
        a.eventTag = afterTag →
        ∃ (i : Nat) (b : ProjectedEvent),
          i < j ∧ evs[i]? = some b ∧
          b.eventTag = beforeTag ∧ b.correlationVal = a.correlationVal
  | .consumerProgressSelf _       => ∃ ev ∈ evs, ev.actor = .consumer
  | .consumerStateInvariantSelf _ => ∃ ev ∈ evs, ev.actor = .consumer
  | .consumerSelfSuccess _        => ∃ ev ∈ evs, ev.actor = .consumer
  | .dischargeNonVacuity _        => False
  | .contradictoryFalse           => False

/-- Full-history satisfaction: project `history` through `c.projection` and evaluate `c.predicate`. -/
def PortObligationCore.satisfiedByHistory
    (c : PortObligationCore) (history : List HistoryEvent) : Prop :=
  c.predicate.holdsOnProjected c.temporalBasis (c.projection.project history)

/-! ============================================================================
    5. Contract C Anti-Vacuity Laws and Canonical Equivalence
    ============================================================================ -/

/-- Anti-Vacuity Law 1 (`NonSelfSupporting`):
    An assumption (`required` or `declaredExternal`) CANNOT require the consumer
    to make progress, assert the consumer's own state invariant, assume the
    consumer's own success, or expose consumer private state through its projection. -/
def NonSelfSupporting (o : PortObligation) : Prop :=
  o.core.direction = .guaranteed ∨
    (o.core.projection.hidesPrivateState = true ∧
      match o.core.predicate with
      | .consumerProgressSelf _
      | .consumerStateInvariantSelf _
      | .consumerSelfSuccess _ => False
      | _ => True)

/-- Anti-Vacuity Law 2 (`ReachableInputDomain`):
    The trigger/input domain is non-empty, its port matches the obligation scope,
    and its trigger event tag is observable through the port projection. -/
def ReachableInputDomain (o : PortObligation) : Prop :=
  o.core.trigger.nonEmpty ∧
  o.core.projection.portId = o.core.scope.portId ∧
  o.core.trigger.triggerEventTag ∈ o.core.projection.visibleEventTags

/-- Anti-Vacuity Law 3 (`NonVacuousPremise`):
    An obligation CANNOT discharge non-vacuity via an assumption or assert `False`,
    and MUST admit at least one concrete history containing an observable trigger
    in its trigger domain that satisfies the projected predicate. -/
def NonVacuousPremise (o : PortObligation) : Prop :=
  (match o.core.predicate with
   | .dischargeNonVacuity _ | .contradictoryFalse => False
   | _ => True) ∧
  ∃ h : List HistoryEvent,
    (∃ ev ∈ h,
      o.core.projection.acceptsEvent ev = true ∧
      ev.eventTag = o.core.trigger.triggerEventTag ∧
      o.core.trigger.contains ev.correlationVal) ∧
    o.core.satisfiedByHistory h

/-- Full Contract C admissibility predicate combining all three anti-vacuity laws. -/
def AdmissibleObligation (o : PortObligation) : Prop :=
  NonSelfSupporting o ∧ ReachableInputDomain o ∧ NonVacuousPremise o

/-- Canonical semantic equivalence of port obligations:
    strictly determined by `PortObligationCore`, independent of human labels,
    source spans, and deployed provider names. -/
def ObligEquiv (a b : PortObligation) : Prop :=
  a.core = b.core

/-! ============================================================================
    6. Semantic Invariance, Strict Discrimination, Projection & Rejection Theorems
    ============================================================================ -/

theorem obligEquiv_refl (a : PortObligation) : ObligEquiv a a := rfl

theorem obligEquiv_symm {a b : PortObligation} (h : ObligEquiv a b) : ObligEquiv b a :=
  h.symm

theorem obligEquiv_trans {a b c : PortObligation}
    (hab : ObligEquiv a b) (hbc : ObligEquiv b c) : ObligEquiv a c :=
  hab.trans hbc

/-- Renaming the human label preserves canonical obligation equivalence. -/
theorem obligEquiv_rename_label (o : PortObligation) (newLabel : String) :
    ObligEquiv o { o with annotation := { o.annotation with humanLabel := newLabel } } :=
  rfl

/-- Renaming the deployed provider preserves canonical obligation equivalence. -/
theorem obligEquiv_rename_provider (o : PortObligation) (newProvider : String) :
    ObligEquiv o { o with annotation := { o.annotation with deployedProviderName := newProvider } } :=
  rfl

/-- Moving source file / line / column preserves canonical obligation equivalence. -/
theorem obligEquiv_relocate_source (o : PortObligation) (file : String) (line col : Nat) :
    ObligEquiv o
      { o with annotation := { o.annotation with
          sourceFile := file, sourceLine := line, sourceCol := col } } :=
  rfl

/-- Replacing the entire non-semantic annotation preserves canonical obligation equivalence. -/
theorem obligEquiv_reannotate (o : PortObligation) (ann : ObligationAnnotation) :
    ObligEquiv o { o with annotation := ann } :=
  rfl

theorem not_obligEquiv_of_direction_ne {a b : PortObligation}
    (h : a.core.direction ≠ b.core.direction) : ¬ ObligEquiv a b := by
  intro heq; exact h (congrArg PortObligationCore.direction heq)

theorem not_obligEquiv_of_predicate_ne {a b : PortObligation}
    (h : a.core.predicate ≠ b.core.predicate) : ¬ ObligEquiv a b := by
  intro heq; exact h (congrArg PortObligationCore.predicate heq)

theorem not_obligEquiv_of_scope_ne {a b : PortObligation}
    (h : a.core.scope ≠ b.core.scope) : ¬ ObligEquiv a b := by
  intro heq; exact h (congrArg PortObligationCore.scope heq)

theorem not_obligEquiv_of_quantifier_ne {a b : PortObligation}
    (h : a.core.quantifier ≠ b.core.quantifier) : ¬ ObligEquiv a b := by
  intro heq; exact h (congrArg PortObligationCore.quantifier heq)

theorem not_obligEquiv_of_trigger_ne {a b : PortObligation}
    (h : a.core.trigger ≠ b.core.trigger) : ¬ ObligEquiv a b := by
  intro heq; exact h (congrArg PortObligationCore.trigger heq)

theorem not_obligEquiv_of_failureModel_ne {a b : PortObligation}
    (h : a.core.failureModel ≠ b.core.failureModel) : ¬ ObligEquiv a b := by
  intro heq; exact h (congrArg PortObligationCore.failureModel heq)

theorem not_obligEquiv_of_temporalBasis_ne {a b : PortObligation}
    (h : a.core.temporalBasis ≠ b.core.temporalBasis) : ¬ ObligEquiv a b := by
  intro heq; exact h (congrArg PortObligationCore.temporalBasis heq)

theorem not_obligEquiv_of_deadline_ne {a b : PortObligation}
    (h : a.core.temporalBasis.deadline ≠ b.core.temporalBasis.deadline) : ¬ ObligEquiv a b := by
  intro heq
  exact h (congrArg (fun c => c.temporalBasis.deadline) heq)

/-- Flipping deadline inclusivity (`inclusive` vs `!inclusive`) strictly changes the obligation. -/
theorem not_obligEquiv_of_deadline_inclusivity_flip {a b : PortObligation}
    (k : Nat) (inc : Bool)
    (ha : a.core.temporalBasis.deadline = .within k inc)
    (hb : b.core.temporalBasis.deadline = .within k (!inc)) :
    ¬ ObligEquiv a b := by
  apply not_obligEquiv_of_deadline_ne
  rw [ha, hb]
  cases inc <;> intro h <;> cases h

theorem not_obligEquiv_of_projection_ne {a b : PortObligation}
    (h : a.core.projection ≠ b.core.projection) : ¬ ObligEquiv a b := by
  intro heq; exact h (congrArg PortObligationCore.projection heq)

/-- Mutating the projection's correlation key strictly changes the obligation. -/
theorem not_obligEquiv_of_correlationKey_ne {a b : PortObligation}
    (h : a.core.projection.correlationKey ≠ b.core.projection.correlationKey) :
    ¬ ObligEquiv a b := by
  intro heq
  exact h (congrArg (fun c => c.projection.correlationKey) heq)

/-- `required` (checked supplier) and `declaredExternal` (explicit external premise) are distinct. -/
theorem required_ne_declaredExternal :
    PortDirection.required ≠ PortDirection.declaredExternal := by
  decide

/-- At the exact deadline boundary `elapsed = limit`, inclusive `within limit true`
    is satisfied whereas exclusive `within limit false` is violated. -/
theorem deadline_inclusive_vs_exclusive_at_boundary (limit : Nat) :
    (DeadlineBound.within limit true).satisfiedBy limit ∧
    ¬ (DeadlineBound.within limit false).satisfiedBy limit := by
  simp only [DeadlineBound.satisfiedBy]
  exact ⟨Nat.le_refl limit, Nat.lt_irrefl limit⟩

theorem project_nil (p : EventProjection) : p.project [] = [] := rfl

theorem project_append (p : EventProjection) (h1 h2 : List HistoryEvent) :
    p.project (h1 ++ h2) = p.project h1 ++ p.project h2 := by
  simp [EventProjection.project, List.filterMap_append]

/-- When `hidesPrivateState = true`, inserting or removing any `isConsumerSuccess = true`
    event leaves the port-visible projection bit-for-bit identical. -/
theorem project_drops_consumer_success_event (p : EventProjection)
    (h1 h2 : List HistoryEvent) (ev : HistoryEvent)
    (hhide : p.hidesPrivateState = true)
    (hpriv : ev.isConsumerSuccess = true) :
    p.project (h1 ++ ev :: h2) = p.project (h1 ++ h2) := by
  have hacc : p.acceptsEvent ev = false := by
    simp [EventProjection.acceptsEvent, hhide, hpriv]
  simp [EventProjection.project, List.filterMap_append, hacc]

theorem satisfiedByHistory_of_obligEquiv {a b : PortObligation}
    (heq : ObligEquiv a b) (h : List HistoryEvent) :
    a.core.satisfiedByHistory h ↔ b.core.satisfiedByHistory h := by
  simp [ObligEquiv] at heq
  rw [heq]

theorem nonSelfSupporting_of_obligEquiv {a b : PortObligation}
    (heq : ObligEquiv a b) (h : NonSelfSupporting a) : NonSelfSupporting b := by
  simp only [NonSelfSupporting] at h ⊢
  rw [← heq]
  exact h

theorem reachableInputDomain_of_obligEquiv {a b : PortObligation}
    (heq : ObligEquiv a b) (h : ReachableInputDomain a) : ReachableInputDomain b := by
  simp only [ReachableInputDomain] at h ⊢
  rw [← heq]
  exact h

theorem nonVacuousPremise_of_obligEquiv {a b : PortObligation}
    (heq : ObligEquiv a b) (h : NonVacuousPremise a) : NonVacuousPremise b := by
  simp only [NonVacuousPremise] at h ⊢
  rw [← heq]
  exact h

/-- Canonical obligation equivalence preserves full Contract C admissibility. -/
theorem admissible_of_obligEquiv {a b : PortObligation}
    (heq : ObligEquiv a b) (h : AdmissibleObligation a) : AdmissibleObligation b :=
  ⟨nonSelfSupporting_of_obligEquiv heq h.1,
   reachableInputDomain_of_obligEquiv heq h.2.1,
   nonVacuousPremise_of_obligEquiv heq h.2.2⟩

/-- Contract C rejection: an assumption may not require consumer progress. -/
theorem reject_consumer_progress_assumption (o : PortObligation) (tag : String)
    (hdir : o.core.direction ≠ .guaranteed)
    (hpred : o.core.predicate = .consumerProgressSelf tag) :
    ¬ NonSelfSupporting o := by
  intro hns
  rcases hns with hg | ⟨_, hp⟩
  · exact hdir hg
  · rw [hpred] at hp; exact hp

/-- Contract C rejection: an assumption may not assert the consumer's own state invariant. -/
theorem reject_consumer_invariant_assumption (o : PortObligation) (inv : String)
    (hdir : o.core.direction ≠ .guaranteed)
    (hpred : o.core.predicate = .consumerStateInvariantSelf inv) :
    ¬ NonSelfSupporting o := by
  intro hns
  rcases hns with hg | ⟨_, hp⟩
  · exact hdir hg
  · rw [hpred] at hp; exact hp

/-- Contract C rejection: an assumption may not assert the consumer's own success. -/
theorem reject_consumer_self_success_assumption (o : PortObligation) (goal : String)
    (hdir : o.core.direction ≠ .guaranteed)
    (hpred : o.core.predicate = .consumerSelfSuccess goal) :
    ¬ NonSelfSupporting o := by
  intro hns
  rcases hns with hg | ⟨_, hp⟩
  · exact hdir hg
  · rw [hpred] at hp; exact hp

/-- Contract C rejection: an assumption projection may not expose consumer private state. -/
theorem reject_assumption_exposing_private_state (o : PortObligation)
    (hdir : o.core.direction ≠ .guaranteed)
    (hpriv : o.core.projection.hidesPrivateState = false) :
    ¬ NonSelfSupporting o := by
  intro hns
  rcases hns with hg | ⟨hhide, _⟩
  · exact hdir hg
  · rw [hpriv] at hhide; cases hhide

/-- Contract C rejection: inverted trigger bounds (`upperBound < lowerBound`) are unreachable. -/
theorem reject_unreachable_inverted_bounds (d : TriggerDomain)
    (hinv : d.upperBound < d.lowerBound) : ¬ d.nonEmpty := by
  intro ⟨_, x, hlo, hhi⟩
  cases hinc : d.upperInclusive with
  | true => simp [hinc] at hhi; omega
  | false => simp [hinc] at hhi; omega

/-- Contract C rejection: empty half-open trigger bounds (`upperBound ≤ lowerBound` with
    `upperInclusive = false`) are unreachable. -/
theorem reject_unreachable_empty_exclusive_bounds (d : TriggerDomain)
    (hexc : d.upperInclusive = false) (hle : d.upperBound ≤ d.lowerBound) :
    ¬ d.nonEmpty := by
  intro ⟨_, x, hlo, hhi⟩
  simp [hexc] at hhi
  omega

/-- Contract C rejection: an empty trigger event tag yields an unreachable input domain. -/
theorem reject_empty_trigger_tag (d : TriggerDomain) (hempty : d.triggerEventTag = "") :
    ¬ d.nonEmpty := by
  intro ⟨hne, _⟩
  exact hne hempty

/-- Contract C rejection: an obligation cannot discharge non-vacuity via an assumption. -/
theorem reject_discharge_non_vacuity (o : PortObligation) (specName : String)
    (hpred : o.core.predicate = .dischargeNonVacuity specName) :
    ¬ NonVacuousPremise o := by
  intro ⟨hstruct, _⟩
  rw [hpred] at hstruct
  exact hstruct

/-- Contract C rejection: a contradictory `False` premise is vacuously invalid. -/
theorem reject_contradictory_false (o : PortObligation)
    (hpred : o.core.predicate = .contradictoryFalse) :
    ¬ NonVacuousPremise o := by
  intro ⟨hstruct, _⟩
  rw [hpred] at hstruct
  exact hstruct

/-- Contract C semantic anti-vacuity rejection: a `boundedTickProgress` obligation with
    an impossible deadline (`≤ 0` or `< 1`) admits zero triggered satisfying histories. -/
theorem reject_impossible_tick_deadline (o : PortObligation) (arm tick : String)
    (limit : Nat) (inclusive : Bool)
    (hpred : o.core.predicate = .boundedTickProgress arm tick)
    (htrig : o.core.trigger.triggerEventTag = arm)
    (hdl : o.core.temporalBasis.deadline = .within limit inclusive)
    (himp : (inclusive = true ∧ limit = 0) ∨ (inclusive = false ∧ limit ≤ 1)) :
    ¬ NonVacuousPremise o := by
  intro ⟨_, h, ⟨ev, hev, hacc, hevtag, _⟩, hsat⟩
  let pe : ProjectedEvent :=
    { actor := ev.actor, eventTag := ev.eventTag, correlationVal := ev.correlationVal,
      epoch := ev.epoch, tick := ev.tick, payloadDigest := ev.payloadDigest }
  have hmem : pe ∈ o.core.projection.project h := by
    unfold EventProjection.project
    exact List.mem_filterMap.mpr ⟨ev, hev, by simp [hacc, pe]⟩
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hmem
  unfold PortObligationCore.satisfiedByHistory at hsat
  rw [hpred] at hsat
  have hpetag : pe.eventTag = arm := by simp [pe, hevtag, htrig]
  obtain ⟨j, t, _, _, _, _, _, hlt, hbound⟩ := hsat i pe hi hpetag
  rw [hdl] at hbound
  rcases himp with ⟨rfl, rfl⟩ | ⟨rfl, hle⟩
  · simp [DeadlineBound.satisfiedBy] at hbound
    omega
  · simp [DeadlineBound.satisfiedBy] at hbound
    omega

/-- Top-level admissibility corollary: self-assuming success is rejected. -/
theorem admissible_rejects_self_success (o : PortObligation) (goal : String)
    (hdir : o.core.direction ≠ .guaranteed)
    (hpred : o.core.predicate = .consumerSelfSuccess goal) :
    ¬ AdmissibleObligation o :=
  fun hadm => reject_consumer_self_success_assumption o goal hdir hpred hadm.1

/-- Top-level admissibility corollary: an unreachable trigger domain is rejected. -/
theorem admissible_rejects_unreachable_domain (o : PortObligation)
    (hunreach : ¬ o.core.trigger.nonEmpty) :
    ¬ AdmissibleObligation o :=
  fun hadm => hunreach hadm.2.1.1

/-- Top-level admissibility corollary: attempting to discharge non-vacuity is rejected. -/
theorem admissible_rejects_non_vacuity_discharge (o : PortObligation) (specName : String)
    (hpred : o.core.predicate = .dischargeNonVacuity specName) :
    ¬ AdmissibleObligation o :=
  fun hadm => reject_discharge_non_vacuity o specName hpred hadm.2.2

end WrelaCore.Assumptions.PortObligations
