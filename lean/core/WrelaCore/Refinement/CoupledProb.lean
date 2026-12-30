/-
  WrelaCore.Refinement.CoupledProb: Target-neutral paired-run noninterference
  composition and exact float-free finite-measure preservation (AU-R3).

  Provides:
  1. Structured multi-channel observations (`ObsChannels`: public payload, timing /
     branch-cost, variable length, branch/mode selection, and recovery channels)
     together with `PairedRunSystem`, `PairedRunNI`, `PairedRunRefines`, and
     anti-vacuity companion `TotalPairedRunRefines`:
     - Enforces non-widening public-input classification (`pub_in_back`) and
       injective release translation (`mapRel_inj`), preventing implementations from
       reclassifying secrets as public inputs or smuggling extra secret bits into
       widened concrete release channels.
     - Reflexivity (`refl`), vertical composition (`comp` over `C → B → S` composing
       state relations, observation maps `π1.comp π2`, and release maps `mapRel2 ∘ mapRel1`),
       representation-change lemma (`change_repr`), `PairedRunNI` preservation
       (`preserves_ni`), bridge to `RefinementJudgment`, direct side-channel / early-release
       refutation lemmas, and proof that functional refinement alone does NOT imply secrecy.
  2. Exact float-free finite probability distributions (`FiniteDist α` encoded as
     `List (α × Nat)` with strictly positive `totalWeight > 0`), pushforward
     (`pushforward`), independent product (`prod`), exact conditioning (`condDist`),
     exact sequential dependent composition (`bindJoint`), named entropy/independence
     assumptions (`EntropyModel`), exact pushforward refinement (`DistPushforwardRefines`),
     relational couplings (`Coupling`, `CouplingRefines`) with relational Gluing Lemma
     (`CouplingRefines.comp`), conditional continuation handoff laws
     (`cond_handoff_preserves_joint`, `cond_handoff_change_repr`), and separate
     universal worst-case safety (`SafeDistRefines`, plus bidirectional separation from
     distributional laws).

  Architectural invariants:
  - Target-neutral Tier 0A foundation: imports ONLY `WrelaCore.Refinement.Basic` and
    `WrelaCore.Refinement.Composition` (ZERO transitive import path to
    `WrelaCore.Isa.Rv64`, `WrelaCore.Core.HyperProbReflect`, `WrelaTargets`, or `WrelaCI`).
  - Pure Lean 4 soundness discipline: strictly `{propext, Quot.sound, Classical.choice}`;
    zero `sorry`, custom axioms, `native_decide`, `bv_decide`, `unsafe`, `partial`,
    `implemented_by`, or floating-point operations.
-/
import WrelaCore.Refinement.Basic
import WrelaCore.Refinement.Composition

namespace WrelaCore.Refinement

open WrelaCore.Core.RelationalContract

/-! ============================================================================
    1. Multi-Channel Observations, Paired-Run NI & Release Composition
    ============================================================================ -/

/-- Canonical target-neutral multi-channel observation record capturing:
    - `pubOut`    : public observable payload
    - `timing`    : timing / branch-cost model observation
    - `varLen`    : variable-length / framing size observation
    - `selection` : branch / mode / switch-policy selection observation
    - `recovery`  : crash-cut / recovery-boundary observation
    Parametric over target observation types so RV64, Wasm, and abstract layers
    never compare literal cross-ISA program counters. -/
structure ObsChannels (Pub Tim Len Sel Rec : Type) where
  pubOut    : Pub
  timing    : Tim
  varLen    : Len
  selection : Sel
  recovery  : Rec
  deriving DecidableEq, BEq, Repr

/-- Target-neutral layer bundled with observed execution, explicit public observation
    projections (including attacker-visible channel map `pubObs`), and an explicit
    authorized declassification/release policy `pol`. -/
structure PairedRunSystem (S I O E Eff Obs PS PI PO PEff PObs Rel : Type) where
  contract  : TransitionContract S I O E Eff
  run       : ObservedRun S I O E Eff Obs
  run_sound : ObservedRunSound contract run
  pubState  : S → PS
  pubIn     : I → PI
  pubOut    : Outcome O E → PO
  pubEffs   : List Eff → PEff
  pubObs    : Obs → PObs
  pol       : ReleasePolicy S I O E Rel

/-- Termination-sensitive paired-run noninterference modulo explicit public observation
    map `sys.pubObs` and explicit authorized declassification policy `sys.pol`:
    1. Equal public pre-state and public input imply equivalent termination behavior.
    2. Whenever both runs terminate, they unconditionally agree on acceptance polarity
       (`o1.isOk = o2.isOk`) and release authorization (`pol.authorized`).
    3. Whenever they also agree on permitted release (`pol.EffectiveEq`), they produce
       identical public post-states, public outcomes, public effect traces, AND
       identical attacker-visible observations (`pubObs`, covering timing, variable
       length, selection, and recovery channels). -/
def PairedRunNI {S I O E Eff Obs PS PI PO PEff PObs Rel : Type}
    (sys : PairedRunSystem S I O E Eff Obs PS PI PO PEff PObs Rel) : Prop :=
  ∀ s1 s2 i1 i2,
    sys.contract.inv s1 → sys.contract.inv s2 →
    sys.contract.dom s1 i1 → sys.contract.dom s2 i2 →
    sys.pubState s1 = sys.pubState s2 →
    sys.pubIn i1 = sys.pubIn i2 →
    ((sys.run s1 i1).isSome ↔ (sys.run s2 i2).isSome) ∧
    (∀ s1' o1 eff1 obs1 s2' o2 eff2 obs2,
      sys.run s1 i1 = some (s1', o1, eff1, obs1) →
      sys.run s2 i2 = some (s2', o2, eff2, obs2) →
      o1.isOk = o2.isOk ∧
      (sys.pol.authorized s1 i1 o1 ↔ sys.pol.authorized s2 i2 o2) ∧
      (sys.pol.EffectiveEq s1 i1 o1 s2 i2 o2 →
        sys.pubState s1' = sys.pubState s2' ∧
        sys.pubOut o1 = sys.pubOut o2 ∧
        sys.pubEffs eff1 = sys.pubEffs eff2 ∧
        sys.pubObs obs1 = sys.pubObs obs2))

/-- Target-neutral paired-run refinement `impl ──[R, π, mapRel]──► spec` connecting
    concrete and abstract layers across distinct outcome/effect/observation/release
    types without comparing cross-ISA internals. -/
structure PairedRunRefines
    {Sc Sa I OC EC EffC ObsC PSC PIC POC PEffC PObsC RelC
     OA EA EffA ObsA PSA PIA POA PEffA PObsA RelA : Type}
    (R : Sc → Sa → Prop)
    (π : ObsMap OC EC EffC OA EA EffA)
    (mapRel : RelC → RelA)
    (impl : PairedRunSystem Sc I OC EC EffC ObsC PSC PIC POC PEffC PObsC RelC)
    (spec : PairedRunSystem Sa I OA EA EffA ObsA PSA PIA POA PEffA PObsA RelA) : Prop where
  init_sim       : ∀ sc, impl.contract.init sc → ∃ sa, spec.contract.init sa ∧ R sc sa
  inv_cover      : ∀ sc, impl.contract.inv sc → ∃ sa, spec.contract.inv sa ∧ R sc sa
  dom_preserve   : ∀ sc sa i, R sc sa → impl.contract.inv sc → spec.contract.inv sa →
    spec.contract.dom sa i → impl.contract.dom sc i
  dom_reflect    : ∀ sc sa i, R sc sa → impl.contract.inv sc → spec.contract.inv sa →
    impl.contract.dom sc i → spec.contract.dom sa i
  accept_preserve : ∀ sc sa i, R sc sa → impl.contract.inv sc → spec.contract.inv sa →
    spec.contract.dom sa i → (impl.contract.accept sc i ↔ spec.contract.accept sa i)
  step_sim       : ∀ sc sa i sc' outC effsC,
    R sc sa → impl.contract.inv sc → spec.contract.inv sa → spec.contract.dom sa i →
    impl.contract.step sc i sc' outC effsC →
    ∃ sa', spec.contract.step sa i sa' (π.mapOutcome outC) (π.projectEffs effsC) ∧ R sc' sa'
  pub_state_fwd  : ∀ sc1 sc2 sa1 sa2, R sc1 sa1 → R sc2 sa2 →
    impl.pubState sc1 = impl.pubState sc2 → spec.pubState sa1 = spec.pubState sa2
  pub_in_fwd     : ∀ i1 i2, impl.pubIn i1 = impl.pubIn i2 → spec.pubIn i1 = spec.pubIn i2
  pub_in_back    : ∀ i1 i2, spec.pubIn i1 = spec.pubIn i2 → impl.pubIn i1 = impl.pubIn i2
  pub_state_back : ∀ sc1 sc2 sa1 sa2, R sc1 sa1 → R sc2 sa2 →
    spec.pubState sa1 = spec.pubState sa2 → impl.pubState sc1 = impl.pubState sc2
  pub_out_back   : ∀ o1 o2,
    spec.pubOut (π.mapOutcome o1) = spec.pubOut (π.mapOutcome o2) →
    impl.pubOut o1 = impl.pubOut o2
  pub_effs_back  : ∀ e1 e2,
    spec.pubEffs (π.projectEffs e1) = spec.pubEffs (π.projectEffs e2) →
    impl.pubEffs e1 = impl.pubEffs e2
  auth_iff       : ∀ sc sa i oC, R sc sa →
    (impl.pol.authorized sc i oC ↔ spec.pol.authorized sa i (π.mapOutcome oC))
  release_comm   : ∀ sc sa i oC, R sc sa → impl.pol.authorized sc i oC →
    Option.map mapRel (impl.pol.release sc i oC) = spec.pol.release sa i (π.mapOutcome oC)
  mapRel_inj     : ∀ r1 r2, mapRel r1 = mapRel r2 → r1 = r2
  run_sim        : ∀ sc sa i, R sc sa → impl.contract.inv sc → spec.contract.inv sa →
    spec.contract.dom sa i →
    ((impl.run sc i).isSome ↔ (spec.run sa i).isSome) ∧
    (∀ sc' oC effC obsC, impl.run sc i = some (sc', oC, effC, obsC) →
      ∃ sa' obsA,
        spec.run sa i = some (sa', π.mapOutcome oC, π.projectEffs effC, obsA) ∧ R sc' sa')
  paired_obs_sim : ∀ sc1 sa1 sc2 sa2 i1 i2 sc1' sc2' sa1' sa2' oC1 oC2 effC1 effC2
    obsC1 obsC2 obsA1 obsA2,
    R sc1 sa1 → R sc2 sa2 → impl.contract.inv sc1 → impl.contract.inv sc2 →
    spec.contract.inv sa1 → spec.contract.inv sa2 →
    spec.contract.dom sa1 i1 → spec.contract.dom sa2 i2 →
    impl.pubState sc1 = impl.pubState sc2 →
    impl.pubIn i1 = impl.pubIn i2 →
    (impl.pol.authorized sc1 i1 oC1 ↔ impl.pol.authorized sc2 i2 oC2) →
    impl.pol.EffectiveEq sc1 i1 oC1 sc2 i2 oC2 →
    impl.run sc1 i1 = some (sc1', oC1, effC1, obsC1) →
    impl.run sc2 i2 = some (sc2', oC2, effC2, obsC2) →
    spec.run sa1 i1 = some (sa1', π.mapOutcome oC1, π.projectEffs effC1, obsA1) →
    spec.run sa2 i2 = some (sa2', π.mapOutcome oC2, π.projectEffs effC2, obsA2) →
    spec.pubObs obsA1 = spec.pubObs obsA2 →
    impl.pubObs obsC1 = impl.pubObs obsC2

namespace PairedRunRefines

/-- Concrete permitted-release equivalence implies abstract permitted-release equivalence
    across any `PairedRunRefines` step. -/
theorem effectiveEq_fwd
    {Sc Sa I OC EC EffC ObsC PSC PIC POC PEffC PObsC RelC
     OA EA EffA ObsA PSA PIA POA PEffA PObsA RelA : Type}
    {R : Sc → Sa → Prop} {π : ObsMap OC EC EffC OA EA EffA} {mapRel : RelC → RelA}
    {impl : PairedRunSystem Sc I OC EC EffC ObsC PSC PIC POC PEffC PObsC RelC}
    {spec : PairedRunSystem Sa I OA EA EffA ObsA PSA PIA POA PEffA PObsA RelA}
    (h : PairedRunRefines R π mapRel impl spec)
    {sc1 sa1 sc2 sa2 : _} {i1 i2 : I} {oC1 oC2 : Outcome OC EC}
    (hr1 : R sc1 sa1) (hr2 : R sc2 sa2)
    (heff : impl.pol.EffectiveEq sc1 i1 oC1 sc2 i2 oC2) :
    spec.pol.EffectiveEq sa1 i1 (π.mapOutcome oC1) sa2 i2 (π.mapOutcome oC2) := by
  obtain ⟨rC, hp1, hp2⟩ := heff
  refine ⟨Option.map mapRel rC, ?_, ?_⟩
  · rcases hp1 with ⟨ha1, rfl⟩ | ⟨hna1, rfl⟩
    · exact Or.inl ⟨(h.auth_iff sc1 sa1 i1 oC1 hr1).mp ha1, h.release_comm sc1 sa1 i1 oC1 hr1 ha1⟩
    · exact Or.inr ⟨fun hA => hna1 ((h.auth_iff sc1 sa1 i1 oC1 hr1).mpr hA), rfl⟩
  · rcases hp2 with ⟨ha2, rfl⟩ | ⟨hna2, rfl⟩
    · exact Or.inl ⟨(h.auth_iff sc2 sa2 i2 oC2 hr2).mp ha2, h.release_comm sc2 sa2 i2 oC2 hr2 ha2⟩
    · exact Or.inr ⟨fun hA => hna2 ((h.auth_iff sc2 sa2 i2 oC2 hr2).mpr hA), rfl⟩

/-- Non-widening release reflection: because `mapRel_inj` forbids collapsing distinct
    concrete releases into a single abstract release, abstract permitted-release
    equivalence reflects back to concrete permitted-release equivalence. -/
theorem effectiveEq_bwd
    {Sc Sa I OC EC EffC ObsC PSC PIC POC PEffC PObsC RelC
     OA EA EffA ObsA PSA PIA POA PEffA PObsA RelA : Type}
    {R : Sc → Sa → Prop} {π : ObsMap OC EC EffC OA EA EffA} {mapRel : RelC → RelA}
    {impl : PairedRunSystem Sc I OC EC EffC ObsC PSC PIC POC PEffC PObsC RelC}
    {spec : PairedRunSystem Sa I OA EA EffA ObsA PSA PIA POA PEffA PObsA RelA}
    (h : PairedRunRefines R π mapRel impl spec)
    {sc1 sa1 sc2 sa2 : _} {i1 i2 : I} {oC1 oC2 : Outcome OC EC}
    (hr1 : R sc1 sa1) (hr2 : R sc2 sa2)
    (heff : spec.pol.EffectiveEq sa1 i1 (π.mapOutcome oC1) sa2 i2 (π.mapOutcome oC2)) :
    impl.pol.EffectiveEq sc1 i1 oC1 sc2 i2 oC2 := by
  obtain ⟨rA, hp1, hp2⟩ := heff
  rcases hp1 with ⟨haA1, hrA1⟩ | ⟨hnaA1, hrA1⟩
  · have haC1 := (h.auth_iff sc1 sa1 i1 oC1 hr1).mpr haA1
    have hcomm1 := h.release_comm sc1 sa1 i1 oC1 hr1 haC1
    rcases hp2 with ⟨haA2, hrA2⟩ | ⟨hnaA2, hrA2⟩
    · have haC2 := (h.auth_iff sc2 sa2 i2 oC2 hr2).mpr haA2
      have hcomm2 := h.release_comm sc2 sa2 i2 oC2 hr2 haC2
      have hmapEq : Option.map mapRel (impl.pol.release sc1 i1 oC1) =
          Option.map mapRel (impl.pol.release sc2 i2 oC2) := by
        rw [hcomm1, hcomm2, ← hrA1, ← hrA2]
      have hrelEq : impl.pol.release sc1 i1 oC1 = impl.pol.release sc2 i2 oC2 := by
        cases h1 : impl.pol.release sc1 i1 oC1 <;> cases h2 : impl.pol.release sc2 i2 oC2
        · rfl
        · rw [h1, h2] at hmapEq; cases hmapEq
        · rw [h1, h2] at hmapEq; cases hmapEq
        · rw [h1, h2] at hmapEq
          simp only [Option.map_some, Option.some.injEq] at hmapEq
          exact congrArg some (h.mapRel_inj _ _ hmapEq)
      exact ReleasePolicy.effectiveEq_of_auth impl.pol haC1 haC2 hrelEq
    · have hnaC2 : ¬ impl.pol.authorized sc2 i2 oC2 :=
        fun hc => hnaA2 ((h.auth_iff sc2 sa2 i2 oC2 hr2).mp hc)
      have hnone : impl.pol.release sc1 i1 oC1 = none := by
        have hm : Option.map mapRel (impl.pol.release sc1 i1 oC1) = none := by
          rw [hcomm1, ← hrA1, hrA2]
        cases h1 : impl.pol.release sc1 i1 oC1
        · rfl
        · rw [h1] at hm; cases hm
      exact ⟨none, Or.inl ⟨haC1, hnone.symm⟩, Or.inr ⟨hnaC2, rfl⟩⟩
  · have hnaC1 : ¬ impl.pol.authorized sc1 i1 oC1 :=
      fun hc => hnaA1 ((h.auth_iff sc1 sa1 i1 oC1 hr1).mp hc)
    rcases hp2 with ⟨haA2, hrA2⟩ | ⟨hnaA2, _⟩
    · have haC2 := (h.auth_iff sc2 sa2 i2 oC2 hr2).mpr haA2
      have hcomm2 := h.release_comm sc2 sa2 i2 oC2 hr2 haC2
      have hnone : impl.pol.release sc2 i2 oC2 = none := by
        have hm : Option.map mapRel (impl.pol.release sc2 i2 oC2) = none := by
          rw [hcomm2, ← hrA2, hrA1]
        cases h2 : impl.pol.release sc2 i2 oC2
        · rfl
        · rw [h2] at hm; cases hm
      exact ⟨none, Or.inr ⟨hnaC1, rfl⟩, Or.inl ⟨haC2, hnone.symm⟩⟩
    · have hnaC2 : ¬ impl.pol.authorized sc2 i2 oC2 :=
        fun hc => hnaA2 ((h.auth_iff sc2 sa2 i2 oC2 hr2).mp hc)
      exact ReleasePolicy.effectiveEq_of_unauth impl.pol hnaC1 hnaC2

/-- Every `PairedRunRefines` implies a valid functional `RefinementJudgment {}`
    preserving observation projection `π`. -/
theorem toRefinementJudgment
    {Sc Sa I OC EC EffC ObsC PSC PIC POC PEffC PObsC RelC
     OA EA EffA ObsA PSA PIA POA PEffA PObsA RelA : Type}
    {R : Sc → Sa → Prop} {π : ObsMap OC EC EffC OA EA EffA} {mapRel : RelC → RelA}
    {impl : PairedRunSystem Sc I OC EC EffC ObsC PSC PIC POC PEffC PObsC RelC}
    {spec : PairedRunSystem Sa I OA EA EffA ObsA PSA PIA POA PEffA PObsA RelA}
    (i0 : I) (h : PairedRunRefines R π mapRel impl spec) :
    RefinementJudgment {} R π (EnvAssumption.trivial () i0)
      (LayerSystem.ofContract impl.contract) (LayerSystem.ofContract spec.contract)
      (CostBridge.id CostAlgebra.unitTrivial) where
  init_sim           := fun _ => h.init_sim
  dom_preserve       := fun _ _ _ sc sa i _ => h.dom_preserve sc sa i
  accept_preserve    := fun _ _ _ sc sa i _ => h.accept_preserve sc sa i
  step_sim           := fun _ _ _ _ sc sa i sc' outC effsC _ => h.step_sim sc sa i sc' outC effsC
  env_discipline     := fun _ _ _ _ => True.intro
  frame_law          := fun hf => by cases hf
  stutter_law        := fun hf => by cases hf
  stutter_discipline := fun _ _ _ _ hf => hf
  cost_law           := fun hf => by cases hf
  recovery_law       := fun hf => by cases hf

/-- Flagship paired-run NI preservation theorem:
    if `impl` satisfies `PairedRunRefines R π mapRel impl spec` and `spec` satisfies
    `PairedRunNI`, then `impl` inherits full termination-sensitive `PairedRunNI`
    including all timing, variable-length, selection, and recovery channels in `pubObs`. -/
theorem preserves_ni
    {Sc Sa I OC EC EffC ObsC PSC PIC POC PEffC PObsC RelC
     OA EA EffA ObsA PSA PIA POA PEffA PObsA RelA : Type}
    {R : Sc → Sa → Prop} {π : ObsMap OC EC EffC OA EA EffA} {mapRel : RelC → RelA}
    {impl : PairedRunSystem Sc I OC EC EffC ObsC PSC PIC POC PEffC PObsC RelC}
    {spec : PairedRunSystem Sa I OA EA EffA ObsA PSA PIA POA PEffA PObsA RelA}
    (h : PairedRunRefines R π mapRel impl spec)
    (hni : PairedRunNI spec) :
    PairedRunNI impl := by
  intro sc1 sc2 i1 i2 hcInv1 hcInv2 hcDom1 hcDom2 hpubS hpubI
  obtain ⟨sa1, haInv1, hr1⟩ := h.inv_cover sc1 hcInv1
  obtain ⟨sa2, haInv2, hr2⟩ := h.inv_cover sc2 hcInv2
  have haDom1 := h.dom_reflect sc1 sa1 i1 hr1 hcInv1 haInv1 hcDom1
  have haDom2 := h.dom_reflect sc2 sa2 i2 hr2 hcInv2 haInv2 hcDom2
  have hpubSA := h.pub_state_fwd sc1 sc2 sa1 sa2 hr1 hr2 hpubS
  have hpubIA := h.pub_in_fwd i1 i2 hpubI
  have hpair := hni sa1 sa2 i1 i2 haInv1 haInv2 haDom1 haDom2 hpubSA hpubIA
  have hsim1 := h.run_sim sc1 sa1 i1 hr1 hcInv1 haInv1 haDom1
  have hsim2 := h.run_sim sc2 sa2 i2 hr2 hcInv2 haInv2 haDom2
  constructor
  · exact hsim1.1.trans (hpair.1.trans hsim2.1.symm)
  · intro sc1' oC1 effC1 obsC1 sc2' oC2 effC2 obsC2 hrunC1 hrunC2
    obtain ⟨sa1', obsA1, hrunA1, hr1'⟩ := hsim1.2 sc1' oC1 effC1 obsC1 hrunC1
    obtain ⟨sa2', obsA2, hrunA2, hr2'⟩ := hsim2.2 sc2' oC2 effC2 obsC2 hrunC2
    obtain ⟨hokA, hauthA, hrelImp⟩ :=
      hpair.2 sa1' (π.mapOutcome oC1) (π.projectEffs effC1) obsA1
              sa2' (π.mapOutcome oC2) (π.projectEffs effC2) obsA2 hrunA1 hrunA2
    have hokC : oC1.isOk = oC2.isOk := by
      simpa [ObsMap.mapOutcome_isOk] using hokA
    have hauthC : impl.pol.authorized sc1 i1 oC1 ↔ impl.pol.authorized sc2 i2 oC2 :=
      (h.auth_iff sc1 sa1 i1 oC1 hr1).trans
        (hauthA.trans (h.auth_iff sc2 sa2 i2 oC2 hr2).symm)
    refine ⟨hokC, hauthC, ?_⟩
    intro heffC
    have heffA := h.effectiveEq_fwd hr1 hr2 heffC
    obtain ⟨hpubS', hpubO', hpubE', hpubObsA⟩ := hrelImp heffA
    refine ⟨h.pub_state_back sc1' sc2' sa1' sa2' hr1' hr2' hpubS',
            h.pub_out_back oC1 oC2 hpubO',
            h.pub_effs_back effC1 effC2 hpubE',
            h.paired_obs_sim sc1 sa1 sc2 sa2 i1 i2 sc1' sc2' sa1' sa2' oC1 oC2 effC1 effC2
              obsC1 obsC2 obsA1 obsA2 hr1 hr2 hcInv1 hcInv2 haInv1 haInv2 haDom1 haDom2
              hpubS hpubI hauthC heffC hrunC1 hrunC2 hrunA1 hrunA2 hpubObsA⟩

/-- Reflexivity (`refl`) of `PairedRunRefines`. -/
theorem refl {S I O E Eff Obs PS PI PO PEff PObs Rel : Type}
    (sys : PairedRunSystem S I O E Eff Obs PS PI PO PEff PObs Rel) :
    PairedRunRefines Eq (ObsMap.id O E Eff) id sys sys where
  init_sim        := fun s hi => ⟨s, hi, rfl⟩
  inv_cover       := fun s hi => ⟨s, hi, rfl⟩
  dom_preserve    := fun _ _ _ heq _ _ hd => heq ▸ hd
  dom_reflect     := fun _ _ _ heq _ _ hd => heq ▸ hd
  accept_preserve := fun _ _ _ heq _ _ _ => by subst heq; exact Iff.rfl
  step_sim        := fun _ _ _ s' out effs heq _ _ _ hs => by
    subst heq; rw [ObsMap.id_mapOutcome, ObsMap.id_projectEffs]; exact ⟨s', hs, rfl⟩
  pub_state_fwd   := fun _ _ _ _ h1 h2 hp => by subst h1; subst h2; exact hp
  pub_in_fwd      := fun _ _ hp => hp
  pub_in_back     := fun _ _ hp => hp
  pub_state_back  := fun _ _ _ _ h1 h2 hp => by subst h1; subst h2; exact hp
  pub_out_back    := fun _ _ hp => by simpa [ObsMap.id_mapOutcome] using hp
  pub_effs_back   := fun _ _ hp => by simpa [ObsMap.id_projectEffs] using hp
  auth_iff        := fun _ _ _ _ heq => by subst heq; simp [ObsMap.id_mapOutcome]
  release_comm    := fun _ _ _ o heq _ => by
    subst heq; simp only [ObsMap.id_mapOutcome]; cases sys.pol.release _ _ o <;> rfl
  mapRel_inj      := fun _ _ h => h
  run_sim         := fun _ _ _ heq _ _ _ => by
    subst heq
    refine ⟨Iff.rfl, fun s' out effs obs hr => ?_⟩
    rw [ObsMap.id_mapOutcome, ObsMap.id_projectEffs]
    exact ⟨s', obs, hr, rfl⟩
  paired_obs_sim  := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 _ _ _ _ _ _ _ _ _ _
      hc1 hc2 ha1 ha2 hobs => by
    subst h1; subst h2
    rw [ObsMap.id_mapOutcome, ObsMap.id_projectEffs] at ha1 ha2
    rw [hc1] at ha1; rw [hc2] at ha2
    cases ha1; cases ha2
    exact hobs

/-- Vertical composition (`comp`: `C → B → S`) of `PairedRunRefines`:
    composes state relations `relCompInv mid.contract.inv R1 R2`, observation maps
    `π1.comp π2`, and release maps `mapRel2 ∘ mapRel1` without leaking timing,
    variable-length, selection, or recovery differences across layers. -/
theorem comp
    {Sc Sm Sa I OC EC EffC ObsC PSC PIC POC PEffC PObsC RelC
     OM EM EffM ObsM PSM PIM POM PEffM PObsM RelM
     OA EA EffA ObsA PSA PIA POA PEffA PObsA RelA : Type}
    {R1 : Sc → Sm → Prop} {R2 : Sm → Sa → Prop}
    {π1 : ObsMap OC EC EffC OM EM EffM} {π2 : ObsMap OM EM EffM OA EA EffA}
    {mapRel1 : RelC → RelM} {mapRel2 : RelM → RelA}
    {impl : PairedRunSystem Sc I OC EC EffC ObsC PSC PIC POC PEffC PObsC RelC}
    {mid  : PairedRunSystem Sm I OM EM EffM ObsM PSM PIM POM PEffM PObsM RelM}
    {spec : PairedRunSystem Sa I OA EA EffA ObsA PSA PIA POA PEffA PObsA RelA}
    (hmidInv : InvPreserved mid.contract)
    (h1 : PairedRunRefines R1 π1 mapRel1 impl mid)
    (h2 : PairedRunRefines R2 π2 mapRel2 mid spec) :
    PairedRunRefines (relCompInv mid.contract.inv R1 R2) (π1.comp π2) (mapRel2 ∘ mapRel1)
      impl spec where
  init_sim := by
    intro sc hi
    obtain ⟨sm, hmi, hr1⟩ := h1.init_sim sc hi
    obtain ⟨sa, hsi, hr2⟩ := h2.init_sim sm hmi
    exact ⟨sa, hsi, sm, hmidInv.1 sm hmi, hr1, hr2⟩
  inv_cover := by
    intro sc hcInv
    obtain ⟨sm, hmInv, hr1⟩ := h1.inv_cover sc hcInv
    obtain ⟨sa, haInv, hr2⟩ := h2.inv_cover sm hmInv
    exact ⟨sa, haInv, sm, hmInv, hr1, hr2⟩
  dom_preserve := by
    intro sc sa i ⟨sm, hmInv, hr1, hr2⟩ hcInv haInv haDom
    exact h1.dom_preserve sc sm i hr1 hcInv hmInv (h2.dom_preserve sm sa i hr2 hmInv haInv haDom)
  dom_reflect := by
    intro sc sa i ⟨sm, hmInv, hr1, hr2⟩ hcInv haInv hcDom
    exact h2.dom_reflect sm sa i hr2 hmInv haInv (h1.dom_reflect sc sm i hr1 hcInv hmInv hcDom)
  accept_preserve := by
    intro sc sa i ⟨sm, hmInv, hr1, hr2⟩ hcInv haInv haDom
    have hmDom := h2.dom_preserve sm sa i hr2 hmInv haInv haDom
    exact (h1.accept_preserve sc sm i hr1 hcInv hmInv hmDom).trans
      (h2.accept_preserve sm sa i hr2 hmInv haInv haDom)
  step_sim := by
    intro sc sa i sc' outC effsC ⟨sm, hmInv, hr1, hr2⟩ hcInv haInv haDom hstep
    have hmDom := h2.dom_preserve sm sa i hr2 hmInv haInv haDom
    obtain ⟨sm', hstepM, hr1'⟩ := h1.step_sim sc sm i sc' outC effsC hr1 hcInv hmInv hmDom hstep
    have hmInv' := hmidInv.2 sm i sm' (π1.mapOutcome outC) (π1.projectEffs effsC) hmInv hmDom hstepM
    obtain ⟨sa', hstepS, hr2'⟩ :=
      h2.step_sim sm sa i sm' (π1.mapOutcome outC) (π1.projectEffs effsC) hr2 hmInv haInv haDom hstepM
    rw [← ObsMap.comp_mapOutcome π1 π2 outC, ← ObsMap.comp_projectEffs π1 π2 effsC] at hstepS
    exact ⟨sa', hstepS, sm', hmInv', hr1', hr2'⟩
  pub_state_fwd := by
    intro sc1 sc2 sa1 sa2 ⟨sm1, _, hr11, hr21⟩ ⟨sm2, _, hr12, hr22⟩ hp
    exact h2.pub_state_fwd sm1 sm2 sa1 sa2 hr21 hr22 (h1.pub_state_fwd sc1 sc2 sm1 sm2 hr11 hr12 hp)
  pub_in_fwd := fun i1 i2 hp => h2.pub_in_fwd i1 i2 (h1.pub_in_fwd i1 i2 hp)
  pub_in_back := fun i1 i2 hp => h1.pub_in_back i1 i2 (h2.pub_in_back i1 i2 hp)
  pub_state_back := by
    intro sc1 sc2 sa1 sa2 ⟨sm1, _, hr11, hr21⟩ ⟨sm2, _, hr12, hr22⟩ hp
    exact h1.pub_state_back sc1 sc2 sm1 sm2 hr11 hr12 (h2.pub_state_back sm1 sm2 sa1 sa2 hr21 hr22 hp)
  pub_out_back := by
    intro o1 o2 hp
    rw [ObsMap.comp_mapOutcome, ObsMap.comp_mapOutcome] at hp
    exact h1.pub_out_back o1 o2 (h2.pub_out_back _ _ hp)
  pub_effs_back := by
    intro e1 e2 hp
    rw [ObsMap.comp_projectEffs, ObsMap.comp_projectEffs] at hp
    exact h1.pub_effs_back e1 e2 (h2.pub_effs_back _ _ hp)
  auth_iff := by
    intro sc sa i oC ⟨sm, _, hr1, hr2⟩
    rw [ObsMap.comp_mapOutcome]
    exact (h1.auth_iff sc sm i oC hr1).trans (h2.auth_iff sm sa i (π1.mapOutcome oC) hr2)
  release_comm := by
    intro sc sa i oC ⟨sm, _, hr1, hr2⟩ hauthC
    have hauthM := (h1.auth_iff sc sm i oC hr1).mp hauthC
    have h1c := h1.release_comm sc sm i oC hr1 hauthC
    have h2c := h2.release_comm sm sa i (π1.mapOutcome oC) hr2 hauthM
    rw [ObsMap.comp_mapOutcome, ← h2c, ← h1c]
    cases impl.pol.release sc i oC <;> rfl
  mapRel_inj := fun _ _ h => h1.mapRel_inj _ _ (h2.mapRel_inj _ _ h)
  run_sim := by
    intro sc sa i ⟨sm, hmInv, hr1, hr2⟩ hcInv haInv haDom
    have hmDom := h2.dom_preserve sm sa i hr2 hmInv haInv haDom
    have hsim1 := h1.run_sim sc sm i hr1 hcInv hmInv hmDom
    have hsim2 := h2.run_sim sm sa i hr2 hmInv haInv haDom
    refine ⟨hsim1.1.trans hsim2.1, ?_⟩
    intro sc' oC effC obsC hrunC
    obtain ⟨sm', obsM, hrunM, hr1'⟩ := hsim1.2 sc' oC effC obsC hrunC
    have hmStep := mid.run_sound sm i sm' (π1.mapOutcome oC) (π1.projectEffs effC) obsM hmInv hmDom hrunM
    have hmInv' := hmidInv.2 sm i sm' (π1.mapOutcome oC) (π1.projectEffs effC) hmInv hmDom hmStep
    obtain ⟨sa', obsA, hrunA, hr2'⟩ :=
      hsim2.2 sm' (π1.mapOutcome oC) (π1.projectEffs effC) obsM hrunM
    rw [← ObsMap.comp_mapOutcome π1 π2 oC, ← ObsMap.comp_projectEffs π1 π2 effC] at hrunA
    exact ⟨sa', obsA, hrunA, sm', hmInv', hr1', hr2'⟩
  paired_obs_sim := by
    intro sc1 sa1 sc2 sa2 i1 i2 sc1' sc2' sa1' sa2' oC1 oC2 effC1 effC2 obsC1 obsC2 obsA1 obsA2
      ⟨sm1, hmInv1, hr11, hr21⟩ ⟨sm2, hmInv2, hr12, hr22⟩ hcInv1 hcInv2 haInv1 haInv2
      haDom1 haDom2 hpubSC hpubIC hauthC heffC hrunC1 hrunC2 hrunA1 hrunA2 hobsA
    have hmDom1 := h2.dom_preserve sm1 sa1 i1 hr21 hmInv1 haInv1 haDom1
    have hmDom2 := h2.dom_preserve sm2 sa2 i2 hr22 hmInv2 haInv2 haDom2
    have hpubSM := h1.pub_state_fwd sc1 sc2 sm1 sm2 hr11 hr12 hpubSC
    have hpubIM := h1.pub_in_fwd i1 i2 hpubIC
    have hauthM : mid.pol.authorized sm1 i1 (π1.mapOutcome oC1) ↔
        mid.pol.authorized sm2 i2 (π1.mapOutcome oC2) :=
      (h1.auth_iff sc1 sm1 i1 oC1 hr11).symm.trans
        (hauthC.trans (h1.auth_iff sc2 sm2 i2 oC2 hr12))
    have heffM := h1.effectiveEq_fwd hr11 hr12 heffC
    obtain ⟨sm1', obsM1, hrunM1, _⟩ :=
      (h1.run_sim sc1 sm1 i1 hr11 hcInv1 hmInv1 hmDom1).2 sc1' oC1 effC1 obsC1 hrunC1
    obtain ⟨sm2', obsM2, hrunM2, _⟩ :=
      (h1.run_sim sc2 sm2 i2 hr12 hcInv2 hmInv2 hmDom2).2 sc2' oC2 effC2 obsC2 hrunC2
    rw [ObsMap.comp_mapOutcome, ObsMap.comp_projectEffs] at hrunA1 hrunA2
    have hobsM : mid.pubObs obsM1 = mid.pubObs obsM2 :=
      h2.paired_obs_sim sm1 sa1 sm2 sa2 i1 i2 sm1' sm2' sa1' sa2'
        (π1.mapOutcome oC1) (π1.mapOutcome oC2) (π1.projectEffs effC1) (π1.projectEffs effC2)
        obsM1 obsM2 obsA1 obsA2 hr21 hr22 hmInv1 hmInv2 haInv1 haInv2 haDom1 haDom2
        hpubSM hpubIM hauthM heffM hrunM1 hrunM2 hrunA1 hrunA2 hobsA
    exact h1.paired_obs_sim sc1 sm1 sc2 sm2 i1 i2 sc1' sc2' sm1' sm2' oC1 oC2 effC1 effC2
      obsC1 obsC2 obsM1 obsM2 hr11 hr12 hcInv1 hcInv2 hmInv1 hmInv2 hmDom1 hmDom2
      hpubSC hpubIC hauthC heffC hrunC1 hrunC2 hrunM1 hrunM2 hobsM

/-- Representation-change lemma (`change_repr`):
    constructs `PairedRunRefines (fun sc sa => repr sc = sa) π mapRel impl spec`
    directly from a functional state representation abstraction `repr : Sc → Sa`
    preserving invariants, domains, acceptance, transitions, public views, releases,
    and paired observations. -/
theorem change_repr
    {Sc Sa I OC EC EffC ObsC PSC PIC POC PEffC PObsC RelC
     OA EA EffA ObsA PSA PIA POA PEffA PObsA RelA : Type}
    (repr : Sc → Sa)
    (π : ObsMap OC EC EffC OA EA EffA)
    (mapRel : RelC → RelA)
    (impl : PairedRunSystem Sc I OC EC EffC ObsC PSC PIC POC PEffC PObsC RelC)
    (spec : PairedRunSystem Sa I OA EA EffA ObsA PSA PIA POA PEffA PObsA RelA)
    (hinit : ∀ sc, impl.contract.init sc → spec.contract.init (repr sc))
    (hinv  : ∀ sc, impl.contract.inv sc → spec.contract.inv (repr sc))
    (hdom  : ∀ sc i, impl.contract.inv sc → (impl.contract.dom sc i ↔ spec.contract.dom (repr sc) i))
    (hacc  : ∀ sc i, impl.contract.inv sc → spec.contract.dom (repr sc) i →
      (impl.contract.accept sc i ↔ spec.contract.accept (repr sc) i))
    (hstep : ∀ sc i sc' outC effsC, impl.contract.inv sc → spec.contract.dom (repr sc) i →
      impl.contract.step sc i sc' outC effsC →
      spec.contract.step (repr sc) i (repr sc') (π.mapOutcome outC) (π.projectEffs effsC))
    (hpubS : ∀ sc1 sc2, impl.pubState sc1 = impl.pubState sc2 ↔
      spec.pubState (repr sc1) = spec.pubState (repr sc2))
    (hpubI : ∀ i1 i2, impl.pubIn i1 = impl.pubIn i2 ↔ spec.pubIn i1 = spec.pubIn i2)
    (hpubO : ∀ o1 o2, spec.pubOut (π.mapOutcome o1) = spec.pubOut (π.mapOutcome o2) →
      impl.pubOut o1 = impl.pubOut o2)
    (hpubE : ∀ e1 e2, spec.pubEffs (π.projectEffs e1) = spec.pubEffs (π.projectEffs e2) →
      impl.pubEffs e1 = impl.pubEffs e2)
    (hauth : ∀ sc i oC, impl.pol.authorized sc i oC ↔ spec.pol.authorized (repr sc) i (π.mapOutcome oC))
    (hrel  : ∀ sc i oC, impl.pol.authorized sc i oC →
      Option.map mapRel (impl.pol.release sc i oC) = spec.pol.release (repr sc) i (π.mapOutcome oC))
    (hmapRelInj : ∀ r1 r2, mapRel r1 = mapRel r2 → r1 = r2)
    (hrun  : ∀ sc i, impl.contract.inv sc → spec.contract.dom (repr sc) i →
      ((impl.run sc i).isSome ↔ (spec.run (repr sc) i).isSome) ∧
      (∀ sc' oC effC obsC, impl.run sc i = some (sc', oC, effC, obsC) →
        ∃ obsA, spec.run (repr sc) i = some (repr sc', π.mapOutcome oC, π.projectEffs effC, obsA)))
    (hobs  : ∀ sc1 sc2 i1 i2 sc1' sc2' oC1 oC2 effC1 effC2 obsC1 obsC2 obsA1 obsA2,
      impl.contract.inv sc1 → impl.contract.inv sc2 →
      spec.contract.dom (repr sc1) i1 → spec.contract.dom (repr sc2) i2 →
      impl.pubState sc1 = impl.pubState sc2 →
      impl.pubIn i1 = impl.pubIn i2 →
      (impl.pol.authorized sc1 i1 oC1 ↔ impl.pol.authorized sc2 i2 oC2) →
      impl.pol.EffectiveEq sc1 i1 oC1 sc2 i2 oC2 →
      impl.run sc1 i1 = some (sc1', oC1, effC1, obsC1) →
      impl.run sc2 i2 = some (sc2', oC2, effC2, obsC2) →
      spec.run (repr sc1) i1 = some (repr sc1', π.mapOutcome oC1, π.projectEffs effC1, obsA1) →
      spec.run (repr sc2) i2 = some (repr sc2', π.mapOutcome oC2, π.projectEffs effC2, obsA2) →
      spec.pubObs obsA1 = spec.pubObs obsA2 →
      impl.pubObs obsC1 = impl.pubObs obsC2) :
    PairedRunRefines (fun sc sa => repr sc = sa) π mapRel impl spec where
  init_sim        := fun sc hi => ⟨repr sc, hinit sc hi, rfl⟩
  inv_cover       := fun sc hi => ⟨repr sc, hinv sc hi, rfl⟩
  dom_preserve    := fun sc _ i hr hcInv _ hd => by subst hr; exact (hdom sc i hcInv).mpr hd
  dom_reflect     := fun sc _ i hr hcInv _ hd => by subst hr; exact (hdom sc i hcInv).mp hd
  accept_preserve := fun sc _ i hr hcInv _ hd => by subst hr; exact hacc sc i hcInv hd
  step_sim        := fun sc _ i sc' outC effsC hr hcInv _ hd hs => by
    subst hr; exact ⟨repr sc', hstep sc i sc' outC effsC hcInv hd hs, rfl⟩
  pub_state_fwd   := fun sc1 sc2 _ _ hr1 hr2 hp => by subst hr1; subst hr2; exact (hpubS sc1 sc2).mp hp
  pub_in_fwd      := fun i1 i2 hp => (hpubI i1 i2).mp hp
  pub_in_back     := fun i1 i2 hp => (hpubI i1 i2).mpr hp
  pub_state_back  := fun sc1 sc2 _ _ hr1 hr2 hp => by subst hr1; subst hr2; exact (hpubS sc1 sc2).mpr hp
  pub_out_back    := hpubO
  pub_effs_back   := hpubE
  auth_iff        := fun sc _ i oC hr => by subst hr; exact hauth sc i oC
  release_comm    := fun sc _ i oC hr ha => by subst hr; exact hrel sc i oC ha
  mapRel_inj      := hmapRelInj
  run_sim         := fun sc _ i hr hcInv _ hd => by
    subst hr
    obtain ⟨hterm, hres⟩ := hrun sc i hcInv hd
    exact ⟨hterm, fun sc' oC effC obsC hrc =>
      let ⟨obsA, hra⟩ := hres sc' oC effC obsC hrc
      ⟨repr sc', obsA, hra, rfl⟩⟩
  paired_obs_sim  := by
    intro sc1 sa1 sc2 sa2 i1 i2 sc1' sc2' sa1' sa2' oC1 oC2 effC1 effC2 obsC1 obsC2 obsA1 obsA2
      hr1 hr2 hcInv1 hcInv2 _ _ hd1 hd2 hps hpi hauthEq heff hrc1 hrc2 hra1 hra2 hobsEq
    subst hr1; subst hr2
    obtain ⟨obsA1', hra1'⟩ := (hrun sc1 i1 hcInv1 hd1).2 sc1' oC1 effC1 obsC1 hrc1
    obtain ⟨obsA2', hra2'⟩ := (hrun sc2 i2 hcInv2 hd2).2 sc2' oC2 effC2 obsC2 hrc2
    rw [hra1'] at hra1; rw [hra2'] at hra2
    cases hra1; cases hra2
    exact hobs sc1 sc2 i1 i2 sc1' sc2' oC1 oC2 effC1 effC2 obsC1 obsC2 obsA1 obsA2
      hcInv1 hcInv2 hd1 hd2 hps hpi hauthEq heff hrc1 hrc2 hra1' hra2' hobsEq

end PairedRunRefines

/-- Anti-vacuity companion to `PairedRunRefines`: bundles full `WellFormedContract`
    (invariant preservation, two-sided `accept iff`, totality on domain, rejection
    state/effect preservation, and reachable accepted/rejected non-vacuity) for
    `impl.contract` together with `PairedRunRefines R π mapRel impl spec`. -/
def TotalPairedRunRefines
    {Sc Sa I OC EC EffC ObsC PSC PIC POC PEffC PObsC RelC
     OA EA EffA ObsA PSA PIA POA PEffA PObsA RelA : Type}
    (R : Sc → Sa → Prop)
    (π : ObsMap OC EC EffC OA EA EffA)
    (mapRel : RelC → RelA)
    (impl : PairedRunSystem Sc I OC EC EffC ObsC PSC PIC POC PEffC PObsC RelC)
    (spec : PairedRunSystem Sa I OA EA EffA ObsA PSA PIA POA PEffA PObsA RelA) : Prop :=
  WellFormedContract impl.contract ∧ PairedRunRefines R π mapRel impl spec

namespace TotalPairedRunRefines

/-- Reflexivity of `TotalPairedRunRefines` for any well-formed system. -/
theorem refl {S I O E Eff Obs PS PI PO PEff PObs Rel : Type}
    (sys : PairedRunSystem S I O E Eff Obs PS PI PO PEff PObs Rel)
    (hwf : WellFormedContract sys.contract) :
    TotalPairedRunRefines Eq (ObsMap.id O E Eff) id sys sys :=
  ⟨hwf, PairedRunRefines.refl sys⟩

/-- Vertical composition (`comp`: `C → B → S`) of `TotalPairedRunRefines`.
    Automatically discharges `InvPreserved mid.contract` from `h2.1.1`. -/
theorem comp
    {Sc Sm Sa I OC EC EffC ObsC PSC PIC POC PEffC PObsC RelC
     OM EM EffM ObsM PSM PIM POM PEffM PObsM RelM
     OA EA EffA ObsA PSA PIA POA PEffA PObsA RelA : Type}
    {R1 : Sc → Sm → Prop} {R2 : Sm → Sa → Prop}
    {π1 : ObsMap OC EC EffC OM EM EffM} {π2 : ObsMap OM EM EffM OA EA EffA}
    {mapRel1 : RelC → RelM} {mapRel2 : RelM → RelA}
    {impl : PairedRunSystem Sc I OC EC EffC ObsC PSC PIC POC PEffC PObsC RelC}
    {mid  : PairedRunSystem Sm I OM EM EffM ObsM PSM PIM POM PEffM PObsM RelM}
    {spec : PairedRunSystem Sa I OA EA EffA ObsA PSA PIA POA PEffA PObsA RelA}
    (h1 : TotalPairedRunRefines R1 π1 mapRel1 impl mid)
    (h2 : TotalPairedRunRefines R2 π2 mapRel2 mid spec) :
    TotalPairedRunRefines (relCompInv mid.contract.inv R1 R2) (π1.comp π2) (mapRel2 ∘ mapRel1)
      impl spec :=
  ⟨h1.1, PairedRunRefines.comp h2.1.1 h1.2 h2.2⟩

/-- Representation-change constructor for `TotalPairedRunRefines`. -/
theorem change_repr
    {Sc Sa I OC EC EffC ObsC PSC PIC POC PEffC PObsC RelC
     OA EA EffA ObsA PSA PIA POA PEffA PObsA RelA : Type}
    (repr : Sc → Sa)
    (π : ObsMap OC EC EffC OA EA EffA)
    (mapRel : RelC → RelA)
    (impl : PairedRunSystem Sc I OC EC EffC ObsC PSC PIC POC PEffC PObsC RelC)
    (spec : PairedRunSystem Sa I OA EA EffA ObsA PSA PIA POA PEffA PObsA RelA)
    (hwf : WellFormedContract impl.contract)
    (hinit : ∀ sc, impl.contract.init sc → spec.contract.init (repr sc))
    (hinv  : ∀ sc, impl.contract.inv sc → spec.contract.inv (repr sc))
    (hdom  : ∀ sc i, impl.contract.inv sc → (impl.contract.dom sc i ↔ spec.contract.dom (repr sc) i))
    (hacc  : ∀ sc i, impl.contract.inv sc → spec.contract.dom (repr sc) i →
      (impl.contract.accept sc i ↔ spec.contract.accept (repr sc) i))
    (hstep : ∀ sc i sc' outC effsC, impl.contract.inv sc → spec.contract.dom (repr sc) i →
      impl.contract.step sc i sc' outC effsC →
      spec.contract.step (repr sc) i (repr sc') (π.mapOutcome outC) (π.projectEffs effsC))
    (hpubS : ∀ sc1 sc2, impl.pubState sc1 = impl.pubState sc2 ↔
      spec.pubState (repr sc1) = spec.pubState (repr sc2))
    (hpubI : ∀ i1 i2, impl.pubIn i1 = impl.pubIn i2 ↔ spec.pubIn i1 = spec.pubIn i2)
    (hpubO : ∀ o1 o2, spec.pubOut (π.mapOutcome o1) = spec.pubOut (π.mapOutcome o2) →
      impl.pubOut o1 = impl.pubOut o2)
    (hpubE : ∀ e1 e2, spec.pubEffs (π.projectEffs e1) = spec.pubEffs (π.projectEffs e2) →
      impl.pubEffs e1 = impl.pubEffs e2)
    (hauth : ∀ sc i oC, impl.pol.authorized sc i oC ↔ spec.pol.authorized (repr sc) i (π.mapOutcome oC))
    (hrel  : ∀ sc i oC, impl.pol.authorized sc i oC →
      Option.map mapRel (impl.pol.release sc i oC) = spec.pol.release (repr sc) i (π.mapOutcome oC))
    (hmapRelInj : ∀ r1 r2, mapRel r1 = mapRel r2 → r1 = r2)
    (hrun  : ∀ sc i, impl.contract.inv sc → spec.contract.dom (repr sc) i →
      ((impl.run sc i).isSome ↔ (spec.run (repr sc) i).isSome) ∧
      (∀ sc' oC effC obsC, impl.run sc i = some (sc', oC, effC, obsC) →
        ∃ obsA, spec.run (repr sc) i = some (repr sc', π.mapOutcome oC, π.projectEffs effC, obsA)))
    (hobs  : ∀ sc1 sc2 i1 i2 sc1' sc2' oC1 oC2 effC1 effC2 obsC1 obsC2 obsA1 obsA2,
      impl.contract.inv sc1 → impl.contract.inv sc2 →
      spec.contract.dom (repr sc1) i1 → spec.contract.dom (repr sc2) i2 →
      impl.pubState sc1 = impl.pubState sc2 →
      impl.pubIn i1 = impl.pubIn i2 →
      (impl.pol.authorized sc1 i1 oC1 ↔ impl.pol.authorized sc2 i2 oC2) →
      impl.pol.EffectiveEq sc1 i1 oC1 sc2 i2 oC2 →
      impl.run sc1 i1 = some (sc1', oC1, effC1, obsC1) →
      impl.run sc2 i2 = some (sc2', oC2, effC2, obsC2) →
      spec.run (repr sc1) i1 = some (repr sc1', π.mapOutcome oC1, π.projectEffs effC1, obsA1) →
      spec.run (repr sc2) i2 = some (repr sc2', π.mapOutcome oC2, π.projectEffs effC2, obsA2) →
      spec.pubObs obsA1 = spec.pubObs obsA2 →
      impl.pubObs obsC1 = impl.pubObs obsC2) :
    TotalPairedRunRefines (fun sc sa => repr sc = sa) π mapRel impl spec :=
  ⟨hwf, PairedRunRefines.change_repr repr π mapRel impl spec
    hinit hinv hdom hacc hstep hpubS hpubI hpubO hpubE hauth hrel hmapRelInj hrun hobs⟩

/-- `TotalPairedRunRefines` preserves `PairedRunNI`. -/
theorem preserves_ni
    {Sc Sa I OC EC EffC ObsC PSC PIC POC PEffC PObsC RelC
     OA EA EffA ObsA PSA PIA POA PEffA PObsA RelA : Type}
    {R : Sc → Sa → Prop} {π : ObsMap OC EC EffC OA EA EffA} {mapRel : RelC → RelA}
    {impl : PairedRunSystem Sc I OC EC EffC ObsC PSC PIC POC PEffC PObsC RelC}
    {spec : PairedRunSystem Sa I OA EA EffA ObsA PSA PIA POA PEffA PObsA RelA}
    (h : TotalPairedRunRefines R π mapRel impl spec)
    (hni : PairedRunNI spec) :
    PairedRunNI impl :=
  h.2.preserves_ni hni

end TotalPairedRunRefines

/-! ### Direct Paired-Run Refutation Principles & Separation from Functional Simulation -/

/-- Any discrepancy in `pubObs` (timing, variable length, selection, or recovery)
    between two publicly equivalent runs with identical permitted release refutes `PairedRunNI`. -/
theorem PairedRunNI.refute_obs_leak
    {S I O E Eff Obs PS PI PO PEff PObs Rel : Type}
    {sys : PairedRunSystem S I O E Eff Obs PS PI PO PEff PObs Rel}
    {s1 s2 s1' s2' : S} {i1 i2 : I} {o1 o2 : Outcome O E} {e1 e2 : List Eff} {obs1 obs2 : Obs}
    (hi1 : sys.contract.inv s1) (hi2 : sys.contract.inv s2)
    (hd1 : sys.contract.dom s1 i1) (hd2 : sys.contract.dom s2 i2)
    (hps : sys.pubState s1 = sys.pubState s2) (hpi : sys.pubIn i1 = sys.pubIn i2)
    (hr1 : sys.run s1 i1 = some (s1', o1, e1, obs1))
    (hr2 : sys.run s2 i2 = some (s2', o2, e2, obs2))
    (hrel : sys.pol.EffectiveEq s1 i1 o1 s2 i2 o2)
    (hne : sys.pubObs obs1 ≠ sys.pubObs obs2) :
    ¬ PairedRunNI sys := by
  intro hni
  have ⟨_, _, hconseq⟩ := (hni s1 s2 i1 i2 hi1 hi2 hd1 hd2 hps hpi).2 s1' o1 e1 obs1 s2' o2 e2 obs2 hr1 hr2
  exact hne (hconseq hrel).2.2.2

/-- A timing/branch-cost channel leak (even with identical public winner/output) refutes `PairedRunNI`. -/
theorem PairedRunNI.refute_timing_leak
    {S I O E Eff Pub Tim Len Sel Rec PS PI PO PEff Rel : Type}
    {sys : PairedRunSystem S I O E Eff (ObsChannels Pub Tim Len Sel Rec) PS PI PO PEff
      (ObsChannels Pub Tim Len Sel Rec) Rel}
    (hobsId : sys.pubObs = id)
    {s1 s2 s1' s2' : S} {i1 i2 : I} {o1 o2 : Outcome O E} {e1 e2 : List Eff}
    {obs1 obs2 : ObsChannels Pub Tim Len Sel Rec}
    (hi1 : sys.contract.inv s1) (hi2 : sys.contract.inv s2)
    (hd1 : sys.contract.dom s1 i1) (hd2 : sys.contract.dom s2 i2)
    (hps : sys.pubState s1 = sys.pubState s2) (hpi : sys.pubIn i1 = sys.pubIn i2)
    (hr1 : sys.run s1 i1 = some (s1', o1, e1, obs1))
    (hr2 : sys.run s2 i2 = some (s2', o2, e2, obs2))
    (hrel : sys.pol.EffectiveEq s1 i1 o1 s2 i2 o2)
    (hne : obs1.timing ≠ obs2.timing) :
    ¬ PairedRunNI sys := by
  apply PairedRunNI.refute_obs_leak hi1 hi2 hd1 hd2 hps hpi hr1 hr2 hrel
  rw [hobsId]
  intro heq
  exact hne (congrArg ObsChannels.timing heq)

/-- A variable-length / framing size leak refutes `PairedRunNI`. -/
theorem PairedRunNI.refute_varLen_leak
    {S I O E Eff Pub Tim Len Sel Rec PS PI PO PEff Rel : Type}
    {sys : PairedRunSystem S I O E Eff (ObsChannels Pub Tim Len Sel Rec) PS PI PO PEff
      (ObsChannels Pub Tim Len Sel Rec) Rel}
    (hobsId : sys.pubObs = id)
    {s1 s2 s1' s2' : S} {i1 i2 : I} {o1 o2 : Outcome O E} {e1 e2 : List Eff}
    {obs1 obs2 : ObsChannels Pub Tim Len Sel Rec}
    (hi1 : sys.contract.inv s1) (hi2 : sys.contract.inv s2)
    (hd1 : sys.contract.dom s1 i1) (hd2 : sys.contract.dom s2 i2)
    (hps : sys.pubState s1 = sys.pubState s2) (hpi : sys.pubIn i1 = sys.pubIn i2)
    (hr1 : sys.run s1 i1 = some (s1', o1, e1, obs1))
    (hr2 : sys.run s2 i2 = some (s2', o2, e2, obs2))
    (hrel : sys.pol.EffectiveEq s1 i1 o1 s2 i2 o2)
    (hne : obs1.varLen ≠ obs2.varLen) :
    ¬ PairedRunNI sys := by
  apply PairedRunNI.refute_obs_leak hi1 hi2 hd1 hd2 hps hpi hr1 hr2 hrel
  rw [hobsId]
  intro heq
  exact hne (congrArg ObsChannels.varLen heq)

/-- A branch/mode/switch selection channel leak refutes `PairedRunNI`. -/
theorem PairedRunNI.refute_selection_leak
    {S I O E Eff Pub Tim Len Sel Rec PS PI PO PEff Rel : Type}
    {sys : PairedRunSystem S I O E Eff (ObsChannels Pub Tim Len Sel Rec) PS PI PO PEff
      (ObsChannels Pub Tim Len Sel Rec) Rel}
    (hobsId : sys.pubObs = id)
    {s1 s2 s1' s2' : S} {i1 i2 : I} {o1 o2 : Outcome O E} {e1 e2 : List Eff}
    {obs1 obs2 : ObsChannels Pub Tim Len Sel Rec}
    (hi1 : sys.contract.inv s1) (hi2 : sys.contract.inv s2)
    (hd1 : sys.contract.dom s1 i1) (hd2 : sys.contract.dom s2 i2)
    (hps : sys.pubState s1 = sys.pubState s2) (hpi : sys.pubIn i1 = sys.pubIn i2)
    (hr1 : sys.run s1 i1 = some (s1', o1, e1, obs1))
    (hr2 : sys.run s2 i2 = some (s2', o2, e2, obs2))
    (hrel : sys.pol.EffectiveEq s1 i1 o1 s2 i2 o2)
    (hne : obs1.selection ≠ obs2.selection) :
    ¬ PairedRunNI sys := by
  apply PairedRunNI.refute_obs_leak hi1 hi2 hd1 hd2 hps hpi hr1 hr2 hrel
  rw [hobsId]
  intro heq
  exact hne (congrArg ObsChannels.selection heq)

/-- A crash-cut / recovery channel leak refutes `PairedRunNI`. -/
theorem PairedRunNI.refute_recovery_leak
    {S I O E Eff Pub Tim Len Sel Rec PS PI PO PEff Rel : Type}
    {sys : PairedRunSystem S I O E Eff (ObsChannels Pub Tim Len Sel Rec) PS PI PO PEff
      (ObsChannels Pub Tim Len Sel Rec) Rel}
    (hobsId : sys.pubObs = id)
    {s1 s2 s1' s2' : S} {i1 i2 : I} {o1 o2 : Outcome O E} {e1 e2 : List Eff}
    {obs1 obs2 : ObsChannels Pub Tim Len Sel Rec}
    (hi1 : sys.contract.inv s1) (hi2 : sys.contract.inv s2)
    (hd1 : sys.contract.dom s1 i1) (hd2 : sys.contract.dom s2 i2)
    (hps : sys.pubState s1 = sys.pubState s2) (hpi : sys.pubIn i1 = sys.pubIn i2)
    (hr1 : sys.run s1 i1 = some (s1', o1, e1, obs1))
    (hr2 : sys.run s2 i2 = some (s2', o2, e2, obs2))
    (hrel : sys.pol.EffectiveEq s1 i1 o1 s2 i2 o2)
    (hne : obs1.recovery ≠ obs2.recovery) :
    ¬ PairedRunNI sys := by
  apply PairedRunNI.refute_obs_leak hi1 hi2 hd1 hd2 hps hpi hr1 hr2 hrel
  rw [hobsId]
  intro heq
  exact hne (congrArg ObsChannels.recovery heq)

/-- An early / unauthorized release (differing public output or channel observation while
    `sys.pol.authorized` is false on both runs) refutes `PairedRunNI`. -/
theorem PairedRunNI.refute_early_release
    {S I O E Eff Obs PS PI PO PEff PObs Rel : Type}
    {sys : PairedRunSystem S I O E Eff Obs PS PI PO PEff PObs Rel}
    {s1 s2 s1' s2' : S} {i1 i2 : I} {o1 o2 : Outcome O E} {e1 e2 : List Eff} {obs1 obs2 : Obs}
    (hi1 : sys.contract.inv s1) (hi2 : sys.contract.inv s2)
    (hd1 : sys.contract.dom s1 i1) (hd2 : sys.contract.dom s2 i2)
    (hps : sys.pubState s1 = sys.pubState s2) (hpi : sys.pubIn i1 = sys.pubIn i2)
    (hr1 : sys.run s1 i1 = some (s1', o1, e1, obs1))
    (hr2 : sys.run s2 i2 = some (s2', o2, e2, obs2))
    (hun1 : ¬ sys.pol.authorized s1 i1 o1) (hun2 : ¬ sys.pol.authorized s2 i2 o2)
    (hne : sys.pubOut o1 ≠ sys.pubOut o2 ∨ sys.pubObs obs1 ≠ sys.pubObs obs2) :
    ¬ PairedRunNI sys := by
  intro hni
  have ⟨_, _, hconseq⟩ := (hni s1 s2 i1 i2 hi1 hi2 hd1 hd2 hps hpi).2 s1' o1 e1 obs1 s2' o2 e2 obs2 hr1 hr2
  have ⟨_, ho, _, hobs⟩ := hconseq (ReleasePolicy.effectiveEq_of_unauth sys.pol hun1 hun2)
  rcases hne with hneO | hneObs
  · exact hneO ho
  · exact hneObs hobs

/-- A termination/trap leak refutes `PairedRunNI`. -/
theorem PairedRunNI.refute_termination_leak
    {S I O E Eff Obs PS PI PO PEff PObs Rel : Type}
    {sys : PairedRunSystem S I O E Eff Obs PS PI PO PEff PObs Rel}
    {s1 s2 : S} {i1 i2 : I} {res1 : S × Outcome O E × List Eff × Obs}
    (hi1 : sys.contract.inv s1) (hi2 : sys.contract.inv s2)
    (hd1 : sys.contract.dom s1 i1) (hd2 : sys.contract.dom s2 i2)
    (hps : sys.pubState s1 = sys.pubState s2) (hpi : sys.pubIn i1 = sys.pubIn i2)
    (hr1 : sys.run s1 i1 = some res1) (hr2 : sys.run s2 i2 = none) :
    ¬ PairedRunNI sys := by
  intro hni
  have hterm := (hni s1 s2 i1 i2 hi1 hi2 hd1 hd2 hps hpi).1
  rw [hr1, hr2] at hterm
  have hc : false = true := hterm.mp rfl
  cases hc

/-- Fundamental theorem separating secrecy from functional simulation:
    functional `RefinementJudgment {}` (even identity refinement onto a secret-free
    abstract specification) does NOT imply `PairedRunNI` when timing/branch-cost
    observations depend on secrets! -/
theorem functional_refinement_not_pairedRunNI :
    let c : TransitionContract Bool Unit Unit Unit Empty :=
      { init   := fun _ => True
        dom    := fun _ _ => True
        accept := fun _ _ => True
        step   := fun s _ s' out effs => s' = s ∧ out = .ok () ∧ effs = []
        inv    := fun _ => True }
    let leakySys : PairedRunSystem Bool Unit Unit Unit Empty
        (ObsChannels Unit Nat Nat Bool Unit) Unit Unit Unit Unit
        (ObsChannels Unit Nat Nat Bool Unit) Unit :=
      { contract  := c
        run       := fun s _ =>
          some (s, .ok (), [],
            { pubOut := (), timing := if s then 2 else 1, varLen := 8, selection := s, recovery := () })
        run_sound := fun _ _ _ _ _ _ _ _ h => by
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl, _⟩ := h
          exact ⟨rfl, rfl, rfl⟩
        pubState  := fun _ => ()
        pubIn     := fun _ => ()
        pubOut    := fun _ => ()
        pubEffs   := fun _ => ()
        pubObs    := id
        pol       := ReleasePolicy.noRelease Bool Unit Unit Unit Unit }
    RefinementJudgment {} Eq (ObsMap.id Unit Unit Empty) (EnvAssumption.trivial () ())
      (LayerSystem.ofContract leakySys.contract) (LayerSystem.ofContract c)
      (CostBridge.id CostAlgebra.unitTrivial) ∧
    ¬ PairedRunNI leakySys := by
  intro c leakySys
  refine ⟨RefinementJudgment.refl_functional () () c, ?_⟩
  exact PairedRunNI.refute_timing_leak (sys := leakySys) (s1 := true) (s2 := false)
    (i1 := ()) (i2 := ()) rfl
    trivial trivial trivial trivial rfl rfl rfl rfl
    (ReleasePolicy.effectiveEq_of_unauth leakySys.pol (fun h => h) (fun h => h))
    (by decide)

/-! ============================================================================
    2. Exact Float-Free Finite Probability Distributions (`FiniteDist`)
    ============================================================================ -/

/-- Exact sum of natural weights in a weighted outcome list. -/
def weightSumNat {α : Type} : List (α × Nat) → Nat
  | []             => 0
  | (_, w) :: rest => w + weightSumNat rest

/-- Exact weighted sum `∑_{(a, w) ∈ entries} w * g a` (zero floats). -/
def weightedSumNat {α : Type} (g : α → Nat) : List (α × Nat) → Nat
  | []             => 0
  | (a, w) :: rest => w * g a + weightedSumNat g rest

private theorem weightSumNat_append {α : Type} (xs ys : List (α × Nat)) :
    weightSumNat (xs ++ ys) = weightSumNat xs + weightSumNat ys := by
  induction xs with
  | nil => simp [weightSumNat]
  | cons p rest ih =>
    rcases p with ⟨a, w⟩
    simp [weightSumNat, ih, Nat.add_assoc]

private theorem weightSumNat_map_fst {α β : Type} (f : α → β) (xs : List (α × Nat)) :
    weightSumNat (xs.map (fun p => (f p.1, p.2))) = weightSumNat xs := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨a, w⟩
    simp [weightSumNat, ih]

private theorem weightSumNat_scale {α : Type} (xs : List (α × Nat)) (c : Nat) :
    weightSumNat (xs.map (fun p => (p.1, p.2 * c))) = weightSumNat xs * c := by
  induction xs with
  | nil => simp [weightSumNat]
  | cons p rest ih =>
    rcases p with ⟨a, w⟩
    simp [weightSumNat, ih, Nat.add_mul]

private theorem weightSumNat_filter_le {α : Type} (ev : α → Bool) (xs : List (α × Nat)) :
    weightSumNat (xs.filter (fun p => ev p.1)) ≤ weightSumNat xs := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons p rest ih =>
    rcases p with ⟨a, w⟩
    simp only [List.filter_cons, weightSumNat]
    cases ev a <;> simp [weightSumNat] <;> omega

private theorem weightSumNat_filter_map {α β : Type} (f : α → β) (ev : β → Bool)
    (xs : List (α × Nat)) :
    weightSumNat ((xs.map (fun p => (f p.1, p.2))).filter (fun p => ev p.1)) =
      weightSumNat (xs.filter (fun p => ev (f p.1))) := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨a, w⟩
    simp only [List.map_cons, List.filter_cons]
    cases ev (f a) <;> simp [weightSumNat, ih]

private theorem weightSumNat_filter_scale {α : Type} (ev : α → Bool)
    (xs : List (α × Nat)) (c : Nat) :
    weightSumNat ((xs.map (fun p => (p.1, p.2 * c))).filter (fun p => ev p.1)) =
      weightSumNat (xs.filter (fun p => ev p.1)) * c := by
  induction xs with
  | nil => simp [weightSumNat]
  | cons p rest ih =>
    rcases p with ⟨a, w⟩
    simp only [List.map_cons, List.filter_cons]
    cases ev a <;> simp [weightSumNat, ih, Nat.add_mul]

private theorem weightSumNat_filter_pos {α : Type} (xs : List (α × Nat)) :
    weightSumNat (xs.filter (fun p => decide (0 < p.2))) = weightSumNat xs := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨a, w⟩
    simp only [List.filter_cons, weightSumNat]
    by_cases hw : 0 < w
    · simp [hw, weightSumNat, ih]
    · have hw0 : w = 0 := by omega
      subst hw0
      simp [ih]

private theorem weightSumNat_filter_eq_of_pos_agree {α : Type} (ev1 ev2 : α → Bool)
    (xs : List (α × Nat)) (h : ∀ p ∈ xs, 0 < p.2 → ev1 p.1 = ev2 p.1) :
    weightSumNat (xs.filter (fun p => ev1 p.1)) = weightSumNat (xs.filter (fun p => ev2 p.1)) := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨a, w⟩
    have hrest := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    simp only [List.filter_cons]
    by_cases hw : 0 < w
    · have heq := h (a, w) (List.mem_cons_self ..) hw
      rw [heq]
      cases ev2 a <;> simp [weightSumNat, hrest]
    · have hw0 : w = 0 := by omega
      subst hw0
      cases ev1 a <;> cases ev2 a <;> simp [weightSumNat, hrest]

private theorem weightedSumNat_split_eq {α : Type} [DecidableEq α]
    (g : α → Nat) (x : α) (xs : List (α × Nat)) :
    weightedSumNat g xs =
      weightSumNat (xs.filter (fun p => decide (p.1 = x))) * g x +
      weightedSumNat g (xs.filter (fun p => !decide (p.1 = x))) := by
  induction xs with
  | nil => simp [weightedSumNat, weightSumNat]
  | cons p rest ih =>
    rcases p with ⟨a, w⟩
    simp only [weightedSumNat, List.filter_cons]
    by_cases hax : a = x
    · subst hax
      simp only [decide_true, ↓reduceIte, Bool.not_true, Bool.false_eq_true, weightSumNat,
        Nat.add_mul, Nat.add_assoc]
      rw [ih]
    · simp only [decide_eq_false hax, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
        weightedSumNat]
      rw [ih]
      omega

private theorem weightedSumNat_map_fst {α β : Type} (f : α → β) (g : β → Nat)
    (xs : List (α × Nat)) :
    weightedSumNat g (xs.map (fun p => (f p.1, p.2))) = weightedSumNat (fun a => g (f a)) xs := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨a, w⟩
    simp [weightedSumNat, ih]

private theorem weightedSumNat_congr {α : Type} {g1 g2 : α → Nat} (xs : List (α × Nat))
    (h : ∀ p ∈ xs, g1 p.1 = g2 p.1) :
    weightedSumNat g1 xs = weightedSumNat g2 xs := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨a, w⟩
    simp only [weightedSumNat, h (a, w) (List.mem_cons_self ..),
      ih (fun q hq => h q (List.mem_cons_of_mem _ hq))]

/-- Exact float-free finite probability distribution over `α` encoded as unnormalized
    natural weights `entries : List (α × Nat)` with strictly positive total weight.
    The exact probability of `ev : α → Bool` is `d.eventWeight ev / d.totalWeight`. -/
structure FiniteDist (α : Type) where
  entries  : List (α × Nat)
  totalPos : 0 < weightSumNat entries
  deriving Repr

namespace FiniteDist

/-- Total strictly positive natural denominator of `d`. -/
def totalWeight {α : Type} (d : FiniteDist α) : Nat :=
  weightSumNat d.entries

/-- Unnormalized natural weight assigned by `d` to boolean event `ev`. -/
def eventWeight {α : Type} (d : FiniteDist α) (ev : α → Bool) : Nat :=
  weightSumNat (d.entries.filter (fun p => ev p.1))

/-- Pointwise natural weight assigned to outcome `a : α`. -/
def massAt {α : Type} [DecidableEq α] (d : FiniteDist α) (a : α) : Nat :=
  d.eventWeight (fun x => decide (x = a))

/-- Support membership predicate (`0 < massAt d a`). -/
def inSupport {α : Type} [DecidableEq α] (d : FiniteDist α) (a : α) : Prop :=
  0 < d.massAt a

/-- Point-mass (Dirac) distribution assigning total weight `1` to `a`. -/
def pure {α : Type} (a : α) : FiniteDist α where
  entries  := [(a, 1)]
  totalPos := Nat.zero_lt_one

/-- Exact uniform finite distribution over any nonempty list `xs`. -/
def uniform {α : Type} (xs : List α) (hne : xs ≠ []) : FiniteDist α where
  entries  := xs.map (fun x => (x, 1))
  totalPos := by
    cases xs with
    | nil => exact absurd rfl hne
    | cons x rest =>
      simp only [List.map_cons, weightSumNat]
      omega

/-- Exact pushforward distribution of `d` along deterministic map `f : α → β`. -/
def pushforward {α β : Type} (f : α → β) (d : FiniteDist α) : FiniteDist β where
  entries  := d.entries.map (fun p => (f p.1, p.2))
  totalPos := by rw [weightSumNat_map_fst]; exact d.totalPos

/-- Drop zero-weight entries from `d` without altering any event probability. -/
def filterPos {α : Type} (d : FiniteDist α) : FiniteDist α where
  entries  := d.entries.filter (fun p => decide (0 < p.2))
  totalPos := by rw [weightSumNat_filter_pos]; exact d.totalPos

/-- Exact conditional distribution `d | ev` given a positive-mass event `ev`. -/
def condDist {α : Type} (d : FiniteDist α) (ev : α → Bool)
    (hpos : 0 < d.eventWeight ev) : FiniteDist α where
  entries  := d.entries.filter (fun p => ev p.1)
  totalPos := hpos

/-- Independent product distribution `d1 ⊗ d2` over `α × β`. -/
def prod {α β : Type} (d1 : FiniteDist α) (d2 : FiniteDist β) : FiniteDist (α × β) where
  entries  := d1.entries.flatMap (fun p1 => d2.entries.map (fun p2 => ((p1.1, p2.1), p1.2 * p2.2)))
  totalPos := by
    have hsum : ∀ (xs : List (α × Nat)),
        weightSumNat (xs.flatMap (fun p1 => d2.entries.map (fun p2 => ((p1.1, p2.1), p1.2 * p2.2)))) =
        weightSumNat xs * d2.totalWeight := by
      intro xs
      induction xs with
      | nil => simp [weightSumNat]
      | cons p1 rest ih =>
        rcases p1 with ⟨a, w⟩
        simp only [List.flatMap_cons, weightSumNat_append, ih, weightSumNat, Nat.add_mul]
        congr 1
        have hmap : d2.entries.map (fun p2 => ((a, p2.1), w * p2.2)) =
            (d2.entries.map (fun p2 => ((a, p2.1), p2.2))).map (fun q => (q.1, q.2 * w)) := by
          simp [List.map_map, Function.comp_def, Nat.mul_comm]
        rw [hmap, weightSumNat_scale, weightSumNat_map_fst, Nat.mul_comm]
        rfl
    rw [hsum]
    exact Nat.mul_pos d1.totalPos d2.totalPos

theorem eventWeight_le_totalWeight {α : Type} (d : FiniteDist α) (ev : α → Bool) :
    d.eventWeight ev ≤ d.totalWeight :=
  weightSumNat_filter_le ev d.entries

theorem eventWeight_true {α : Type} (d : FiniteDist α) :
    d.eventWeight (fun _ => true) = d.totalWeight := by
  unfold eventWeight totalWeight
  have h : d.entries.filter (fun _ => true) = d.entries :=
    List.filter_eq_self.mpr (fun _ _ => rfl)
  rw [h]

theorem eventWeight_false {α : Type} (d : FiniteDist α) :
    d.eventWeight (fun _ => false) = 0 := by
  unfold eventWeight
  have h : d.entries.filter (fun _ => false) = [] :=
    List.filter_eq_nil_iff.mpr (fun _ _ => by decide)
  rw [h]
  rfl

theorem totalWeight_pushforward {α β : Type} (f : α → β) (d : FiniteDist α) :
    (d.pushforward f).totalWeight = d.totalWeight :=
  weightSumNat_map_fst f d.entries

theorem eventWeight_pushforward {α β : Type} (f : α → β) (d : FiniteDist α) (ev : β → Bool) :
    (d.pushforward f).eventWeight ev = d.eventWeight (fun x => ev (f x)) :=
  weightSumNat_filter_map f ev d.entries

theorem totalWeight_condDist {α : Type} (d : FiniteDist α) (ev : α → Bool)
    (hpos : 0 < d.eventWeight ev) :
    (d.condDist ev hpos).totalWeight = d.eventWeight ev := rfl

theorem eventWeight_condDist {α : Type} (d : FiniteDist α) (ev q : α → Bool)
    (hpos : 0 < d.eventWeight ev) :
    (d.condDist ev hpos).eventWeight q = d.eventWeight (fun x => ev x && q x) := by
  unfold condDist eventWeight
  simp only [List.filter_filter]
  congr 1
  apply List.filter_congr
  intro p _
  exact Bool.and_comm (q p.1) (ev p.1)

theorem totalWeight_prod {α β : Type} (d1 : FiniteDist α) (d2 : FiniteDist β) :
    (d1.prod d2).totalWeight = d1.totalWeight * d2.totalWeight := by
  unfold prod totalWeight
  dsimp only
  suffices ∀ (xs : List (α × Nat)),
      weightSumNat (xs.flatMap (fun p1 => d2.entries.map (fun p2 => ((p1.1, p2.1), p1.2 * p2.2)))) =
      weightSumNat xs * weightSumNat d2.entries from this d1.entries
  intro xs
  induction xs with
  | nil => simp [weightSumNat]
  | cons p1 rest ih =>
    rcases p1 with ⟨a, w⟩
    simp only [List.flatMap_cons, weightSumNat_append, ih, weightSumNat, Nat.add_mul]
    congr 1
    have hmap : d2.entries.map (fun p2 => ((a, p2.1), w * p2.2)) =
        (d2.entries.map (fun p2 => ((a, p2.1), p2.2))).map (fun q => (q.1, q.2 * w)) := by
      simp [List.map_map, Function.comp_def, Nat.mul_comm]
    rw [hmap, weightSumNat_scale, weightSumNat_map_fst, Nat.mul_comm]

/-- Exact independence factorization of `FiniteDist.prod`:
    `eventWeight (d1.prod d2) (ev1 × ev2) = d1.eventWeight ev1 * d2.eventWeight ev2`. -/
theorem eventWeight_prod_rect {α β : Type} (d1 : FiniteDist α) (d2 : FiniteDist β)
    (ev1 : α → Bool) (ev2 : β → Bool) :
    (d1.prod d2).eventWeight (fun p => ev1 p.1 && ev2 p.2) =
      d1.eventWeight ev1 * d2.eventWeight ev2 := by
  unfold prod eventWeight
  dsimp only
  suffices ∀ (xs : List (α × Nat)),
      weightSumNat ((xs.flatMap (fun p1 => d2.entries.map (fun p2 => ((p1.1, p2.1), p1.2 * p2.2)))).filter
        (fun p => ev1 p.1.1 && ev2 p.1.2)) =
      weightSumNat (xs.filter (fun p => ev1 p.1)) * weightSumNat (d2.entries.filter (fun p => ev2 p.1))
    from this d1.entries
  intro xs
  induction xs with
  | nil => simp [weightSumNat]
  | cons p1 rest ih =>
    rcases p1 with ⟨a, w⟩
    simp only [List.flatMap_cons, List.filter_append, weightSumNat_append, ih, List.filter_cons]
    cases h1 : ev1 a with
    | false =>
      have hnil : (d2.entries.map (fun p2 => ((a, p2.1), w * p2.2))).filter
          (fun p => ev1 p.1.1 && ev2 p.1.2) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro r hr
        obtain ⟨q, _, rfl⟩ := List.mem_map.mp hr
        simp [h1]
      rw [hnil]
      simp [weightSumNat]
    | true =>
      have hfilt : (d2.entries.map (fun p2 => ((a, p2.1), w * p2.2))).filter
          (fun p => ev1 p.1.1 && ev2 p.1.2) =
          (d2.entries.map (fun p2 => ((a, p2.1), w * p2.2))).filter (fun p => ev2 p.1.2) := by
        apply List.filter_congr
        intro r hr
        obtain ⟨q, _, rfl⟩ := List.mem_map.mp hr
        simp [h1]
      rw [hfilt]
      simp only [↓reduceIte, weightSumNat, Nat.add_mul]
      congr 1
      have hmap : d2.entries.map (fun p2 => ((a, p2.1), w * p2.2)) =
          (d2.entries.map (fun p2 => ((a, p2.1), p2.2))).map (fun q => (q.1, q.2 * w)) := by
        simp [List.map_map, Function.comp_def, Nat.mul_comm]
      rw [hmap, weightSumNat_filter_scale (fun p : α × β => ev2 p.2),
          weightSumNat_filter_map (fun b => (a, b)) (fun p : α × β => ev2 p.2),
          Nat.mul_comm]

/-! ### Exact Dependent Sequential Joint Distribution (`bindJoint`) -/

/-- Exact product of continuation denominators across a first-stage weighted list. -/
def denomProd {α β : Type} (k : α → FiniteDist β) : List (α × Nat) → Nat
  | []             => 1
  | (a, _) :: rest => (k a).totalWeight * denomProd k rest

/-- Exact scaled entries of sequential dependent composition `(a ~ d1, b ~ k a)`. -/
def bindJointEntries {α β : Type} (k : α → FiniteDist β) : List (α × Nat) → List ((α × β) × Nat)
  | []             => []
  | (a, w) :: rest =>
    let dRest := denomProd k rest
    let headEntries := (k a).entries.map (fun q => ((a, q.1), w * q.2 * dRest))
    let tailEntries := (bindJointEntries k rest).map (fun r => (r.1, r.2 * (k a).totalWeight))
    headEntries ++ tailEntries

private theorem denomProd_pos {α β : Type} (k : α → FiniteDist β) (xs : List (α × Nat)) :
    0 < denomProd k xs := by
  induction xs with
  | nil => exact Nat.zero_lt_one
  | cons p rest ih =>
    rcases p with ⟨a, _⟩
    exact Nat.mul_pos (k a).totalPos ih

private theorem dvd_denomProd_of_mem {α β : Type} (k : α → FiniteDist β)
    {xs : List (α × Nat)} {a : α} {w : Nat} (hmem : (a, w) ∈ xs) :
    (k a).totalWeight ∣ denomProd k xs := by
  induction xs with
  | nil => cases hmem
  | cons p rest ih =>
    rcases p with ⟨a', w'⟩
    cases hmem with
    | head _ => exact Nat.dvd_mul_right _ _
    | tail _ htail => exact Nat.dvd_trans (ih htail) (Nat.dvd_mul_left _ _)

private theorem weightSumNat_bindJointEntries {α β : Type} (k : α → FiniteDist β)
    (xs : List (α × Nat)) :
    weightSumNat (bindJointEntries k xs) = weightSumNat xs * denomProd k xs := by
  induction xs with
  | nil => simp [bindJointEntries, weightSumNat]
  | cons p rest ih =>
    rcases p with ⟨a, w⟩
    simp only [bindJointEntries, weightSumNat_append, weightSumNat_scale, ih, weightSumNat,
      denomProd, Nat.add_mul]
    have hhead : weightSumNat ((k a).entries.map (fun q => ((a, q.1), w * q.2 * denomProd k rest))) =
        w * ((k a).totalWeight * denomProd k rest) := by
      have hmap : (k a).entries.map (fun q => ((a, q.1), w * q.2 * denomProd k rest)) =
          ((k a).entries.map (fun q => ((a, q.1), q.2))).map (fun r => (r.1, r.2 * (w * denomProd k rest))) := by
        simp only [List.map_map, Function.comp_def]
        apply List.map_congr_left
        intro q _
        congr 1
        ac_rfl
      rw [hmap, weightSumNat_scale, weightSumNat_map_fst]
      show (k a).totalWeight * (w * denomProd k rest) = _
      ac_rfl
    rw [hhead]
    congr 1
    ac_rfl

/-- Exact sequential dependent joint distribution `bindJoint d1 k` for arbitrary
    first-stage `d1 : FiniteDist α` and continuation kernel `k : α → FiniteDist β`
    (even when `(k a).totalWeight` varies with `a`!). -/
def bindJoint {α β : Type} (d1 : FiniteDist α) (k : α → FiniteDist β) : FiniteDist (α × β) where
  entries  := bindJointEntries k d1.entries
  totalPos := by
    rw [weightSumNat_bindJointEntries]
    exact Nat.mul_pos d1.totalPos (denomProd_pos k d1.entries)

theorem totalWeight_bindJoint {α β : Type} (d1 : FiniteDist α) (k : α → FiniteDist β) :
    (bindJoint d1 k).totalWeight = d1.totalWeight * denomProd k d1.entries :=
  weightSumNat_bindJointEntries k d1.entries

private theorem eventWeight_bindJointEntries_mul_common {α β : Type}
    (k : α → FiniteDist β) (ev : α × β → Bool) (xs : List (α × Nat)) (M : Nat)
    (hdvd : ∀ p ∈ xs, (k p.1).totalWeight ∣ M) :
    weightSumNat ((bindJointEntries k xs).filter (fun p => ev p.1)) * M =
      weightedSumNat (fun a => (k a).eventWeight (fun b => ev (a, b)) * (M / (k a).totalWeight)) xs *
        denomProd k xs := by
  induction xs with
  | nil => simp [bindJointEntries, weightSumNat, weightedSumNat]
  | cons p rest ih =>
    rcases p with ⟨a, w⟩
    have hdvdA : (k a).totalWeight ∣ M := hdvd (a, w) (List.mem_cons_self ..)
    have hdvdRest : ∀ q ∈ rest, (k q.1).totalWeight ∣ M :=
      fun q hq => hdvd q (List.mem_cons_of_mem _ hq)
    have ihRest := ih hdvdRest
    simp only [bindJointEntries, List.filter_append, weightSumNat_append,
      weightSumNat_filter_scale, Nat.add_mul, weightedSumNat, denomProd]
    have hhead : weightSumNat (((k a).entries.map (fun q => ((a, q.1), w * q.2 * denomProd k rest))).filter
        (fun p => ev p.1)) =
        w * (k a).eventWeight (fun b => ev (a, b)) * denomProd k rest := by
      have hmap : (k a).entries.map (fun q => ((a, q.1), w * q.2 * denomProd k rest)) =
          ((k a).entries.map (fun q => ((a, q.1), q.2))).map (fun r => (r.1, r.2 * (w * denomProd k rest))) := by
        simp only [List.map_map, Function.comp_def]
        apply List.map_congr_left
        intro q _
        congr 1
        ac_rfl
      rw [hmap, weightSumNat_filter_scale, weightSumNat_filter_map (fun b => (a, b)) ev]
      show (k a).eventWeight (fun b => ev (a, b)) * (w * denomProd k rest) = _
      ac_rfl
    have hcancel : (k a).totalWeight * (M / (k a).totalWeight) = M := Nat.mul_div_cancel' hdvdA
    have hL1 : weightSumNat (((k a).entries.map (fun q => ((a, q.1), w * q.2 * denomProd k rest))).filter
        (fun p => ev p.1)) * M =
        w * ((k a).eventWeight (fun b => ev (a, b)) * (M / (k a).totalWeight)) *
          ((k a).totalWeight * denomProd k rest) := by
      rw [hhead]
      calc
        w * (k a).eventWeight (fun b => ev (a, b)) * denomProd k rest * M
          = w * (k a).eventWeight (fun b => ev (a, b)) * denomProd k rest *
              ((k a).totalWeight * (M / (k a).totalWeight)) := by rw [hcancel]
        _ = w * ((k a).eventWeight (fun b => ev (a, b)) * (M / (k a).totalWeight)) *
              ((k a).totalWeight * denomProd k rest) := by ac_rfl
    have hL2 : weightSumNat ((bindJointEntries k rest).filter (fun p => ev p.1)) *
          (k a).totalWeight * M =
        weightedSumNat (fun a' => (k a').eventWeight (fun b => ev (a', b)) * (M / (k a').totalWeight)) rest *
          ((k a).totalWeight * denomProd k rest) := by
      calc
        weightSumNat ((bindJointEntries k rest).filter (fun p => ev p.1)) * (k a).totalWeight * M
          = (weightSumNat ((bindJointEntries k rest).filter (fun p => ev p.1)) * M) * (k a).totalWeight := by ac_rfl
        _ = (weightedSumNat (fun a' => (k a').eventWeight (fun b => ev (a', b)) * (M / (k a').totalWeight)) rest *
              denomProd k rest) * (k a).totalWeight := by rw [ihRest]
        _ = weightedSumNat (fun a' => (k a').eventWeight (fun b => ev (a', b)) * (M / (k a').totalWeight)) rest *
              ((k a).totalWeight * denomProd k rest) := by ac_rfl
    rw [hL1, hL2]

private theorem eventWeight_bindJointEntries_fst {α β : Type}
    (k : α → FiniteDist β) (ev1 : α → Bool) (xs : List (α × Nat)) :
    weightSumNat ((bindJointEntries k xs).filter (fun p => ev1 p.1.1)) =
      weightSumNat (xs.filter (fun p => ev1 p.1)) * denomProd k xs := by
  induction xs with
  | nil => simp [bindJointEntries, weightSumNat]
  | cons p rest ih =>
    rcases p with ⟨a, w⟩
    simp only [bindJointEntries, List.filter_append, weightSumNat_append, List.filter_cons, denomProd]
    rw [weightSumNat_filter_scale (fun p : α × β => ev1 p.1) (bindJointEntries k rest) (k a).totalWeight, ih]
    cases h1 : ev1 a with
    | false =>
      have hzero : weightSumNat
          (((k a).entries.map (fun q => ((a, q.1), w * q.2 * denomProd k rest))).filter
            (fun p => ev1 p.1.1)) = 0 := by
        have hf : ((k a).entries.map (fun q => ((a, q.1), w * q.2 * denomProd k rest))).filter
            (fun p => ev1 p.1.1) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro r hr
          obtain ⟨q, _, rfl⟩ := List.mem_map.mp hr
          simp [h1]
        rw [hf]; rfl
      rw [hzero, Nat.zero_add]
      simp only [Bool.false_eq_true, ↓reduceIte]
      ac_rfl
    | true =>
      have hall : ((k a).entries.map (fun q => ((a, q.1), w * q.2 * denomProd k rest))).filter
          (fun p => ev1 p.1.1) =
          (k a).entries.map (fun q => ((a, q.1), w * q.2 * denomProd k rest)) := by
        apply List.filter_eq_self.mpr
        intro r hr
        obtain ⟨q, _, rfl⟩ := List.mem_map.mp hr
        simp [h1]
      rw [hall]
      have hmap : (k a).entries.map (fun q => ((a, q.1), w * q.2 * denomProd k rest)) =
          ((k a).entries.map (fun q => ((a, q.1), q.2))).map (fun r => (r.1, r.2 * (w * denomProd k rest))) := by
        simp only [List.map_map, Function.comp_def]
        apply List.map_congr_left
        intro q _
        congr 1
        ac_rfl
      rw [hmap, weightSumNat_scale, weightSumNat_map_fst]
      simp only [↓reduceIte, weightSumNat, Nat.add_mul]
      show (k a).totalWeight * (w * denomProd k rest) +
          weightSumNat (rest.filter (fun p => ev1 p.1)) * denomProd k rest * (k a).totalWeight = _
      congr 1 <;> ac_rfl

private theorem eventWeight_bindJointEntries_cond_point {α β : Type} [DecidableEq α]
    (k : α → FiniteDist β) (a0 : α) (ev2 : β → Bool) (xs : List (α × Nat)) :
    weightSumNat ((bindJointEntries k xs).filter (fun p => decide (p.1.1 = a0) && ev2 p.1.2)) *
        (k a0).totalWeight =
      weightSumNat ((bindJointEntries k xs).filter (fun p => decide (p.1.1 = a0))) *
        (k a0).eventWeight ev2 := by
  induction xs with
  | nil => simp [bindJointEntries, weightSumNat]
  | cons p rest ih =>
    rcases p with ⟨a, w⟩
    simp only [bindJointEntries, List.filter_append, weightSumNat_append, Nat.add_mul]
    rw [weightSumNat_filter_scale (fun p : α × β => decide (p.1 = a0) && ev2 p.2)
          (bindJointEntries k rest) (k a).totalWeight,
        weightSumNat_filter_scale (fun p : α × β => decide (p.1 = a0))
          (bindJointEntries k rest) (k a).totalWeight]
    have htail :
        weightSumNat ((bindJointEntries k rest).filter (fun p => decide (p.1.1 = a0) && ev2 p.1.2)) *
          (k a).totalWeight * (k a0).totalWeight =
        weightSumNat ((bindJointEntries k rest).filter (fun p => decide (p.1.1 = a0))) *
          (k a).totalWeight * (k a0).eventWeight ev2 := by
      calc
        weightSumNat ((bindJointEntries k rest).filter (fun p => decide (p.1.1 = a0) && ev2 p.1.2)) *
            (k a).totalWeight * (k a0).totalWeight
          = (weightSumNat ((bindJointEntries k rest).filter (fun p => decide (p.1.1 = a0) && ev2 p.1.2)) *
              (k a0).totalWeight) * (k a).totalWeight := by ac_rfl
        _ = (weightSumNat ((bindJointEntries k rest).filter (fun p => decide (p.1.1 = a0))) *
              (k a0).eventWeight ev2) * (k a).totalWeight := by rw [ih]
        _ = weightSumNat ((bindJointEntries k rest).filter (fun p => decide (p.1.1 = a0))) *
              (k a).totalWeight * (k a0).eventWeight ev2 := by ac_rfl
    rw [htail]
    congr 1
    by_cases hax : a = a0
    · subst hax
      have hmap : (k a).entries.map (fun q => ((a, q.1), w * q.2 * denomProd k rest)) =
          ((k a).entries.map (fun q => ((a, q.1), q.2))).map (fun r => (r.1, r.2 * (w * denomProd k rest))) := by
        simp only [List.map_map, Function.comp_def]
        apply List.map_congr_left
        intro q _
        congr 1
        ac_rfl
      rw [hmap,
          weightSumNat_filter_scale (fun p : α × β => decide (p.1 = a) && ev2 p.2),
          weightSumNat_filter_scale (fun p : α × β => decide (p.1 = a)),
          weightSumNat_filter_map (fun b => (a, b)) (fun p : α × β => decide (p.1 = a) && ev2 p.2),
          weightSumNat_filter_map (fun b => (a, b)) (fun p : α × β => decide (p.1 = a))]
      have hfilt1 : (k a).entries.filter (fun p => decide (a = a) && ev2 p.1) =
          (k a).entries.filter (fun p => ev2 p.1) := by simp
      have hfilt2 : (k a).entries.filter (fun p => decide (a = a)) = (k a).entries := by simp
      rw [hfilt1, hfilt2]
      show (k a).eventWeight ev2 * (w * denomProd k rest) * (k a).totalWeight =
        (k a).totalWeight * (w * denomProd k rest) * (k a).eventWeight ev2
      ac_rfl
    · have hzero1 : ((k a).entries.map (fun q => ((a, q.1), w * q.2 * denomProd k rest))).filter
          (fun p => decide (p.1.1 = a0) && ev2 p.1.2) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro r hr
        obtain ⟨q, _, rfl⟩ := List.mem_map.mp hr
        simp [hax]
      have hzero2 : ((k a).entries.map (fun q => ((a, q.1), w * q.2 * denomProd k rest))).filter
          (fun p => decide (p.1.1 = a0)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro r hr
        obtain ⟨q, _, rfl⟩ := List.mem_map.mp hr
        simp [hax]
      rw [hzero1, hzero2]
      simp [weightSumNat]

end FiniteDist

/-! ============================================================================
    3. Exact Measure Equivalence, Pushforward Refinement & Conditional Handoff Laws
    ============================================================================ -/

/-- Exact float-free measure equivalence between two finite distributions:
    for every boolean event `ev`, `d1.eventWeight ev / d1.totalWeight = d2.eventWeight ev / d2.totalWeight`
    via exact `Nat` cross-multiplication. -/
def DistEquiv {α : Type} (d1 d2 : FiniteDist α) : Prop :=
  ∀ ev : α → Bool, d1.eventWeight ev * d2.totalWeight = d2.eventWeight ev * d1.totalWeight

namespace DistEquiv

theorem refl {α : Type} (d : FiniteDist α) : DistEquiv d d :=
  fun _ => rfl

theorem symm {α : Type} {d1 d2 : FiniteDist α} (h : DistEquiv d1 d2) : DistEquiv d2 d1 :=
  fun ev => (h ev).symm

theorem trans {α : Type} {d1 d2 d3 : FiniteDist α}
    (h12 : DistEquiv d1 d2) (h23 : DistEquiv d2 d3) : DistEquiv d1 d3 := by
  intro ev
  have h1 := h12 ev
  have h2 := h23 ev
  have hmul : d1.eventWeight ev * d3.totalWeight * d2.totalWeight =
      d3.eventWeight ev * d1.totalWeight * d2.totalWeight := by
    calc
      d1.eventWeight ev * d3.totalWeight * d2.totalWeight
        = (d1.eventWeight ev * d2.totalWeight) * d3.totalWeight := by ac_rfl
      _ = (d2.eventWeight ev * d1.totalWeight) * d3.totalWeight := by rw [h1]
      _ = (d2.eventWeight ev * d3.totalWeight) * d1.totalWeight := by ac_rfl
      _ = (d3.eventWeight ev * d2.totalWeight) * d1.totalWeight := by rw [h2]
      _ = d3.eventWeight ev * d1.totalWeight * d2.totalWeight := by ac_rfl
  exact Nat.eq_of_mul_eq_mul_right d2.totalPos hmul

theorem pushforward_congr {α β : Type} (f : α → β) {d1 d2 : FiniteDist α}
    (h : DistEquiv d1 d2) : DistEquiv (d1.pushforward f) (d2.pushforward f) := by
  intro ev
  rw [FiniteDist.eventWeight_pushforward, FiniteDist.eventWeight_pushforward,
      FiniteDist.totalWeight_pushforward, FiniteDist.totalWeight_pushforward]
  exact h (fun x => ev (f x))

theorem filterPos_equiv {α : Type} (d : FiniteDist α) : DistEquiv d.filterPos d := by
  intro ev
  have htot : d.filterPos.totalWeight = d.totalWeight := weightSumNat_filter_pos d.entries
  have hev : d.filterPos.eventWeight ev = d.eventWeight ev := by
    unfold FiniteDist.filterPos FiniteDist.eventWeight
    dsimp only
    rw [List.filter_filter]
    have hcomm : d.entries.filter (fun p => ev p.1 && decide (0 < p.2)) =
        (d.entries.filter (fun p => ev p.1)).filter (fun p => decide (0 < p.2)) := by
      rw [List.filter_filter]
      apply List.filter_congr
      intro p _
      exact Bool.and_comm (ev p.1) (decide (0 < p.2))
    rw [hcomm, weightSumNat_filter_pos]
  rw [htot, hev]

/-- Exact finite expectation equivalence: if `DistEquiv d1 d2`, then for EVERY
    natural payoff `g : α → Nat`, `weightedSumNat g d1.entries / d1.totalWeight = weightedSumNat g d2.entries / d2.totalWeight`. -/
theorem weightedSum_eq {α : Type} {d1 d2 : FiniteDist α}
    (h : DistEquiv d1 d2) (g : α → Nat) :
    weightedSumNat g d1.entries * d2.totalWeight =
      weightedSumNat g d2.entries * d1.totalWeight := by
  letI : DecidableEq α := fun x y => Classical.propDecidable (x = y)
  suffices ∀ (supp : List α) (xs1 xs2 : List (α × Nat)),
      (∀ p ∈ xs1, p.1 ∈ supp) →
      (∀ p ∈ xs2, p.1 ∈ supp) →
      (∀ ev : α → Bool,
        weightSumNat (xs1.filter (fun p => ev p.1)) * d2.totalWeight =
        weightSumNat (xs2.filter (fun p => ev p.1)) * d1.totalWeight) →
      weightedSumNat g xs1 * d2.totalWeight = weightedSumNat g xs2 * d1.totalWeight by
    exact this (d1.entries.map Prod.fst ++ d2.entries.map Prod.fst) d1.entries d2.entries
      (fun p hp => List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩))
      (fun p hp => List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩))
      h
  intro supp
  induction supp with
  | nil =>
    intro xs1 xs2 hsub1 hsub2 _
    cases xs1 with
    | nil =>
      cases xs2 with
      | nil => simp [weightedSumNat]
      | cons p _ => cases hsub2 p (List.mem_cons_self ..)
    | cons p _ => cases hsub1 p (List.mem_cons_self ..)
  | cons x rest ih =>
    intro xs1 xs2 hsub1 hsub2 heq
    rw [weightedSumNat_split_eq g x xs1, weightedSumNat_split_eq g x xs2, Nat.add_mul, Nat.add_mul]
    have hEqX : weightSumNat (xs1.filter (fun p => decide (p.1 = x))) * g x * d2.totalWeight =
        weightSumNat (xs2.filter (fun p => decide (p.1 = x))) * g x * d1.totalWeight := by
      have hx := heq (fun y => decide (y = x))
      calc
        weightSumNat (xs1.filter (fun p => decide (p.1 = x))) * g x * d2.totalWeight
          = (weightSumNat (xs1.filter (fun p => decide (p.1 = x))) * d2.totalWeight) * g x := by ac_rfl
        _ = (weightSumNat (xs2.filter (fun p => decide (p.1 = x))) * d1.totalWeight) * g x := by rw [hx]
        _ = weightSumNat (xs2.filter (fun p => decide (p.1 = x))) * g x * d1.totalWeight := by ac_rfl
    have hRest : weightedSumNat g (xs1.filter (fun p => !decide (p.1 = x))) * d2.totalWeight =
        weightedSumNat g (xs2.filter (fun p => !decide (p.1 = x))) * d1.totalWeight := by
      apply ih
      · intro p hp
        have ⟨hmem, hne⟩ := List.mem_filter.mp hp
        rcases List.mem_cons.mp (hsub1 p hmem) with rfl | hrest
        · simp at hne
        · exact hrest
      · intro p hp
        have ⟨hmem, hne⟩ := List.mem_filter.mp hp
        rcases List.mem_cons.mp (hsub2 p hmem) with rfl | hrest
        · simp at hne
        · exact hrest
      · intro ev
        have hstep := heq (fun y => ev y && !decide (y = x))
        simpa [List.filter_filter] using hstep
    rw [hEqX, hRest]

end DistEquiv

/-- First marginal of `FiniteDist.prod d1 d2` equals `d1`. -/
theorem FiniteDist.prod_fst_equiv {α β : Type} (d1 : FiniteDist α) (d2 : FiniteDist β) :
    DistEquiv ((d1.prod d2).pushforward Prod.fst) d1 := by
  intro ev
  rw [eventWeight_pushforward, totalWeight_pushforward, totalWeight_prod]
  have hrect := eventWeight_prod_rect d1 d2 ev (fun _ => true)
  simp only [Bool.and_true, eventWeight_true] at hrect
  rw [hrect]
  ac_rfl

/-- Second marginal of `FiniteDist.prod d1 d2` equals `d2`. -/
theorem FiniteDist.prod_snd_equiv {α β : Type} (d1 : FiniteDist α) (d2 : FiniteDist β) :
    DistEquiv ((d1.prod d2).pushforward Prod.snd) d2 := by
  intro ev
  rw [eventWeight_pushforward, totalWeight_pushforward, totalWeight_prod]
  have hrect := eventWeight_prod_rect d1 d2 (fun _ => true) ev
  simp only [Bool.true_and, eventWeight_true] at hrect
  rw [hrect]
  ac_rfl

/-- First marginal of `bindJoint d1 k` equals `d1` for EVERY continuation kernel `k`. -/
theorem FiniteDist.bindJoint_fst_equiv {α β : Type} (d1 : FiniteDist α) (k : α → FiniteDist β) :
    DistEquiv ((bindJoint d1 k).pushforward Prod.fst) d1 := by
  intro ev
  rw [eventWeight_pushforward, totalWeight_pushforward, totalWeight_bindJoint]
  show weightSumNat ((bindJointEntries k d1.entries).filter (fun p => ev p.1.1)) * d1.totalWeight = _
  rw [eventWeight_bindJointEntries_fst]
  show d1.eventWeight ev * denomProd k d1.entries * d1.totalWeight = _
  ac_rfl

/-- Exact conditional remainder law of `bindJoint d1 k`:
    conditioning `bindJoint d1 k` on draw 1 = `a0` and projecting onto draw 2 recovers
    the EXACT continuation distribution `k a0`! -/
theorem FiniteDist.bindJoint_cond_snd_equiv {α β : Type} [DecidableEq α]
    (d1 : FiniteDist α) (k : α → FiniteDist β) (a0 : α)
    (hpos : 0 < (bindJoint d1 k).eventWeight (fun p => decide (p.1 = a0))) :
    DistEquiv (((bindJoint d1 k).condDist (fun p => decide (p.1 = a0)) hpos).pushforward Prod.snd) (k a0) := by
  intro ev2
  rw [eventWeight_pushforward, totalWeight_pushforward, totalWeight_condDist, eventWeight_condDist,
      Nat.mul_comm ((k a0).eventWeight ev2)]
  exact eventWeight_bindJointEntries_cond_point k a0 ev2 d1.entries

/-- Exact finite-measure pushforward refinement: pushing `dC` through `proj : A → B`
    induces the EXACT same rational measure as `dA` on every boolean event. -/
def DistPushforwardRefines {A B : Type} (proj : A → B) (dC : FiniteDist A) (dA : FiniteDist B) : Prop :=
  DistEquiv (dC.pushforward proj) dA

namespace DistPushforwardRefines

theorem refl {A : Type} (d : FiniteDist A) : DistPushforwardRefines id d d := by
  intro ev
  rw [FiniteDist.eventWeight_pushforward, FiniteDist.totalWeight_pushforward]
  rfl

theorem comp {A B C : Type} {f : A → B} {g : B → C}
    {d1 : FiniteDist A} {d2 : FiniteDist B} {d3 : FiniteDist C}
    (h1 : DistPushforwardRefines f d1 d2) (h2 : DistPushforwardRefines g d2 d3) :
    DistPushforwardRefines (g ∘ f) d1 d3 := by
  have h1' := DistEquiv.pushforward_congr g h1
  intro ev
  have heq := (DistEquiv.trans h1' h2) ev
  simpa [FiniteDist.eventWeight_pushforward, FiniteDist.totalWeight_pushforward, Function.comp_def] using heq

/-- Representation-change lemma for pushforward distributions: composing along a state
    representation map `xfer : A → A'` preserves exact pushforward refinement. -/
theorem change_repr {A A' B : Type} {xfer : A → A'} {proj' : A' → B}
    {dC : FiniteDist A} {dA : FiniteDist B}
    (h : DistPushforwardRefines (proj' ∘ xfer) dC dA) :
    DistPushforwardRefines proj' (dC.pushforward xfer) dA := by
  intro ev
  have heq := h ev
  simpa [FiniteDist.eventWeight_pushforward, FiniteDist.totalWeight_pushforward, Function.comp_def] using heq

/-- Exact pushforward refinement preserves positive support membership. -/
theorem preserves_support {A B : Type} [DecidableEq B] {proj : A → B}
    {dC : FiniteDist A} {dA : FiniteDist B}
    (h : DistPushforwardRefines proj dC dA) (b : B) :
    (dC.pushforward proj).inSupport b ↔ dA.inSupport b := by
  have heq := h (fun x => decide (x = b))
  constructor
  · intro hp
    have hmul : 0 < dA.massAt b * (dC.pushforward proj).totalWeight := by
      show 0 < dA.eventWeight (fun x => decide (x = b)) * (dC.pushforward proj).totalWeight
      rw [← heq]
      exact Nat.mul_pos hp dA.totalPos
    exact Nat.pos_of_mul_pos_right hmul
  · intro hp
    have hmul : 0 < (dC.pushforward proj).massAt b * dA.totalWeight := by
      show 0 < (dC.pushforward proj).eventWeight (fun x => decide (x = b)) * dA.totalWeight
      rw [heq]
      exact Nat.mul_pos hp (dC.pushforward proj).totalPos
    exact Nat.pos_of_mul_pos_right hmul

/-- Conditioning commutes with exact pushforward refinement: if `dC` pushes forward to
    `dA` along `proj`, then for any positive-weight abstract event `evA`, `dC | (evA ∘ proj)`
    pushes forward along `proj` to `dA | evA`! -/
theorem condDist_pushforward {A B : Type} {proj : A → B}
    {dC : FiniteDist A} {dA : FiniteDist B}
    (h : DistPushforwardRefines proj dC dA) (evA : B → Bool)
    (hposC : 0 < dC.eventWeight (fun a => evA (proj a)))
    (hposA : 0 < dA.eventWeight evA) :
    DistPushforwardRefines proj (dC.condDist (fun a => evA (proj a)) hposC) (dA.condDist evA hposA) := by
  intro q
  rw [FiniteDist.eventWeight_pushforward, FiniteDist.totalWeight_pushforward,
      FiniteDist.totalWeight_condDist, FiniteDist.totalWeight_condDist,
      FiniteDist.eventWeight_condDist, FiniteDist.eventWeight_condDist]
  have hJoint := h (fun b => evA b && q b)
  have hCond := h evA
  rw [FiniteDist.eventWeight_pushforward, FiniteDist.totalWeight_pushforward] at hJoint hCond
  have hmul :
      dC.eventWeight (fun a => evA (proj a) && q (proj a)) * dA.eventWeight evA * dA.totalWeight * dC.totalWeight =
      dA.eventWeight (fun b => evA b && q b) * dC.eventWeight (fun a => evA (proj a)) * dA.totalWeight * dC.totalWeight := by
    calc
      dC.eventWeight (fun a => evA (proj a) && q (proj a)) * dA.eventWeight evA * dA.totalWeight * dC.totalWeight
        = (dC.eventWeight (fun a => evA (proj a) && q (proj a)) * dA.totalWeight) *
            (dA.eventWeight evA * dC.totalWeight) := by ac_rfl
      _ = (dA.eventWeight (fun b => evA b && q b) * dC.totalWeight) *
            (dC.eventWeight (fun a => evA (proj a)) * dA.totalWeight) := by rw [hJoint, ← hCond]
      _ = dA.eventWeight (fun b => evA b && q b) * dC.eventWeight (fun a => evA (proj a)) *
            dA.totalWeight * dC.totalWeight := by ac_rfl
  exact Nat.eq_of_mul_eq_mul_right dA.totalPos (Nat.eq_of_mul_eq_mul_right dC.totalPos hmul)

/-- Flagship conditional continuation handoff theorem (`cond_handoff_preserves_joint`):
    if stage 1 satisfies `DistPushforwardRefines f1 d1C d1A`, and at every stage-1 state `c1`
    the concrete continuation `kC c1` preserves the conditional law `kA (f1 c1)` along `f2`,
    then the sequential joint distribution `FiniteDist.bindJoint d1C kC` preserves the EXACT
    joint distribution `FiniteDist.bindJoint d1A kA` along `(f1 × f2)`! -/
theorem cond_handoff_preserves_joint {Sc1 Sc2 Sa1 Sa2 : Type}
    {f1 : Sc1 → Sa1} {f2 : Sc2 → Sa2}
    {d1C : FiniteDist Sc1} {d1A : FiniteDist Sa1}
    {kC : Sc1 → FiniteDist Sc2} {kA : Sa1 → FiniteDist Sa2}
    (h1 : DistPushforwardRefines f1 d1C d1A)
    (h2 : ∀ c1, DistPushforwardRefines f2 (kC c1) (kA (f1 c1))) :
    DistPushforwardRefines (fun p : Sc1 × Sc2 => (f1 p.1, f2 p.2))
      (FiniteDist.bindJoint d1C kC) (FiniteDist.bindJoint d1A kA) := by
  intro ev
  rw [FiniteDist.eventWeight_pushforward, FiniteDist.totalWeight_pushforward,
      FiniteDist.totalWeight_bindJoint, FiniteDist.totalWeight_bindJoint]
  let allA : List (Sa1 × Nat) := d1A.entries ++ d1C.entries.map (fun p => (f1 p.1, p.2))
  let M : Nat := FiniteDist.denomProd kA allA
  have hMpos : 0 < M := FiniteDist.denomProd_pos kA allA
  have hdvdA : ∀ p ∈ d1A.entries, (kA p.1).totalWeight ∣ M :=
    fun p hp => FiniteDist.dvd_denomProd_of_mem kA (List.mem_append_left _ hp)
  have hdvdC : ∀ p ∈ d1C.entries, (kA (f1 p.1)).totalWeight ∣ M :=
    fun p hp => FiniteDist.dvd_denomProd_of_mem kA
      (List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩))
  let gA : Sa1 → Nat := fun a => (kA a).eventWeight (fun b => ev (a, b)) * (M / (kA a).totalWeight)
  have hRHS_M :
      (FiniteDist.bindJoint d1A kA).eventWeight ev * M =
        weightedSumNat gA d1A.entries * FiniteDist.denomProd kA d1A.entries :=
    FiniteDist.eventWeight_bindJointEntries_mul_common kA ev d1A.entries M hdvdA
  have hLHS_M :
      (FiniteDist.bindJoint d1C kC).eventWeight (fun p => ev (f1 p.1, f2 p.2)) * M =
        weightedSumNat (fun c1 => gA (f1 c1)) d1C.entries * FiniteDist.denomProd kC d1C.entries := by
    let MC : Nat := M * FiniteDist.denomProd kC d1C.entries
    have hdvdK : ∀ p ∈ d1C.entries, (kC p.1).totalWeight ∣ MC :=
      fun p hp => Nat.dvd_trans (FiniteDist.dvd_denomProd_of_mem kC hp) (Nat.dvd_mul_left _ M)
    have hMC := FiniteDist.eventWeight_bindJointEntries_mul_common kC
      (fun p => ev (f1 p.1, f2 p.2)) d1C.entries MC hdvdK
    dsimp only at hMC
    have hpt : ∀ p ∈ d1C.entries,
        (kC p.1).eventWeight (fun b => ev (f1 p.1, f2 b)) * (MC / (kC p.1).totalWeight) =
        gA (f1 p.1) * FiniteDist.denomProd kC d1C.entries := by
      intro p hp
      rcases p with ⟨c1, w1⟩
      have hkc : (kC c1).totalWeight ∣ FiniteDist.denomProd kC d1C.entries :=
        FiniteDist.dvd_denomProd_of_mem kC hp
      have hka : (kA (f1 c1)).totalWeight ∣ M := hdvdC (c1, w1) hp
      have hstep2 := h2 c1 (fun b => ev (f1 c1, b))
      rw [FiniteDist.eventWeight_pushforward, FiniteDist.totalWeight_pushforward] at hstep2
      have hmul :
          (kC c1).eventWeight (fun b => ev (f1 c1, f2 b)) * (MC / (kC c1).totalWeight) *
            ((kC c1).totalWeight * (kA (f1 c1)).totalWeight) =
          gA (f1 c1) * FiniteDist.denomProd kC d1C.entries *
            ((kC c1).totalWeight * (kA (f1 c1)).totalWeight) := by
        have hMCcancel : (kC c1).totalWeight * (MC / (kC c1).totalWeight) = MC :=
          Nat.mul_div_cancel' (hdvdK (c1, w1) hp)
        have hMcancel : (kA (f1 c1)).totalWeight * (M / (kA (f1 c1)).totalWeight) = M :=
          Nat.mul_div_cancel' hka
        calc
          (kC c1).eventWeight (fun b => ev (f1 c1, f2 b)) * (MC / (kC c1).totalWeight) *
              ((kC c1).totalWeight * (kA (f1 c1)).totalWeight)
            = ((kC c1).eventWeight (fun b => ev (f1 c1, f2 b)) * (kA (f1 c1)).totalWeight) *
                ((kC c1).totalWeight * (MC / (kC c1).totalWeight)) := by ac_rfl
          _ = ((kA (f1 c1)).eventWeight (fun b => ev (f1 c1, b)) * (kC c1).totalWeight) *
                (M * FiniteDist.denomProd kC d1C.entries) := by rw [hstep2, hMCcancel]
          _ = ((kA (f1 c1)).eventWeight (fun b => ev (f1 c1, b)) * (kC c1).totalWeight) *
                (((kA (f1 c1)).totalWeight * (M / (kA (f1 c1)).totalWeight)) *
                  FiniteDist.denomProd kC d1C.entries) := by rw [hMcancel]
          _ = gA (f1 c1) * FiniteDist.denomProd kC d1C.entries *
                ((kC c1).totalWeight * (kA (f1 c1)).totalWeight) := by dsimp only [gA]; ac_rfl
      exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (kC c1).totalPos (kA (f1 c1)).totalPos) hmul
    rw [weightedSumNat_congr (g2 := fun c1 => gA (f1 c1) * FiniteDist.denomProd kC d1C.entries)
        d1C.entries hpt] at hMC
    have hpull : ∀ (xs : List (Sc1 × Nat)) (c : Nat),
        weightedSumNat (fun x => gA (f1 x) * c) xs = weightedSumNat (fun x => gA (f1 x)) xs * c := by
      intro xs c
      induction xs with
      | nil => simp [weightedSumNat]
      | cons q rest ihq =>
        rcases q with ⟨x, wx⟩
        simp only [weightedSumNat, ihq, Nat.add_mul, Nat.mul_assoc]
    rw [hpull] at hMC
    have hMCeq :
        (FiniteDist.bindJoint d1C kC).eventWeight (fun p => ev (f1 p.1, f2 p.2)) * M *
          FiniteDist.denomProd kC d1C.entries =
        weightedSumNat (fun c1 => gA (f1 c1)) d1C.entries * FiniteDist.denomProd kC d1C.entries *
          FiniteDist.denomProd kC d1C.entries := by
      unfold FiniteDist.eventWeight FiniteDist.bindJoint
      dsimp only
      simpa [MC, Nat.mul_assoc] using hMC
    exact Nat.eq_of_mul_eq_mul_right (FiniteDist.denomProd_pos kC d1C.entries) hMCeq
  have hW := DistEquiv.weightedSum_eq h1 gA
  rw [FiniteDist.totalWeight_pushforward] at hW
  unfold FiniteDist.pushforward at hW
  dsimp only at hW
  rw [weightedSumNat_map_fst] at hW
  have hfull :
      (FiniteDist.bindJoint d1C kC).eventWeight (fun p => ev (f1 p.1, f2 p.2)) *
        (d1A.totalWeight * FiniteDist.denomProd kA d1A.entries) * M =
      (FiniteDist.bindJoint d1A kA).eventWeight ev *
        (d1C.totalWeight * FiniteDist.denomProd kC d1C.entries) * M := by
    calc
      (FiniteDist.bindJoint d1C kC).eventWeight (fun p => ev (f1 p.1, f2 p.2)) *
          (d1A.totalWeight * FiniteDist.denomProd kA d1A.entries) * M
        = ((FiniteDist.bindJoint d1C kC).eventWeight (fun p => ev (f1 p.1, f2 p.2)) * M) *
            (d1A.totalWeight * FiniteDist.denomProd kA d1A.entries) := by ac_rfl
      _ = (weightedSumNat (fun c1 => gA (f1 c1)) d1C.entries * FiniteDist.denomProd kC d1C.entries) *
            (d1A.totalWeight * FiniteDist.denomProd kA d1A.entries) := by rw [hLHS_M]
      _ = (weightedSumNat (fun c1 => gA (f1 c1)) d1C.entries * d1A.totalWeight) *
            (FiniteDist.denomProd kC d1C.entries * FiniteDist.denomProd kA d1A.entries) := by ac_rfl
      _ = (weightedSumNat gA d1A.entries * d1C.totalWeight) *
            (FiniteDist.denomProd kC d1C.entries * FiniteDist.denomProd kA d1A.entries) := by rw [hW]
      _ = (weightedSumNat gA d1A.entries * FiniteDist.denomProd kA d1A.entries) *
            (d1C.totalWeight * FiniteDist.denomProd kC d1C.entries) := by ac_rfl
      _ = ((FiniteDist.bindJoint d1A kA).eventWeight ev * M) *
            (d1C.totalWeight * FiniteDist.denomProd kC d1C.entries) := by rw [← hRHS_M]
      _ = (FiniteDist.bindJoint d1A kA).eventWeight ev *
            (d1C.totalWeight * FiniteDist.denomProd kC d1C.entries) * M := by ac_rfl
  exact Nat.eq_of_mul_eq_mul_right hMpos hfull

/-- Representation-change handoff theorem (`cond_handoff_change_repr`):
    when a handoff cut transfers stage-1 state from representation `Sc1` to `Sc1'`
    via `xfer : Sc1 → Sc1'` preserving abstraction (`f1' (xfer c1) = f1 c1`), and the
    post-handoff continuation `kC'` preserves the conditional law `kA`, the mixed
    execution preserves BOTH the exact joint law AND every conditional remainder! -/
theorem cond_handoff_change_repr {Sc1 Sc1' Sc2 Sa1 Sa2 : Type}
    {f1 : Sc1 → Sa1} {f1' : Sc1' → Sa1} {f2 : Sc2 → Sa2}
    (xfer : Sc1 → Sc1')
    (hxfer : ∀ c1, f1' (xfer c1) = f1 c1)
    {d1C : FiniteDist Sc1} {d1A : FiniteDist Sa1}
    {kC' : Sc1' → FiniteDist Sc2} {kA : Sa1 → FiniteDist Sa2}
    (h1 : DistPushforwardRefines f1 d1C d1A)
    (h2 : ∀ c1', DistPushforwardRefines f2 (kC' c1') (kA (f1' c1'))) :
    DistPushforwardRefines (fun p : Sc1' × Sc2 => (f1' p.1, f2 p.2))
      (FiniteDist.bindJoint (d1C.pushforward xfer) kC')
      (FiniteDist.bindJoint d1A kA) := by
  have h1' : DistPushforwardRefines f1' (d1C.pushforward xfer) d1A := by
    apply change_repr
    intro ev
    have heq := h1 ev
    simpa [FiniteDist.eventWeight_pushforward, FiniteDist.totalWeight_pushforward,
      Function.comp_def, hxfer] using heq
  exact cond_handoff_preserves_joint h1' h2

end DistPushforwardRefines

/-! ============================================================================
    4. Named Entropy Models, Relational Couplings (with Gluing Lemma),
       and Separate Universal Worst-Case Safety
    ============================================================================ -/

/-- Named finite entropy source with explicit domain distribution and independence tag. -/
structure EntropyModel (Src : Type) where
  sourceName     : String
  sourceDist     : FiniteDist Src
  independenceId : String
  deriving Repr

namespace EntropyModel

/-- Distribution induced by running deterministic execution `exec` on `em`. -/
def inducedDist {Src Out : Type} (em : EntropyModel Src) (exec : Src → Out) : FiniteDist Out :=
  em.sourceDist.pushforward exec

/-- Independent product of two named entropy sources. -/
def product {Src1 Src2 : Type} (e1 : EntropyModel Src1) (e2 : EntropyModel Src2) :
    EntropyModel (Src1 × Src2) where
  sourceName     := e1.sourceName ++ " × " ++ e2.sourceName
  sourceDist     := e1.sourceDist.prod e2.sourceDist
  independenceId := e1.independenceId ++ " ⊥ " ++ e2.independenceId

/-- Exact independence law for `EntropyModel.product`: rectangular events factorize exactly. -/
theorem product_independent {Src1 Src2 : Type} (e1 : EntropyModel Src1) (e2 : EntropyModel Src2)
    (ev1 : Src1 → Bool) (ev2 : Src2 → Bool) :
    (product e1 e2).sourceDist.eventWeight (fun p => ev1 p.1 && ev2 p.2) =
      e1.sourceDist.eventWeight ev1 * e2.sourceDist.eventWeight ev2 ∧
    (product e1 e2).sourceDist.totalWeight =
      e1.sourceDist.totalWeight * e2.sourceDist.totalWeight :=
  ⟨FiniteDist.eventWeight_prod_rect e1.sourceDist e2.sourceDist ev1 ev2,
   FiniteDist.totalWeight_prod e1.sourceDist e2.sourceDist⟩

end EntropyModel

/-- Exact finite-measure coupling between `dC : FiniteDist A` and `dA : FiniteDist B`:
    a joint distribution on `A × B` whose left and right marginals match `dC` and `dA`. -/
structure Coupling {A B : Type} (dC : FiniteDist A) (dA : FiniteDist B) where
  joint         : FiniteDist (A × B)
  leftMarginal  : DistEquiv (joint.pushforward Prod.fst) dC
  rightMarginal : DistEquiv (joint.pushforward Prod.snd) dA

/-- Relational coupling refinement `CouplingRefines Rel dC dA`:
    there exists a coupling of `dC` and `dA` whose positive-weight support is contained in `Rel`. -/
def CouplingRefines {A B : Type} (Rel : A → B → Prop) (dC : FiniteDist A) (dA : FiniteDist B) : Prop :=
  ∃ c : Coupling dC dA, ∀ p ∈ c.joint.entries, 0 < p.2 → Rel p.1.1 p.1.2

namespace CouplingRefines

/-- Reflexivity of relational coupling via the diagonal coupling. -/
theorem refl {A : Type} (d : FiniteDist A) : CouplingRefines Eq d d := by
  refine ⟨⟨d.pushforward (fun a => (a, a)), ?_, ?_⟩, ?_⟩
  · intro ev
    rw [FiniteDist.eventWeight_pushforward, FiniteDist.eventWeight_pushforward,
        FiniteDist.totalWeight_pushforward, FiniteDist.totalWeight_pushforward]
  · intro ev
    rw [FiniteDist.eventWeight_pushforward, FiniteDist.eventWeight_pushforward,
        FiniteDist.totalWeight_pushforward, FiniteDist.totalWeight_pushforward]
  · intro p hp _
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
    rfl

/-- Every functional coupling (`Rel a b := f a = b`) implies exact pushforward refinement. -/
theorem toPushforward {A B : Type} {f : A → B} {dC : FiniteDist A} {dA : FiniteDist B}
    (hc : CouplingRefines (fun a b => f a = b) dC dA) :
    DistPushforwardRefines f dC dA := by
  obtain ⟨c, hsupp⟩ := hc
  have hL := DistEquiv.pushforward_congr f c.leftMarginal
  refine DistEquiv.trans (DistEquiv.symm hL) (DistEquiv.trans ?_ c.rightMarginal)
  intro ev
  rw [FiniteDist.eventWeight_pushforward, FiniteDist.eventWeight_pushforward,
      FiniteDist.eventWeight_pushforward, FiniteDist.totalWeight_pushforward,
      FiniteDist.totalWeight_pushforward, FiniteDist.totalWeight_pushforward]
  have hagree : c.joint.eventWeight (fun p => ev (f p.1)) = c.joint.eventWeight (fun p => ev p.2) :=
    weightSumNat_filter_eq_of_pos_agree (fun p : A × B => ev (f p.1)) (fun p : A × B => ev p.2)
      c.joint.entries (fun p hp hw => by rw [hsupp p hp hw])
  rw [hagree]

/-- Every exact pushforward refinement induces a canonical graph coupling. -/
theorem ofPushforward {A B : Type} {f : A → B} {dC : FiniteDist A} {dA : FiniteDist B}
    (hp : DistPushforwardRefines f dC dA) :
    CouplingRefines (fun a b => f a = b) dC dA := by
  refine ⟨⟨dC.pushforward (fun a => (a, f a)), ?_, ?_⟩, ?_⟩
  · intro ev
    rw [FiniteDist.eventWeight_pushforward, FiniteDist.eventWeight_pushforward,
        FiniteDist.totalWeight_pushforward, FiniteDist.totalWeight_pushforward]
  · intro ev
    have h := hp ev
    simpa [FiniteDist.eventWeight_pushforward, FiniteDist.totalWeight_pushforward] using h
  · intro p hmem _
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hmem
    rfl

/-- Exact bidirectional equivalence between `DistPushforwardRefines` and functional `CouplingRefines`. -/
theorem iff_pushforward {A B : Type} (f : A → B) (dC : FiniteDist A) (dA : FiniteDist B) :
    CouplingRefines (fun a b => f a = b) dC dA ↔ DistPushforwardRefines f dC dA :=
  ⟨toPushforward, ofPushforward⟩

/-- Representation-change transport for relational couplings along `fC` and `fA`. -/
theorem change_repr {A A' B B' : Type} {Rel : A → B → Prop} {Rel' : A' → B' → Prop}
    (fC : A → A') (fA : B → B')
    (hRel : ∀ a b, Rel a b → Rel' (fC a) (fA b))
    {dC : FiniteDist A} {dA : FiniteDist B}
    (hc : CouplingRefines Rel dC dA) :
    CouplingRefines Rel' (dC.pushforward fC) (dA.pushforward fA) := by
  obtain ⟨c, hsupp⟩ := hc
  refine ⟨⟨c.joint.pushforward (fun p => (fC p.1, fA p.2)), ?_, ?_⟩, ?_⟩
  · intro ev
    have h := DistEquiv.pushforward_congr fC c.leftMarginal ev
    simpa [FiniteDist.eventWeight_pushforward, FiniteDist.totalWeight_pushforward] using h
  · intro ev
    have h := DistEquiv.pushforward_congr fA c.rightMarginal ev
    simpa [FiniteDist.eventWeight_pushforward, FiniteDist.totalWeight_pushforward] using h
  · intro p hmem hw
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hmem
    exact hRel q.1.1 q.1.2 (hsupp q hq hw)

/-- Flagship Gluing Lemma (`CouplingRefines.comp`):
    composes two arbitrary relational finite-measure couplings `R1` (`d1 ~ d2`) and
    `R2` (`d2 ~ d3`) into a single relational coupling over `fun a c => ∃ b, R1 a b ∧ R2 b c`! -/
theorem comp {A B C : Type} {R1 : A → B → Prop} {R2 : B → C → Prop}
    {d1 : FiniteDist A} {d2 : FiniteDist B} {d3 : FiniteDist C}
    (h1 : CouplingRefines R1 d1 d2) (h2 : CouplingRefines R2 d2 d3) :
    CouplingRefines (fun a c => ∃ b, R1 a b ∧ R2 b c) d1 d3 := by
  letI : DecidableEq B := fun x y => Classical.propDecidable (x = y)
  obtain ⟨c1, hs1⟩ := h1
  obtain ⟨c2, hs2⟩ := h2
  let c1Pos := c1.joint.filterPos
  have hc1Pos_eq : DistEquiv c1Pos c1.joint := DistEquiv.filterPos_equiv c1.joint
  -- Conditional continuation kernel from `c2.joint` given `b : B` (fallback `d3` on 0-mass points).
  let k2 : A × B → FiniteDist C := fun p =>
    if hpos : 0 < c2.joint.eventWeight (fun q => decide (q.1 = p.2)) then
      (c2.joint.condDist (fun q => decide (q.1 = p.2)) hpos).pushforward Prod.snd
    else
      d3
  have hk2_pos : ∀ p ∈ c1Pos.entries, 0 < c2.joint.eventWeight (fun q => decide (q.1 = p.1.2)) := by
    intro p hp
    have ⟨hmem, hw⟩ := List.mem_filter.mp hp
    have hwPos : 0 < p.2 := by simpa using hw
    have hpos1 : 0 < c1.joint.eventWeight (fun q => decide (q.2 = p.1.2)) := by
      have hge : ∀ (xs : List ((A × B) × Nat)), p ∈ xs → 0 < p.2 →
          0 < weightSumNat (xs.filter (fun q => decide (q.1.2 = p.1.2))) := by
        intro xs hpx hwp
        induction xs with
        | nil => cases hpx
        | cons x rest ih =>
          cases hpx with
          | head _ =>
            simp only [List.filter_cons, decide_true, ↓reduceIte, weightSumNat]
            omega
          | tail _ htl =>
            simp only [List.filter_cons]
            have hrec := ih htl
            cases decide (x.1.2 = p.1.2) <;> simp [weightSumNat] <;> omega
      exact hge c1.joint.entries hmem hwPos
    have hright1 := c1.rightMarginal (fun b => decide (b = p.1.2))
    rw [FiniteDist.eventWeight_pushforward, FiniteDist.totalWeight_pushforward] at hright1
    have hposD2 : 0 < d2.eventWeight (fun b => decide (b = p.1.2)) := by
      have hmul : 0 < d2.eventWeight (fun b => decide (b = p.1.2)) * c1.joint.totalWeight := by
        rw [← hright1]; exact Nat.mul_pos hpos1 d2.totalPos
      exact Nat.pos_of_mul_pos_right hmul
    have hleft2 := c2.leftMarginal (fun b => decide (b = p.1.2))
    rw [FiniteDist.eventWeight_pushforward, FiniteDist.totalWeight_pushforward] at hleft2
    have hmul2 : 0 < c2.joint.eventWeight (fun q => decide (q.1 = p.1.2)) * d2.totalWeight := by
      rw [hleft2]; exact Nat.mul_pos hposD2 c2.joint.totalPos
    exact Nat.pos_of_mul_pos_right hmul2
  let glued3 : FiniteDist ((A × B) × C) := FiniteDist.bindJoint c1Pos k2
  let glued : FiniteDist (A × C) := glued3.pushforward (fun t => (t.1.1, t.2))
  refine ⟨⟨glued, ?_, ?_⟩, ?_⟩
  · -- Left marginal = `d1`
    have hfst := FiniteDist.bindJoint_fst_equiv c1Pos k2
    have hL1 := DistEquiv.pushforward_congr Prod.fst (DistEquiv.trans hfst hc1Pos_eq)
    have hL2 := DistEquiv.trans hL1 c1.leftMarginal
    intro ev
    have h := hL2 ev
    simpa [glued, glued3, FiniteDist.eventWeight_pushforward, FiniteDist.totalWeight_pushforward] using h
  · -- Right marginal = `d3`
    intro evC
    rw [FiniteDist.eventWeight_pushforward, FiniteDist.totalWeight_pushforward]
    unfold glued
    rw [FiniteDist.eventWeight_pushforward, FiniteDist.totalWeight_pushforward]
    change glued3.eventWeight (fun t => evC t.2) * d3.totalWeight =
      d3.eventWeight evC * glued3.totalWeight
    rw [FiniteDist.totalWeight_bindJoint]
    let M : Nat := FiniteDist.denomProd k2 c1Pos.entries
    have hMpos : 0 < M := FiniteDist.denomProd_pos k2 c1Pos.entries
    have hL_M := FiniteDist.eventWeight_bindJointEntries_mul_common k2 (fun t => evC t.2)
      c1Pos.entries M (fun p hp => FiniteDist.dvd_denomProd_of_mem k2 hp)
    let gB : B → Nat := fun b =>
      if hpos : 0 < c2.joint.eventWeight (fun q => decide (q.1 = b)) then
        c2.joint.eventWeight (fun q => decide (q.1 = b) && evC q.2) *
          (M / c2.joint.eventWeight (fun q => decide (q.1 = b)))
      else 0
    have hpt1 : ∀ p ∈ c1Pos.entries,
        (k2 p.1).eventWeight evC * (M / (k2 p.1).totalWeight) = gB p.1.2 := by
      intro p hp
      have hpos := hk2_pos p hp
      simp only [k2, gB, hpos, ↓reduceDIte, FiniteDist.eventWeight_pushforward,
        FiniteDist.totalWeight_pushforward, FiniteDist.totalWeight_condDist,
        FiniteDist.eventWeight_condDist]
    dsimp only at hL_M
    rw [weightedSumNat_congr (g2 := fun p => gB p.2) c1Pos.entries hpt1] at hL_M
    have hEqB : DistEquiv (c1Pos.pushforward Prod.snd) (c2.joint.pushforward Prod.fst) :=
      DistEquiv.trans (DistEquiv.pushforward_congr Prod.snd hc1Pos_eq)
        (DistEquiv.trans c1.rightMarginal (DistEquiv.symm c2.leftMarginal))
    have hWB := DistEquiv.weightedSum_eq hEqB gB
    rw [FiniteDist.totalWeight_pushforward, FiniteDist.totalWeight_pushforward] at hWB
    unfold FiniteDist.pushforward at hWB
    dsimp only at hWB
    rw [weightedSumNat_map_fst, weightedSumNat_map_fst] at hWB
    -- Evaluate `weightedSumNat (fun q => gB q.1) c2.joint.entries` directly!
    have hc2_eval : weightedSumNat (fun q => gB q.1) c2.joint.entries =
        c2.joint.eventWeight (fun q => evC q.2) * M := by
      suffices ∀ (supp : List B) (xs : List ((B × C) × Nat)),
          (∀ q ∈ xs, q.1.1 ∈ supp) →
          (∀ b ∈ supp, 0 < weightSumNat (xs.filter (fun q => decide (q.1.1 = b))) →
            weightSumNat (xs.filter (fun q => decide (q.1.1 = b))) ∣ M) →
          weightedSumNat
            (fun q =>
              if hpos : 0 < weightSumNat (xs.filter (fun r => decide (r.1.1 = q.1))) then
                weightSumNat (xs.filter (fun r => decide (r.1.1 = q.1) && evC r.1.2)) *
                  (M / weightSumNat (xs.filter (fun r => decide (r.1.1 = q.1))))
              else 0) xs =
          weightSumNat (xs.filter (fun q => evC q.1.2)) * M by
        apply this (c2.joint.entries.map (fun q => q.1.1)) c2.joint.entries
          (fun q hq => List.mem_map.mpr ⟨q, hq, rfl⟩)
        intro b _ hposB
        -- Show `b` appears in `c1Pos` with positive weight, so `(k2 (_, b)).totalWeight ∣ M`!
        have hleft2 := c2.leftMarginal (fun x => decide (x = b))
        rw [FiniteDist.eventWeight_pushforward, FiniteDist.totalWeight_pushforward] at hleft2
        have hposD2 : 0 < d2.eventWeight (fun x => decide (x = b)) := by
          have hmul : 0 < d2.eventWeight (fun x => decide (x = b)) * c2.joint.totalWeight := by
            rw [← hleft2]; exact Nat.mul_pos hposB d2.totalPos
          exact Nat.pos_of_mul_pos_right hmul
        have hright1 := (DistEquiv.trans (DistEquiv.pushforward_congr Prod.snd hc1Pos_eq) c1.rightMarginal)
          (fun x => decide (x = b))
        rw [FiniteDist.eventWeight_pushforward, FiniteDist.totalWeight_pushforward] at hright1
        have hposC1 : 0 < c1Pos.eventWeight (fun p => decide (p.2 = b)) := by
          have hmul : 0 < c1Pos.eventWeight (fun p => decide (p.2 = b)) * d2.totalWeight := by
            rw [hright1]; exact Nat.mul_pos hposD2 c1Pos.totalPos
          exact Nat.pos_of_mul_pos_right hmul
        have hex : ∃ p ∈ c1Pos.entries, p.1.2 = b := by
          suffices ∀ (ys : List ((A × B) × Nat)),
              0 < weightSumNat (ys.filter (fun p => decide (p.1.2 = b))) →
              ∃ p ∈ ys, p.1.2 = b from this c1Pos.entries hposC1
          intro ys hpy
          induction ys with
          | nil => simp [weightSumNat] at hpy
          | cons y rest ihy =>
            simp only [List.filter_cons] at hpy
            by_cases hyb : y.1.2 = b
            · exact ⟨y, List.mem_cons_self .., hyb⟩
            · simp only [decide_eq_false hyb, Bool.false_eq_true, ↓reduceIte] at hpy
              obtain ⟨p, hp, hpb⟩ := ihy hpy
              exact ⟨p, List.mem_cons_of_mem _ hp, hpb⟩
        obtain ⟨⟨⟨a0, b0⟩, w0⟩, hmem, hb0⟩ := hex
        dsimp only at hb0
        rw [hb0] at hmem
        have hdvd := FiniteDist.dvd_denomProd_of_mem k2 hmem
        have hkEq : (k2 (a0, b)).totalWeight =
            weightSumNat (c2.joint.entries.filter (fun q => decide (q.1.1 = b))) := by
          unfold k2
          have hposE : 0 < c2.joint.eventWeight (fun q => decide (q.1 = b)) := hposB
          dsimp only
          split
          · rw [FiniteDist.totalWeight_pushforward, FiniteDist.totalWeight_condDist]; rfl
          · contradiction
        rwa [← hkEq]
      intro supp
      induction supp with
      | nil =>
        intro xs hsub _
        cases xs with
        | nil => simp [weightedSumNat, weightSumNat]
        | cons q _ => cases hsub q (List.mem_cons_self ..)
      | cons b rest ih =>
        intro xs hsub hdvd
        let fn : B × C → Nat := fun q =>
          if hpos : 0 < weightSumNat (xs.filter (fun r => decide (r.1.1 = q.1))) then
            weightSumNat (xs.filter (fun r => decide (r.1.1 = q.1) && evC r.1.2)) *
              (M / weightSumNat (xs.filter (fun r => decide (r.1.1 = q.1))))
          else 0
        let xsEq := xs.filter (fun q => decide (q.1.1 = b))
        let xsNe := xs.filter (fun q => !decide (q.1.1 = b))
        have hfnSplit : weightedSumNat fn xs =
            (if hpos : 0 < weightSumNat xsEq then
              weightSumNat (xs.filter (fun r => decide (r.1.1 = b) && evC r.1.2)) * M
            else 0) + weightedSumNat fn xsNe := by
          have h1 : ∀ (ys : List ((B × C) × Nat)),
              weightedSumNat fn ys =
                weightSumNat (ys.filter (fun q => decide (q.1.1 = b))) *
                  (if hpos : 0 < weightSumNat xsEq then
                    weightSumNat (xs.filter (fun r => decide (r.1.1 = b) && evC r.1.2)) *
                      (M / weightSumNat xsEq)
                  else 0) +
                weightedSumNat fn (ys.filter (fun q => !decide (q.1.1 = b))) := by
            intro ys
            induction ys with
            | nil => simp [weightedSumNat, weightSumNat]
            | cons y resty ihy =>
              rcases y with ⟨⟨b', c'⟩, wy⟩
              simp only [weightedSumNat, List.filter_cons]
              by_cases hbb : b' = b
              · subst hbb
                simp only [decide_true, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
                  weightSumNat, Nat.add_mul, Nat.add_assoc, fn, xsEq]
                rw [ihy]
              · simp only [decide_eq_false hbb, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
                  weightedSumNat]
                rw [ihy]
                omega
          rw [h1 xs]
          congr 1
          by_cases hpos : 0 < weightSumNat xsEq
          · simp only [hpos, ↓reduceDIte]
            have hd := hdvd b (List.mem_cons_self ..) hpos
            have hcancel : weightSumNat xsEq * (M / weightSumNat xsEq) = M :=
              Nat.mul_div_cancel' hd
            calc
              weightSumNat xsEq * (weightSumNat (xs.filter (fun r => decide (r.1.1 = b) && evC r.1.2)) *
                  (M / weightSumNat xsEq))
                = weightSumNat (xs.filter (fun r => decide (r.1.1 = b) && evC r.1.2)) *
                    (weightSumNat xsEq * (M / weightSumNat xsEq)) := by ac_rfl
              _ = weightSumNat (xs.filter (fun r => decide (r.1.1 = b) && evC r.1.2)) * M := by rw [hcancel]
          · have hz : weightSumNat xsEq = 0 := by omega
            simp [hz]
        have hfnNe : weightedSumNat fn xsNe =
            weightSumNat (xsNe.filter (fun q => evC q.1.2)) * M := by
          have hagree : ∀ q ∈ xsNe, fn q.1 =
              (if hpos : 0 < weightSumNat (xsNe.filter (fun r => decide (r.1.1 = q.1.1))) then
                weightSumNat (xsNe.filter (fun r => decide (r.1.1 = q.1.1) && evC r.1.2)) *
                  (M / weightSumNat (xsNe.filter (fun r => decide (r.1.1 = q.1.1))))
              else 0) := by
            intro q hq
            have hne : q.1.1 ≠ b := by
              have h := (List.mem_filter.mp hq).2
              simpa using h
            have hf1 : xsNe.filter (fun r => decide (r.1.1 = q.1.1)) =
                xs.filter (fun r => decide (r.1.1 = q.1.1)) := by
              simp only [xsNe, List.filter_filter]
              apply List.filter_congr
              intro r _
              by_cases hrb : r.1.1 = q.1.1
              · rw [hrb]; simp [hne]
              · simp [hrb]
            have hf2 : xsNe.filter (fun r => decide (r.1.1 = q.1.1) && evC r.1.2) =
                xs.filter (fun r => decide (r.1.1 = q.1.1) && evC r.1.2) := by
              simp only [xsNe, List.filter_filter]
              apply List.filter_congr
              intro r _
              by_cases hrb : r.1.1 = q.1.1
              · rw [hrb]; simp [hne]
              · simp [hrb]
            simp only [fn, hf1, hf2]
          rw [weightedSumNat_congr
            (g2 := fun q : B × C =>
              if hpos : 0 < weightSumNat (xsNe.filter (fun r => decide (r.1.1 = q.1))) then
                weightSumNat (xsNe.filter (fun r => decide (r.1.1 = q.1) && evC r.1.2)) *
                  (M / weightSumNat (xsNe.filter (fun r => decide (r.1.1 = q.1))))
              else 0) xsNe hagree]
          apply ih xsNe
          · intro q hq
            have ⟨hm, hne⟩ := List.mem_filter.mp hq
            rcases List.mem_cons.mp (hsub q hm) with heq | hmemR
            · rw [heq] at hne; simp at hne
            · exact hmemR
          · intro b' hb' hposB'
            have hneB : b' ≠ b := by
              intro heq; subst heq
              have hnil : xsNe.filter (fun q => decide (q.1.1 = b')) = [] := by
                apply List.filter_eq_nil_iff.mpr
                intro r hr
                have h := (List.mem_filter.mp hr).2
                simpa using h
              rw [hnil] at hposB'; simp [weightSumNat] at hposB'
            have hfiltEq : xsNe.filter (fun q => decide (q.1.1 = b')) =
                xs.filter (fun q => decide (q.1.1 = b')) := by
              simp only [xsNe, List.filter_filter]
              apply List.filter_congr
              intro r _
              by_cases hrb : r.1.1 = b'
              · rw [hrb]; simp [hneB]
              · simp [hrb]
            rw [hfiltEq] at hposB' ⊢
            exact hdvd b' (List.mem_cons_of_mem _ hb') hposB'
        have htotSplit : weightSumNat (xs.filter (fun q => evC q.1.2)) =
            weightSumNat (xs.filter (fun r => decide (r.1.1 = b) && evC r.1.2)) +
            weightSumNat (xsNe.filter (fun q => evC q.1.2)) := by
          have h1 : ∀ (ys : List ((B × C) × Nat)),
              weightSumNat (ys.filter (fun q => evC q.1.2)) =
                weightSumNat (ys.filter (fun r => decide (r.1.1 = b) && evC r.1.2)) +
                weightSumNat ((ys.filter (fun q => !decide (q.1.1 = b))).filter (fun q => evC q.1.2)) := by
            intro ys
            induction ys with
            | nil => simp [weightSumNat]
            | cons y resty ihy =>
              rcases y with ⟨⟨b', c'⟩, wy⟩
              simp only [List.filter_cons]
              by_cases hbb : b' = b
              · subst hbb
                cases evC c' <;> simp [weightSumNat, ihy, Nat.add_assoc]
              · simp only [decide_eq_false hbb, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
                  Bool.false_and, List.filter_cons]
                cases evC c' <;> simp [weightSumNat, ihy] <;> omega
          exact h1 xs
        rw [hfnSplit, hfnNe, htotSplit, Nat.add_mul]
        congr 1
        by_cases hpos : 0 < weightSumNat xsEq
        · simp [hpos]
        · have hz : weightSumNat xsEq = 0 := by omega
          have hle : weightSumNat (xs.filter (fun r => decide (r.1.1 = b) && evC r.1.2)) ≤
              weightSumNat xsEq := by
            have heqF : xs.filter (fun r => decide (r.1.1 = b) && evC r.1.2) =
                xsEq.filter (fun r => evC r.1.2) := by
              simp only [xsEq, List.filter_filter]
              apply List.filter_congr
              intro r _
              exact Bool.and_comm (decide (r.1.1 = b)) (evC r.1.2)
            rw [heqF]
            exact weightSumNat_filter_le (fun r : B × C => evC r.2) xsEq
          have hz2 : weightSumNat (xs.filter (fun r => decide (r.1.1 = b) && evC r.1.2)) = 0 := by omega
          simp [hpos, hz2]
    have hR2 := c2.rightMarginal evC
    rw [FiniteDist.eventWeight_pushforward, FiniteDist.totalWeight_pushforward] at hR2
    have hfull :
        glued3.eventWeight (fun t => evC t.2) * d3.totalWeight * (M * c2.joint.totalWeight) =
        d3.eventWeight evC * (c1Pos.totalWeight * M) * (M * c2.joint.totalWeight) := by
      calc
        glued3.eventWeight (fun t => evC t.2) * d3.totalWeight * (M * c2.joint.totalWeight)
          = (glued3.eventWeight (fun t => evC t.2) * M) * (c2.joint.totalWeight * d3.totalWeight) := by ac_rfl
        _ = (weightedSumNat (fun p => gB p.2) c1Pos.entries * M) * (c2.joint.totalWeight * d3.totalWeight) := by
            rw [show glued3.eventWeight (fun t => evC t.2) * M =
                weightedSumNat (fun p => gB p.2) c1Pos.entries * M from hL_M]
        _ = (weightedSumNat (fun p => gB p.2) c1Pos.entries * c2.joint.totalWeight) * (M * d3.totalWeight) := by ac_rfl
        _ = (weightedSumNat (fun q => gB q.1) c2.joint.entries * c1Pos.totalWeight) * (M * d3.totalWeight) := by
            rw [hWB]
        _ = (c2.joint.eventWeight (fun q => evC q.2) * d3.totalWeight) * (c1Pos.totalWeight * M * M) := by
            rw [hc2_eval]; ac_rfl
        _ = (d3.eventWeight evC * c2.joint.totalWeight) * (c1Pos.totalWeight * M * M) := by
            rw [hR2]
        _ = d3.eventWeight evC * (c1Pos.totalWeight * M) * (M * c2.joint.totalWeight) := by ac_rfl
    exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hMpos c2.joint.totalPos) hfull
  · -- Support contained in `fun a c => ∃ b, R1 a b ∧ R2 b c`
    intro p hmem hw
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hmem
    rcases t with ⟨⟨⟨a, b⟩, c⟩, wt⟩
    dsimp only at hw ⊢
    have hmemBind : ∀ (xs : List ((A × B) × Nat)) (w : Nat),
        (((a, b), c), w) ∈ FiniteDist.bindJointEntries k2 xs → 0 < w →
        ∃ w1, ((a, b), w1) ∈ xs ∧ 0 < w1 ∧ ∃ w2, (c, w2) ∈ (k2 (a, b)).entries ∧ 0 < w2 := by
      intro xs
      induction xs with
      | nil => intro _ hm _; cases hm
      | cons x rest ih =>
        intro w hm hwp
        rcases x with ⟨⟨ax, bx⟩, wx⟩
        simp only [FiniteDist.bindJointEntries, List.mem_append, List.mem_map] at hm
        rcases hm with ⟨q, hq, hqEq⟩ | ⟨r, hr, hrEq⟩
        · cases hqEq
          have hw1 : 0 < wx := Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right hwp)
          have hw2 : 0 < q.2 := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right hwp)
          exact ⟨wx, List.mem_cons_self .., hw1, q.2, hq, hw2⟩
        · rcases r with ⟨tr, wr⟩
          simp only [Prod.mk.injEq] at hrEq
          obtain ⟨rfl, rfl⟩ := hrEq
          have hwr : 0 < wr := Nat.pos_of_mul_pos_right hwp
          obtain ⟨w1, hm1, hw1, w2, hm2, hw2⟩ := ih wr hr hwr
          exact ⟨w1, List.mem_cons_of_mem _ hm1, hw1, w2, hm2, hw2⟩
    obtain ⟨w1, hm1, hw1, w2, hm2, hw2⟩ := hmemBind c1Pos.entries wt ht hw
    have hposB := hk2_pos ((a, b), w1) hm1
    have hR1 : R1 a b := hs1 ((a, b), w1) (List.mem_filter.mp hm1).1 hw1
    simp only [k2, hposB, ↓reduceDIte, FiniteDist.pushforward, FiniteDist.condDist,
      List.mem_map, List.mem_filter] at hm2
    obtain ⟨⟨⟨b', c'⟩, w2'⟩, ⟨hmem2, hbEq⟩, hpairEq⟩ := hm2
    simp only [Prod.mk.injEq] at hpairEq
    obtain ⟨rfl, rfl⟩ := hpairEq
    have hb' : b' = b := by simpa using hbEq
    subst hb'
    exact ⟨b', hR1, hs2 ((b', c'), w2') hmem2 hw2⟩

/-- Lift `DistEquiv` into a reflexive diagonal `CouplingRefines Eq`. -/
theorem of_distEquiv {A : Type} {d1 d2 : FiniteDist A} (h : DistEquiv d1 d2) :
    CouplingRefines Eq d1 d2 :=
  ofPushforward (by intro ev; simpa [FiniteDist.eventWeight_pushforward, FiniteDist.totalWeight_pushforward] using h ev)

end CouplingRefines

/-! ============================================================================
    5. Separate Universal Worst-Case Safety + Distributional Preservation
       (`SafeDistRefines`)
    ============================================================================ -/

/-- Separate universal worst-case safety + exact finite-measure preservation:
    - `universalSafety`: EVERY concrete source/input outcome satisfies `safeC`
      (including zero-weight / off-support / adversarial inputs — distributional
      refinement NEVER weakens worst-case safety!).
    - `safetyReflects`: concrete safety implies abstract safety via `proj`.
    - `distRefines`: `emC.inducedDist execC` pushes forward along `proj` to
      `emA.inducedDist execA`. -/
structure SafeDistRefines {SrcC SrcA OutC OutA : Type}
    (safeC : SrcC → OutC → Prop)
    (safeA : OutA → Prop)
    (proj : OutC → OutA)
    (emC : EntropyModel SrcC) (execC : SrcC → OutC)
    (emA : EntropyModel SrcA) (execA : SrcA → OutA) : Prop where
  universalSafety : ∀ s : SrcC, safeC s (execC s)
  safetyReflects  : ∀ s : SrcC, safeC s (execC s) → safeA (proj (execC s))
  distRefines     : DistPushforwardRefines proj (emC.inducedDist execC) (emA.inducedDist execA)

namespace SafeDistRefines

/-- Reflexivity of `SafeDistRefines`. -/
theorem refl {Src Out : Type} {safe : Out → Prop}
    (em : EntropyModel Src) (exec : Src → Out)
    (hsafe : ∀ s, safe (exec s)) :
    SafeDistRefines (fun _ o => safe o) safe id em exec em exec where
  universalSafety := hsafe
  safetyReflects  := fun _ h => h
  distRefines     := DistPushforwardRefines.refl _

/-- Universal abstract safety holds on EVERY concrete source input (zero-mass included). -/
theorem preserves_universal_safety {SrcC SrcA OutC OutA : Type}
    {safeC : SrcC → OutC → Prop} {safeA : OutA → Prop} {proj : OutC → OutA}
    {emC : EntropyModel SrcC} {execC : SrcC → OutC}
    {emA : EntropyModel SrcA} {execA : SrcA → OutA}
    (h : SafeDistRefines safeC safeA proj emC execC emA execA) :
    ∀ s : SrcC, safeA (proj (execC s)) :=
  fun s => h.safetyReflects s (h.universalSafety s)

/-- Vertical composition of `SafeDistRefines` preserves BOTH universal safety AND exact pushforward law. -/
theorem comp {SrcC SrcM SrcA OutC OutM OutA : Type}
    {safeC : SrcC → OutC → Prop} {safeM : OutM → Prop} {safeA : OutA → Prop}
    {proj1 : OutC → OutM} {proj2 : OutM → OutA}
    {emC : EntropyModel SrcC} {execC : SrcC → OutC}
    {emM : EntropyModel SrcM} {execM : SrcM → OutM}
    {emA : EntropyModel SrcA} {execA : SrcA → OutA}
    (h1 : SafeDistRefines safeC safeM proj1 emC execC emM execM)
    (h2 : SafeDistRefines (fun _ m => safeM m) safeA proj2 emM execM emA execA)
    (hSafeTrans : ∀ m, safeM m → safeA (proj2 m)) :
    SafeDistRefines safeC safeA (proj2 ∘ proj1) emC execC emA execA where
  universalSafety := h1.universalSafety
  safetyReflects  := fun s hsc => hSafeTrans (proj1 (execC s)) (h1.safetyReflects s hsc)
  distRefines     := DistPushforwardRefines.comp h1.distRefines h2.distRefines

/-- Representation-change preservation for `SafeDistRefines`:
    post-composing `execC` with a representation conversion `xfer : OutC → OutC'`
    preserves BOTH universal safety and exact pushforward distribution! -/
theorem change_repr {SrcC SrcA OutC OutC' OutA : Type}
    {safeC : SrcC → OutC → Prop} {safeC' : SrcC → OutC' → Prop} {safeA : OutA → Prop}
    (xfer : OutC → OutC') {proj' : OutC' → OutA}
    {emC : EntropyModel SrcC} {execC : SrcC → OutC}
    {emA : EntropyModel SrcA} {execA : SrcA → OutA}
    (h : SafeDistRefines safeC safeA (proj' ∘ xfer) emC execC emA execA)
    (hsafe : ∀ s c, safeC s c → safeC' s (xfer c))
    (hrefl : ∀ s c, safeC s c → safeA (proj' (xfer c))) :
    SafeDistRefines safeC' safeA proj' emC (xfer ∘ execC) emA execA where
  universalSafety := fun s => hsafe s (execC s) (h.universalSafety s)
  safetyReflects  := fun s _ => hrefl s (execC s) (h.universalSafety s)
  distRefines     := by
    intro ev
    have heq := h.distRefines ev
    simpa [EntropyModel.inducedDist, FiniteDist.eventWeight_pushforward,
      FiniteDist.totalWeight_pushforward, Function.comp_def] using heq

end SafeDistRefines

/-- Separation theorem #1: exact `DistPushforwardRefines` alone NEVER implies universal
    worst-case safety (an off-support / zero-weight source input can violate `safe`!). -/
theorem distPushforward_not_implies_universal_safety :
    let em : EntropyModel Bool :=
      { sourceName := "point_true", sourceDist := FiniteDist.pure true, independenceId := "triv" }
    let exec : Bool → Bool := id
    let safe : Bool → Prop := fun b => b = true
    DistPushforwardRefines id (em.inducedDist exec) (em.inducedDist exec) ∧
    ¬ (∀ s : Bool, safe (exec s)) := by
  intro em exec safe
  refine ⟨DistPushforwardRefines.refl _, ?_⟩
  intro hall
  have h := hall false
  cases h

/-- Separation theorem #2: universal safety + identical support NEVER implies
    `DistPushforwardRefines` when exact weights disagree! -/
theorem universal_safety_not_implies_distPushforward :
    let fair : FiniteDist Bool := ⟨[(true, 1), (false, 1)], by decide⟩
    let biased : FiniteDist Bool := ⟨[(true, 1), (false, 3)], by decide⟩
    (∀ b : Bool, biased.inSupport b ↔ fair.inSupport b) ∧
    ¬ DistPushforwardRefines id biased fair := by
  intro fair biased
  refine ⟨fun b => by cases b <;> (unfold FiniteDist.inSupport FiniteDist.massAt FiniteDist.eventWeight weightSumNat; decide), ?_⟩
  intro hd
  have h := hd (fun b => b)
  simp [FiniteDist.pushforward, FiniteDist.eventWeight, FiniteDist.totalWeight, weightSumNat, fair, biased] at h

end WrelaCore.Refinement

