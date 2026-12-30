/-
  WrelaCore.Refinement.Composition: Identity, transitivity/composition, premise
  discharge, and law-preservation theorems for `WrelaCore.Refinement.Basic` (AU-R1).

  Provides:
  - Well-founded lexicographic product order (`prod_lex_wf`) and unconditional
    composition of `WFStutter`, `CrashRecoveryLaw`, `CostBoundLaw`, and `FrameLaw`.
  - Identity (`RefinementJudgment.refl`, `RefinementJudgment.refl_functional`,
    `TotalRefinementJudgment.refl`).
  - General transitivity/composition (`RefinementJudgment.comp`, `compDischarged`,
    `compSameProfile`, and `TotalRefinementJudgment` counterparts) composing `C → B → S`
    via `relCompInv mid.contract.inv R1 R2`, arrow-order observation maps `π1.comp π2`,
    discharged intermediate assumptions with explicit external residuals, and
    unit-compatible additive cost bounds.
  - Preservation under compatible framing (`preserves_compatible_frame`,
    `preserves_compatible_state_frame`), conservation (`preserves_conserves`,
    `preserves_conservesWithDelta`), two-sided acceptance (`preserves_acceptIff`),
    rejection preservation (`preserves_reject`), and profile strengthening/framing lift.

  Target-neutral Tier 0A module: imports ONLY `WrelaCore.Refinement.Basic`
  (zero import path to `WrelaCore.Isa.Rv64`, `WrelaTargets`, or `WrelaCI`).
-/
import WrelaCore.Refinement.Basic

namespace WrelaCore.Refinement

open WrelaCore.Core.RelationalContract

/-! ============================================================================
    1. Well-Founded Lexicographic Order & Component Law Composition
    ============================================================================ -/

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

/-- Reflexivity of `WFStutter`: every silent step simulates itself. -/
theorem WFStutter.refl
    {u : CostUnit} {Cost S I O E Eff F D Ack Out : Type}
    (sys : LayerSystem u Cost S I O E Eff F D Ack Out) :
    WFStutter Eq sys sys := by
  refine ⟨⟨Unit, fun _ _ => False, fun _ s1 s2 => s1 = s2, ⟨fun _ => Acc.intro () (fun _ h => False.elim h)⟩, ?_, ?_⟩⟩
  · intro s1 s2
    exact ⟨fun heq => ⟨(), heq⟩, fun ⟨_, heq⟩ => heq⟩
  · intro _ s1 s2 s1' heq _ _ hsil
    subst heq
    exact Or.inr ⟨s1', (), hsil, rfl⟩

/-- Unconditional relational composition of `WFStutter` via lexicographic order
    `Prod.Lex lt2 lt1` (no functional intermediate projection required!). -/
theorem WFStutter.comp
    {uC uM uA : CostUnit} {CostC CostM CostA Sc Sm Sa I OC EC EffC OM EM EffM OA EA EffA F DC DM DA Ack Out : Type}
    {R1 : Sc → Sm → Prop} {R2 : Sm → Sa → Prop}
    {impl : LayerSystem uC CostC Sc I OC EC EffC F DC Ack Out}
    {mid  : LayerSystem uM CostM Sm I OM EM EffM F DM Ack Out}
    {spec : LayerSystem uA CostA Sa I OA EA EffA F DA Ack Out}
    (h1 : WFStutter R1 impl mid)
    (h2 : WFStutter R2 mid spec) :
    WFStutter (relCompInv mid.contract.inv R1 R2) impl spec := by
  obtain ⟨α1, lt1, Rr1, wf1, hiff1, hsil1⟩ := h1.exists_rank
  obtain ⟨α2, lt2, Rr2, wf2, hiff2, hsil2⟩ := h2.exists_rank
  refine ⟨⟨α2 × α1, Prod.Lex lt2 lt1,
    fun p sc sa => ∃ sm, mid.contract.inv sm ∧ Rr1 p.2 sc sm ∧ Rr2 p.1 sm sa,
    prod_lex_wf wf2 wf1, ?_, ?_⟩⟩
  · intro sc sa
    constructor
    · rintro ⟨sm, hmInv, hr1, hr2⟩
      obtain ⟨r1, hrr1⟩ := (hiff1 sc sm).mp hr1
      obtain ⟨r2, hrr2⟩ := (hiff2 sm sa).mp hr2
      exact ⟨(r2, r1), sm, hmInv, hrr1, hrr2⟩
    · rintro ⟨⟨r2, r1⟩, sm, hmInv, hrr1, hrr2⟩
      exact ⟨sm, hmInv, (hiff1 sc sm).mpr ⟨r1, hrr1⟩, (hiff2 sm sa).mpr ⟨r2, hrr2⟩⟩
  · intro ⟨r2, r1⟩ sc sa sc' ⟨sm, hmInv, hrr1, hrr2⟩ hcInv hsInv hsilC
    rcases hsil1 r1 sc sm sc' hrr1 hcInv hmInv hsilC with
      ⟨r1', hlt1, hrr1'⟩ | ⟨sm', r1', hsilM, hrr1'⟩
    · exact Or.inl ⟨(r2, r1'), Prod.Lex.right r2 hlt1, sm, hmInv, hrr1', hrr2⟩
    · have hmInv' := mid.silent_inv sm sm' hmInv hsilM
      rcases hsil2 r2 sm sa sm' hrr2 hmInv hsInv hsilM with
        ⟨r2', hlt2, hrr2'⟩ | ⟨sa', r2', hsilS, hrr2'⟩
      · exact Or.inl ⟨(r2', r1'), Prod.Lex.left r1' r1 hlt2, sm', hmInv', hrr1', hrr2'⟩
      · exact Or.inr ⟨sa', (r2', r1'), hsilS, sm', hmInv', hrr1', hrr2'⟩

/-- Reflexivity of `CrashRecoveryLaw` for any self-consistent `DurableInterface`. -/
theorem CrashRecoveryLaw.refl
    {S I O E Eff D Ack Out : Type}
    (c : TransitionContract S I O E Eff)
    (dur : DurableInterface S D Ack Out)
    (hclean : ∀ s, c.inv s → dur.crashCut s (dur.durableOf s))
    (hcutInv : ∀ s d, c.inv s → dur.crashCut s d → c.inv (dur.recover d))
    (hcutPres : ∀ s d, c.inv s → dur.crashCut s d →
      dur.ackOf (dur.recover d) = dur.ackOf s ∧ dur.outboxOf (dur.recover d) = dur.outboxOf s) :
    CrashRecoveryLaw Eq c c dur dur where
  durable_agree          := fun _ _ heq _ _ => by subst heq; exact ⟨rfl, rfl⟩
  clean_cut_admissible_c := hclean
  clean_cut_admissible_a := hclean
  crash_cut_valid        := hcutInv
  recover_sim := by
    intro s _ d heq hinv _ hcut
    subst heq
    obtain ⟨ha, ho⟩ := hcutPres s d hinv hcut
    exact ⟨d, hcut, hcutInv s d hinv hcut, hcutInv s d hinv hcut, rfl, ha, ho, ha, ho⟩

/-- Compositional transitivity of `CrashRecoveryLaw` across an intermediate durable layer. -/
theorem CrashRecoveryLaw.comp
    {Sc Sm Sa I OC EC EffC OM EM EffM OA EA EffA DC DM DA Ack Out : Type}
    {R1 : Sc → Sm → Prop} {R2 : Sm → Sa → Prop}
    {impl : TransitionContract Sc I OC EC EffC}
    {mid  : TransitionContract Sm I OM EM EffM}
    {spec : TransitionContract Sa I OA EA EffA}
    {durC : DurableInterface Sc DC Ack Out}
    {durM : DurableInterface Sm DM Ack Out}
    {durA : DurableInterface Sa DA Ack Out}
    (h1 : CrashRecoveryLaw R1 impl mid durC durM)
    (h2 : CrashRecoveryLaw R2 mid spec durM durA) :
    CrashRecoveryLaw (relCompInv mid.inv R1 R2) impl spec durC durA where
  durable_agree := by
    intro sc sa ⟨sm, hmInv, hr1, hr2⟩ hcInv hsInv
    obtain ⟨ha1, ho1⟩ := h1.durable_agree sc sm hr1 hcInv hmInv
    obtain ⟨ha2, ho2⟩ := h2.durable_agree sm sa hr2 hmInv hsInv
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

/-- Reflexivity of `CostBoundLaw` under zero-overhead identity bridge. -/
theorem CostBoundLaw.refl
    {u : CostUnit} {Cost S I O E Eff Env : Type}
    (A : EnvAssumption Env Eff I)
    (c : TransitionContract S I O E Eff)
    (alg : CostAlgebra u Cost) (costOf : S → I → Cost) :
    CostBoundLaw Eq A c c costOf costOf (CostBridge.id alg) := by
  intro _ _ s _ i _ heq _ _ _
  subst heq
  dsimp only [CostBridge.id]
  rw [alg.add_zero]
  exact alg.le_refl _

/-- Compositional transitivity of unit-compatible additive `CostBoundLaw`. -/
theorem CostBoundLaw.comp
    {uC uM uA : CostUnit} {CostC CostM CostA Sc Sm Sa I OC EC EffC OM EM EffM OA EA EffA Env : Type}
    {R1 : Sc → Sm → Prop} {R2 : Sm → Sa → Prop}
    {A1 : EnvAssumption Env EffC I}
    {proj : EventProj EffC EffM}
    {A_rem A2 : EnvAssumption Env EffM I}
    {hadm : ∃ env i, A1.pred env [] i ∧ A_rem.pred env [] i}
    {impl : TransitionContract Sc I OC EC EffC}
    {mid  : TransitionContract Sm I OM EM EffM}
    {spec : TransitionContract Sa I OA EA EffA}
    {algC : CostAlgebra uC CostC}
    {algM : CostAlgebra uM CostM}
    {algA : CostAlgebra uA CostA}
    {costC : Sc → I → CostC} {costM : Sm → I → CostM} {costA : Sa → I → CostA}
    {b1 : CostBridge algC algM} {b2 : CostBridge algM algA}
    (hdisch : EnvDischarges A1 proj A_rem A2)
    (hdom2 : ∀ env histM sm sa i, A2.pred env histM i → R2 sm sa → mid.inv sm → spec.inv sa →
      spec.dom sa i → mid.dom sm i)
    (hc1 : CostBoundLaw R1 A1 impl mid costC costM b1)
    (hc2 : CostBoundLaw R2 A2 mid spec costM costA b2) :
    CostBoundLaw (relCompInv mid.inv R1 R2) (EnvAssumption.compose A1 proj A_rem hadm)
      impl spec costC costA (b1.comp b2) := by
  intro env hist sc sa i ⟨hA1, hArem⟩ ⟨sm, hmInv, hr1, hr2⟩ hcInv hsInv hsDom
  have hA2 : A2.pred env (proj.projectTrace hist) i := hdisch env hist i hA1 hArem
  have hmDom : mid.dom sm i := hdom2 env (proj.projectTrace hist) sm sa i hA2 hr2 hmInv hsInv hsDom
  have hstep1 := hc1 env hist sc sm i hA1 hr1 hcInv hmInv hmDom
  have hstep2 := hc2 env (proj.projectTrace hist) sm sa i hA2 hr2 hmInv hsInv hsDom
  have htrans1 : algA.le (b2.translate (b1.translate (costC sc i)))
      (algA.add (b2.translate (costM sm i)) (b2.translate b1.overhead)) := by
    rw [← b2.trans_add]
    exact b2.trans_mono _ _ hstep1
  have hmono : algA.le
      (algA.add (b2.translate (costM sm i)) (b2.translate b1.overhead))
      (algA.add (algA.add (costA sa i) b2.overhead) (b2.translate b1.overhead)) :=
    algA.add_mono _ _ _ _ hstep2 (algA.le_refl _)
  have hfinal := algA.le_trans _ _ _ htrans1 hmono
  dsimp only [CostBridge.comp]
  rwa [← algA.add_assoc]

/-- Reflexivity of `FrameLaw` for any contract satisfying `InputFrameClosed`. -/
theorem FrameLaw.refl
    {S I O E Eff F Env : Type}
    (A : EnvAssumption Env Eff I)
    (c : TransitionContract S I O E Eff)
    (frameOf : I → S → F)
    (hframe : InputFrameClosed c frameOf) :
    FrameLaw Eq A c c frameOf frameOf := by
  refine ⟨fun _ _ _ heq _ _ => by subst heq; rfl, ?_⟩
  intro _ _ s _ i s' out effs _ heq hinv _ hdom hstep
  subst heq
  exact hframe s i s' out effs hinv hdom hstep

/-- Compositional transitivity of `FrameLaw`. -/
theorem FrameLaw.comp
    {Sc Sm Sa I OC EC EffC OM EM EffM OA EA EffA F Env : Type}
    {R1 : Sc → Sm → Prop} {R2 : Sm → Sa → Prop}
    {A1 : EnvAssumption Env EffC I}
    {proj : EventProj EffC EffM}
    {A_rem A2 : EnvAssumption Env EffM I}
    {hadm : ∃ env i, A1.pred env [] i ∧ A_rem.pred env [] i}
    {impl : TransitionContract Sc I OC EC EffC}
    {mid  : TransitionContract Sm I OM EM EffM}
    {spec : TransitionContract Sa I OA EA EffA}
    {frameC : I → Sc → F} {frameM : I → Sm → F} {frameA : I → Sa → F}
    (hdisch : EnvDischarges A1 proj A_rem A2)
    (hdom2 : ∀ env histM sm sa i, A2.pred env histM i → R2 sm sa → mid.inv sm → spec.inv sa →
      spec.dom sa i → mid.dom sm i)
    (hf1 : FrameLaw R1 A1 impl mid frameC frameM)
    (hf2 : FrameLaw R2 A2 mid spec frameM frameA) :
    FrameLaw (relCompInv mid.inv R1 R2) (EnvAssumption.compose A1 proj A_rem hadm)
      impl spec frameC frameA := by
  constructor
  · intro sc sa i ⟨sm, hmInv, hr1, hr2⟩ hcInv hsInv
    exact (hf1.1 sc sm i hr1 hcInv hmInv).trans (hf2.1 sm sa i hr2 hmInv hsInv)
  · intro env hist sc sa i sc' outC effsC ⟨hA1, hArem⟩ ⟨sm, hmInv, hr1, hr2⟩ hcInv hsInv hsDom hstep
    have hA2 := hdisch env hist i hA1 hArem
    have hmDom := hdom2 env (proj.projectTrace hist) sm sa i hA2 hr2 hmInv hsInv hsDom
    exact hf1.2 env hist sc sm i sc' outC effsC hA1 hr1 hcInv hmInv hmDom hstep

/-! ============================================================================
    2. Identity (`refl`) & Transitivity/Composition (`comp`) of `RefinementJudgment`
    ============================================================================ -/

namespace RefinementJudgment

/-- Identity law (`refl`) for `RefinementJudgment` under any `ContractProfile`. -/
theorem refl
    {u : CostUnit} {Cost S I O E Eff F D Ack Out Env : Type}
    (profile : ContractProfile)
    (A : EnvAssumption Env Eff I)
    (sys : LayerSystem u Cost S I O E Eff F D Ack Out)
    (henv : profile.hasEnvAssumption = false → ∀ env hist i, A.pred env hist i)
    (hframe : profile.hasFraming = true → InputFrameClosed sys.contract sys.frameOf)
    (hstutter : profile.hasHiddenWork = false → ∀ s s', sys.contract.inv s → ¬ sys.silent s s')
    (hdur : profile.hasDurability = true →
      (∀ s, sys.contract.inv s → sys.durable.crashCut s (sys.durable.durableOf s)) ∧
      (∀ s d, sys.contract.inv s → sys.durable.crashCut s d → sys.contract.inv (sys.durable.recover d)) ∧
      (∀ s d, sys.contract.inv s → sys.durable.crashCut s d →
        sys.durable.ackOf (sys.durable.recover d) = sys.durable.ackOf s ∧
        sys.durable.outboxOf (sys.durable.recover d) = sys.durable.outboxOf s)) :
    RefinementJudgment profile Eq (ObsMap.id O E Eff) A sys sys (CostBridge.id sys.costAlg) where
  init_sim := fun _ s hi => ⟨s, hi, rfl⟩
  dom_preserve := fun _ _ _ _ _ _ _ heq _ _ hd => heq ▸ hd
  accept_preserve := fun _ _ _ _ _ _ _ heq _ _ _ => by subst heq; exact Iff.rfl
  step_sim := fun _ _ _ _ _ _ _ s' out effs _ heq _ _ _ hs => by
    subst heq
    rw [ObsMap.id_mapOutcome, ObsMap.id_projectEffs]
    exact ⟨s', hs, rfl⟩
  env_discipline := fun hfalse => henv hfalse
  frame_law := fun hfr => FrameLaw.refl A sys.contract sys.frameOf (hframe hfr)
  stutter_law := fun _ => WFStutter.refl sys
  stutter_discipline := fun hfalse => hstutter hfalse
  cost_law := fun _ => CostBoundLaw.refl A sys.contract sys.costAlg sys.costOf
  recovery_law := fun hdu =>
    let ⟨hc, hi, hp⟩ := hdur hdu
    CrashRecoveryLaw.refl sys.contract sys.durable hc hi hp

/-- Unconditional identity law for the functional contract profile (zero side conditions). -/
theorem refl_functional
    {S I O E Eff Env : Type}
    (env0 : Env) (i0 : I)
    (c : TransitionContract S I O E Eff) :
    RefinementJudgment {} Eq (ObsMap.id O E Eff) (EnvAssumption.trivial env0 i0)
      (LayerSystem.ofContract c) (LayerSystem.ofContract c) (CostBridge.id CostAlgebra.unitTrivial) :=
  refl {} (EnvAssumption.trivial env0 i0) (LayerSystem.ofContract c)
    (fun _ _ _ _ => trivial)
    (fun h => by cases h)
    (fun _ _ _ _ h => h)
    (fun h => by cases h)

/-- Flagship general composition theorem (`C → B → S`):
    - Composes state relations via intermediate invariant witness `relCompInv mid.contract.inv R1 R2`.
    - Composes observation maps in arrow order `π1.comp π2`.
    - Verifies that step 1 (plus remaining external residual `A_rem`) discharges step 2's
      premises `A2` under projection `π1.effProj` (`EnvDischarges`), preserving all remaining
      external assumptions explicitly in `EnvAssumption.compose A1 π1.effProj A_rem hadm`.
    - Composes well-founded hidden work (`WFStutter`), compatible framing (`FrameLaw`),
      unit-compatible additive cost bounds (`CostBoundLaw`), and crash/recovery (`CrashRecoveryLaw`). -/
theorem comp
    {uC uM uA : CostUnit}
    {CostC CostM CostA Sc Sm Sa I OC EC EffC OM EM EffM OA EA EffA F DC DM DA Ack Out Env : Type}
    {p1 p2 : ContractProfile}
    {R1 : Sc → Sm → Prop} {R2 : Sm → Sa → Prop}
    {π1 : ObsMap OC EC EffC OM EM EffM}
    {π2 : ObsMap OM EM EffM OA EA EffA}
    {A1 : EnvAssumption Env EffC I}
    {A_rem A2 : EnvAssumption Env EffM I}
    {impl : LayerSystem uC CostC Sc I OC EC EffC F DC Ack Out}
    {mid  : LayerSystem uM CostM Sm I OM EM EffM F DM Ack Out}
    {spec : LayerSystem uA CostA Sa I OA EA EffA F DA Ack Out}
    {b1 : CostBridge impl.costAlg mid.costAlg}
    {b2 : CostBridge mid.costAlg spec.costAlg}
    (remUnconditional : Bool)
    (hremUncond : remUnconditional = true → ∀ env histM i, A_rem.pred env histM i)
    (hadm : ∃ env i, A1.pred env [] i ∧ A_rem.pred env [] i)
    (hdisch : EnvDischarges A1 π1.effProj A_rem A2)
    (hmidInv : InvPreserved mid.contract)
    (h1 : RefinementJudgment p1 R1 π1 A1 impl mid b1)
    (h2 : RefinementJudgment p2 R2 π2 A2 mid spec b2) :
    RefinementJudgment
      (ContractProfile.compose p1 p2 remUnconditional)
      (relCompInv mid.contract.inv R1 R2)
      (π1.comp π2)
      (EnvAssumption.compose A1 π1.effProj A_rem hadm)
      impl spec (b1.comp b2) where
  init_sim := by
    intro _ sc hi
    obtain ⟨sm, hmi, hr1⟩ := h1.init_sim rfl sc hi
    have hmInv : mid.contract.inv sm := hmidInv.1 sm hmi
    obtain ⟨sa, hsi, hr2⟩ := h2.init_sim rfl sm hmi
    exact ⟨sa, hsi, sm, hmInv, hr1, hr2⟩
  dom_preserve := by
    intro _ env hist sc sa i ⟨hA1, hArem⟩ ⟨sm, hmInv, hr1, hr2⟩ hcInv hsInv hsDom
    have hA2 := hdisch env hist i hA1 hArem
    have hmDom := h2.dom_preserve rfl env (π1.projectEffs hist) sm sa i hA2 hr2 hmInv hsInv hsDom
    exact h1.dom_preserve rfl env hist sc sm i hA1 hr1 hcInv hmInv hmDom
  accept_preserve := by
    intro _ env hist sc sa i ⟨hA1, hArem⟩ ⟨sm, hmInv, hr1, hr2⟩ hcInv hsInv hsDom
    have hA2 := hdisch env hist i hA1 hArem
    have hmDom := h2.dom_preserve rfl env (π1.projectEffs hist) sm sa i hA2 hr2 hmInv hsInv hsDom
    exact (h1.accept_preserve rfl env hist sc sm i hA1 hr1 hcInv hmInv hmDom).trans
      (h2.accept_preserve rfl env (π1.projectEffs hist) sm sa i hA2 hr2 hmInv hsInv hsDom)
  step_sim := by
    intro _ _ env hist sc sa i sc' outC effsC ⟨hA1, hArem⟩ ⟨sm, hmInv, hr1, hr2⟩ hcInv hsInv hsDom hstep
    have hA2 := hdisch env hist i hA1 hArem
    have hmDom := h2.dom_preserve rfl env (π1.projectEffs hist) sm sa i hA2 hr2 hmInv hsInv hsDom
    obtain ⟨sm', hstepM, hr1'⟩ :=
      h1.step_sim rfl rfl env hist sc sm i sc' outC effsC hA1 hr1 hcInv hmInv hmDom hstep
    have hmInv' := hmidInv.2 sm i sm' (π1.mapOutcome outC) (π1.projectEffs effsC) hmInv hmDom hstepM
    obtain ⟨sa', hstepS, hr2'⟩ :=
      h2.step_sim rfl rfl env (π1.projectEffs hist) sm sa i sm'
        (π1.mapOutcome outC) (π1.projectEffs effsC) hA2 hr2 hmInv hsInv hsDom hstepM
    rw [← ObsMap.comp_mapOutcome π1 π2 outC, ← ObsMap.comp_projectEffs π1 π2 effsC] at hstepS
    exact ⟨sa', hstepS, sm', hmInv', hr1', hr2'⟩
  env_discipline := by
    intro hfalse env hist i
    change (p1.hasEnvAssumption || !remUnconditional) = false at hfalse
    have hp1 : p1.hasEnvAssumption = false := by
      cases hp : p1.hasEnvAssumption <;> simp [hp] at hfalse ⊢
    have hrem : remUnconditional = true := by
      cases hr : remUnconditional <;> simp [hp1, hr] at hfalse ⊢
    exact ⟨h1.env_discipline hp1 env hist i, hremUncond hrem env (π1.projectEffs hist) i⟩
  frame_law := by
    intro hfr
    change (p1.hasFraming && p2.hasFraming) = true at hfr
    have hp1 : p1.hasFraming = true := by
      cases h : p1.hasFraming <;> simp [h] at hfr ⊢
    have hp2 : p2.hasFraming = true := by
      cases h : p2.hasFraming <;> simp [hp1, h] at hfr ⊢
    exact FrameLaw.comp hdisch (h2.dom_preserve rfl) (h1.frame_law hp1) (h2.frame_law hp2)
  stutter_law := by
    intro hst
    change p1.hasHiddenWork = true at hst
    have hwf1 : WFStutter R1 impl mid := h1.stutter_law hst
    have hwf2 : WFStutter R2 mid spec := by
      cases hp2 : p2.hasHiddenWork with
      | true => exact h2.stutter_law hp2
      | false =>
        exact WFStutter.ofRankFn (· < ·) (fun _ => (0 : Nat)) Nat.lt_wfRel.wf
          (fun sm _ sm' _ hmInv _ hsil => False.elim (h2.stutter_discipline hp2 sm sm' hmInv hsil))
    exact WFStutter.comp hwf1 hwf2
  stutter_discipline := by
    intro hfalse
    change p1.hasHiddenWork = false at hfalse
    exact h1.stutter_discipline hfalse
  cost_law := by
    intro hco
    change (p1.hasCostBound && p2.hasCostBound) = true at hco
    have hp1 : p1.hasCostBound = true := by
      cases h : p1.hasCostBound <;> simp [h] at hco ⊢
    have hp2 : p2.hasCostBound = true := by
      cases h : p2.hasCostBound <;> simp [hp1, h] at hco ⊢
    exact CostBoundLaw.comp hdisch (h2.dom_preserve rfl) (h1.cost_law hp1) (h2.cost_law hp2)
  recovery_law := by
    intro hdu
    change (p1.hasDurability && p2.hasDurability) = true at hdu
    have hp1 : p1.hasDurability = true := by
      cases h : p1.hasDurability <;> simp [h] at hdu ⊢
    have hp2 : p2.hasDurability = true := by
      cases h : p2.hasDurability <;> simp [hp1, h] at hdu ⊢
    exact CrashRecoveryLaw.comp (h1.recovery_law hp1) (h2.recovery_law hp2)

/-- Full-discharge composition (`C → B → S`): when step 1's assumption `A1` directly
    discharges step 2's premise `A2` under projection `π1`, the composed judgment retains
    ONLY `A1` directly without wrapping an extra conjunction. -/
theorem compDischarged
    {uC uM uA : CostUnit}
    {CostC CostM CostA Sc Sm Sa I OC EC EffC OM EM EffM OA EA EffA F DC DM DA Ack Out Env : Type}
    {p1 p2 : ContractProfile}
    {R1 : Sc → Sm → Prop} {R2 : Sm → Sa → Prop}
    {π1 : ObsMap OC EC EffC OM EM EffM}
    {π2 : ObsMap OM EM EffM OA EA EffA}
    {A1 : EnvAssumption Env EffC I}
    {A2 : EnvAssumption Env EffM I}
    {impl : LayerSystem uC CostC Sc I OC EC EffC F DC Ack Out}
    {mid  : LayerSystem uM CostM Sm I OM EM EffM F DM Ack Out}
    {spec : LayerSystem uA CostA Sa I OA EA EffA F DA Ack Out}
    {b1 : CostBridge impl.costAlg mid.costAlg}
    {b2 : CostBridge mid.costAlg spec.costAlg}
    (hdisch : ∀ env hist i, A1.pred env hist i → A2.pred env (π1.projectEffs hist) i)
    (hmidInv : InvPreserved mid.contract)
    (h1 : RefinementJudgment p1 R1 π1 A1 impl mid b1)
    (h2 : RefinementJudgment p2 R2 π2 A2 mid spec b2) :
    RefinementJudgment
      (ContractProfile.compose p1 p2 true)
      (relCompInv mid.contract.inv R1 R2)
      (π1.comp π2)
      A1
      impl spec (b1.comp b2) := by
  obtain ⟨env0, i0, hA1_0⟩ := A1.admissible
  let A_triv : EnvAssumption Env EffM I := EnvAssumption.trivial env0 i0
  have hadm : ∃ env i, A1.pred env [] i ∧ A_triv.pred env [] i := ⟨env0, i0, hA1_0, trivial⟩
  have hcomp :=
    comp true (fun _ _ _ _ => trivial) hadm
      (fun env hist i hA1 _ => hdisch env hist i hA1)
      hmidInv h1 h2
  refine
    { init_sim := hcomp.init_sim
      dom_preserve := fun h env hist sc sa i hA1 =>
        hcomp.dom_preserve h env hist sc sa i ⟨hA1, trivial⟩
      accept_preserve := fun h env hist sc sa i hA1 =>
        hcomp.accept_preserve h env hist sc sa i ⟨hA1, trivial⟩
      step_sim := fun h1' h2' env hist sc sa i sc' outC effsC hA1 =>
        hcomp.step_sim h1' h2' env hist sc sa i sc' outC effsC ⟨hA1, trivial⟩
      env_discipline := fun hfalse env hist i => (hcomp.env_discipline hfalse env hist i).1
      frame_law := fun hfr =>
        let fl := hcomp.frame_law hfr
        ⟨fl.1, fun env hist sc sa i sc' outC effsC hA1 =>
          fl.2 env hist sc sa i sc' outC effsC ⟨hA1, trivial⟩⟩
      stutter_law := hcomp.stutter_law
      stutter_discipline := hcomp.stutter_discipline
      cost_law := fun hco env hist sc sa i hA1 =>
        hcomp.cost_law hco env hist sc sa i ⟨hA1, trivial⟩
      recovery_law := hcomp.recovery_law }

/-- Same-profile discharged composition (`C → B → S`): preserves the exact contract
    profile `profile` unchanged across arbitrary multi-step refinement chains! -/
theorem compSameProfile
    {uC uM uA : CostUnit}
    {CostC CostM CostA Sc Sm Sa I OC EC EffC OM EM EffM OA EA EffA F DC DM DA Ack Out Env : Type}
    {profile : ContractProfile}
    {R1 : Sc → Sm → Prop} {R2 : Sm → Sa → Prop}
    {π1 : ObsMap OC EC EffC OM EM EffM}
    {π2 : ObsMap OM EM EffM OA EA EffA}
    {A1 : EnvAssumption Env EffC I}
    {A2 : EnvAssumption Env EffM I}
    {impl : LayerSystem uC CostC Sc I OC EC EffC F DC Ack Out}
    {mid  : LayerSystem uM CostM Sm I OM EM EffM F DM Ack Out}
    {spec : LayerSystem uA CostA Sa I OA EA EffA F DA Ack Out}
    {b1 : CostBridge impl.costAlg mid.costAlg}
    {b2 : CostBridge mid.costAlg spec.costAlg}
    (hdisch : ∀ env hist i, A1.pred env hist i → A2.pred env (π1.projectEffs hist) i)
    (hmidInv : InvPreserved mid.contract)
    (h1 : RefinementJudgment profile R1 π1 A1 impl mid b1)
    (h2 : RefinementJudgment profile R2 π2 A2 mid spec b2) :
    RefinementJudgment profile
      (relCompInv mid.contract.inv R1 R2)
      (π1.comp π2)
      A1
      impl spec (b1.comp b2) := by
  have heq : ContractProfile.compose profile profile true = profile := by
    cases profile with
    | mk f h c e d =>
      simp [ContractProfile.compose]
  rw [← heq]
  exact compDischarged hdisch hmidInv h1 h2

/-! ============================================================================
    3. Preservation Under Compatible Framing, Conservation, Acceptance & Rejection
    ============================================================================ -/

/-- Compatible input-parameterized frame preservation under `RefinementJudgment`:
    if `spec` satisfies `InputFrameClosed spec.contract absFrame` and `concFrame`
    agrees with `absFrame` across `R`, every covered concrete step preserves `concFrame`. -/
theorem preserves_compatible_frame
    {uC uA : CostUnit} {CostC CostA Sc Sa I OC EC EffC OA EA EffA F DC DA Ack Out Env F' : Type}
    {profile : ContractProfile} {R : Sc → Sa → Prop} {π : ObsMap OC EC EffC OA EA EffA}
    {A : EnvAssumption Env EffC I}
    {impl : LayerSystem uC CostC Sc I OC EC EffC F DC Ack Out}
    {spec : LayerSystem uA CostA Sa I OA EA EffA F DA Ack Out}
    {costBridge : CostBridge impl.costAlg spec.costAlg}
    {concFrame : I → Sc → F'} {absFrame : I → Sa → F'}
    (hj : RefinementJudgment profile R π A impl spec costBridge)
    (hframe : InputFrameClosed spec.contract absFrame)
    (hcompat : ∀ sc sa i, R sc sa → concFrame i sc = absFrame i sa)
    {env : Env} {hist : List EffC} {sc sc' : Sc} {sa : Sa} {i : I}
    {outC : Outcome OC EC} {effsC : List EffC}
    (hA : A.pred env hist i) (hR : R sc sa)
    (hcInv : impl.contract.inv sc) (hsInv : spec.contract.inv sa)
    (hsDom : spec.contract.dom sa i)
    (hstep : impl.contract.step sc i sc' outC effsC) :
    concFrame i sc' = concFrame i sc := by
  obtain ⟨sa', hstepS, hR'⟩ :=
    hj.step_sim rfl rfl env hist sc sa i sc' outC effsC hA hR hcInv hsInv hsDom hstep
  rw [hcompat sc' sa' i hR',
      hframe sa i sa' (π.mapOutcome outC) (π.projectEffs effsC) hsInv hsDom hstepS,
      ← hcompat sc sa i hR]

/-- Compatible state-only frame preservation under `RefinementJudgment`. -/
theorem preserves_compatible_state_frame
    {uC uA : CostUnit} {CostC CostA Sc Sa I OC EC EffC OA EA EffA F DC DA Ack Out Env F' : Type}
    {profile : ContractProfile} {R : Sc → Sa → Prop} {π : ObsMap OC EC EffC OA EA EffA}
    {A : EnvAssumption Env EffC I}
    {impl : LayerSystem uC CostC Sc I OC EC EffC F DC Ack Out}
    {spec : LayerSystem uA CostA Sa I OA EA EffA F DA Ack Out}
    {costBridge : CostBridge impl.costAlg spec.costAlg}
    {concFrame : Sc → F'} {absFrame : Sa → F'}
    (hj : RefinementJudgment profile R π A impl spec costBridge)
    (hframe : FrameClosed spec.contract absFrame)
    (hcompat : ∀ sc sa, R sc sa → concFrame sc = absFrame sa)
    {env : Env} {hist : List EffC} {sc sc' : Sc} {sa : Sa} {i : I}
    {outC : Outcome OC EC} {effsC : List EffC}
    (hA : A.pred env hist i) (hR : R sc sa)
    (hcInv : impl.contract.inv sc) (hsInv : spec.contract.inv sa)
    (hsDom : spec.contract.dom sa i)
    (hstep : impl.contract.step sc i sc' outC effsC) :
    concFrame sc' = concFrame sc :=
  hj.preserves_compatible_frame (frameClosed_to_inputFrameClosed hframe)
    (fun sc sa _ hr => hcompat sc sa hr) hA hR hcInv hsInv hsDom hstep

/-- Exact mathematical conservation (`Conserves`) transfer across `RefinementJudgment`. -/
theorem preserves_conserves
    {uC uA : CostUnit} {CostC CostA Sc Sa I OC EC EffC OA EA EffA F DC DA Ack Out Env : Type}
    {profile : ContractProfile} {R : Sc → Sa → Prop} {π : ObsMap OC EC EffC OA EA EffA}
    {A : EnvAssumption Env EffC I}
    {impl : LayerSystem uC CostC Sc I OC EC EffC F DC Ack Out}
    {spec : LayerSystem uA CostA Sa I OA EA EffA F DA Ack Out}
    {costBridge : CostBridge impl.costAlg spec.costAlg}
    {concMeas : Sc → Int} {absMeas : Sa → Int}
    (hj : RefinementJudgment profile R π A impl spec costBridge)
    (hcons : Conserves absMeas spec.contract)
    (hcompat : ∀ sc sa, R sc sa → concMeas sc = absMeas sa)
    {env : Env} {hist : List EffC} {sc sc' : Sc} {sa : Sa} {i : I}
    {outC : Outcome OC EC} {effsC : List EffC}
    (hA : A.pred env hist i) (hR : R sc sa)
    (hcInv : impl.contract.inv sc) (hsInv : spec.contract.inv sa)
    (hsDom : spec.contract.dom sa i)
    (hstep : impl.contract.step sc i sc' outC effsC) :
    concMeas sc' = concMeas sc :=
  hj.preserves_compatible_state_frame hcons hcompat hA hR hcInv hsInv hsDom hstep

/-- Conservation-with-delta (`ConservesWithDelta`) transfer across `RefinementJudgment`
    and observation projection `π`. -/
theorem preserves_conservesWithDelta
    {uC uA : CostUnit} {CostC CostA Sc Sa I OC EC EffC OA EA EffA F DC DA Ack Out Env : Type}
    {profile : ContractProfile} {R : Sc → Sa → Prop} {π : ObsMap OC EC EffC OA EA EffA}
    {A : EnvAssumption Env EffC I}
    {impl : LayerSystem uC CostC Sc I OC EC EffC F DC Ack Out}
    {spec : LayerSystem uA CostA Sa I OA EA EffA F DA Ack Out}
    {costBridge : CostBridge impl.costAlg spec.costAlg}
    {concMeas : Sc → Int} {absMeas : Sa → Int}
    {concDelta : Sc → I → Outcome OC EC → Int}
    {absDelta : Sa → I → Outcome OA EA → Int}
    (hj : RefinementJudgment profile R π A impl spec costBridge)
    (hcons : ConservesWithDelta absMeas absDelta spec.contract)
    (hmeasCompat : ∀ sc sa, R sc sa → concMeas sc = absMeas sa)
    (hdeltaCompat : ∀ sc sa i outC, R sc sa →
      concDelta sc i outC = absDelta sa i (π.mapOutcome outC))
    {env : Env} {hist : List EffC} {sc sc' : Sc} {sa : Sa} {i : I}
    {outC : Outcome OC EC} {effsC : List EffC}
    (hA : A.pred env hist i) (hR : R sc sa)
    (hcInv : impl.contract.inv sc) (hsInv : spec.contract.inv sa)
    (hsDom : spec.contract.dom sa i)
    (hstep : impl.contract.step sc i sc' outC effsC) :
    concMeas sc' = concMeas sc + concDelta sc i outC := by
  obtain ⟨sa', hstepS, hR'⟩ :=
    hj.step_sim rfl rfl env hist sc sa i sc' outC effsC hA hR hcInv hsInv hsDom hstep
  rw [hmeasCompat sc' sa' hR', hmeasCompat sc sa hR, hdeltaCompat sc sa i outC hR]
  exact hcons sa i sa' (π.mapOutcome outC) (π.projectEffs effsC) hsInv hsDom hstepS

/-- Two-sided acceptance (`AcceptIffLaw`) transfer across `RefinementJudgment` and `π`. -/
theorem preserves_acceptIff
    {uC uA : CostUnit} {CostC CostA Sc Sa I OC EC EffC OA EA EffA F DC DA Ack Out Env : Type}
    {profile : ContractProfile} {R : Sc → Sa → Prop} {π : ObsMap OC EC EffC OA EA EffA}
    {A : EnvAssumption Env EffC I}
    {impl : LayerSystem uC CostC Sc I OC EC EffC F DC Ack Out}
    {spec : LayerSystem uA CostA Sa I OA EA EffA F DA Ack Out}
    {costBridge : CostBridge impl.costAlg spec.costAlg}
    (hj : RefinementJudgment profile R π A impl spec costBridge)
    (hacc : AcceptIffLaw spec.contract)
    {env : Env} {hist : List EffC} {sc sc' : Sc} {sa : Sa} {i : I}
    {outC : Outcome OC EC} {effsC : List EffC}
    (hA : A.pred env hist i) (hR : R sc sa)
    (hcInv : impl.contract.inv sc) (hsInv : spec.contract.inv sa)
    (hsDom : spec.contract.dom sa i)
    (hstep : impl.contract.step sc i sc' outC effsC) :
    outC.isOk = true ↔ impl.contract.accept sc i := by
  obtain ⟨sa', hstepS, _⟩ :=
    hj.step_sim rfl rfl env hist sc sa i sc' outC effsC hA hR hcInv hsInv hsDom hstep
  have hpol : (π.mapOutcome outC).isOk = outC.isOk := π.mapOutcome_isOk outC
  rw [← hpol]
  exact (hacc sa i sa' (π.mapOutcome outC) (π.projectEffs effsC) hsInv hsDom hstepS).trans
    (hj.accept_preserve rfl env hist sc sa i hA hR hcInv hsInv hsDom).symm

/-- Rejection preservation transfer across `RefinementJudgment` and `π`:
    concrete rejection preserves `R sc' sa` and emits zero projected visible effects. -/
theorem preserves_reject
    {uC uA : CostUnit} {CostC CostA Sc Sa I OC EC EffC OA EA EffA F DC DA Ack Out Env : Type}
    {profile : ContractProfile} {R : Sc → Sa → Prop} {π : ObsMap OC EC EffC OA EA EffA}
    {A : EnvAssumption Env EffC I}
    {impl : LayerSystem uC CostC Sc I OC EC EffC F DC Ack Out}
    {spec : LayerSystem uA CostA Sa I OA EA EffA F DA Ack Out}
    {costBridge : CostBridge impl.costAlg spec.costAlg}
    (hj : RefinementJudgment profile R π A impl spec costBridge)
    (hrej : RejectPreservesLaw spec.contract)
    {env : Env} {hist : List EffC} {sc sc' : Sc} {sa : Sa} {i : I}
    {eC : EC} {effsC : List EffC}
    (hA : A.pred env hist i) (hR : R sc sa)
    (hcInv : impl.contract.inv sc) (hsInv : spec.contract.inv sa)
    (hsDom : spec.contract.dom sa i)
    (hstep : impl.contract.step sc i sc' (.reject eC) effsC) :
    R sc' sa ∧ π.projectEffs effsC = [] := by
  obtain ⟨sa', hstepS, hR'⟩ :=
    hj.step_sim rfl rfl env hist sc sa i sc' (.reject eC) effsC hA hR hcInv hsInv hsDom hstep
  obtain ⟨rfl, heffs⟩ :=
    hrej sa i sa' (π.mapErr eC) (π.projectEffs effsC) hsInv hsDom hstepS
  exact ⟨hR', heffs⟩

/-- Lift a `RefinementJudgment` to enable `hasFraming = true` whenever `spec` satisfies
    `InputFrameClosed` on `spec.frameOf` and `impl.frameOf` agrees with `spec.frameOf` across `R`. -/
theorem withFraming
    {uC uA : CostUnit} {CostC CostA Sc Sa I OC EC EffC OA EA EffA F DC DA Ack Out Env : Type}
    {profile : ContractProfile} {R : Sc → Sa → Prop} {π : ObsMap OC EC EffC OA EA EffA}
    {A : EnvAssumption Env EffC I}
    {impl : LayerSystem uC CostC Sc I OC EC EffC F DC Ack Out}
    {spec : LayerSystem uA CostA Sa I OA EA EffA F DA Ack Out}
    {costBridge : CostBridge impl.costAlg spec.costAlg}
    (hj : RefinementJudgment profile R π A impl spec costBridge)
    (hspecFrame : InputFrameClosed spec.contract spec.frameOf)
    (hcompat : ∀ sc sa i, R sc sa → impl.frameOf i sc = spec.frameOf i sa) :
    RefinementJudgment { profile with hasFraming := true } R π A impl spec costBridge where
  init_sim := hj.init_sim
  dom_preserve := hj.dom_preserve
  accept_preserve := hj.accept_preserve
  step_sim := hj.step_sim
  env_discipline := hj.env_discipline
  frame_law := fun _ =>
    ⟨fun sc sa i hr _ _ => hcompat sc sa i hr,
     fun _ _ _ _ _ _ _ _ hA hR hcInv hsInv hsDom hstep =>
       hj.preserves_compatible_frame hspecFrame hcompat hA hR hcInv hsInv hsDom hstep⟩
  stutter_law := hj.stutter_law
  stutter_discipline := hj.stutter_discipline
  cost_law := hj.cost_law
  recovery_law := hj.recovery_law

/-- Post-recovery continuation theorem on `RefinementJudgment` with `hasDurability = true`:
    after any legal concrete crash cut and recovery, subsequent concrete steps continue
    to simulate `spec` from the corresponding recovered abstract crash cut. -/
theorem continue_after_recovery
    {uC uA : CostUnit} {CostC CostA Sc Sa I OC EC EffC OA EA EffA F DC DA Ack Out Env : Type}
    {profile : ContractProfile} {R : Sc → Sa → Prop} {π : ObsMap OC EC EffC OA EA EffA}
    {A : EnvAssumption Env EffC I}
    {impl : LayerSystem uC CostC Sc I OC EC EffC F DC Ack Out}
    {spec : LayerSystem uA CostA Sa I OA EA EffA F DA Ack Out}
    {costBridge : CostBridge impl.costAlg spec.costAlg}
    (hj : RefinementJudgment profile R π A impl spec costBridge)
    (hdur : profile.hasDurability = true)
    {env : Env} {hist : List EffC} {sc scNext : Sc} {sa : Sa} {dC : DC} {i : I}
    {outC : Outcome OC EC} {effsC : List EffC}
    (hA : A.pred env hist i) (hR : R sc sa)
    (hcInv : impl.contract.inv sc) (hsInv : spec.contract.inv sa)
    (hcut : impl.durable.crashCut sc dC)
    (hdomAfter : ∀ dA, spec.durable.crashCut sa dA →
      spec.contract.inv (spec.durable.recover dA) →
      R (impl.durable.recover dC) (spec.durable.recover dA) →
      spec.contract.dom (spec.durable.recover dA) i)
    (hstep : impl.contract.step (impl.durable.recover dC) i scNext outC effsC) :
    ∃ dA saNext,
      spec.durable.crashCut sa dA ∧
      spec.contract.inv (spec.durable.recover dA) ∧
      R (impl.durable.recover dC) (spec.durable.recover dA) ∧
      spec.contract.step (spec.durable.recover dA) i saNext
        (π.mapOutcome outC) (π.projectEffs effsC) ∧
      R scNext saNext := by
  obtain ⟨dA, hcutA, hcInv', hsInv', hR', _, _, _, _⟩ :=
    (hj.recovery_law hdur).recover_sim sc sa dC hR hcInv hsInv hcut
  have hdom' := hdomAfter dA hcutA hsInv' hR'
  obtain ⟨saNext, hstepA, hRNext⟩ :=
    hj.step_sim rfl rfl env hist (impl.durable.recover dC) (spec.durable.recover dA)
      i scNext outC effsC hA hR' hcInv' hsInv' hdom' hstep
  exact ⟨dA, saNext, hcutA, hsInv', hR', hstepA, hRNext⟩

end RefinementJudgment

/-! ============================================================================
    4. Identity & Composition of `TotalRefinementJudgment`
    ============================================================================ -/

namespace TotalRefinementJudgment

/-- Identity law for `TotalRefinementJudgment`. -/
theorem refl
    {u : CostUnit} {Cost S I O E Eff F D Ack Out Env : Type}
    (profile : ContractProfile)
    (A : EnvAssumption Env Eff I)
    (sys : LayerSystem u Cost S I O E Eff F D Ack Out)
    (hwf : WellFormedContract sys.contract)
    (henv : profile.hasEnvAssumption = false → ∀ env hist i, A.pred env hist i)
    (hframe : profile.hasFraming = true → InputFrameClosed sys.contract sys.frameOf)
    (hstutter : profile.hasHiddenWork = false → ∀ s s', sys.contract.inv s → ¬ sys.silent s s')
    (hdur : profile.hasDurability = true →
      (∀ s, sys.contract.inv s → sys.durable.crashCut s (sys.durable.durableOf s)) ∧
      (∀ s d, sys.contract.inv s → sys.durable.crashCut s d → sys.contract.inv (sys.durable.recover d)) ∧
      (∀ s d, sys.contract.inv s → sys.durable.crashCut s d →
        sys.durable.ackOf (sys.durable.recover d) = sys.durable.ackOf s ∧
        sys.durable.outboxOf (sys.durable.recover d) = sys.durable.outboxOf s)) :
    TotalRefinementJudgment profile Eq (ObsMap.id O E Eff) A sys sys (CostBridge.id sys.costAlg) :=
  ⟨hwf, RefinementJudgment.refl profile A sys henv hframe hstutter hdur⟩

/-- General composition of `TotalRefinementJudgment` (automatically extracting
    `InvPreserved mid.contract` from `h2.1.1`). -/
theorem comp
    {uC uM uA : CostUnit}
    {CostC CostM CostA Sc Sm Sa I OC EC EffC OM EM EffM OA EA EffA F DC DM DA Ack Out Env : Type}
    {p1 p2 : ContractProfile}
    {R1 : Sc → Sm → Prop} {R2 : Sm → Sa → Prop}
    {π1 : ObsMap OC EC EffC OM EM EffM}
    {π2 : ObsMap OM EM EffM OA EA EffA}
    {A1 : EnvAssumption Env EffC I}
    {A_rem A2 : EnvAssumption Env EffM I}
    {impl : LayerSystem uC CostC Sc I OC EC EffC F DC Ack Out}
    {mid  : LayerSystem uM CostM Sm I OM EM EffM F DM Ack Out}
    {spec : LayerSystem uA CostA Sa I OA EA EffA F DA Ack Out}
    {b1 : CostBridge impl.costAlg mid.costAlg}
    {b2 : CostBridge mid.costAlg spec.costAlg}
    (remUnconditional : Bool)
    (hremUncond : remUnconditional = true → ∀ env histM i, A_rem.pred env histM i)
    (hadm : ∃ env i, A1.pred env [] i ∧ A_rem.pred env [] i)
    (hdisch : EnvDischarges A1 π1.effProj A_rem A2)
    (h1 : TotalRefinementJudgment p1 R1 π1 A1 impl mid b1)
    (h2 : TotalRefinementJudgment p2 R2 π2 A2 mid spec b2) :
    TotalRefinementJudgment
      (ContractProfile.compose p1 p2 remUnconditional)
      (relCompInv mid.contract.inv R1 R2)
      (π1.comp π2)
      (EnvAssumption.compose A1 π1.effProj A_rem hadm)
      impl spec (b1.comp b2) :=
  ⟨h1.1, RefinementJudgment.comp remUnconditional hremUncond hadm hdisch h2.1.1 h1.2 h2.2⟩

/-- Full-discharge composition of `TotalRefinementJudgment`. -/
theorem compDischarged
    {uC uM uA : CostUnit}
    {CostC CostM CostA Sc Sm Sa I OC EC EffC OM EM EffM OA EA EffA F DC DM DA Ack Out Env : Type}
    {p1 p2 : ContractProfile}
    {R1 : Sc → Sm → Prop} {R2 : Sm → Sa → Prop}
    {π1 : ObsMap OC EC EffC OM EM EffM}
    {π2 : ObsMap OM EM EffM OA EA EffA}
    {A1 : EnvAssumption Env EffC I}
    {A2 : EnvAssumption Env EffM I}
    {impl : LayerSystem uC CostC Sc I OC EC EffC F DC Ack Out}
    {mid  : LayerSystem uM CostM Sm I OM EM EffM F DM Ack Out}
    {spec : LayerSystem uA CostA Sa I OA EA EffA F DA Ack Out}
    {b1 : CostBridge impl.costAlg mid.costAlg}
    {b2 : CostBridge mid.costAlg spec.costAlg}
    (hdisch : ∀ env hist i, A1.pred env hist i → A2.pred env (π1.projectEffs hist) i)
    (h1 : TotalRefinementJudgment p1 R1 π1 A1 impl mid b1)
    (h2 : TotalRefinementJudgment p2 R2 π2 A2 mid spec b2) :
    TotalRefinementJudgment
      (ContractProfile.compose p1 p2 true)
      (relCompInv mid.contract.inv R1 R2)
      (π1.comp π2)
      A1
      impl spec (b1.comp b2) :=
  ⟨h1.1, RefinementJudgment.compDischarged hdisch h2.1.1 h1.2 h2.2⟩

/-- Same-profile discharged composition of `TotalRefinementJudgment` preserving `profile`. -/
theorem compSameProfile
    {uC uM uA : CostUnit}
    {CostC CostM CostA Sc Sm Sa I OC EC EffC OM EM EffM OA EA EffA F DC DM DA Ack Out Env : Type}
    {profile : ContractProfile}
    {R1 : Sc → Sm → Prop} {R2 : Sm → Sa → Prop}
    {π1 : ObsMap OC EC EffC OM EM EffM}
    {π2 : ObsMap OM EM EffM OA EA EffA}
    {A1 : EnvAssumption Env EffC I}
    {A2 : EnvAssumption Env EffM I}
    {impl : LayerSystem uC CostC Sc I OC EC EffC F DC Ack Out}
    {mid  : LayerSystem uM CostM Sm I OM EM EffM F DM Ack Out}
    {spec : LayerSystem uA CostA Sa I OA EA EffA F DA Ack Out}
    {b1 : CostBridge impl.costAlg mid.costAlg}
    {b2 : CostBridge mid.costAlg spec.costAlg}
    (hdisch : ∀ env hist i, A1.pred env hist i → A2.pred env (π1.projectEffs hist) i)
    (h1 : TotalRefinementJudgment profile R1 π1 A1 impl mid b1)
    (h2 : TotalRefinementJudgment profile R2 π2 A2 mid spec b2) :
    TotalRefinementJudgment profile
      (relCompInv mid.contract.inv R1 R2)
      (π1.comp π2)
      A1
      impl spec (b1.comp b2) :=
  ⟨h1.1, RefinementJudgment.compSameProfile hdisch h2.1.1 h1.2 h2.2⟩

end TotalRefinementJudgment

end WrelaCore.Refinement
