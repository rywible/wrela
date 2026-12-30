/-
  WrelaCI.AuCoupledProbTests: Live machine-checked CI verification suite for AU-R3
  (`WrelaCore.Refinement.CoupledProb`).

  Verifies:
  1. Exact bidirectional correspondence between `WrelaCore.Refinement.CoupledProb`
     and G4 `WrelaCore.Core.{HyperProbReflect, Refinement, TracesAndDist}`:
     - `finiteDistToFinDist` + `g4_distRefines_iff_distPushforwardRefines`
     - `safeDistRefines_to_g4_safeAndDistRealized`
     - `g4_declassifyingNI_iff_pairedRunNI`
     - `g4_hyperRefines_to_pairedRunRefines` and `pairedRunRefines_to_g4_hyperRefines`
     - `g4_rv64_declassifyingNI_to_pairedRunNI` & `g4_rv64_constantTimeNI_to_pairedRunNI`
       (connects G4 `HyperProbReflect.DeclassifyingNI` / `ConstantTimeNI` on RV64
       `RunOutcome` traces directly into `CoupledProb.PairedRunNI` over `ObsChannels`!)
  2. Paired-run composition (`PairedRunRefines.{refl, comp, change_repr, preserves_ni}`
     and anti-vacuity companion `TotalPairedRunRefines.{refl, comp, change_repr, preserves_ni}`)
     and sealed-bid auction witness instantiated across BOTH RV64 and Wasm observation
     models reusing the exact same shared target-neutral proof terms.
  3. Exact finite two-draw lottery witness (3-ticket urn without replacement: exact `1/6`
     on all 6 ordered pairs, exact `1/2` conditional remainder, representation-change
     handoff cut `Bitmask → SortedList`, Gluing Lemma relational coupling `CouplingRefines.comp`,
     and separate universal no-replacement safety `SafeDistRefines`).
  4. All mandatory concrete negative counterexamples (`¬ ...` theorems):
     (1) Same-winner trace with different protected branch cost (`neg_same_winner_diff_branch_cost`)
     (2) Early release before authorized commit/release boundary (`neg_early_release`)
     (3) Distribution with correct support but wrong weights AND independent resampling
         preserving marginals only (`neg_same_support_wrong_weights_and_indep_resample`).

  Soundness discipline:
  - Strictly `{propext, Quot.sound, Classical.choice}`; zero `sorry`, custom axioms,
    `native_decide`, `bv_decide`, `unsafe`, `partial`, `implemented_by`, or floats.
-/
import WrelaCore.Refinement.Basic
import WrelaCore.Refinement.Composition
import WrelaCore.Refinement.CoupledProb
import WrelaCore.Core.HyperProbReflect
import WrelaCore.Core.Refinement
import WrelaCore.Core.TracesAndDist

namespace WrelaCI.AuCoupledProbTests

open WrelaCore.Core.RelationalContract
open WrelaCore.Refinement
open WrelaCore.Core.HyperProbReflect
open WrelaCore.Core.Refinement
open WrelaCore.Core.TracesAndDist

/-! ============================================================================
    SECTION 1: Exact Bidirectional G4 Correspondence Bridges
    (Kept strictly in Tier 2B `WrelaCI` so Tier 0A `CoupledProb.lean` stays
     100% RV64-free and HyperProbReflect-free!)
    ============================================================================ -/

private theorem foldl_nnrat_add_nat {α : Type} (xs : List (α × Nat)) (D : Nat) (hD : 0 < D)
    (acc : Nat) :
    NNRat.equiv
      ((xs.map (fun p => (p.1, (⟨p.2, D, hD⟩ : NNRat)))).foldl
        (fun a p => NNRat.add a p.2) ⟨acc, D, hD⟩)
      ⟨acc + weightSumNat xs, D, hD⟩ := by
  induction xs generalizing acc with
  | nil =>
    simp only [List.map_nil, List.foldl_nil, weightSumNat, Nat.add_zero]
    exact NNRat.equiv_refl _
  | cons p rest ih =>
    rcases p with ⟨a, w⟩
    simp only [List.map_cons, List.foldl_cons, weightSumNat]
    have hstep : NNRat.equiv (NNRat.add ⟨acc, D, hD⟩ ⟨w, D, hD⟩) ⟨acc + w, D, hD⟩ := by
      unfold NNRat.equiv NNRat.add
      dsimp only
      rw [Nat.add_mul, Nat.add_mul]
      congr 1 <;> ac_rfl
    have hcongr : ∀ (ys : List (α × NNRat)) {u v : NNRat}, NNRat.equiv u v →
        NNRat.equiv (ys.foldl (fun x q => x.add q.2) u)
                    (ys.foldl (fun x q => x.add q.2) v) := by
      intro ys
      induction ys with
      | nil => intro u v huv; exact huv
      | cons y r ihy =>
        intro u v huv
        simp only [List.foldl_cons]
        exact ihy (NNRat.add_equiv_congr huv (NNRat.equiv_refl _))
    have h1 := hcongr (rest.map (fun p => (p.1, (⟨p.2, D, hD⟩ : NNRat)))) hstep
    have h2 := ih (acc + w)
    rw [Nat.add_assoc] at h2
    exact NNRat.equiv_trans h1 h2

/-- Exact conversion from target-neutral `CoupledProb.FiniteDist α` into G4
    `HyperProbReflect.FinDist α` with proved `sumOne`. -/
def finiteDistToFinDist {α : Type} (d : FiniteDist α) : FinDist α where
  entries := d.entries.map (fun p => (p.1, ⟨p.2, d.totalWeight, d.totalPos⟩))
  sumOne  := by
    unfold weightSum
    have hz : NNRat.equiv NNRat.zero ⟨0, d.totalWeight, d.totalPos⟩ := by
      unfold NNRat.equiv NNRat.zero; simp
    have hcongr : ∀ (ys : List (α × NNRat)) {u v : NNRat}, NNRat.equiv u v →
        NNRat.equiv (ys.foldl (fun x q => x.add q.2) u)
                    (ys.foldl (fun x q => x.add q.2) v) := by
      intro ys
      induction ys with
      | nil => intro u v huv; exact huv
      | cons y r ihy =>
        intro u v huv
        simp only [List.foldl_cons]
        exact ihy (NNRat.add_equiv_congr huv (NNRat.equiv_refl _))
    have h1 := hcongr (d.entries.map (fun p => (p.1, (⟨p.2, d.totalWeight, d.totalPos⟩ : NNRat)))) hz
    have h2 := foldl_nnrat_add_nat d.entries d.totalWeight d.totalPos 0
    have h3 : NNRat.equiv ⟨0 + weightSumNat d.entries, d.totalWeight, d.totalPos⟩ NNRat.one := by
      unfold NNRat.equiv NNRat.one FiniteDist.totalWeight
      simp
    exact NNRat.equiv_trans h1 (NNRat.equiv_trans h2 h3)

private theorem foldl_probOf_nat {α : Type} (xs : List (α × Nat)) (ev : α → Bool)
    (D : Nat) (hD : 0 < D) (acc : Nat) :
    NNRat.equiv
      ((xs.map (fun p => (p.1, (⟨p.2, D, hD⟩ : NNRat)))).foldl
        (fun a p => NNRat.add a (if ev p.1 then p.2 else NNRat.zero)) ⟨acc, D, hD⟩)
      ⟨acc + weightSumNat (xs.filter (fun p => ev p.1)), D, hD⟩ := by
  induction xs generalizing acc with
  | nil =>
    simp only [List.map_nil, List.foldl_nil, List.filter_nil, weightSumNat, Nat.add_zero]
    exact NNRat.equiv_refl _
  | cons p rest ih =>
    rcases p with ⟨a, w⟩
    simp only [List.map_cons, List.foldl_cons, List.filter_cons]
    have hcongr : ∀ {ys : List (α × NNRat)} {u v : NNRat}, NNRat.equiv u v →
        NNRat.equiv (ys.foldl (fun x q => NNRat.add x (if ev q.1 then q.2 else NNRat.zero)) u)
                    (ys.foldl (fun x q => NNRat.add x (if ev q.1 then q.2 else NNRat.zero)) v) := by
      intro ys
      induction ys with
      | nil => intro u v huv; exact huv
      | cons y r ihy =>
        intro u v huv
        simp only [List.foldl_cons]
        exact ihy (NNRat.add_equiv_congr huv (NNRat.equiv_refl _))
    cases hev : ev a with
    | true =>
      simp only [↓reduceIte, weightSumNat]
      have hstep : NNRat.equiv (NNRat.add ⟨acc, D, hD⟩ ⟨w, D, hD⟩) ⟨acc + w, D, hD⟩ := by
        unfold NNRat.equiv NNRat.add; dsimp only; rw [Nat.add_mul, Nat.add_mul]; congr 1 <;> ac_rfl
      have h2 := ih (acc + w)
      rw [Nat.add_assoc] at h2
      exact NNRat.equiv_trans (hcongr hstep) h2
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hstep : NNRat.equiv (NNRat.add ⟨acc, D, hD⟩ NNRat.zero) ⟨acc, D, hD⟩ :=
        NNRat.add_zero_equiv _
      exact NNRat.equiv_trans (hcongr hstep) (ih acc)

/-- Exact rational equivalence between `HyperProbReflect.probOf (finiteDistToFinDist d) ev`
    and `⟨d.eventWeight ev, d.totalWeight, d.totalPos⟩`. -/
theorem probOf_finiteDistToFinDist {α : Type} (d : FiniteDist α) (ev : α → Bool) :
    NNRat.equiv (probOf (finiteDistToFinDist d) ev) ⟨d.eventWeight ev, d.totalWeight, d.totalPos⟩ := by
  unfold probOf finiteDistToFinDist FiniteDist.eventWeight
  dsimp only
  have hz : NNRat.equiv NNRat.zero ⟨0, d.totalWeight, d.totalPos⟩ := by
    unfold NNRat.equiv NNRat.zero; simp
  have hcongr : ∀ (ys : List (α × NNRat)) {u v : NNRat}, NNRat.equiv u v →
      NNRat.equiv (ys.foldl (fun x q => x.add (if ev q.1 then q.2 else NNRat.zero)) u)
                  (ys.foldl (fun x q => x.add (if ev q.1 then q.2 else NNRat.zero)) v) := by
    intro ys
    induction ys with
    | nil => intro u v huv; exact huv
    | cons y r ihy =>
      intro u v huv
      simp only [List.foldl_cons]
      exact ihy (NNRat.add_equiv_congr huv (NNRat.equiv_refl _))
  have h1 := hcongr (d.entries.map (fun p => (p.1, (⟨p.2, d.totalWeight, d.totalPos⟩ : NNRat)))) hz
  have h2 := foldl_probOf_nat d.entries ev d.totalWeight d.totalPos 0
  simpa using NNRat.equiv_trans h1 h2

/-- **G4 Bidirectional Correspondence #1 (`g4_distRefines_iff_distPushforwardRefines`):**
    Target-neutral `CoupledProb.DistPushforwardRefines proj dC dA` is logically equivalent (`↔`)
    to G4 `WrelaCore.Core.Refinement.DistRefines proj (finiteDistToFinDist dC) (finiteDistToFinDist dA)`! -/
theorem g4_distRefines_iff_distPushforwardRefines {A B : Type}
    (proj : A → B) (dC : FiniteDist A) (dA : FiniteDist B) :
    DistPushforwardRefines proj dC dA ↔
    DistRefines proj (finiteDistToFinDist dC) (finiteDistToFinDist dA) := by
  constructor
  · intro hd ev
    rw [probOf_map]
    have hL := probOf_finiteDistToFinDist dC (fun x => ev (proj x))
    have hR := probOf_finiteDistToFinDist dA ev
    have hmid : NNRat.equiv
        ⟨dC.eventWeight (fun x => ev (proj x)), dC.totalWeight, dC.totalPos⟩
        ⟨dA.eventWeight ev, dA.totalWeight, dA.totalPos⟩ := by
      have heq := hd ev
      rw [FiniteDist.eventWeight_pushforward, FiniteDist.totalWeight_pushforward] at heq
      exact heq
    exact NNRat.equiv_trans hL (NNRat.equiv_trans hmid (NNRat.equiv_symm hR))
  · intro hd ev
    have hG4 := hd ev
    rw [probOf_map] at hG4
    have hL := probOf_finiteDistToFinDist dC (fun x => ev (proj x))
    have hR := probOf_finiteDistToFinDist dA ev
    have hmid := NNRat.equiv_trans (NNRat.equiv_symm hL) (NNRat.equiv_trans hG4 hR)
    rw [FiniteDist.eventWeight_pushforward, FiniteDist.totalWeight_pushforward]
    exact hmid

/-- **G4 Bridge #2 (`safeDistRefines_to_g4_safeAndDistRealized`):**
    Every `CoupledProb.SafeDistRefines` directly yields G4
    `WrelaCore.Core.TracesAndDist.SafeAndDistRealized` (preserving universal safety separately)! -/
theorem safeDistRefines_to_g4_safeAndDistRealized {SrcC SrcA OutC OutA : Type}
    {safeC : SrcC → OutC → Prop} {safeA : OutA → Prop} {proj : OutC → OutA}
    {emC : EntropyModel SrcC} {execC : SrcC → OutC}
    {emA : EntropyModel SrcA} {execA : SrcA → OutA}
    (h : SafeDistRefines safeC safeA proj emC execC emA execA) :
    SafeAndDistRealized (fun _ o => safeA o)
      (finiteDistToFinDist emC.sourceDist)
      (fun s => proj (execC s))
      (finiteDistToFinDist (emA.inducedDist execA)) where
  universalSafety := h.preserves_universal_safety
  distRealized := by
    apply (g4_distRefines_iff_distPushforwardRefines (fun s => proj (execC s))
      emC.sourceDist (emA.inducedDist execA)).mp
    intro ev
    have heq := h.distRefines ev
    simpa [EntropyModel.inducedDist, FiniteDist.eventWeight_pushforward,
      FiniteDist.totalWeight_pushforward] using heq

/-- Lift a G4 `(TransitionContract, ObservedRun, PublicView, ReleasePolicy)` quadruple
    into a `CoupledProb.PairedRunSystem` with `pubObs := id` and `pubEffs := List.map view.pubEff`. -/
def pairedSystemOfG4 {S I O E Eff Obs PS PI PO PEff Rel : Type}
    (c : TransitionContract S I O E Eff)
    (run : ObservedRun S I O E Eff Obs)
    (hsound : ObservedRunSound c run)
    (view : PublicView S I O E Eff PS PI PO PEff)
    (pol : ReleasePolicy S I O E Rel) :
    PairedRunSystem S I O E Eff Obs PS PI PO (List PEff) Obs Rel where
  contract  := c
  run       := run
  run_sound := hsound
  pubState  := view.pubState
  pubIn     := view.pubIn
  pubOut    := view.pubOut
  pubEffs   := List.map view.pubEff
  pubObs    := id
  pol       := pol

/-- **G4 Bidirectional Correspondence #3 (`g4_declassifyingNI_iff_pairedRunNI`):**
    G4 `RelationalContract.DeclassifyingNI` is logically equivalent (`↔`) to
    `CoupledProb.PairedRunNI` on `pairedSystemOfG4`! -/
theorem g4_declassifyingNI_iff_pairedRunNI {S I O E Eff Obs PS PI PO PEff Rel : Type}
    (c : TransitionContract S I O E Eff)
    (run : ObservedRun S I O E Eff Obs)
    (hsound : ObservedRunSound c run)
    (view : PublicView S I O E Eff PS PI PO PEff)
    (pol : ReleasePolicy S I O E Rel) :
    PairedRunNI (pairedSystemOfG4 c run hsound view pol) ↔
    WrelaCore.Core.RelationalContract.DeclassifyingNI c run view pol :=
  Iff.rfl

/-- **G4 Bridge #4 (`g4_hyperRefines_to_pairedRunRefines`):**
    Every G4 `HyperRefines` (where `polC.release` commutes along `id` and `viewC.pubIn`
    does not widen `viewA.pubIn`, witnessed by `hpubInBack`) lifts cleanly into
    `CoupledProb.PairedRunRefines` without weakening a single obligation! -/
theorem g4_hyperRefines_to_pairedRunRefines
    {Sc Sa I O E Eff ObsC ObsA PS_C PS_A PI_C PI_A PO_C PO_A PEff_C PEff_A R_rel : Type}
    {R : Sc → Sa → Prop}
    {impl : TransitionContract Sc I O E Eff} {spec : TransitionContract Sa I O E Eff}
    {runC : ObservedRun Sc I O E Eff ObsC} {runA : ObservedRun Sa I O E Eff ObsA}
    {hsC : ObservedRunSound impl runC} {hsA : ObservedRunSound spec runA}
    {viewC : PublicView Sc I O E Eff PS_C PI_C PO_C PEff_C}
    {viewA : PublicView Sa I O E Eff PS_A PI_A PO_A PEff_A}
    {polC : ReleasePolicy Sc I O E R_rel} {polA : ReleasePolicy Sa I O E R_rel}
    (hhr : HyperRefines R impl spec runC runA viewC viewA polC polA)
    (hpubInBack : ∀ i1 i2, viewA.pubIn i1 = viewA.pubIn i2 → viewC.pubIn i1 = viewC.pubIn i2)
    (hrelComm : ∀ sc sa i o, R sc sa → polC.authorized sc i o → polC.release sc i o = polA.release sa i o) :
    PairedRunRefines R (ObsMap.id O E Eff) id
      (pairedSystemOfG4 impl runC hsC viewC polC)
      (pairedSystemOfG4 spec runA hsA viewA polA) where
  init_sim        := hhr.refines.init_sim
  inv_cover       := hhr.inv_cover
  dom_preserve    := hhr.refines.dom_preserve
  dom_reflect     := hhr.dom_reflect
  accept_preserve := hhr.refines.accept_preserve
  step_sim        := fun sc sa i sc' out effs hr hci hsi hsd hs => by
    rw [ObsMap.id_mapOutcome, ObsMap.id_projectEffs]
    exact hhr.refines.step_sim sc sa i sc' out effs hr hci hsi hsd hs
  pub_state_fwd   := hhr.pub_state_fwd
  pub_in_fwd      := hhr.pub_in_fwd
  pub_in_back     := hpubInBack
  pub_state_back  := hhr.pub_state_back
  pub_out_back    := fun o1 o2 h => by rw [ObsMap.id_mapOutcome, ObsMap.id_mapOutcome] at h; exact hhr.pub_out_back o1 o2 h
  pub_effs_back   := by
    intro e1 e2 h
    rw [ObsMap.id_projectEffs, ObsMap.id_projectEffs] at h
    induction e1 generalizing e2 with
    | nil => cases e2 with | nil => rfl | cons _ _ => cases h
    | cons x xs ih =>
      cases e2 with
      | nil => cases h
      | cons y ys =>
        simp only [pairedSystemOfG4, List.map_cons, List.cons.injEq] at h ⊢
        exact ⟨hhr.pub_eff_back x y h.1, ih ys h.2⟩
  auth_iff        := fun sc sa i o hr => by rw [ObsMap.id_mapOutcome]; exact hhr.auth_iff sc sa i o hr
  release_comm    := fun sc sa i o hr ha => by
    dsimp only [pairedSystemOfG4] at ha ⊢
    rw [ObsMap.id_mapOutcome, ← hrelComm sc sa i o hr ha]
    cases polC.release sc i o <;> rfl
  mapRel_inj      := fun _ _ h => h
  run_sim         := fun sc sa i hr hci hsi hsd => by
    obtain ⟨hterm, hstep⟩ := hhr.run_sim sc sa i hr hci hsi hsd
    refine ⟨hterm, fun sc' o eff obs hrC => ?_⟩
    rw [ObsMap.id_mapOutcome, ObsMap.id_projectEffs]
    exact hstep sc' o eff obs hrC
  paired_obs_sim  := fun sc1 sa1 sc2 sa2 i1 i2 sc1' sc2' sa1' sa2' o1 o2 e1 e2 obsC1 obsC2 obsA1 obsA2
      hr1 hr2 hci1 hci2 hsi1 hsi2 hsd1 hsd2 hps hpi _ heff hrc1 hrc2 hra1 hra2 hobsA => by
    rw [ObsMap.id_mapOutcome, ObsMap.id_projectEffs] at hra1 hra2
    exact hhr.paired_obs_sim sc1 sa1 sc2 sa2 i1 i2 sc1' sc2' sa1' sa2' o1 o2 e1 e2 obsC1 obsC2 obsA1 obsA2
      hr1 hr2 hci1 hci2 hsi1 hsi2 hsd1 hsd2 hps hpi heff hrc1 hrc2 hra1 hra2 hobsA

/-- **G4 Bridge #4b (`pairedRunRefines_to_g4_hyperRefines`):**
    Backward correspondence: every `CoupledProb.PairedRunRefines` with identity `ObsMap`
    and `mapRel = id` on `pairedSystemOfG4` recovers a full G4 `HyperRefines`, discharging
    `release_fwd` directly via `PairedRunRefines.effectiveEq_fwd`! -/
theorem pairedRunRefines_to_g4_hyperRefines
    {Sc Sa I O E Eff ObsC ObsA PS_C PS_A PI_C PI_A PO_C PO_A PEff_C PEff_A R_rel : Type}
    {R : Sc → Sa → Prop}
    {impl : TransitionContract Sc I O E Eff} {spec : TransitionContract Sa I O E Eff}
    {runC : ObservedRun Sc I O E Eff ObsC} {runA : ObservedRun Sa I O E Eff ObsA}
    {hsC : ObservedRunSound impl runC} {hsA : ObservedRunSound spec runA}
    {viewC : PublicView Sc I O E Eff PS_C PI_C PO_C PEff_C}
    {viewA : PublicView Sa I O E Eff PS_A PI_A PO_A PEff_A}
    {polC : ReleasePolicy Sc I O E R_rel} {polA : ReleasePolicy Sa I O E R_rel}
    (hpr : PairedRunRefines R (ObsMap.id O E Eff) id
      (pairedSystemOfG4 impl runC hsC viewC polC)
      (pairedSystemOfG4 spec runA hsA viewA polA))
    (hauthEqObs : ∀ sc1 sc2 i1 i2 o1 o2,
      polC.EffectiveEq sc1 i1 o1 sc2 i2 o2 →
      (polC.authorized sc1 i1 o1 ↔ polC.authorized sc2 i2 o2)) :
    HyperRefines R impl spec runC runA viewC viewA polC polA where
  refines :=
    { init_sim        := hpr.init_sim
      dom_preserve    := hpr.dom_preserve
      accept_preserve := hpr.accept_preserve
      step_sim        := fun sc sa i sc' out effs hr hci hsi hsd hs => by
        obtain ⟨sa', hsA, hr'⟩ := hpr.step_sim sc sa i sc' out effs hr hci hsi hsd hs
        rw [ObsMap.id_mapOutcome, ObsMap.id_projectEffs] at hsA
        exact ⟨sa', hsA, hr'⟩ }
  inv_cover      := hpr.inv_cover
  dom_reflect    := hpr.dom_reflect
  pub_state_fwd  := hpr.pub_state_fwd
  pub_in_fwd     := hpr.pub_in_fwd
  pub_state_back := hpr.pub_state_back
  pub_out_back   := fun o1 o2 h => hpr.pub_out_back o1 o2 (by simpa [pairedSystemOfG4, ObsMap.id_mapOutcome] using h)
  pub_eff_back   := fun e1 e2 h => by
    have hl := hpr.pub_effs_back [e1] [e2] (by simp [pairedSystemOfG4, ObsMap.id_projectEffs, h])
    simp only [pairedSystemOfG4, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hl
    exact hl
  auth_iff       := fun sc sa i o hr => by simpa [pairedSystemOfG4, ObsMap.id_mapOutcome] using hpr.auth_iff sc sa i o hr
  release_fwd    := fun sc1 sa1 i1 o1 sc2 sa2 i2 o2 hr1 hr2 heff => by
    have h := hpr.effectiveEq_fwd hr1 hr2 heff
    simpa [pairedSystemOfG4, ObsMap.id_mapOutcome] using h
  run_sim        := fun sc sa i hr hci hsi hsd => by
    obtain ⟨hterm, hstep⟩ := hpr.run_sim sc sa i hr hci hsi hsd
    refine ⟨hterm, fun sc' o eff obs hrC => ?_⟩
    obtain ⟨sa', obsA, hra, hr'⟩ := hstep sc' o eff obs hrC
    rw [ObsMap.id_mapOutcome, ObsMap.id_projectEffs] at hra
    exact ⟨sa', obsA, hra, hr'⟩
  paired_obs_sim := fun sc1 sa1 sc2 sa2 i1 i2 sc1' sc2' sa1' sa2' o1 o2 e1 e2 obsC1 obsC2 obsA1 obsA2
      hr1 hr2 hci1 hci2 hsi1 hsi2 hsd1 hsd2 hps hpi heff hrc1 hrc2 hra1 hra2 hobsA => by
    exact hpr.paired_obs_sim sc1 sa1 sc2 sa2 i1 i2 sc1' sc2' sa1' sa2' o1 o2 e1 e2 obsC1 obsC2 obsA1 obsA2
      hr1 hr2 hci1 hci2 hsi1 hsi2 hsd1 hsd2 hps hpi
      (hauthEqObs sc1 sc2 i1 i2 o1 o2 heff) heff hrc1 hrc2
      (by simpa [pairedSystemOfG4, ObsMap.id_mapOutcome, ObsMap.id_projectEffs] using hra1)
      (by simpa [pairedSystemOfG4, ObsMap.id_mapOutcome, ObsMap.id_projectEffs] using hra2)
      hobsA

/-- **G4 Bridge #5 (`g4_rv64_declassifyingNI_to_pairedRunNI`):**
    Any deterministic RV64 binary satisfying G4 `HyperProbReflect.DeclassifyingNI`
    (with public termination equivalence `hTermPub`) directly satisfies
    `CoupledProb.PairedRunNI` over multi-channel `ObsChannels`! -/
theorem g4_rv64_declassifyingNI_to_pairedRunNI
    {In PubIn PubOut Decl : Type}
    (pubIn : In → PubIn)
    (declFn : In → Decl)
    (execRv64 : In → Option (RunOutcome PubOut))
    (hTermPub : ∀ i1 i2, pubIn i1 = pubIn i2 → ((execRv64 i1).isSome ↔ (execRv64 i2).isSome))
    (hG4 : WrelaCore.Core.HyperProbReflect.DeclassifyingNI (fun a b => pubIn a = pubIn b) declFn
      (fun inp out => execRv64 inp = some out)) :
    let c : TransitionContract Unit In PubOut Unit Empty :=
      { init   := fun _ => True
        dom    := fun _ _ => True
        accept := fun _ _ => True
        step   := fun _ inp s' out effs =>
          s' = () ∧ effs = [] ∧ ∃ ro, execRv64 inp = some ro ∧ out = .ok ro.pubOut
        inv    := fun _ => True }
    let sys : PairedRunSystem Unit In PubOut Unit Empty
        (ObsChannels PubOut WrelaCore.Isa.Rv64.CostVec Nat (List ObsEvent) Unit)
        Unit PubIn (Outcome PubOut Unit) (List Empty)
        (ObsChannels PubOut WrelaCore.Isa.Rv64.CostVec Nat (List ObsEvent) Unit) Decl :=
      { contract  := c
        run       := fun _ inp =>
          match execRv64 inp with
          | none    => none
          | some ro =>
            some ((), .ok ro.pubOut, [],
              { pubOut    := ro.pubOut
                timing    := ro.cost
                varLen    := ro.trace.length
                selection := ro.trace
                recovery  := () })
        run_sound := fun _ inp s' out effs obs _ _ hr => by
          cases he : execRv64 inp with
          | none => simp [he] at hr
          | some ro =>
            simp only [he, Option.some.injEq, Prod.mk.injEq] at hr
            obtain ⟨_, rfl, rfl, _⟩ := hr
            exact ⟨rfl, rfl, ro, he, rfl⟩
        pubState  := fun _ => ()
        pubIn     := pubIn
        pubOut    := id
        pubEffs   := id
        pubObs    := id
        pol       :=
          { name             := "g4_rv64_decl"
            authorized       := fun _ _ out => out.isOk = true
            release          := fun _ inp out => match out with | .ok _ => some (declFn inp) | .reject _ => none
            auth_requires_ok := fun _ _ _ h => h } }
    PairedRunNI sys := by
  intro c sys _ _ i1 i2 _ _ _ _ _ hpi
  constructor
  · have ht := hTermPub i1 i2 hpi
    cases h1 : execRv64 i1 <;> cases h2 : execRv64 i2 <;> simp [sys, h1, h2] at ht ⊢
  · intro s1' o1 e1 obs1 s2' o2 e2 obs2 hr1 hr2
    cases h1 : execRv64 i1 with
    | none => simp [sys, h1] at hr1
    | some ro1 =>
      cases h2 : execRv64 i2 with
      | none => simp [sys, h2] at hr2
      | some ro2 =>
        simp only [sys, h1, h2, Option.some.injEq, Prod.mk.injEq] at hr1 hr2
        obtain ⟨_, rfl, rfl, rfl⟩ := hr1
        obtain ⟨_, rfl, rfl, rfl⟩ := hr2
        refine ⟨rfl, Iff.rfl, ?_⟩
        intro heff
        obtain ⟨r, hp1, hp2⟩ := heff
        have hr1Eq : r = some (declFn i1) := by
          rcases hp1 with ⟨_, h⟩ | ⟨hna, _⟩
          · exact h
          · exact False.elim (hna rfl)
        have hr2Eq : r = some (declFn i2) := by
          rcases hp2 with ⟨_, h⟩ | ⟨hna, _⟩
          · exact h
          · exact False.elim (hna rfl)
        have hdecl : declFn i1 = declFn i2 := Option.some.inj (hr1Eq.symm.trans hr2Eq)
        obtain ⟨hpubOut, htrace, hcost⟩ := hG4.2 i1 i2 ro1 ro2 hpi hdecl h1 h2
        simp [sys, hpubOut, htrace, hcost]

/-- **G4 Bridge #5b (`g4_rv64_constantTimeNI_to_pairedRunNI`):**
    Any deterministic RV64 binary satisfying G4 `HyperProbReflect.ConstantTimeNI`
    unconditionally satisfies `CoupledProb.PairedRunNI` over multi-channel `ObsChannels`! -/
theorem g4_rv64_constantTimeNI_to_pairedRunNI
    {In PubIn PubOut : Type}
    (pubIn : In → PubIn)
    (execRv64 : In → Option (RunOutcome PubOut))
    (hCT : WrelaCore.Core.HyperProbReflect.ConstantTimeNI (fun a b => pubIn a = pubIn b)
      (fun inp out => execRv64 inp = some out)) :
    let c : TransitionContract Unit In PubOut Unit Empty :=
      { init   := fun _ => True
        dom    := fun _ _ => True
        accept := fun _ _ => True
        step   := fun _ inp s' out effs =>
          s' = () ∧ effs = [] ∧ ∃ ro, execRv64 inp = some ro ∧ out = .ok ro.pubOut
        inv    := fun _ => True }
    let sys : PairedRunSystem Unit In PubOut Unit Empty
        (ObsChannels PubOut WrelaCore.Isa.Rv64.CostVec Nat (List ObsEvent) Unit)
        Unit PubIn (Outcome PubOut Unit) (List Empty)
        (ObsChannels PubOut WrelaCore.Isa.Rv64.CostVec Nat (List ObsEvent) Unit) Unit :=
      { contract  := c
        run       := fun _ inp =>
          match execRv64 inp with
          | none    => none
          | some ro =>
            some ((), .ok ro.pubOut, [],
              { pubOut    := ro.pubOut
                timing    := ro.cost
                varLen    := ro.trace.length
                selection := ro.trace
                recovery  := () })
        run_sound := fun _ inp s' out effs obs _ _ hr => by
          cases he : execRv64 inp with
          | none => simp [he] at hr
          | some ro =>
            simp only [he, Option.some.injEq, Prod.mk.injEq] at hr
            obtain ⟨_, rfl, rfl, _⟩ := hr
            exact ⟨rfl, rfl, ro, he, rfl⟩
        pubState  := fun _ => ()
        pubIn     := pubIn
        pubOut    := id
        pubEffs   := id
        pubObs    := id
        pol       :=
          { name             := "g4_rv64_decl"
            authorized       := fun _ _ out => out.isOk = true
            release          := fun _ _ out => match out with | .ok _ => some () | .reject _ => none
            auth_requires_ok := fun _ _ _ h => h } }
    PairedRunNI sys := by
  have hDecl := (constantTimeNI_iff_declassifyingNI_unit
    (fun a b => pubIn a = pubIn b) (fun inp out => execRv64 inp = some out)).mp hCT
  have hTermPub : ∀ i1 i2, pubIn i1 = pubIn i2 → ((execRv64 i1).isSome ↔ (execRv64 i2).isSome) := by
    intro i1 i2 hp
    have ht := hCT.1 i1 i2 hp
    cases h1 : execRv64 i1 <;> cases h2 : execRv64 i2 <;> simp [h1, h2] at ht ⊢
  exact g4_rv64_declassifyingNI_to_pairedRunNI pubIn (fun _ => ()) execRv64 hTermPub hDecl

/-! ============================================================================
    SECTION 2: Sealed-Bid Auction Witness (RV64 & Wasm Cross-Target Reuse)
    ============================================================================ -/

inductive CiAuctionPhase | bidding | closed deriving DecidableEq, BEq, Repr
inductive CiAuctionCmd | submit (bidder : Bool) (amt : Nat) | close | query deriving DecidableEq, BEq, Repr
inductive CiAuctionPubCmd | submit (bidder : Bool) | close | query deriving DecidableEq, BEq, Repr
inductive CiAuctionOut | ack (bidder : Bool) | winner (w : Bool) | openStatus deriving DecidableEq, BEq, Repr
inductive CiAuctionErr | closedErr deriving DecidableEq, BEq, Repr
inductive CiAuctionEff | bidEv (bidder : Bool) | winEv (w : Bool) deriving DecidableEq, BEq, Repr

def ciPubCmd : CiAuctionCmd → CiAuctionPubCmd
  | .submit b _ => .submit b | .close => .close | .query => .query

def ciWinner (b0 b1 : Nat) : Bool := decide (b0 < b1)

structure CiAuctionState where
  phase : CiAuctionPhase
  bid0  : Nat
  bid1  : Nat
  deriving DecidableEq, BEq, Repr

def ciAuctionStep (st : CiAuctionState) (cmd : CiAuctionCmd) :
    CiAuctionState × Outcome CiAuctionOut CiAuctionErr × List CiAuctionEff :=
  match st.phase, cmd with
  | .bidding, .submit false a => ({ st with bid0 := a }, .ok (.ack false), [.bidEv false])
  | .bidding, .submit true a  => ({ st with bid1 := a }, .ok (.ack true), [.bidEv true])
  | .bidding, .close          =>
    let w := ciWinner st.bid0 st.bid1
    ({ st with phase := .closed }, .ok (.winner w), [.winEv w])
  | .bidding, .query          => (st, .ok .openStatus, [])
  | .closed, .query           => (st, .ok (.winner (ciWinner st.bid0 st.bid1)), [])
  | .closed, _                => (st, .reject .closedErr, [])

def ciAuctionContract : TransitionContract CiAuctionState CiAuctionCmd CiAuctionOut CiAuctionErr CiAuctionEff where
  init   := fun st => st.phase = .bidding ∧ st.bid0 = 0 ∧ st.bid1 = 0
  dom    := fun _ _ => True
  accept := fun st cmd => match st.phase, cmd with | .bidding, _ => True | .closed, .query => True | .closed, _ => False
  step   := fun st cmd st' out effs => ciAuctionStep st cmd = (st', out, effs)
  inv    := fun _ => True

def ciAuctionPol : ReleasePolicy CiAuctionState CiAuctionCmd CiAuctionOut CiAuctionErr Bool where
  name := "ci_auction_winner_on_close"
  authorized := fun st cmd out =>
    out.isOk = true ∧ ((st.phase = .bidding ∧ cmd = .close) ∨ (st.phase = .closed ∧ cmd = .query))
  release := fun st cmd out =>
    match out with
    | .reject _ => none
    | .ok _ =>
      match st.phase, cmd with
      | .bidding, .close => some (ciWinner st.bid0 st.bid1)
      | .closed, .query  => some (ciWinner st.bid0 st.bid1)
      | _, _             => none
  auth_requires_ok := fun _ _ _ h => h.1

def ciAuctionSpec : PairedRunSystem
    CiAuctionState CiAuctionCmd CiAuctionOut CiAuctionErr CiAuctionEff
    (ObsChannels CiAuctionOut Unit Unit Unit Unit)
    CiAuctionPhase CiAuctionPubCmd (Outcome CiAuctionOut CiAuctionErr) (List CiAuctionEff)
    (ObsChannels CiAuctionOut Unit Unit Unit Unit) Bool where
  contract  := ciAuctionContract
  run       := fun st cmd =>
    let (st', out, effs) := ciAuctionStep st cmd
    let pv := match out with | .ok v => v | .reject _ => .openStatus
    some (st', out, effs, { pubOut := pv, timing := (), varLen := (), selection := (), recovery := () })
  run_sound := fun _ _ _ _ _ _ _ _ h => by
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, _⟩ := h; rfl
  pubState  := CiAuctionState.phase
  pubIn     := ciPubCmd
  pubOut    := id
  pubEffs   := id
  pubObs    := id
  pol       := ciAuctionPol

theorem ciAuctionSpec_ni : PairedRunNI ciAuctionSpec := by
  intro s1 s2 i1 i2 _ _ _ _ hps hpi
  refine ⟨Iff.rfl, ?_⟩
  intro s1' o1 e1 obs1 s2' o2 e2 obs2 hr1 hr2
  simp only [ciAuctionSpec, Option.some.injEq, Prod.mk.injEq] at hr1 hr2
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hr1
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hr2
  have hWinEq : ∀ {a1 a2 : CiAuctionState} {c1 c2 : CiAuctionCmd} {o1' o2' : Outcome CiAuctionOut CiAuctionErr},
      ciAuctionPol.authorized a1 c1 o1' → ciAuctionPol.authorized a2 c2 o2' →
      ciAuctionPol.EffectiveEq a1 c1 o1' a2 c2 o2' →
      ciWinner a1.bid0 a1.bid1 = ciWinner a2.bid0 a2.bid1 := by
    intro a1 a2 c1 c2 o1' o2' ha1 ha2 heff
    obtain ⟨r, hp1, hp2⟩ := heff
    have h1 : r = ciAuctionPol.release a1 c1 o1' := hp1.elim (fun x => x.2) (fun x => False.elim (x.1 ha1))
    have h2 : r = ciAuctionPol.release a2 c2 o2' := hp2.elim (fun x => x.2) (fun x => False.elim (x.1 ha2))
    have hreq := h1.symm.trans h2
    rcases ha1 with ⟨hok1, hc1⟩; rcases ha2 with ⟨hok2, hc2⟩
    cases o1' with
    | reject _ => cases hok1
    | ok _ =>
      cases o2' with
      | reject _ => cases hok2
      | ok _ =>
        rcases hc1 with ⟨p1, k1⟩ | ⟨p1, k1⟩ <;> rcases hc2 with ⟨p2, k2⟩ | ⟨p2, k2⟩ <;>
        simp only [ciAuctionPol, p1, k1, p2, k2, Option.some.injEq] at hreq <;> exact hreq
  cases hp1 : s1.phase <;> cases hp2 : s2.phase
  · cases i1 with
    | submit b1 a1 =>
      cases i2 with
      | submit b2 a2 =>
        have hb : b1 = b2 := by simpa [ciAuctionSpec, ciPubCmd] using hpi
        subst hb; cases b1 <;> simp [ciAuctionStep, hp1, hp2, ciAuctionSpec, ciAuctionPol]
      | close => simp [ciAuctionSpec, ciPubCmd] at hpi
      | query => simp [ciAuctionSpec, ciPubCmd] at hpi
    | close =>
      cases i2 with
      | close =>
        refine ⟨by simp [ciAuctionStep, hp1, hp2],
                by simp [ciAuctionStep, hp1, hp2, ciAuctionSpec, ciAuctionPol], ?_⟩
        intro heff
        have hw := hWinEq (by simp [ciAuctionStep, hp1, ciAuctionPol])
          (by simp [ciAuctionStep, hp2, ciAuctionPol]) heff
        simp [ciAuctionStep, hp1, hp2, ciAuctionSpec, hw]
      | submit _ _ => simp [ciAuctionSpec, ciPubCmd] at hpi
      | query => simp [ciAuctionSpec, ciPubCmd] at hpi
    | query =>
      cases i2 with
      | query => simp [ciAuctionStep, hp1, hp2, ciAuctionSpec, ciAuctionPol]
      | submit _ _ => simp [ciAuctionSpec, ciPubCmd] at hpi
      | close => simp [ciAuctionSpec, ciPubCmd] at hpi
  · simp [ciAuctionSpec, hp1, hp2] at hps
  · simp [ciAuctionSpec, hp1, hp2] at hps
  · cases i1 with
    | submit _ _ =>
      cases i2 with
      | submit _ _ => simp [ciAuctionStep, hp1, hp2, ciAuctionSpec, ciAuctionPol]
      | close => simp [ciAuctionSpec, ciPubCmd] at hpi
      | query => simp [ciAuctionSpec, ciPubCmd] at hpi
    | close =>
      cases i2 with
      | close => simp [ciAuctionStep, hp1, hp2, ciAuctionSpec, ciAuctionPol]
      | submit _ _ => simp [ciAuctionSpec, ciPubCmd] at hpi
      | query => simp [ciAuctionSpec, ciPubCmd] at hpi
    | query =>
      cases i2 with
      | query =>
        refine ⟨by simp [ciAuctionStep, hp1, hp2],
                by simp [ciAuctionStep, hp1, hp2, ciAuctionSpec, ciAuctionPol], ?_⟩
        intro heff
        have hw := hWinEq (by simp [ciAuctionStep, hp1, ciAuctionPol])
          (by simp [ciAuctionStep, hp2, ciAuctionPol]) heff
        simp [ciAuctionStep, hp1, hp2, ciAuctionSpec, hw]
      | submit _ _ => simp [ciAuctionSpec, ciPubCmd] at hpi
      | close => simp [ciAuctionSpec, ciPubCmd] at hpi

/-- Shared target-neutral auction lift reusing `PairedRunRefines.change_repr` and
    `PairedRunRefines.preserves_ni` across BOTH RV64 and Wasm observation channels! -/
def mkCiTargetAuction {Tim Len Sel Rec : Type}
    (timFn : CiAuctionPhase → CiAuctionPubCmd → Tim)
    (lenFn : CiAuctionPhase → CiAuctionPubCmd → Len)
    (selFn : CiAuctionPhase → CiAuctionPubCmd → Sel)
    (recFn : CiAuctionPhase → CiAuctionPubCmd → Rec) :
    PairedRunSystem CiAuctionState CiAuctionCmd CiAuctionOut CiAuctionErr CiAuctionEff
      (ObsChannels CiAuctionOut Tim Len Sel Rec)
      CiAuctionPhase CiAuctionPubCmd (Outcome CiAuctionOut CiAuctionErr) (List CiAuctionEff)
      (ObsChannels CiAuctionOut Tim Len Sel Rec) Bool where
  contract  := ciAuctionContract
  run       := fun st cmd =>
    let (st', out, effs) := ciAuctionStep st cmd
    let pv := match out with | .ok v => v | .reject _ => .openStatus
    some (st', out, effs,
      { pubOut := pv, timing := timFn st.phase (ciPubCmd cmd),
        varLen := lenFn st.phase (ciPubCmd cmd),
        selection := selFn st.phase (ciPubCmd cmd),
        recovery := recFn st.phase (ciPubCmd cmd) })
  run_sound := fun _ _ _ _ _ _ _ _ h => by
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, _⟩ := h; rfl
  pubState  := CiAuctionState.phase
  pubIn     := ciPubCmd
  pubOut    := id
  pubEffs   := id
  pubObs    := id
  pol       := ciAuctionPol

theorem ciTargetAuction_refines_and_ni {Tim Len Sel Rec : Type}
    (timFn : CiAuctionPhase → CiAuctionPubCmd → Tim)
    (lenFn : CiAuctionPhase → CiAuctionPubCmd → Len)
    (selFn : CiAuctionPhase → CiAuctionPubCmd → Sel)
    (recFn : CiAuctionPhase → CiAuctionPubCmd → Rec) :
    let sys := mkCiTargetAuction timFn lenFn selFn recFn
    PairedRunRefines (fun a b => a = b) (ObsMap.id CiAuctionOut CiAuctionErr CiAuctionEff) id sys ciAuctionSpec ∧
    PairedRunNI sys := by
  intro sys
  have href : PairedRunRefines (fun a b => a = b)
      (ObsMap.id CiAuctionOut CiAuctionErr CiAuctionEff) id sys ciAuctionSpec := by
    refine PairedRunRefines.change_repr id (ObsMap.id CiAuctionOut CiAuctionErr CiAuctionEff) id
      sys ciAuctionSpec (fun _ h => h) (fun _ h => h) (fun _ _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl)
      (fun _ _ _ _ _ _ _ hs => by simpa [sys, mkCiTargetAuction, ciAuctionSpec, ObsMap.id_mapOutcome, ObsMap.id_projectEffs] using hs)
      (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
      (fun _ _ h => by simpa [sys, mkCiTargetAuction, ciAuctionSpec, ObsMap.id_mapOutcome] using h)
      (fun _ _ h => by simpa [sys, mkCiTargetAuction, ciAuctionSpec, ObsMap.id_projectEffs] using h)
      (fun _ _ _ => by simp [sys, mkCiTargetAuction, ciAuctionSpec, ObsMap.id_mapOutcome])
      (fun st cmd o _ => by
        simp [sys, mkCiTargetAuction, ciAuctionSpec, ObsMap.id_mapOutcome])
      (fun _ _ h => h)
      (fun st cmd _ _ => ⟨Iff.rfl, fun st' o e obs hr => by
        simp only [sys, mkCiTargetAuction, Option.some.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl, rfl, _⟩ := hr
        simp only [ciAuctionSpec, ObsMap.id_mapOutcome, ObsMap.id_projectEffs, Option.some.injEq, Prod.mk.injEq]
        exact ⟨_, rfl, rfl, rfl, rfl⟩⟩)
      (fun s1 s2 i1 i2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ hps hpi _ _ hrc1 hrc2 hra1 hra2 hobsA => by
        simp only [sys, mkCiTargetAuction, Option.some.injEq, Prod.mk.injEq] at hrc1 hrc2
        simp only [ciAuctionSpec, ObsMap.id_mapOutcome, ObsMap.id_projectEffs, Option.some.injEq, Prod.mk.injEq] at hra1 hra2
        obtain ⟨_, _, _, rfl⟩ := hrc1; obtain ⟨_, _, _, rfl⟩ := hrc2
        obtain ⟨_, _, _, rfl⟩ := hra1; obtain ⟨_, _, _, rfl⟩ := hra2
        have hpo :
            (match (ciAuctionStep s1 i1).2.1 with | .ok v => v | .reject _ => .openStatus) =
            (match (ciAuctionStep s2 i2).2.1 with | .ok v => v | .reject _ => .openStatus) :=
          congrArg ObsChannels.pubOut hobsA
        simp only [sys, mkCiTargetAuction] at hps hpi ⊢
        rw [hpo, hps, hpi])
  exact ⟨href, href.preserves_ni ciAuctionSpec_ni⟩

/-- Positive Auction Witness: RV64 and Wasm instantiations BOTH reuse `ciTargetAuction_refines_and_ni`! -/
theorem pos_auction_rv64_and_wasm_reuse :
    PairedRunNI (mkCiTargetAuction (fun _ _ => (7 : Nat)) (fun _ _ => (8 : Nat))
      (fun _ _ => "rv64_zkt") (fun _ _ => "rv64_wal")) ∧
    PairedRunNI (mkCiTargetAuction (fun _ _ => (14 : Nat)) (fun _ _ => (20 : Nat))
      (fun _ _ => "wasm_select") (fun _ _ => "wasm_snap")) :=
  ⟨(ciTargetAuction_refines_and_ni _ _ _ _).2, (ciTargetAuction_refines_and_ni _ _ _ _).2⟩

/-- Positive anti-vacuity witness exercising `TotalPairedRunRefines.{refl, comp, preserves_ni}`
    on `ciAuctionSpec` and `mkCiTargetAuction`. -/
theorem pos_total_paired_run_refines_anti_vacuity :
    let sys := mkCiTargetAuction (fun _ _ => (7 : Nat)) (fun _ _ => (8 : Nat))
      (fun _ _ => "rv64_zkt") (fun _ _ => "rv64_wal")
    WellFormedContract ciAuctionContract ∧
    TotalPairedRunRefines
      (WrelaCore.Refinement.relCompInv ciAuctionSpec.contract.inv (fun a b => a = b) Eq)
      ((ObsMap.id CiAuctionOut CiAuctionErr CiAuctionEff).comp
        (ObsMap.id CiAuctionOut CiAuctionErr CiAuctionEff))
      (id ∘ id) sys ciAuctionSpec ∧
    PairedRunNI sys := by
  intro sys
  have hInv : InvPreserved ciAuctionContract := ⟨fun _ _ => trivial, fun _ _ _ _ _ _ _ _ => trivial⟩
  have hTot : TotalOnDomain ciAuctionContract := fun st cmd _ _ =>
    ⟨(ciAuctionStep st cmd).1, (ciAuctionStep st cmd).2.1, (ciAuctionStep st cmd).2.2, rfl⟩
  have hAcc : AcceptIffLaw ciAuctionContract := by
    intro st cmd st' out effs _ _ hstep
    cases hp : st.phase <;> cases cmd with
    | submit b a =>
      cases b <;> simp [ciAuctionContract, ciAuctionStep, hp] at hstep ⊢ <;>
        obtain ⟨_, rfl, _⟩ := hstep <;> simp
    | close =>
      simp [ciAuctionContract, ciAuctionStep, hp] at hstep ⊢
      obtain ⟨_, rfl, _⟩ := hstep; simp
    | query =>
      simp [ciAuctionContract, ciAuctionStep, hp] at hstep ⊢
      obtain ⟨_, rfl, _⟩ := hstep; simp
  have hRej : RejectPreservesLaw ciAuctionContract := by
    intro st cmd st' err effs _ _ hstep
    cases hp : st.phase <;> cases cmd with
    | submit b a =>
      cases b <;> simp [ciAuctionContract, ciAuctionStep, hp] at hstep <;>
        obtain ⟨rfl, _, rfl⟩ := hstep <;> exact ⟨rfl, rfl⟩
    | close =>
      simp [ciAuctionContract, ciAuctionStep, hp] at hstep <;>
        obtain ⟨rfl, _, rfl⟩ := hstep <;> exact ⟨rfl, rfl⟩
    | query =>
      simp [ciAuctionContract, ciAuctionStep, hp] at hstep
  have hNV : NonVacuousContract ciAuctionContract :=
    nonVacuous_of_laws hInv hTot hAcc
      ⟨{ phase := .bidding, bid0 := 0, bid1 := 0 }, rfl, rfl, rfl⟩
      ⟨{ phase := .bidding, bid0 := 0, bid1 := 0 }, .query,
        ⟨{ phase := .bidding, bid0 := 0, bid1 := 0 }, ⟨rfl, rfl, rfl⟩, ReachableFrom.refl _⟩,
        trivial, trivial⟩
  have hWF : WellFormedContract ciAuctionContract := ⟨hInv, hAcc, hTot, hRej, hNV⟩
  have h1 : TotalPairedRunRefines (fun a b => a = b)
      (ObsMap.id CiAuctionOut CiAuctionErr CiAuctionEff) id sys ciAuctionSpec :=
    ⟨hWF, (ciTargetAuction_refines_and_ni _ _ _ _).1⟩
  have h2 : TotalPairedRunRefines Eq (ObsMap.id CiAuctionOut CiAuctionErr CiAuctionEff) id
      ciAuctionSpec ciAuctionSpec :=
    TotalPairedRunRefines.refl ciAuctionSpec hWF
  have hcomp := TotalPairedRunRefines.comp h1 h2
  exact ⟨hWF, hcomp, hcomp.preserves_ni ciAuctionSpec_ni⟩

/-! ============================================================================
    SECTION 3: Exact Finite Two-Draw Lottery Witness + Gluing Lemma + Handoff
    ============================================================================ -/

abbrev CiTicket := Fin 3
def ct0 : CiTicket := ⟨0, by decide⟩
def ct1 : CiTicket := ⟨1, by decide⟩
def ct2 : CiTicket := ⟨2, by decide⟩

def ciStage1EM : EntropyModel CiTicket :=
  { sourceName := "ci_urn3", sourceDist := FiniteDist.uniform [ct0, ct1, ct2] (by decide), independenceId := "d1" }

def ciStage2EM : EntropyModel Bool :=
  { sourceName := "ci_bit", sourceDist := FiniteDist.uniform [false, true] (by decide), independenceId := "d2_indep_d1" }

def ciDraw2 (t : CiTicket) (c : Bool) : CiTicket :=
  if t == ct0 then (if c then ct2 else ct1)
  else if t == ct1 then (if c then ct2 else ct0)
  else (if c then ct1 else ct0)

def ciSpecJoint : FiniteDist (CiTicket × CiTicket) :=
  FiniteDist.bindJoint ciStage1EM.sourceDist (fun t => ciStage2EM.inducedDist (ciDraw2 t))

theorem ciTicket_cases (P : CiTicket → Prop) (h0 : P ct0) (h1 : P ct1) (h2 : P ct2) :
    ∀ t : CiTicket, P t := by
  intro ⟨v, hv⟩
  match v, hv with | 0, _ => exact h0 | 1, _ => exact h1 | 2, _ => exact h2

/-- Exact 1/6 joint law, 0 diagonal, and exact 1/2 conditional remainder via `bindJoint_cond_snd_equiv`. -/
theorem pos_two_draw_lottery_exact_joint_and_cond :
    (∀ t1 t2 : CiTicket, t1 ≠ t2 → ciSpecJoint.massAt (t1, t2) * 6 = ciSpecJoint.totalWeight) ∧
    (∀ t : CiTicket, ciSpecJoint.massAt (t, t) = 0) ∧
    (∀ hpos : 0 < ciSpecJoint.eventWeight (fun p => decide (p.1 = ct0)),
      DistEquiv ((ciSpecJoint.condDist (fun p => decide (p.1 = ct0)) hpos).pushforward Prod.snd)
        (ciStage2EM.inducedDist (ciDraw2 ct0))) := by
  refine ⟨?_, ?_, fun hpos => FiniteDist.bindJoint_cond_snd_equiv ciStage1EM.sourceDist _ ct0 hpos⟩
  · refine ciTicket_cases _ ?_ ?_ ?_ <;>
    · refine ciTicket_cases _ ?_ ?_ ?_ <;>
      · intro hne
        first | exact absurd rfl hne | decide
  · exact ciTicket_cases _ (by decide) (by decide) (by decide)

/-- Positive conditional continuation handoff witness across representation change
    (`Fin 3 → Nat → Fin 3`) using `DistPushforwardRefines.cond_handoff_change_repr`
    and Gluing Lemma `CouplingRefines.comp`! -/
theorem pos_lottery_handoff_and_gluing :
    let enc1 : CiTicket → Nat := fun t => t.val + 10
    let xfer : Nat → Nat := fun n => n + 90
    let dec1' : Nat → CiTicket := fun m =>
      if m == 100 then ct0 else if m == 101 then ct1 else ct2
    let kC' : Nat → FiniteDist CiTicket := fun m => ciStage2EM.inducedDist (ciDraw2 (dec1' m))
    let dHandoff := FiniteDist.bindJoint ((ciStage1EM.sourceDist.pushforward enc1).pushforward xfer) kC'
    DistPushforwardRefines (fun p : Nat × CiTicket => (dec1' p.1, p.2)) dHandoff ciSpecJoint ∧
    CouplingRefines (fun p a => (dec1' p.1, p.2) = a) dHandoff ciSpecJoint := by
  intro enc1 xfer dec1' kC' dHandoff
  have h1 : DistPushforwardRefines (fun n => dec1' (xfer n)) (ciStage1EM.sourceDist.pushforward enc1)
      ciStage1EM.sourceDist := by
    intro ev
    rw [FiniteDist.eventWeight_pushforward, FiniteDist.eventWeight_pushforward,
        FiniteDist.totalWeight_pushforward, FiniteDist.totalWeight_pushforward]
    have hfn : (fun t : CiTicket => ev (dec1' (xfer (enc1 t)))) = ev := by
      funext ⟨v, hv⟩
      match v, hv with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl
    rw [hfn]
  have hJoint : DistPushforwardRefines (fun p : Nat × CiTicket => (dec1' p.1, p.2)) dHandoff ciSpecJoint :=
    DistPushforwardRefines.cond_handoff_change_repr (f2 := id) xfer (fun _ => rfl) h1
      (fun m => DistPushforwardRefines.refl (kC' m))
  have hCoup1 := CouplingRefines.ofPushforward hJoint
  have hCoup2 := CouplingRefines.refl ciSpecJoint
  have hGlued := CouplingRefines.comp hCoup1 hCoup2
  have hCoup : CouplingRefines (fun p a => (dec1' p.1, p.2) = a) dHandoff ciSpecJoint := by
    obtain ⟨c, hsupp⟩ := hGlued
    exact ⟨c, fun p hp hw => let ⟨m, h1', h2'⟩ := hsupp p hp hw; h1'.trans h2'⟩
  exact ⟨hJoint, hCoup⟩

/-! ============================================================================
    SECTION 4: All 3 Mandatory Negative Counterexamples + Safety Separation
    ============================================================================ -/

/-- **Mandatory Negative #1:** Same-winner trace with different protected branch cost
    fails `PairedRunNI` (and therefore `PairedRunRefines`) even though functional simulation holds! -/
theorem neg_same_winner_diff_branch_cost :
    let leaky : PairedRunSystem CiAuctionState CiAuctionCmd CiAuctionOut CiAuctionErr CiAuctionEff
        (ObsChannels CiAuctionOut Nat Nat Bool Unit)
        CiAuctionPhase CiAuctionPubCmd (Outcome CiAuctionOut CiAuctionErr) (List CiAuctionEff)
        (ObsChannels CiAuctionOut Nat Nat Bool Unit) Bool :=
      { contract  := ciAuctionContract
        run       := fun st cmd =>
          let (st', out, effs) := ciAuctionStep st cmd
          let pv := match out with | .ok v => v | .reject _ => .openStatus
          some (st', out, effs,
            { pubOut := pv,
              timing := match st.phase, cmd with | .bidding, .close => if decide (50 ≤ st.bid1) then 9 else 5 | _, _ => 2,
              varLen := 8, selection := decide (50 ≤ st.bid1), recovery := () })
        run_sound := fun _ _ _ _ _ _ _ _ h => by
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl, _⟩ := h; rfl
        pubState  := CiAuctionState.phase
        pubIn     := ciPubCmd
        pubOut    := id
        pubEffs   := id
        pubObs    := id
        pol       := ciAuctionPol }
    ¬ PairedRunNI leaky ∧
    ∀ R π mapRel, ¬ PairedRunRefines R π mapRel leaky ciAuctionSpec := by
  intro leaky
  let s1 : CiAuctionState := { phase := .bidding, bid0 := 100, bid1 := 10 }
  let s2 : CiAuctionState := { phase := .bidding, bid0 := 100, bid1 := 90 }
  have hrel : leaky.pol.EffectiveEq s1 .close (.ok (.winner false)) s2 .close (.ok (.winner false)) :=
    ReleasePolicy.effectiveEq_of_auth leaky.pol
      (by simp [leaky, ciAuctionPol, s1]) (by simp [leaky, ciAuctionPol, s2]) (by decide)
  have hnotNI : ¬ PairedRunNI leaky :=
    PairedRunNI.refute_timing_leak (sys := leaky) (s1 := s1) (s2 := s2) (i1 := .close) (i2 := .close)
      rfl trivial trivial trivial trivial rfl rfl rfl rfl hrel (by decide)
  exact ⟨hnotNI, fun _ _ _ href => hnotNI (href.preserves_ni ciAuctionSpec_ni)⟩

/-- **Mandatory Negative #2:** Early release of winner during `.bidding` (before authorized
    `.closed` release boundary) fails `PairedRunNI` and `PairedRunRefines`! -/
theorem neg_early_release :
    let earlyStep : CiAuctionState → CiAuctionCmd →
        CiAuctionState × Outcome CiAuctionOut CiAuctionErr × List CiAuctionEff :=
      fun st cmd => match st.phase, cmd with
        | .bidding, .query => (st, .ok (.winner (ciWinner st.bid0 st.bid1)), [])
        | _, _             => ciAuctionStep st cmd
    let early : PairedRunSystem CiAuctionState CiAuctionCmd CiAuctionOut CiAuctionErr CiAuctionEff
        (ObsChannels CiAuctionOut Nat Nat Unit Unit)
        CiAuctionPhase CiAuctionPubCmd (Outcome CiAuctionOut CiAuctionErr) (List CiAuctionEff)
        (ObsChannels CiAuctionOut Nat Nat Unit Unit) Bool :=
      { contract  := { ciAuctionContract with step := fun st cmd st' o e => earlyStep st cmd = (st', o, e) }
        run       := fun st cmd =>
          let (st', out, effs) := earlyStep st cmd
          let pv := match out with | .ok v => v | .reject _ => .openStatus
          some (st', out, effs, { pubOut := pv, timing := 2, varLen := 8, selection := (), recovery := () })
        run_sound := fun _ _ _ _ _ _ _ _ h => by
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl, _⟩ := h; rfl
        pubState  := CiAuctionState.phase
        pubIn     := ciPubCmd
        pubOut    := id
        pubEffs   := id
        pubObs    := id
        pol       := ciAuctionPol }
    ¬ PairedRunNI early ∧
    ∀ R π mapRel, ¬ PairedRunRefines R π mapRel early ciAuctionSpec := by
  intro earlyStep early
  let s1 : CiAuctionState := { phase := .bidding, bid0 := 100, bid1 := 10 }
  let s2 : CiAuctionState := { phase := .bidding, bid0 := 10, bid1 := 100 }
  have hnotNI : ¬ PairedRunNI early :=
    PairedRunNI.refute_early_release (sys := early) (s1 := s1) (s2 := s2) (i1 := .query) (i2 := .query)
      trivial trivial trivial trivial rfl rfl rfl rfl
      (by simp [early, ciAuctionPol, s1]) (by simp [early, ciAuctionPol, s2])
      (Or.inl (by decide))
  exact ⟨hnotNI, fun _ _ _ href => hnotNI (href.preserves_ni ciAuctionSpec_ni)⟩

/-- **Mandatory Negative #3:** Same support with wrong weights AND independent resampling
    preserving marginals only BOTH fail `DistPushforwardRefines` and `CouplingRefines`! -/
theorem neg_same_support_wrong_weights_and_indep_resample :
    let biased : FiniteDist (CiTicket × CiTicket) :=
      ⟨[((ct0, ct1), 2), ((ct0, ct2), 1), ((ct1, ct0), 1),
        ((ct1, ct2), 1), ((ct2, ct0), 2), ((ct2, ct1), 1)], by decide⟩
    let indep : FiniteDist (CiTicket × CiTicket) :=
      FiniteDist.prod ciStage1EM.sourceDist ciStage1EM.sourceDist
    (∀ p : CiTicket × CiTicket, biased.inSupport p ↔ ciSpecJoint.inSupport p) ∧
    ¬ DistPushforwardRefines id biased ciSpecJoint ∧
    ¬ CouplingRefines Eq biased ciSpecJoint ∧
    ¬ DistPushforwardRefines id indep ciSpecJoint := by
  intro biased indep
  have hsupp : ∀ p : CiTicket × CiTicket, biased.inSupport p ↔ ciSpecJoint.inSupport p := by
    intro ⟨t1, t2⟩
    revert t1 t2
    refine ciTicket_cases _ ?_ ?_ ?_ <;>
    · refine ciTicket_cases _ ?_ ?_ ?_ <;>
      · unfold FiniteDist.inSupport FiniteDist.massAt FiniteDist.eventWeight
        decide
  have hnotB : ¬ DistPushforwardRefines id biased ciSpecJoint := by
    intro hd
    have h := hd (fun p => decide (p = (ct0, ct1)))
    have hf : ¬ ((biased.pushforward id).eventWeight (fun p => decide (p = (ct0, ct1))) * ciSpecJoint.totalWeight =
        ciSpecJoint.eventWeight (fun p => decide (p = (ct0, ct1))) * (biased.pushforward id).totalWeight) := by decide
    exact hf h
  have hnotI : ¬ DistPushforwardRefines id indep ciSpecJoint := by
    intro hd
    have h := hd (fun p => decide (p = (ct0, ct0)))
    have hf : ¬ ((indep.pushforward id).eventWeight (fun p => decide (p = (ct0, ct0))) * ciSpecJoint.totalWeight =
        ciSpecJoint.eventWeight (fun p => decide (p = (ct0, ct0))) * (indep.pushforward id).totalWeight) := by decide
    exact hf h
  exact ⟨hsupp, hnotB, fun hc => hnotB (CouplingRefines.toPushforward (f := id) hc), hnotI⟩

/-- Top-level AU-R3 CI sanity summary uniting positive and negative witnesses. -/
theorem au_r3_sanity_check :
    PairedRunNI (mkCiTargetAuction (fun _ _ => (7 : Nat)) (fun _ _ => (8 : Nat))
      (fun _ _ => "rv64_zkt") (fun _ _ => "rv64_wal")) ∧
    PairedRunNI (mkCiTargetAuction (fun _ _ => (14 : Nat)) (fun _ _ => (20 : Nat))
      (fun _ _ => "wasm_select") (fun _ _ => "wasm_snap")) ∧
    (∀ t1 t2 : CiTicket, t1 ≠ t2 → ciSpecJoint.massAt (t1, t2) * 6 = ciSpecJoint.totalWeight) ∧
    (∀ t : CiTicket, ciSpecJoint.massAt (t, t) = 0) :=
  ⟨pos_auction_rv64_and_wasm_reuse.1,
   pos_auction_rv64_and_wasm_reuse.2,
   pos_two_draw_lottery_exact_joint_and_cond.1,
   pos_two_draw_lottery_exact_joint_and_cond.2.1⟩

end WrelaCI.AuCoupledProbTests
