/-
  WrelaTargets.Domains.PhysicsBridge: Target-plugin constitutional bridge connecting
  fixed-point RV64IM binaries to `WrelaTargets.Domains.Physics` (`OpticsPBR`, `Acoustics`, `CelStyle`).

  Provides `TotalCorrectPhysics` + `OpticsPBR`/`Acoustics`/`CelStyle` soundness corollaries
  without `WrelaCore` importing `WrelaTargets`.

  Soundness discipline:
    - ZERO `sorry`, ZERO custom axioms (strictly `{propext, Quot.sound, Classical.choice}`),
      ZERO `native_decide` / `bv_decide`, ZERO floats.
-/

import WrelaCore.Constitution.Bridge
import WrelaTargets.Domains.Physics

namespace WrelaTargets.Domains.PhysicsBridge

open WrelaCore.Isa.Rv64
open WrelaCore.Semantics
open WrelaCore.Constitution
open WrelaCore.Core.DataAndStreams
open WrelaTargets.Domains.Physics

/-- Extended RAM upper bound for fixed-point physics kernels (`192 KiB` window). -/
def PHYSICS_RAM_END : Word := 0x40030000#64

/-- Extended execution frame for fixed-point physics kernels. -/
structure PhysicsFrame where
  base         : RelocatableFrame
  maxCodeWords : Nat
  maxArrayLen  : Nat
  ramEnd       : Word := PHYSICS_RAM_END
  deriving DecidableEq, BEq, Repr

/-- Initial RV64IM machine state for pure physics kernels at a `PhysicsFrame`. -/
def initPhysicsPureStateAtFrame (frame : PhysicsFrame) (words : List InstWord) (inp : PureInput)
    (hwEnt : Nat → Word := fun _ => 0#64)
    (hwOpst : Nat → SeedOpst := fun _ => .es16) : MachineState :=
  { initPureStateAtFrame frame.base words inp hwEnt hwOpst with ramEnd := frame.ramEnd }

/-! ============================================================================
    Section 1: `TotalCorrectPhysics` (Fixed-Point RV64IM ↔ `Domains.Physics`)
    ============================================================================ -/

/-- Decode an architectural two's-complement 64-bit RV64IM word as a `Fixed scale` value. -/
def wordToFixed (scale : Nat) (w : Word) : Fixed scale :=
  ⟨I64.toSignedInt w⟩

/-- Decode an architectural two's-complement 64-bit RV64IM word into exact `WRat` (`raw / scale`). -/
def wordToWRat (scale : Nat) (hs : scale > 0) (w : Word) : WRat :=
  (wordToFixed scale w).toWRat hs

/-- Unified float-free physics obligation selector spanning all three `Domains.Physics` domains:
    - `opticsPBR`: energy-conserving Lambertian + specular BRDF radiance (`Real ± eps`)
    - `acousticsWave`: CFL-stable 1D finite-difference wave equation energy (`Real ± eps`)
    - `celStyle`: luminance band quantization + exact volume-conserving squash-and-stretch (`Real ± eps`). -/
inductive PhysicsObligation (scale : Nat) (hs : scale > 0) where
  | opticsPBR
      (mat : OpticsPBR.PBRMaterial)
      (cosThetaI cosThetaH L_in eps : WRat)
      (hi0 : WRat.le WRat.zero cosThetaI) (hi1 : WRat.le cosThetaI WRat.one)
      (hh0 : WRat.le WRat.zero cosThetaH) (hh1 : WRat.le cosThetaH WRat.one)
      (hLin : WRat.le WRat.zero L_in)
  | acousticsWave
      (gridN : Nat)
      (c : WRat)
      (p1 p0 : Nat → WRat)
      (hp1 : Acoustics.ZeroBoundary gridN p1)
      (hp0 : Acoustics.ZeroBoundary gridN p0)
      (hc0 : WRat.le WRat.zero c)
      (hc1 : WRat.le c WRat.one)
      (timeStep : Nat)
      (eps : WRat)
  | celStyle
      (bands : List (WRat × WRat))
      (defaultLevel lum : WRat)
      (squashX : WRat)
      (hsxPos : WRat.lt WRat.zero squashX)
      (eps : WRat)

/-- Postcondition predicate matching decoded fixed-point RV64IM output words against a
    `PhysicsObligation` from `WrelaTargets.Domains.Physics`. -/
def physicsOutputSatisfies {scale : Nat} {hs : scale > 0}
    (ob : PhysicsObligation scale hs) (outWords : List Word) : Prop :=
  match ob with
  | .opticsPBR mat ci ch L_in eps _ _ _ _ _ =>
    1 ≤ outWords.length ∧
    OpticsPBR.MonteCarloRadianceBound
      (wordToWRat scale hs (outWords.getD 0 0#64))
      (OpticsPBR.outgoingRadiance mat ci ch L_in)
      eps
  | .acousticsWave gridN c p1 p0 _ _ _ _ t eps =>
    let cur := Acoustics.wavePairAt gridN c p1 p0 t
    1 ≤ outWords.length ∧
    RealBound
      (wordToWRat scale hs (outWords.getD 0 0#64))
      (Acoustics.waveEnergy gridN c cur.1 cur.2)
      eps
  | .celStyle bands defaultLevel lum sx hsxPos eps =>
    let ss := CelStyle.makeSquashStretch sx hsxPos
    3 ≤ outWords.length ∧
    RealBound
      (wordToWRat scale hs (outWords.getD 0 0#64))
      (CelStyle.celQuantize bands defaultLevel lum)
      eps ∧
    RealBound (wordToWRat scale hs (outWords.getD 1 0#64)) ss.scaleX eps ∧
    RealBound (wordToWRat scale hs (outWords.getD 2 0#64)) ss.scaleY eps

/-- Unified constitutional obligation linking fixed-point RV64IM binaries to
    `OpticsPBR`, `Acoustics`, and `CelStyle` physical bounds, executing
    with `frame.ramEnd` and universally quantified over all Zkr hardware entropy tapes. -/
def TotalCorrectPhysics {In : Type}
    (frame : PhysicsFrame)
    (scale : Nat) (hs : scale > 0)
    (domain : In → Prop)
    (encodeIn : In → PureInput)
    (obligation : In → PhysicsObligation scale hs)
    (outWordCount : Nat)
    (words : List InstWord)
    (bound : CostBound) : Prop :=
  bound.valid ∧
  words.length ≤ frame.maxCodeWords ∧
  1 ≤ outWordCount ∧
  outWordCount ≤ frame.maxArrayLen ∧
  ∀ (inp : In) (hwEnt : Nat → Word) (hwOpst : Nat → SeedOpst),
    domain inp →
    ∃ steps s',
      stepN steps (initPhysicsPureStateAtFrame frame words (encodeIn inp) hwEnt hwOpst) = some s' ∧
      s'.pc = frame.base.haltAddr ∧
      s'.cost.le (bound.eval (pureInputSize (encodeIn inp).arrays)) ∧
      physicsOutputSatisfies (obligation inp)
        (if outWordCount == 1 then [s'.getReg .x10]
         else readOutWordsAt frame.base.outBase s'.mem outWordCount)

/-- Helper lifting any seed-free default-tape physics proof to universal Zkr entropy
    quantification in `TotalCorrectPhysics` via `stepN_independent_of_entropy`. -/
theorem totalCorrectPhysics_of_noSeed {In : Type}
    {frame : PhysicsFrame} {scale : Nat} {hs : scale > 0}
    {domain : In → Prop} {encodeIn : In → PureInput}
    {obligation : In → PhysicsObligation scale hs}
    {outWordCount : Nat} {words : List InstWord} {bound : CostBound}
    (hvalid : bound.valid)
    (hlen : words.length ≤ frame.maxCodeWords)
    (hpos : 1 ≤ outWordCount)
    (hle : outWordCount ≤ frame.maxArrayLen)
    (hnoSeed : ∀ w ∈ words, isSeedWord w = false)
    (hdef : ∀ inp : In,
      domain inp →
      ∃ steps s',
        stepN steps (initPhysicsPureStateAtFrame frame words (encodeIn inp)) = some s' ∧
        s'.pc = frame.base.haltAddr ∧
        s'.cost.le (bound.eval (pureInputSize (encodeIn inp).arrays)) ∧
        physicsOutputSatisfies (obligation inp)
          (if outWordCount == 1 then [s'.getReg .x10]
           else readOutWordsAt frame.base.outBase s'.mem outWordCount)) :
    TotalCorrectPhysics frame scale hs domain encodeIn obligation outWordCount words bound := by
  refine ⟨hvalid, hlen, hpos, hle, fun inp hwEnt hwOpst hdom => ?_⟩
  obtain ⟨steps, s', hrun, hpc, hcost, hphys⟩ := hdef inp hdom
  have hcode : CodeNoSeed (initPhysicsPureStateAtFrame frame words (encodeIn inp)).code :=
    codeNoSeed_loadWords frame.base.codeBase words hnoSeed
  obtain ⟨s2', hrun2, hregs, hmem, hpc2, hcost2, _⟩ :=
    stepN_independent_of_entropy hcode hrun hwEnt hwOpst
  have hx10 : s2'.getReg .x10 = s'.getReg .x10 := by unfold MachineState.getReg; rw [hregs]
  refine ⟨steps, s2', hrun2, hpc2.trans hpc, by rw [hcost2]; exact hcost, ?_⟩
  rw [hmem, hx10]
  exact hphys

/-- OpticsPBR soundness corollary: any fixed-point RV64IM binary certified under
    `TotalCorrectPhysics` for an `opticsPBR` obligation tracks an exact energy-conserving
    radiance (`0 ≤ L_out ≤ L_in`) within `± eps`. -/
theorem totalCorrectPhysics_optics_energy_conserving {In : Type}
    {frame : PhysicsFrame} {scale : Nat} {hs : scale > 0}
    {domain : In → Prop} {encodeIn : In → PureInput}
    {obligation : In → PhysicsObligation scale hs}
    {outWordCount : Nat} {words : List InstWord} {bound : CostBound}
    (htc : TotalCorrectPhysics frame scale hs domain encodeIn obligation outWordCount words bound)
    (inp : In) (hdom : domain inp)
    {mat : OpticsPBR.PBRMaterial} {ci ch L_in eps : WRat}
    {hi0 : WRat.le WRat.zero ci} {hi1 : WRat.le ci WRat.one}
    {hh0 : WRat.le WRat.zero ch} {hh1 : WRat.le ch WRat.one}
    {hLin : WRat.le WRat.zero L_in}
    (hob : obligation inp = .opticsPBR mat ci ch L_in eps hi0 hi1 hh0 hh1 hLin)
    (hwEnt : Nat → Word := fun _ => 0#64)
    (hwOpst : Nat → SeedOpst := fun _ => .es16) :
    ∃ steps s',
      stepN steps (initPhysicsPureStateAtFrame frame words (encodeIn inp) hwEnt hwOpst) = some s' ∧
      s'.pc = frame.base.haltAddr ∧
      steps ≤ bound.totalSteps (pureInputSize (encodeIn inp).arrays) ∧
      WRat.le WRat.zero (OpticsPBR.outgoingRadiance mat ci ch L_in) ∧
      WRat.le (OpticsPBR.outgoingRadiance mat ci ch L_in) L_in ∧
      OpticsPBR.MonteCarloRadianceBound
        (wordToWRat scale hs
          ((if outWordCount == 1 then [s'.getReg .x10]
            else readOutWordsAt frame.base.outBase s'.mem outWordCount).getD 0 0#64))
        (OpticsPBR.outgoingRadiance mat ci ch L_in)
        eps := by
  obtain ⟨_, _, _, _, hrun⟩ := htc
  obtain ⟨steps, s', hstep, hhalt, hcost, hphys⟩ := hrun inp hwEnt hwOpst hdom
  rw [hob] at hphys
  have ⟨hge0, hleIn⟩ := OpticsPBR.brdf_energy_conserving mat ci ch L_in hi0 hi1 hh0 hh1 hLin
  exact ⟨steps, s', hstep, hhalt, totalCorrect_implies_steps_le rfl hstep hcost,
    hge0, hleIn, hphys.2⟩

/-- Acoustics CFL stability corollary: any fixed-point RV64IM binary certified under
    `TotalCorrectPhysics` for an `acousticsWave` obligation tracks the exact conserved,
    non-negative CFL wave energy `waveEnergy gridN c p1 p0` within `± eps` at every step `t`. -/
theorem totalCorrectPhysics_acoustics_cfl_stable {In : Type}
    {frame : PhysicsFrame} {scale : Nat} {hs : scale > 0}
    {domain : In → Prop} {encodeIn : In → PureInput}
    {obligation : In → PhysicsObligation scale hs}
    {outWordCount : Nat} {words : List InstWord} {bound : CostBound}
    (htc : TotalCorrectPhysics frame scale hs domain encodeIn obligation outWordCount words bound)
    (inp : In) (hdom : domain inp)
    {gridN : Nat} {c : WRat} {p1 p0 : Nat → WRat}
    {hp1 : Acoustics.ZeroBoundary gridN p1} {hp0 : Acoustics.ZeroBoundary gridN p0}
    {hc0 : WRat.le WRat.zero c} {hc1 : WRat.le c WRat.one}
    {t : Nat} {eps : WRat}
    (hob : obligation inp = .acousticsWave gridN c p1 p0 hp1 hp0 hc0 hc1 t eps)
    (hwEnt : Nat → Word := fun _ => 0#64)
    (hwOpst : Nat → SeedOpst := fun _ => .es16) :
    ∃ steps s',
      stepN steps (initPhysicsPureStateAtFrame frame words (encodeIn inp) hwEnt hwOpst) = some s' ∧
      s'.pc = frame.base.haltAddr ∧
      steps ≤ bound.totalSteps (pureInputSize (encodeIn inp).arrays) ∧
      WRat.le WRat.zero (Acoustics.waveEnergy gridN c p1 p0) ∧
      RealBound
        (wordToWRat scale hs
          ((if outWordCount == 1 then [s'.getReg .x10]
            else readOutWordsAt frame.base.outBase s'.mem outWordCount).getD 0 0#64))
        (Acoustics.waveEnergy gridN c p1 p0)
        eps := by
  obtain ⟨_, _, _, _, hrun⟩ := htc
  obtain ⟨steps, s', hstep, hhalt, hcost, hphys⟩ := hrun inp hwEnt hwOpst hdom
  rw [hob] at hphys
  have ⟨hcons, hnonneg, _⟩ := Acoustics.wave_cfl_stable gridN c p1 p0 hp1 hp0 hc0 hc1 t
  have hrb := hphys.2
  have hnonneg0 : WRat.le WRat.zero (Acoustics.waveEnergy gridN c p1 p0) :=
    WRat.le_of_eqv_right hnonneg hcons
  let outQ := wordToWRat scale hs
    ((if outWordCount == 1 then [s'.getReg .x10]
      else readOutWordsAt frame.base.outBase s'.mem outWordCount).getD 0 0#64)
  have hrb0 : RealBound outQ (Acoustics.waveEnergy gridN c p1 p0) eps := by
    refine ⟨hrb.1, ?_⟩
    have hsub := WRat.sub_eqv_sub (WRat.eqv_refl outQ) hcons
    exact WRat.le_of_eqv_left (WRat.abs_eqv_of_eqv (WRat.eqv_symm hsub)) hrb.2
  exact ⟨steps, s', hstep, hhalt, totalCorrect_implies_steps_le rfl hstep hcost, hnonneg0, hrb0⟩

/-- CelStyle soundness corollary: any fixed-point RV64IM binary certified under
    `TotalCorrectPhysics` for a `celStyle` obligation tracks a valid quantized palette band
    within `± eps` AND an exact volume-conserving squash-and-stretch deformation (`scaleX * scaleY = 1`). -/
theorem totalCorrectPhysics_cel_palette_and_volume {In : Type}
    {frame : PhysicsFrame} {scale : Nat} {hs : scale > 0}
    {domain : In → Prop} {encodeIn : In → PureInput}
    {obligation : In → PhysicsObligation scale hs}
    {outWordCount : Nat} {words : List InstWord} {bound : CostBound}
    (htc : TotalCorrectPhysics frame scale hs domain encodeIn obligation outWordCount words bound)
    (inp : In) (hdom : domain inp)
    {bands : List (WRat × WRat)} {defLvl lum sx : WRat}
    {hsxPos : WRat.lt WRat.zero sx} {eps : WRat}
    (hob : obligation inp = .celStyle bands defLvl lum sx hsxPos eps)
    (hwEnt : Nat → Word := fun _ => 0#64)
    (hwOpst : Nat → SeedOpst := fun _ => .es16) :
    (CelStyle.celQuantize bands defLvl lum = defLvl ∨
     CelStyle.celQuantize bands defLvl lum ∈ bands.map Prod.snd) ∧
    CelStyle.volumeConserved (CelStyle.makeSquashStretch sx hsxPos) ∧
    ∃ steps s',
      stepN steps (initPhysicsPureStateAtFrame frame words (encodeIn inp) hwEnt hwOpst) = some s' ∧
      s'.pc = frame.base.haltAddr ∧
      steps ≤ bound.totalSteps (pureInputSize (encodeIn inp).arrays) ∧
      RealBound
        (wordToWRat scale hs
          ((if outWordCount == 1 then [s'.getReg .x10]
            else readOutWordsAt frame.base.outBase s'.mem outWordCount).getD 0 0#64))
        (CelStyle.celQuantize bands defLvl lum)
        eps := by
  obtain ⟨_, _, _, _, hrun⟩ := htc
  obtain ⟨steps, s', hstep, hhalt, hcost, hphys⟩ := hrun inp hwEnt hwOpst hdom
  rw [hob] at hphys
  exact ⟨CelStyle.celQuantize_in_palette bands defLvl lum,
         CelStyle.squashStretch_volume_conserved sx hsxPos,
         steps, s', hstep, hhalt, totalCorrect_implies_steps_le rfl hstep hcost, hphys.2.1⟩

end WrelaTargets.Domains.PhysicsBridge
