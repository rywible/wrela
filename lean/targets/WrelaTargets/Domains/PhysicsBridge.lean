/-
  WrelaTargets.Domains.PhysicsBridge: Target-plugin constitutional bridge connecting
  fixed-point RV64IM binaries and `WrelaCore.Constitution.ExtendedSpec` to
  `WrelaTargets.Domains.Physics` (`OpticsPBR`, `Acoustics`, `CelStyle`).

  Provides:
    1. `TotalCorrectPhysics` + `OpticsPBR`/`Acoustics`/`CelStyle` soundness corollaries
       (moved out of `WrelaCore.Constitution.SpecBridge` so `WrelaCore` stays target-free).
    2. `evalPhysicsBuiltin` + `physicsDomainHooks : WrelaCore.Constitution.ExtendedSpec.DomainHooks`
       passed LIVE by `lean_emit.rs` and Physics `Challenge.lean`/`Solution.lean` proofs.

  Soundness discipline:
    - ZERO `sorry`, ZERO custom axioms (strictly `{propext, Quot.sound, Classical.choice}`),
      ZERO `native_decide` / `bv_decide`, ZERO floats.
-/

import WrelaCore.Constitution.SpecBridge
import WrelaCore.Constitution.ExtendedSpec
import WrelaTargets.Domains.Physics

namespace WrelaTargets.Domains.PhysicsBridge

open WrelaCore.Isa.Rv64
open WrelaCore.Semantics
open WrelaCore.Constitution
open WrelaCore.Constitution.SpecBridge
open WrelaCore.Constitution.ExtendedSpec
open WrelaCore.Core.DataAndStreams
open WrelaTargets.Domains.Physics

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
    (frame : ExtFrame)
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
      stepN steps (initExtPureStateAtFrame frame words (encodeIn inp) hwEnt hwOpst) = some s' ∧
      s'.pc = frame.base.haltAddr ∧
      s'.cost.le (bound.eval (pureInputSize (encodeIn inp).arrays)) ∧
      physicsOutputSatisfies (obligation inp)
        (if outWordCount == 1 then [s'.getReg .x10]
         else readOutWordsAt frame.base.outBase s'.mem outWordCount)

/-- Helper lifting any seed-free default-tape physics proof to universal Zkr entropy
    quantification in `TotalCorrectPhysics` via `stepN_independent_of_entropy`. -/
theorem totalCorrectPhysics_of_noSeed {In : Type}
    {frame : ExtFrame} {scale : Nat} {hs : scale > 0}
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
        stepN steps (initExtPureStateAtFrame frame words (encodeIn inp)) = some s' ∧
        s'.pc = frame.base.haltAddr ∧
        s'.cost.le (bound.eval (pureInputSize (encodeIn inp).arrays)) ∧
        physicsOutputSatisfies (obligation inp)
          (if outWordCount == 1 then [s'.getReg .x10]
           else readOutWordsAt frame.base.outBase s'.mem outWordCount)) :
    TotalCorrectPhysics frame scale hs domain encodeIn obligation outWordCount words bound := by
  refine ⟨hvalid, hlen, hpos, hle, fun inp hwEnt hwOpst hdom => ?_⟩
  obtain ⟨steps, s', hrun, hpc, hcost, hphys⟩ := hdef inp hdom
  have hcode : CodeNoSeed (initExtPureStateAtFrame frame words (encodeIn inp)).code :=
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
    {frame : ExtFrame} {scale : Nat} {hs : scale > 0}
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
      stepN steps (initExtPureStateAtFrame frame words (encodeIn inp) hwEnt hwOpst) = some s' ∧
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
    {frame : ExtFrame} {scale : Nat} {hs : scale > 0}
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
      stepN steps (initExtPureStateAtFrame frame words (encodeIn inp) hwEnt hwOpst) = some s' ∧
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
    {frame : ExtFrame} {scale : Nat} {hs : scale > 0}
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
      stepN steps (initExtPureStateAtFrame frame words (encodeIn inp) hwEnt hwOpst) = some s' ∧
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

/-! ============================================================================
    Section 2: Live `ExtendedSpec` Domain Plugin Evaluator (`physicsDomainHooks`)
    ============================================================================ -/

/-- Domain builtin evaluator for `OpticsPBR`, `CelStyle`, and `Acoustics` calls over
    float-free `Fixed<S>` and `WRat` values (matching `WrelaTargets.Domains.Physics`
    and `specs/v4/vocab_physics.wrela`). -/
def evalPhysicsBuiltin (fnName : String) (args : List ExtVal) : Option ExtVal :=
  let getFixedField (fs : List (String × ExtVal)) (k : String) : Option (Nat × Int) :=
    match lookupStr fs k with
    | some (.fixed s r) => some (if 0 < s then s else 65536, r)
    | _                 => none
  let fixedMul (s : Nat) (a b : Int) : Int :=
    if 0 < s then (a * b).tdiv (Int.ofNat s) else a * b
  let fixedDiv (s : Nat) (a b : Int) : Int :=
    if b == 0 then 0 else if 0 < s then (a * Int.ofNat s).tdiv b else a.tdiv b
  match fnName, args with
  | "unit_channel", [.fixed s r] =>
    let sc : Int := Int.ofNat (if 0 < s then s else 65536)
    some (.bool (decide (0 ≤ r ∧ r ≤ sc)))
  | "clamp_nonneg", [.fixed s r] =>
    some (.fixed s (if r < 0 then 0 else r))
  | "dot3", [.structVal _ fa, .structVal _ fb] =>
    match getFixedField fa "x", getFixedField fa "y", getFixedField fa "z",
          getFixedField fb "x", getFixedField fb "y", getFixedField fb "z" with
    | some (s, ax), some (_, ay), some (_, az), some (_, bx), some (_, by_), some (_, bz) =>
      some (.fixed s (fixedMul s ax bx + fixedMul s ay by_ + fixedMul s az bz))
    | _, _, _, _, _, _ => some .err
  | "energy_conserving_brdf", [.structVal _ fmat] =>
    match lookupStr fmat "albedo", getFixedField fmat "roughness", getFixedField fmat "metallic" with
    | some (.structVal _ falb), some (sr, rough), some (sm, met) =>
      match getFixedField falb "r", getFixedField falb "g", getFixedField falb "b" with
      | some (s1, ar), some (s2, ag), some (s3, ab) =>
        let ok :=
          decide (0 ≤ ar ∧ ar ≤ Int.ofNat s1) &&
          decide (0 ≤ ag ∧ ag ≤ Int.ofNat s2) &&
          decide (0 ≤ ab ∧ ab ≤ Int.ofNat s3) &&
          decide (1024 ≤ rough ∧ rough ≤ Int.ofNat sr) &&
          decide (0 ≤ met ∧ met ≤ Int.ofNat sm)
        some (.bool ok)
      | _, _, _ => some .err
    | _, _, _ => some .err
  | "lambert_radiance", [.structVal _ falb, .structVal _ finc, .fixed sn ndotl] =>
    let cosPos := if ndotl < 0 then 0 else ndotl
    match getFixedField falb "r", getFixedField falb "g", getFixedField falb "b",
          getFixedField finc "r", getFixedField finc "g", getFixedField finc "b" with
    | some (s, ar), some (_, ag), some (_, ab), some (_, ir), some (_, ig), some (_, ib) =>
      let sc := if 0 < s then s else if 0 < sn then sn else 65536
      some (.structVal "SpectrumRGB"
        [ ("r", .fixed sc (fixedMul sc (fixedMul sc ar ir) cosPos))
        , ("g", .fixed sc (fixedMul sc (fixedMul sc ag ig) cosPos))
        , ("b", .fixed sc (fixedMul sc (fixedMul sc ab ib) cosPos)) ])
    | _, _, _, _, _, _ => some .err
  | "luminance", [.structVal _ fc] =>
    match getFixedField fc "r", getFixedField fc "g", getFixedField fc "b" with
    | some (s, r), some (_, g), some (_, b) =>
      some (.fixed s ((r * 2126 + g * 7152 + b * 722).tdiv 10000))
    | _, _, _ => some .err
  | "kajiya_radiance_bound", [.structVal _ fout, .structVal _ fex, epsVal] =>
    match extValToWRat? epsVal,
          lookupStr fout "r" >>= extValToWRat?, lookupStr fout "g" >>= extValToWRat?, lookupStr fout "b" >>= extValToWRat?,
          lookupStr fex "r" >>= extValToWRat?, lookupStr fex "g" >>= extValToWRat?, lookupStr fex "b" >>= extValToWRat? with
    | some eps, some or_, some og, some ob, some er, some eg, some eb =>
      let ok :=
        WRat.ble WRat.zero eps &&
        WRat.ble (WRat.abs (or_ - er)) eps &&
        WRat.ble (WRat.abs (og - eg)) eps &&
        WRat.ble (WRat.abs (ob - eb)) eps
      some (.bool ok)
    | _, _, _, _, _, _, _ => some .err
  | "valid_cel_palette", [.structVal _ fpal] =>
    match lookupStr fpal "band_count" >>= extValToNat?,
          lookupStr fpal "thresholds",
          getFixedField fpal "rim_edge_cutoff",
          getFixedField fpal "hysteresis" with
    | some bc, some (.arr ths), some (_, rim), some (_, hyst) =>
      let mono :=
        (List.range bc).all (fun i =>
          if i + 1 < bc then
            match ths[i]?, ths[i + 1]? with
            | some a, some b =>
              match extValOrd .lt a b with
              | .bool true => true
              | _          => false
            | _, _ => false
          else true)
      let ok :=
        decide (2 ≤ bc ∧ bc ≤ 4) &&
        decide (0 < rim ∧ rim < 32768) &&
        decide (0 ≤ hyst ∧ hyst ≤ 4096) &&
        mono
      some (.bool ok)
    | _, _, _, _ => some .err
  | "quantize_band", [lum, .structVal _ fpal] =>
    match lookupStr fpal "band_count" >>= extValToNat?, lookupStr fpal "thresholds" with
    | some bc, some (.arr ths) =>
      let rec countBands : Nat → Nat → Option Nat
        | 0, acc => some acc
        | k + 1, acc =>
          match ths[k]? with
          | none => none
          | some th =>
            match extValOrd .ge lum th with
            | .bool true  => countBands k (acc + 1)
            | .bool false => countBands k acc
            | _           => none
      match countBands bc 0 with
      | some c => some (.u64 (BitVec.ofNat 64 c))
      | none   => some .err
    | _, _ => some .err
  | "is_silhouette_edge", [.fixed _ ndotv, .structVal _ fpal] =>
    match getFixedField fpal "rim_edge_cutoff" with
    | some (_, rim) => some (.bool (decide (0 ≤ ndotv ∧ ndotv ≤ rim)))
    | none          => some .err
  | "is_silhouette_edge", [.structVal _ fn, .structVal _ fv, threshVal] =>
    match lookupStr fn "x" >>= extValToWRat?, lookupStr fn "y" >>= extValToWRat?, lookupStr fn "z" >>= extValToWRat?,
          lookupStr fv "x" >>= extValToWRat?, lookupStr fv "y" >>= extValToWRat?, lookupStr fv "z" >>= extValToWRat?,
          extValToWRat? threshVal with
    | some nx, some ny, some nz, some vx, some vy, some vz, some th =>
      some (.bool (CelStyle.isSilhouetteEdge ⟨nx, ny, nz⟩ ⟨vx, vy, vz⟩ th))
    | _, _, _, _, _, _, _ => some .err
  | "temporally_coherent", [prevB, nextB, .fixed _ delta, .structVal _ fpal] =>
    match getFixedField fpal "hysteresis", extValEqAux 16 prevB nextB with
    | some (_, hyst), some eqB =>
      if Int.ofNat delta.natAbs < hyst then some (.bool eqB) else some (.bool true)
    | _, _ => some .err
  | "cfl_stable", [.structVal _ fm] =>
    match getFixedField fm "wave_speed", getFixedField fm "grid_dx",
          getFixedField fm "dt", getFixedField fm "damping" with
    | some (s, ws), some (_, dx), some (_, dt), some (sd, damp) =>
      let ok :=
        decide (0 < ws ∧ 0 < dx ∧ 0 < dt ∧ fixedMul s ws dt ≤ dx ∧ 0 ≤ damp ∧ damp < Int.ofNat sd)
      some (.bool ok)
    | _, _, _, _ => some .err
  | "courant_sq", [.structVal _ fm] =>
    match getFixedField fm "wave_speed", getFixedField fm "grid_dx", getFixedField fm "dt" with
    | some (s, ws), some (_, dx), some (_, dt) =>
      let r := fixedDiv s (fixedMul s ws dt) dx
      some (.fixed s (fixedMul s r r))
    | _, _, _ => some .err
  | "wave_1d_step", [pPrev, pCurr, pLeft, pRight, .fixed s1 r2, .fixed s2 damp] =>
    match extValToInt? pPrev, extValToInt? pCurr, extValToInt? pLeft, extValToInt? pRight with
    | some pp, some pc, some pl, some pr =>
      let sc1 := if 0 < s1 then s1 else 65536
      let sc2 := if 0 < s2 then s2 else 65536
      let lap := pl - 2 * pc + pr
      let vel := pc - pp
      let accel := (r2 * lap).tdiv (Int.ofNat sc1)
      let loss := (damp * vel).tdiv (Int.ofNat sc2)
      some (.i64 (pc + vel + accel - loss))
    | _, _, _, _ => some .err
  | "passive_energy_bound", [eNext, ePrev] =>
    some (extValOrd .le eNext ePrev)
  | _, _ => none

/-- Concrete `DomainHooks` plugin wiring `WrelaTargets.Domains.Physics` into
    `WrelaCore.Constitution.ExtendedSpec` without `WrelaCore` importing `WrelaTargets`. -/
def physicsDomainHooks : DomainHooks where
  evalBuiltin := fun _ _ fnName args => evalPhysicsBuiltin fnName args

/-- Live witness proving `physicsDomainHooks` dispatches `is_silhouette_edge` directly through
    `WrelaCore.Constitution.ExtendedSpec.evalExtExpr` to `CelStyle.isSilhouetteEdge`, while
    default `DomainHooks.none` fails closed to `ExtVal.err`. -/
theorem physicsDomainHooks_isSilhouetteEdge_live :
    let nVal : ExtVal := .structVal "Vec3" [("x", .rat 1 1), ("y", .rat 0 1), ("z", .rat 0 1)]
    let vVal : ExtVal := .structVal "Vec3" [("x", .rat 0 1), ("y", .rat 1 1), ("z", .rat 0 1)]
    let callExpr : ExtExpr := .call "is_silhouette_edge" [.var "n", .var "v", .ratLit 1 4]
    let envWithHook : ExtEnv := { vars := [("n", nVal), ("v", vVal)], hooks := physicsDomainHooks }
    let envNoHook   : ExtEnv := { vars := [("n", nVal), ("v", vVal)] }
    evalExtExpr 8 envWithHook callExpr = .bool true ∧
    evalExtExpr 8 envNoHook callExpr = .err :=
  ⟨rfl, rfl⟩

end WrelaTargets.Domains.PhysicsBridge
