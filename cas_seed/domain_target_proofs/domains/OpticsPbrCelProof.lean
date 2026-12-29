/-
  OpticsPbrCelProof.lean:
  v4 AC 3 — Float-free fixed-point Q16.16 PBR+Cel pixel shader RV64IM binary
  (`optics_pbr_cel.bin`) and 6-kernel proofs of:
  - `WrelaTargets.Domains.Physics.OpticsPBR.brdf_energy_conserving`
  - `WrelaTargets.Domains.Physics.CelStyle.celQuantize_monotone` & `celQuantize_in_palette`
  - `WrelaTargets.Domains.Physics.CelStyle.squashStretch_volume_conserved`
  - Full symbolic RV64IM shader correctness & energy conservation (`0 ≤ L_out ≤ L_in`).

  Zero `sorry`, zero custom axioms, zero `native_decide` / `bv_decide`, zero floats.
-/
import WrelaCore.Constitution.Bridge
import WrelaTargets.Domains.Physics

namespace WrelaDomainTargets.OpticsPbrCel

open WrelaCore.Semantics
open WrelaCore.Isa.Rv64
open WrelaCore.Constitution
open WrelaCore.Core.DataAndStreams
open WrelaTargets.Domains.Physics

/-- Exact 36-word RV64IM binary matching `cas_seed/domain_target_proofs/bins/optics_pbr_cel.bin`. -/
def opticsPbrCelWords : List InstWord :=
  [ 0x00053283#32, 0x00853303#32, 0x01053383#32, 0x01853e03#32, 0x02053e83#32
  , 0x02853f03#32, 0x03ce0e33#32, 0x010e5e13#32, 0x03c30333#32, 0x01035313#32
  , 0x006282b3#32, 0x027282b3#32, 0x0102d293#32, 0x03d282b3#32, 0x0102d293#32
  , 0x00583023#32, 0x00004fb7#32, 0x005fe663#32, 0x00002337#32, 0x0280006f#32
  , 0x00008fb7#32, 0x005fe663#32, 0x00006337#32, 0x0180006f#32, 0x0000cfb7#32
  , 0x005fe663#32, 0x0000a337#32, 0x0080006f#32, 0x00010337#32, 0x00683423#32
  , 0x00004fb7#32, 0x01efe463#32, 0x00000313#32, 0x00683823#32, 0x00030513#32
  , 0x00008067#32 ]

theorem scale65536_pos : (65536 : Nat) > 0 := Nat.zero_lt_succ 65535

/-- Convert a raw Q16.16 natural number to exact `WRat`. -/
def q16Rat (n : Nat) : WRat := ⟨(n : Int), 65536, scale65536_pos⟩

/-- Construct a physically admissible `OpticsPBR.PBRMaterial` (shininess = 2) from Q16.16 albedos. -/
def mkQ16Material (rho_d rho_s : Nat) (hsum : rho_d + rho_s ≤ 65536) : OpticsPBR.PBRMaterial :=
  { diffuseAlbedo  := q16Rat rho_d
    specularAlbedo := q16Rat rho_s
    shininess      := 2
    diffuseNonneg  := by rw [WRat.zero_le_iff]; dsimp [q16Rat]; omega
    specularNonneg := by rw [WRat.zero_le_iff]; dsimp [q16Rat]; omega
    energyBound    := by
      show WRat.le (WRat.add (q16Rat rho_d) (q16Rat rho_s)) WRat.one
      unfold WRat.le WRat.add WRat.one q16Rat
      dsimp only; omega }

/-- Exact 4-band cel-shading luminance ramp matching `specs/v4/optics_pbr_cel.wrela`:
    `[≤ 1/4 ↦ 1/8, ≤ 1/2 ↦ 3/8, ≤ 3/4 ↦ 5/8, > 3/4 ↦ 1]`. -/
def celRamp4 : List (WRat × WRat) :=
  [ (q16Rat 16384, q16Rat 8192)
  , (q16Rat 32768, q16Rat 24576)
  , (q16Rat 49152, q16Rat 40960) ]

def celDefault4 : WRat := q16Rat 65536

/-! ## Audited `Vocab.OpticsPBR` & `Vocab.CelStyle` Physics-by-Construction Proofs -/

/-- Proved PBR energy conservation theorem (`Vocab.OpticsPBR.brdf_energy_conserving`)
    instantiated for ALL physically admissible Q16.16 shader inputs. -/
theorem optics_pbr_brdf_energy_conserving (rho_d rho_s cosI cosH L_in : Nat)
    (hsum : rho_d + rho_s ≤ 65536)
    (hcosI : cosI ≤ 65536) (hcosH : cosH ≤ 65536) :
    let mat := mkQ16Material rho_d rho_s hsum
    WRat.le WRat.zero (OpticsPBR.outgoingRadiance mat (q16Rat cosI) (q16Rat cosH) (q16Rat L_in)) ∧
    WRat.le (OpticsPBR.outgoingRadiance mat (q16Rat cosI) (q16Rat cosH) (q16Rat L_in)) (q16Rat L_in) :=
  OpticsPBR.brdf_energy_conserving (mkQ16Material rho_d rho_s hsum)
    (q16Rat cosI) (q16Rat cosH) (q16Rat L_in)
    (by rw [WRat.zero_le_iff]; dsimp [q16Rat]; omega)
    (by rw [WRat.le_one_iff]; dsimp [q16Rat]; omega)
    (by rw [WRat.zero_le_iff]; dsimp [q16Rat]; omega)
    (by rw [WRat.le_one_iff]; dsimp [q16Rat]; omega)
    (by rw [WRat.zero_le_iff]; dsimp [q16Rat]; omega)

/-- Shallow O(1)-depth monotonicity helper for Q16.16 rationals (avoids unary `Nat.le.step` blowup). -/
private theorem q16Rat_le_of_le {a b : Nat} (h : a ≤ b) : WRat.le (q16Rat a) (q16Rat b) :=
  Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr h) (Int.natCast_nonneg 65536)

/-- Proved monotonicity & palette-closure of the 4-band cel-shading ramp
    via `WrelaTargets.Domains.Physics.CelStyle.celQuantize_monotone` & `celQuantize_in_palette`. -/
theorem cel_quantize_monotone_verified (l1 l2 : WRat) (hle : WRat.le l1 l2) :
    WRat.le (CelStyle.celQuantize celRamp4 celDefault4 l1)
            (CelStyle.celQuantize celRamp4 celDefault4 l2) ∧
    (CelStyle.celQuantize celRamp4 celDefault4 l1 = celDefault4 ∨
     CelStyle.celQuantize celRamp4 celDefault4 l1 ∈ celRamp4.map Prod.snd) :=
  ⟨CelStyle.celQuantize_monotone celRamp4 celDefault4 l1 l2
     ⟨q16Rat_le_of_le (Nat.le_of_ble_eq_true rfl),
      q16Rat_le_of_le (Nat.le_of_ble_eq_true rfl),
      q16Rat_le_of_le (Nat.le_of_ble_eq_true rfl)⟩ hle,
   CelStyle.celQuantize_in_palette celRamp4 celDefault4 l1⟩

/-- Proved exact 2D squash-and-stretch volume conservation (`scaleX * scaleY = 1` in `WRat`)
    and rectangle area preservation via `WrelaTargets.Domains.Physics.CelStyle.squashStretch_volume_conserved`. -/
theorem squash_stretch_volume_conserved_verified (sx : WRat) (hpos : WRat.lt WRat.zero sx)
    (w h : WRat) :
    let ss := CelStyle.makeSquashStretch sx hpos
    CelStyle.volumeConserved ss ∧
    WRat.eqv ((ss.scaleX * w) * (ss.scaleY * h)) (w * h) := by
  intro ss
  have hvol := CelStyle.squashStretch_volume_conserved sx hpos
  exact ⟨hvol, CelStyle.squashStretch_area_preserved ss hvol (WRat.eqv_refl WRat.one) w h⟩

/-! ## Float-Free Q16.16 Shader Arithmetic & Symbolic RV64IM Execution Proof -/

/-- Exact Q16.16 fixed-point PBR outgoing radiance computed by words 6..14 of `optics_pbr_cel.bin`. -/
def fixedPbrLout (rho_d rho_s cosI cosH L_in : Nat) : Nat :=
  let specPow := (cosH * cosH) / 65536
  let specTerm := (rho_s * specPow) / 65536
  let brdf := ((rho_d + specTerm) * cosI) / 65536
  (brdf * L_in) / 65536

/-- Exact Q16.16 cel quantization computed by words 16..28 of `optics_pbr_cel.bin`. -/
def fixedCelLevel (lout : Nat) : Nat :=
  if lout ≤ 16384 then 8192
  else if lout ≤ 32768 then 24576
  else if lout ≤ 49152 then 40960
  else 65536

/-- Exact Q16.16 silhouette edge pixel output computed by words 30..32 of `optics_pbr_cel.bin`. -/
def fixedShaderPixel (lout absNdotV : Nat) : Nat :=
  if absNdotV ≤ 16384 then 0 else fixedCelLevel lout

/-- Exact agreement between integer `fixedCelLevel` and rational `CelStyle.celQuantize celRamp4`. -/
theorem fixedCelLevel_eq_celQuantize (lout : Nat) :
    q16Rat (fixedCelLevel lout) = CelStyle.celQuantize celRamp4 celDefault4 (q16Rat lout) := by
  have hble : ∀ a b : Nat, WRat.ble (q16Rat a) (q16Rat b) = decide (a ≤ b) := by
    intro a b
    have hiff : WRat.le (q16Rat a) (q16Rat b) ↔ a ≤ b := by
      unfold WRat.le q16Rat
      dsimp only
      constructor
      · intro hle
        exact Int.ofNat_le.mp (Int.le_of_mul_le_mul_right hle (Int.natCast_pos.mpr scale65536_pos))
      · intro hle
        exact Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hle) (Int.natCast_nonneg 65536)
    cases h : decide (a ≤ b) with
    | true =>
      exact (WRat.ble_iff _ _).mpr (hiff.mpr (of_decide_eq_true h))
    | false =>
      cases hb : WRat.ble (q16Rat a) (q16Rat b) with
      | false => rfl
      | true =>
        exact absurd (decide_eq_true (hiff.mp ((WRat.ble_iff _ _).mp hb))) (by rw [h]; decide)
  unfold fixedCelLevel celRamp4 celDefault4
  change _ =
    if WRat.ble (q16Rat lout) (q16Rat 16384) then q16Rat 8192
    else if WRat.ble (q16Rat lout) (q16Rat 32768) then q16Rat 24576
    else if WRat.ble (q16Rat lout) (q16Rat 49152) then q16Rat 40960
    else q16Rat 65536
  rw [hble lout 16384, hble lout 32768, hble lout 49152]
  by_cases h1 : lout ≤ 16384
  · rw [ite_eq_left h1, decide_eq_true h1, ite_eq_left rfl]
  · rw [ite_eq_right h1, decide_eq_false h1, ite_eq_right Bool.false_ne_true]
    by_cases h2 : lout ≤ 32768
    · rw [ite_eq_left h2, decide_eq_true h2, ite_eq_left rfl]
    · rw [ite_eq_right h2, decide_eq_false h2, ite_eq_right Bool.false_ne_true]
      by_cases h3 : lout ≤ 49152
      · rw [ite_eq_left h3, decide_eq_true h3, ite_eq_left rfl]
      · rw [ite_eq_right h3, decide_eq_false h3, ite_eq_right Bool.false_ne_true]

/-- Fixed-point PBR truncation preserves strict energy conservation: `fixedPbrLout ≤ L_in`! -/
theorem fixedPbrLout_energy_conserving (rho_d rho_s cosI cosH L_in : Nat)
    (hsum : rho_d + rho_s ≤ 65536)
    (hcosI : cosI ≤ 65536) (hcosH : cosH ≤ 65536) :
    fixedPbrLout rho_d rho_s cosI cosH L_in ≤ L_in := by
  unfold fixedPbrLout
  dsimp only
  have hsp : (cosH * cosH) / 65536 ≤ 65536 := by
    have hmul : cosH * cosH ≤ 65536 * 65536 := Nat.mul_le_mul hcosH hcosH
    exact Nat.div_le_of_le_mul hmul
  have hst : (rho_s * ((cosH * cosH) / 65536)) / 65536 ≤ rho_s := by
    have hmul : rho_s * ((cosH * cosH) / 65536) ≤ 65536 * rho_s := by
      rw [Nat.mul_comm 65536 rho_s]; exact Nat.mul_le_mul_left rho_s hsp
    exact Nat.div_le_of_le_mul hmul
  have href : rho_d + (rho_s * ((cosH * cosH) / 65536)) / 65536 ≤ 65536 := by omega
  have hbrdf : ((rho_d + (rho_s * ((cosH * cosH) / 65536)) / 65536) * cosI) / 65536 ≤ 65536 := by
    have hmul : (rho_d + (rho_s * ((cosH * cosH) / 65536)) / 65536) * cosI ≤ 65536 * 65536 :=
      Nat.mul_le_mul href hcosI
    exact Nat.div_le_of_le_mul hmul
  have hmulL : (((rho_d + (rho_s * ((cosH * cosH) / 65536)) / 65536) * cosI) / 65536) * L_in ≤
      65536 * L_in := Nat.mul_le_mul_right L_in hbrdf
  exact Nat.div_le_of_le_mul hmulL

/-- Truncating fixed-point `fixedPbrLout` is always `≤` exact rational `OpticsPBR.outgoingRadiance`,
    so fixed-point rounding never creates artificial energy! -/
theorem fixedPbrLout_le_exact_radiance (rho_d rho_s cosI cosH L_in : Nat)
    (hsum : rho_d + rho_s ≤ 65536) :
    WRat.le (q16Rat (fixedPbrLout rho_d rho_s cosI cosH L_in))
      (OpticsPBR.outgoingRadiance (mkQ16Material rho_d rho_s hsum)
        (q16Rat cosI) (q16Rat cosH) (q16Rat L_in)) := by
  have hdiv : ∀ a b : Nat, WRat.le (q16Rat ((a * b) / 65536)) (q16Rat a * q16Rat b) := by
    intro a b
    show WRat.le (q16Rat ((a * b) / 65536)) (WRat.mul (q16Rat a) (q16Rat b))
    unfold WRat.le WRat.mul q16Rat; dsimp only
    have hq : ((a * b) / 65536) * 65536 ≤ a * b := Nat.div_mul_le_self (a * b) 65536
    have hqi : (((a * b) / 65536 : Nat) : Int) * 65536 ≤ (a : Int) * (b : Int) := by
      have : (((a * b) / 65536 * 65536 : Nat) : Int) ≤ ((a * b : Nat) : Int) := Int.ofNat_le.mpr hq
      simpa [Int.natCast_mul] using this
    have hmul := Int.mul_le_mul_of_nonneg_right hqi (Int.natCast_nonneg 65536)
    simpa [Int.mul_assoc] using hmul
  have hnonneg : ∀ n : Nat, WRat.le WRat.zero (q16Rat n) := fun n => by
    rw [WRat.zero_le_iff]; dsimp [q16Rat]; omega
  unfold fixedPbrLout OpticsPBR.outgoingRadiance OpticsPBR.brdfReflectance OpticsPBR.wratPow mkQ16Material
  dsimp only
  have hpow2 : WRat.eqv (q16Rat cosH * (q16Rat cosH * WRat.one)) (q16Rat cosH * q16Rat cosH) :=
    WRat.mul_eqv_mul (WRat.eqv_refl _) (WRat.mul_one _)
  have h1 : WRat.le (q16Rat ((cosH * cosH) / 65536)) (q16Rat cosH * (q16Rat cosH * WRat.one)) :=
    WRat.le_of_eqv_right (hdiv cosH cosH) (WRat.eqv_symm hpow2)
  have h2 : WRat.le (q16Rat ((rho_s * ((cosH * cosH) / 65536)) / 65536))
                    (q16Rat rho_s * (q16Rat cosH * (q16Rat cosH * WRat.one))) :=
    WRat.le_trans (hdiv rho_s _) (WRat.mul_le_mul_of_nonneg_left (hnonneg rho_s) h1)
  have haddEq : WRat.eqv (q16Rat (rho_d + (rho_s * ((cosH * cosH) / 65536)) / 65536))
                         (q16Rat rho_d + q16Rat ((rho_s * ((cosH * cosH) / 65536)) / 65536)) := by
    show WRat.eqv _ (WRat.add _ _)
    unfold WRat.eqv WRat.add q16Rat; dsimp only; omega
  have h3 : WRat.le (q16Rat (rho_d + (rho_s * ((cosH * cosH) / 65536)) / 65536))
                    (q16Rat rho_d + q16Rat rho_s * (q16Rat cosH * (q16Rat cosH * WRat.one))) :=
    WRat.le_of_eqv_left haddEq (WRat.add_le_add (WRat.le_refl _) h2)
  have h4 : WRat.le (q16Rat (((rho_d + (rho_s * ((cosH * cosH) / 65536)) / 65536) * cosI) / 65536))
                    ((q16Rat rho_d + q16Rat rho_s * (q16Rat cosH * (q16Rat cosH * WRat.one))) * q16Rat cosI) :=
    WRat.le_trans (hdiv _ cosI) (WRat.mul_le_mul_of_nonneg_right (hnonneg cosI) h3)
  exact WRat.le_trans (hdiv _ L_in) (WRat.mul_le_mul_of_nonneg_right (hnonneg L_in) h4)

/-! ## Symbolic RV64IM Execution Proof for `optics_pbr_cel.bin` -/

private theorem fetch_at_code (s : MachineState) (k : Nat) (i : Instr)
    (hc : s.code = loadWords CODE_BASE opticsPbrCelWords)
    (hp : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * k))
    (hk : opticsPbrCelWords[k]? = some (encode i))
    (hb : 4 * k < 2 ^ 64) :
    s.code s.pc = some (encode i) := by
  rw [hc, hp, loadWords_at CODE_BASE opticsPbrCelWords k hb, hk]

private theorem mk_step_reg {s : MachineState} {rd : Reg} {v pc' : Word} {c : CostVec}
    (hrd : rd ≠ .x0) (hstep : step s = some (((s.setReg rd v).setPC pc').addCost c)) :
    ∃ s', step s = some s' ∧ s'.pc = pc' ∧ s'.code = s.code ∧ s'.mem = s.mem ∧
      s'.cost = s.cost + c ∧ (∀ r, s'.getReg r = if r = rd then v else s.getReg r) :=
  ⟨_, hstep, rfl, by simp, by simp, by simp, fun r => by by_cases h : r = rd <;> simp [h, hrd]⟩

private theorem mk_step_pc {s : MachineState} {pc' : Word} {c : CostVec}
    (hstep : step s = some ((s.setPC pc').addCost c)) :
    ∃ s', step s = some s' ∧ s'.pc = pc' ∧ s'.code = s.code ∧ s'.mem = s.mem ∧
      s'.cost = s.cost + c ∧ (∀ r, s'.getReg r = s.getReg r) :=
  ⟨_, hstep, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem mk_step_mem {s : MachineState} {m' : Word → BitVec 8} {pc' : Word} {c : CostVec}
    (hstep : step s = some (((s.setMem m').setPC pc').addCost c)) :
    ∃ s', step s = some s' ∧ s'.pc = pc' ∧ s'.code = s.code ∧ s'.mem = m' ∧
      s'.cost = s.cost + c ∧ (∀ r, s'.getReg r = s.getReg r) :=
  ⟨_, hstep, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem bv_ofNat_add (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]

private theorem bv_ofNat_mul (a b : Nat) :
    BitVec.ofNat 64 a * BitVec.ofNat 64 b = BitVec.ofNat 64 (a * b) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, BitVec.toNat_ofNat]

private theorem bv_srli16 (n : Nat) (hn : n < 2 ^ 64) :
    BitVec.ushiftRight (BitVec.ofNat 64 n) (16#6 : BitVec 6).toNat = BitVec.ofNat 64 (n / 65536) := by
  apply BitVec.eq_of_toNat_eq
  change ((BitVec.ofNat 64 n) >>> 16).toNat = (BitVec.ofNat 64 (n / 65536)).toNat
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]

private theorem out_disj3 (i j : Nat) (hi : i < 3) (hj : j < 3) (hne : i ≠ j) :
    (OUT_BASE + BitVec.ofNat 64 (8 * j)).toNat + 8 ≤ 2 ^ 64 ∧
    (OUT_BASE + BitVec.ofNat 64 (8 * i)).toNat + 8 ≤ 2 ^ 64 ∧
    ((OUT_BASE + BitVec.ofNat 64 (8 * j)).toNat + 8 ≤ (OUT_BASE + BitVec.ofNat 64 (8 * i)).toNat ∨
     (OUT_BASE + BitVec.ofNat 64 (8 * i)).toNat + 8 ≤ (OUT_BASE + BitVec.ofNat 64 (8 * j)).toNat) := by
  have hout : OUT_BASE.toNat = 0x40004000 := rfl
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  refine ⟨by omega, by omega, ?_⟩
  by_cases h : j < i
  · left; omega
  · right; omega

private theorem readOutWords_write3 (m : Word → BitVec 8) (w0 w1 w2 : Word) :
    let m1 := writeDword m  (OUT_BASE + BitVec.signExtend 64 0#12) w0
    let m2 := writeDword m1 (OUT_BASE + BitVec.signExtend 64 8#12) w1
    let m3 := writeDword m2 (OUT_BASE + BitVec.signExtend 64 16#12) w2
    readOutWords m3 3 = [w0, w1, w2] := by
  intro m1 m2 m3
  have a0 : OUT_BASE + BitVec.signExtend 64 0#12 = OUT_BASE + BitVec.ofNat 64 (8 * 0) := rfl
  have a1 : OUT_BASE + BitVec.signExtend 64 8#12 = OUT_BASE + BitVec.ofNat 64 (8 * 1) := rfl
  have a2 : OUT_BASE + BitVec.signExtend 64 16#12 = OUT_BASE + BitVec.ofNat 64 (8 * 2) := rfl
  have r0 : readDword m3 (OUT_BASE + BitVec.ofNat 64 (8 * 0)) = w0 := by
    simp only [m3, m2, m1, a0, a1, a2]
    have ⟨d1, d2, d3⟩ := out_disj3 0 2 (by decide) (by decide) (by decide)
    have ⟨e1, e2, e3⟩ := out_disj3 0 1 (by decide) (by decide) (by decide)
    rw [readDword_writeDword_disjoint _ _ _ _ d1 d2 d3,
        readDword_writeDword_disjoint _ _ _ _ e1 e2 e3,
        readDword_writeDword_same]
  have r1 : readDword m3 (OUT_BASE + BitVec.ofNat 64 (8 * 1)) = w1 := by
    simp only [m3, m2, a1, a2]
    have ⟨d1, d2, d3⟩ := out_disj3 1 2 (by decide) (by decide) (by decide)
    rw [readDword_writeDword_disjoint _ _ _ _ d1 d2 d3, readDword_writeDword_same]
  have r2 : readDword m3 (OUT_BASE + BitVec.ofNat 64 (8 * 2)) = w2 := by
    simp only [m3, a2]; exact readDword_writeDword_same _ _ _
  change [readDword m3 (OUT_BASE + BitVec.ofNat 64 (8 * 0)),
          readDword m3 (OUT_BASE + BitVec.ofNat 64 (8 * 1)),
          readDword m3 (OUT_BASE + BitVec.ofNat 64 (8 * 2))] = [w0, w1, w2]
  rw [r0, r1, r2]

/-- Epilogue from idx 29..35: writes `cel_lvl`, applies silhouette edge rule, writes `pixel`,
    returns `x10 = pixel`. -/
private theorem step_cel_silhouette_epilogue (s : MachineState) (m0 : Word → BitVec 8)
    (lout celLvl absNdotV : Nat) (habs : absNdotV ≤ 65536)
    (hcode : s.code = loadWords CODE_BASE opticsPbrCelWords)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * 29))
    (hx1 : s.getReg .x1 = HALT_ADDR)
    (hx6 : s.getReg .x6 = BitVec.ofNat 64 celLvl)
    (hx16 : s.getReg .x16 = OUT_BASE)
    (hx30 : s.getReg .x30 = BitVec.ofNat 64 absNdotV)
    (hmem : s.mem = writeDword m0 (OUT_BASE + BitVec.signExtend 64 0#12) (BitVec.ofNat 64 lout)) :
    ∃ steps s', stepN steps s = some s' ∧ s'.pc = HALT_ADDR ∧
      let pix := if absNdotV ≤ 16384 then 0 else celLvl
      s'.getReg .x10 = BitVec.ofNat 64 pix ∧
      readOutWords s'.mem 3 = [BitVec.ofNat 64 lout, BitVec.ofNat 64 celLvl, BitVec.ofNat 64 pix] := by
  -- Step 29: SD x16, x6, 8
  obtain ⟨s1, hs1, hp1', hc1, hm1, _, hr1⟩ :=
    mk_step_mem (step_SD s .x16 .x6 8#12 (fetch_at_code s 29 _ hcode hpc rfl (by decide))
      (by rw [hx16]; exact outBase_valid_dword 1 (by decide)))
  have hp1 : s1.pc = CODE_BASE + BitVec.ofNat 64 (4 * 30) := by rw [hp1', hpc]; rfl
  -- Step 30: LUI x31, 4 -> 16384#64
  obtain ⟨s2, hs2, hp2', hc2, hm2, _, hr2⟩ :=
    mk_step_reg (by decide) (step_LUI s1 .x31 4#20 (fetch_at_code s1 30 _ (hc1.trans hcode) hp1 rfl (by decide)))
  have hp2 : s2.pc = CODE_BASE + BitVec.ofNat 64 (4 * 31) := by rw [hp2', hp1]; rfl
  have hx31_2 : s2.getReg .x31 = 16384#64 := by rw [hr2, ite_eq_left rfl]; rfl
  have hx30_2 : s2.getReg .x30 = BitVec.ofNat 64 absNdotV := by rw [hr2, ite_eq_right (by decide), hr1, hx30]
  -- Step 31: BLTU x31, x30, 8 -> idx 33 if 16384 < absNdotV
  obtain ⟨s3, hs3, hp3', hc3, hm3, _, hr3⟩ :=
    mk_step_pc (step_BLTU s2 .x31 .x30 8#13 (fetch_at_code s2 31 _ (hc2.trans (hc1.trans hcode)) hp2 rfl (by decide))
      rfl (by intro _; rw [hp2]; rfl))
  have hultEq : BitVec.ult (s2.getReg .x31) (s2.getReg .x30) = decide (16384 < absNdotV) := by
    rw [hx31_2, hx30_2]; unfold BitVec.ult
    have h16 : (16384#64 : Word).toNat = 16384 := rfl
    rw [h16, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hcode3 : s3.code = loadWords CODE_BASE opticsPbrCelWords := hc3.trans (hc2.trans (hc1.trans hcode))
  have hmem3 : s3.mem = writeDword (writeDword m0 (OUT_BASE + BitVec.signExtend 64 0#12) (BitVec.ofNat 64 lout))
      (OUT_BASE + BitVec.signExtend 64 8#12) (BitVec.ofNat 64 celLvl) := by
    rw [hm3, hm2, hm1, hx16, hx6, hmem]
  have h3steps : stepN 3 s = some s3 := by
    rw [stepN_cons 2 s s1 hs1, stepN_cons 1 s1 s2 hs2, stepN_cons 0 s2 s3 hs3, stepN_zero]
  have finishAt33 : ∀ (t : MachineState) (pixVal : Nat),
      t.code = loadWords CODE_BASE opticsPbrCelWords →
      t.pc = CODE_BASE + BitVec.ofNat 64 (4 * 33) →
      t.getReg .x1 = HALT_ADDR →
      t.getReg .x6 = BitVec.ofNat 64 pixVal →
      t.getReg .x16 = OUT_BASE →
      t.mem = s3.mem →
      ∃ sf, stepN 3 t = some sf ∧ sf.pc = HALT_ADDR ∧
        sf.getReg .x10 = BitVec.ofNat 64 pixVal ∧
        readOutWords sf.mem 3 = [BitVec.ofNat 64 lout, BitVec.ofNat 64 celLvl, BitVec.ofNat 64 pixVal] := by
    intro t pixVal hct hpt hx1t hx6t hx16t hmt
    obtain ⟨t1, ht1, hpt1', hct1, hmt1, _, hrt1⟩ :=
      mk_step_mem (step_SD t .x16 .x6 16#12 (fetch_at_code t 33 _ hct hpt rfl (by decide))
        (by rw [hx16t]; exact outBase_valid_dword 2 (by decide)))
    have hpt1 : t1.pc = CODE_BASE + BitVec.ofNat 64 (4 * 34) := by rw [hpt1', hpt]; rfl
    obtain ⟨t2, ht2, hpt2', hct2, hmt2, _, hrt2⟩ :=
      mk_step_reg (by decide) (step_ADDI t1 .x10 .x6 0#12 (fetch_at_code t1 34 _ (hct1.trans hct) hpt1 rfl (by decide)))
    have hpt2 : t2.pc = CODE_BASE + BitVec.ofNat 64 (4 * 35) := by rw [hpt2', hpt1]; rfl
    have hx1_t2 : t2.getReg .x1 = HALT_ADDR := by rw [hrt2, ite_eq_right (by decide), hrt1, hx1t]
    have hjalr := step_JALR t2 .x0 .x1 0#12
      (fetch_at_code t2 35 _ (hct2.trans (hct1.trans hct)) hpt2 rfl (by decide)) (by rw [hx1_t2]; rfl)
    simp only [MachineState.setReg_x0] at hjalr
    obtain ⟨t3, ht3, hpt3', _, hmt3, _, hrt3⟩ := mk_step_pc hjalr
    refine ⟨t3, by rw [stepN_cons 2 t t1 ht1, stepN_cons 1 t1 t2 ht2, stepN_cons 0 t2 t3 ht3, stepN_zero],
      by rw [hpt3', hx1_t2]; rfl, ?_, ?_⟩
    · rw [hrt3, hrt2, ite_eq_left rfl, hrt1, hx6t]
      have h0 : BitVec.signExtend 64 0#12 = 0#64 := rfl
      rw [h0, BitVec.add_zero]
    · rw [hmt3, hmt2, hmt1, hmt, hmem3, hx16t, hx6t]
      exact readOutWords_write3 m0 (BitVec.ofNat 64 lout) (BitVec.ofNat 64 celLvl) (BitVec.ofNat 64 pixVal)
  by_cases hsil : absNdotV ≤ 16384
  · have hnotGt : ¬ (16384 < absNdotV) := by omega
    have hp3 : s3.pc = CODE_BASE + BitVec.ofNat 64 (4 * 32) := by
      rw [hp3', hultEq]; simp [hnotGt, hp2]; rfl
    obtain ⟨s4, hs4, hp4', hc4, hm4, _, hr4⟩ :=
      mk_step_reg (by decide) (step_ADDI s3 .x6 .x0 0#12 (fetch_at_code s3 32 _ hcode3 hp3 rfl (by decide)))
    have hp4 : s4.pc = CODE_BASE + BitVec.ofNat 64 (4 * 33) := by rw [hp4', hp3]; rfl
    obtain ⟨sf, hrf, hpcf, hx10f, houtf⟩ := finishAt33 s4 0 (hc4.trans hcode3) hp4
      (by rw [hr4, ite_eq_right (by decide), hr3, hr2, ite_eq_right (by decide), hr1, hx1])
      (by rw [hr4, ite_eq_left rfl, MachineState.getReg_x0]; rfl)
      (by rw [hr4, ite_eq_right (by decide), hr3, hr2, ite_eq_right (by decide), hr1, hx16])
      hm4
    refine ⟨3 + 1 + 3, sf, stepN_trans (stepN_trans h3steps (by rw [stepN_one]; exact hs4)) hrf,
      hpcf, by simp [hsil, hx10f], by simp [hsil, houtf]⟩
  · have hgt : 16384 < absNdotV := by omega
    have hp3 : s3.pc = CODE_BASE + BitVec.ofNat 64 (4 * 33) := by
      rw [hp3', hultEq]; simp [hgt, hp2]; rfl
    obtain ⟨sf, hrf, hpcf, hx10f, houtf⟩ := finishAt33 s3 celLvl hcode3 hp3
      (by rw [hr3, hr2, ite_eq_right (by decide), hr1, hx1])
      (by rw [hr3, hr2, ite_eq_right (by decide), hr1, hx6])
      (by rw [hr3, hr2, ite_eq_right (by decide), hr1, hx16])
      rfl
    refine ⟨3 + 3, sf, stepN_trans h3steps hrf, hpcf, by simp [hsil, hx10f], by simp [hsil, houtf]⟩

/-- End-to-end symbolic RV64IM theorem for `optics_pbr_cel.bin`:
    for ALL physically admissible Q16.16 pixel inputs (`rho_d + rho_s ≤ 65536`, `cosI, cosH, L_in, absNdotV ≤ 65536`),
    executing `opticsPbrCelWords` halts at `HALT_ADDR`, writes `[L_out, cel_lvl, pixel]` to `OUT_BASE`,
    conserves energy (`L_out ≤ L_in` and `q16Rat L_out ≤ OpticsPBR.outgoingRadiance ...`), and
    matches `CelStyle.celQuantize celRamp4 celDefault4` + the silhouette edge rule! -/
theorem optics_pbr_cel_rv64_verified (rho_d rho_s cosI cosH L_in absNdotV : Nat)
    (hsum : rho_d + rho_s ≤ 65536)
    (hcosI : cosI ≤ 65536) (hcosH : cosH ≤ 65536)
    (hLin : L_in ≤ 65536) (habs : absNdotV ≤ 65536) :
    let ws : List Word :=
      [ BitVec.ofNat 64 rho_d, BitVec.ofNat 64 rho_s, BitVec.ofNat 64 cosI
      , BitVec.ofNat 64 cosH, BitVec.ofNat 64 L_in, BitVec.ofNat 64 absNdotV ]
    let lout := fixedPbrLout rho_d rho_s cosI cosH L_in
    let cel := fixedCelLevel lout
    let pix := fixedShaderPixel lout absNdotV
    lout ≤ L_in ∧
    WRat.le (q16Rat lout)
      (OpticsPBR.outgoingRadiance (mkQ16Material rho_d rho_s hsum)
        (q16Rat cosI) (q16Rat cosH) (q16Rat L_in)) ∧
    q16Rat cel = CelStyle.celQuantize celRamp4 celDefault4 (q16Rat lout) ∧
    ∃ steps s',
      stepN steps (initPureState opticsPbrCelWords { arrays := [ws], scalars := [] }) = some s' ∧
      s'.pc = HALT_ADDR ∧
      s'.getReg .x10 = BitVec.ofNat 64 pix ∧
      readOutWords s'.mem 3 = [BitVec.ofNat 64 lout, BitVec.ofNat 64 cel, BitVec.ofNat 64 pix] := by
  intro ws lout cel pix
  have hcons := fixedPbrLout_energy_conserving rho_d rho_s cosI cosH L_in hsum hcosI hcosH
  have hleEx := fixedPbrLout_le_exact_radiance rho_d rho_s cosI cosH L_in hsum
  have hcelEq := fixedCelLevel_eq_celQuantize lout
  refine ⟨hcons, hleEx, hcelEq, ?_⟩
  let s0 := initPureState opticsPbrCelWords { arrays := [ws], scalars := [] }
  have hcode0 : s0.code = loadWords CODE_BASE opticsPbrCelWords := rfl
  have hmem0 : s0.mem = initMemWords IN_BASE ws := by simp [s0]
  have hx10_0 : s0.getReg .x10 = IN_BASE := rfl
  have hld0 : readDword s0.mem (IN_BASE + BitVec.signExtend 64 0#12) = BitVec.ofNat 64 rho_d := by
    rw [hmem0]; exact readDword_initPureMem ws 0 (by simp [ws]) (by simp [ws, MAX_ARRAY_LEN])
  have hld1 : readDword s0.mem (IN_BASE + BitVec.signExtend 64 8#12) = BitVec.ofNat 64 rho_s := by
    rw [hmem0]; exact readDword_initPureMem ws 1 (by simp [ws]) (by simp [ws, MAX_ARRAY_LEN])
  have hld2 : readDword s0.mem (IN_BASE + BitVec.signExtend 64 16#12) = BitVec.ofNat 64 cosI := by
    rw [hmem0]; exact readDword_initPureMem ws 2 (by simp [ws]) (by simp [ws, MAX_ARRAY_LEN])
  have hld3 : readDword s0.mem (IN_BASE + BitVec.signExtend 64 24#12) = BitVec.ofNat 64 cosH := by
    rw [hmem0]; exact readDword_initPureMem ws 3 (by simp [ws]) (by simp [ws, MAX_ARRAY_LEN])
  have hld4 : readDword s0.mem (IN_BASE + BitVec.signExtend 64 32#12) = BitVec.ofNat 64 L_in := by
    rw [hmem0]; exact readDword_initPureMem ws 4 (by simp [ws]) (by simp [ws, MAX_ARRAY_LEN])
  have hld5 : readDword s0.mem (IN_BASE + BitVec.signExtend 64 40#12) = BitVec.ofNat 64 absNdotV := by
    rw [hmem0]; exact readDword_initPureMem ws 5 (by simp [ws]) (by simp [ws, MAX_ARRAY_LEN])
  -- Steps 0..5: 6 LDs
  obtain ⟨s1, hs1, hp1', hc1, hm1, _, hr1⟩ :=
    mk_step_reg (by decide) (step_LD s0 .x5 .x10 0#12 (fetch_at_code s0 0 _ hcode0 (by simp [s0]) rfl (by decide)) (inBase_valid_dword 0 (by decide)))
  have hp1 : s1.pc = CODE_BASE + BitVec.ofNat 64 (4 * 1) := by rw [hp1']; rfl
  obtain ⟨s2, hs2, hp2', hc2, hm2, _, hr2⟩ :=
    mk_step_reg (by decide) (step_LD s1 .x6 .x10 8#12 (fetch_at_code s1 1 _ (hc1.trans hcode0) hp1 rfl (by decide)) (by rw [hr1]; simp [s0]; exact inBase_valid_dword 1 (by decide)))
  have hp2 : s2.pc = CODE_BASE + BitVec.ofNat 64 (4 * 2) := by rw [hp2', hp1]; rfl
  obtain ⟨s3, hs3, hp3', hc3, hm3, _, hr3⟩ :=
    mk_step_reg (by decide) (step_LD s2 .x7 .x10 16#12 (fetch_at_code s2 2 _ (hc2.trans (hc1.trans hcode0)) hp2 rfl (by decide)) (by rw [hr2, hr1]; simp [s0]; exact inBase_valid_dword 2 (by decide)))
  have hp3 : s3.pc = CODE_BASE + BitVec.ofNat 64 (4 * 3) := by rw [hp3', hp2]; rfl
  obtain ⟨s4, hs4, hp4', hc4, hm4, _, hr4⟩ :=
    mk_step_reg (by decide) (step_LD s3 .x28 .x10 24#12 (fetch_at_code s3 3 _ (hc3.trans (hc2.trans (hc1.trans hcode0))) hp3 rfl (by decide)) (by rw [hr3, hr2, hr1]; simp [s0]; exact inBase_valid_dword 3 (by decide)))
  have hp4 : s4.pc = CODE_BASE + BitVec.ofNat 64 (4 * 4) := by rw [hp4', hp3]; rfl
  obtain ⟨s5, hs5, hp5', hc5, hm5, _, hr5⟩ :=
    mk_step_reg (by decide) (step_LD s4 .x29 .x10 32#12 (fetch_at_code s4 4 _ (hc4.trans (hc3.trans (hc2.trans (hc1.trans hcode0)))) hp4 rfl (by decide)) (by rw [hr4, hr3, hr2, hr1]; simp [s0]; exact inBase_valid_dword 4 (by decide)))
  have hp5 : s5.pc = CODE_BASE + BitVec.ofNat 64 (4 * 5) := by rw [hp5', hp4]; rfl
  obtain ⟨s6, hs6, hp6', hc6, hm6, _, hr6⟩ :=
    mk_step_reg (by decide) (step_LD s5 .x30 .x10 40#12 (fetch_at_code s5 5 _ (hc5.trans (hc4.trans (hc3.trans (hc2.trans (hc1.trans hcode0))))) hp5 rfl (by decide)) (by rw [hr5, hr4, hr3, hr2, hr1]; simp [s0]; exact inBase_valid_dword 5 (by decide)))
  have hp6 : s6.pc = CODE_BASE + BitVec.ofNat 64 (4 * 6) := by rw [hp6', hp5]; rfl
  have hcode6 : s6.code = loadWords CODE_BASE opticsPbrCelWords :=
    hc6.trans (hc5.trans (hc4.trans (hc3.trans (hc2.trans (hc1.trans hcode0)))))
  have hx1_6 : s6.getReg .x1 = HALT_ADDR := by
    rw [hr6, ite_eq_right (by decide), hr5, ite_eq_right (by decide), hr4, ite_eq_right (by decide),
        hr3, ite_eq_right (by decide), hr2, ite_eq_right (by decide), hr1, ite_eq_right (by decide)]; rfl
  have hx16_6 : s6.getReg .x16 = OUT_BASE := by
    rw [hr6, ite_eq_right (by decide), hr5, ite_eq_right (by decide), hr4, ite_eq_right (by decide),
        hr3, ite_eq_right (by decide), hr2, ite_eq_right (by decide), hr1, ite_eq_right (by decide)]; rfl
  have hx5_6 : s6.getReg .x5 = BitVec.ofNat 64 rho_d := by
    rw [hr6, ite_eq_right (by decide), hr5, ite_eq_right (by decide), hr4, ite_eq_right (by decide),
        hr3, ite_eq_right (by decide), hr2, ite_eq_right (by decide), hr1, ite_eq_left rfl, hx10_0, hld0]
  have hx6_6 : s6.getReg .x6 = BitVec.ofNat 64 rho_s := by
    rw [hr6, ite_eq_right (by decide), hr5, ite_eq_right (by decide), hr4, ite_eq_right (by decide),
        hr3, ite_eq_right (by decide), hr2, ite_eq_left rfl, hr1, ite_eq_right (by decide), hm1, hx10_0, hld1]
  have hx7_6 : s6.getReg .x7 = BitVec.ofNat 64 cosI := by
    rw [hr6, ite_eq_right (by decide), hr5, ite_eq_right (by decide), hr4, ite_eq_right (by decide),
        hr3, ite_eq_left rfl, hr2, ite_eq_right (by decide), hr1, ite_eq_right (by decide), hm2, hm1, hx10_0, hld2]
  have hx28_6 : s6.getReg .x28 = BitVec.ofNat 64 cosH := by
    rw [hr6, ite_eq_right (by decide), hr5, ite_eq_right (by decide), hr4, ite_eq_left rfl,
        hr3, ite_eq_right (by decide), hr2, ite_eq_right (by decide), hr1, ite_eq_right (by decide), hm3, hm2, hm1, hx10_0, hld3]
  have hx29_6 : s6.getReg .x29 = BitVec.ofNat 64 L_in := by
    rw [hr6, ite_eq_right (by decide), hr5, ite_eq_left rfl, hr4, ite_eq_right (by decide),
        hr3, ite_eq_right (by decide), hr2, ite_eq_right (by decide), hr1, ite_eq_right (by decide), hm4, hm3, hm2, hm1, hx10_0, hld4]
  have hx30_6 : s6.getReg .x30 = BitVec.ofNat 64 absNdotV := by
    rw [hr6, ite_eq_left rfl, hr5, ite_eq_right (by decide), hr4, ite_eq_right (by decide),
        hr3, ite_eq_right (by decide), hr2, ite_eq_right (by decide), hr1, ite_eq_right (by decide), hm5, hm4, hm3, hm2, hm1, hx10_0, hld5]
  -- Overflow-freedom bounds for each intermediate product
  have hcosH2Lt : cosH * cosH < 2 ^ 64 := by
    have : cosH * cosH ≤ 65536 * 65536 := Nat.mul_le_mul hcosH hcosH; omega
  have hspLe : (cosH * cosH) / 65536 ≤ 65536 :=
    Nat.div_le_of_le_mul (Nat.mul_le_mul hcosH hcosH)
  have hrspLt : rho_s * ((cosH * cosH) / 65536) < 2 ^ 64 := by
    have : rho_s * ((cosH * cosH) / 65536) ≤ 65536 * 65536 := Nat.mul_le_mul (by omega) hspLe; omega
  have hstLe : (rho_s * ((cosH * cosH) / 65536)) / 65536 ≤ rho_s := by
    have : rho_s * ((cosH * cosH) / 65536) ≤ 65536 * rho_s := by
      rw [Nat.mul_comm 65536 rho_s]; exact Nat.mul_le_mul_left rho_s hspLe
    exact Nat.div_le_of_le_mul this
  have hsumLe : rho_d + (rho_s * ((cosH * cosH) / 65536)) / 65536 ≤ 65536 := by omega
  have hbiLt : (rho_d + (rho_s * ((cosH * cosH) / 65536)) / 65536) * cosI < 2 ^ 64 := by
    have : (rho_d + (rho_s * ((cosH * cosH) / 65536)) / 65536) * cosI ≤ 65536 * 65536 :=
      Nat.mul_le_mul hsumLe hcosI; omega
  have hbrdfLe : ((rho_d + (rho_s * ((cosH * cosH) / 65536)) / 65536) * cosI) / 65536 ≤ 65536 :=
    Nat.div_le_of_le_mul (Nat.mul_le_mul hsumLe hcosI)
  have hblLt : (((rho_d + (rho_s * ((cosH * cosH) / 65536)) / 65536) * cosI) / 65536) * L_in < 2 ^ 64 := by
    have : (((rho_d + (rho_s * ((cosH * cosH) / 65536)) / 65536) * cosI) / 65536) * L_in ≤ 65536 * 65536 :=
      Nat.mul_le_mul hbrdfLe hLin; omega
  -- Steps 6..15: PBR BRDF arithmetic + SD OUT_BASE[0]
  obtain ⟨s7, hs7, hp7', hc7, hm7, _, hr7⟩ :=
    mk_step_reg (by decide) (step_MUL s6 .x28 .x28 .x28 (fetch_at_code s6 6 _ hcode6 hp6 rfl (by decide)))
  have hp7 : s7.pc = CODE_BASE + BitVec.ofNat 64 (4 * 7) := by rw [hp7', hp6]; rfl
  obtain ⟨s8, hs8, hp8', hc8, hm8, _, hr8⟩ :=
    mk_step_reg (by decide) (step_SRLI s7 .x28 .x28 16#6 (fetch_at_code s7 7 _ (hc7.trans hcode6) hp7 rfl (by decide)))
  have hp8 : s8.pc = CODE_BASE + BitVec.ofNat 64 (4 * 8) := by rw [hp8', hp7]; rfl
  have hx28_8 : s8.getReg .x28 = BitVec.ofNat 64 ((cosH * cosH) / 65536) := by
    rw [hr8, ite_eq_left rfl, hr7, ite_eq_left rfl, hx28_6, bv_ofNat_mul, bv_srli16 _ hcosH2Lt]
  obtain ⟨s9, hs9, hp9', hc9, hm9, _, hr9⟩ :=
    mk_step_reg (by decide) (step_MUL s8 .x6 .x6 .x28 (fetch_at_code s8 8 _ (hc8.trans (hc7.trans hcode6)) hp8 rfl (by decide)))
  have hp9 : s9.pc = CODE_BASE + BitVec.ofNat 64 (4 * 9) := by rw [hp9', hp8]; rfl
  obtain ⟨s10, hs10, hp10', hc10, hm10, _, hr10⟩ :=
    mk_step_reg (by decide) (step_SRLI s9 .x6 .x6 16#6 (fetch_at_code s9 9 _ (hc9.trans (hc8.trans (hc7.trans hcode6))) hp9 rfl (by decide)))
  have hp10 : s10.pc = CODE_BASE + BitVec.ofNat 64 (4 * 10) := by rw [hp10', hp9]; rfl
  have hx6_10 : s10.getReg .x6 = BitVec.ofNat 64 ((rho_s * ((cosH * cosH) / 65536)) / 65536) := by
    rw [hr10, ite_eq_left rfl, hr9, ite_eq_left rfl, hr8, ite_eq_right (by decide), hr7, ite_eq_right (by decide), hx6_6, hx28_8, bv_ofNat_mul, bv_srli16 _ hrspLt]
  obtain ⟨s11, hs11, hp11', hc11, hm11, _, hr11⟩ :=
    mk_step_reg (by decide) (step_ADD s10 .x5 .x5 .x6 (fetch_at_code s10 10 _ (hc10.trans (hc9.trans (hc8.trans (hc7.trans hcode6)))) hp10 rfl (by decide)))
  have hp11 : s11.pc = CODE_BASE + BitVec.ofNat 64 (4 * 11) := by rw [hp11', hp10]; rfl
  obtain ⟨s12, hs12, hp12', hc12, hm12, _, hr12⟩ :=
    mk_step_reg (by decide) (step_MUL s11 .x5 .x5 .x7 (fetch_at_code s11 11 _ (hc11.trans (hc10.trans (hc9.trans (hc8.trans (hc7.trans hcode6))))) hp11 rfl (by decide)))
  have hp12 : s12.pc = CODE_BASE + BitVec.ofNat 64 (4 * 12) := by rw [hp12', hp11]; rfl
  obtain ⟨s13, hs13, hp13', hc13, hm13, _, hr13⟩ :=
    mk_step_reg (by decide) (step_SRLI s12 .x5 .x5 16#6 (fetch_at_code s12 12 _ (hc12.trans (hc11.trans (hc10.trans (hc9.trans (hc8.trans (hc7.trans hcode6)))))) hp12 rfl (by decide)))
  have hp13 : s13.pc = CODE_BASE + BitVec.ofNat 64 (4 * 13) := by rw [hp13', hp12]; rfl
  have hx5_10 : s10.getReg .x5 = BitVec.ofNat 64 rho_d := by
    rw [hr10, ite_eq_right (by decide), hr9, ite_eq_right (by decide), hr8, ite_eq_right (by decide), hr7, ite_eq_right (by decide), hx5_6]
  have hx7_11 : s11.getReg .x7 = BitVec.ofNat 64 cosI := by
    rw [hr11, ite_eq_right (by decide), hr10, ite_eq_right (by decide), hr9, ite_eq_right (by decide),
        hr8, ite_eq_right (by decide), hr7, ite_eq_right (by decide), hx7_6]
  have hx5_11 : s11.getReg .x5 = BitVec.ofNat 64 (rho_d + (rho_s * ((cosH * cosH) / 65536)) / 65536) := by
    rw [hr11, ite_eq_left rfl, hx5_10, hx6_10, bv_ofNat_add]
  have hx5_12 : s12.getReg .x5 = BitVec.ofNat 64 ((rho_d + (rho_s * ((cosH * cosH) / 65536)) / 65536) * cosI) := by
    rw [hr12, ite_eq_left rfl, hx5_11, hx7_11, bv_ofNat_mul]
  have hx5_13 : s13.getReg .x5 = BitVec.ofNat 64 (((rho_d + (rho_s * ((cosH * cosH) / 65536)) / 65536) * cosI) / 65536) := by
    rw [hr13, ite_eq_left rfl, hx5_12, bv_srli16 _ hbiLt]
  obtain ⟨s14, hs14, hp14', hc14, hm14, _, hr14⟩ :=
    mk_step_reg (by decide) (step_MUL s13 .x5 .x5 .x29 (fetch_at_code s13 13 _ (hc13.trans (hc12.trans (hc11.trans (hc10.trans (hc9.trans (hc8.trans (hc7.trans hcode6))))))) hp13 rfl (by decide)))
  have hp14 : s14.pc = CODE_BASE + BitVec.ofNat 64 (4 * 14) := by rw [hp14', hp13]; rfl
  obtain ⟨s15, hs15, hp15', hc15, hm15, _, hr15⟩ :=
    mk_step_reg (by decide) (step_SRLI s14 .x5 .x5 16#6 (fetch_at_code s14 14 _ (hc14.trans (hc13.trans (hc12.trans (hc11.trans (hc10.trans (hc9.trans (hc8.trans (hc7.trans hcode6)))))))) hp14 rfl (by decide)))
  have hp15 : s15.pc = CODE_BASE + BitVec.ofNat 64 (4 * 15) := by rw [hp15', hp14]; rfl
  have hx29_13 : s13.getReg .x29 = BitVec.ofNat 64 L_in := by
    rw [hr13, ite_eq_right (by decide), hr12, ite_eq_right (by decide), hr11, ite_eq_right (by decide),
        hr10, ite_eq_right (by decide), hr9, ite_eq_right (by decide), hr8, ite_eq_right (by decide), hr7, ite_eq_right (by decide), hx29_6]
  have hx5_14 : s14.getReg .x5 = BitVec.ofNat 64 ((((rho_d + (rho_s * ((cosH * cosH) / 65536)) / 65536) * cosI) / 65536) * L_in) := by
    rw [hr14, ite_eq_left rfl, hx5_13, hx29_13, bv_ofNat_mul]
  have hx5_15 : s15.getReg .x5 = BitVec.ofNat 64 lout := by
    rw [hr15, ite_eq_left rfl, hx5_14, bv_srli16 _ hblLt]
    rfl
  have hcode15 : s15.code = loadWords CODE_BASE opticsPbrCelWords :=
    hc15.trans (hc14.trans (hc13.trans (hc12.trans (hc11.trans (hc10.trans (hc9.trans (hc8.trans (hc7.trans hcode6))))))))
  have hx16_15 : s15.getReg .x16 = OUT_BASE := by
    rw [hr15, ite_eq_right (by decide), hr14, ite_eq_right (by decide), hr13, ite_eq_right (by decide),
        hr12, ite_eq_right (by decide), hr11, ite_eq_right (by decide), hr10, ite_eq_right (by decide),
        hr9, ite_eq_right (by decide), hr8, ite_eq_right (by decide), hr7, ite_eq_right (by decide), hx16_6]
  -- Step 15: SD x16, x5, 0
  obtain ⟨s16, hs16, hp16', hc16, hm16, _, hr16⟩ :=
    mk_step_mem (step_SD s15 .x16 .x5 0#12 (fetch_at_code s15 15 _ hcode15 hp15 rfl (by decide))
      (by rw [hx16_15]; exact outBase_valid_dword 0 (by decide)))
  have hp16 : s16.pc = CODE_BASE + BitVec.ofNat 64 (4 * 16) := by rw [hp16', hp15]; rfl
  have hcode16 : s16.code = loadWords CODE_BASE opticsPbrCelWords := hc16.trans hcode15
  have hmem16 : s16.mem = writeDword s15.mem (OUT_BASE + BitVec.signExtend 64 0#12) (BitVec.ofNat 64 lout) := by
    rw [hm16, hx16_15, hx5_15]
  have hx1_16 : s16.getReg .x1 = HALT_ADDR := by
    rw [hr16, hr15, ite_eq_right (by decide), hr14, ite_eq_right (by decide), hr13, ite_eq_right (by decide),
        hr12, ite_eq_right (by decide), hr11, ite_eq_right (by decide), hr10, ite_eq_right (by decide),
        hr9, ite_eq_right (by decide), hr8, ite_eq_right (by decide), hr7, ite_eq_right (by decide), hx1_6]
  have hx5_16 : s16.getReg .x5 = BitVec.ofNat 64 lout := by rw [hr16, hx5_15]
  have hx16_16 : s16.getReg .x16 = OUT_BASE := by rw [hr16, hx16_15]
  have hx30_16 : s16.getReg .x30 = BitVec.ofNat 64 absNdotV := by
    rw [hr16, hr15, ite_eq_right (by decide), hr14, ite_eq_right (by decide), hr13, ite_eq_right (by decide),
        hr12, ite_eq_right (by decide), hr11, ite_eq_right (by decide), hr10, ite_eq_right (by decide),
        hr9, ite_eq_right (by decide), hr8, ite_eq_right (by decide), hr7, ite_eq_right (by decide), hx30_6]
  have h0_16 : stepN 16 s0 = some s16 := by
    have h0_6 : stepN 6 s0 = some s6 := by
      rw [stepN_cons 5 s0 s1 hs1, stepN_cons 4 s1 s2 hs2, stepN_cons 3 s2 s3 hs3,
          stepN_cons 2 s3 s4 hs4, stepN_cons 1 s4 s5 hs5, stepN_cons 0 s5 s6 hs6, stepN_zero]
    have h6_16 : stepN 10 s6 = some s16 := by
      rw [stepN_cons 9 s6 s7 hs7, stepN_cons 8 s7 s8 hs8, stepN_cons 7 s8 s9 hs9,
          stepN_cons 6 s9 s10 hs10, stepN_cons 5 s10 s11 hs11, stepN_cons 4 s11 s12 hs12,
          stepN_cons 3 s12 s13 hs13, stepN_cons 2 s13 s14 hs14, stepN_cons 1 s14 s15 hs15,
          stepN_cons 0 s15 s16 hs16, stepN_zero]
    exact stepN_trans h0_6 h6_16
  have hloutLt : lout ≤ 65536 := by omega
  -- Steps 16..28: 4-band cel ramp
  -- Band 1: LUI x31, 4 (16384); BLTU x31, x5, 12
  obtain ⟨s17, hs17, hp17', hc17, hm17, _, hr17⟩ :=
    mk_step_reg (by decide) (step_LUI s16 .x31 4#20 (fetch_at_code s16 16 _ hcode16 hp16 rfl (by decide)))
  have hp17 : s17.pc = CODE_BASE + BitVec.ofNat 64 (4 * 17) := by rw [hp17', hp16]; rfl
  obtain ⟨s18, hs18, hp18', hc18, hm18, _, hr18⟩ :=
    mk_step_pc (step_BLTU s17 .x31 .x5 12#13 (fetch_at_code s17 17 _ (hc17.trans hcode16) hp17 rfl (by decide)) rfl (by intro _; rw [hp17]; rfl))
  have hult1 : BitVec.ult (s17.getReg .x31) (s17.getReg .x5) = decide (16384 < lout) := by
    rw [hr17, ite_eq_left rfl, hr17, ite_eq_right (by decide), hx5_16]
    unfold BitVec.ult
    have h16k : (immU64 4#20).toNat = 16384 := rfl
    rw [h16k, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  by_cases hb1 : lout ≤ 16384
  · have hnot1 : ¬ (16384 < lout) := by omega
    have hp18 : s18.pc = CODE_BASE + BitVec.ofNat 64 (4 * 18) := by rw [hp18', hult1]; simp [hnot1, hp17]; rfl
    obtain ⟨s19, hs19, hp19', hc19, hm19, _, hr19⟩ :=
      mk_step_reg (by decide) (step_LUI s18 .x6 2#20 (fetch_at_code s18 18 _ (hc18.trans (hc17.trans hcode16)) hp18 rfl (by decide)))
    have hp19 : s19.pc = CODE_BASE + BitVec.ofNat 64 (4 * 19) := by rw [hp19', hp18]; rfl
    have hjal := step_JAL s19 .x0 40#21 (fetch_at_code s19 19 _ (hc19.trans (hc18.trans (hc17.trans hcode16))) hp19 rfl (by decide)) rfl (by rw [hp19]; rfl)
    simp only [MachineState.setReg_x0] at hjal
    obtain ⟨s20, hs20, hp20', hc20, hm20, _, hr20⟩ := mk_step_pc hjal
    have hp20 : s20.pc = CODE_BASE + BitVec.ofNat 64 (4 * 29) := by rw [hp20', hp19]; rfl
    have hcel1 : cel = 8192 := by simp [cel, fixedCelLevel, hb1]
    obtain ⟨stEpi, sf, hrEpi, hpcf, hx10f, houtf⟩ :=
      step_cel_silhouette_epilogue s20 s15.mem lout 8192 absNdotV habs
        (hc20.trans (hc19.trans (hc18.trans (hc17.trans hcode16)))) hp20
        (by rw [hr20, hr19, ite_eq_right (by decide), hr18, hr17, ite_eq_right (by decide), hx1_16])
        (by rw [hr20, hr19, ite_eq_left rfl]; rfl)
        (by rw [hr20, hr19, ite_eq_right (by decide), hr18, hr17, ite_eq_right (by decide), hx16_16])
        (by rw [hr20, hr19, ite_eq_right (by decide), hr18, hr17, ite_eq_right (by decide), hx30_16])
        (by rw [hm20, hm19, hm18, hm17, hmem16])
    refine ⟨16 + 4 + stEpi, sf,
      stepN_trans (stepN_trans h0_16
        (by rw [stepN_cons 3 s16 s17 hs17, stepN_cons 2 s17 s18 hs18, stepN_cons 1 s18 s19 hs19, stepN_cons 0 s19 s20 hs20, stepN_zero])) hrEpi,
      hpcf, by simpa [pix, fixedShaderPixel, fixedCelLevel, hb1] using hx10f,
      by simpa [pix, cel, fixedShaderPixel, fixedCelLevel, hb1] using houtf⟩
  · have hgt1 : 16384 < lout := by omega
    have hp18 : s18.pc = CODE_BASE + BitVec.ofNat 64 (4 * 20) := by rw [hp18', hult1]; simp [hgt1, hp17]; rfl
    -- Band 2: LUI x31, 8 (32768); BLTU x31, x5, 12
    obtain ⟨s19, hs19, hp19', hc19, hm19, _, hr19⟩ :=
      mk_step_reg (by decide) (step_LUI s18 .x31 8#20 (fetch_at_code s18 20 _ (hc18.trans (hc17.trans hcode16)) hp18 rfl (by decide)))
    have hp19 : s19.pc = CODE_BASE + BitVec.ofNat 64 (4 * 21) := by rw [hp19', hp18]; rfl
    obtain ⟨s20, hs20, hp20', hc20, hm20, _, hr20⟩ :=
      mk_step_pc (step_BLTU s19 .x31 .x5 12#13 (fetch_at_code s19 21 _ (hc19.trans (hc18.trans (hc17.trans hcode16))) hp19 rfl (by decide)) rfl (by intro _; rw [hp19]; rfl))
    have hult2 : BitVec.ult (s19.getReg .x31) (s19.getReg .x5) = decide (32768 < lout) := by
      rw [hr19, ite_eq_left rfl, hr19, ite_eq_right (by decide), hr18, hr17, ite_eq_right (by decide), hx5_16]
      unfold BitVec.ult
      have h32k : (immU64 8#20).toNat = 32768 := rfl
      rw [h32k, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    by_cases hb2 : lout ≤ 32768
    · have hnot2 : ¬ (32768 < lout) := by omega
      have hp20 : s20.pc = CODE_BASE + BitVec.ofNat 64 (4 * 22) := by rw [hp20', hult2]; simp [hnot2, hp19]; rfl
      obtain ⟨s21, hs21, hp21', hc21, hm21, _, hr21⟩ :=
        mk_step_reg (by decide) (step_LUI s20 .x6 6#20 (fetch_at_code s20 22 _ (hc20.trans (hc19.trans (hc18.trans (hc17.trans hcode16)))) hp20 rfl (by decide)))
      have hp21 : s21.pc = CODE_BASE + BitVec.ofNat 64 (4 * 23) := by rw [hp21', hp20]; rfl
      have hjal := step_JAL s21 .x0 24#21 (fetch_at_code s21 23 _ (hc21.trans (hc20.trans (hc19.trans (hc18.trans (hc17.trans hcode16))))) hp21 rfl (by decide)) rfl (by rw [hp21]; rfl)
      simp only [MachineState.setReg_x0] at hjal
      obtain ⟨s22, hs22, hp22', hc22, hm22, _, hr22⟩ := mk_step_pc hjal
      have hp22 : s22.pc = CODE_BASE + BitVec.ofNat 64 (4 * 29) := by rw [hp22', hp21]; rfl
      obtain ⟨stEpi, sf, hrEpi, hpcf, hx10f, houtf⟩ :=
        step_cel_silhouette_epilogue s22 s15.mem lout 24576 absNdotV habs
          (hc22.trans (hc21.trans (hc20.trans (hc19.trans (hc18.trans (hc17.trans hcode16)))))) hp22
          (by rw [hr22, hr21, ite_eq_right (by decide), hr20, hr19, ite_eq_right (by decide), hr18, hr17, ite_eq_right (by decide), hx1_16])
          (by rw [hr22, hr21, ite_eq_left rfl]; rfl)
          (by rw [hr22, hr21, ite_eq_right (by decide), hr20, hr19, ite_eq_right (by decide), hr18, hr17, ite_eq_right (by decide), hx16_16])
          (by rw [hr22, hr21, ite_eq_right (by decide), hr20, hr19, ite_eq_right (by decide), hr18, hr17, ite_eq_right (by decide), hx30_16])
          (by rw [hm22, hm21, hm20, hm19, hm18, hm17, hmem16])
      refine ⟨16 + 6 + stEpi, sf,
        stepN_trans (stepN_trans h0_16
          (by rw [stepN_cons 5 s16 s17 hs17, stepN_cons 4 s17 s18 hs18, stepN_cons 3 s18 s19 hs19,
                  stepN_cons 2 s19 s20 hs20, stepN_cons 1 s20 s21 hs21, stepN_cons 0 s21 s22 hs22, stepN_zero])) hrEpi,
        hpcf, by simpa [pix, fixedShaderPixel, fixedCelLevel, hb1, hb2] using hx10f,
        by simpa [pix, cel, fixedShaderPixel, fixedCelLevel, hb1, hb2] using houtf⟩
    · have hgt2 : 32768 < lout := by omega
      have hp20 : s20.pc = CODE_BASE + BitVec.ofNat 64 (4 * 24) := by rw [hp20', hult2]; simp [hgt2, hp19]; rfl
      -- Band 3: LUI x31, 12 (49152); BLTU x31, x5, 12
      obtain ⟨s21, hs21, hp21', hc21, hm21, _, hr21⟩ :=
        mk_step_reg (by decide) (step_LUI s20 .x31 12#20 (fetch_at_code s20 24 _ (hc20.trans (hc19.trans (hc18.trans (hc17.trans hcode16)))) hp20 rfl (by decide)))
      have hp21 : s21.pc = CODE_BASE + BitVec.ofNat 64 (4 * 25) := by rw [hp21', hp20]; rfl
      obtain ⟨s22, hs22, hp22', hc22, hm22, _, hr22⟩ :=
        mk_step_pc (step_BLTU s21 .x31 .x5 12#13 (fetch_at_code s21 25 _ (hc21.trans (hc20.trans (hc19.trans (hc18.trans (hc17.trans hcode16))))) hp21 rfl (by decide)) rfl (by intro _; rw [hp21]; rfl))
      have hult3 : BitVec.ult (s21.getReg .x31) (s21.getReg .x5) = decide (49152 < lout) := by
        rw [hr21, ite_eq_left rfl, hr21, ite_eq_right (by decide), hr20, hr19, ite_eq_right (by decide), hr18, hr17, ite_eq_right (by decide), hx5_16]
        unfold BitVec.ult
        have h48k : (immU64 12#20).toNat = 49152 := rfl
        rw [h48k, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      by_cases hb3 : lout ≤ 49152
      · have hnot3 : ¬ (49152 < lout) := by omega
        have hp22 : s22.pc = CODE_BASE + BitVec.ofNat 64 (4 * 26) := by rw [hp22', hult3]; simp [hnot3, hp21]; rfl
        obtain ⟨s23, hs23, hp23', hc23, hm23, _, hr23⟩ :=
          mk_step_reg (by decide) (step_LUI s22 .x6 10#20 (fetch_at_code s22 26 _ (hc22.trans (hc21.trans (hc20.trans (hc19.trans (hc18.trans (hc17.trans hcode16)))))) hp22 rfl (by decide)))
        have hp23 : s23.pc = CODE_BASE + BitVec.ofNat 64 (4 * 27) := by rw [hp23', hp22]; rfl
        have hjal := step_JAL s23 .x0 8#21 (fetch_at_code s23 27 _ (hc23.trans (hc22.trans (hc21.trans (hc20.trans (hc19.trans (hc18.trans (hc17.trans hcode16))))))) hp23 rfl (by decide)) rfl (by rw [hp23]; rfl)
        simp only [MachineState.setReg_x0] at hjal
        obtain ⟨s24, hs24, hp24', hc24, hm24, _, hr24⟩ := mk_step_pc hjal
        have hp24 : s24.pc = CODE_BASE + BitVec.ofNat 64 (4 * 29) := by rw [hp24', hp23]; rfl
        obtain ⟨stEpi, sf, hrEpi, hpcf, hx10f, houtf⟩ :=
          step_cel_silhouette_epilogue s24 s15.mem lout 40960 absNdotV habs
            (hc24.trans (hc23.trans (hc22.trans (hc21.trans (hc20.trans (hc19.trans (hc18.trans (hc17.trans hcode16)))))))) hp24
            (by rw [hr24, hr23, ite_eq_right (by decide), hr22, hr21, ite_eq_right (by decide), hr20, hr19, ite_eq_right (by decide), hr18, hr17, ite_eq_right (by decide), hx1_16])
            (by rw [hr24, hr23, ite_eq_left rfl]; rfl)
            (by rw [hr24, hr23, ite_eq_right (by decide), hr22, hr21, ite_eq_right (by decide), hr20, hr19, ite_eq_right (by decide), hr18, hr17, ite_eq_right (by decide), hx16_16])
            (by rw [hr24, hr23, ite_eq_right (by decide), hr22, hr21, ite_eq_right (by decide), hr20, hr19, ite_eq_right (by decide), hr18, hr17, ite_eq_right (by decide), hx30_16])
            (by rw [hm24, hm23, hm22, hm21, hm20, hm19, hm18, hm17, hmem16])
        refine ⟨16 + 8 + stEpi, sf,
          stepN_trans (stepN_trans h0_16
            (by rw [stepN_cons 7 s16 s17 hs17, stepN_cons 6 s17 s18 hs18, stepN_cons 5 s18 s19 hs19,
                    stepN_cons 4 s19 s20 hs20, stepN_cons 3 s20 s21 hs21, stepN_cons 2 s21 s22 hs22,
                    stepN_cons 1 s22 s23 hs23, stepN_cons 0 s23 s24 hs24, stepN_zero])) hrEpi,
          hpcf, by simpa [pix, fixedShaderPixel, fixedCelLevel, hb1, hb2, hb3] using hx10f,
          by simpa [pix, cel, fixedShaderPixel, fixedCelLevel, hb1, hb2, hb3] using houtf⟩
      · have hgt3 : 49152 < lout := by omega
        have hp22 : s22.pc = CODE_BASE + BitVec.ofNat 64 (4 * 28) := by rw [hp22', hult3]; simp [hgt3, hp21]; rfl
        obtain ⟨s23, hs23, hp23', hc23, hm23, _, hr23⟩ :=
          mk_step_reg (by decide) (step_LUI s22 .x6 16#20 (fetch_at_code s22 28 _ (hc22.trans (hc21.trans (hc20.trans (hc19.trans (hc18.trans (hc17.trans hcode16)))))) hp22 rfl (by decide)))
        have hp23 : s23.pc = CODE_BASE + BitVec.ofNat 64 (4 * 29) := by rw [hp23', hp22]; rfl
        obtain ⟨stEpi, sf, hrEpi, hpcf, hx10f, houtf⟩ :=
          step_cel_silhouette_epilogue s23 s15.mem lout 65536 absNdotV habs
            (hc23.trans (hc22.trans (hc21.trans (hc20.trans (hc19.trans (hc18.trans (hc17.trans hcode16))))))) hp23
            (by rw [hr23, ite_eq_right (by decide), hr22, hr21, ite_eq_right (by decide), hr20, hr19, ite_eq_right (by decide), hr18, hr17, ite_eq_right (by decide), hx1_16])
            (by rw [hr23, ite_eq_left rfl]; rfl)
            (by rw [hr23, ite_eq_right (by decide), hr22, hr21, ite_eq_right (by decide), hr20, hr19, ite_eq_right (by decide), hr18, hr17, ite_eq_right (by decide), hx16_16])
            (by rw [hr23, ite_eq_right (by decide), hr22, hr21, ite_eq_right (by decide), hr20, hr19, ite_eq_right (by decide), hr18, hr17, ite_eq_right (by decide), hx30_16])
            (by rw [hm23, hm22, hm21, hm20, hm19, hm18, hm17, hmem16])
        refine ⟨16 + 7 + stEpi, sf,
          stepN_trans (stepN_trans h0_16
            (by rw [stepN_cons 6 s16 s17 hs17, stepN_cons 5 s17 s18 hs18, stepN_cons 4 s18 s19 hs19,
                    stepN_cons 3 s19 s20 hs20, stepN_cons 2 s20 s21 hs21, stepN_cons 1 s21 s22 hs22,
                    stepN_cons 0 s22 s23 hs23, stepN_zero])) hrEpi,
          hpcf, by simpa [pix, fixedShaderPixel, fixedCelLevel, hb1, hb2, hb3] using hx10f,
          by simpa [pix, cel, fixedShaderPixel, fixedCelLevel, hb1, hb2, hb3] using houtf⟩

end WrelaDomainTargets.OpticsPbrCel
