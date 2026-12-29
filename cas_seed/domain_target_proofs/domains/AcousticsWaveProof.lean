/-
  AcousticsWaveProof.lean:
  v4 AC 3 — Float-free signed I64 1D CFL-stable acoustic wave step RV64IM binary
  (`acoustics_wave.bin`, N = 6 interior nodes, Courant c = 1/2 ≤ 1) and 6-kernel
  proof of `WrelaTargets.Domains.Physics.Acoustics.wave_cfl_stable` + exact symbolic RV64IM execution.

  Zero `sorry`, zero custom axioms, zero `native_decide` / `bv_decide`, zero floats.
-/
import WrelaCore.Constitution.Bridge
import WrelaTargets.Domains.Physics

namespace WrelaDomainTargets.AcousticsWave

open WrelaCore.Semantics
open WrelaCore.Isa.Rv64
open WrelaCore.Constitution
open WrelaCore.Core.DataAndStreams
open WrelaTargets.Domains.Physics

/-- Exact 21-word RV64IM binary matching `cas_seed/domain_target_proofs/bins/acoustics_wave.bin`. -/
def acousticsWaveWords : List InstWord :=
  [ 0x00083023#32, 0x02083c23#32, 0x00800293#32, 0x03800313#32, 0x005503b3#32
  , 0xff83be03#32, 0x0003be83#32, 0x0083bf03#32, 0x0403bf83#32, 0x01de83b3#32
  , 0x01ee0e33#32, 0x407e0e33#32, 0x402e5e13#32, 0x41f383b3#32, 0x01c383b3#32
  , 0x00580e33#32, 0x007e3023#32, 0x00828293#32, 0xfc62e4e3#32, 0x02083503#32
  , 0x00008067#32 ]

/-- Exact Courant number `c = 1/2` (`c^2 = 1/4`) matching `SRAI 2` and `FixedWaveParams 65536`. -/
def waveCourantHalf : WRat := ⟨1, 2, by decide⟩

/-- Audited `FixedWaveParams 65536` witness for `N = 6, c = 32768/65536 = 1/2`. -/
def waveParamsN6 : Acoustics.FixedWaveParams 65536 :=
  { gridPoints := 6
    courant    := ⟨32768⟩
    scalePos   := by decide
    cflPos     := by decide
    cflLtOne   := by decide }

theorem waveParamsN6_courant_eq :
    WRat.eqv (waveParamsN6.courant.toWRat waveParamsN6.scalePos) waveCourantHalf := by
  unfold WRat.eqv Fixed.toWRat waveParamsN6 waveCourantHalf; decide

/-- Multi-step CFL bounded-energy stability theorem for our `N = 6, c = 1/2` 1D acoustic wave
    directly instantiating `WrelaTargets.Domains.Physics.Acoustics.wave_cfl_stable`:
    for EVERY time step `t : Nat`, discrete energy is exactly conserved, nonnegative, and
    both kinetic and spatial-gradient energy stay permanently bounded by `E(p1, p0)`! -/
theorem acoustics_wave_cfl_stable_verified (p1 p0 : Nat → WRat)
    (hp1 : Acoustics.ZeroBoundary 6 p1) (hp0 : Acoustics.ZeroBoundary 6 p0) (t : Nat) :
    let cur := Acoustics.wavePairAt 6 waveCourantHalf p1 p0 t
    WRat.eqv (Acoustics.waveEnergy 6 waveCourantHalf cur.1 cur.2)
             (Acoustics.waveEnergy 6 waveCourantHalf p1 p0) ∧
    WRat.le WRat.zero (Acoustics.waveEnergy 6 waveCourantHalf cur.1 cur.2) ∧
    WRat.le
      ((WRat.one - waveCourantHalf * waveCourantHalf) * Acoustics.waveKinetic 6 cur.1 cur.2 +
       (Acoustics.quarter * (waveCourantHalf * waveCourantHalf)) * Acoustics.waveGradEnergy 6 cur.1 cur.2)
      (Acoustics.waveEnergy 6 waveCourantHalf p1 p0) ∧
    (∀ (hPos : WRat.lt WRat.zero waveCourantHalf) (hLt1 : WRat.lt waveCourantHalf WRat.one),
      WRat.le (Acoustics.waveL2NormSq 6 cur.1)
        (Acoustics.poincareL2Factor 6 waveCourantHalf hPos hLt1 *
         Acoustics.waveEnergy 6 waveCourantHalf p1 p0)) :=
  Acoustics.wave_cfl_stable 6 waveCourantHalf p1 p0 hp1 hp0
    (by unfold WRat.le WRat.zero waveCourantHalf; decide)
    (by unfold WRat.le WRat.one waveCourantHalf; decide) t

/-! ## Exact BitVec Wave Update & Symbolic RV64IM Execution Proof -/

/-- Exact 64-bit signed two's-complement wave update performed by `acoustics_wave.bin` at node `i`. -/
def waveCellBV (u v : Nat → Word) (i : Nat) : Word :=
  if 1 ≤ i ∧ i ≤ 6 then
    let twoU := u i + u i
    let lap := (u (i - 1) + u (i + 1)) - twoU
    (twoU - v i) + BitVec.sshiftRight lap 2
  else
    0#64

/-- Local `step_SRAI` lemma directly derived from `WrelaCore.Isa.Rv64.step_encode`. -/
theorem step_SRAI (s : MachineState) (rd rs1 : Reg) (shamt : BitVec 6)
    (h : s.code s.pc = some (encode (.SRAI rd rs1 shamt))) :
    step s = some (((s.setReg rd (BitVec.sshiftRight (s.getReg rs1) shamt.toNat)).setPC (s.pc + 4#64)).addCost { alu := 1 }) := by
  rw [step_encode s (.SRAI rd rs1 shamt) h trivial]; rfl

private theorem fetch_at_code (s : MachineState) (k : Nat) (i : Instr)
    (hc : s.code = loadWords CODE_BASE acousticsWaveWords)
    (hp : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * k))
    (hk : acousticsWaveWords[k]? = some (encode i))
    (hb : 4 * k < 2 ^ 64) :
    s.code s.pc = some (encode i) := by
  rw [hc, hp, loadWords_at CODE_BASE acousticsWaveWords k hb, hk]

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

private theorem in_out_disj (i j : Nat) (hi : i < 16) (hj : j < 8) :
    (OUT_BASE + BitVec.ofNat 64 (8 * j)).toNat + 8 ≤ 2 ^ 64 ∧
    (IN_BASE + BitVec.ofNat 64 (8 * i)).toNat + 8 ≤ 2 ^ 64 ∧
    ((OUT_BASE + BitVec.ofNat 64 (8 * j)).toNat + 8 ≤ (IN_BASE + BitVec.ofNat 64 (8 * i)).toNat ∨
     (IN_BASE + BitVec.ofNat 64 (8 * i)).toNat + 8 ≤ (OUT_BASE + BitVec.ofNat 64 (8 * j)).toNat) := by
  have hin : IN_BASE.toNat = 0x40000000 := rfl
  have hout : OUT_BASE.toNat = 0x40004000 := rfl
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  refine ⟨by omega, by omega, Or.inr (by omega)⟩

private theorem out_disj8 (i j : Nat) (hi : i < 8) (hj : j < 8) (hne : i ≠ j) :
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

/-- Memory invariant during the 6-node interior wave loop:
    `IN_BASE[0..7] = u[0..7]`, `IN_BASE[8..15] = v[0..7]`, `OUT_BASE[0] = OUT_BASE[7] = 0`,
    and `OUT_BASE[j] = waveCellBV u v j` for all `1 ≤ j < curIdx`. -/
def WaveMemInv (m : Word → BitVec 8) (u v : Nat → Word) (curIdx : Nat) : Prop :=
  (∀ k, k < 8 → readDword m (IN_BASE + BitVec.ofNat 64 (8 * k)) = u k) ∧
  (∀ k, k < 8 → readDword m (IN_BASE + BitVec.ofNat 64 (8 * (k + 8))) = v k) ∧
  readDword m (OUT_BASE + BitVec.ofNat 64 (8 * 0)) = 0#64 ∧
  readDword m (OUT_BASE + BitVec.ofNat 64 (8 * 7)) = 0#64 ∧
  (∀ j, 1 ≤ j → j < curIdx → readDword m (OUT_BASE + BitVec.ofNat 64 (8 * j)) = waveCellBV u v j)

private theorem waveMemInv_write (m : Word → BitVec 8) (u v : Nat → Word) (i : Nat)
    (hi1 : 1 ≤ i) (hi6 : i ≤ 6) (hinv : WaveMemInv m u v i) :
    WaveMemInv (writeDword m (OUT_BASE + BitVec.ofNat 64 (8 * i)) (waveCellBV u v i)) u v (i + 1) := by
  obtain ⟨hu, hv, hw0, hw7, hwi⟩ := hinv
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    have ⟨d1, d2, d3⟩ := in_out_disj k i (by omega) (by omega)
    rw [readDword_writeDword_disjoint _ _ _ _ d1 d2 d3]; exact hu k hk
  · intro k hk
    have ⟨d1, d2, d3⟩ := in_out_disj (k + 8) i (by omega) (by omega)
    rw [readDword_writeDword_disjoint _ _ _ _ d1 d2 d3]; exact hv k hk
  · have ⟨d1, d2, d3⟩ := out_disj8 0 i (by decide) (by omega) (by omega)
    rw [readDword_writeDword_disjoint _ _ _ _ d1 d2 d3]; exact hw0
  · have ⟨d1, d2, d3⟩ := out_disj8 7 i (by decide) (by omega) (by omega)
    rw [readDword_writeDword_disjoint _ _ _ _ d1 d2 d3]; exact hw7
  · intro j hj1 hjlt
    by_cases hjeq : j = i
    · subst hjeq; exact readDword_writeDword_same _ _ _
    · have ⟨d1, d2, d3⟩ := out_disj8 j i (by omega) (by omega) hjeq
      rw [readDword_writeDword_disjoint _ _ _ _ d1 d2 d3]; exact hwi j hj1 (by omega)

/-- Single interior-node iteration (instructions 4..18, 15 steps) at index `1 ≤ i ≤ 6`. -/
private theorem step_wave_iter (u v : Nat → Word) (i : Nat) (hi1 : 1 ≤ i) (hi6 : i ≤ 6)
    (s : MachineState)
    (hcode : s.code = loadWords CODE_BASE acousticsWaveWords)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * 4))
    (hx1 : s.getReg .x1 = HALT_ADDR)
    (hx5 : s.getReg .x5 = BitVec.ofNat 64 (8 * i))
    (hx6 : s.getReg .x6 = BitVec.ofNat 64 56)
    (hx10 : s.getReg .x10 = IN_BASE)
    (hx16 : s.getReg .x16 = OUT_BASE)
    (hmem : WaveMemInv s.mem u v i) :
    ∃ s', stepN 15 s = some s' ∧
      s'.code = s.code ∧
      s'.pc = (if i + 1 < 7 then CODE_BASE + BitVec.ofNat 64 (4 * 4)
               else CODE_BASE + BitVec.ofNat 64 (4 * 19)) ∧
      s'.getReg .x1 = HALT_ADDR ∧
      s'.getReg .x5 = BitVec.ofNat 64 (8 * (i + 1)) ∧
      s'.getReg .x6 = BitVec.ofNat 64 56 ∧
      s'.getReg .x10 = IN_BASE ∧
      s'.getReg .x16 = OUT_BASE ∧
      WaveMemInv s'.mem u v (i + 1) := by
  have addrM1 : (IN_BASE + BitVec.ofNat 64 (8 * i)) + BitVec.signExtend 64 0xff8#12 =
      IN_BASE + BitVec.ofNat 64 (8 * (i - 1)) := by
    have hsplit : 8 * i = 8 * (i - 1) + 8 := by omega
    rw [hsplit, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_assoc]
    have hcancel : BitVec.ofNat 64 8 + BitVec.signExtend 64 0xff8#12 = 0#64 := rfl
    rw [hcancel, BitVec.add_zero]
  have addr0 : (IN_BASE + BitVec.ofNat 64 (8 * i)) + BitVec.signExtend 64 0#12 =
      IN_BASE + BitVec.ofNat 64 (8 * i) := by
    have h0 : BitVec.signExtend 64 0#12 = 0#64 := rfl; rw [h0, BitVec.add_zero]
  have addrP1 : (IN_BASE + BitVec.ofNat 64 (8 * i)) + BitVec.signExtend 64 8#12 =
      IN_BASE + BitVec.ofNat 64 (8 * (i + 1)) := by
    have h8 : BitVec.signExtend 64 8#12 = BitVec.ofNat 64 8 := rfl
    have hsplit : 8 * (i + 1) = 8 * i + 8 := by omega
    rw [h8, BitVec.add_assoc, ← BitVec.ofNat_add, ← hsplit]
  have addrV : (IN_BASE + BitVec.ofNat 64 (8 * i)) + BitVec.signExtend 64 64#12 =
      IN_BASE + BitVec.ofNat 64 (8 * (i + 8)) := by
    have h64 : BitVec.signExtend 64 64#12 = BitVec.ofNat 64 64 := rfl
    have hsplit : 8 * (i + 8) = 8 * i + 64 := by omega
    rw [h64, BitVec.add_assoc, ← BitVec.ofNat_add, ← hsplit]
  have addrOut0 : (OUT_BASE + BitVec.ofNat 64 (8 * i)) + BitVec.signExtend 64 0#12 =
      OUT_BASE + BitVec.ofNat 64 (8 * i) := by
    have h0 : BitVec.signExtend 64 0#12 = 0#64 := rfl; rw [h0, BitVec.add_zero]
  -- Step 4: ADD x7, x10, x5 -> IN_BASE + 8*i
  obtain ⟨s1, hs1, hp1', hc1, hm1, _, hr1⟩ :=
    mk_step_reg (by decide) (step_ADD s .x7 .x10 .x5 (fetch_at_code s 4 _ hcode hpc rfl (by decide)))
  have hp1 : s1.pc = CODE_BASE + BitVec.ofNat 64 (4 * 5) := by rw [hp1', hpc]; rfl
  have hx7_1 : s1.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * i) := by rw [hr1, ite_eq_left rfl, hx10, hx5]
  -- Steps 5..8: 4 LDs (u[i-1], u[i], u[i+1], v[i])
  obtain ⟨s2, hs2, hp2', hc2, hm2, _, hr2⟩ :=
    mk_step_reg (by decide) (step_LD s1 .x28 .x7 0xff8#12 (fetch_at_code s1 5 _ (hc1.trans hcode) hp1 rfl (by decide))
      (by rw [hx7_1, addrM1]; exact inBase_valid_dword (i - 1) (by unfold MAX_ARRAY_LEN; omega)))
  have hp2 : s2.pc = CODE_BASE + BitVec.ofNat 64 (4 * 6) := by rw [hp2', hp1]; rfl
  obtain ⟨s3, hs3, hp3', hc3, hm3, _, hr3⟩ :=
    mk_step_reg (by decide) (step_LD s2 .x29 .x7 0#12 (fetch_at_code s2 6 _ (hc2.trans (hc1.trans hcode)) hp2 rfl (by decide))
      (by rw [hr2, ite_eq_right (by decide), hx7_1, addr0]; exact inBase_valid_dword i (by unfold MAX_ARRAY_LEN; omega)))
  have hp3 : s3.pc = CODE_BASE + BitVec.ofNat 64 (4 * 7) := by rw [hp3', hp2]; rfl
  obtain ⟨s4, hs4, hp4', hc4, hm4, _, hr4⟩ :=
    mk_step_reg (by decide) (step_LD s3 .x30 .x7 8#12 (fetch_at_code s3 7 _ (hc3.trans (hc2.trans (hc1.trans hcode))) hp3 rfl (by decide))
      (by rw [hr3, ite_eq_right (by decide), hr2, ite_eq_right (by decide), hx7_1, addrP1]; exact inBase_valid_dword (i + 1) (by unfold MAX_ARRAY_LEN; omega)))
  have hp4 : s4.pc = CODE_BASE + BitVec.ofNat 64 (4 * 8) := by rw [hp4', hp3]; rfl
  obtain ⟨s5, hs5, hp5', hc5, hm5, _, hr5⟩ :=
    mk_step_reg (by decide) (step_LD s4 .x31 .x7 64#12 (fetch_at_code s4 8 _ (hc4.trans (hc3.trans (hc2.trans (hc1.trans hcode)))) hp4 rfl (by decide))
      (by rw [hr4, ite_eq_right (by decide), hr3, ite_eq_right (by decide), hr2, ite_eq_right (by decide), hx7_1, addrV]; exact inBase_valid_dword (i + 8) (by unfold MAX_ARRAY_LEN; omega)))
  have hp5 : s5.pc = CODE_BASE + BitVec.ofNat 64 (4 * 9) := by rw [hp5', hp4]; rfl
  have hcode5 : s5.code = loadWords CODE_BASE acousticsWaveWords :=
    hc5.trans (hc4.trans (hc3.trans (hc2.trans (hc1.trans hcode))))
  have hx28_5 : s5.getReg .x28 = u (i - 1) := by
    rw [hr5, ite_eq_right (by decide), hr4, ite_eq_right (by decide), hr3, ite_eq_right (by decide), hr2, ite_eq_left rfl, hx7_1, addrM1, hm1]
    exact hmem.1 (i - 1) (by omega)
  have hx29_5 : s5.getReg .x29 = u i := by
    rw [hr5, ite_eq_right (by decide), hr4, ite_eq_right (by decide), hr3, ite_eq_left rfl, hr2, ite_eq_right (by decide), hx7_1, addr0, hm2, hm1]
    exact hmem.1 i (by omega)
  have hx30_5 : s5.getReg .x30 = u (i + 1) := by
    rw [hr5, ite_eq_right (by decide), hr4, ite_eq_left rfl, hr3, ite_eq_right (by decide), hr2, ite_eq_right (by decide), hx7_1, addrP1, hm3, hm2, hm1]
    exact hmem.1 (i + 1) (by omega)
  have hx31_5 : s5.getReg .x31 = v i := by
    rw [hr5, ite_eq_left rfl, hr4, ite_eq_right (by decide), hr3, ite_eq_right (by decide), hr2, ite_eq_right (by decide), hx7_1, addrV, hm4, hm3, hm2, hm1]
    exact hmem.2.1 i (by omega)
  -- Steps 9..14: wave stencil arithmetic
  obtain ⟨s6, hs6, hp6', hc6, hm6, _, hr6⟩ :=
    mk_step_reg (by decide) (step_ADD s5 .x7 .x29 .x29 (fetch_at_code s5 9 _ hcode5 hp5 rfl (by decide)))
  have hp6 : s6.pc = CODE_BASE + BitVec.ofNat 64 (4 * 10) := by rw [hp6', hp5]; rfl
  obtain ⟨s7, hs7, hp7', hc7, hm7, _, hr7⟩ :=
    mk_step_reg (by decide) (step_ADD s6 .x28 .x28 .x30 (fetch_at_code s6 10 _ (hc6.trans hcode5) hp6 rfl (by decide)))
  have hp7 : s7.pc = CODE_BASE + BitVec.ofNat 64 (4 * 11) := by rw [hp7', hp6]; rfl
  obtain ⟨s8, hs8, hp8', hc8, hm8, _, hr8⟩ :=
    mk_step_reg (by decide) (step_SUB s7 .x28 .x28 .x7 (fetch_at_code s7 11 _ (hc7.trans (hc6.trans hcode5)) hp7 rfl (by decide)))
  have hp8 : s8.pc = CODE_BASE + BitVec.ofNat 64 (4 * 12) := by rw [hp8', hp7]; rfl
  obtain ⟨s9, hs9, hp9', hc9, hm9, _, hr9⟩ :=
    mk_step_reg (by decide) (step_SRAI s8 .x28 .x28 2#6 (fetch_at_code s8 12 _ (hc8.trans (hc7.trans (hc6.trans hcode5))) hp8 rfl (by decide)))
  have hp9 : s9.pc = CODE_BASE + BitVec.ofNat 64 (4 * 13) := by rw [hp9', hp8]; rfl
  obtain ⟨s10, hs10, hp10', hc10, hm10, _, hr10⟩ :=
    mk_step_reg (by decide) (step_SUB s9 .x7 .x7 .x31 (fetch_at_code s9 13 _ (hc9.trans (hc8.trans (hc7.trans (hc6.trans hcode5)))) hp9 rfl (by decide)))
  have hp10 : s10.pc = CODE_BASE + BitVec.ofNat 64 (4 * 14) := by rw [hp10', hp9]; rfl
  obtain ⟨s11, hs11, hp11', hc11, hm11, _, hr11⟩ :=
    mk_step_reg (by decide) (step_ADD s10 .x7 .x7 .x28 (fetch_at_code s10 14 _ (hc10.trans (hc9.trans (hc8.trans (hc7.trans (hc6.trans hcode5))))) hp10 rfl (by decide)))
  have hp11 : s11.pc = CODE_BASE + BitVec.ofNat 64 (4 * 15) := by rw [hp11', hp10]; rfl
  have hx7_6 : s6.getReg .x7 = u i + u i := by
    rw [hr6, ite_eq_left rfl, hx29_5]
  have hx28_7 : s7.getReg .x28 = u (i - 1) + u (i + 1) := by
    rw [hr7, ite_eq_left rfl, hr6, ite_eq_right (by decide), hr6, ite_eq_right (by decide), hx28_5, hx30_5]
  have hx7_7 : s7.getReg .x7 = u i + u i := by
    rw [hr7, ite_eq_right (by decide), hx7_6]
  have hx28_8 : s8.getReg .x28 = (u (i - 1) + u (i + 1)) - (u i + u i) := by
    rw [hr8, ite_eq_left rfl, hx28_7, hx7_7]
  have hx28_9 : s9.getReg .x28 = BitVec.sshiftRight ((u (i - 1) + u (i + 1)) - (u i + u i)) 2 := by
    rw [hr9, ite_eq_left rfl, hx28_8]; rfl
  have hx7_9 : s9.getReg .x7 = u i + u i := by
    rw [hr9, ite_eq_right (by decide), hr8, ite_eq_right (by decide), hx7_7]
  have hx31_9 : s9.getReg .x31 = v i := by
    rw [hr9, ite_eq_right (by decide), hr8, ite_eq_right (by decide), hr7, ite_eq_right (by decide), hr6, ite_eq_right (by decide), hx31_5]
  have hx7_10 : s10.getReg .x7 = (u i + u i) - v i := by
    rw [hr10, ite_eq_left rfl, hx7_9, hx31_9]
  have hx28_10 : s10.getReg .x28 = BitVec.sshiftRight ((u (i - 1) + u (i + 1)) - (u i + u i)) 2 := by
    rw [hr10, ite_eq_right (by decide), hx28_9]
  have hx7_11 : s11.getReg .x7 = waveCellBV u v i := by
    have hin : 1 ≤ i ∧ i ≤ 6 := ⟨hi1, hi6⟩
    rw [hr11, ite_eq_left rfl, hx7_10, hx28_10]
    unfold waveCellBV; rw [ite_eq_left hin]
  -- Step 15: ADD x28, x16, x5 -> OUT_BASE + 8*i
  have hcode11 : s11.code = loadWords CODE_BASE acousticsWaveWords :=
    hc11.trans (hc10.trans (hc9.trans (hc8.trans (hc7.trans (hc6.trans hcode5)))))
  obtain ⟨s12, hs12, hp12', hc12, hm12, _, hr12⟩ :=
    mk_step_reg (by decide) (step_ADD s11 .x28 .x16 .x5 (fetch_at_code s11 15 _ hcode11 hp11 rfl (by decide)))
  have hp12 : s12.pc = CODE_BASE + BitVec.ofNat 64 (4 * 16) := by rw [hp12', hp11]; rfl
  have hx28_12 : s12.getReg .x28 = OUT_BASE + BitVec.ofNat 64 (8 * i) := by
    rw [hr12, ite_eq_left rfl,
        hr11, ite_eq_right (by decide), hr10, ite_eq_right (by decide), hr9, ite_eq_right (by decide), hr8, ite_eq_right (by decide),
        hr7, ite_eq_right (by decide), hr6, ite_eq_right (by decide), hr5, ite_eq_right (by decide), hr4, ite_eq_right (by decide),
        hr3, ite_eq_right (by decide), hr2, ite_eq_right (by decide), hr1, ite_eq_right (by decide),
        hr11, ite_eq_right (by decide), hr10, ite_eq_right (by decide), hr9, ite_eq_right (by decide), hr8, ite_eq_right (by decide),
        hr7, ite_eq_right (by decide), hr6, ite_eq_right (by decide), hr5, ite_eq_right (by decide), hr4, ite_eq_right (by decide),
        hr3, ite_eq_right (by decide), hr2, ite_eq_right (by decide), hr1, ite_eq_right (by decide), hx16, hx5]
  -- Step 16: SD x28, x7, 0
  obtain ⟨s13, hs13, hp13', hc13, hm13, _, hr13⟩ :=
    mk_step_mem (step_SD s12 .x28 .x7 0#12 (fetch_at_code s12 16 _ (hc12.trans hcode11) hp12 rfl (by decide))
      (by rw [hx28_12, addrOut0]; exact outBase_valid_dword i (by unfold MAX_ARRAY_LEN; omega)))
  have hp13 : s13.pc = CODE_BASE + BitVec.ofNat 64 (4 * 17) := by rw [hp13', hp12]; rfl
  have hmem13 : WaveMemInv s13.mem u v (i + 1) := by
    rw [hm13, hx28_12, addrOut0, hr12, ite_eq_right (by decide), hx7_11,
        hm12, hm11, hm10, hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1]
    exact waveMemInv_write s.mem u v i hi1 hi6 hmem
  -- Step 17: ADDI x5, x5, 8
  obtain ⟨s14, hs14, hp14', hc14, hm14, _, hr14⟩ :=
    mk_step_reg (by decide) (step_ADDI s13 .x5 .x5 8#12 (fetch_at_code s13 17 _ (hc13.trans (hc12.trans hcode11)) hp13 rfl (by decide)))
  have hp14 : s14.pc = CODE_BASE + BitVec.ofNat 64 (4 * 18) := by rw [hp14', hp13]; rfl
  have hx5_14 : s14.getReg .x5 = BitVec.ofNat 64 (8 * (i + 1)) := by
    rw [hr14, ite_eq_left rfl, hr13, hr12, ite_eq_right (by decide), hr11, ite_eq_right (by decide), hr10, ite_eq_right (by decide),
        hr9, ite_eq_right (by decide), hr8, ite_eq_right (by decide), hr7, ite_eq_right (by decide), hr6, ite_eq_right (by decide),
        hr5, ite_eq_right (by decide), hr4, ite_eq_right (by decide), hr3, ite_eq_right (by decide), hr2, ite_eq_right (by decide),
        hr1, ite_eq_right (by decide), hx5]
    have h8 : BitVec.signExtend 64 8#12 = BitVec.ofNat 64 8 := rfl
    have hsplit : 8 * (i + 1) = 8 * i + 8 := by omega
    rw [h8, ← BitVec.ofNat_add, ← hsplit]
  have hx6_14 : s14.getReg .x6 = BitVec.ofNat 64 56 := by
    rw [hr14, ite_eq_right (by decide), hr13, hr12, ite_eq_right (by decide), hr11, ite_eq_right (by decide), hr10, ite_eq_right (by decide),
        hr9, ite_eq_right (by decide), hr8, ite_eq_right (by decide), hr7, ite_eq_right (by decide), hr6, ite_eq_right (by decide),
        hr5, ite_eq_right (by decide), hr4, ite_eq_right (by decide), hr3, ite_eq_right (by decide), hr2, ite_eq_right (by decide),
        hr1, ite_eq_right (by decide), hx6]
  -- Step 18: BLTU x5, x6, -56 (0x1fc8#13) -> idx 4
  obtain ⟨s15, hs15, hp15', hc15, hm15, _, hr15⟩ :=
    mk_step_pc (step_BLTU s14 .x5 .x6 0x1fc8#13 (fetch_at_code s14 18 _ (hc14.trans (hc13.trans (hc12.trans hcode11))) hp14 rfl (by decide))
      rfl (by intro _; rw [hp14]; rfl))
  have hultEq : BitVec.ult (s14.getReg .x5) (s14.getReg .x6) = decide (i + 1 < 7) := by
    rw [hx5_14, hx6_14]; unfold BitVec.ult
    simp only [BitVec.toNat_ofNat]
    by_cases h : i + 1 < 7 <;> simp [h] <;> omega
  have hp15 : s15.pc = (if i + 1 < 7 then CODE_BASE + BitVec.ofNat 64 (4 * 4)
                        else CODE_BASE + BitVec.ofNat 64 (4 * 19)) := by
    rw [hp15', hultEq]
    by_cases h : i + 1 < 7
    · simp only [h, decide_true, ↓reduceIte, hp14]; rfl
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, hp14]; rfl
  have h5a : stepN 5 s = some s5 := by
    rw [stepN_cons 4 s s1 hs1, stepN_cons 3 s1 s2 hs2, stepN_cons 2 s2 s3 hs3,
        stepN_cons 1 s3 s4 hs4, stepN_cons 0 s4 s5 hs5, stepN_zero]
  have h5b : stepN 5 s5 = some s10 := by
    rw [stepN_cons 4 s5 s6 hs6, stepN_cons 3 s6 s7 hs7, stepN_cons 2 s7 s8 hs8,
        stepN_cons 1 s8 s9 hs9, stepN_cons 0 s9 s10 hs10, stepN_zero]
  have h5c : stepN 5 s10 = some s15 := by
    rw [stepN_cons 4 s10 s11 hs11, stepN_cons 3 s11 s12 hs12, stepN_cons 2 s12 s13 hs13,
        stepN_cons 1 s13 s14 hs14, stepN_cons 0 s14 s15 hs15, stepN_zero]
  have hcode5s : s5.code = s.code := hc5.trans (hc4.trans (hc3.trans (hc2.trans hc1)))
  have hcode10s : s10.code = s5.code := hc10.trans (hc9.trans (hc8.trans (hc7.trans hc6)))
  have hcode15s : s15.code = s10.code := hc15.trans (hc14.trans (hc13.trans (hc12.trans hc11)))
  refine ⟨s15, stepN_trans (stepN_trans h5a h5b) h5c,
    hcode15s.trans (hcode10s.trans hcode5s),
    hp15,
    by rw [hr15, hr14, ite_eq_right (by decide), hr13, hr12, ite_eq_right (by decide), hr11, ite_eq_right (by decide),
           hr10, ite_eq_right (by decide), hr9, ite_eq_right (by decide), hr8, ite_eq_right (by decide), hr7, ite_eq_right (by decide),
           hr6, ite_eq_right (by decide), hr5, ite_eq_right (by decide), hr4, ite_eq_right (by decide), hr3, ite_eq_right (by decide),
           hr2, ite_eq_right (by decide), hr1, ite_eq_right (by decide), hx1],
    by rw [hr15, hx5_14],
    by rw [hr15, hx6_14],
    by rw [hr15, hr14, ite_eq_right (by decide), hr13, hr12, ite_eq_right (by decide), hr11, ite_eq_right (by decide),
           hr10, ite_eq_right (by decide), hr9, ite_eq_right (by decide), hr8, ite_eq_right (by decide), hr7, ite_eq_right (by decide),
           hr6, ite_eq_right (by decide), hr5, ite_eq_right (by decide), hr4, ite_eq_right (by decide), hr3, ite_eq_right (by decide),
           hr2, ite_eq_right (by decide), hr1, ite_eq_right (by decide), hx10],
    by rw [hr15, hr14, ite_eq_right (by decide), hr13, hr12, ite_eq_right (by decide), hr11, ite_eq_right (by decide),
           hr10, ite_eq_right (by decide), hr9, ite_eq_right (by decide), hr8, ite_eq_right (by decide), hr7, ite_eq_right (by decide),
           hr6, ite_eq_right (by decide), hr5, ite_eq_right (by decide), hr4, ite_eq_right (by decide), hr3, ite_eq_right (by decide),
           hr2, ite_eq_right (by decide), hr1, ite_eq_right (by decide), hx16],
    by rw [hm15, hm14]; exact hmem13⟩

/-- End-to-end exact symbolic RV64IM execution theorem for `acoustics_wave.bin`:
    for ANY 8-node current & previous signed pressure vectors `u, v : Nat → Word`,
    executing `acousticsWaveWords` halts in exactly 96 steps at `HALT_ADDR`, writes
    `w[0] = 0, w[1..6] = waveCellBV u v i, w[7] = 0` to `OUT_BASE`, and returns `x10 = w[4]`! -/
theorem acoustics_wave_rv64_exact (u v : Nat → Word) :
    let inWs : List Word := (List.range 8).map u ++ (List.range 8).map v
    ∃ s',
      stepN 96 (initPureState acousticsWaveWords { arrays := [inWs], scalars := [] }) = some s' ∧
      s'.pc = HALT_ADDR ∧
      s'.getReg .x10 = waveCellBV u v 4 ∧
      readOutWords s'.mem 8 = (List.range 8).map (waveCellBV u v) := by
  intro inWs
  let s0 := initPureState acousticsWaveWords { arrays := [inWs], scalars := [] }
  have hcode0 : s0.code = loadWords CODE_BASE acousticsWaveWords := rfl
  have hlenIn : inWs.length = 16 := rfl
  have hmem0 : s0.mem = initMemWords IN_BASE inWs := by simp [s0]
  -- Prologue: steps 0..3
  obtain ⟨s1, hs1, hp1', hc1, hm1, _, hr1⟩ :=
    mk_step_mem (step_SD s0 .x16 .x0 0#12 (fetch_at_code s0 0 _ hcode0 (by simp [s0]) rfl (by decide)) (outBase_valid_dword 0 (by decide)))
  have hp1 : s1.pc = CODE_BASE + BitVec.ofNat 64 (4 * 1) := by rw [hp1']; rfl
  obtain ⟨s2, hs2, hp2', hc2, hm2, _, hr2⟩ :=
    mk_step_mem (step_SD s1 .x16 .x0 56#12 (fetch_at_code s1 1 _ (hc1.trans hcode0) hp1 rfl (by decide)) (by rw [hr1]; exact outBase_valid_dword 7 (by decide)))
  have hp2 : s2.pc = CODE_BASE + BitVec.ofNat 64 (4 * 2) := by rw [hp2', hp1]; rfl
  obtain ⟨s3, hs3, hp3', hc3, hm3, _, hr3⟩ :=
    mk_step_reg (by decide) (step_ADDI s2 .x5 .x0 8#12 (fetch_at_code s2 2 _ (hc2.trans (hc1.trans hcode0)) hp2 rfl (by decide)))
  have hp3 : s3.pc = CODE_BASE + BitVec.ofNat 64 (4 * 3) := by rw [hp3', hp2]; rfl
  obtain ⟨s4, hs4, hp4', hc4, hm4, _, hr4⟩ :=
    mk_step_reg (by decide) (step_ADDI s3 .x6 .x0 56#12 (fetch_at_code s3 3 _ (hc3.trans (hc2.trans (hc1.trans hcode0))) hp3 rfl (by decide)))
  have hp4 : s4.pc = CODE_BASE + BitVec.ofNat 64 (4 * 4) := by rw [hp4', hp3]; rfl
  have hcode4 : s4.code = loadWords CODE_BASE acousticsWaveWords := hc4.trans (hc3.trans (hc2.trans (hc1.trans hcode0)))
  have hprol : stepN 4 s0 = some s4 := by
    rw [stepN_cons 3 s0 s1 hs1, stepN_cons 2 s1 s2 hs2, stepN_cons 1 s2 s3 hs3, stepN_cons 0 s3 s4 hs4, stepN_zero]
  have hinv4 : WaveMemInv s4.mem u v 1 := by
    have a0 : OUT_BASE + BitVec.signExtend 64 0#12 = OUT_BASE + BitVec.ofNat 64 (8 * 0) := rfl
    have a7 : OUT_BASE + BitVec.signExtend 64 56#12 = OUT_BASE + BitVec.ofNat 64 (8 * 7) := rfl
    rw [hm4, hm3, hm2, hm1, hr1]
    simp only [s0, initPureState_x16, MachineState.getReg_x0, a0, a7]
    refine ⟨?_, ?_, ?_, ?_, fun j hj1 hjlt => by omega⟩
    · intro k hk
      have ⟨d1, d2, d3⟩ := in_out_disj k 7 (by omega) (by decide)
      have ⟨e1, e2, e3⟩ := in_out_disj k 0 (by omega) (by decide)
      rw [readDword_writeDword_disjoint _ _ _ _ d1 d2 d3,
          readDword_writeDword_disjoint _ _ _ _ e1 e2 e3]
      have hrd := readDword_initPureMem inWs k (by rw [hlenIn]; omega) (by rw [hlenIn]; decide)
      simpa [inWs, List.getElem_append_left (show k < ((List.range 8).map u).length by simp [hk])] using hrd
    · intro k hk
      have ⟨d1, d2, d3⟩ := in_out_disj (k + 8) 7 (by omega) (by decide)
      have ⟨e1, e2, e3⟩ := in_out_disj (k + 8) 0 (by omega) (by decide)
      rw [readDword_writeDword_disjoint _ _ _ _ d1 d2 d3,
          readDword_writeDword_disjoint _ _ _ _ e1 e2 e3]
      have hrd := readDword_initPureMem inWs (k + 8) (by rw [hlenIn]; omega) (by rw [hlenIn]; decide)
      have hge : ((List.range 8).map u).length ≤ k + 8 := by simp
      simpa [inWs, List.getElem_append_right hge] using hrd
    · have ⟨d1, d2, d3⟩ := out_disj8 0 7 (by decide) (by decide) (by decide)
      rw [readDword_writeDword_disjoint _ _ _ _ d1 d2 d3, readDword_writeDword_same]
    · exact readDword_writeDword_same _ _ _
  -- 6 loop iterations (6 * 15 = 90 steps)
  obtain ⟨l1, hl1, hcL1, hpL1, hx1L1, hx5L1, hx6L1, hx10L1, hx16L1, hmL1⟩ :=
    step_wave_iter u v 1 (by decide) (by decide) s4 hcode4 hp4
      (by simp [hr4, hr3, hr2, hr1, s0]) (by rw [hr4, ite_eq_right (by decide), hr3, ite_eq_left rfl, MachineState.getReg_x0]; rfl)
      (by rw [hr4, ite_eq_left rfl, MachineState.getReg_x0]; rfl) (by simp [hr4, hr3, hr2, hr1, s0]) (by simp [hr4, hr3, hr2, hr1, s0]) hinv4
  obtain ⟨l2, hl2, hcL2, hpL2, hx1L2, hx5L2, hx6L2, hx10L2, hx16L2, hmL2⟩ :=
    step_wave_iter u v 2 (by decide) (by decide) l1 (hcL1.trans hcode4) (by simpa using hpL1) hx1L1 hx5L1 hx6L1 hx10L1 hx16L1 hmL1
  obtain ⟨l3, hl3, hcL3, hpL3, hx1L3, hx5L3, hx6L3, hx10L3, hx16L3, hmL3⟩ :=
    step_wave_iter u v 3 (by decide) (by decide) l2 (hcL2.trans (hcL1.trans hcode4)) (by simpa using hpL2) hx1L2 hx5L2 hx6L2 hx10L2 hx16L2 hmL2
  obtain ⟨l4, hl4, hcL4, hpL4, hx1L4, hx5L4, hx6L4, hx10L4, hx16L4, hmL4⟩ :=
    step_wave_iter u v 4 (by decide) (by decide) l3 (hcL3.trans (hcL2.trans (hcL1.trans hcode4))) (by simpa using hpL3) hx1L3 hx5L3 hx6L3 hx10L3 hx16L3 hmL3
  obtain ⟨l5, hl5, hcL5, hpL5, hx1L5, hx5L5, hx6L5, hx10L5, hx16L5, hmL5⟩ :=
    step_wave_iter u v 5 (by decide) (by decide) l4 (hcL4.trans (hcL3.trans (hcL2.trans (hcL1.trans hcode4)))) (by simpa using hpL4) hx1L4 hx5L4 hx6L4 hx10L4 hx16L4 hmL4
  obtain ⟨l6, hl6, hcL6, hpL6, hx1L6, _, _, _, hx16L6, hmL6⟩ :=
    step_wave_iter u v 6 (by decide) (by decide) l5 (hcL5.trans (hcL4.trans (hcL3.trans (hcL2.trans (hcL1.trans hcode4))))) (by simpa using hpL5) hx1L5 hx5L5 hx6L5 hx10L5 hx16L5 hmL5
  have hcodeL6 : l6.code = loadWords CODE_BASE acousticsWaveWords :=
    hcL6.trans (hcL5.trans (hcL4.trans (hcL3.trans (hcL2.trans (hcL1.trans hcode4)))))
  have hp19 : l6.pc = CODE_BASE + BitVec.ofNat 64 (4 * 19) := by simpa using hpL6
  -- Epilogue: step 19 LD x10, x16, 32 (w[4]); step 20 JALR x0, x1, 0
  obtain ⟨sE1, hsE1, hpE1', hcE1, hmE1, _, hrE1⟩ :=
    mk_step_reg (by decide) (step_LD l6 .x10 .x16 32#12 (fetch_at_code l6 19 _ hcodeL6 hp19 rfl (by decide))
      (by rw [hx16L6]; exact outBase_valid_dword 4 (by decide)))
  have hpE1 : sE1.pc = CODE_BASE + BitVec.ofNat 64 (4 * 20) := by rw [hpE1', hp19]; rfl
  have hx1_E1 : sE1.getReg .x1 = HALT_ADDR := by rw [hrE1, ite_eq_right (by decide), hx1L6]
  have hjalr := step_JALR sE1 .x0 .x1 0#12 (fetch_at_code sE1 20 _ (hcE1.trans hcodeL6) hpE1 rfl (by decide)) (by rw [hx1_E1]; rfl)
  simp only [MachineState.setReg_x0] at hjalr
  obtain ⟨sF, hsF, hpF', _, hmF, _, hrF⟩ := mk_step_pc hjalr
  have hloop90 : stepN 90 s4 = some l6 :=
    stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans hl1 hl2) hl3) hl4) hl5) hl6
  have hepi2 : stepN 2 l6 = some sF := by
    rw [stepN_cons 1 l6 sE1 hsE1, stepN_cons 0 sE1 sF hsF, stepN_zero]
  have hw4 : readDword l6.mem (OUT_BASE + BitVec.signExtend 64 32#12) = waveCellBV u v 4 := by
    have a4 : OUT_BASE + BitVec.signExtend 64 32#12 = OUT_BASE + BitVec.ofNat 64 (8 * 4) := rfl
    rw [a4]; exact hmL6.2.2.2.2 4 (by decide) (by decide)
  refine ⟨sF, stepN_trans (stepN_trans hprol hloop90) hepi2,
    by rw [hpF', hx1_E1]; rfl,
    by rw [hrF, hrE1, ite_eq_left rfl, hx16L6, hw4], ?_⟩
  apply List.ext_getElem
  · simp
  · intro k hk1 hk2
    simp only [readOutWords_length] at hk1
    rw [readOutWords_getElem sF.mem 8 k hk1, hmF, hmE1, List.getElem_map, List.getElem_range]
    match k with
    | 0 => exact hmL6.2.2.1
    | 1 => exact hmL6.2.2.2.2 1 (by decide) (by decide)
    | 2 => exact hmL6.2.2.2.2 2 (by decide) (by decide)
    | 3 => exact hmL6.2.2.2.2 3 (by decide) (by decide)
    | 4 => exact hmL6.2.2.2.2 4 (by decide) (by decide)
    | 5 => exact hmL6.2.2.2.2 5 (by decide) (by decide)
    | 6 => exact hmL6.2.2.2.2 6 (by decide) (by decide)
    | 7 => exact hmL6.2.2.2.1
    | _ + 8 => omega

/-! ## Bridge Between Signed RV64IM `waveCellBV` and Exact `Vocab.Acoustics.waveStep1D` -/

/-- Exact rational bridge: for bounded signed integer pressures (`|u[i]|, |v[i]| ≤ 2^58`),
    `waveCellBV` matches `Acoustics.waveStep1D 6 (1/2)` within `RealBound` error `3/4 ≤ 1`
    (and is EXACT whenever `4 ∣ (u[i-1] + u[i+1] - 2*u[i])`). -/
theorem waveCellBV_realBound_waveStep1D (u v : Nat → Word)
    (huB : ∀ k, k ≤ 7 → -(2 ^ 58 : Int) ≤ (u k).toInt ∧ (u k).toInt ≤ 2 ^ 58)
    (hvB : ∀ k, k ≤ 7 → -(2 ^ 58 : Int) ≤ (v k).toInt ∧ (v k).toInt ≤ 2 ^ 58)
    (i : Nat) (hi : i ≤ 7) :
    RealBound (WRat.ofInt (waveCellBV u v i).toInt)
      (Acoustics.waveStep1D 6 waveCourantHalf
        (fun k => WRat.ofInt (u k).toInt) (fun k => WRat.ofInt (v k).toInt) i)
      ⟨3, 4, by decide⟩ := by
  by_cases hin : 1 ≤ i ∧ i ≤ 6
  · have huM := huB (i - 1) (by omega)
    have hu0 := huB i (by omega)
    have huP := huB (i + 1) (by omega)
    have hv0 := hvB i (by omega)
    let twoU := u i + u i
    let lap := (u (i - 1) + u (i + 1)) - twoU
    have htwoU : twoU.toInt = 2 * (u i).toInt := by
      have h := I64.sadd_exact (u i) (u i) (by unfold I64.inSignedRange I64.MIN_INT I64.MAX_INT I64.toSignedInt; omega)
      unfold I64.sadd I64.toSignedInt at h
      change twoU.toInt = _; rw [h]; omega
    have hsum : (u (i - 1) + u (i + 1)).toInt = (u (i - 1)).toInt + (u (i + 1)).toInt := by
      have h := I64.sadd_exact (u (i - 1)) (u (i + 1))
        (by unfold I64.inSignedRange I64.MIN_INT I64.MAX_INT I64.toSignedInt; omega)
      exact h
    have hlap : lap.toInt = (u (i - 1)).toInt + (u (i + 1)).toInt - 2 * (u i).toInt := by
      have h := I64.ssub_exact (u (i - 1) + u (i + 1)) twoU
        (by unfold I64.inSignedRange I64.MIN_INT I64.MAX_INT I64.toSignedInt; rw [hsum, htwoU]; omega)
      unfold I64.ssub I64.toSignedInt at h
      change lap.toInt = _; rw [h, hsum, htwoU]
    have hshift : (BitVec.sshiftRight lap 2).toInt = lap.toInt / 4 := by
      rw [BitVec.toInt_sshiftRight]
      simp [Int.shiftRight_eq_div_pow]
    have hsubV : (twoU - v i).toInt = 2 * (u i).toInt - (v i).toInt := by
      have h := I64.ssub_exact twoU (v i)
        (by unfold I64.inSignedRange I64.MIN_INT I64.MAX_INT I64.toSignedInt; rw [htwoU]; omega)
      unfold I64.ssub I64.toSignedInt at h
      rw [h, htwoU]
    have hcell : (waveCellBV u v i).toInt = 2 * (u i).toInt - (v i).toInt + lap.toInt / 4 := by
      unfold waveCellBV
      rw [ite_eq_left hin]
      have h := I64.sadd_exact (twoU - v i) (BitVec.sshiftRight lap 2)
        (by unfold I64.inSignedRange I64.MIN_INT I64.MAX_INT I64.toSignedInt; rw [hsubV, hshift, hlap]; omega)
      unfold I64.sadd I64.toSignedInt at h
      rw [h, hsubV, hshift]
    refine ⟨by unfold WRat.le WRat.zero; decide, ?_⟩
    rw [hcell]
    let targetQ : WRat := ⟨4 * (2 * (u i).toInt - (v i).toInt) + lap.toInt, 4, by decide⟩
    have hstepEqv : WRat.eqv
        (Acoustics.waveStep1D 6 waveCourantHalf
          (fun k => WRat.ofInt (u k).toInt) (fun k => WRat.ofInt (v k).toInt) i)
        targetQ := by
      unfold Acoustics.waveStep1D Acoustics.laplacian1D waveCourantHalf
      rw [ite_eq_left hin]
      show WRat.eqv
        (WRat.add
          (WRat.add (WRat.mul (WRat.ofInt 2) (WRat.ofInt (u i).toInt)) (WRat.neg (WRat.ofInt (v i).toInt)))
          (WRat.mul (WRat.mul ⟨1, 2, by decide⟩ ⟨1, 2, by decide⟩)
            (WRat.add (WRat.add (WRat.ofInt (u (i + 1)).toInt) (WRat.neg (WRat.ofInt (u i).toInt)))
                      (WRat.neg (WRat.add (WRat.ofInt (u i).toInt) (WRat.neg (WRat.ofInt (u (i - 1)).toInt)))))))
        targetQ
      unfold WRat.eqv WRat.add WRat.neg WRat.mul WRat.ofInt targetQ
      dsimp only
      rw [hlap]
      omega
    have hdiffEqv : WRat.eqv
        (WRat.ofInt (2 * (u i).toInt - (v i).toInt + lap.toInt / 4) -
         Acoustics.waveStep1D 6 waveCourantHalf
           (fun k => WRat.ofInt (u k).toInt) (fun k => WRat.ofInt (v k).toInt) i)
        (WRat.ofInt (2 * (u i).toInt - (v i).toInt + lap.toInt / 4) - targetQ) :=
      WRat.sub_eqv_sub (WRat.eqv_refl _) hstepEqv
    have habsEqv : ∀ x y : WRat, WRat.eqv x y → WRat.eqv (WRat.abs x) (WRat.abs y) := by
      intro x y hxy
      unfold WRat.eqv at hxy ⊢
      unfold WRat.abs
      dsimp only
      have hna : (x.num * (y.den : Int)).natAbs = (y.num * (x.den : Int)).natAbs :=
        congrArg Int.natAbs hxy
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at hna
      have := congrArg (fun n : Nat => (n : Int)) hna
      simpa [Int.ofNat_eq_natCast, Int.natCast_mul] using this
    have hleTarget : WRat.le
        (WRat.abs (WRat.ofInt (2 * (u i).toInt - (v i).toInt + lap.toInt / 4) - targetQ))
        ⟨3, 4, by decide⟩ := by
      show WRat.le (WRat.abs (WRat.add (WRat.ofInt _) (WRat.neg targetQ))) ⟨3, 4, by decide⟩
      unfold WRat.le WRat.abs WRat.add WRat.neg WRat.ofInt targetQ
      dsimp only
      simp only [Int.ofNat_eq_natCast]
      omega
    exact WRat.le_of_eqv_left (habsEqv _ _ hdiffEqv) hleTarget
  · have h0 : waveCellBV u v i = 0#64 := by simp [waveCellBV, hin]
    have hw0 : Acoustics.waveStep1D 6 waveCourantHalf
        (fun k => WRat.ofInt (u k).toInt) (fun k => WRat.ofInt (v k).toInt) i = WRat.zero := by
      simp [Acoustics.waveStep1D, hin]
    rw [h0, hw0]
    exact RealBound.refl WRat.zero ⟨3, 4, by decide⟩ (by unfold WRat.le WRat.zero; decide)

end WrelaDomainTargets.AcousticsWave
