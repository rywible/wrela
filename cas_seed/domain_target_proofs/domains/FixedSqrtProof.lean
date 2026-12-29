/-
  FixedSqrtProof.lean:
  v4 AC 3 — Float-free exact `Fixed<65536>` RV64IM binary square root (`fixed_sqrt.bin`)
  and 6-kernel ULP bracket (`out^2 <= x < (out + 1/65536)^2`), `RealBound` (`|out^2 - x| <= eps`),
  and exact RV64IM step-budget (`steps <= 163 <= 256`) proof matching
  `specs/v4/fixed_sqrt.wrela` and `WrelaCore.Core.DataAndStreams.RealBound`.

  Zero `sorry`, zero custom axioms, zero `native_decide` / `bv_decide`, zero floats.
-/
import WrelaCore.Constitution.Bridge
import WrelaCore.Core.DataAndStreams

namespace WrelaDomainTargets.FixedSqrt

open WrelaCore.Semantics
open WrelaCore.Isa.Rv64
open WrelaCore.Constitution
open WrelaCore.Core.DataAndStreams

/-- Exact 13-word RV64IM binary matching `cas_seed/domain_target_proofs/bins/fixed_sqrt.bin`. -/
def fixedSqrtWords : List InstWord :=
  [ 0x00053283#32, 0x01029293#32, 0x00000313#32, 0x00100393#32, 0x01939393#32
  , 0x00730e33#32, 0x03ce0eb3#32, 0x01d2e463#32, 0x000e0313#32, 0x0013d393#32
  , 0xfe0396e3#32, 0x00030513#32, 0x00008067#32 ]

/-- Maximum supported Q16.16 fixed-point input (`1_000_000.0` in `Fixed<65536>`). -/
def MAX_FIXED_X : Nat := 65536000000

/-- Spec deployment step budget (`deploy fixed_sqrt { budget steps <= 256 }`). -/
def FIXED_SQRT_STEP_BUDGET : Nat := 256

/-- Positive fixed-point scale `65536 = 2^16`. -/
theorem scale65536_pos : (65536 : Nat) > 0 := by decide

/-- Convert a raw Q16.16 natural number to exact `WRat`. -/
def fixedQ16ToWRat (raw : Nat) : WRat :=
  (Fixed.mk (raw : Int) : Fixed 65536).toWRat scale65536_pos

/-! ## Symbolic RV64IM Helpers -/

private theorem fetch_at_code (s : MachineState) (k : Nat) (i : Instr)
    (hc : s.code = loadWords CODE_BASE fixedSqrtWords)
    (hp : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * k))
    (hk : fixedSqrtWords[k]? = some (encode i))
    (hb : 4 * k < 2 ^ 64) :
    s.code s.pc = some (encode i) := by
  rw [hc, hp, loadWords_at CODE_BASE fixedSqrtWords k hb, hk]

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

private theorem add_imm_zero (x : Word) : x + BitVec.signExtend 64 0#12 = x := by
  have h0 : BitVec.signExtend 64 0#12 = 0#64 := rfl
  rw [h0, BitVec.add_zero]

private theorem bv_ofNat_add (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat]

private theorem bv_ofNat_mul (a b : Nat) :
    BitVec.ofNat 64 a * BitVec.ofNat 64 b = BitVec.ofNat 64 (a * b) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_mul, BitVec.toNat_ofNat]

private theorem bv_ushiftRight1_pow2 (k : Nat) (hk : k < 26) :
    BitVec.ushiftRight (BitVec.ofNat 64 (2 ^ (k + 1))) 1 = BitVec.ofNat 64 (2 ^ k) := by
  have hlt1 : 2 ^ (k + 1) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  have hlt0 : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  apply BitVec.eq_of_toNat_eq
  change ((BitVec.ofNat 64 (2 ^ (k + 1))) >>> 1).toNat = (BitVec.ofNat 64 (2 ^ k)).toNat
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt0, Nat.shiftRight_eq_div_pow]
  rw [Nat.pow_succ, Nat.pow_one, Nat.mul_div_cancel _ (by decide)]

private theorem bv_ushiftRight1_one :
    BitVec.ushiftRight (BitVec.ofNat 64 (2 ^ 0)) 1 = 0#64 := rfl

private theorem sll16_eq_mul (x : Nat) (hx : x ≤ MAX_FIXED_X) :
    BitVec.ofNat 64 x <<< 16 = BitVec.ofNat 64 (x * 65536) := by
  unfold MAX_FIXED_X at hx
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-- Inductive 26-bit binary integer-square-root loop proof for instructions 5..10.
    For bit position `k` (`0 ≤ k ≤ 25`), maintains `r^2 ≤ n < (r + 2^(k+1))^2`,
    `r + 2^(k+1) ≤ 2^26`, and exact step-count envelope `5 * (k + 1) ≤ steps ≤ 6 * (k + 1)`. -/
private theorem fixed_sqrt_loop (n : Nat) (hn : n < 2 ^ 52) :
    ∀ (k : Nat) (r : Nat) (s : MachineState),
      k ≤ 25 →
      r * r ≤ n →
      n < (r + 2 ^ (k + 1)) * (r + 2 ^ (k + 1)) →
      r + 2 ^ (k + 1) ≤ 2 ^ 26 →
      s.code = loadWords CODE_BASE fixedSqrtWords →
      s.pc = CODE_BASE + BitVec.ofNat 64 (4 * 5) →
      s.getReg .x1 = HALT_ADDR →
      s.getReg .x5 = BitVec.ofNat 64 n →
      s.getReg .x6 = BitVec.ofNat 64 r →
      s.getReg .x7 = BitVec.ofNat 64 (2 ^ k) →
      ∃ steps s' rf,
        stepN steps s = some s' ∧
        steps ≤ 6 * (k + 1) ∧
        s'.code = s.code ∧
        s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * 11) ∧
        s'.getReg .x1 = HALT_ADDR ∧
        s'.getReg .x6 = BitVec.ofNat 64 rf ∧
        rf * rf ≤ n ∧
        n < (rf + 1) * (rf + 1) := by
  intro k
  induction k with
  | zero =>
    intro r s _ hlo hhi hcap hcode hpc hx1 hx5 hx6 hx7
    let cand := r + 1
    have hcandLt : cand < 2 ^ 26 := by simp [cand]; omega
    have h52 : 2 ^ 26 * 2 ^ 26 = 2 ^ 52 := by decide
    have hsqLt : cand * cand < 2 ^ 52 := by rw [← h52]; exact Nat.mul_lt_mul'' hcandLt hcandLt
    obtain ⟨s1, hs1, hp1', hc1, _, _, hr1⟩ :=
      mk_step_reg (by decide) (step_ADD s .x28 .x6 .x7
        (fetch_at_code s 5 _ hcode hpc rfl (by decide)))
    have hp1 : s1.pc = CODE_BASE + BitVec.ofNat 64 (4 * 6) := by rw [hp1', hpc]; rfl
    have hx28_1 : s1.getReg .x28 = BitVec.ofNat 64 cand := by
      rw [hr1, if_pos rfl, hx6, hx7, bv_ofNat_add]
    obtain ⟨s2, hs2, hp2', hc2, _, _, hr2⟩ :=
      mk_step_reg (by decide) (step_MUL s1 .x29 .x28 .x28
        (fetch_at_code s1 6 _ (hc1.trans hcode) hp1 rfl (by decide)))
    have hp2 : s2.pc = CODE_BASE + BitVec.ofNat 64 (4 * 7) := by rw [hp2', hp1]; rfl
    have hx29_2 : s2.getReg .x29 = BitVec.ofNat 64 (cand * cand) := by
      rw [hr2, if_pos rfl, hx28_1, bv_ofNat_mul]
    have hx5_2 : s2.getReg .x5 = BitVec.ofNat 64 n := by
      rw [hr2, if_neg (by decide), hr1, if_neg (by decide), hx5]
    obtain ⟨s3, hs3, hp3', hc3, _, _, hr3⟩ :=
      mk_step_pc (step_BLTU s2 .x5 .x29 8#13
        (fetch_at_code s2 7 _ (hc2.trans (hc1.trans hcode)) hp2 rfl (by decide))
        rfl (by intro _; rw [hp2]; rfl))
    have hultEq : BitVec.ult (s2.getReg .x5) (s2.getReg .x29) = decide (n < cand * cand) := by
      rw [hx5_2, hx29_2]
      unfold BitVec.ult
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    by_cases hlt : n < cand * cand
    · have hp3 : s3.pc = CODE_BASE + BitVec.ofNat 64 (4 * 9) := by
        rw [hp3', hultEq]; simp [hlt, hp2]; rfl
      obtain ⟨s4, hs4, hp4', hc4, _, _, hr4⟩ :=
        mk_step_reg (by decide) (step_SRLI s3 .x7 .x7 1#6
          (fetch_at_code s3 9 _ (hc3.trans (hc2.trans (hc1.trans hcode))) hp3 rfl (by decide)))
      have hp4 : s4.pc = CODE_BASE + BitVec.ofNat 64 (4 * 10) := by rw [hp4', hp3]; rfl
      have hx7_4 : s4.getReg .x7 = 0#64 := by
        rw [hr4, if_pos rfl, hr3, hr2, if_neg (by decide), hr1, if_neg (by decide), hx7]
        exact bv_ushiftRight1_one
      obtain ⟨s5, hs5, hp5', hc5, _, _, hr5⟩ :=
        mk_step_pc (step_BNE s4 .x7 .x0 0x1fec#13
          (fetch_at_code s4 10 _ (hc4.trans (hc3.trans (hc2.trans (hc1.trans hcode)))) hp4 rfl (by decide))
          rfl (by intro _; rw [hp4]; rfl))
      have hp5 : s5.pc = CODE_BASE + BitVec.ofNat 64 (4 * 11) := by
        rw [hp5', hx7_4, MachineState.getReg_x0]; simp [hp4]; rfl
      refine ⟨5, s5, r,
        by rw [stepN_cons 4 s s1 hs1, stepN_cons 3 s1 s2 hs2, stepN_cons 2 s2 s3 hs3,
               stepN_cons 1 s3 s4 hs4, stepN_cons 0 s4 s5 hs5, stepN_zero],
        by omega,
        hc5.trans (hc4.trans (hc3.trans (hc2.trans hc1))), hp5,
        by rw [hr5, hr4, if_neg (by decide), hr3, hr2, if_neg (by decide), hr1, if_neg (by decide), hx1],
        by rw [hr5, hr4, if_neg (by decide), hr3, hr2, if_neg (by decide), hr1, if_neg (by decide), hx6],
        hlo, hlt⟩
    · have hp3 : s3.pc = CODE_BASE + BitVec.ofNat 64 (4 * 8) := by
        rw [hp3', hultEq]; simp [hlt, hp2]; rfl
      obtain ⟨s4, hs4, hp4', hc4, _, _, hr4⟩ :=
        mk_step_reg (by decide) (step_ADDI s3 .x6 .x28 0#12
          (fetch_at_code s3 8 _ (hc3.trans (hc2.trans (hc1.trans hcode))) hp3 rfl (by decide)))
      have hp4 : s4.pc = CODE_BASE + BitVec.ofNat 64 (4 * 9) := by rw [hp4', hp3]; rfl
      obtain ⟨s5, hs5, hp5', hc5, _, _, hr5⟩ :=
        mk_step_reg (by decide) (step_SRLI s4 .x7 .x7 1#6
          (fetch_at_code s4 9 _ (hc4.trans (hc3.trans (hc2.trans (hc1.trans hcode)))) hp4 rfl (by decide)))
      have hp5 : s5.pc = CODE_BASE + BitVec.ofNat 64 (4 * 10) := by rw [hp5', hp4]; rfl
      have hx7_5 : s5.getReg .x7 = 0#64 := by
        rw [hr5, if_pos rfl, hr4, if_neg (by decide), hr3, hr2, if_neg (by decide), hr1, if_neg (by decide), hx7]
        exact bv_ushiftRight1_one
      obtain ⟨s6, hs6, hp6', hc6, _, _, hr6⟩ :=
        mk_step_pc (step_BNE s5 .x7 .x0 0x1fec#13
          (fetch_at_code s5 10 _ (hc5.trans (hc4.trans (hc3.trans (hc2.trans (hc1.trans hcode))))) hp5 rfl (by decide))
          rfl (by intro _; rw [hp5]; rfl))
      have hp6 : s6.pc = CODE_BASE + BitVec.ofNat 64 (4 * 11) := by
        rw [hp6', hx7_5, MachineState.getReg_x0]; simp [hp5]; rfl
      refine ⟨6, s6, cand,
        by rw [stepN_cons 5 s s1 hs1, stepN_cons 4 s1 s2 hs2, stepN_cons 3 s2 s3 hs3,
               stepN_cons 2 s3 s4 hs4, stepN_cons 1 s4 s5 hs5, stepN_cons 0 s5 s6 hs6, stepN_zero],
        by omega,
        hc6.trans (hc5.trans (hc4.trans (hc3.trans (hc2.trans hc1)))), hp6,
        by rw [hr6, hr5, if_neg (by decide), hr4, if_neg (by decide), hr3, hr2, if_neg (by decide), hr1, if_neg (by decide), hx1],
        by rw [hr6, hr5, if_neg (by decide), hr4, if_pos rfl, hr3, hr2, if_neg (by decide), hx28_1, add_imm_zero],
        by omega, by simpa [cand, Nat.add_assoc] using hhi⟩
  | succ k' ih =>
    intro r s hk hlo hhi hcap hcode hpc hx1 hx5 hx6 hx7
    have hpow1 : 2 ^ (k' + 1) = 2 * 2 ^ k' := by rw [Nat.pow_succ]; omega
    have hpow2 : 2 ^ (k' + 1 + 1) = 4 * 2 ^ k' := by rw [Nat.pow_succ, hpow1]; omega
    let cand := r + 2 ^ (k' + 1)
    have hcandLt : cand < 2 ^ 26 := by
      have hpos : 0 < 2 ^ k' := Nat.pow_pos (by decide)
      dsimp only [cand]; omega
    have h52 : 2 ^ 26 * 2 ^ 26 = 2 ^ 52 := by decide
    have hsqLt : cand * cand < 2 ^ 52 := by rw [← h52]; exact Nat.mul_lt_mul'' hcandLt hcandLt
    obtain ⟨s1, hs1, hp1', hc1, _, _, hr1⟩ :=
      mk_step_reg (by decide) (step_ADD s .x28 .x6 .x7
        (fetch_at_code s 5 _ hcode hpc rfl (by decide)))
    have hp1 : s1.pc = CODE_BASE + BitVec.ofNat 64 (4 * 6) := by rw [hp1', hpc]; rfl
    have hx28_1 : s1.getReg .x28 = BitVec.ofNat 64 cand := by
      rw [hr1, if_pos rfl, hx6, hx7, bv_ofNat_add]
    obtain ⟨s2, hs2, hp2', hc2, _, _, hr2⟩ :=
      mk_step_reg (by decide) (step_MUL s1 .x29 .x28 .x28
        (fetch_at_code s1 6 _ (hc1.trans hcode) hp1 rfl (by decide)))
    have hp2 : s2.pc = CODE_BASE + BitVec.ofNat 64 (4 * 7) := by rw [hp2', hp1]; rfl
    have hx29_2 : s2.getReg .x29 = BitVec.ofNat 64 (cand * cand) := by
      rw [hr2, if_pos rfl, hx28_1, bv_ofNat_mul]
    have hx5_2 : s2.getReg .x5 = BitVec.ofNat 64 n := by
      rw [hr2, if_neg (by decide), hr1, if_neg (by decide), hx5]
    obtain ⟨s3, hs3, hp3', hc3, _, _, hr3⟩ :=
      mk_step_pc (step_BLTU s2 .x5 .x29 8#13
        (fetch_at_code s2 7 _ (hc2.trans (hc1.trans hcode)) hp2 rfl (by decide))
        rfl (by intro _; rw [hp2]; rfl))
    have hultEq : BitVec.ult (s2.getReg .x5) (s2.getReg .x29) = decide (n < cand * cand) := by
      rw [hx5_2, hx29_2]
      unfold BitVec.ult
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hpowNZ : BitVec.ofNat 64 (2 ^ k') ≠ 0#64 := by
      intro heq
      have hpos : 0 < 2 ^ k' := Nat.pow_pos (by decide)
      have hlt64 : 2 ^ k' < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
      have hn := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64] at hn
      have h0 : (0#64 : Word).toNat = 0 := rfl
      rw [h0] at hn
      omega
    by_cases hlt : n < cand * cand
    · have hp3 : s3.pc = CODE_BASE + BitVec.ofNat 64 (4 * 9) := by
        rw [hp3', hultEq]; simp [hlt, hp2]; rfl
      obtain ⟨s4, hs4, hp4', hc4, _, _, hr4⟩ :=
        mk_step_reg (by decide) (step_SRLI s3 .x7 .x7 1#6
          (fetch_at_code s3 9 _ (hc3.trans (hc2.trans (hc1.trans hcode))) hp3 rfl (by decide)))
      have hp4 : s4.pc = CODE_BASE + BitVec.ofNat 64 (4 * 10) := by rw [hp4', hp3]; rfl
      have hx7_4 : s4.getReg .x7 = BitVec.ofNat 64 (2 ^ k') := by
        rw [hr4, if_pos rfl, hr3, hr2, if_neg (by decide), hr1, if_neg (by decide), hx7]
        exact bv_ushiftRight1_pow2 k' (by omega)
      obtain ⟨s5, hs5, hp5', hc5, _, _, hr5⟩ :=
        mk_step_pc (step_BNE s4 .x7 .x0 0x1fec#13
          (fetch_at_code s4 10 _ (hc4.trans (hc3.trans (hc2.trans (hc1.trans hcode)))) hp4 rfl (by decide))
          rfl (by intro _; rw [hp4]; rfl))
      have hbne : (s4.getReg .x7 != s4.getReg .x0) = true := by
        rw [hx7_4, MachineState.getReg_x0]; simp [bne, beq_false_of_ne hpowNZ]
      have hp5 : s5.pc = CODE_BASE + BitVec.ofNat 64 (4 * 5) := by
        rw [hp5', hbne, if_pos rfl, hp4]; rfl
      have h5steps : stepN 5 s = some s5 := by
        rw [stepN_cons 4 s s1 hs1, stepN_cons 3 s1 s2 hs2, stepN_cons 2 s2 s3 hs3,
            stepN_cons 1 s3 s4 hs4, stepN_cons 0 s4 s5 hs5, stepN_zero]
      have hcode5 : s5.code = s.code := hc5.trans (hc4.trans (hc3.trans (hc2.trans hc1)))
      obtain ⟨stRec, sf, rf, hrRec, hstRec, hcodef, hpcf, hx1f, hx6f, hloF, hhiF⟩ :=
        ih r s5 (by omega) hlo hlt (by omega) (hcode5.trans hcode) hp5
          (by rw [hr5, hr4, if_neg (by decide), hr3, hr2, if_neg (by decide), hr1, if_neg (by decide), hx1])
          (by rw [hr5, hr4, if_neg (by decide), hr3, hx5_2])
          (by rw [hr5, hr4, if_neg (by decide), hr3, hr2, if_neg (by decide), hr1, if_neg (by decide), hx6])
          (by rw [hr5, hx7_4])
      exact ⟨5 + stRec, sf, rf, stepN_trans h5steps hrRec, by omega, hcodef.trans hcode5, hpcf, hx1f, hx6f, hloF, hhiF⟩
    · have hp3 : s3.pc = CODE_BASE + BitVec.ofNat 64 (4 * 8) := by
        rw [hp3', hultEq]; simp [hlt, hp2]; rfl
      obtain ⟨s4, hs4, hp4', hc4, _, _, hr4⟩ :=
        mk_step_reg (by decide) (step_ADDI s3 .x6 .x28 0#12
          (fetch_at_code s3 8 _ (hc3.trans (hc2.trans (hc1.trans hcode))) hp3 rfl (by decide)))
      have hp4 : s4.pc = CODE_BASE + BitVec.ofNat 64 (4 * 9) := by rw [hp4', hp3]; rfl
      obtain ⟨s5, hs5, hp5', hc5, _, _, hr5⟩ :=
        mk_step_reg (by decide) (step_SRLI s4 .x7 .x7 1#6
          (fetch_at_code s4 9 _ (hc4.trans (hc3.trans (hc2.trans (hc1.trans hcode)))) hp4 rfl (by decide)))
      have hp5 : s5.pc = CODE_BASE + BitVec.ofNat 64 (4 * 10) := by rw [hp5', hp4]; rfl
      have hx7_5 : s5.getReg .x7 = BitVec.ofNat 64 (2 ^ k') := by
        rw [hr5, if_pos rfl, hr4, if_neg (by decide), hr3, hr2, if_neg (by decide), hr1, if_neg (by decide), hx7]
        exact bv_ushiftRight1_pow2 k' (by omega)
      obtain ⟨s6, hs6, hp6', hc6, _, _, hr6⟩ :=
        mk_step_pc (step_BNE s5 .x7 .x0 0x1fec#13
          (fetch_at_code s5 10 _ (hc5.trans (hc4.trans (hc3.trans (hc2.trans (hc1.trans hcode))))) hp5 rfl (by decide))
          rfl (by intro _; rw [hp5]; rfl))
      have hbne : (s5.getReg .x7 != s5.getReg .x0) = true := by
        rw [hx7_5, MachineState.getReg_x0]; simp [bne, beq_false_of_ne hpowNZ]
      have hp6 : s6.pc = CODE_BASE + BitVec.ofNat 64 (4 * 5) := by
        rw [hp6', hbne, if_pos rfl, hp5]; rfl
      have h6steps : stepN 6 s = some s6 := by
        rw [stepN_cons 5 s s1 hs1, stepN_cons 4 s1 s2 hs2, stepN_cons 3 s2 s3 hs3,
            stepN_cons 2 s3 s4 hs4, stepN_cons 1 s4 s5 hs5, stepN_cons 0 s5 s6 hs6, stepN_zero]
      have hcode6 : s6.code = s.code := hc6.trans (hc5.trans (hc4.trans (hc3.trans (hc2.trans hc1))))
      have hsumEq : cand + 2 ^ (k' + 1) = r + 2 ^ (k' + 1 + 1) := by
        simp only [cand]; omega
      obtain ⟨stRec, sf, rf, hrRec, hstRec, hcodef, hpcf, hx1f, hx6f, hloF, hhiF⟩ :=
        ih cand s6 (by omega) (by omega) (by rw [hsumEq]; exact hhi) (by omega)
          (hcode6.trans hcode) hp6
          (by rw [hr6, hr5, if_neg (by decide), hr4, if_neg (by decide), hr3, hr2, if_neg (by decide), hr1, if_neg (by decide), hx1])
          (by rw [hr6, hr5, if_neg (by decide), hr4, if_neg (by decide), hr3, hx5_2])
          (by rw [hr6, hr5, if_neg (by decide), hr4, if_pos rfl, hr3, hr2, if_neg (by decide), hx28_1, add_imm_zero])
          (by rw [hr6, hx7_5])
      exact ⟨6 + stRec, sf, rf, stepN_trans h6steps hrRec, by omega, hcodef.trans hcode6, hpcf, hx1f, hx6f, hloF, hhiF⟩

/-- Exact RV64IM execution of `fixedSqrtWords`: for EVERY Q16.16 input `0 ≤ x ≤ 65536000000`,
    halts at `HALT_ADDR` in `steps ≤ 163 ≤ 256` (`FIXED_SQRT_STEP_BUDGET`) with
    `r = (s'.getReg .x10).toNat` satisfying `r^2 ≤ x * 65536 < (r + 1)^2`! -/
theorem fixed_sqrt_rv64_exact (x : Nat) (hx : x ≤ MAX_FIXED_X) :
    let inp : PureInput := { arrays := [[BitVec.ofNat 64 x]], scalars := [] }
    ∃ steps s' r,
      stepN steps (initPureState fixedSqrtWords inp) = some s' ∧
      steps ≤ 163 ∧
      steps ≤ FIXED_SQRT_STEP_BUDGET ∧
      s'.pc = HALT_ADDR ∧
      s'.getReg .x10 = BitVec.ofNat 64 r ∧
      (s'.getReg .x10).toNat = r ∧
      r * r ≤ x * 65536 ∧
      x * 65536 < (r + 1) * (r + 1) := by
  intro inp
  have hmax := hx
  unfold MAX_FIXED_X at hmax
  let s0 := initPureState fixedSqrtWords inp
  have hcode0 : s0.code = loadWords CODE_BASE fixedSqrtWords := rfl
  have hld : readDword s0.mem (s0.getReg .x10 + BitVec.signExtend 64 0#12) = BitVec.ofNat 64 x := by
    have h0 := readDword_initPureMem [BitVec.ofNat 64 x] 0 (by simp) (by simp [MAX_ARRAY_LEN])
    simpa [s0, inp] using h0
  obtain ⟨s1, hs1, hp1', hc1, _, _, hr1⟩ :=
    mk_step_reg (by decide) (step_LD s0 .x5 .x10 0#12
      (fetch_at_code s0 0 _ hcode0 (by simp [s0]) rfl (by decide))
      (inBase_valid_dword 0 (by decide)))
  have hp1 : s1.pc = CODE_BASE + BitVec.ofNat 64 (4 * 1) := by rw [hp1']; rfl
  obtain ⟨s2, hs2, hp2', hc2, _, _, hr2⟩ :=
    mk_step_reg (by decide) (step_SLLI s1 .x5 .x5 16#6
      (fetch_at_code s1 1 _ (hc1.trans hcode0) hp1 rfl (by decide)))
  have hp2 : s2.pc = CODE_BASE + BitVec.ofNat 64 (4 * 2) := by rw [hp2', hp1]; rfl
  obtain ⟨s3, hs3, hp3', hc3, _, _, hr3⟩ :=
    mk_step_reg (by decide) (step_ADDI s2 .x6 .x0 0#12
      (fetch_at_code s2 2 _ (hc2.trans (hc1.trans hcode0)) hp2 rfl (by decide)))
  have hp3 : s3.pc = CODE_BASE + BitVec.ofNat 64 (4 * 3) := by rw [hp3', hp2]; rfl
  obtain ⟨s4, hs4, hp4', hc4, _, _, hr4⟩ :=
    mk_step_reg (by decide) (step_ADDI s3 .x7 .x0 1#12
      (fetch_at_code s3 3 _ (hc3.trans (hc2.trans (hc1.trans hcode0))) hp3 rfl (by decide)))
  have hp4 : s4.pc = CODE_BASE + BitVec.ofNat 64 (4 * 4) := by rw [hp4', hp3]; rfl
  obtain ⟨s5, hs5, hp5', hc5, _, _, hr5⟩ :=
    mk_step_reg (by decide) (step_SLLI s4 .x7 .x7 25#6
      (fetch_at_code s4 4 _ (hc4.trans (hc3.trans (hc2.trans (hc1.trans hcode0)))) hp4 rfl (by decide)))
  have hp5 : s5.pc = CODE_BASE + BitVec.ofNat 64 (4 * 5) := by rw [hp5', hp4]; rfl
  have hprol : stepN 5 s0 = some s5 := by
    rw [stepN_cons 4 s0 s1 hs1, stepN_cons 3 s1 s2 hs2, stepN_cons 2 s2 s3 hs3,
        stepN_cons 1 s3 s4 hs4, stepN_cons 0 s4 s5 hs5, stepN_zero]
  have hcode5 : s5.code = loadWords CODE_BASE fixedSqrtWords :=
    hc5.trans (hc4.trans (hc3.trans (hc2.trans (hc1.trans hcode0))))
  have hx5_5 : s5.getReg .x5 = BitVec.ofNat 64 (x * 65536) := by
    rw [hr5, if_neg (by decide), hr4, if_neg (by decide), hr3, if_neg (by decide),
        hr2, if_pos rfl, hr1, if_pos rfl, hld]
    exact sll16_eq_mul x hx
  have hx6_5 : s5.getReg .x6 = BitVec.ofNat 64 0 := by
    rw [hr5, if_neg (by decide), hr4, if_neg (by decide), hr3, if_pos rfl, MachineState.getReg_x0]; rfl
  have hx7_5 : s5.getReg .x7 = BitVec.ofNat 64 (2 ^ 25) := by
    rw [hr5, if_pos rfl, hr4, if_pos rfl, MachineState.getReg_x0]; rfl
  have hx1_5 : s5.getReg .x1 = HALT_ADDR := by
    rw [hr5, if_neg (by decide), hr4, if_neg (by decide), hr3, if_neg (by decide),
        hr2, if_neg (by decide), hr1, if_neg (by decide)]; rfl
  obtain ⟨stLoop, sL, r, hrLoop, hstLoop, hcodeL, hpcL, hx1L, hx6L, hlo, hhi⟩ :=
    fixed_sqrt_loop (x * 65536) (by omega) 25 0 s5 (by decide) (by omega) (by omega) (by decide)
      hcode5 hp5 hx1_5 hx5_5 hx6_5 hx7_5
  obtain ⟨sE1, hsE1, hpE1', hcE1, _, _, hrE1⟩ :=
    mk_step_reg (by decide) (step_ADDI sL .x10 .x6 0#12
      (fetch_at_code sL 11 _ (hcodeL.trans hcode5) hpcL rfl (by decide)))
  have hpE1 : sE1.pc = CODE_BASE + BitVec.ofNat 64 (4 * 12) := by rw [hpE1', hpcL]; rfl
  have hx1_E1 : sE1.getReg .x1 = HALT_ADDR := by rw [hrE1, if_neg (by decide), hx1L]
  have hjalr := step_JALR sE1 .x0 .x1 0#12
    (fetch_at_code sE1 12 _ (hcE1.trans (hcodeL.trans hcode5)) hpE1 rfl (by decide))
    (by rw [hx1_E1]; rfl)
  simp only [MachineState.setReg_x0] at hjalr
  obtain ⟨sF, hsF, hpF', _, _, _, hrF⟩ := mk_step_pc hjalr
  have hepi : stepN 2 sL = some sF := by
    rw [stepN_cons 1 sL sE1 hsE1, stepN_cons 0 sE1 sF hsF, stepN_zero]
  have hx10F : sF.getReg .x10 = BitVec.ofNat 64 r := by
    rw [hrF, hrE1, if_pos rfl, hx6L, add_imm_zero]
  have hrLt : r < 2 ^ 64 := by
    by_cases hlt : r < 2 ^ 64
    · exact hlt
    · exfalso
      have h1 : 2 ^ 26 ≤ r := by omega
      have h2 : 2 ^ 26 * 2 ^ 26 ≤ r * r := Nat.mul_le_mul h1 h1
      omega
  refine ⟨5 + stLoop + 2, sF, r,
    stepN_trans (stepN_trans hprol hrLoop) hepi,
    by omega,
    by unfold FIXED_SQRT_STEP_BUDGET; omega,
    by rw [hpF', hx1_E1]; rfl, hx10F,
    by rw [hx10F, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrLt], hlo, hhi⟩

/-! ## Exact `Fixed<65536>` ULP Bracket & `Real ± eps` (`RealBound`) Theorems -/

/-- Exact rational ULP bracket in `WRat`: `out^2 ≤ x < (out + 1/65536)^2`. -/
theorem fixed_sqrt_ulp_bracket (x r : Nat)
    (hlo : r * r ≤ x * 65536) (hhi : x * 65536 < (r + 1) * (r + 1)) :
    WRat.le (fixedQ16ToWRat r * fixedQ16ToWRat r) (fixedQ16ToWRat x) ∧
    WRat.lt (fixedQ16ToWRat x) (fixedQ16ToWRat (r + 1) * fixedQ16ToWRat (r + 1)) := by
  constructor
  · show WRat.le (WRat.mul ⟨(r : Int), 65536, scale65536_pos⟩ ⟨(r : Int), 65536, scale65536_pos⟩)
                 ⟨(x : Int), 65536, scale65536_pos⟩
    unfold WRat.le WRat.mul; dsimp only
    have h1 : ((r : Int) * (r : Int)) = ((r * r : Nat) : Int) := by simp [Int.natCast_mul]
    rw [h1]; omega
  · show WRat.lt ⟨(x : Int), 65536, scale65536_pos⟩
                 (WRat.mul ⟨((r + 1 : Nat) : Int), 65536, scale65536_pos⟩
                           ⟨((r + 1 : Nat) : Int), 65536, scale65536_pos⟩)
    unfold WRat.lt WRat.mul; dsimp only
    have h1 : (((r + 1 : Nat) : Int) * ((r + 1 : Nat) : Int)) = (((r + 1) * (r + 1) : Nat) : Int) := by
      simp [Int.natCast_mul]
    rw [h1]; omega

/-- Exact `RealBound` theorem directly from the integer square-root bracket:
    `|r^2 / 65536^2 - x / 65536| ≤ 2 * r / 65536^2`. -/
theorem fixed_sqrt_tight_realBound (x r : Nat)
    (hlo : r * r ≤ x * 65536) (hhi : x * 65536 < (r + 1) * (r + 1)) :
    RealBound (fixedQ16ToWRat r * fixedQ16ToWRat r) (fixedQ16ToWRat x)
      ⟨(2 * r : Int), 65536 * 65536, by decide⟩ := by
  refine ⟨by rw [WRat.zero_le_iff]; dsimp only; omega, ?_⟩
  show WRat.le
    (WRat.abs (WRat.add (WRat.mul ⟨(r : Int), 65536, scale65536_pos⟩ ⟨(r : Int), 65536, scale65536_pos⟩)
                        (WRat.neg ⟨(x : Int), 65536, scale65536_pos⟩)))
    ⟨(2 * r : Int), 65536 * 65536, by decide⟩
  unfold WRat.le WRat.abs WRat.add WRat.neg WRat.mul
  dsimp only
  have hdiff : x * 65536 - r * r ≤ 2 * r := by
    have hexp : (r + 1) * (r + 1) = r * r + 2 * r + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    omega
  have hna : ((r : Int) * (r : Int) * ((65536 : Nat) : Int) + -(x : Int) * ((65536 * 65536 : Nat) : Int)).natAbs =
      (x * 65536 - r * r) * 65536 := by
    have hmul : (x : Int) * ((65536 * 65536 : Nat) : Int) = ((x * 65536 : Nat) : Int) * 65536 := by
      simp [Int.natCast_mul, Int.mul_assoc]
    have hrr : (r : Int) * (r : Int) = ((r * r : Nat) : Int) := by simp [Int.natCast_mul]
    rw [Int.neg_mul, hmul, hrr]
    have hsub : ((r * r : Nat) : Int) * ((65536 : Nat) : Int) + -(((x * 65536 : Nat) : Int) * 65536) =
        -((((x * 65536 - r * r) * 65536 : Nat) : Int)) := by omega
    rw [hsub, Int.natAbs_neg, Int.natAbs_natCast]
  simp only [Int.ofNat_eq_natCast]
  rw [hna]
  simp only [Int.natCast_mul]
  omega

/-- Global float-free RV64IM `Real ± eps` soundness over the full Q16.16 domain `[0, 1_000_000]`
    matching `specs/v4/fixed_sqrt.wrela`:
      - exact ULP bracket `out^2 <= x < (out + 1/65536)^2`
      - exact ULP residual `|out^2 - x| <= (2*out + 1/65536) / 65536`
      - uniform global bound `|out^2 - x| <= 1/32`
      - exact step budget `steps <= 163 <= 256`
      - exact zero anchor `x = 0 -> r = 0`. -/
theorem fixed_sqrt_rv64_realBound (x : Nat) (hx : x ≤ MAX_FIXED_X) :
    let inp : PureInput := { arrays := [[BitVec.ofNat 64 x]], scalars := [] }
    ∃ steps s' r,
      stepN steps (initPureState fixedSqrtWords inp) = some s' ∧
      steps ≤ FIXED_SQRT_STEP_BUDGET ∧
      s'.pc = HALT_ADDR ∧
      (s'.getReg .x10).toNat = r ∧
      WRat.le (fixedQ16ToWRat r * fixedQ16ToWRat r) (fixedQ16ToWRat x) ∧
      WRat.lt (fixedQ16ToWRat x) (fixedQ16ToWRat (r + 1) * fixedQ16ToWRat (r + 1)) ∧
      RealBound (fixedQ16ToWRat r * fixedQ16ToWRat r) (fixedQ16ToWRat x)
        ⟨(2 * r + 1 : Int), 65536 * 65536, by decide⟩ ∧
      RealBound (fixedQ16ToWRat r * fixedQ16ToWRat r) (fixedQ16ToWRat x) ⟨1, 32, by decide⟩ ∧
      (x = 0 → r = 0) := by
  intro inp
  obtain ⟨steps, s', r, hrun, _, hbud, hpc, _, hnat, hlo, hhi⟩ := fixed_sqrt_rv64_exact x hx
  have ⟨hulpLo, hulpHi⟩ := fixed_sqrt_ulp_bracket x r hlo hhi
  have htight := fixed_sqrt_tight_realBound x r hlo hhi
  have hrBound : r ≤ 65536000 := by
    unfold MAX_FIXED_X at hx
    by_cases hle : r ≤ 65536000
    · exact hle
    · exfalso
      have h1 : 65536001 ≤ r := by omega
      have h2 : 65536001 * 65536001 ≤ r * r := Nat.mul_le_mul h1 h1
      omega
  have hleUlp : WRat.le ⟨(2 * r : Int), 65536 * 65536, by decide⟩
                        ⟨(2 * r + 1 : Int), 65536 * 65536, by decide⟩ := by
    unfold WRat.le; dsimp only; omega
  have hle32 : WRat.le ⟨(2 * r : Int), 65536 * 65536, by decide⟩ ⟨1, 32, by decide⟩ := by
    unfold WRat.le; dsimp only; omega
  refine ⟨steps, s', r, hrun, hbud, hpc, hnat, hulpLo, hulpHi,
          RealBound.weaken htight hleUlp, RealBound.weaken htight hle32, ?_⟩
  intro hx0
  subst hx0
  have h0 : r * r = 0 := by omega
  rcases Nat.mul_eq_zero.mp h0 with hr0 | hr0 <;> exact hr0

/-- High-precision `Real ± 1/16384` bound on `x ∈ [0, 4.0]` within `steps ≤ 256`. -/
theorem fixed_sqrt_rv64_spec_precision (x : Nat) (hx : x ≤ 4 * 65536) :
    let inp : PureInput := { arrays := [[BitVec.ofNat 64 x]], scalars := [] }
    ∃ steps s' r,
      stepN steps (initPureState fixedSqrtWords inp) = some s' ∧
      steps ≤ FIXED_SQRT_STEP_BUDGET ∧
      s'.pc = HALT_ADDR ∧
      (s'.getReg .x10).toNat = r ∧
      RealBound (fixedQ16ToWRat r * fixedQ16ToWRat r) (fixedQ16ToWRat x) ⟨1, 16384, by decide⟩ := by
  intro inp
  obtain ⟨steps, s', r, hrun, _, hbud, hpc, _, hnat, hlo, hhi⟩ :=
    fixed_sqrt_rv64_exact x (by unfold MAX_FIXED_X; omega)
  have htight := fixed_sqrt_tight_realBound x r hlo hhi
  have hrBound : r ≤ 2 * 65536 := by
    by_cases hle : r ≤ 2 * 65536
    · exact hle
    · exfalso
      have h1 : 2 * 65536 + 1 ≤ r := by omega
      have h2 : (2 * 65536 + 1) * (2 * 65536 + 1) ≤ r * r := Nat.mul_le_mul h1 h1
      omega
  have hleEps : WRat.le ⟨(2 * r : Int), 65536 * 65536, by decide⟩ ⟨1, 16384, by decide⟩ := by
    unfold WRat.le; dsimp only; omega
  exact ⟨steps, s', r, hrun, hbud, hpc, hnat, RealBound.weaken htight hleEps⟩

/-- Exact monotonicity of the binary's fixed-point floor square root (`x1 ≤ x2 → r1 ≤ r2`). -/
theorem fixed_sqrt_monotone {x1 x2 r1 r2 : Nat}
    (hle : x1 ≤ x2)
    (hlo1 : r1 * r1 ≤ x1 * 65536)
    (hhi2 : x2 * 65536 < (r2 + 1) * (r2 + 1)) :
    r1 ≤ r2 := by
  by_cases hle' : r1 ≤ r2
  · exact hle'
  · exfalso
    have h1 : r2 + 1 ≤ r1 := by omega
    have h2 : (r2 + 1) * (r2 + 1) ≤ r1 * r1 := Nat.mul_le_mul h1 h1
    omega

end WrelaDomainTargets.FixedSqrt
