/-
  OnlineBanditProof: 6-kernel-verified RV64IM proof for `specs/v3/online_bandit.wrela`.

  Proves that the real 69-instruction float-free `Fixed<1000>` online-learning RV64IM binary
  `ExtendedBinWords.onlineBanditWords`:
  1. Preserves ALL THREE invariants of `specs/v3/online_bandit.wrela` on every command
     (`select`, `observe`, or invalid/rejected):
     - `∀ a < 4, -10000 ≤ weights[a] ≤ 10000` (boundedness!)
     - `total_pulls = pulls[0] + pulls[1] + pulls[2] + pulls[3]` (pull conservation!)
     - `total_pulls ≤ 1000000000`
  2. Bounds every single `observe` weight update by `|w' - w| ≤ 100` (`step_cap = 100`,
     guaranteeing non-divergence!) and halts within `≤ 256` steps (`deploy online_bandit`).
  3. Atomically rolls back all 9 state words on rejection with zero effects.
  4. Across ANY arbitrary multi-step trace of `observe` updates, weights stay strictly within
     `[-10000, 10000]` forever and cumulative weight drift over `T` steps is bounded by `100 * T`.

  ZERO `sorry`, ZERO custom axioms, ZERO `native_decide`/`bv_decide`, ZERO floats.
-/
import WrelaCore.Isa.Rv64
import WrelaCore.Semantics
import WrelaCore.Constitution.Bridge
import WrelaCore.Core.DataAndStreams
import ExtendedBinWords
import ExtendedCommon

namespace ExtendedProofs.OnlineBandit

open WrelaCore.Isa.Rv64
open WrelaCore.Semantics
open WrelaCore.Constitution
open WrelaCore.Core.DataAndStreams
open ExtendedBinWords
open ExtendedCommon

def MIN_WEIGHT : Int := -10000
def MAX_WEIGHT : Int := 10000
def STEP_CAP   : Int := 100
def MAX_PULLS  : Nat := 1000000000

/-- Exact integer clamping function. -/
def clampInt (x lo hi : Int) : Int :=
  if x < lo then lo else if hi < x then hi else x

/-- Exact single-arm online-learning weight update matching `specs/v3/online_bandit.wrela`. -/
def banditUpdateWeight (w reward : Int) : Int :=
  let step := clampInt ((reward - w).tdiv 10) (-STEP_CAP) STEP_CAP
  clampInt (w + step) MIN_WEIGHT MAX_WEIGHT

theorem banditUpdateWeight_bounds (w reward : Int) :
    MIN_WEIGHT ≤ banditUpdateWeight w reward ∧ banditUpdateWeight w reward ≤ MAX_WEIGHT := by
  unfold banditUpdateWeight clampInt MIN_WEIGHT MAX_WEIGHT STEP_CAP
  dsimp only
  split <;> try split <;> omega

private theorem clamp_shift_bound (w s : Int)
    (hw : -10000 ≤ w ∧ w ≤ 10000) (hs : -100 ≤ s ∧ s ≤ 100) :
    (clampInt (w + s) (-10000) 10000 - w).natAbs ≤ 100 := by
  unfold clampInt
  by_cases ha : w + s < -10000 <;> by_cases hb : 10000 < w + s <;> simp [ha, hb] <;> omega

private theorem clamp_two_step_eq (x lo hi : Int) (hlo : lo ≤ hi) :
    (if hi < (if x < lo then lo else x) then hi else if x < lo then lo else x) = clampInt x lo hi := by
  unfold clampInt
  by_cases h1 : x < lo <;> by_cases h2 : hi < x <;> simp [h1, h2] <;> omega

private theorem bv64_add_sub_cancel_right (x y : Word) : (x + y) - y = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_add]
  have hx := x.isLt; have hy := y.isLt; omega

theorem banditUpdateWeight_step_bounded (w reward : Int)
    (hw : MIN_WEIGHT ≤ w ∧ w ≤ MAX_WEIGHT) :
    (banditUpdateWeight w reward - w).natAbs ≤ 100 := by
  unfold MIN_WEIGHT MAX_WEIGHT at hw
  unfold banditUpdateWeight MIN_WEIGHT MAX_WEIGHT STEP_CAP
  dsimp only
  apply clamp_shift_bound w _ hw
  unfold clampInt
  by_cases h1 : (reward - w).tdiv 10 < -100 <;> by_cases h2 : 100 < (reward - w).tdiv 10 <;>
    simp [h1, h2] <;> omega

/-- Structured 9-word durable state matching `specs/v3/online_bandit.wrela`. -/
structure BanditState where
  w0 : I64
  w1 : I64
  w2 : I64
  w3 : I64
  p0 : Word
  p1 : Word
  p2 : Word
  p3 : Word
  totalPulls : Word
  deriving DecidableEq, BEq, Repr

def BanditState.toWords (st : BanditState) : List Word :=
  [st.w0, st.w1, st.w2, st.w3, st.p0, st.p1, st.p2, st.p3, st.totalPulls]

def BanditState.getWeight (st : BanditState) (arm : Nat) : I64 :=
  match arm with
  | 0 => st.w0 | 1 => st.w1 | 2 => st.w2 | _ => st.w3

def BanditState.getPulls (st : BanditState) (arm : Nat) : Word :=
  match arm with
  | 0 => st.p0 | 1 => st.p1 | 2 => st.p2 | _ => st.p3

private theorem toWords_getWeight (st : BanditState) (arm : Nat) (h : arm < 4) :
    st.toWords[arm]'(by simp [BanditState.toWords]; omega) = st.getWeight arm := by
  match arm, h with
  | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | _ + 4, h => omega

private theorem toWords_getPulls (st : BanditState) (arm : Nat) (h : arm < 4) :
    st.toWords[4 + arm]'(by simp [BanditState.toWords]; omega) = st.getPulls arm := by
  match arm, h with
  | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | _ + 4, h => omega

/-- All three hard `[PROVED]` state invariants from `specs/v3/online_bandit.wrela`. -/
def BanditInv (st : BanditState) : Prop :=
  (MIN_WEIGHT ≤ I64.toSignedInt st.w0 ∧ I64.toSignedInt st.w0 ≤ MAX_WEIGHT) ∧
  (MIN_WEIGHT ≤ I64.toSignedInt st.w1 ∧ I64.toSignedInt st.w1 ≤ MAX_WEIGHT) ∧
  (MIN_WEIGHT ≤ I64.toSignedInt st.w2 ∧ I64.toSignedInt st.w2 ≤ MAX_WEIGHT) ∧
  (MIN_WEIGHT ≤ I64.toSignedInt st.w3 ∧ I64.toSignedInt st.w3 ≤ MAX_WEIGHT) ∧
  st.totalPulls.toNat = st.p0.toNat + st.p1.toNat + st.p2.toNat + st.p3.toNat ∧
  st.totalPulls.toNat ≤ MAX_PULLS

def BanditState.applyObserve (st : BanditState) (arm : Nat) (newW : I64) : BanditState :=
  match arm with
  | 0 => { st with w0 := newW, p0 := st.p0 + 1#64, totalPulls := st.totalPulls + 1#64 }
  | 1 => { st with w1 := newW, p1 := st.p1 + 1#64, totalPulls := st.totalPulls + 1#64 }
  | 2 => { st with w2 := newW, p2 := st.p2 + 1#64, totalPulls := st.totalPulls + 1#64 }
  | _ => { st with w3 := newW, p3 := st.p3 + 1#64, totalPulls := st.totalPulls + 1#64 }

private theorem applyObserve_toWords_slot (st : BanditState) (arm : Nat) (harm : arm < 4)
    (nw : I64) (m : Word → BitVec 8)
    (hm : ∀ j (hj : j < 9), readDword m (OUT_BASE + BitVec.ofNat 64 (8 * j)) = st.toWords[j]'(by simp [BanditState.toWords]; omega)) :
    ∀ j (hj : j < 9),
      readDword
        (writeDword (writeDword (writeDword m
          (OUT_BASE + BitVec.ofNat 64 (8 * arm)) nw)
          (OUT_BASE + BitVec.ofNat 64 (8 * (4 + arm))) (st.getPulls arm + 1#64))
          (OUT_BASE + BitVec.ofNat 64 (8 * 8)) (st.totalPulls + 1#64))
        (OUT_BASE + BitVec.ofNat 64 (8 * j)) =
      (st.applyObserve arm nw).toWords[j]'(by simp [BanditState.toWords]; omega) := by
  have hslot : ∀ (mem : Word → BitVec 8) (k1 k2 : Nat) (v : Word), k1 < 9 → k2 < 9 → k1 ≠ k2 →
      readDword (writeDword mem (OUT_BASE + BitVec.ofNat 64 (8 * k1)) v) (OUT_BASE + BitVec.ofNat 64 (8 * k2)) =
      readDword mem (OUT_BASE + BitVec.ofNat 64 (8 * k2)) := fun mem k1 k2 v h1' h2' hne =>
    readDword_writeDword_diff_slot mem OUT_BASE k1 k2 v (by have : OUT_BASE.toNat = 0x40004000 := rfl; omega) hne
  intro j hj
  by_cases hj8 : j = 8
  · subst hj8
    rw [readDword_writeDword_same]
    match arm, harm with
    | 0, _ | 1, _ | 2, _ | 3, _ => rfl
    | _ + 4, h => omega
  · rw [hslot _ 8 j _ (by decide) hj (by omega)]
    by_cases hjPull : j = 4 + arm
    · subst hjPull
      rw [readDword_writeDword_same]
      match arm, harm with
      | 0, _ | 1, _ | 2, _ | 3, _ => rfl
      | _ + 4, h => omega
    · rw [hslot _ (4 + arm) j _ (by omega) hj (by omega)]
      by_cases hjArm : j = arm
      · subst j
        rw [readDword_writeDword_same]
        match arm, harm with
        | 0, _ | 1, _ | 2, _ | 3, _ => rfl
        | _ + 4, h => omega
      · rw [hslot _ arm j _ (by omega) hj (by omega), hm j hj]
        match arm, harm with
        | 0, _ =>
          match j, hj, hj8, hjPull, hjArm with
          | 1, _, _, _, _ | 2, _, _, _, _ | 3, _, _, _, _
          | 5, _, _, _, _ | 6, _, _, _, _ | 7, _, _, _, _ => rfl
          | 0, _, _, _, h => exact absurd rfl h
          | 4, _, _, h, _ => exact absurd rfl h
          | 8, _, h, _, _ => exact absurd rfl h
          | _ + 9, h, _, _, _ => omega
        | 1, _ =>
          match j, hj, hj8, hjPull, hjArm with
          | 0, _, _, _, _ | 2, _, _, _, _ | 3, _, _, _, _
          | 4, _, _, _, _ | 6, _, _, _, _ | 7, _, _, _, _ => rfl
          | 1, _, _, _, h => exact absurd rfl h
          | 5, _, _, h, _ => exact absurd rfl h
          | 8, _, h, _, _ => exact absurd rfl h
          | _ + 9, h, _, _, _ => omega
        | 2, _ =>
          match j, hj, hj8, hjPull, hjArm with
          | 0, _, _, _, _ | 1, _, _, _, _ | 3, _, _, _, _
          | 4, _, _, _, _ | 5, _, _, _, _ | 7, _, _, _, _ => rfl
          | 2, _, _, _, h => exact absurd rfl h
          | 6, _, _, h, _ => exact absurd rfl h
          | 8, _, h, _, _ => exact absurd rfl h
          | _ + 9, h, _, _, _ => omega
        | 3, _ =>
          match j, hj, hj8, hjPull, hjArm with
          | 0, _, _, _, _ | 1, _, _, _, _ | 2, _, _, _, _
          | 4, _, _, _, _ | 5, _, _, _, _ | 6, _, _, _, _ => rfl
          | 3, _, _, _, h => exact absurd rfl h
          | 7, _, _, h, _ => exact absurd rfl h
          | 8, _, h, _, _ => exact absurd rfl h
          | _ + 9, h, _, _, _ => omega
        | _ + 4, h => omega

/-- Reference single-step bandit transition matching `online_bandit.bin`. -/
def banditExpectedStep (st : BanditState) (cmd a0 a1 : Word) : Word × Word × BanditState :=
  if MAX_PULLS ≤ st.totalPulls.toNat then
    (1#64, 0#64, st)
  else if cmd == 0#64 then
    if a0 == 0#64 then (1#64, 0#64, st) else (0#64, 0#64, st)
  else if cmd == 1#64 then
    if a0.toNat < 4 ∧ 0 ≤ I64.toSignedInt a1 ∧ I64.toSignedInt a1 ≤ 1000 then
      let oldW := I64.toSignedInt (st.getWeight a0.toNat)
      let nw := I64.ofSignedInt (banditUpdateWeight oldW (I64.toSignedInt a1))
      (0#64, nw, st.applyObserve a0.toNat nw)
    else
      (1#64, 0#64, st)
  else
    (1#64, 0#64, st)

private theorem inRange_small (z : Int) (h : -100000 ≤ z ∧ z ≤ 100000) : I64.inSignedRange z := by
  unfold I64.inSignedRange I64.MIN_INT I64.MAX_INT; omega

private theorem rvDiv64_by_10 (z : Int) (hr : I64.inSignedRange z) :
    rvDiv64 (I64.ofSignedInt z) 10#64 = I64.ofSignedInt (z.tdiv 10) := by
  unfold rvDiv64
  have h1 : ((10#64 : Word) == 0#64) = false := by decide
  have h2 : ((10#64 : Word) == 0xffffffffffffffff#64) = false := by decide
  have htoI : (I64.ofSignedInt z).toInt = z := I64.toSignedInt_ofSignedInt z hr
  simp only [h1, h2, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  rw [htoI, show (10#64 : Word).toInt = 10 by decide]
  rfl

private theorem pc_add4_b (idx d : Nat) (h : 4 * (idx + d + 1) < 2 ^ 64) :
    (CODE_BASE + BitVec.ofNat 64 (4 * (idx + d))) + 4#64 =
      CODE_BASE + BitVec.ofNat 64 (4 * (idx + (d + 1))) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

/-- Generic 2-instruction copy of slot `k` (`LD x5, 8*k(x10); SD x16, x5, 8*k`) at `idx`. -/
private theorem exec_copy_slot (s : MachineState) (idx k : Nat) (imm : BitVec 12) (ws : List Word)
    (hk : k < 9) (hws : ws.length = 9)
    (himm : BitVec.signExtend 64 imm = BitVec.ofNat 64 (8 * k))
    (hsc : s.code = loadWords CODE_BASE onlineBanditWords)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * idx))
    (hx10 : s.getReg .x10 = IN_BASE) (hx16 : s.getReg .x16 = OUT_BASE)
    (hin : ∀ j (hj : j < 9), readDword s.mem (IN_BASE + BitVec.ofNat 64 (8 * j)) = ws[j]'(by omega))
    (hout : ∀ j (hj : j < k), readDword s.mem (OUT_BASE + BitVec.ofNat 64 (8 * j)) = ws[j]'(by omega))
    (h0 : onlineBanditWords[idx]? = some (encode (.LD .x5 .x10 imm)))
    (h1 : onlineBanditWords[idx + 1]? = some (encode (.SD .x16 .x5 imm)))
    (hb : 4 * (idx + 2) < 2 ^ 64) :
    ∃ s', stepN 2 s = some s' ∧
      s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 2)) ∧
      s'.code = s.code ∧
      s'.cost = s.cost + { mem := 2 } ∧
      s'.getReg .x5 = ws[k]'(by omega) ∧
      (∀ r, r ≠ .x5 → s'.getReg r = s.getReg r) ∧
      (∀ j (hj : j < 9), readDword s'.mem (IN_BASE + BitVec.ofNat 64 (8 * j)) = ws[j]'(by omega)) ∧
      (∀ j (hj : j < k + 1), readDword s'.mem (OUT_BASE + BitVec.ofNat 64 (8 * j)) = ws[j]'(by omega)) := by
  have hldAddr : isValidAlignedAddr (s.getReg .x10 + BitVec.signExtend 64 imm) 8 = true := by
    rw [hx10, himm]; exact inBase_valid_dword k (by unfold MAX_ARRAY_LEN; omega)
  obtain ⟨s1, hs1, hp1', hc1', hm1', hco1, hr1⟩ :=
    mk_step_reg (by decide) (step_LD s .x5 .x10 imm (fetch_at_code onlineBanditWords s idx _ hsc hpc h0 (by omega)) hldAddr)
  have hp1 : s1.pc = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 1)) := by rw [hp1', hpc]; simpa using pc_add4_b idx 0 (by omega)
  have hc1 : s1.code = loadWords CODE_BASE onlineBanditWords := by rw [hc1', hsc]
  have hx5_1 : s1.getReg .x5 = ws[k]'(by omega) := by
    rw [hr1]; simp only [↓reduceIte, hx10, himm]; exact hin k hk
  have hx16_1 : s1.getReg .x16 = OUT_BASE := by simp [hr1, hx16]
  have hsdAddr : isValidAlignedAddr (s1.getReg .x16 + BitVec.signExtend 64 imm) 8 = true := by
    rw [hx16_1, himm]; exact outBase_valid_dword k (by unfold MAX_ARRAY_LEN; omega)
  obtain ⟨s2, hs2, hp2', hc2', hm2', hco2, hr2⟩ :=
    mk_step_mem (step_SD s1 .x16 .x5 imm (fetch_at_code onlineBanditWords s1 (idx + 1) _ hc1 hp1 h1 (by omega)) hsdAddr)
  have hp2 : s2.pc = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 2)) := by rw [hp2', hp1]; exact pc_add4_b idx 1 (by omega)
  have hm2Eq : s2.mem = writeDword s.mem (OUT_BASE + BitVec.ofNat 64 (8 * k)) (ws[k]'(by omega)) := by
    rw [hm2', hm1', hx16_1, himm, hx5_1]
  refine ⟨s2, by rw [stepN_cons 1 s s1 hs1, stepN_cons 0 s1 s2 hs2, stepN_zero], hp2,
    by rw [hc2', hc1'], by rw [hco2, hco1]; rfl, by rw [hr2, hx5_1],
    fun r hr => by rw [hr2, hr1, ite_eq_right hr], ?_, ?_⟩
  · intro j hj
    rw [hm2Eq, readDword_writeDword_diff_region s.mem OUT_BASE IN_BASE k j _
          (by have : OUT_BASE.toNat = 0x40004000 := rfl; omega)
          (by have : IN_BASE.toNat = 0x40000000 := rfl; omega)
          (Or.inr (by have h1' : IN_BASE.toNat = 0x40000000 := rfl; have h2' : OUT_BASE.toNat = 0x40004000 := rfl; omega))]
    exact hin j hj
  · intro j hj
    rw [hm2Eq]
    by_cases hjk : j < k
    · rw [readDword_writeDword_diff_slot s.mem OUT_BASE k j _
            (by have : OUT_BASE.toNat = 0x40004000 := rfl; omega) (by omega)]
      exact hout j hjk
    · have hjeq : j = k := by omega
      subst hjeq; exact readDword_writeDword_same s.mem _ _

/-- Generic 4-instruction return gadget (`ADDI x10, x0, st; ADDI x11, rRep, 0; ADDI x12, x0, 0; JALR`). -/
private theorem exec_ret4 (s : MachineState) (idx : Nat) (stImm : BitVec 12) (rRep : Reg) (repVal : Word)
    (hrRep : rRep ≠ .x10)
    (hsc : s.code = loadWords CODE_BASE onlineBanditWords)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * idx))
    (hx1 : s.getReg .x1 = HALT_ADDR)
    (hrep : s.getReg rRep = repVal)
    (h0 : onlineBanditWords[idx]? = some (encode (.ADDI .x10 .x0 stImm)))
    (h1 : onlineBanditWords[idx + 1]? = some (encode (.ADDI .x11 rRep 0#12)))
    (h2 : onlineBanditWords[idx + 2]? = some (encode (.ADDI .x12 .x0 0#12)))
    (h3 : onlineBanditWords[idx + 3]? = some (encode (.JALR .x0 .x1 0#12)))
    (hb : 4 * (idx + 4) < 2 ^ 64) :
    ∃ s', stepN 4 s = some s' ∧ s'.pc = HALT_ADDR ∧ s'.mem = s.mem ∧
      s'.cost = s.cost + { alu := 3, branch := 1 } ∧
      s'.getReg .x10 = BitVec.signExtend 64 stImm ∧
      s'.getReg .x11 = repVal ∧ s'.getReg .x12 = 0#64 := by
  obtain ⟨s1, hs1, hp1', hc1', hm1', hco1, hr1⟩ := mk_step_reg (by decide) (step_ADDI s .x10 .x0 stImm (fetch_at_code onlineBanditWords s idx _ hsc hpc h0 (by omega)))
  have hp1 : s1.pc = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 1)) := by rw [hp1', hpc]; simpa using pc_add4_b idx 0 (by omega)
  have hc1 : s1.code = loadWords CODE_BASE onlineBanditWords := by rw [hc1', hsc]
  obtain ⟨s2, hs2, hp2', hc2', hm2', hco2, hr2⟩ := mk_step_reg (by decide) (step_ADDI s1 .x11 rRep 0#12 (fetch_at_code onlineBanditWords s1 (idx + 1) _ hc1 hp1 h1 (by omega)))
  have hp2 : s2.pc = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 2)) := by rw [hp2', hp1]; exact pc_add4_b idx 1 (by omega)
  have hc2 : s2.code = loadWords CODE_BASE onlineBanditWords := by rw [hc2', hc1]
  obtain ⟨s3, hs3, hp3', hc3', hm3', hco3, hr3⟩ := mk_step_reg (by decide) (step_ADDI s2 .x12 .x0 0#12 (fetch_at_code onlineBanditWords s2 (idx + 2) _ hc2 hp2 h2 (by omega)))
  have hp3 : s3.pc = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 3)) := by rw [hp3', hp2]; exact pc_add4_b idx 2 (by omega)
  have hc3 : s3.code = loadWords CODE_BASE onlineBanditWords := by rw [hc3', hc2]
  have hx1_3 : s3.getReg .x1 = HALT_ADDR := by simp [hr3, hr2, hr1, hx1]
  have hs4r := step_JALR s3 .x0 .x1 0#12 (fetch_at_code onlineBanditWords s3 (idx + 3) _ hc3 hp3 h3 (by omega)) (by rw [hx1_3]; rfl)
  simp only [MachineState.setReg_x0] at hs4r
  obtain ⟨s4, hs4, hp4', _, hm4', hco4, hr4⟩ := mk_step_pc hs4r
  refine ⟨s4, by rw [stepN_cons 3 s s1 hs1, stepN_cons 2 s1 s2 hs2, stepN_cons 1 s2 s3 hs3, stepN_cons 0 s3 s4 hs4, stepN_zero],
    by rw [hp4', hx1_3]; rfl, by rw [hm4', hm3', hm2', hm1'],
    by rw [hco4, hco3, hco2, hco1, CostVec.add_assoc, CostVec.add_assoc, CostVec.add_assoc]; rfl,
    by simp [hr4, hr3, hr2, hr1],
    by rw [hr4, hr3]; simp only [reduceCtorEq, ↓reduceIte]; rw [hr2]; simp only [↓reduceIte, hr1, ite_eq_right hrRep, hrep, add_zero_imm],
    by simp [hr4, hr3]⟩

/-- Generic 2-instruction signed clamp-low (`BGE rVal, rLo, +8; ADDI rVal, rLo, 0`). -/
private theorem exec_clamp_lo (s : MachineState) (idx : Nat) (rVal rLo : Reg) (v lo : Int)
    (hr : rVal ≠ .x0 ∧ rVal ≠ rLo) (hvR : I64.inSignedRange v) (hloR : I64.inSignedRange lo)
    (hsc : s.code = loadWords CODE_BASE onlineBanditWords)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * idx))
    (hval : s.getReg rVal = I64.ofSignedInt v) (hlo : s.getReg rLo = I64.ofSignedInt lo)
    (h0 : onlineBanditWords[idx]? = some (encode (.BGE rVal rLo 8#13)))
    (h1 : onlineBanditWords[idx + 1]? = some (encode (.ADDI rVal rLo 0#12)))
    (hb : 4 * (idx + 2) < 0x10000) :
    ∃ st s', stepN st s = some s' ∧
      s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 2)) ∧
      s'.code = s.code ∧ s'.mem = s.mem ∧
      s'.cost.le (s.cost + { alu := 1, branch := 1 }) ∧
      s'.getReg rVal = I64.ofSignedInt (if v < lo then lo else v) ∧
      (∀ r, r ≠ rVal → s'.getReg r = s.getReg r) := by
  have hpc2 : s.pc + BitVec.signExtend 64 8#13 = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 2)) := by
    rw [hpc, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    have h8 : (BitVec.signExtend 64 8#13).toNat = 8 := rfl
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, h8,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have halign : isAlignedPC (s.pc + BitVec.signExtend 64 8#13) = true := by
    rw [hpc2, isAlignedPC_eq_true]
    have hcb : CODE_BASE.toNat = 0x80000000 := rfl
    have hof : (BitVec.ofNat 64 (4 * (idx + 2))).toNat = 4 * (idx + 2) := bv64_toNat_ofNat_lt _ (by omega)
    rw [BitVec.toNat_add, hof]
    omega
  have hbr := step_BGE s rVal rLo 8#13 (fetch_at_code onlineBanditWords s idx _ hsc hpc h0 (by omega)) (by decide) (fun _ => halign)
  have hslt : BitVec.slt (s.getReg rVal) (s.getReg rLo) = decide (v < lo) := by
    rw [hval, hlo]
    have hvI : (I64.ofSignedInt v).toInt = v := I64.toSignedInt_ofSignedInt v hvR
    have hloI : (I64.ofSignedInt lo).toInt = lo := I64.toSignedInt_ofSignedInt lo hloR
    by_cases h : v < lo
    · rw [decide_eq_true h, BitVec.slt_iff_toInt_lt, hvI, hloI]; exact h
    · rw [decide_eq_false h]
      cases hlt : BitVec.slt (I64.ofSignedInt v) (I64.ofSignedInt lo) with
      | false => rfl
      | true => rw [BitVec.slt_iff_toInt_lt, hvI, hloI] at hlt; exact absurd hlt h
  by_cases hlt : v < lo
  · rw [hslt, decide_eq_true hlt] at hbr; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbr
    obtain ⟨s1, hs1, hp1', hc1', hm1', hco1, hr1⟩ := mk_step_pc hbr
    have hp1 : s1.pc = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 1)) := by rw [hp1', hpc]; simpa using pc_add4_b idx 0 (by omega)
    have hc1 : s1.code = loadWords CODE_BASE onlineBanditWords := by rw [hc1', hsc]
    obtain ⟨s2, hs2, hp2', hc2', hm2', hco2, hr2⟩ := mk_step_reg hr.1 (step_ADDI s1 rVal rLo 0#12 (fetch_at_code onlineBanditWords s1 (idx + 1) _ hc1 hp1 h1 (by omega)))
    refine ⟨2, s2, by rw [stepN_cons 1 s s1 hs1, stepN_cons 0 s1 s2 hs2, stepN_zero],
      by rw [hp2', hp1]; exact pc_add4_b idx 1 (by omega), by rw [hc2', hc1'], by rw [hm2', hm1'],
      by rw [hco2, hco1]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
      by simp only [hlt, ↓reduceIte, hr2, hr1, hlo, add_zero_imm],
      fun r hne => by simp only [hr2, hne, ↓reduceIte, hr1]⟩
  · rw [hslt, decide_eq_false hlt] at hbr; simp only [Bool.not_false, ↓reduceIte] at hbr
    obtain ⟨s1, hs1, hp1', hc1', hm1', hco1, hr1⟩ := mk_step_pc hbr
    refine ⟨1, s1, by rw [stepN_cons 0 s s1 hs1, stepN_zero], by rw [hp1', hpc2], hc1', hm1',
      by rw [hco1]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
      by simp only [hlt, ↓reduceIte, hr1, hval], fun r _ => hr1 r⟩

/-- Generic 2-instruction signed clamp-high (`BGE rHi, rVal, +8; ADDI rVal, rHi, 0`). -/
private theorem exec_clamp_hi (s : MachineState) (idx : Nat) (rVal rHi : Reg) (v hi : Int)
    (hr : rVal ≠ .x0 ∧ rVal ≠ rHi) (hvR : I64.inSignedRange v) (hhiR : I64.inSignedRange hi)
    (hsc : s.code = loadWords CODE_BASE onlineBanditWords)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * idx))
    (hval : s.getReg rVal = I64.ofSignedInt v) (hhi : s.getReg rHi = I64.ofSignedInt hi)
    (h0 : onlineBanditWords[idx]? = some (encode (.BGE rHi rVal 8#13)))
    (h1 : onlineBanditWords[idx + 1]? = some (encode (.ADDI rVal rHi 0#12)))
    (hb : 4 * (idx + 2) < 0x10000) :
    ∃ st s', stepN st s = some s' ∧
      s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 2)) ∧
      s'.code = s.code ∧ s'.mem = s.mem ∧
      s'.cost.le (s.cost + { alu := 1, branch := 1 }) ∧
      s'.getReg rVal = I64.ofSignedInt (if hi < v then hi else v) ∧
      (∀ r, r ≠ rVal → s'.getReg r = s.getReg r) := by
  have hpc2 : s.pc + BitVec.signExtend 64 8#13 = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 2)) := by
    rw [hpc, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    have h8 : (BitVec.signExtend 64 8#13).toNat = 8 := rfl
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, h8,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have halign : isAlignedPC (s.pc + BitVec.signExtend 64 8#13) = true := by
    rw [hpc2, isAlignedPC_eq_true]
    have hcb : CODE_BASE.toNat = 0x80000000 := rfl
    have hof : (BitVec.ofNat 64 (4 * (idx + 2))).toNat = 4 * (idx + 2) := bv64_toNat_ofNat_lt _ (by omega)
    rw [BitVec.toNat_add, hof]
    omega
  have hbr := step_BGE s rHi rVal 8#13 (fetch_at_code onlineBanditWords s idx _ hsc hpc h0 (by omega)) (by decide) (fun _ => halign)
  have hslt : BitVec.slt (s.getReg rHi) (s.getReg rVal) = decide (hi < v) := by
    rw [hhi, hval]
    have hvI : (I64.ofSignedInt v).toInt = v := I64.toSignedInt_ofSignedInt v hvR
    have hhiI : (I64.ofSignedInt hi).toInt = hi := I64.toSignedInt_ofSignedInt hi hhiR
    by_cases h : hi < v
    · rw [decide_eq_true h, BitVec.slt_iff_toInt_lt, hhiI, hvI]; exact h
    · rw [decide_eq_false h]
      cases hlt : BitVec.slt (I64.ofSignedInt hi) (I64.ofSignedInt v) with
      | false => rfl
      | true => rw [BitVec.slt_iff_toInt_lt, hhiI, hvI] at hlt; exact absurd hlt h
  by_cases hgt : hi < v
  · rw [hslt, decide_eq_true hgt] at hbr; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbr
    obtain ⟨s1, hs1, hp1', hc1', hm1', hco1, hr1⟩ := mk_step_pc hbr
    have hp1 : s1.pc = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 1)) := by rw [hp1', hpc]; simpa using pc_add4_b idx 0 (by omega)
    have hc1 : s1.code = loadWords CODE_BASE onlineBanditWords := by rw [hc1', hsc]
    obtain ⟨s2, hs2, hp2', hc2', hm2', hco2, hr2⟩ := mk_step_reg hr.1 (step_ADDI s1 rVal rHi 0#12 (fetch_at_code onlineBanditWords s1 (idx + 1) _ hc1 hp1 h1 (by omega)))
    refine ⟨2, s2, by rw [stepN_cons 1 s s1 hs1, stepN_cons 0 s1 s2 hs2, stepN_zero],
      by rw [hp2', hp1]; exact pc_add4_b idx 1 (by omega), by rw [hc2', hc1'], by rw [hm2', hm1'],
      by rw [hco2, hco1]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
      by simp only [hgt, ↓reduceIte, hr2, hr1, hhi, add_zero_imm],
      fun r hne => by simp only [hr2, hne, ↓reduceIte, hr1]⟩
  · rw [hslt, decide_eq_false hgt] at hbr; simp only [Bool.not_false, ↓reduceIte] at hbr
    obtain ⟨s1, hs1, hp1', hc1', hm1', hco1, hr1⟩ := mk_step_pc hbr
    refine ⟨1, s1, by rw [stepN_cons 0 s s1 hs1, stepN_zero], by rw [hp1', hpc2], hc1', hm1',
      by rw [hco1]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
      by simp only [hgt, ↓reduceIte, hr1, hval], fun r _ => hr1 r⟩

/-- Pure algebraic invariant preservation of `banditExpectedStep` + step-cap `|w' - w| ≤ 100`. -/
theorem banditExpectedStep_preserves_inv (st : BanditState) (cmd a0 a1 : Word) (hinv : BanditInv st) :
    let (_, _, st') := banditExpectedStep st cmd a0 a1
    BanditInv st' ∧
    (∀ a : Nat, a < 4 →
      (I64.toSignedInt (st'.getWeight a) - I64.toSignedInt (st.getWeight a)).natAbs ≤ 100) := by
  obtain ⟨hw0, hw1, hw2, hw3, hsum, hmax⟩ := hinv
  unfold banditExpectedStep
  by_cases hfull : MAX_PULLS ≤ st.totalPulls.toNat
  · simp only [hfull, ↓reduceIte]; exact ⟨⟨hw0, hw1, hw2, hw3, hsum, hmax⟩, fun a _ => by simp⟩
  · simp only [hfull, ↓reduceIte]
    by_cases hc0 : (cmd == 0#64) = true
    · simp only [hc0, ↓reduceIte]
      by_cases ha0 : (a0 == 0#64) = true <;> simp only [ha0, ↓reduceIte]
      · exact ⟨⟨hw0, hw1, hw2, hw3, hsum, hmax⟩, fun a _ => by simp⟩
      · exact ⟨⟨hw0, hw1, hw2, hw3, hsum, hmax⟩, fun a _ => by simp⟩
    · simp only [hc0, Bool.false_eq_true, ↓reduceIte]
      by_cases hc1 : (cmd == 1#64) = true
      · simp only [hc1, ↓reduceIte]
        by_cases hguard : a0.toNat < 4 ∧ 0 ≤ I64.toSignedInt a1 ∧ I64.toSignedInt a1 ≤ 1000
        · simp only [hguard, and_self, ↓reduceIte]
          let oldW := I64.toSignedInt (st.getWeight a0.toNat)
          let nwInt := banditUpdateWeight oldW (I64.toSignedInt a1)
          have hnwB := banditUpdateWeight_bounds oldW (I64.toSignedInt a1)
          have hnwR : I64.inSignedRange nwInt := inRange_small nwInt (by unfold MIN_WEIGHT MAX_WEIGHT at hnwB; omega)
          have hnwTo : I64.toSignedInt (I64.ofSignedInt nwInt) = nwInt := I64.toSignedInt_ofSignedInt nwInt hnwR
          have holdB : MIN_WEIGHT ≤ oldW ∧ oldW ≤ MAX_WEIGHT := by
            dsimp only [oldW, BanditState.getWeight]
            match a0.toNat, hguard.1 with
            | 0, _ => exact hw0 | 1, _ => exact hw1 | 2, _ => exact hw2 | 3, _ => exact hw3
            | n + 4, hlt => omega
          have hstepCap : (nwInt - oldW).natAbs ≤ 100 := banditUpdateWeight_step_bounded oldW (I64.toSignedInt a1) holdB
          have htpLt : st.totalPulls.toNat < MAX_PULLS := by omega
          have htpInc : (st.totalPulls + 1#64).toNat = st.totalPulls.toNat + 1 := by
            have h1 : (1#64 : Word).toNat = 1 := rfl
            rw [BitVec.toNat_add, h1]; unfold MAX_PULLS at htpLt; omega
          have hpInc : ∀ p : Word, p.toNat ≤ st.totalPulls.toNat → (p + 1#64).toNat = p.toNat + 1 := by
            intro p hp; have h1 : (1#64 : Word).toNat = 1 := rfl
            rw [BitVec.toNat_add, h1]; unfold MAX_PULLS at htpLt; omega
          have harmLt := hguard.1
          change BanditInv (st.applyObserve a0.toNat (I64.ofSignedInt nwInt)) ∧
            ∀ a : Nat, a < 4 →
              (I64.toSignedInt ((st.applyObserve a0.toNat (I64.ofSignedInt nwInt)).getWeight a) - I64.toSignedInt (st.getWeight a)).natAbs ≤ 100
          dsimp only [oldW] at hstepCap
          generalize harm : a0.toNat = arm at harmLt hstepCap ⊢
          match arm, harmLt with
          | 0, _ =>
            simp only [BanditState.applyObserve, BanditState.getWeight, BanditInv] at hstepCap ⊢
            refine ⟨⟨by rw [hnwTo]; exact hnwB, hw1, hw2, hw3, ?_, by rw [htpInc]; omega⟩, ?_⟩
            · rw [htpInc, hpInc st.p0 (by omega)]; omega
            · intro a ha; match a with
              | 0 => simp only [hnwTo]; exact hstepCap
              | 1 => simp
              | 2 => simp
              | 3 => simp
              | k + 4 => omega
          | 1, _ =>
            simp only [BanditState.applyObserve, BanditState.getWeight, BanditInv] at hstepCap ⊢
            refine ⟨⟨hw0, by rw [hnwTo]; exact hnwB, hw2, hw3, ?_, by rw [htpInc]; omega⟩, ?_⟩
            · rw [htpInc, hpInc st.p1 (by omega)]; omega
            · intro a ha; match a with
              | 0 => simp
              | 1 => simp only [hnwTo]; exact hstepCap
              | 2 => simp
              | 3 => simp
              | k + 4 => omega
          | 2, _ =>
            simp only [BanditState.applyObserve, BanditState.getWeight, BanditInv] at hstepCap ⊢
            refine ⟨⟨hw0, hw1, by rw [hnwTo]; exact hnwB, hw3, ?_, by rw [htpInc]; omega⟩, ?_⟩
            · rw [htpInc, hpInc st.p2 (by omega)]; omega
            · intro a ha; match a with
              | 0 => simp
              | 1 => simp
              | 2 => simp only [hnwTo]; exact hstepCap
              | 3 => simp
              | k + 4 => omega
          | 3, _ =>
            simp only [BanditState.applyObserve, BanditState.getWeight, BanditInv] at hstepCap ⊢
            refine ⟨⟨hw0, hw1, hw2, by rw [hnwTo]; exact hnwB, ?_, by rw [htpInc]; omega⟩, ?_⟩
            · rw [htpInc, hpInc st.p3 (by omega)]; omega
            · intro a ha; match a with
              | 0 => simp
              | 1 => simp
              | 2 => simp
              | 3 => simp only [hnwTo]; exact hstepCap
              | k + 4 => omega
          | n + 4, hlt => omega
        · simp only [hguard, ↓reduceIte]
          exact ⟨⟨hw0, hw1, hw2, hw3, hsum, hmax⟩, fun a _ => by simp⟩
      · simp only [hc1, Bool.false_eq_true, ↓reduceIte]
        exact ⟨⟨hw0, hw1, hw2, hw3, hsum, hmax⟩, fun a _ => by simp⟩

private theorem readOutWords_9_of_pointwise (m : Word → BitVec 8) (ws : List Word) (hlen : ws.length = 9)
    (h : ∀ j (hj : j < 9), readDword m (OUT_BASE + BitVec.ofNat 64 (8 * j)) = ws[j]'(by omega)) :
    readOutWords m 9 = ws := by
  apply List.ext_getElem
  · rw [readOutWords_length, hlen]
  · intro j hj1 hj2
    have hj9 : j < 9 := by rw [readOutWords_length] at hj1; exact hj1
    rw [readOutWords_getElem m 9 j hj9]
    exact h j hj9

/-- End-to-end 6-kernel-verified RV64IM theorem for `online_bandit.bin`:
    for EVERY valid 9-word `BanditState` (`BanditInv st`) and EVERY `(cmd, a0, a1)`,
    `ExtendedBinWords.onlineBanditWords` halts at `HALT_ADDR` in `≤ 256` steps, outputs exact
    `banditExpectedStep` `(status, reply, postState)` with zero effects, preserves ALL THREE
    `online_bandit` invariants, and bounds every arm's weight change by `|w' - w| ≤ 100`! -/
theorem onlineBandit_rv64_step_preserves_inv (st : BanditState) (cmd a0 a1 : Word)
    (hinv : BanditInv st) :
    let (expSt, expRep, st') := banditExpectedStep st cmd a0 a1
    ∃ steps s',
      stepN steps (initMachineState onlineBanditWords st.toWords cmd a0 a1 0#64) = some s' ∧
      s'.pc = HALT_ADDR ∧
      s'.cost.total ≤ 256 ∧
      s'.getReg .x10 = expSt ∧
      s'.getReg .x11 = expRep ∧
      s'.getReg .x12 = 0#64 ∧
      readOutWords s'.mem 9 = st'.toWords ∧
      BanditInv st' ∧
      (∀ a : Nat, a < 4 →
        (I64.toSignedInt (st'.getWeight a) - I64.toSignedInt (st.getWeight a)).natAbs ≤ 100) := by
  have hinvPres := banditExpectedStep_preserves_inv st cmd a0 a1 hinv
  let s0 := initMachineState onlineBanditWords st.toWords cmd a0 a1 0#64
  have hwsLen : st.toWords.length = 9 := rfl
  have hin0 : ∀ j (hj : j < 9), readDword s0.mem (IN_BASE + BitVec.ofNat 64 (8 * j)) = st.toWords[j]'(by omega) := fun j hj =>
    readDword_initPureMem st.toWords j (by omega) (by unfold MAX_ARRAY_LEN; omega)
  -- Copy all 9 state words (idx 0..17 -> idx 18, PC = CODE_BASE + 72)
  obtain ⟨c1, hrc1, hpc1, hcc1, hcoc1, _, hrc1_r, hin1, hout1⟩ :=
    exec_copy_slot s0 0 0 0#12 st.toWords (by decide) hwsLen (by decide) rfl (by simp [s0]) rfl rfl hin0 (fun _ h => by omega) (by decide) (by decide) (by decide)
  obtain ⟨c2, hrc2, hpc2, hcc2, hcoc2, _, hrc2_r, hin2, hout2⟩ :=
    exec_copy_slot c1 2 1 8#12 st.toWords (by decide) hwsLen (by decide) (by rw [hcc1]; rfl) hpc1 (by rw [hrc1_r .x10 (by decide)]; rfl) (by rw [hrc1_r .x16 (by decide)]; rfl) hin1 hout1 (by decide) (by decide) (by decide)
  obtain ⟨c3, hrc3, hpc3, hcc3, hcoc3, _, hrc3_r, hin3, hout3⟩ :=
    exec_copy_slot c2 4 2 16#12 st.toWords (by decide) hwsLen (by decide) (by rw [hcc2, hcc1]; rfl) hpc2 (by rw [hrc2_r .x10 (by decide), hrc1_r .x10 (by decide)]; rfl) (by rw [hrc2_r .x16 (by decide), hrc1_r .x16 (by decide)]; rfl) hin2 hout2 (by decide) (by decide) (by decide)
  obtain ⟨c4, hrc4, hpc4, hcc4, hcoc4, _, hrc4_r, hin4, hout4⟩ :=
    exec_copy_slot c3 6 3 24#12 st.toWords (by decide) hwsLen (by decide) (by rw [hcc3, hcc2, hcc1]; rfl) hpc3 (by rw [hrc3_r .x10 (by decide), hrc2_r .x10 (by decide), hrc1_r .x10 (by decide)]; rfl) (by rw [hrc3_r .x16 (by decide), hrc2_r .x16 (by decide), hrc1_r .x16 (by decide)]; rfl) hin3 hout3 (by decide) (by decide) (by decide)
  obtain ⟨c5, hrc5, hpc5, hcc5, hcoc5, _, hrc5_r, hin5, hout5⟩ :=
    exec_copy_slot c4 8 4 32#12 st.toWords (by decide) hwsLen (by decide) (by rw [hcc4, hcc3, hcc2, hcc1]; rfl) hpc4 (by rw [hrc4_r .x10 (by decide), hrc3_r .x10 (by decide), hrc2_r .x10 (by decide), hrc1_r .x10 (by decide)]; rfl) (by rw [hrc4_r .x16 (by decide), hrc3_r .x16 (by decide), hrc2_r .x16 (by decide), hrc1_r .x16 (by decide)]; rfl) hin4 hout4 (by decide) (by decide) (by decide)
  obtain ⟨c6, hrc6, hpc6, hcc6, hcoc6, _, hrc6_r, hin6, hout6⟩ :=
    exec_copy_slot c5 10 5 40#12 st.toWords (by decide) hwsLen (by decide) (by rw [hcc5, hcc4, hcc3, hcc2, hcc1]; rfl) hpc5 (by rw [hrc5_r .x10 (by decide), hrc4_r .x10 (by decide), hrc3_r .x10 (by decide), hrc2_r .x10 (by decide), hrc1_r .x10 (by decide)]; rfl) (by rw [hrc5_r .x16 (by decide), hrc4_r .x16 (by decide), hrc3_r .x16 (by decide), hrc2_r .x16 (by decide), hrc1_r .x16 (by decide)]; rfl) hin5 hout5 (by decide) (by decide) (by decide)
  obtain ⟨c7, hrc7, hpc7, hcc7, hcoc7, _, hrc7_r, hin7, hout7⟩ :=
    exec_copy_slot c6 12 6 48#12 st.toWords (by decide) hwsLen (by decide) (by rw [hcc6, hcc5, hcc4, hcc3, hcc2, hcc1]; rfl) hpc6 (by rw [hrc6_r .x10 (by decide), hrc5_r .x10 (by decide), hrc4_r .x10 (by decide), hrc3_r .x10 (by decide), hrc2_r .x10 (by decide), hrc1_r .x10 (by decide)]; rfl) (by rw [hrc6_r .x16 (by decide), hrc5_r .x16 (by decide), hrc4_r .x16 (by decide), hrc3_r .x16 (by decide), hrc2_r .x16 (by decide), hrc1_r .x16 (by decide)]; rfl) hin6 hout6 (by decide) (by decide) (by decide)
  obtain ⟨c8, hrc8, hpc8, hcc8, hcoc8, _, hrc8_r, hin8, hout8⟩ :=
    exec_copy_slot c7 14 7 56#12 st.toWords (by decide) hwsLen (by decide) (by rw [hcc7, hcc6, hcc5, hcc4, hcc3, hcc2, hcc1]; rfl) hpc7 (by rw [hrc7_r .x10 (by decide), hrc6_r .x10 (by decide), hrc5_r .x10 (by decide), hrc4_r .x10 (by decide), hrc3_r .x10 (by decide), hrc2_r .x10 (by decide), hrc1_r .x10 (by decide)]; rfl) (by rw [hrc7_r .x16 (by decide), hrc6_r .x16 (by decide), hrc5_r .x16 (by decide), hrc4_r .x16 (by decide), hrc3_r .x16 (by decide), hrc2_r .x16 (by decide), hrc1_r .x16 (by decide)]; rfl) hin7 hout7 (by decide) (by decide) (by decide)
  obtain ⟨c9, hrc9, hpc9, hcc9, hcoc9, hx5_c9, hrc9_r, hin9, hout9⟩ :=
    exec_copy_slot c8 16 8 64#12 st.toWords (by decide) hwsLen (by decide) (by rw [hcc8, hcc7, hcc6, hcc5, hcc4, hcc3, hcc2, hcc1]; rfl) hpc8 (by rw [hrc8_r .x10 (by decide), hrc7_r .x10 (by decide), hrc6_r .x10 (by decide), hrc5_r .x10 (by decide), hrc4_r .x10 (by decide), hrc3_r .x10 (by decide), hrc2_r .x10 (by decide), hrc1_r .x10 (by decide)]; rfl) (by rw [hrc8_r .x16 (by decide), hrc7_r .x16 (by decide), hrc6_r .x16 (by decide), hrc5_r .x16 (by decide), hrc4_r .x16 (by decide), hrc3_r .x16 (by decide), hrc2_r .x16 (by decide), hrc1_r .x16 (by decide)]; rfl) hin8 hout8 (by decide) (by decide) (by decide)
  have hrunCopy : stepN 18 s0 = some c9 :=
    stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans hrc1 hrc2) hrc3) hrc4) hrc5) hrc6) hrc7) hrc8) hrc9
  have hcc9Eq : c9.code = loadWords CODE_BASE onlineBanditWords := by rw [hcc9, hcc8, hcc7, hcc6, hcc5, hcc4, hcc3, hcc2, hcc1]; rfl
  have hcoC9 : c9.cost = { mem := 18 } := by
    rw [hcoc9, hcoc8, hcoc7, hcoc6, hcoc5, hcoc4, hcoc3, hcoc2, hcoc1]; rfl
  have hregC9 : ∀ r, r ≠ .x5 → c9.getReg r = s0.getReg r := fun r hr => by
    rw [hrc9_r r hr, hrc8_r r hr, hrc7_r r hr, hrc6_r r hr, hrc5_r r hr, hrc4_r r hr, hrc3_r r hr, hrc2_r r hr, hrc1_r r hr]
  have houtC9 : readOutWords c9.mem 9 = st.toWords := readOutWords_9_of_pointwise c9.mem st.toWords hwsLen hout9
  -- idx 18..20: load max_pulls = 1000000000 and check total_pulls < max_pulls
  obtain ⟨g1, hg1, hpg1', hcg1', hmg1', hcog1, hrg1⟩ := mk_step_reg (by decide)
    (step_LUI c9 .x6 (BitVec.ofNat 20 0x3B9AD) (fetch_at_code onlineBanditWords c9 18 _ hcc9Eq hpc9 (by decide) (by decide)))
  have hpg1 : g1.pc = CODE_BASE + 76#64 := by rw [hpg1', hpc9]; rfl
  have hcg1 : g1.code = loadWords CODE_BASE onlineBanditWords := by rw [hcg1', hcc9Eq]
  obtain ⟨g2, hg2, hpg2', hcg2', hmg2', hcog2, hrg2⟩ := mk_step_reg (by decide)
    (step_ADDI g1 .x6 .x6 (BitVec.ofNat 12 (4096 - 1536)) (fetch_at_code onlineBanditWords g1 19 _ hcg1 hpg1 (by decide) (by decide)))
  have hpg2 : g2.pc = CODE_BASE + 80#64 := by rw [hpg2', hpg1]; rfl
  have hcg2 : g2.code = loadWords CODE_BASE onlineBanditWords := by rw [hcg2', hcg1]
  have hx6_g2 : g2.getReg .x6 = BitVec.ofNat 64 MAX_PULLS := by rw [hrg2]; simp only [↓reduceIte, hrg1]; decide
  have hx5_g2 : g2.getReg .x5 = st.totalPulls := by rw [hrg2]; simp only [reduceCtorEq, ↓reduceIte, hrg1, hx5_c9]; rfl
  obtain ⟨g3, hg3, hpg3', hcg3', hmg3', hcog3, hrg3⟩ := mk_step_pc
    (step_BGEU g2 .x5 .x6 180#13 (fetch_at_code onlineBanditWords g2 20 _ hcg2 hpg2 (by decide) (by decide)) (by decide) (fun _ => by rw [hpg2]; rfl))
  have hrunG3 : stepN 21 s0 = some g3 :=
    stepN_trans hrunCopy (by rw [stepN_cons 2 c9 g1 hg1, stepN_cons 1 g1 g2 hg2, stepN_cons 0 g2 g3 hg3, stepN_zero])
  have hcoG3 : g3.cost = { alu := 2, mem := 18, branch := 1 } := by rw [hcog3, hcog2, hcog1, hcoC9]; rfl
  have hmg3 : g3.mem = c9.mem := by rw [hmg3', hmg2', hmg1']
  -- Common reject finisher at idx 65
  have hrej : ∀ (s : MachineState),
      s.code = loadWords CODE_BASE onlineBanditWords →
      s.pc = CODE_BASE + BitVec.ofNat 64 (4 * 65) →
      s.mem = c9.mem → s.getReg .x1 = HALT_ADDR →
      ∃ sf, stepN 4 s = some sf ∧ sf.pc = HALT_ADDR ∧ sf.cost = s.cost + { alu := 3, branch := 1 } ∧
        sf.getReg .x10 = 1#64 ∧ sf.getReg .x11 = 0#64 ∧ sf.getReg .x12 = 0#64 ∧
        readOutWords sf.mem 9 = st.toWords := by
    intro s hsc hpc hsm hx1
    obtain ⟨sf, hr, hp, hm, hco, h10, h11, h12⟩ := exec_ret4 s 65 1#12 .x0 0#64 (by decide) hsc hpc hx1 rfl
      (by decide) (by decide) (by decide) (by decide) (by decide)
    exact ⟨sf, hr, hp, hco, h10, h11, h12, by rw [hm, hsm, houtC9]⟩
  have hultPulls : BitVec.ult (g2.getReg .x5) (g2.getReg .x6) = decide (st.totalPulls.toNat < MAX_PULLS) := by
    rw [hx5_g2, hx6_g2]; unfold BitVec.ult MAX_PULLS; rfl
  by_cases hfull : MAX_PULLS ≤ st.totalPulls.toNat
  · have hnotlt : ¬ (st.totalPulls.toNat < MAX_PULLS) := by omega
    have hpg3 : g3.pc = CODE_BASE + BitVec.ofNat 64 (4 * 65) := by
      rw [hpg3', hultPulls, decide_eq_false hnotlt]; simp [hpg2]; rfl
    obtain ⟨sf, hrR, hpR, hcoR, h10, h11, h12, hout⟩ :=
      hrej g3 (by rw [hcg3', hcg2]) hpg3 hmg3 (by simp [hrg3, hrg2, hrg1, hregC9 .x1 (by decide), s0])
    dsimp only [banditExpectedStep] at hinvPres ⊢
    simp only [hfull, ↓reduceIte] at hinvPres ⊢
    exact ⟨25, sf, stepN_trans hrunG3 hrR, hpR, by rw [hcoR, hcoG3]; decide, h10, h11, h12, hout, hinvPres.1, hinvPres.2⟩
  · have hltPulls : st.totalPulls.toNat < MAX_PULLS := by omega
    have hpg3 : g3.pc = CODE_BASE + 84#64 := by
      rw [hpg3', hultPulls, decide_eq_true hltPulls]; simp [hpg2]; rfl
    have hcg3 : g3.code = loadWords CODE_BASE onlineBanditWords := by rw [hcg3', hcg2]
    have hx12_g3 : g3.getReg .x12 = cmd := by simp [hrg3, hrg2, hrg1, hregC9 .x12 (by decide), s0]
    obtain ⟨g4, hg4, hpg4', hcg4', hmg4', hcog4, hrg4⟩ := mk_step_pc
      (step_BEQ g3 .x12 .x0 156#13 (fetch_at_code onlineBanditWords g3 21 _ hcg3 hpg3 (by decide) (by decide)) (by decide) (fun _ => by rw [hpg3]; rfl))
    have hrunG4 : stepN 22 s0 = some g4 := stepN_trans hrunG3 (by rw [stepN_cons 0 g3 g4 hg4, stepN_zero])
    have hcoG4 : g4.cost = { alu := 2, mem := 18, branch := 2 } := by rw [hcog4, hcoG3]; rfl
    cases hcmd0 : (cmd == 0#64) with
    | true =>
      have hpg4 : g4.pc = CODE_BASE + 240#64 := by rw [hpg4', hx12_g3]; simp [hcmd0, hpg3]; rfl
      have hcg4 : g4.code = loadWords CODE_BASE onlineBanditWords := by rw [hcg4', hcg3]
      have hx13_g4 : g4.getReg .x13 = a0 := by simp [hrg4, hrg3, hrg2, hrg1, hregC9 .x13 (by decide), s0]
      obtain ⟨g5, hg5, hpg5', hcg5', hmg5', hcog5, hrg5⟩ := mk_step_pc
        (step_BEQ g4 .x13 .x0 20#13 (fetch_at_code onlineBanditWords g4 60 _ hcg4 hpg4 (by decide) (by decide)) (by decide) (fun _ => by rw [hpg4]; rfl))
      have hrunG5 := stepN_trans hrunG4 (by rw [stepN_cons 0 g4 g5 hg5, stepN_zero])
      cases ha0 : (a0 == 0#64) with
      | true =>
        have hpg5 : g5.pc = CODE_BASE + BitVec.ofNat 64 (4 * 65) := by rw [hpg5', hx13_g4]; simp [ha0, hpg4]; rfl
        obtain ⟨sf, hrR, hpR, hcoR, h10, h11, h12, hout⟩ :=
          hrej g5 (by rw [hcg5', hcg4]) hpg5 (by rw [hmg5', hmg4', hmg3])
            (by simp [hrg5, hrg4, hrg3, hrg2, hrg1, hregC9 .x1 (by decide), s0])
        dsimp only [banditExpectedStep] at hinvPres ⊢
        simp only [hfull, hcmd0, ha0, ↓reduceIte] at hinvPres ⊢
        exact ⟨27, sf, stepN_trans hrunG5 hrR, hpR, by rw [hcoR, hcog5, hcoG4]; decide, h10, h11, h12, hout, hinvPres.1, hinvPres.2⟩
      | false =>
        have hpg5 : g5.pc = CODE_BASE + BitVec.ofNat 64 (4 * 61) := by rw [hpg5', hx13_g4]; simp [ha0, hpg4]; rfl
        obtain ⟨sf, hrR, hpR, hmR, hcoR, h10, h11, h12⟩ := exec_ret4 g5 61 0#12 .x0 0#64 (by decide)
          (by rw [hcg5', hcg4]) hpg5 (by simp [hrg5, hrg4, hrg3, hrg2, hrg1, hregC9 .x1 (by decide), s0]) rfl
          (by decide) (by decide) (by decide) (by decide) (by decide)
        dsimp only [banditExpectedStep] at hinvPres ⊢
        simp only [hfull, hcmd0, ha0, Bool.false_eq_true, ↓reduceIte] at hinvPres ⊢
        exact ⟨27, sf, stepN_trans hrunG5 hrR, hpR, by rw [hcoR, hcog5, hcoG4]; decide, h10, h11, h12,
          by rw [hmR, hmg5', hmg4', hmg3, houtC9], hinvPres.1, hinvPres.2⟩
    | false =>
      have hpg4 : g4.pc = CODE_BASE + 88#64 := by rw [hpg4', hx12_g3]; simp [hcmd0, hpg3]; rfl
      have hcg4 : g4.code = loadWords CODE_BASE onlineBanditWords := by rw [hcg4', hcg3]
      obtain ⟨g5, hg5, hpg5', hcg5', hmg5', hcog5, hrg5⟩ := mk_step_reg (by decide) (step_ADDI g4 .x7 .x0 1#12 (fetch_at_code onlineBanditWords g4 22 _ hcg4 hpg4 (by decide) (by decide)))
      have hpg5 : g5.pc = CODE_BASE + 92#64 := by rw [hpg5', hpg4]; rfl
      have hcg5 : g5.code = loadWords CODE_BASE onlineBanditWords := by rw [hcg5', hcg4]
      obtain ⟨g6, hg6, hpg6', hcg6', hmg6', hcog6, hrg6⟩ := mk_step_pc
        (step_BNE g5 .x12 .x7 168#13 (fetch_at_code onlineBanditWords g5 23 _ hcg5 hpg5 (by decide) (by decide)) (by decide) (fun _ => by rw [hpg5]; rfl))
      have hrunG6 := stepN_trans hrunG4 (by rw [stepN_cons 1 g4 g5 hg5, stepN_cons 0 g5 g6 hg6, stepN_zero])
      have hcoG6 : g6.cost = { alu := 3, mem := 18, branch := 3 } := by rw [hcog6, hcog5, hcoG4]; rfl
      have hx12_g5 : g5.getReg .x12 = cmd := by simp [hrg5, hrg4, hx12_g3]
      have hx7_g5 : g5.getReg .x7 = 1#64 := by simp [hrg5]
      cases hcmd1 : (cmd == 1#64) with
      | false =>
        have hne1 : (cmd != 1#64) = true := by simp [bne, hcmd1]
        have hpg6 : g6.pc = CODE_BASE + BitVec.ofNat 64 (4 * 65) := by rw [hpg6', hx12_g5, hx7_g5, hne1]; simp [hpg5]; rfl
        obtain ⟨sf, hrR, hpR, hcoR, h10, h11, h12, hout⟩ :=
          hrej g6 (by rw [hcg6', hcg5]) hpg6 (by rw [hmg6', hmg5', hmg4', hmg3])
            (by simp [hrg6, hrg5, hrg4, hrg3, hrg2, hrg1, hregC9 .x1 (by decide), s0])
        dsimp only [banditExpectedStep] at hinvPres ⊢
        simp only [hfull, hcmd0, hcmd1, Bool.false_eq_true, ↓reduceIte] at hinvPres ⊢
        exact ⟨28, sf, stepN_trans hrunG6 hrR, hpR, by rw [hcoR, hcoG6]; decide, h10, h11, h12, hout, hinvPres.1, hinvPres.2⟩
      | true =>
        have hne1 : (cmd != 1#64) = false := by simp [bne, hcmd1]
        have hpg6 : g6.pc = CODE_BASE + 96#64 := by rw [hpg6', hx12_g5, hx7_g5, hne1]; simp [hpg5]; rfl
        have hcg6 : g6.code = loadWords CODE_BASE onlineBanditWords := by rw [hcg6', hcg5]
        -- idx 24..28: check arm < 4, 0 <= reward <= 1000
        obtain ⟨g7, hg7, hpg7', hcg7', hmg7', hcog7, hrg7⟩ := mk_step_reg (by decide) (step_ADDI g6 .x7 .x0 4#12 (fetch_at_code onlineBanditWords g6 24 _ hcg6 hpg6 (by decide) (by decide)))
        have hpg7 : g7.pc = CODE_BASE + 100#64 := by rw [hpg7', hpg6]; rfl
        have hcg7 : g7.code = loadWords CODE_BASE onlineBanditWords := by rw [hcg7', hcg6]
        have hx13_g7 : g7.getReg .x13 = a0 := by simp [hrg7, hrg6, hrg5, hrg4, hrg3, hrg2, hrg1, hregC9 .x13 (by decide), s0]
        have hx7_g7 : g7.getReg .x7 = 4#64 := by simp [hrg7]
        obtain ⟨g8, hg8, hpg8', hcg8', hmg8', hcog8, hrg8⟩ := mk_step_pc
          (step_BGEU g7 .x13 .x7 160#13 (fetch_at_code onlineBanditWords g7 25 _ hcg7 hpg7 (by decide) (by decide)) (by decide) (fun _ => by rw [hpg7]; rfl))
        have hrunG8 := stepN_trans hrunG6 (by rw [stepN_cons 1 g6 g7 hg7, stepN_cons 0 g7 g8 hg8, stepN_zero])
        have hcoG8 : g8.cost = { alu := 4, mem := 18, branch := 4 } := by rw [hcog8, hcog7, hcoG6]; rfl
        have hultArm : BitVec.ult (g7.getReg .x13) (g7.getReg .x7) = decide (a0.toNat < 4) := by rw [hx13_g7, hx7_g7]; rfl
        by_cases harmLt : a0.toNat < 4
        · have hpg8 : g8.pc = CODE_BASE + 104#64 := by rw [hpg8', hultArm, decide_eq_true harmLt]; simp [hpg7]; rfl
          have hcg8 : g8.code = loadWords CODE_BASE onlineBanditWords := by rw [hcg8', hcg7]
          have hx14_g8 : g8.getReg .x14 = a1 := by simp [hrg8, hrg7, hrg6, hrg5, hrg4, hrg3, hrg2, hrg1, hregC9 .x14 (by decide), s0]
          obtain ⟨g9, hg9, hpg9', hcg9', hmg9', hcog9, hrg9⟩ := mk_step_pc
            (step_BLT g8 .x14 .x0 156#13 (fetch_at_code onlineBanditWords g8 26 _ hcg8 hpg8 (by decide) (by decide)) (by decide) (fun _ => by rw [hpg8]; rfl))
          have hrunG9 := stepN_trans hrunG8 (by rw [stepN_cons 0 g8 g9 hg9, stepN_zero])
          have hcoG9 : g9.cost = { alu := 4, mem := 18, branch := 5 } := by rw [hcog9, hcoG8]; rfl
          have hslt0 : BitVec.slt (g8.getReg .x14) (g8.getReg .x0) = decide (I64.toSignedInt a1 < 0) := by
            rw [hx14_g8]; have h0 : g8.getReg .x0 = 0#64 := rfl; rw [h0]
            by_cases h : I64.toSignedInt a1 < 0
            · rw [decide_eq_true h, BitVec.slt_iff_toInt_lt]; exact h
            · rw [decide_eq_false h]
              cases hs : BitVec.slt a1 0#64 with
              | false => rfl
              | true => rw [BitVec.slt_iff_toInt_lt] at hs; exact absurd hs h
          by_cases hrew0 : 0 ≤ I64.toSignedInt a1
          · have hnotNeg : ¬ (I64.toSignedInt a1 < 0) := by omega
            have hpg9 : g9.pc = CODE_BASE + 108#64 := by rw [hpg9', hslt0, decide_eq_false hnotNeg]; simp [hpg8]; rfl
            have hcg9 : g9.code = loadWords CODE_BASE onlineBanditWords := by rw [hcg9', hcg8]
            obtain ⟨g10, hg10, hpg10', hcg10', hmg10', hcog10, hrg10⟩ := mk_step_reg (by decide) (step_ADDI g9 .x7 .x0 1000#12 (fetch_at_code onlineBanditWords g9 27 _ hcg9 hpg9 (by decide) (by decide)))
            have hpg10 : g10.pc = CODE_BASE + 112#64 := by rw [hpg10', hpg9]; rfl
            have hcg10 : g10.code = loadWords CODE_BASE onlineBanditWords := by rw [hcg10', hcg9]
            have hx7_g10 : g10.getReg .x7 = 1000#64 := by simp [hrg10]
            have hx14_g10 : g10.getReg .x14 = a1 := by simp [hrg10, hrg9, hx14_g8]
            obtain ⟨g11, hg11, hpg11', hcg11', hmg11', hcog11, hrg11⟩ := mk_step_pc
              (step_BLT g10 .x7 .x14 148#13 (fetch_at_code onlineBanditWords g10 28 _ hcg10 hpg10 (by decide) (by decide)) (by decide) (fun _ => by rw [hpg10]; rfl))
            have hrunG11 := stepN_trans hrunG9 (by rw [stepN_cons 1 g9 g10 hg10, stepN_cons 0 g10 g11 hg11, stepN_zero])
            have hcoG11 : g11.cost = { alu := 5, mem := 18, branch := 6 } := by rw [hcog11, hcog10, hcoG9]; rfl
            have hslt1000 : BitVec.slt (g10.getReg .x7) (g10.getReg .x14) = decide (1000 < I64.toSignedInt a1) := by
              rw [hx7_g10, hx14_g10]
              have h1000 : (1000#64 : Word).toInt = 1000 := by decide
              by_cases h : 1000 < I64.toSignedInt a1
              · rw [decide_eq_true h, BitVec.slt_iff_toInt_lt, h1000]; exact h
              · rw [decide_eq_false h]
                cases hs : BitVec.slt 1000#64 a1 with
                | false => rfl
                | true => rw [BitVec.slt_iff_toInt_lt, h1000] at hs; exact absurd hs h
            by_cases hrewHi : I64.toSignedInt a1 ≤ 1000
            · -- VALID OBSERVE PATH (idx 29..59)!
              have hnotGt : ¬ (1000 < I64.toSignedInt a1) := by omega
              have hpg11 : g11.pc = CODE_BASE + 116#64 := by rw [hpg11', hslt1000, decide_eq_false hnotGt]; simp [hpg10]; rfl
              have hcg11 : g11.code = loadWords CODE_BASE onlineBanditWords := by rw [hcg11', hcg10]
              have hmg11 : g11.mem = c9.mem := by rw [hmg11', hmg10', hmg9', hmg8', hmg7', hmg6', hmg5', hmg4', hmg3]
              have hguardTrue : a0.toNat < 4 ∧ 0 ≤ I64.toSignedInt a1 ∧ I64.toSignedInt a1 ≤ 1000 := ⟨harmLt, hrew0, hrewHi⟩
              -- idx 29..34: offset, load w, diff, div 10
              obtain ⟨o1, ho1, hpo1', hco1', hmo1', hcoo1, hro1⟩ := mk_step_reg (by decide) (step_SLLI g11 .x28 .x13 3#6 (fetch_at_code onlineBanditWords g11 29 _ hcg11 hpg11 (by decide) (by decide)))
              have hpo1 : o1.pc = CODE_BASE + 120#64 := by rw [hpo1', hpg11]; rfl
              have hco1 : o1.code = loadWords CODE_BASE onlineBanditWords := by rw [hco1', hcg11]
              have hx28_o1 : o1.getReg .x28 = BitVec.ofNat 64 (8 * a0.toNat) := by
                rw [hro1]; simp only [↓reduceIte, hrg11, hrg10, hrg9, hrg8, hx13_g7]
                have ha0Eq : a0 = BitVec.ofNat 64 a0.toNat := by apply BitVec.eq_of_toNat_eq; simp
                rw [ha0Eq]; simpa using sll3_mul8 a0.toNat (by unfold MAX_ARRAY_LEN; omega)
              obtain ⟨o2, ho2, hpo2', hco2', hmo2', hcoo2, hro2⟩ := mk_step_reg (by decide) (step_ADD o1 .x29 .x10 .x28 (fetch_at_code onlineBanditWords o1 30 _ hco1 hpo1 (by decide) (by decide)))
              have hpo2 : o2.pc = CODE_BASE + 124#64 := by rw [hpo2', hpo1]; rfl
              have hco2 : o2.code = loadWords CODE_BASE onlineBanditWords := by rw [hco2', hco1]
              have hx29_o2 : o2.getReg .x29 = IN_BASE + BitVec.ofNat 64 (8 * a0.toNat) := by
                rw [hro2]; simp only [↓reduceIte, hx28_o1, hro1, reduceCtorEq, hrg11, hrg10, hrg9, hrg8, hrg7, hrg6, hrg5, hrg4, hrg3, hrg2, hrg1, hregC9 .x10 (by decide), s0]; rfl
              have hldWAddr : isValidAlignedAddr (o2.getReg .x29 + BitVec.signExtend 64 0#12) 8 = true := by
                rw [hx29_o2, add_zero_imm]; exact inBase_valid_dword a0.toNat (by unfold MAX_ARRAY_LEN; omega)
              obtain ⟨o3, ho3, hpo3', hco3', hmo3', hcoo3, hro3⟩ := mk_step_reg (by decide) (step_LD o2 .x20 .x29 0#12 (fetch_at_code onlineBanditWords o2 31 _ hco2 hpo2 (by decide) (by decide)) hldWAddr)
              have hpo3 : o3.pc = CODE_BASE + 128#64 := by rw [hpo3', hpo2]; rfl
              have hco3 : o3.code = loadWords CODE_BASE onlineBanditWords := by rw [hco3', hco2]
              have hstWeightEq : st.toWords[a0.toNat]'(by omega) = st.getWeight a0.toNat :=
                toWords_getWeight st a0.toNat harmLt
              have hx20_o3 : o3.getReg .x20 = st.getWeight a0.toNat := by
                rw [hro3]; simp only [↓reduceIte, hmo2', hmo1', hmg11, hx29_o2, add_zero_imm, ← hstWeightEq]
                exact hin9 a0.toNat (by omega)
              let oldW := I64.toSignedInt (st.getWeight a0.toNat)
              have holdWB : MIN_WEIGHT ≤ oldW ∧ oldW ≤ MAX_WEIGHT := by
                dsimp only [oldW, BanditState.getWeight]
                match a0.toNat, harmLt with
                | 0, _ => exact hinv.1 | 1, _ => exact hinv.2.1 | 2, _ => exact hinv.2.2.1 | 3, _ => exact hinv.2.2.2.1
                | n + 4, h => omega
              obtain ⟨o4, ho4, hpo4', hco4', hmo4', hcoo4, hro4⟩ := mk_step_reg (by decide) (step_SUB o3 .x21 .x14 .x20 (fetch_at_code onlineBanditWords o3 32 _ hco3 hpo3 (by decide) (by decide)))
              have hpo4 : o4.pc = CODE_BASE + 132#64 := by rw [hpo4', hpo3]; rfl
              have hco4 : o4.code = loadWords CODE_BASE onlineBanditWords := by rw [hco4', hco3]
              have hx21_o4 : o4.getReg .x21 = I64.ofSignedInt (I64.toSignedInt a1 - oldW) := by
                rw [hro4]; simp only [↓reduceIte, hx20_o3, hro3, reduceCtorEq, hro2, hro1, hrg11, hx14_g10]
                have ha1Eq : a1 = I64.ofSignedInt (I64.toSignedInt a1) := (I64.ofSignedInt_toSignedInt a1).symm
                have hwEq : st.getWeight a0.toNat = I64.ofSignedInt oldW := (I64.ofSignedInt_toSignedInt _).symm
                have hsum : BitVec.ofInt 64 (I64.toSignedInt a1 - oldW) + BitVec.ofInt 64 oldW = BitVec.ofInt 64 (I64.toSignedInt a1) := by
                  rw [← BitVec.ofInt_add (n := 64)]; congr 1; omega
                calc a1 - st.getWeight a0.toNat
                    = BitVec.ofInt 64 (I64.toSignedInt a1) - BitVec.ofInt 64 oldW := by
                        conv => lhs; rw [ha1Eq, hwEq]
                        rfl
                  _ = (BitVec.ofInt 64 (I64.toSignedInt a1 - oldW) + BitVec.ofInt 64 oldW) - BitVec.ofInt 64 oldW := by rw [hsum]
                  _ = BitVec.ofInt 64 (I64.toSignedInt a1 - oldW) := bv64_add_sub_cancel_right _ _
              obtain ⟨o5, ho5, hpo5', hco5', hmo5', hcoo5, hro5⟩ := mk_step_reg (by decide) (step_ADDI o4 .x22 .x0 10#12 (fetch_at_code onlineBanditWords o4 33 _ hco4 hpo4 (by decide) (by decide)))
              have hpo5 : o5.pc = CODE_BASE + 136#64 := by rw [hpo5', hpo4]; rfl
              have hco5 : o5.code = loadWords CODE_BASE onlineBanditWords := by rw [hco5', hco4]
              obtain ⟨o6, ho6, hpo6', hco6', hmo6', hcoo6, hro6⟩ := mk_step_reg (by decide) (step_DIV o5 .x21 .x21 .x22 (fetch_at_code onlineBanditWords o5 34 _ hco5 hpo5 (by decide) (by decide)))
              have hpo6 : o6.pc = CODE_BASE + BitVec.ofNat 64 (4 * 35) := by rw [hpo6', hpo5]; rfl
              have hco6 : o6.code = loadWords CODE_BASE onlineBanditWords := by rw [hco6', hco5]
              let rawStep := (I64.toSignedInt a1 - oldW).tdiv 10
              have hdiffR : I64.inSignedRange (I64.toSignedInt a1 - oldW) :=
                inRange_small _ (by unfold MIN_WEIGHT MAX_WEIGHT at holdWB; omega)
              have hx21_o6 : o6.getReg .x21 = I64.ofSignedInt rawStep := by
                rw [hro6]; simp only [↓reduceIte, hro5, hx21_o4]
                simpa [rawStep] using rvDiv64_by_10 (I64.toSignedInt a1 - oldW) hdiffR
              have hrawStepB : -2000 ≤ rawStep ∧ rawStep ≤ 2000 := by
                unfold MIN_WEIGHT MAX_WEIGHT at holdWB
                have hm := Int.mul_tdiv_add_tmod (I64.toSignedInt a1 - oldW) 10
                have hr : ((I64.toSignedInt a1 - oldW).tmod 10).natAbs < 10 := by
                  rw [Int.natAbs_tmod]; exact Nat.mod_lt _ (by decide)
                dsimp only [rawStep]; omega
              -- Clamp step to [-100, 100] (idx 35..40)
              obtain ⟨o7, ho7, hpo7', hco7', hmo7', hcoo7, hro7⟩ := mk_step_reg (by decide) (step_ADDI o6 .x22 .x0 (BitVec.ofNat 12 (4096 - 100)) (fetch_at_code onlineBanditWords o6 35 _ hco6 hpo6 (by decide) (by decide)))
              have hpo7 : o7.pc = CODE_BASE + BitVec.ofNat 64 (4 * 36) := by rw [hpo7', hpo6]; rfl
              have hco7 : o7.code = loadWords CODE_BASE onlineBanditWords := by rw [hco7', hco6]
              have hx22_o7 : o7.getReg .x22 = I64.ofSignedInt (-STEP_CAP) := by
                rw [hro7]; simp only [↓reduceIte, MachineState.getReg_x0]; decide
              obtain ⟨stSLo, oSLo, hrSLo, hpSLo, hcSLo, hmSLo, hcoSLo, hx21SLo, hrSLo_r⟩ :=
                exec_clamp_lo o7 36 .x21 .x22 rawStep (-STEP_CAP) (by decide) (inRange_small _ (by omega))
                  (inRange_small _ (by unfold STEP_CAP; omega)) hco7 hpo7 (by simp [hro7, hx21_o6]) hx22_o7
                  (by decide) (by decide) (by decide)
              obtain ⟨o8, ho8, hpo8', hco8', hmo8', hcoo8, hro8⟩ := mk_step_reg (by decide) (step_ADDI oSLo .x22 .x0 100#12 (fetch_at_code onlineBanditWords oSLo 38 _ (by rw [hcSLo, hco7]) hpSLo (by decide) (by decide)))
              have hpo8 : o8.pc = CODE_BASE + BitVec.ofNat 64 (4 * 39) := by rw [hpo8', hpSLo]; rfl
              have hco8 : o8.code = loadWords CODE_BASE onlineBanditWords := by rw [hco8', hcSLo, hco7]
              let stepLo := if rawStep < -STEP_CAP then -STEP_CAP else rawStep
              obtain ⟨stSHi, oSHi, hrSHi, hpSHi, hcSHi, hmSHi, hcoSHi, hx21SHi, hrSHi_r⟩ :=
                exec_clamp_hi o8 39 .x21 .x22 stepLo STEP_CAP (by decide)
                  (inRange_small _ (by dsimp only [stepLo]; unfold STEP_CAP; split <;> omega))
                  (inRange_small _ (by unfold STEP_CAP; omega)) hco8 hpo8 (by simp [hro8, hx21SLo, stepLo])
                  (by rw [hro8]; simp only [↓reduceIte, MachineState.getReg_x0]; decide) (by decide) (by decide) (by decide)
              let clampedStep := clampInt rawStep (-STEP_CAP) STEP_CAP
              have hclStepEq : (if STEP_CAP < stepLo then STEP_CAP else stepLo) = clampedStep := by
                dsimp only [clampedStep, stepLo, clampInt, STEP_CAP]
                by_cases h1 : rawStep < -100 <;> by_cases h2 : 100 < rawStep <;> simp [h1, h2] <;> omega
              -- idx 41..48: add w + clampedStep, load ±10000, clamp new_w
              have hcSHiEq : oSHi.code = loadWords CODE_BASE onlineBanditWords := by rw [hcSHi, hco8]
              obtain ⟨o9, ho9, hpo9', hco9', hmo9', hcoo9, hro9⟩ := mk_step_reg (by decide) (step_ADD oSHi .x20 .x20 .x21 (fetch_at_code onlineBanditWords oSHi 41 _ hcSHiEq hpSHi (by decide) (by decide)))
              have hpo9 : o9.pc = CODE_BASE + BitVec.ofNat 64 (4 * 42) := by rw [hpo9', hpSHi]; rfl
              have hco9 : o9.code = loadWords CODE_BASE onlineBanditWords := by rw [hco9', hcSHiEq]
              have hx20_oSHi : oSHi.getReg .x20 = st.getWeight a0.toNat := by
                rw [hrSHi_r .x20 (by decide), hro8]; simp only [reduceCtorEq, ↓reduceIte]
                rw [hrSLo_r .x20 (by decide), hro7]; simp only [reduceCtorEq, ↓reduceIte, hro6, hro5, hro4, hx20_o3]
              have hx20_o9 : o9.getReg .x20 = I64.ofSignedInt (oldW + clampedStep) := by
                rw [hro9]; simp only [↓reduceIte, hx20_oSHi, hx21SHi, hclStepEq]
                have hwEq : st.getWeight a0.toNat = I64.ofSignedInt oldW := (I64.ofSignedInt_toSignedInt _).symm
                rw [hwEq]; unfold I64.ofSignedInt; exact (BitVec.ofInt_add (n := 64) _ _).symm
              obtain ⟨o10, ho10, hpo10', hco10', hmo10', hcoo10, hro10⟩ := mk_step_reg (by decide) (step_LUI o9 .x22 2#20 (fetch_at_code onlineBanditWords o9 42 _ hco9 hpo9 (by decide) (by decide)))
              have hpo10 : o10.pc = CODE_BASE + BitVec.ofNat 64 (4 * 43) := by rw [hpo10', hpo9]; rfl
              have hco10 : o10.code = loadWords CODE_BASE onlineBanditWords := by rw [hco10', hco9]
              obtain ⟨o11, ho11, hpo11', hco11', hmo11', hcoo11, hro11⟩ := mk_step_reg (by decide) (step_ADDI o10 .x22 .x22 1808#12 (fetch_at_code onlineBanditWords o10 43 _ hco10 hpo10 (by decide) (by decide)))
              have hpo11 : o11.pc = CODE_BASE + BitVec.ofNat 64 (4 * 44) := by rw [hpo11', hpo10]; rfl
              have hco11 : o11.code = loadWords CODE_BASE onlineBanditWords := by rw [hco11', hco10]
              have hx22_o11 : o11.getReg .x22 = I64.ofSignedInt MAX_WEIGHT := by rw [hro11]; simp only [↓reduceIte, hro10]; decide
              obtain ⟨o12, ho12, hpo12', hco12', hmo12', hcoo12, hro12⟩ := mk_step_reg (by decide) (step_SUB o11 .x23 .x0 .x22 (fetch_at_code onlineBanditWords o11 44 _ hco11 hpo11 (by decide) (by decide)))
              have hpo12 : o12.pc = CODE_BASE + BitVec.ofNat 64 (4 * 45) := by rw [hpo12', hpo11]; rfl
              have hco12 : o12.code = loadWords CODE_BASE onlineBanditWords := by rw [hco12', hco11]
              have hx23_o12 : o12.getReg .x23 = I64.ofSignedInt MIN_WEIGHT := by
                rw [hro12]; simp only [↓reduceIte, hx22_o11, MachineState.getReg_x0]; decide
              have hclStepB : -STEP_CAP ≤ clampedStep ∧ clampedStep ≤ STEP_CAP := by
                dsimp only [clampedStep, clampInt, STEP_CAP]
                by_cases h1 : rawStep < -100 <;> by_cases h2 : 100 < rawStep <;> simp [h1, h2] <;> omega
              obtain ⟨stWLo, oWLo, hrWLo, hpWLo, hcWLo, hmWLo, hcoWLo, hx20WLo, hrWLo_r⟩ :=
                exec_clamp_lo o12 45 .x20 .x23 (oldW + clampedStep) MIN_WEIGHT (by decide)
                  (inRange_small _ (by unfold MIN_WEIGHT MAX_WEIGHT at holdWB; unfold STEP_CAP at hclStepB; omega))
                  (inRange_small _ (by unfold MIN_WEIGHT; omega)) hco12 hpo12
                  (by simp [hro12, hro11, hro10, hx20_o9]) hx23_o12 (by decide) (by decide) (by decide)
              let wLo := if oldW + clampedStep < MIN_WEIGHT then MIN_WEIGHT else oldW + clampedStep
              obtain ⟨stWHi, oWHi, hrWHi, hpWHi, hcWHi, hmWHi, hcoWHi, hx20WHi, hrWHi_r⟩ :=
                exec_clamp_hi oWLo 47 .x20 .x22 wLo MAX_WEIGHT (by decide)
                  (inRange_small _ (by dsimp only [wLo]; unfold MIN_WEIGHT MAX_WEIGHT at holdWB; unfold MIN_WEIGHT; unfold STEP_CAP at hclStepB; split <;> omega))
                  (inRange_small _ (by unfold MAX_WEIGHT; omega)) (by rw [hcWLo, hco12]) hpWLo hx20WLo
                  (by rw [hrWLo_r .x22 (by decide), hro12]; simp [hx22_o11]) (by decide) (by decide) (by decide)
              let nwInt := banditUpdateWeight oldW (I64.toSignedInt a1)
              have hnwEq : (if MAX_WEIGHT < wLo then MAX_WEIGHT else wLo) = nwInt :=
                clamp_two_step_eq (oldW + clampedStep) MIN_WEIGHT MAX_WEIGHT (by unfold MIN_WEIGHT MAX_WEIGHT; omega)
              have hx20_fin : oWHi.getReg .x20 = I64.ofSignedInt nwInt := by rw [hx20WHi, hnwEq]
              -- idx 49..59: store OUT_BASE[arm]=new_w, OUT_BASE[4+arm]=pulls[arm]+1, OUT_BASE[8]=total_pulls+1, ret4!
              have hcWHiEq : oWHi.code = loadWords CODE_BASE onlineBanditWords := by rw [hcWHi, hcWLo, hco12]
              have hmWHiEq : oWHi.mem = c9.mem := by
                rw [hmWHi, hmWLo, hmo12', hmo11', hmo10', hmo9', hmSHi, hmo8', hmSLo, hmo7', hmo6', hmo5', hmo4', hmo3', hmo2', hmo1', hmg11]
              have hkeepReg : ∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x20 → r ≠ .x21 → r ≠ .x22 → r ≠ .x23 → r ≠ .x28 → r ≠ .x29 →
                  oWHi.getReg r = s0.getReg r := fun r h5 h6 h7 h20 h21 h22 h23 h28 h29 => by
                rw [hrWHi_r r h20, hrWLo_r r h20, hro12, ite_eq_right h23, hro11, ite_eq_right h22, hro10, ite_eq_right h22,
                    hro9, ite_eq_right h20, hrSHi_r r h21, hro8, ite_eq_right h22, hrSLo_r r h21, hro7, ite_eq_right h22,
                    hro6, ite_eq_right h21, hro5, ite_eq_right h22, hro4, ite_eq_right h21, hro3, ite_eq_right h20, hro2, ite_eq_right h29,
                    hro1, ite_eq_right h28, hrg11, hrg10, ite_eq_right h7, hrg9, hrg8, hrg7, ite_eq_right h7, hrg6, hrg5, ite_eq_right h7,
                    hrg4, hrg3, hrg2, ite_eq_right h6, hrg1, ite_eq_right h6, hregC9 r h5]
              have hx28_w : oWHi.getReg .x28 = BitVec.ofNat 64 (8 * a0.toNat) := by
                rw [hrWHi_r .x28 (by decide), hrWLo_r .x28 (by decide), hro12, ite_eq_right (by decide), hro11, ite_eq_right (by decide),
                    hro10, ite_eq_right (by decide), hro9, ite_eq_right (by decide), hrSHi_r .x28 (by decide), hro8, ite_eq_right (by decide),
                    hrSLo_r .x28 (by decide), hro7, ite_eq_right (by decide), hro6, ite_eq_right (by decide), hro5, ite_eq_right (by decide),
                    hro4, ite_eq_right (by decide), hro3, ite_eq_right (by decide), hro2, ite_eq_right (by decide), hx28_o1]
              have hx29_w : oWHi.getReg .x29 = IN_BASE + BitVec.ofNat 64 (8 * a0.toNat) := by
                rw [hrWHi_r .x29 (by decide), hrWLo_r .x29 (by decide), hro12, ite_eq_right (by decide), hro11, ite_eq_right (by decide),
                    hro10, ite_eq_right (by decide), hro9, ite_eq_right (by decide), hrSHi_r .x29 (by decide), hro8, ite_eq_right (by decide),
                    hrSLo_r .x29 (by decide), hro7, ite_eq_right (by decide), hro6, ite_eq_right (by decide), hro5, ite_eq_right (by decide),
                    hro4, ite_eq_right (by decide), hro3, ite_eq_right (by decide), hx29_o2]
              have hx5_w : oWHi.getReg .x5 = st.totalPulls := by
                rw [hrWHi_r .x5 (by decide), hrWLo_r .x5 (by decide), hro12, ite_eq_right (by decide), hro11, ite_eq_right (by decide),
                    hro10, ite_eq_right (by decide), hro9, ite_eq_right (by decide), hrSHi_r .x5 (by decide), hro8, ite_eq_right (by decide),
                    hrSLo_r .x5 (by decide), hro7, ite_eq_right (by decide), hro6, ite_eq_right (by decide), hro5, ite_eq_right (by decide),
                    hro4, ite_eq_right (by decide), hro3, ite_eq_right (by decide), hro2, ite_eq_right (by decide), hro1, ite_eq_right (by decide),
                    hrg11, hrg10, ite_eq_right (by decide), hrg9, hrg8, hrg7, ite_eq_right (by decide), hrg6, hrg5, ite_eq_right (by decide),
                    hrg4, hrg3, hx5_g2]
              obtain ⟨u1, hu1, hpu1', hcu1', hmu1', hcou1, hru1⟩ := mk_step_reg (by decide) (step_ADD oWHi .x30 .x16 .x28 (fetch_at_code onlineBanditWords oWHi 49 _ hcWHiEq hpWHi (by decide) (by decide)))
              have hpu1 : u1.pc = CODE_BASE + BitVec.ofNat 64 (4 * 50) := by rw [hpu1', hpWHi]; rfl
              have hcu1 : u1.code = loadWords CODE_BASE onlineBanditWords := by rw [hcu1', hcWHiEq]
              have hx30_u1 : u1.getReg .x30 = OUT_BASE + BitVec.ofNat 64 (8 * a0.toNat) := by
                rw [hru1]; simp only [↓reduceIte, hkeepReg .x16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx28_w]; rfl
              obtain ⟨u2, hu2, hpu2', hcu2', hmu2', hcou2, hru2⟩ := mk_step_mem (step_SD u1 .x30 .x20 0#12 (fetch_at_code onlineBanditWords u1 50 _ hcu1 hpu1 (by decide) (by decide))
                (by rw [hx30_u1, add_zero_imm]; exact outBase_valid_dword a0.toNat (by unfold MAX_ARRAY_LEN; omega)))
              have hpu2 : u2.pc = CODE_BASE + BitVec.ofNat 64 (4 * 51) := by rw [hpu2', hpu1]; rfl
              have hcu2 : u2.code = loadWords CODE_BASE onlineBanditWords := by rw [hcu2', hcu1]
              have hinPullAddr : u2.getReg .x29 + BitVec.signExtend 64 32#12 = IN_BASE + BitVec.ofNat 64 (8 * (4 + a0.toNat)) := by
                rw [hru2, hru1]; simp only [reduceCtorEq, ↓reduceIte, hx29_w]
                apply BitVec.eq_of_toNat_eq
                have h32 : (BitVec.signExtend 64 32#12).toNat = 32 := rfl
                have hb : IN_BASE.toNat = 0x40000000 := rfl
                rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, h32,
                    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
                    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                omega
              obtain ⟨u3, hu3, hpu3', hcu3', hmu3', hcou3, hru3⟩ := mk_step_reg (by decide) (step_LD u2 .x24 .x29 32#12 (fetch_at_code onlineBanditWords u2 51 _ hcu2 hpu2 (by decide) (by decide))
                (by rw [hinPullAddr]; exact inBase_valid_dword (4 + a0.toNat) (by unfold MAX_ARRAY_LEN; omega)))
              have hpu3 : u3.pc = CODE_BASE + BitVec.ofNat 64 (4 * 52) := by rw [hpu3', hpu2]; rfl
              have hcu3 : u3.code = loadWords CODE_BASE onlineBanditWords := by rw [hcu3', hcu2]
              have hstPullEq : st.toWords[4 + a0.toNat]'(by omega) = st.getPulls a0.toNat :=
                toWords_getPulls st a0.toNat harmLt
              have hx24_u3 : u3.getReg .x24 = st.getPulls a0.toNat := by
                rw [hru3]; simp only [↓reduceIte, hinPullAddr, hmu2', hmu1', hmWHiEq, hx30_u1, add_zero_imm]
                rw [readDword_writeDword_diff_region c9.mem OUT_BASE IN_BASE a0.toNat (4 + a0.toNat) _
                      (by have : OUT_BASE.toNat = 0x40004000 := rfl; omega)
                      (by have : IN_BASE.toNat = 0x40000000 := rfl; omega)
                      (Or.inr (by have h1' : IN_BASE.toNat = 0x40000000 := rfl; have h2' : OUT_BASE.toNat = 0x40004000 := rfl; omega))]
                rw [← hstPullEq]; exact hin9 (4 + a0.toNat) (by omega)
              obtain ⟨u4, hu4, hpu4', hcu4', hmu4', hcou4, hru4⟩ := mk_step_reg (by decide) (step_ADDI u3 .x24 .x24 1#12 (fetch_at_code onlineBanditWords u3 52 _ hcu3 hpu3 (by decide) (by decide)))
              have hpu4 : u4.pc = CODE_BASE + BitVec.ofNat 64 (4 * 53) := by rw [hpu4', hpu3]; rfl
              have hcu4 : u4.code = loadWords CODE_BASE onlineBanditWords := by rw [hcu4', hcu3]
              have houtPullAddr : u4.getReg .x30 + BitVec.signExtend 64 32#12 = OUT_BASE + BitVec.ofNat 64 (8 * (4 + a0.toNat)) := by
                simp only [hru4, hru3, hru2, reduceCtorEq, ↓reduceIte, hx30_u1]
                apply BitVec.eq_of_toNat_eq
                have h32 : (BitVec.signExtend 64 32#12).toNat = 32 := rfl
                have hb : OUT_BASE.toNat = 0x40004000 := rfl
                rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, h32,
                    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
                    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                omega
              obtain ⟨u5, hu5, hpu5', hcu5', hmu5', hcou5, hru5⟩ := mk_step_mem (step_SD u4 .x30 .x24 32#12 (fetch_at_code onlineBanditWords u4 53 _ hcu4 hpu4 (by decide) (by decide))
                (by rw [houtPullAddr]; exact outBase_valid_dword (4 + a0.toNat) (by unfold MAX_ARRAY_LEN; omega)))
              have hpu5 : u5.pc = CODE_BASE + BitVec.ofNat 64 (4 * 54) := by rw [hpu5', hpu4]; rfl
              have hcu5 : u5.code = loadWords CODE_BASE onlineBanditWords := by rw [hcu5', hcu4]
              obtain ⟨u6, hu6, hpu6', hcu6', hmu6', hcou6, hru6⟩ := mk_step_reg (by decide) (step_ADDI u5 .x5 .x5 1#12 (fetch_at_code onlineBanditWords u5 54 _ hcu5 hpu5 (by decide) (by decide)))
              have hpu6 : u6.pc = CODE_BASE + BitVec.ofNat 64 (4 * 55) := by rw [hpu6', hpu5]; rfl
              have hcu6 : u6.code = loadWords CODE_BASE onlineBanditWords := by rw [hcu6', hcu5]
              have hx16_u6 : u6.getReg .x16 = OUT_BASE := by
                rw [hru6, ite_eq_right (by decide), hru5, hru4, ite_eq_right (by decide), hru3, ite_eq_right (by decide), hru2, hru1, ite_eq_right (by decide)]
                exact hkeepReg .x16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              obtain ⟨u7, hu7, hpu7', hcu7', hmu7', hcou7, hru7⟩ := mk_step_mem (step_SD u6 .x16 .x5 64#12 (fetch_at_code onlineBanditWords u6 55 _ hcu6 hpu6 (by decide) (by decide))
                (by rw [hx16_u6]; exact outBase_valid_dword 8 (by unfold MAX_ARRAY_LEN; decide)))
              have hpu7 : u7.pc = CODE_BASE + BitVec.ofNat 64 (4 * 56) := by rw [hpu7', hpu6]; rfl
              have hcu7 : u7.code = loadWords CODE_BASE onlineBanditWords := by rw [hcu7', hcu6]
              have hx20_u7 : u7.getReg .x20 = I64.ofSignedInt nwInt := by
                rw [hru7, hru6, ite_eq_right (by decide), hru5, hru4, ite_eq_right (by decide), hru3, ite_eq_right (by decide), hru2, hru1, ite_eq_right (by decide), hx20_fin]
              obtain ⟨sf, hrRet, hpRet, hmRet, hcoRet, h10, h11, h12⟩ := exec_ret4 u7 56 0#12 .x20 (I64.ofSignedInt nwInt) (by decide) hcu7 hpu7
                (by rw [hru7, hru6, ite_eq_right (by decide), hru5, hru4, ite_eq_right (by decide), hru3, ite_eq_right (by decide), hru2, hru1, ite_eq_right (by decide)]
                    exact hkeepReg .x1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
                hx20_u7 (by decide) (by decide) (by decide) (by decide) (by decide)
              -- Assemble stepN trace
              have hrO1_7 : stepN 7 g11 = some o7 := by
                rw [stepN_cons 6 g11 o1 ho1, stepN_cons 5 o1 o2 ho2, stepN_cons 4 o2 o3 ho3,
                    stepN_cons 3 o3 o4 ho4, stepN_cons 2 o4 o5 ho5, stepN_cons 1 o5 o6 ho6,
                    stepN_cons 0 o6 o7 ho7, stepN_zero]
              have hrO9_12 : stepN 4 oSHi = some o12 := by
                rw [stepN_cons 3 oSHi o9 ho9, stepN_cons 2 o9 o10 ho10, stepN_cons 1 o10 o11 ho11,
                    stepN_cons 0 o11 o12 ho12, stepN_zero]
              have hrU1_7 : stepN 7 oWHi = some u7 := by
                rw [stepN_cons 6 oWHi u1 hu1, stepN_cons 5 u1 u2 hu2, stepN_cons 4 u2 u3 hu3,
                    stepN_cons 3 u3 u4 hu4, stepN_cons 2 u4 u5 hu5, stepN_cons 1 u5 u6 hu6,
                    stepN_cons 0 u6 u7 hu7, stepN_zero]
              have hrAll := stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans
                hrunG11 hrO1_7) hrSLo) (by rw [stepN_cons 0 oSLo o8 ho8, stepN_zero])) hrSHi) hrO9_12) hrWLo) hrWHi) hrU1_7) hrRet
              -- Final memory readout
              let st' := st.applyObserve a0.toNat (I64.ofSignedInt nwInt)
              have hmFinal : sf.mem =
                  writeDword (writeDword (writeDword c9.mem
                    (OUT_BASE + BitVec.ofNat 64 (8 * a0.toNat)) (I64.ofSignedInt nwInt))
                    (OUT_BASE + BitVec.ofNat 64 (8 * (4 + a0.toNat))) (st.getPulls a0.toNat + 1#64))
                    (OUT_BASE + BitVec.ofNat 64 (8 * 8)) (st.totalPulls + 1#64) := by
                have hx24_u4 : u4.getReg .x24 = st.getPulls a0.toNat + 1#64 := by
                  rw [hru4]; simp only [↓reduceIte, hx24_u3]; rfl
                have hx5_u6 : u6.getReg .x5 = st.totalPulls + 1#64 := by
                  rw [hru6]; simp only [↓reduceIte, hru5, hru4, hru3, hru2, hru1, reduceCtorEq, hx5_w]; rfl
                rw [hmRet, hmu7', hmu6', hmu5', hmu4', hmu3', hmu2', hmu1', hmWHiEq,
                    hx16_u6, hx5_u6, houtPullAddr, hx24_u4, hx30_u1, add_zero_imm]
                rw [hru1]; simp only [reduceCtorEq, ↓reduceIte, hx20_fin]; rfl
              have houtFinal : readOutWords sf.mem 9 = st'.toWords := by
                apply readOutWords_9_of_pointwise sf.mem st'.toWords rfl
                intro j hj
                rw [hmFinal]
                exact applyObserve_toWords_slot st a0.toNat harmLt (I64.ofSignedInt nwInt) c9.mem hout9 j hj
              -- Step cost ≤ 256
              have hcostLe : sf.cost.total ≤ 256 := by
                rw [hcoRet, hcou7, hcou6, hcou5, hcou4, hcou3, hcou2, hcou1]
                obtain ⟨a4, m4, b4, d4⟩ := hcoWHi
                obtain ⟨a3, m3, b3, d3⟩ := hcoWLo
                rw [hcoo12, hcoo11, hcoo10, hcoo9] at a3 m3 b3 d3
                obtain ⟨a2, m2, b2, d2⟩ := hcoSHi
                rw [hcoo8] at a2 m2 b2 d2
                obtain ⟨a1, m1, b1, d1⟩ := hcoSLo
                rw [hcoo7, hcoo6, hcoo5, hcoo4, hcoo3, hcoo2, hcoo1, hcoG11] at a1 m1 b1 d1
                simp only [CostVec.total, CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv] at *
                omega
              dsimp only [banditExpectedStep] at hinvPres ⊢
              simp only [hfull, hcmd0, hcmd1, hguardTrue, Bool.false_eq_true, ↓reduceIte] at hinvPres ⊢
              exact ⟨_, sf, hrAll, hpRet, hcostLe, h10, h11, h12, houtFinal, hinvPres.1, hinvPres.2⟩
            · -- reward > 1000 -> reject
              have hgt : 1000 < I64.toSignedInt a1 := by omega
              have hpg11 : g11.pc = CODE_BASE + BitVec.ofNat 64 (4 * 65) := by
                rw [hpg11', hslt1000, decide_eq_true hgt]; simp [hpg10]; rfl
              obtain ⟨sf, hrR, hpR, hcoR, h10, h11, h12, hout⟩ :=
                hrej g11 (by rw [hcg11', hcg10]) hpg11
                  (by rw [hmg11', hmg10', hmg9', hmg8', hmg7', hmg6', hmg5', hmg4', hmg3])
                  (by simp [hrg11, hrg10, hrg9, hrg8, hrg7, hrg6, hrg5, hrg4, hrg3, hrg2, hrg1, hregC9 .x1 (by decide), s0])
              have hnf : ¬ (a0.toNat < 4 ∧ 0 ≤ I64.toSignedInt a1 ∧ I64.toSignedInt a1 ≤ 1000) := by omega
              dsimp only [banditExpectedStep] at hinvPres ⊢
              simp only [hfull, hcmd0, hcmd1, hnf, Bool.false_eq_true, ↓reduceIte] at hinvPres ⊢
              exact ⟨_, sf, stepN_trans hrunG11 hrR, hpR, by rw [hcoR, hcoG11]; decide, h10, h11, h12, hout, hinvPres.1, hinvPres.2⟩
          · -- reward < 0 -> reject
            have hneg : I64.toSignedInt a1 < 0 := by omega
            have hpg9 : g9.pc = CODE_BASE + BitVec.ofNat 64 (4 * 65) := by
              rw [hpg9', hslt0, decide_eq_true hneg]; simp [hpg8]; rfl
            obtain ⟨sf, hrR, hpR, hcoR, h10, h11, h12, hout⟩ :=
              hrej g9 (by rw [hcg9', hcg8]) hpg9
                (by rw [hmg9', hmg8', hmg7', hmg6', hmg5', hmg4', hmg3])
                (by simp [hrg9, hrg8, hrg7, hrg6, hrg5, hrg4, hrg3, hrg2, hrg1, hregC9 .x1 (by decide), s0])
            have hnf : ¬ (a0.toNat < 4 ∧ 0 ≤ I64.toSignedInt a1 ∧ I64.toSignedInt a1 ≤ 1000) := by omega
            dsimp only [banditExpectedStep] at hinvPres ⊢
            simp only [hfull, hcmd0, hcmd1, hnf, Bool.false_eq_true, ↓reduceIte] at hinvPres ⊢
            exact ⟨_, sf, stepN_trans hrunG9 hrR, hpR, by rw [hcoR, hcoG9]; decide, h10, h11, h12, hout, hinvPres.1, hinvPres.2⟩
        · -- arm >= 4 -> reject
          have hpg8 : g8.pc = CODE_BASE + BitVec.ofNat 64 (4 * 65) := by
            rw [hpg8', hultArm, decide_eq_false harmLt]; simp [hpg7]; rfl
          obtain ⟨sf, hrR, hpR, hcoR, h10, h11, h12, hout⟩ :=
            hrej g8 (by rw [hcg8', hcg7]) hpg8
              (by rw [hmg8', hmg7', hmg6', hmg5', hmg4', hmg3])
              (by simp [hrg8, hrg7, hrg6, hrg5, hrg4, hrg3, hrg2, hrg1, hregC9 .x1 (by decide), s0])
          have hnf : ¬ (a0.toNat < 4 ∧ 0 ≤ I64.toSignedInt a1 ∧ I64.toSignedInt a1 ≤ 1000) := by omega
          dsimp only [banditExpectedStep] at hinvPres ⊢
          simp only [hfull, hcmd0, hcmd1, hnf, Bool.false_eq_true, ↓reduceIte] at hinvPres ⊢
          exact ⟨_, sf, stepN_trans hrunG8 hrR, hpR, by rw [hcoR, hcoG8]; decide, h10, h11, h12, hout, hinvPres.1, hinvPres.2⟩

/-! ## Multi-Step Non-Divergence & Global Boundedness Over Arbitrary Learning Traces -/

def banditRunTrace (st : BanditState) : List (Word × Word × Word) → BanditState
  | [] => st
  | (cmd, a0, a1) :: rest => banditRunTrace (banditExpectedStep st cmd a0 a1).2.2 rest

/-- Inductive non-divergence & boundedness theorem over ANY finite sequence of bandit calls:
    weights stay strictly bounded in `[-10000, 10000]`, pull conservation holds at every step,
    and cumulative per-arm weight drift over `T` steps is bounded by `100 * T`! -/
theorem onlineBandit_multi_step_non_divergent (st0 : BanditState) (h0 : BanditInv st0)
    (trace : List (Word × Word × Word)) :
    let stF := banditRunTrace st0 trace
    BanditInv stF ∧
    (∀ a : Nat, a < 4 →
      (I64.toSignedInt (stF.getWeight a) - I64.toSignedInt (st0.getWeight a)).natAbs ≤ 100 * trace.length) := by
  induction trace generalizing st0 with
  | nil =>
    exact ⟨h0, fun a _ => by simp [banditRunTrace]⟩
  | cons call rest ih =>
    rcases call with ⟨cmd, a0, a1⟩
    have hstep := banditExpectedStep_preserves_inv st0 cmd a0 a1 h0
    rcases hbe : banditExpectedStep st0 cmd a0 a1 with ⟨s_out, r_out, st1⟩
    rw [hbe] at hstep
    obtain ⟨hinvF, hdriftRest⟩ := ih st1 hstep.1
    dsimp only [banditRunTrace]
    rw [hbe]
    refine ⟨hinvF, fun a ha => ?_⟩
    have h1 := hstep.2 a ha
    have h2 := hdriftRest a ha
    simp only [List.length_cons, Nat.mul_add, Nat.mul_one]
    omega

end ExtendedProofs.OnlineBandit
