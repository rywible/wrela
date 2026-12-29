/-
  LiftReceiptProof: 6-kernel-verified proof applying `WrelaCore.Constitution.Lift.totalCorrect_lift`
  to lift a genuine v2 `search_argmin` RV64IM `TotalCorrect` proof (`ExtendedBinWords.searchArgminBaseWords`)
  losslessly into `TotalCorrectLifted`!

  ZERO `sorry`, ZERO custom axioms, ZERO `native_decide`/`bv_decide`, ZERO floats.
-/
import WrelaCore.Isa.Rv64
import WrelaCore.Semantics
import WrelaCore.Constitution.Bridge
import WrelaCore.Constitution.Lift
import ExtendedBinWords
import ExtendedCommon

namespace ExtendedProofs.LiftReceipt

open WrelaCore.Isa.Rv64
open WrelaCore.Semantics
open WrelaCore.Constitution
open WrelaCore.Constitution.Lift
open ExtendedBinWords
open ExtendedCommon

/-- Canonical v2 `PureSpecDef` matching `specs/search_argmin.wrela` verbatim. -/
def searchArgminBasePureDef : PureSpecDef where
  arrayBounds := [{ minLen := 1, maxLen := 1024 }]
  scalarCount := 0
  outWords    := 1
  outIsArray  := false
  requires    := []
  ensures     :=
    [ .cmp .lt (.outWord 0) (.arrLen 0)
    , .forallR (.lit 0#64) (.arrLen 0) (.cmp .le (.arrElem 0 (.outWord 0)) (.arrElem 0 (.bvar 0))) ]
  tie         := .smallest
  budget      := { linNum := 10, linDen := 1, logMul := 0, quadMul := 0, constVal := 10 }

def searchArgminBaseSpec : WrelaSpec := .pure searchArgminBasePureDef

/-- Exact monotone 4-axis v2 `CostBound` (`6*n + 3 ≤ 10*n + 10`) for `search_argmin_base.bin`. -/
def searchArgminBaseCostBound : CostBound where
  alu    := { linNum := 3, linDen := 1, logMul := 0, quadMul := 0, constVal := 3 }
  mem    := { linNum := 1, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 }
  branch := { linNum := 2, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 }
  mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 }

private theorem ule_refl (a : Word) : BitVec.ule a a = true := by simp [BitVec.ule]

private theorem ule_trans {a b c : Word} (hab : BitVec.ule a b = true) (hbc : BitVec.ule b c = true) :
    BitVec.ule a c = true := by simp only [BitVec.ule, decide_eq_true_eq] at *; omega

private theorem ule_of_ult {a b : Word} (h : BitVec.ult a b = true) : BitVec.ule a b = true := by
  simp only [BitVec.ult, BitVec.ule, decide_eq_true_eq] at *; omega

private theorem ule_of_not_ult {a b : Word} (h : BitVec.ult a b = false) : BitVec.ule b a = true := by
  simp only [BitVec.ult, BitVec.ule, decide_eq_false_iff_not, decide_eq_true_eq] at *; omega

private theorem ult_of_ult_ule {a b c : Word} (hab : BitVec.ult a b = true) (hbc : BitVec.ule b c = true) :
    BitVec.ult a c = true := by simp only [BitVec.ult, BitVec.ule, decide_eq_true_eq] at *; omega

private theorem epilogue_index_of_ptr (k : Nat) (hk : k ≤ MAX_ARRAY_LEN) :
    BitVec.ushiftRight ((IN_BASE + BitVec.ofNat 64 (8 * k)) - IN_BASE) 3 = BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  have hb : IN_BASE.toNat = 0x40000000 := rfl
  unfold MAX_ARRAY_LEN at hk
  have hsub : ((IN_BASE + BitVec.ofNat 64 (8 * k)) - IN_BASE).toNat = 8 * k := by
    have h1 := inBase_add_toNat (8 * k) (by omega)
    rw [BitVec.toNat_sub, h1]; omega
  change (((IN_BASE + BitVec.ofNat 64 (8 * k)) - IN_BASE) >>> 3).toNat = (BitVec.ofNat 64 k).toNat
  rw [BitVec.toNat_ushiftRight, hsub, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (by omega)]
  omega

private theorem isSeedWord_encode (i : Instr) (hv : i.validEncoding) :
    isSeedWord (encode i) = false := by
  unfold isSeedWord; rw [decode_encode i hv]

private theorem searchArgminV2Words_noSeed :
    ∀ w ∈ searchArgminBaseWords, isSeedWord w = false := by
  intro w hw
  simp only [searchArgminBaseWords, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact isSeedWord_encode (.LD   .x5  .x10 0#12)  trivial
  · exact isSeedWord_encode (.ADDI .x6  .x10 0#12)  trivial
  · exact isSeedWord_encode (.SLLI .x11 .x11 3#6)   trivial
  · exact isSeedWord_encode (.ADD  .x11 .x10 .x11)  trivial
  · exact isSeedWord_encode (.ADDI .x7  .x10 8#12)  trivial
  · exact isSeedWord_encode (.BGEU .x7  .x11 28#13) rfl
  · exact isSeedWord_encode (.LD   .x29 .x7  0#12)  trivial
  · exact isSeedWord_encode (.BGEU .x29 .x5  12#13) rfl
  · exact isSeedWord_encode (.ADDI .x5  .x29 0#12)  trivial
  · exact isSeedWord_encode (.ADDI .x6  .x7  0#12)  trivial
  · exact isSeedWord_encode (.ADDI .x7  .x7  8#12)  trivial
  · exact isSeedWord_encode (.BLTU .x7  .x11 8172#13) rfl
  · exact isSeedWord_encode (.SUB  .x10 .x6  .x10)  trivial
  · exact isSeedWord_encode (.SRLI .x10 .x10 3#6)   trivial
  · exact isSeedWord_encode (.JALR .x0  .x1  0#12)  trivial

/-- Genuine, complete, sorry-free v2 `TotalCorrect` proof for `search_argmin_base.bin`! -/
theorem searchArgminBase_totalCorrect :
    TotalCorrect searchArgminBaseSpec searchArgminBaseWords searchArgminBaseCostBound := by
  apply totalCorrectAtFrame_pure_of_noSeed (by decide) (by decide)
    (fun _ h => h.2.2.2.2.2.2.2.1) searchArgminV2Words_noSeed
  intro inp hdom
  rcases hdom with ⟨_, _, _, _, haLen, hsLen, hbounds, _, _⟩
  cases ha : inp.arrays with
  | nil => simp [ha, searchArgminBasePureDef] at haLen
  | cons xs rest =>
    cases rest with
    | cons _ _ => simp [ha, searchArgminBasePureDef] at haLen
    | nil =>
      cases hs : inp.scalars with
      | cons _ _ => simp [hs, searchArgminBasePureDef] at hsLen
      | nil =>
        have hb0 := hbounds 0 (by decide) (by simp [ha])
        simp only [ha, List.getElem_cons_zero, searchArgminBasePureDef] at hb0
        have h1len : 1 ≤ xs.length := by omega
        have hmax : xs.length ≤ MAX_ARRAY_LEN := by unfold MAX_ARRAY_LEN; omega
        have hinp : inp = { arrays := [xs], scalars := [] } := by cases inp; simp_all
        rw [hinp]
        have hcode0  := fetch_at searchArgminBaseWords 0  (.LD   .x5  .x10 0#12)  (by decide) (by decide)
        have hcode1  := fetch_at searchArgminBaseWords 1  (.ADDI .x6  .x10 0#12)  (by decide) (by decide)
        have hcode2  := fetch_at searchArgminBaseWords 2  (.SLLI .x11 .x11 3#6)   (by decide) (by decide)
        have hcode3  := fetch_at searchArgminBaseWords 3  (.ADD  .x11 .x10 .x11)  (by decide) (by decide)
        have hcode4  := fetch_at searchArgminBaseWords 4  (.ADDI .x7  .x10 8#12)  (by decide) (by decide)
        have hcode5  := fetch_at searchArgminBaseWords 5  (.BGEU .x7  .x11 28#13) (by decide) (by decide)
        have hcode6  := fetch_at searchArgminBaseWords 6  (.LD   .x29 .x7  0#12)  (by decide) (by decide)
        have hcode7  := fetch_at searchArgminBaseWords 7  (.BGEU .x29 .x5  12#13) (by decide) (by decide)
        have hcode8  := fetch_at searchArgminBaseWords 8  (.ADDI .x5  .x29 0#12)  (by decide) (by decide)
        have hcode9  := fetch_at searchArgminBaseWords 9  (.ADDI .x6  .x7  0#12)  (by decide) (by decide)
        have hcode10 := fetch_at searchArgminBaseWords 10 (.ADDI .x7  .x7  8#12)  (by decide) (by decide)
        have hcode11 := fetch_at searchArgminBaseWords 11 (.BLTU .x7  .x11 (BitVec.ofNat 13 (8192 - 20))) (by decide) (by decide)
        have hcode12 := fetch_at searchArgminBaseWords 12 (.SUB  .x10 .x6  .x10)  (by decide) (by decide)
        have hcode13 := fetch_at searchArgminBaseWords 13 (.SRLI .x10 .x10 3#6)   (by decide) (by decide)
        have hcode14 := fetch_at searchArgminBaseWords 14 (.JALR .x0  .x1  0#12)  (by decide) (by decide)
        -- Epilogue (idx 12..14)
        have hepi : ∀ (s : MachineState) (bi : Nat),
            s.code = loadWords CODE_BASE searchArgminBaseWords →
            s.pc = CODE_BASE + 48#64 →
            s.getReg .x1 = HALT_ADDR →
            s.getReg .x10 = IN_BASE →
            s.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * bi) →
            bi < xs.length →
            ∃ s', stepN 3 s = some s' ∧ s'.pc = HALT_ADDR ∧
              s'.getReg .x10 = BitVec.ofNat 64 bi ∧
              s'.cost = s.cost + { alu := 2, mem := 0, branch := 1, mulDiv := 0 } := by
          intro s bi hsc hpc hx1 hx10 hx6 hbi
          obtain ⟨s1, hs1, hp1', hcd1', _, hco1, hr1⟩ :=
            mk_step_reg (by decide) (step_SUB s .x10 .x6 .x10 (by rw [hsc, hpc]; exact hcode12))
          have hp1 : s1.pc = CODE_BASE + 52#64 := by rw [hp1', hpc]; rfl
          obtain ⟨s2, hs2, hp2', hcd2', _, hco2, hr2⟩ :=
            mk_step_reg (by decide) (step_SRLI s1 .x10 .x10 3#6 (by rw [hcd1', hsc, hp1]; exact hcode13))
          have hp2 : s2.pc = CODE_BASE + 56#64 := by rw [hp2', hp1]; rfl
          have hx1' : s2.getReg .x1 = HALT_ADDR := by simp [hr2, hr1, hx1]
          have hs3r := step_JALR s2 .x0 .x1 0#12 (by rw [hcd2', hcd1', hsc, hp2]; exact hcode14) (by rw [hx1']; rfl)
          simp only [MachineState.setReg_x0] at hs3r
          obtain ⟨s3, hs3, hp3', _, _, hco3, hr3⟩ := mk_step_pc hs3r
          refine ⟨s3, by rw [stepN_cons 2 s s1 hs1, stepN_cons 1 s1 s2 hs2, stepN_cons 0 s2 s3 hs3, stepN_zero],
            by rw [hp3', hx1']; rfl, ?_, by rw [hco3, hco2, hco1, CostVec.add_assoc, CostVec.add_assoc]; rfl⟩
          rw [hr3, hr2]; simp only [↓reduceIte]; rw [hr1]; simp only [↓reduceIte, hx6, hx10]
          exact epilogue_index_of_ptr bi (by omega)
        -- Loop induction (idx 6..11)
        have hloop : ∀ (rem : Nat) (s : MachineState) (k bi : Nat)
            (_hsum : k + rem = xs.length) (_h1r : 1 ≤ rem),
            s.code = loadWords CODE_BASE searchArgminBaseWords →
            s.mem = initMemWords IN_BASE xs →
            s.pc = CODE_BASE + 24#64 →
            s.getReg .x1 = HALT_ADDR →
            s.getReg .x10 = IN_BASE →
            s.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) →
            s.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * k) →
            (hbi : bi < k) →
            s.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * bi) →
            s.getReg .x5 = xs[bi]'(by omega) →
            (∀ (j : Nat) (hj : j < k), BitVec.ule (xs[bi]'(by omega)) (xs[j]'(by omega)) = true) →
            (∀ (j : Nat) (hj : j < bi), BitVec.ult (xs[bi]'(by omega)) (xs[j]'(by omega)) = true) →
            ∃ steps s', stepN steps s = some s' ∧
              s'.pc = CODE_BASE + 48#64 ∧
              s'.code = loadWords CODE_BASE searchArgminBaseWords ∧
              s'.getReg .x1 = HALT_ADDR ∧
              s'.getReg .x10 = IN_BASE ∧
              s'.cost.le (s.cost + { alu := 3 * rem, mem := rem, branch := 2 * rem, mulDiv := 0 }) ∧
              ∃ bi', ∃ hbi' : bi' < xs.length,
                s'.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * bi') ∧
                (∀ (j : Nat) (hj : j < xs.length), BitVec.ule (xs[bi']'hbi') (xs[j]'hj) = true) ∧
                (∀ (j : Nat) (hj : j < xs.length), j < bi' → BitVec.ult (xs[bi']'hbi') (xs[j]'hj) = true) := by
          intro rem
          induction rem with
          | zero => intro _ _ _ _ h1r; omega
          | succ rem' ih =>
            intro s k bi hsum _ hsc hsm hpc hx1 hx10 hx11 hx7 hbi hx6 hx5 hinv_le hinv_st
            have hk_lt : k < xs.length := by omega
            have hbi_lt : bi < xs.length := by omega
            obtain ⟨s1, hs1, hp1', hcd1', hm1', hco1, hr1⟩ :=
              mk_step_reg (by decide) (step_LD s .x29 .x7 0#12 (by rw [hsc, hpc]; exact hcode6)
                (by rw [hx7, add_zero_imm]; exact inBase_valid_dword k (by omega)))
            have hp1 : s1.pc = CODE_BASE + 28#64 := by rw [hp1', hpc]; rfl
            have hcd1 : s1.code = loadWords CODE_BASE searchArgminBaseWords := by rw [hcd1', hsc]
            have hm1 : s1.mem = initMemWords IN_BASE xs := by rw [hm1', hsm]
            have hx29 : s1.getReg .x29 = xs[k]'hk_lt := by
              rw [hr1]; simp only [↓reduceIte, hsm, hx7, add_zero_imm]
              exact readDword_initPureMem xs k hk_lt hmax
            have hx5_1 : s1.getReg .x5 = xs[bi]'hbi_lt := by simp [hr1, hx5]
            have hs2_raw := step_BGEU s1 .x29 .x5 12#13 (by rw [hcd1, hp1]; exact hcode7) (by decide) (fun _ => by rw [hp1]; rfl)
            have hs2_t : s1.pc + BitVec.signExtend 64 12#13 = CODE_BASE + 40#64 := by rw [hp1]; rfl
            have hs2_f : s1.pc + 4#64 = CODE_BASE + 32#64 := by rw [hp1]; rfl
            rw [hs2_t, hs2_f] at hs2_raw
            have hjoin : ∃ (st_mid : Nat) (s_skip : MachineState) (bi1 : Nat) (_hbi1 : bi1 < k + 1),
                stepN st_mid s = some s_skip ∧
                s_skip.pc = CODE_BASE + 40#64 ∧
                s_skip.code = loadWords CODE_BASE searchArgminBaseWords ∧
                s_skip.mem = initMemWords IN_BASE xs ∧
                s_skip.getReg .x1 = HALT_ADDR ∧ s_skip.getReg .x10 = IN_BASE ∧
                s_skip.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) ∧
                s_skip.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * k) ∧
                s_skip.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * bi1) ∧
                s_skip.getReg .x5 = xs[bi1]'(by omega) ∧
                s_skip.cost.le (s.cost + { alu := 2, mem := 1, branch := 1, mulDiv := 0 }) ∧
                (∀ (j : Nat) (hj : j < k + 1), BitVec.ule (xs[bi1]'(by omega)) (xs[j]'(by omega)) = true) ∧
                (∀ (j : Nat) (hj : j < bi1), BitVec.ult (xs[bi1]'(by omega)) (xs[j]'(by omega)) = true) := by
              cases hcond : (!BitVec.ult (xs[k]'hk_lt) (xs[bi]'hbi_lt)) with
              | true =>
                rw [hx29, hx5_1, hcond] at hs2_raw; simp only [↓reduceIte] at hs2_raw
                obtain ⟨s2, hs2, hp2', hcd2', hm2', hco2, hr2⟩ := mk_step_pc hs2_raw
                refine ⟨2, s2, bi, by omega, by rw [stepN_cons 1 s s1 hs1, stepN_cons 0 s1 s2 hs2, stepN_zero],
                  hp2', by rw [hcd2', hcd1], by rw [hm2', hm1],
                  by simp [hr2, hr1, hx1], by simp [hr2, hr1, hx10],
                  by simp [hr2, hr1, hx11], by simp [hr2, hr1, hx7],
                  by simp [hr2, hr1, hx6], by simp [hr2, hx5_1],
                  by rw [hco2, hco1]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega, ?_, hinv_st⟩
                intro j hj
                by_cases hjk : j < k
                · exact hinv_le j hjk
                · have hjeq : j = k := by omega
                  subst hjeq
                  simp only [Bool.not_eq_true'] at hcond
                  exact ule_of_not_ult hcond
              | false =>
                rw [hx29, hx5_1, hcond] at hs2_raw; simp only [Bool.false_eq_true, ↓reduceIte] at hs2_raw
                obtain ⟨s2, hs2, hp2', hcd2', hm2', hco2, hr2⟩ := mk_step_pc hs2_raw
                have hcd2 : s2.code = loadWords CODE_BASE searchArgminBaseWords := by rw [hcd2', hcd1]
                obtain ⟨s3, hs3, hp3', hcd3', hm3', hco3, hr3⟩ :=
                  mk_step_reg (by decide) (step_ADDI s2 .x5 .x29 0#12 (by rw [hcd2, hp2']; exact hcode8))
                have hp3 : s3.pc = CODE_BASE + 36#64 := by rw [hp3', hp2']; rfl
                have hcd3 : s3.code = loadWords CODE_BASE searchArgminBaseWords := by rw [hcd3', hcd2]
                obtain ⟨s4, hs4, hp4', hcd4', hm4', hco4, hr4⟩ :=
                  mk_step_reg (by decide) (step_ADDI s3 .x6 .x7 0#12 (by rw [hcd3, hp3]; exact hcode9))
                have hst_cur : BitVec.ult (xs[k]'hk_lt) (xs[bi]'hbi_lt) = true := by
                  simp only [Bool.not_eq_false'] at hcond; exact hcond
                refine ⟨4, s4, k, by omega,
                  by rw [stepN_cons 3 s s1 hs1, stepN_cons 2 s1 s2 hs2, stepN_cons 1 s2 s3 hs3, stepN_cons 0 s3 s4 hs4, stepN_zero],
                  by rw [hp4', hp3]; rfl, by rw [hcd4', hcd3], by rw [hm4', hm3', hm2', hm1],
                  by simp [hr4, hr3, hr2, hr1, hx1], by simp [hr4, hr3, hr2, hr1, hx10],
                  by simp [hr4, hr3, hr2, hr1, hx11], by simp [hr4, hr3, hr2, hr1, hx7],
                  by simp [hr4, hr3, hr2, hr1, hx7], by simp [hr4, hr3, hr2, hx29],
                  by rw [hco4, hco3, hco2, hco1]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega, ?_, ?_⟩
                · intro j hj
                  by_cases hjk : j < k
                  · exact ule_trans (ule_of_ult hst_cur) (hinv_le j hjk)
                  · have hjeq : j = k := by omega
                    subst hjeq; exact ule_refl _
                · intro j hj; exact ult_of_ult_ule hst_cur (hinv_le j hj)
            obtain ⟨st_mid, s_skip, bi1, hbi1, hrun_mid, hsk_pc, hsk_code, hsk_mem, hsk_x1, hsk_x10,
                    hsk_x11, hsk_x7, hsk_x6, hsk_x5, hsk_cost, hinv1_le, hinv1_st⟩ := hjoin
            obtain ⟨s_inc, hs_inc, hp_inc', hcd_inc', hm_inc', hco_inc, hr_inc⟩ :=
              mk_step_reg (by decide) (step_ADDI s_skip .x7 .x7 8#12 (by rw [hsk_code, hsk_pc]; exact hcode10))
            have hp_inc : s_inc.pc = CODE_BASE + 44#64 := by rw [hp_inc', hsk_pc]; rfl
            have hcd_inc : s_inc.code = loadWords CODE_BASE searchArgminBaseWords := by rw [hcd_inc', hsk_code]
            have hx7_inc : s_inc.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * (k + 1)) := by
              rw [hr_inc]; simp only [↓reduceIte, hsk_x7]
              exact addr_add_8 IN_BASE k (by have : IN_BASE.toNat = 0x40000000 := rfl; unfold MAX_ARRAY_LEN at hmax; omega)
            have hx11_inc : s_inc.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) := by
              simp [hr_inc, hsk_x11]
            obtain ⟨s_br, hs_br, hp_br', hcd_br', hm_br', hco_br, hr_br⟩ := mk_step_pc
              (step_BLTU s_inc .x7 .x11 (BitVec.ofNat 13 (8192 - 20)) (by rw [hcd_inc, hp_inc]; exact hcode11)
                (by decide) (fun _ => by rw [hp_inc]; rfl))
            have hult_br : BitVec.ult (s_inc.getReg .x7) (s_inc.getReg .x11) = decide (k + 1 < xs.length) := by
              rw [hx7_inc, hx11_inc]
              exact ptr_ult_iff IN_BASE (k + 1) xs.length (by have : IN_BASE.toNat = 0x40000000 := rfl; unfold MAX_ARRAY_LEN at hmax; omega)
            have hrun_iter : stepN (st_mid + 2) s = some s_br :=
              stepN_trans hrun_mid (by rw [stepN_cons 1 s_skip s_inc hs_inc, stepN_cons 0 s_inc s_br hs_br, stepN_zero])
            have hcost_br : s_br.cost.le (s.cost + { alu := 3, mem := 1, branch := 2, mulDiv := 0 }) := by
              rw [hco_br, hco_inc]; obtain ⟨ha, hm, hb, hd⟩ := hsk_cost
              refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha hm hb hd ⊢ <;> omega
            cases rem' with
            | zero =>
              have hnotlt : ¬ (k + 1 < xs.length) := by omega
              refine ⟨st_mid + 2, s_br, hrun_iter,
                by rw [hp_br', hult_br, decide_eq_false hnotlt]; simp only [Bool.false_eq_true, ↓reduceIte, hp_inc]; rfl,
                by rw [hcd_br', hcd_inc], by simp [hr_br, hr_inc, hsk_x1], by simp [hr_br, hr_inc, hsk_x10],
                by obtain ⟨ha, hm, hb, hd⟩ := hcost_br; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha hm hb hd ⊢ <;> omega,
                bi1, by omega, by simp [hr_br, hr_inc, hsk_x6], fun j hj => hinv1_le j (by omega),
                fun j _ hlt => hinv1_st j hlt⟩
            | succ rem'' =>
              have hlt_rem : k + 1 < xs.length := by omega
              obtain ⟨st_rest, s_end, hrun_rest, hend_pc, hend_code, hend_x1, hend_x10, hend_cost, bi', hbi', hend_x6, hend_le, hend_st⟩ :=
                ih s_br (k + 1) bi1 (by omega) (by omega) (by rw [hcd_br', hcd_inc]) (by rw [hm_br', hm_inc', hsk_mem])
                  (by rw [hp_br', hult_br, decide_eq_true hlt_rem]; simp only [↓reduceIte, hp_inc]; rfl)
                  (by simp [hr_br, hr_inc, hsk_x1]) (by simp [hr_br, hr_inc, hsk_x10])
                  (by rw [hr_br, hx11_inc]) (by rw [hr_br, hx7_inc]) hbi1
                  (by simp [hr_br, hr_inc, hsk_x6]) (by simp [hr_br, hr_inc, hsk_x5]) hinv1_le hinv1_st
              refine ⟨(st_mid + 2) + st_rest, s_end, stepN_trans hrun_iter hrun_rest,
                hend_pc, hend_code, hend_x1, hend_x10, ?_, bi', hbi', hend_x6, hend_le, hend_st⟩
              obtain ⟨ha1, hm1, hb1, hd1⟩ := hcost_br; obtain ⟨ha2, hm2, hb2, hd2⟩ := hend_cost
              refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv, Nat.mul_add, Nat.mul_one] at ha1 hm1 hb1 hd1 ha2 hm2 hb2 hd2 ⊢ <;> omega
        -- Prologue (idx 0..5)
        let s0 := initPureState searchArgminBaseWords { arrays := [xs], scalars := [] }
        obtain ⟨p1, hp0, hp1', hcd1', hm1', hco1, hr1⟩ := mk_step_reg (by decide)
          (step_LD s0 .x5 .x10 0#12 (by simp only [s0, initPureState_code, initPureState_pc]; exact hcode0)
            (by simp only [s0, initPureState_x10, add_zero_imm]; exact inBase_valid_dword 0 (by unfold MAX_ARRAY_LEN; omega)))
        have hp1 : p1.pc = CODE_BASE + 4#64 := by rw [hp1']; rfl
        have hcd1 : p1.code = loadWords CODE_BASE searchArgminBaseWords := by rw [hcd1']; rfl
        obtain ⟨p2, hp1s, hp2', hcd2', hm2', hco2, hr2⟩ := mk_step_reg (by decide) (step_ADDI p1 .x6 .x10 0#12 (by rw [hcd1, hp1]; exact hcode1))
        have hp2 : p2.pc = CODE_BASE + 8#64 := by rw [hp2', hp1]; rfl
        have hcd2 : p2.code = loadWords CODE_BASE searchArgminBaseWords := by rw [hcd2', hcd1]
        obtain ⟨p3, hp2s, hp3', hcd3', hm3', hco3, hr3⟩ := mk_step_reg (by decide) (step_SLLI p2 .x11 .x11 3#6 (by rw [hcd2, hp2]; exact hcode2))
        have hp3 : p3.pc = CODE_BASE + 12#64 := by rw [hp3', hp2]; rfl
        have hcd3 : p3.code = loadWords CODE_BASE searchArgminBaseWords := by rw [hcd3', hcd2]
        obtain ⟨p4, hp3s, hp4', hcd4', hm4', hco4, hr4⟩ := mk_step_reg (by decide) (step_ADD p3 .x11 .x10 .x11 (by rw [hcd3, hp3]; exact hcode3))
        have hp4 : p4.pc = CODE_BASE + 16#64 := by rw [hp4', hp3]; rfl
        have hcd4 : p4.code = loadWords CODE_BASE searchArgminBaseWords := by rw [hcd4', hcd3]
        obtain ⟨p5, hp4s, hp5', hcd5', hm5', hco5, hr5⟩ := mk_step_reg (by decide) (step_ADDI p4 .x7 .x10 8#12 (by rw [hcd4, hp4]; exact hcode4))
        have hp5 : p5.pc = CODE_BASE + 20#64 := by rw [hp5', hp4]; rfl
        have hcd5 : p5.code = loadWords CODE_BASE searchArgminBaseWords := by rw [hcd5', hcd4]
        obtain ⟨p6, hp5s, hp6', hcd6', hm6', hco6, hr6⟩ := mk_step_pc
          (step_BGEU p5 .x7 .x11 28#13 (by rw [hcd5, hp5]; exact hcode5) (by decide) (fun _ => by rw [hp5]; rfl))
        have hproRun : stepN 6 s0 = some p6 := by
          rw [stepN_cons 5 s0 p1 hp0, stepN_cons 4 p1 p2 hp1s, stepN_cons 3 p2 p3 hp2s,
              stepN_cons 2 p3 p4 hp3s, stepN_cons 1 p4 p5 hp4s, stepN_cons 0 p5 p6 hp5s, stepN_zero]
        have hproCost : p6.cost = { alu := 4, mem := 1, branch := 1, mulDiv := 0 } := by
          rw [hco6, hco5, hco4, hco3, hco2, hco1]; rfl
        have hx11_p3 : p3.getReg .x11 = BitVec.ofNat 64 (8 * xs.length) := by
          rw [hr3]; simp only [↓reduceIte, hr2, hr1, s0, initPureState_x11, pureMetaArgs]
          simp only [List.map_cons, List.map_nil, List.append_nil, List.getD_cons_zero]
          exact sll3_mul8 xs.length hmax
        have hx11_p5 : p5.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) := by
          rw [hr5]; simp only [reduceCtorEq, ↓reduceIte]
          rw [hr4]; simp only [↓reduceIte, hx11_p3, hr3, reduceCtorEq, hr2, hr1, s0, initPureState_x10]
        have hx7_p5 : p5.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * 1) := by
          rw [hr5]; simp only [↓reduceIte, hr4, hr3, hr2, hr1, s0, initPureState_x10]; rfl
        have hproUlt : BitVec.ult (p5.getReg .x7) (p5.getReg .x11) = decide (1 < xs.length) := by
          rw [hx7_p5, hx11_p5]
          exact ptr_ult_iff IN_BASE 1 xs.length (by have : IN_BASE.toNat = 0x40000000 := rfl; unfold MAX_ARRAY_LEN at hmax; omega)
        have hres : ∃ steps s_fin, stepN steps s0 = some s_fin ∧ s_fin.pc = HALT_ADDR ∧
            s_fin.cost.le (searchArgminBaseCostBound.eval (pureInputSize [xs])) ∧
            ∃ hb : (s_fin.getReg .x10).toNat < xs.length,
              (∀ (j : Nat) (hj : j < xs.length), BitVec.ule (xs[(s_fin.getReg .x10).toNat]'hb) (xs[j]'hj) = true) ∧
              (∀ (j : Nat) (hj : j < xs.length), j < (s_fin.getReg .x10).toNat →
                BitVec.ult (xs[(s_fin.getReg .x10).toNat]'hb) (xs[j]'hj) = true) := by
          by_cases hlen1 : xs.length = 1
          · have hnotlt : ¬ (1 < xs.length) := by omega
            have hpc6 : p6.pc = CODE_BASE + 48#64 := by
              rw [hp6', hproUlt, decide_eq_false hnotlt]; simp [hp5]; rfl
            obtain ⟨sf, hrE, hpE, hx10E, hcoE⟩ := hepi p6 0 (by rw [hcd6', hcd5]) hpc6
              (by simp [hr6, hr5, hr4, hr3, hr2, hr1, s0]) (by simp [hr6, hr5, hr4, hr3, hr2, hr1, s0])
              (by simp [hr6, hr5, hr4, hr3, hr2, hr1, s0]) (by omega)
            refine ⟨9, sf, stepN_trans hproRun hrE, hpE, ?_, by rw [hx10E]; simp; omega, ?_, ?_⟩
            · rw [hcoE, hproCost]
              simp only [searchArgminBaseCostBound, CostBound.eval, AxisBound.eval, pureInputSize,
                         Nat.add_zero, ceilDiv, hlen1]
              refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
            · intro j hj
              have hj0 : j = 0 := by omega
              have hx0 : (sf.getReg .x10).toNat = 0 := by rw [hx10E]; rfl
              simp only [hx0, hj0]; exact ule_refl _
            · intro j hj hlt; rw [hx10E] at hlt; simp at hlt
          · have hlt1 : 1 < xs.length := by omega
            have hpc6 : p6.pc = CODE_BASE + 24#64 := by
              rw [hp6', hproUlt, decide_eq_true hlt1]; simp [hp5]; rfl
            have hx5_p6 : p6.getReg .x5 = xs[0]'(by omega) := by
              rw [hr6]; simp only [hr5, hr4, hr3, hr2, reduceCtorEq, ↓reduceIte]
              rw [hr1]; simp only [↓reduceIte, s0, initPureState_mem, initPureState_x10, add_zero_imm,
                         List.flatten_cons, List.flatten_nil, List.append_nil]
              have h0 := readDword_initPureMem xs 0 (by omega) hmax
              simp only [Nat.mul_zero, BitVec.add_zero] at h0
              exact h0
            obtain ⟨stL, sM, hrL, hpM, hcM, hx1M, hx10M, hcoM, bi', hbi', hx6M, hleM, hstM⟩ :=
              hloop (xs.length - 1) p6 1 0 (by omega) (by omega)
                (by rw [hcd6', hcd5]) (by rw [hm6', hm5', hm4', hm3', hm2', hm1']; simp [s0]) hpc6
                (by simp [hr6, hr5, hr4, hr3, hr2, hr1, s0])
                (by simp [hr6, hr5, hr4, hr3, hr2, hr1, s0])
                (by rw [hr6, hx11_p5]) (by rw [hr6, hx7_p5]) (by decide)
                (by simp [hr6, hr5, hr4, hr3, hr2, hr1, s0]) hx5_p6
                (fun j hj => by
                  have hj0 : j = 0 := by omega
                  simp only [hj0]; exact ule_refl _)
                (fun j hj => by omega)
            obtain ⟨sf, hrE, hpE, hx10E, hcoE⟩ := hepi sM bi' hcM hpM hx1M hx10M hx6M hbi'
            have hx10Nat : (sf.getReg .x10).toNat = bi' := by
              rw [hx10E]; exact bv64_toNat_ofNat_lt bi' (by unfold MAX_ARRAY_LEN at hmax; omega)
            refine ⟨(6 + stL) + 3, sf, stepN_trans (stepN_trans hproRun hrL) hrE, hpE, ?_,
              by rw [hx10Nat]; exact hbi',
              fun j hj => by simp only [hx10Nat]; exact hleM j hj,
              fun j hj hlt => by simp only [hx10Nat] at hlt ⊢; exact hstM j hj hlt⟩
            rw [hcoE]
            obtain ⟨ha, hm, hb, hd⟩ := hcoM
            rw [hproCost] at ha hm hb hd
            unfold CostVec.le
            simp only [searchArgminBaseCostBound, CostBound.eval, AxisBound.eval, pureInputSize,
                       Nat.add_zero,
                       ceilDiv, beq_iff_eq, Nat.one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.div_one,
                       CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv,
                       Nat.zero_mul] at ha hm hb hd ⊢
            have hm3 : 3 * (xs.length - 1) + 3 = 3 * xs.length := by omega
            have hm2 : 2 * (xs.length - 1) + 2 = 2 * xs.length := by omega
            exact ⟨by omega, by omega, by omega, by omega⟩
        obtain ⟨steps, s_fin, hrun, hpc, hcost, hb, hle, hst⟩ := hres
        refine ⟨steps, s_fin, hrun, hpc, hcost, ?_⟩
        unfold denotePureValid searchArgminBasePureDef
        dsimp only
        refine ⟨rfl, ⟨rfl, ?_⟩, ?_⟩
        · intro p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl
          · simp only [Bool.false_eq_true, ↓reduceIte, evalPred, evalExpr, evalCmp, EvalEnv.ofPure, List.getD_cons_zero]
            unfold BitVec.ult
            rw [bv64_toNat_ofNat_lt xs.length (by unfold MAX_ARRAY_LEN at hmax; omega)]
            exact decide_eq_true hb
          · intro j _ hjlt
            simp only [Bool.false_eq_true, ↓reduceIte, evalExpr, EvalEnv.ofPure, List.getD_cons_zero] at hjlt
            rw [bv64_toNat_ofNat_lt xs.length (by unfold MAX_ARRAY_LEN at hmax; omega)] at hjlt
            simp only [Bool.false_eq_true, ↓reduceIte, evalPred, evalExpr, evalCmp, EvalEnv.ofPure, EvalEnv.pushBVar, List.getD_cons_zero]
            rw [bv64_toNat_ofNat_lt j (by unfold MAX_ARRAY_LEN at hmax; omega),
                List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb, Option.getD_some,
                List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjlt, Option.getD_some]
            exact hle j hjlt
        · intro v hv hens
          simp only [Bool.false_eq_true, ↓reduceIte, List.headD_cons] at hv
          have hvlt : v.toNat < xs.length := by omega
          have h2 := hens.2 (.forallR (.lit 0#64) (.arrLen 0) (.cmp .le (.arrElem 0 (.outWord 0)) (.arrElem 0 (.bvar 0)))) (by simp)
          have hbi_ev := h2 (s_fin.getReg .x10).toNat (Nat.zero_le _) (by
            simp only [evalExpr, EvalEnv.ofPure, List.getD_cons_zero]
            rw [bv64_toNat_ofNat_lt xs.length (by unfold MAX_ARRAY_LEN at hmax; omega)]; exact hb)
          simp only [evalPred, evalExpr, evalCmp, EvalEnv.ofPure, EvalEnv.pushBVar, List.getD_cons_zero] at hbi_ev
          rw [bv64_toNat_ofNat_lt _ (by unfold MAX_ARRAY_LEN at hmax; omega),
              List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hvlt, Option.getD_some,
              List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb, Option.getD_some] at hbi_ev
          have hstrict := hst v.toNat hvlt hv
          simp only [BitVec.ule, BitVec.ult, decide_eq_true_eq] at hbi_ev hstrict
          omega

/-- v2 `WithinBudget` proof: `6*n + 3 ≤ 10*n + 10` for all `1 ≤ n ≤ 1024`. -/
theorem searchArgminBase_withinBudget :
    WithinBudget searchArgminBaseSpec searchArgminBaseCostBound := by
  refine ⟨by decide, by decide, fun n hmin hmax => ?_⟩
  simp only [CostBound.totalSteps, CostBound.eval, CostVec.total, AxisBound.eval,
             BudgetExpr.eval, searchArgminBaseCostBound, searchArgminBasePureDef,
             ceilDiv, beq_iff_eq, Nat.one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.div_one]
  omega

/-- v2 inherent `NonVacuous` witness for `search_argmin`. -/
theorem searchArgminBase_nonVacuous : NonVacuous searchArgminBaseSpec := by
  refine ⟨⟨{ arrays := [[0#64]], scalars := [] }, ?_⟩, ?_⟩
  · refine ⟨by decide, by decide, fun _ => rfl, by decide, rfl, rfl, ?_, by decide, ?_⟩
    · intro i hi ha; simp [searchArgminBasePureDef] at hi; subst hi; simp [searchArgminBasePureDef, MAX_ARRAY_LEN]
    · intro p hp; cases hp
  · intro inp hdom
    let n := (inp.arrays.getD 0 []).length
    refine ⟨[BitVec.ofNat 64 n], rfl, fun hbad => ?_⟩
    have hlt := hbad.2.1.2 (.cmp .lt (.outWord 0) (.arrLen 0)) (by simp [searchArgminBasePureDef])
    simp only [evalPred, evalExpr, evalCmp, EvalEnv.ofPure, List.getD_cons_zero, BitVec.ult, decide_eq_true_eq] at hlt
    exact Nat.lt_irrefl _ hlt

/-- **Conservative v2 → v3 Receipt Lift (`WrelaCore.Constitution.Lift.totalCorrect_lift`):**
    lifts the genuine v2 `search_argmin` RV64IM binary receipt directly into `TotalCorrectLifted`
    without re-proving the binary! -/
theorem searchArgminBase_lifted_to_ext :
    TotalCorrectLifted (liftBaseSpec searchArgminBaseSpec) searchArgminBaseWords searchArgminBaseCostBound :=
  totalCorrect_lift searchArgminBaseSpec searchArgminBaseWords searchArgminBaseCostBound
    searchArgminBase_totalCorrect

end ExtendedProofs.LiftReceipt
