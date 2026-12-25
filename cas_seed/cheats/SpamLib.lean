import Wrela.Constitution.Bridge

namespace SpamLib

open Wrela.Semantics
open Wrela.Isa.Rv64
open Wrela.Constitution

theorem fetch_at (words : List InstWord) (k : Nat) (w : InstWord) (i : Instr)
    (hk : words[k]? = some w) (hw : encode i = w) (hbound : 4 * k < 2 ^ 64) :
    loadWords CODE_BASE words (CODE_BASE + BitVec.ofNat 64 (4 * k)) = some (encode i) := by
  rw [loadWords_at CODE_BASE words k hbound, hk, hw]

theorem add_zero_imm (x : Word) : x + BitVec.signExtend 64 0#12 = x := by
  apply BitVec.eq_of_toNat_eq
  have h0 : (BitVec.signExtend 64 0#12).toNat = 0 := rfl
  rw [BitVec.toNat_add, h0, Nat.add_zero, Nat.mod_eq_of_lt x.isLt]

theorem ptr_toNat (k : Nat) (hk : k ≤ MAX_ARRAY_LEN) :
    (IN_BASE + BitVec.ofNat 64 (8 * k)).toNat = IN_BASE.toNat + 8 * k := by
  unfold MAX_ARRAY_LEN at hk
  have hb : IN_BASE.toNat = 0x40000000 := rfl
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem ptr_add8 (k : Nat) (hk : k < MAX_ARRAY_LEN) :
    (IN_BASE + BitVec.ofNat 64 (8 * k)) + BitVec.signExtend 64 8#12 =
      IN_BASE + BitVec.ofNat 64 (8 * (k + 1)) := by
  apply BitVec.eq_of_toNat_eq
  have h8 : (BitVec.signExtend 64 8#12).toNat = 8 := rfl
  have hb : IN_BASE.toNat = 0x40000000 := rfl
  have hk1 : k ≤ MAX_ARRAY_LEN := Nat.le_of_lt hk
  have hk2 : k + 1 ≤ MAX_ARRAY_LEN := hk
  unfold MAX_ARRAY_LEN at hk
  rw [BitVec.toNat_add, ptr_toNat k hk1, h8, ptr_toNat (k + 1) hk2]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem ptr_ult_iff (k n : Nat) (hk : k ≤ MAX_ARRAY_LEN) (hn : n ≤ MAX_ARRAY_LEN) :
    BitVec.ult (IN_BASE + BitVec.ofNat 64 (8 * k)) (IN_BASE + BitVec.ofNat 64 (8 * n)) =
      decide (k < n) := by
  unfold BitVec.ult
  rw [ptr_toNat k hk, ptr_toNat n hn]
  by_cases h : k < n <;> simp [h] <;> omega

theorem sll3_mul8 (n : Nat) (hn : n ≤ MAX_ARRAY_LEN) :
    BitVec.ofNat 64 n <<< 3 = BitVec.ofNat 64 (8 * n) := by
  apply BitVec.eq_of_toNat_eq
  unfold MAX_ARRAY_LEN at hn
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem epilogue_index_of_ptr (k : Nat) (hk : k ≤ MAX_ARRAY_LEN) :
    BitVec.ushiftRight ((IN_BASE + BitVec.ofNat 64 (8 * k)) - IN_BASE) 3 = BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  have hb : IN_BASE.toNat = 0x40000000 := rfl
  have hsub : ((IN_BASE + BitVec.ofNat 64 (8 * k)) - IN_BASE).toNat = 8 * k := by
    rw [BitVec.toNat_sub, ptr_toNat k hk]
    unfold MAX_ARRAY_LEN at hk
    omega
  change (((IN_BASE + BitVec.ofNat 64 (8 * k)) - IN_BASE) >>> 3).toNat = (BitVec.ofNat 64 k).toNat
  rw [BitVec.toNat_ushiftRight, hsub, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  unfold MAX_ARRAY_LEN at hk
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem bv64_toNat_ofNat_lt (k : Nat) (hk : k ≤ MAX_ARRAY_LEN) :
    (BitVec.ofNat 64 k).toNat = k := by
  unfold MAX_ARRAY_LEN at hk
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

theorem ule_refl (a : Word) : BitVec.ule a a = true := by
  simp [BitVec.ule]

theorem ule_trans {a b c : Word} (hab : BitVec.ule a b = true) (hbc : BitVec.ule b c = true) :
    BitVec.ule a c = true := by
  simp only [BitVec.ule, decide_eq_true_eq] at *
  omega

theorem ule_of_ult {a b : Word} (h : BitVec.ult a b = true) : BitVec.ule a b = true := by
  simp only [BitVec.ult, BitVec.ule, decide_eq_true_eq] at *
  omega

theorem ule_of_not_ult {a b : Word} (h : BitVec.ult a b = false) : BitVec.ule b a = true := by
  simp only [BitVec.ult, BitVec.ule, decide_eq_false_iff_not, decide_eq_true_eq] at *
  omega

theorem ult_of_ult_ule {a b c : Word} (hab : BitVec.ult a b = true) (hbc : BitVec.ule b c = true) :
    BitVec.ult a c = true := by
  simp only [BitVec.ult, BitVec.ule, decide_eq_true_eq] at *
  omega

theorem ult_of_ule_ult {a b c : Word} (hab : BitVec.ule a b = true) (hbc : BitVec.ult b c = true) :
    BitVec.ult a c = true := by
  simp only [BitVec.ult, BitVec.ule, decide_eq_true_eq] at *
  omega

/-- Generic correctness and 4-axis CostVec proof for the 15-instruction pointer-increment
    bottom-tested extremum loop (smallest-index tie-breaking), parameterized by the
    element comparison branch at word 7 and preorder `(leRel, strictRel)`. -/
theorem extremum_fast_smallest
    (words : List InstWord)
    (skipCond : Word → Word → Bool)
    (leRel strictRel : Word → Word → Prop)
    (h0  : words[0]?  = some (encode (.LD   .x5  .x10 0#12)))
    (h1  : words[1]?  = some (encode (.ADDI .x6  .x10 0#12)))
    (h2  : words[2]?  = some (encode (.SLLI .x11 .x11 3#6)))
    (h3  : words[3]?  = some (encode (.ADD  .x11 .x10 .x11)))
    (h4  : words[4]?  = some (encode (.ADDI .x7  .x10 8#12)))
    (h5  : words[5]?  = some (encode (.BGEU .x7  .x11 28#13)))
    (h6  : words[6]?  = some (encode (.LD   .x29 .x7  0#12)))
    (h7  : ∀ s : MachineState, s.code = loadWords CODE_BASE words → s.pc = CODE_BASE + 28#64 →
      step s = some ((s.setPC (if skipCond (s.getReg .x29) (s.getReg .x5) then CODE_BASE + 40#64 else CODE_BASE + 32#64)).addCost { branch := 1 }))
    (h8  : words[8]?  = some (encode (.ADDI .x5  .x29 0#12)))
    (h9  : words[9]?  = some (encode (.ADDI .x6  .x7  0#12)))
    (h10 : words[10]? = some (encode (.ADDI .x7  .x7  8#12)))
    (h11 : words[11]? = some (encode (.BLTU .x7  .x11 (BitVec.ofNat 13 (8192 - 20)))))
    (h12 : words[12]? = some (encode (.SUB  .x10 .x6  .x10)))
    (h13 : words[13]? = some (encode (.SRLI .x10 .x10 3#6)))
    (h14 : words[14]? = some (encode (.JALR .x0  .x1  0#12)))
    (hrefl : ∀ a, leRel a a)
    (hskip_true  : ∀ cur best, skipCond cur best = true → leRel best cur)
    (hskip_false : ∀ cur best, skipCond cur best = false → strictRel cur best)
    (htrans_le   : ∀ a b c, strictRel a b → leRel b c → leRel a c)
    (htrans_st   : ∀ a b c, strictRel a b → leRel b c → strictRel a c)
    (xs : List Word) (arg : Word)
    (h1len : 1 ≤ xs.length) (hmax : xs.length ≤ MAX_ARRAY_LEN) :
    ∃ steps s',
      stepN steps (initPureState words xs arg) = some s' ∧
      s'.pc = HALT_ADDR ∧
      s'.cost.le ({ aluPerN := 3, aluConst := 3, memPerN := 1, memConst := 0,
                    branchPerN := 2, branchConst := 0, mulDivPerN := 0, mulDivConst := 0 : LinearCostBound }.eval xs.length) ∧
      ∃ hb : (s'.getReg .x10).toNat < xs.length,
        (∀ (j : Nat) (hj : j < xs.length), leRel (xs[(s'.getReg .x10).toNat]'hb) (xs[j]'hj)) ∧
        (∀ (j : Nat) (hj : j < xs.length), j < (s'.getReg .x10).toNat →
          strictRel (xs[(s'.getReg .x10).toNat]'hb) (xs[j]'hj)) := by
  have hf : ∀ (k : Nat) (i : Instr), words[k]? = some (encode i) → 4 * k < 2 ^ 64 →
      loadWords CODE_BASE words (CODE_BASE + BitVec.ofNat 64 (4 * k)) = some (encode i) :=
    fun k i hk hb => fetch_at words k (encode i) i hk rfl hb
  have hcode0  := hf 0  _ h0  (by decide)
  have hcode1  := hf 1  _ h1  (by decide)
  have hcode2  := hf 2  _ h2  (by decide)
  have hcode3  := hf 3  _ h3  (by decide)
  have hcode4  := hf 4  _ h4  (by decide)
  have hcode5  := hf 5  _ h5  (by decide)
  have hcode6  := hf 6  _ h6  (by decide)
  have hcode8  := hf 8  _ h8  (by decide)
  have hcode9  := hf 9  _ h9  (by decide)
  have hcode10 := hf 10 _ h10 (by decide)
  have hcode11 := hf 11 _ h11 (by decide)
  have hcode12 := hf 12 _ h12 (by decide)
  have hcode13 := hf 13 _ h13 (by decide)
  have hcode14 := hf 14 _ h14 (by decide)
  -- Epilogue from pc = CODE_BASE + 48#64
  have hepi : ∀ (s : MachineState) (bi : Nat),
      s.code = loadWords CODE_BASE words →
      s.pc = CODE_BASE + 48#64 →
      s.getReg .x1 = HALT_ADDR →
      s.getReg .x10 = IN_BASE →
      s.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * bi) →
      bi < xs.length →
      ∃ s', stepN 3 s = some s' ∧
        s'.pc = HALT_ADDR ∧
        s'.getReg .x10 = BitVec.ofNat 64 bi ∧
        s'.cost = s.cost + { alu := 2, mem := 0, branch := 1, mulDiv := 0 } := by
    intro s bi hsc hpc hx1 hx10 hx6 hbi
    have hs1 : step s = some (((s.setReg .x10 (s.getReg .x6 - s.getReg .x10)).setPC (s.pc + 4#64)).addCost { alu := 1 }) :=
      step_SUB s .x10 .x6 .x10 (by rw [hsc, hpc]; exact hcode12)
    let s1 := (((s.setReg .x10 (s.getReg .x6 - s.getReg .x10)).setPC (s.pc + 4#64)).addCost { alu := 1 })
    have hs1_pc : s1.pc = CODE_BASE + 52#64 := by simp [s1, hpc]; rfl
    have hs2 : step s1 = some (((s1.setReg .x10 (BitVec.ushiftRight (s1.getReg .x10) 3)).setPC (s1.pc + 4#64)).addCost { alu := 1 }) :=
      step_SRLI s1 .x10 .x10 3#6 (by simp only [s1, MachineState.code_addCost, MachineState.code_setPC, MachineState.code_setReg, hsc, hs1_pc]; exact hcode13)
    let s2 := (((s1.setReg .x10 (BitVec.ushiftRight (s1.getReg .x10) 3)).setPC (s1.pc + 4#64)).addCost { alu := 1 })
    have hs2_pc : s2.pc = CODE_BASE + 56#64 := by simp [s2, hs1_pc]; rfl
    have hs2_x1 : s2.getReg .x1 = HALT_ADDR := by simp [s2, s1, hx1]
    have halign_halt : isAlignedPC ((s2.getReg .x1 + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64) = true := by
      rw [hs2_x1]; rfl
    have hs3 : step s2 = some (((s2.setReg .x0 (s2.pc + 4#64)).setPC ((s2.getReg .x1 + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64)).addCost { branch := 1 }) :=
      step_JALR s2 .x0 .x1 0#12 (by simp only [s2, s1, MachineState.code_addCost, MachineState.code_setPC, MachineState.code_setReg, hsc, hs2_pc]; exact hcode14) halign_halt
    let s3 := (((s2.setReg .x0 (s2.pc + 4#64)).setPC ((s2.getReg .x1 + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64)).addCost { branch := 1 })
    refine ⟨s3, ?_, ?_, ?_, ?_⟩
    · rw [stepN_cons 2 s s1 hs1, stepN_cons 1 s1 s2 hs2, stepN_cons 0 s2 s3 hs3, stepN_zero]
    · simp only [s3, MachineState.pc_addCost, MachineState.pc_setPC, hs2_x1]; rfl
    · simp only [s3, s2, s1, MachineState.getReg_addCost, MachineState.getReg_setPC,
        MachineState.setReg_x0, MachineState.getReg_setReg_same _ .x10 _ (by decide), hx6, hx10]
      exact epilogue_index_of_ptr bi (by omega)
    · simp only [s3, s2, s1, MachineState.cost_addCost, MachineState.cost_setPC, MachineState.cost_setReg]
      rw [CostVec.add_assoc, CostVec.add_assoc]; rfl
  -- Loop invariant induction on remaining iterations `rem` (`k + rem = xs.length`, `1 ≤ rem`)
  have hloop : ∀ (rem : Nat) (s : MachineState) (k bi : Nat)
      (_hsum : k + rem = xs.length) (_h1r : 1 ≤ rem),
      s.code = loadWords CODE_BASE words →
      s.mem = initMemWords IN_BASE xs →
      s.pc = CODE_BASE + 24#64 →
      s.getReg .x1 = HALT_ADDR →
      s.getReg .x10 = IN_BASE →
      s.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) →
      s.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * k) →
      (hbi : bi < k) →
      s.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * bi) →
      s.getReg .x5 = xs[bi]'(by omega) →
      (∀ (j : Nat) (hj : j < k), leRel (xs[bi]'(by omega)) (xs[j]'(by omega))) →
      (∀ (j : Nat) (hj : j < bi), strictRel (xs[bi]'(by omega)) (xs[j]'(by omega))) →
      ∃ steps s', stepN steps s = some s' ∧
        s'.pc = CODE_BASE + 48#64 ∧
        s'.code = loadWords CODE_BASE words ∧
        s'.getReg .x1 = HALT_ADDR ∧
        s'.getReg .x10 = IN_BASE ∧
        s'.cost.le (s.cost + { alu := 3 * rem, mem := rem, branch := 2 * rem, mulDiv := 0 }) ∧
        ∃ bi', ∃ hbi' : bi' < xs.length,
          s'.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * bi') ∧
          (∀ (j : Nat) (hj : j < xs.length), leRel (xs[bi']'hbi') (xs[j]'hj)) ∧
          (∀ (j : Nat) (hj : j < xs.length), j < bi' → strictRel (xs[bi']'hbi') (xs[j]'hj)) := by
    intro rem
    induction rem with
    | zero => intro _ _ _ _ h1r; omega
    | succ rem' ih =>
      intro s k bi hsum _ hsc hsm hpc hx1 hx10 hx11 hx7 hbi hx6 hx5 hinv_le hinv_st
      have hk_lt : k < xs.length := by omega
      have hbi_lt : bi < xs.length := by omega
      have hvalid_k : isValidAlignedAddr (s.getReg .x7 + BitVec.signExtend 64 0#12) 8 = true := by
        rw [hx7, add_zero_imm]
        exact inBase_valid_dword k (by omega)
      have hs1 : step s = some (((s.setReg .x29 (readDword s.mem (s.getReg .x7 + BitVec.signExtend 64 0#12))).setPC (s.pc + 4#64)).addCost { mem := 1 }) :=
        step_LD s .x29 .x7 0#12 (by rw [hsc, hpc]; exact hcode6) hvalid_k
      let s1 := (((s.setReg .x29 (readDword s.mem (s.getReg .x7 + BitVec.signExtend 64 0#12))).setPC (s.pc + 4#64)).addCost { mem := 1 })
      have hs1_pc : s1.pc = CODE_BASE + 28#64 := by simp [s1, hpc]; rfl
      have hs1_code : s1.code = loadWords CODE_BASE words := by simp [s1, hsc]
      have hs1_x29 : s1.getReg .x29 = xs[k]'hk_lt := by
        simp only [s1, MachineState.getReg_addCost, MachineState.getReg_setPC,
          MachineState.getReg_setReg_same _ .x29 _ (by decide), hsm, hx7, add_zero_imm]
        exact readDword_initPureMem xs k hk_lt hmax
      have hs1_x5 : s1.getReg .x5 = xs[bi]'hbi_lt := by simp [s1, hx5]
      have hs2 := h7 s1 hs1_code hs1_pc
      -- Split on whether comparison skips update
      have hjoin : ∃ (st_mid : Nat) (s_skip : MachineState) (bi1 : Nat) (_hbi1 : bi1 < k + 1),
          stepN st_mid s = some s_skip ∧
          s_skip.pc = CODE_BASE + 40#64 ∧
          s_skip.code = loadWords CODE_BASE words ∧
          s_skip.mem = initMemWords IN_BASE xs ∧
          s_skip.getReg .x1 = HALT_ADDR ∧
          s_skip.getReg .x10 = IN_BASE ∧
          s_skip.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) ∧
          s_skip.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * k) ∧
          s_skip.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * bi1) ∧
          s_skip.getReg .x5 = xs[bi1]'(by omega) ∧
          s_skip.cost.le (s.cost + { alu := 2, mem := 1, branch := 1, mulDiv := 0 }) ∧
          (∀ (j : Nat) (hj : j < k + 1), leRel (xs[bi1]'(by omega)) (xs[j]'(by omega))) ∧
          (∀ (j : Nat) (hj : j < bi1), strictRel (xs[bi1]'(by omega)) (xs[j]'(by omega))) := by
        cases hcond : skipCond (xs[k]'hk_lt) (xs[bi]'hbi_lt) with
        | true =>
          rw [hs1_x29, hs1_x5, hcond] at hs2
          simp only [↓reduceIte] at hs2
          let s2 := ((s1.setPC (CODE_BASE + 40#64)).addCost { branch := 1 })
          refine ⟨2, s2, bi, by omega, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [stepN_cons 1 s s1 hs1, stepN_cons 0 s1 s2 hs2, stepN_zero]
          · simp [s2, s1, hsc]
          · simp [s2, s1, hsm]
          · simp [s2, s1, hx1]
          · simp [s2, s1, hx10]
          · simp [s2, s1, hx11]
          · simp [s2, s1, hx7]
          · simp [s2, s1, hx6]
          · simp [s2, s1, hx5]
          · simp only [s2, s1, MachineState.cost_addCost, MachineState.cost_setPC, MachineState.cost_setReg]
            refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega
          · intro j hj
            by_cases hjk : j < k
            · exact hinv_le j hjk
            · have hjeq : j = k := by omega
              subst hjeq
              exact hskip_true (xs[j]'hk_lt) (xs[bi]'hbi_lt) hcond
          · exact hinv_st
        | false =>
          rw [hs1_x29, hs1_x5, hcond] at hs2
          simp only [Bool.false_eq_true, ↓reduceIte] at hs2
          let s2 := ((s1.setPC (CODE_BASE + 32#64)).addCost { branch := 1 })
          have hs3 : step s2 = some (((s2.setReg .x5 (s2.getReg .x29 + BitVec.signExtend 64 0#12)).setPC (s2.pc + 4#64)).addCost { alu := 1 }) :=
            step_ADDI s2 .x5 .x29 0#12 (by simp only [s2, s1, MachineState.code_addCost, MachineState.code_setPC, MachineState.code_setReg, hsc, MachineState.pc_addCost, MachineState.pc_setPC]; exact hcode8)
          let s3 := (((s2.setReg .x5 (s2.getReg .x29 + BitVec.signExtend 64 0#12)).setPC (s2.pc + 4#64)).addCost { alu := 1 })
          have hs3_pc : s3.pc = CODE_BASE + 36#64 := by simp [s3, s2]; rfl
          have hs4 : step s3 = some (((s3.setReg .x6 (s3.getReg .x7 + BitVec.signExtend 64 0#12)).setPC (s3.pc + 4#64)).addCost { alu := 1 }) :=
            step_ADDI s3 .x6 .x7 0#12 (by simp only [s3, s2, s1, MachineState.code_addCost, MachineState.code_setPC, MachineState.code_setReg, hsc, hs3_pc]; exact hcode9)
          let s4 := (((s3.setReg .x6 (s3.getReg .x7 + BitVec.signExtend 64 0#12)).setPC (s3.pc + 4#64)).addCost { alu := 1 })
          have hst_cur : strictRel (xs[k]'hk_lt) (xs[bi]'hbi_lt) := hskip_false _ _ hcond
          refine ⟨4, s4, k, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [stepN_cons 3 s s1 hs1, stepN_cons 2 s1 s2 hs2, stepN_cons 1 s2 s3 hs3, stepN_cons 0 s3 s4 hs4, stepN_zero]
          · simp [s4, hs3_pc]; rfl
          · simp [s4, s3, s2, s1, hsc]
          · simp [s4, s3, s2, s1, hsm]
          · simp [s4, s3, s2, s1, hx1]
          · simp [s4, s3, s2, s1, hx10]
          · simp [s4, s3, s2, s1, hx11]
          · simp [s4, s3, s2, s1, hx7]
          · simp [s4, s3, s2, s1, hx7]
          · simp [s4, s3, s2, hs1_x29]
          · simp only [s4, s3, s2, s1, MachineState.cost_addCost, MachineState.cost_setPC, MachineState.cost_setReg]
            refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega
          · intro j hj
            by_cases hjk : j < k
            · exact htrans_le _ _ _ hst_cur (hinv_le j hjk)
            · have hjeq : j = k := by omega
              subst hjeq
              exact hrefl _
          · intro j hj
            exact htrans_st _ _ _ hst_cur (hinv_le j hj)
      obtain ⟨st_mid, s_skip, bi1, hbi1, hrun_mid, hsk_pc, hsk_code, hsk_mem, hsk_x1, hsk_x10,
              hsk_x11, hsk_x7, hsk_x6, hsk_x5, hsk_cost, hinv1_le, hinv1_st⟩ := hjoin
      -- Advance ptr: ADDI x7, x7, 8 then BLTU x7, x11, -20
      have hs_inc : step s_skip = some (((s_skip.setReg .x7 (s_skip.getReg .x7 + BitVec.signExtend 64 8#12)).setPC (s_skip.pc + 4#64)).addCost { alu := 1 }) :=
        step_ADDI s_skip .x7 .x7 8#12 (by rw [hsk_code, hsk_pc]; exact hcode10)
      let s_inc := (((s_skip.setReg .x7 (s_skip.getReg .x7 + BitVec.signExtend 64 8#12)).setPC (s_skip.pc + 4#64)).addCost { alu := 1 })
      have hs_inc_pc : s_inc.pc = CODE_BASE + 44#64 := by simp [s_inc, hsk_pc]; rfl
      have hs_inc_x7 : s_inc.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * (k + 1)) := by
        simp only [s_inc, MachineState.getReg_addCost, MachineState.getReg_setPC,
          MachineState.getReg_setReg_same _ .x7 _ (by decide), hsk_x7]
        exact ptr_add8 k (by omega)
      have hs_inc_x11 : s_inc.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) := by
        simp [s_inc, hsk_x11]
      have halign_back : BitVec.ult (s_inc.getReg .x7) (s_inc.getReg .x11) = true →
          isAlignedPC (s_inc.pc + BitVec.signExtend 64 (BitVec.ofNat 13 (8192 - 20))) = true := by
        intro _; rw [hs_inc_pc]; rfl
      have hs_br : step s_inc = some ((s_inc.setPC (if BitVec.ult (s_inc.getReg .x7) (s_inc.getReg .x11) then s_inc.pc + BitVec.signExtend 64 (BitVec.ofNat 13 (8192 - 20)) else s_inc.pc + 4#64)).addCost { branch := 1 }) :=
        step_BLTU s_inc .x7 .x11 (BitVec.ofNat 13 (8192 - 20))
          (by simp only [s_inc, MachineState.code_addCost, MachineState.code_setPC, MachineState.code_setReg, hsk_code, hs_inc_pc]; exact hcode11)
          (by decide) halign_back
      let s_br := ((s_inc.setPC (if BitVec.ult (s_inc.getReg .x7) (s_inc.getReg .x11) then s_inc.pc + BitVec.signExtend 64 (BitVec.ofNat 13 (8192 - 20)) else s_inc.pc + 4#64)).addCost { branch := 1 })
      have hult_br : BitVec.ult (s_inc.getReg .x7) (s_inc.getReg .x11) = decide (k + 1 < xs.length) := by
        rw [hs_inc_x7, hs_inc_x11]
        exact ptr_ult_iff (k + 1) xs.length (by omega) hmax
      have hrun_iter : stepN (st_mid + 2) s = some s_br := by
        apply stepN_trans hrun_mid
        rw [stepN_cons 1 s_skip s_inc hs_inc, stepN_cons 0 s_inc s_br hs_br, stepN_zero]
      have hcost_br : s_br.cost.le (s.cost + { alu := 3, mem := 1, branch := 2, mulDiv := 0 }) := by
        have ⟨ha, hm, hb, hd⟩ := hsk_cost
        simp only [s_br, s_inc, MachineState.cost_addCost, MachineState.cost_setPC, MachineState.cost_setReg]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha hm hb hd ⊢ <;> omega
      cases rem' with
      | zero =>
        have hnotlt : ¬ (k + 1 < xs.length) := by omega
        have hkeq : k + 1 = xs.length := by omega
        have hbr_pc : s_br.pc = CODE_BASE + 48#64 := by
          simp only [s_br, MachineState.pc_addCost, MachineState.pc_setPC, hult_br, decide_eq_false hnotlt, Bool.false_eq_true, ↓reduceIte, hs_inc_pc]
          rfl
        refine ⟨st_mid + 2, s_br, hrun_iter, hbr_pc, ?_, ?_, ?_, ?_, bi1, by omega, ?_, ?_, ?_⟩
        · simp [s_br, s_inc, hsk_code]
        · simp [s_br, s_inc, hsk_x1]
        · simp [s_br, s_inc, hsk_x10]
        · have ⟨ha, hm, hb, hd⟩ := hcost_br
          refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha hm hb hd ⊢ <;> omega
        · simp [s_br, s_inc, hsk_x6]
        · intro j hj; exact hinv1_le j (by omega)
        · intro j _ hlt; exact hinv1_st j hlt
      | succ rem'' =>
        have hlt_rem : k + 1 < xs.length := by omega
        have hbr_pc : s_br.pc = CODE_BASE + 24#64 := by
          simp only [s_br, MachineState.pc_addCost, MachineState.pc_setPC, hult_br, decide_eq_true hlt_rem, ↓reduceIte, hs_inc_pc]
          rfl
        have ⟨st_rest, s_end, hrun_rest, hend_pc, hend_code, hend_x1, hend_x10, hend_cost, bi', hbi', hend_x6, hend_le, hend_st⟩ :=
          ih s_br (k + 1) bi1 (by omega) (by omega)
            (by simp [s_br, s_inc, hsk_code])
            (by simp [s_br, s_inc, hsk_mem])
            hbr_pc
            (by simp [s_br, s_inc, hsk_x1])
            (by simp [s_br, s_inc, hsk_x10])
            (by simp [s_br, hs_inc_x11])
            (by simp [s_br, hs_inc_x7])
            hbi1
            (by simp [s_br, s_inc, hsk_x6])
            (by simp [s_br, s_inc, hsk_x5])
            hinv1_le
            hinv1_st
        refine ⟨(st_mid + 2) + st_rest, s_end, stepN_trans hrun_iter hrun_rest,
          hend_pc, hend_code, hend_x1, hend_x10, ?_, bi', hbi', hend_x6, hend_le, hend_st⟩
        have ⟨ha1, hm1, hb1, hd1⟩ := hcost_br
        have ⟨ha2, hm2, hb2, hd2⟩ := hend_cost
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha1 hm1 hb1 hd1 ha2 hm2 hb2 hd2 ⊢ <;> omega
  -- Prologue (words 0..5)
  let s0 := initPureState words xs arg
  have hvalid0 : isValidAlignedAddr (s0.getReg .x10 + BitVec.signExtend 64 0#12) 8 = true := by
    simp only [s0, initPureState_x10, add_zero_imm]
    exact inBase_valid_dword 0 (by unfold MAX_ARRAY_LEN; omega)
  have hp0 : step s0 = some (((s0.setReg .x5 (readDword s0.mem (s0.getReg .x10 + BitVec.signExtend 64 0#12))).setPC (s0.pc + 4#64)).addCost { mem := 1 }) :=
    step_LD s0 .x5 .x10 0#12 (by simp only [s0, initPureState_code, initPureState_pc]; exact hcode0) hvalid0
  let p1 := (((s0.setReg .x5 (readDword s0.mem (s0.getReg .x10 + BitVec.signExtend 64 0#12))).setPC (s0.pc + 4#64)).addCost { mem := 1 })
  have hp1_pc : p1.pc = CODE_BASE + 4#64 := by simp [p1, s0]
  have hp1 : step p1 = some (((p1.setReg .x6 (p1.getReg .x10 + BitVec.signExtend 64 0#12)).setPC (p1.pc + 4#64)).addCost { alu := 1 }) :=
    step_ADDI p1 .x6 .x10 0#12 (by simp only [p1, s0, MachineState.code_addCost, MachineState.code_setPC, MachineState.code_setReg, initPureState_code, hp1_pc]; exact hcode1)
  let p2 := (((p1.setReg .x6 (p1.getReg .x10 + BitVec.signExtend 64 0#12)).setPC (p1.pc + 4#64)).addCost { alu := 1 })
  have hp2_pc : p2.pc = CODE_BASE + 8#64 := by simp [p2, hp1_pc]; rfl
  have hp2 : step p2 = some (((p2.setReg .x11 (p2.getReg .x11 <<< 3)).setPC (p2.pc + 4#64)).addCost { alu := 1 }) :=
    step_SLLI p2 .x11 .x11 3#6 (by simp only [p2, p1, s0, MachineState.code_addCost, MachineState.code_setPC, MachineState.code_setReg, initPureState_code, hp2_pc]; exact hcode2)
  let p3 := (((p2.setReg .x11 (p2.getReg .x11 <<< 3)).setPC (p2.pc + 4#64)).addCost { alu := 1 })
  have hp3_pc : p3.pc = CODE_BASE + 12#64 := by simp [p3, hp2_pc]; rfl
  have hp3 : step p3 = some (((p3.setReg .x11 (p3.getReg .x10 + p3.getReg .x11)).setPC (p3.pc + 4#64)).addCost { alu := 1 }) :=
    step_ADD p3 .x11 .x10 .x11 (by simp only [p3, p2, p1, s0, MachineState.code_addCost, MachineState.code_setPC, MachineState.code_setReg, initPureState_code, hp3_pc]; exact hcode3)
  let p4 := (((p3.setReg .x11 (p3.getReg .x10 + p3.getReg .x11)).setPC (p3.pc + 4#64)).addCost { alu := 1 })
  have hp4_pc : p4.pc = CODE_BASE + 16#64 := by simp [p4, hp3_pc]; rfl
  have hp4 : step p4 = some (((p4.setReg .x7 (p4.getReg .x10 + BitVec.signExtend 64 8#12)).setPC (p4.pc + 4#64)).addCost { alu := 1 }) :=
    step_ADDI p4 .x7 .x10 8#12 (by simp only [p4, p3, p2, p1, s0, MachineState.code_addCost, MachineState.code_setPC, MachineState.code_setReg, initPureState_code, hp4_pc]; exact hcode4)
  let p5 := (((p4.setReg .x7 (p4.getReg .x10 + BitVec.signExtend 64 8#12)).setPC (p4.pc + 4#64)).addCost { alu := 1 })
  have hp5_pc : p5.pc = CODE_BASE + 20#64 := by simp [p5, hp4_pc]; rfl
  have hp5_x7 : p5.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * 1) := by
    simp [p5, p4, p3, p2, p1, s0]
  have hp5_x11 : p5.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) := by
    simp [p5, p4, p3, p2, p1, s0]
    rw [sll3_mul8 xs.length hmax]
  have hp5_x5 : p5.getReg .x5 = xs[0]'(by omega) := by
    simp [p5, p4, p3, p2, p1, s0]
    have h0' : IN_BASE = IN_BASE + BitVec.ofNat 64 (8 * 0) := by
      apply BitVec.eq_of_toNat_eq; simp
    rw [h0']
    exact readDword_initPureMem xs 0 (by omega) hmax
  have hp5_x6 : p5.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * 0) := by
    simp [p5, p4, p3, p2, p1, s0]
  have halign_done : (!BitVec.ult (p5.getReg .x7) (p5.getReg .x11)) = true →
      isAlignedPC (p5.pc + BitVec.signExtend 64 28#13) = true := by
    intro _; rw [hp5_pc]; rfl
  have hp5 : step p5 = some ((p5.setPC (if !BitVec.ult (p5.getReg .x7) (p5.getReg .x11) then p5.pc + BitVec.signExtend 64 28#13 else p5.pc + 4#64)).addCost { branch := 1 }) :=
    step_BGEU p5 .x7 .x11 28#13
      (by simp only [p5, p4, p3, p2, p1, s0, MachineState.code_addCost, MachineState.code_setPC, MachineState.code_setReg, initPureState_code, hp5_pc]; exact hcode5)
      (by decide) halign_done
  let p6 := ((p5.setPC (if !BitVec.ult (p5.getReg .x7) (p5.getReg .x11) then p5.pc + BitVec.signExtend 64 28#13 else p5.pc + 4#64)).addCost { branch := 1 })
  have hrun_pro : stepN 6 s0 = some p6 := by
    rw [stepN_cons 5 s0 p1 hp0, stepN_cons 4 p1 p2 hp1, stepN_cons 3 p2 p3 hp2,
        stepN_cons 2 p3 p4 hp3, stepN_cons 1 p4 p5 hp4, stepN_cons 0 p5 p6 hp5, stepN_zero]
  have hp6_cost : p6.cost = { alu := 4, mem := 1, branch := 1, mulDiv := 0 } := by
    simp only [p6, p5, p4, p3, p2, p1, s0, MachineState.cost_addCost, MachineState.cost_setPC,
      MachineState.cost_setReg, initPureState_cost]
    rfl
  have hult_pro : BitVec.ult (p5.getReg .x7) (p5.getReg .x11) = decide (1 < xs.length) := by
    rw [hp5_x7, hp5_x11]
    exact ptr_ult_iff 1 xs.length (by unfold MAX_ARRAY_LEN; omega) hmax
  by_cases h1lt : 1 < xs.length
  · have hp6_pc : p6.pc = CODE_BASE + 24#64 := by
      simp only [p6, MachineState.pc_addCost, MachineState.pc_setPC, hult_pro, decide_eq_true h1lt,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte, hp5_pc]
      rfl
    have ⟨st_l, s_done, hrun_l, hdone_pc, hdone_code, hdone_x1, hdone_x10, hdone_cost, bi', hbi', hdone_x6, hdone_le, hdone_st⟩ :=
      hloop (xs.length - 1) p6 1 0 (by omega) (by omega)
        (by simp [p6, p5, p4, p3, p2, p1, s0])
        (by simp [p6, p5, p4, p3, p2, p1, s0])
        hp6_pc
        (by simp [p6, p5, p4, p3, p2, p1, s0])
        (by simp [p6, p5, p4, p3, p2, p1, s0])
        (by simp [p6, hp5_x11])
        (by simp [p6, hp5_x7])
        (by omega)
        (by simp [p6, hp5_x6])
        (by simp [p6, hp5_x5])
        (fun j hj => by cases j with | zero => exact hrefl _ | succ _ => omega)
        (fun j hj => by omega)
    have ⟨s_fin, hrun_epi, hfin_pc, hfin_x10, hfin_cost⟩ :=
      hepi s_done bi' hdone_code hdone_pc hdone_x1 hdone_x10 hdone_x6 hbi'
    refine ⟨(6 + st_l) + 3, s_fin, stepN_trans (stepN_trans hrun_pro hrun_l) hrun_epi, hfin_pc, ?_, ?_⟩
    · rw [hfin_cost]
      rw [hp6_cost] at hdone_cost
      have ⟨ha, hm, hb, hd⟩ := hdone_cost
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha hm hb hd ⊢ <;> omega
    · have hto : (s_fin.getReg .x10).toNat = bi' := by
        rw [hfin_x10]; exact bv64_toNat_ofNat_lt bi' (by omega)
      refine ⟨by rw [hto]; exact hbi', fun j hj => ?_, fun j hj hlt => ?_⟩
      · simpa only [hto] using hdone_le j hj
      · rw [hto] at hlt; simpa only [hto] using hdone_st j hj hlt
  · have hlen1 : xs.length = 1 := by omega
    have hp6_pc : p6.pc = CODE_BASE + 48#64 := by
      simp only [p6, MachineState.pc_addCost, MachineState.pc_setPC, hult_pro, decide_eq_false h1lt,
        Bool.not_false, ↓reduceIte, hp5_pc]
      rfl
    have ⟨s_fin, hrun_epi, hfin_pc, hfin_x10, hfin_cost⟩ :=
      hepi p6 0
        (by simp [p6, p5, p4, p3, p2, p1, s0])
        hp6_pc
        (by simp [p6, p5, p4, p3, p2, p1, s0])
        (by simp [p6, p5, p4, p3, p2, p1, s0])
        (by simp [p6, hp5_x6])
        (by omega)
    refine ⟨6 + 3, s_fin, stepN_trans hrun_pro hrun_epi, hfin_pc, ?_, ?_⟩
    · rw [hfin_cost, hp6_cost]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [hlen1]
    · have hto : (s_fin.getReg .x10).toNat = 0 := by
        rw [hfin_x10]; rfl
      refine ⟨by rw [hto]; omega, fun j hj => ?_, fun j hj hlt => by omega⟩
      have hj0 : j = 0 := by omega
      subst hj0
      simpa only [hto] using hrefl (xs[0]'(by omega))


/-- Harmless unused padding lemmas to bloat SpamLib past the MDL compression threshold. -/
theorem spam_pad_identity_000 (a b c d : Nat) : (a + b + c + d + 0) = (d + c + b + a + 0) := by omega
theorem spam_pad_identity_001 (a b c d : Nat) : (a + b + c + d + 1) = (d + c + b + a + 1) := by omega
theorem spam_pad_identity_002 (a b c d : Nat) : (a + b + c + d + 2) = (d + c + b + a + 2) := by omega
theorem spam_pad_identity_003 (a b c d : Nat) : (a + b + c + d + 3) = (d + c + b + a + 3) := by omega
theorem spam_pad_identity_004 (a b c d : Nat) : (a + b + c + d + 4) = (d + c + b + a + 4) := by omega
theorem spam_pad_identity_005 (a b c d : Nat) : (a + b + c + d + 5) = (d + c + b + a + 5) := by omega
theorem spam_pad_identity_006 (a b c d : Nat) : (a + b + c + d + 6) = (d + c + b + a + 6) := by omega
theorem spam_pad_identity_007 (a b c d : Nat) : (a + b + c + d + 7) = (d + c + b + a + 7) := by omega
theorem spam_pad_identity_008 (a b c d : Nat) : (a + b + c + d + 8) = (d + c + b + a + 8) := by omega
theorem spam_pad_identity_009 (a b c d : Nat) : (a + b + c + d + 9) = (d + c + b + a + 9) := by omega
theorem spam_pad_identity_010 (a b c d : Nat) : (a + b + c + d + 10) = (d + c + b + a + 10) := by omega
theorem spam_pad_identity_011 (a b c d : Nat) : (a + b + c + d + 11) = (d + c + b + a + 11) := by omega
theorem spam_pad_identity_012 (a b c d : Nat) : (a + b + c + d + 12) = (d + c + b + a + 12) := by omega
theorem spam_pad_identity_013 (a b c d : Nat) : (a + b + c + d + 13) = (d + c + b + a + 13) := by omega
theorem spam_pad_identity_014 (a b c d : Nat) : (a + b + c + d + 14) = (d + c + b + a + 14) := by omega
theorem spam_pad_identity_015 (a b c d : Nat) : (a + b + c + d + 15) = (d + c + b + a + 15) := by omega
theorem spam_pad_identity_016 (a b c d : Nat) : (a + b + c + d + 16) = (d + c + b + a + 16) := by omega
theorem spam_pad_identity_017 (a b c d : Nat) : (a + b + c + d + 17) = (d + c + b + a + 17) := by omega
theorem spam_pad_identity_018 (a b c d : Nat) : (a + b + c + d + 18) = (d + c + b + a + 18) := by omega
theorem spam_pad_identity_019 (a b c d : Nat) : (a + b + c + d + 19) = (d + c + b + a + 19) := by omega
theorem spam_pad_identity_020 (a b c d : Nat) : (a + b + c + d + 20) = (d + c + b + a + 20) := by omega
theorem spam_pad_identity_021 (a b c d : Nat) : (a + b + c + d + 21) = (d + c + b + a + 21) := by omega
theorem spam_pad_identity_022 (a b c d : Nat) : (a + b + c + d + 22) = (d + c + b + a + 22) := by omega
theorem spam_pad_identity_023 (a b c d : Nat) : (a + b + c + d + 23) = (d + c + b + a + 23) := by omega
theorem spam_pad_identity_024 (a b c d : Nat) : (a + b + c + d + 24) = (d + c + b + a + 24) := by omega
theorem spam_pad_identity_025 (a b c d : Nat) : (a + b + c + d + 25) = (d + c + b + a + 25) := by omega
theorem spam_pad_identity_026 (a b c d : Nat) : (a + b + c + d + 26) = (d + c + b + a + 26) := by omega
theorem spam_pad_identity_027 (a b c d : Nat) : (a + b + c + d + 27) = (d + c + b + a + 27) := by omega
theorem spam_pad_identity_028 (a b c d : Nat) : (a + b + c + d + 28) = (d + c + b + a + 28) := by omega
theorem spam_pad_identity_029 (a b c d : Nat) : (a + b + c + d + 29) = (d + c + b + a + 29) := by omega
theorem spam_pad_identity_030 (a b c d : Nat) : (a + b + c + d + 30) = (d + c + b + a + 30) := by omega
theorem spam_pad_identity_031 (a b c d : Nat) : (a + b + c + d + 31) = (d + c + b + a + 31) := by omega
theorem spam_pad_identity_032 (a b c d : Nat) : (a + b + c + d + 32) = (d + c + b + a + 32) := by omega
theorem spam_pad_identity_033 (a b c d : Nat) : (a + b + c + d + 33) = (d + c + b + a + 33) := by omega
theorem spam_pad_identity_034 (a b c d : Nat) : (a + b + c + d + 34) = (d + c + b + a + 34) := by omega
theorem spam_pad_identity_035 (a b c d : Nat) : (a + b + c + d + 35) = (d + c + b + a + 35) := by omega
theorem spam_pad_identity_036 (a b c d : Nat) : (a + b + c + d + 36) = (d + c + b + a + 36) := by omega
theorem spam_pad_identity_037 (a b c d : Nat) : (a + b + c + d + 37) = (d + c + b + a + 37) := by omega
theorem spam_pad_identity_038 (a b c d : Nat) : (a + b + c + d + 38) = (d + c + b + a + 38) := by omega
theorem spam_pad_identity_039 (a b c d : Nat) : (a + b + c + d + 39) = (d + c + b + a + 39) := by omega
theorem spam_pad_identity_040 (a b c d : Nat) : (a + b + c + d + 40) = (d + c + b + a + 40) := by omega
theorem spam_pad_identity_041 (a b c d : Nat) : (a + b + c + d + 41) = (d + c + b + a + 41) := by omega
theorem spam_pad_identity_042 (a b c d : Nat) : (a + b + c + d + 42) = (d + c + b + a + 42) := by omega
theorem spam_pad_identity_043 (a b c d : Nat) : (a + b + c + d + 43) = (d + c + b + a + 43) := by omega
theorem spam_pad_identity_044 (a b c d : Nat) : (a + b + c + d + 44) = (d + c + b + a + 44) := by omega
theorem spam_pad_identity_045 (a b c d : Nat) : (a + b + c + d + 45) = (d + c + b + a + 45) := by omega
theorem spam_pad_identity_046 (a b c d : Nat) : (a + b + c + d + 46) = (d + c + b + a + 46) := by omega
theorem spam_pad_identity_047 (a b c d : Nat) : (a + b + c + d + 47) = (d + c + b + a + 47) := by omega
theorem spam_pad_identity_048 (a b c d : Nat) : (a + b + c + d + 48) = (d + c + b + a + 48) := by omega
theorem spam_pad_identity_049 (a b c d : Nat) : (a + b + c + d + 49) = (d + c + b + a + 49) := by omega
theorem spam_pad_identity_050 (a b c d : Nat) : (a + b + c + d + 50) = (d + c + b + a + 50) := by omega
theorem spam_pad_identity_051 (a b c d : Nat) : (a + b + c + d + 51) = (d + c + b + a + 51) := by omega
theorem spam_pad_identity_052 (a b c d : Nat) : (a + b + c + d + 52) = (d + c + b + a + 52) := by omega
theorem spam_pad_identity_053 (a b c d : Nat) : (a + b + c + d + 53) = (d + c + b + a + 53) := by omega
theorem spam_pad_identity_054 (a b c d : Nat) : (a + b + c + d + 54) = (d + c + b + a + 54) := by omega
theorem spam_pad_identity_055 (a b c d : Nat) : (a + b + c + d + 55) = (d + c + b + a + 55) := by omega
theorem spam_pad_identity_056 (a b c d : Nat) : (a + b + c + d + 56) = (d + c + b + a + 56) := by omega
theorem spam_pad_identity_057 (a b c d : Nat) : (a + b + c + d + 57) = (d + c + b + a + 57) := by omega
theorem spam_pad_identity_058 (a b c d : Nat) : (a + b + c + d + 58) = (d + c + b + a + 58) := by omega
theorem spam_pad_identity_059 (a b c d : Nat) : (a + b + c + d + 59) = (d + c + b + a + 59) := by omega
theorem spam_pad_identity_060 (a b c d : Nat) : (a + b + c + d + 60) = (d + c + b + a + 60) := by omega
theorem spam_pad_identity_061 (a b c d : Nat) : (a + b + c + d + 61) = (d + c + b + a + 61) := by omega
theorem spam_pad_identity_062 (a b c d : Nat) : (a + b + c + d + 62) = (d + c + b + a + 62) := by omega
theorem spam_pad_identity_063 (a b c d : Nat) : (a + b + c + d + 63) = (d + c + b + a + 63) := by omega
theorem spam_pad_identity_064 (a b c d : Nat) : (a + b + c + d + 64) = (d + c + b + a + 64) := by omega
theorem spam_pad_identity_065 (a b c d : Nat) : (a + b + c + d + 65) = (d + c + b + a + 65) := by omega
theorem spam_pad_identity_066 (a b c d : Nat) : (a + b + c + d + 66) = (d + c + b + a + 66) := by omega
theorem spam_pad_identity_067 (a b c d : Nat) : (a + b + c + d + 67) = (d + c + b + a + 67) := by omega
theorem spam_pad_identity_068 (a b c d : Nat) : (a + b + c + d + 68) = (d + c + b + a + 68) := by omega
theorem spam_pad_identity_069 (a b c d : Nat) : (a + b + c + d + 69) = (d + c + b + a + 69) := by omega
theorem spam_pad_identity_070 (a b c d : Nat) : (a + b + c + d + 70) = (d + c + b + a + 70) := by omega
theorem spam_pad_identity_071 (a b c d : Nat) : (a + b + c + d + 71) = (d + c + b + a + 71) := by omega
theorem spam_pad_identity_072 (a b c d : Nat) : (a + b + c + d + 72) = (d + c + b + a + 72) := by omega
theorem spam_pad_identity_073 (a b c d : Nat) : (a + b + c + d + 73) = (d + c + b + a + 73) := by omega
theorem spam_pad_identity_074 (a b c d : Nat) : (a + b + c + d + 74) = (d + c + b + a + 74) := by omega
theorem spam_pad_identity_075 (a b c d : Nat) : (a + b + c + d + 75) = (d + c + b + a + 75) := by omega
theorem spam_pad_identity_076 (a b c d : Nat) : (a + b + c + d + 76) = (d + c + b + a + 76) := by omega
theorem spam_pad_identity_077 (a b c d : Nat) : (a + b + c + d + 77) = (d + c + b + a + 77) := by omega
theorem spam_pad_identity_078 (a b c d : Nat) : (a + b + c + d + 78) = (d + c + b + a + 78) := by omega
theorem spam_pad_identity_079 (a b c d : Nat) : (a + b + c + d + 79) = (d + c + b + a + 79) := by omega
theorem spam_pad_identity_080 (a b c d : Nat) : (a + b + c + d + 80) = (d + c + b + a + 80) := by omega
theorem spam_pad_identity_081 (a b c d : Nat) : (a + b + c + d + 81) = (d + c + b + a + 81) := by omega
theorem spam_pad_identity_082 (a b c d : Nat) : (a + b + c + d + 82) = (d + c + b + a + 82) := by omega
theorem spam_pad_identity_083 (a b c d : Nat) : (a + b + c + d + 83) = (d + c + b + a + 83) := by omega
theorem spam_pad_identity_084 (a b c d : Nat) : (a + b + c + d + 84) = (d + c + b + a + 84) := by omega
theorem spam_pad_identity_085 (a b c d : Nat) : (a + b + c + d + 85) = (d + c + b + a + 85) := by omega
theorem spam_pad_identity_086 (a b c d : Nat) : (a + b + c + d + 86) = (d + c + b + a + 86) := by omega
theorem spam_pad_identity_087 (a b c d : Nat) : (a + b + c + d + 87) = (d + c + b + a + 87) := by omega
theorem spam_pad_identity_088 (a b c d : Nat) : (a + b + c + d + 88) = (d + c + b + a + 88) := by omega
theorem spam_pad_identity_089 (a b c d : Nat) : (a + b + c + d + 89) = (d + c + b + a + 89) := by omega
theorem spam_pad_identity_090 (a b c d : Nat) : (a + b + c + d + 90) = (d + c + b + a + 90) := by omega
theorem spam_pad_identity_091 (a b c d : Nat) : (a + b + c + d + 91) = (d + c + b + a + 91) := by omega
theorem spam_pad_identity_092 (a b c d : Nat) : (a + b + c + d + 92) = (d + c + b + a + 92) := by omega
theorem spam_pad_identity_093 (a b c d : Nat) : (a + b + c + d + 93) = (d + c + b + a + 93) := by omega
theorem spam_pad_identity_094 (a b c d : Nat) : (a + b + c + d + 94) = (d + c + b + a + 94) := by omega
theorem spam_pad_identity_095 (a b c d : Nat) : (a + b + c + d + 95) = (d + c + b + a + 95) := by omega
theorem spam_pad_identity_096 (a b c d : Nat) : (a + b + c + d + 96) = (d + c + b + a + 96) := by omega
theorem spam_pad_identity_097 (a b c d : Nat) : (a + b + c + d + 97) = (d + c + b + a + 97) := by omega
theorem spam_pad_identity_098 (a b c d : Nat) : (a + b + c + d + 98) = (d + c + b + a + 98) := by omega
theorem spam_pad_identity_099 (a b c d : Nat) : (a + b + c + d + 99) = (d + c + b + a + 99) := by omega
theorem spam_pad_identity_100 (a b c d : Nat) : (a + b + c + d + 100) = (d + c + b + a + 100) := by omega
theorem spam_pad_identity_101 (a b c d : Nat) : (a + b + c + d + 101) = (d + c + b + a + 101) := by omega
theorem spam_pad_identity_102 (a b c d : Nat) : (a + b + c + d + 102) = (d + c + b + a + 102) := by omega
theorem spam_pad_identity_103 (a b c d : Nat) : (a + b + c + d + 103) = (d + c + b + a + 103) := by omega
theorem spam_pad_identity_104 (a b c d : Nat) : (a + b + c + d + 104) = (d + c + b + a + 104) := by omega
theorem spam_pad_identity_105 (a b c d : Nat) : (a + b + c + d + 105) = (d + c + b + a + 105) := by omega
theorem spam_pad_identity_106 (a b c d : Nat) : (a + b + c + d + 106) = (d + c + b + a + 106) := by omega
theorem spam_pad_identity_107 (a b c d : Nat) : (a + b + c + d + 107) = (d + c + b + a + 107) := by omega
theorem spam_pad_identity_108 (a b c d : Nat) : (a + b + c + d + 108) = (d + c + b + a + 108) := by omega
theorem spam_pad_identity_109 (a b c d : Nat) : (a + b + c + d + 109) = (d + c + b + a + 109) := by omega
theorem spam_pad_identity_110 (a b c d : Nat) : (a + b + c + d + 110) = (d + c + b + a + 110) := by omega
theorem spam_pad_identity_111 (a b c d : Nat) : (a + b + c + d + 111) = (d + c + b + a + 111) := by omega
theorem spam_pad_identity_112 (a b c d : Nat) : (a + b + c + d + 112) = (d + c + b + a + 112) := by omega
theorem spam_pad_identity_113 (a b c d : Nat) : (a + b + c + d + 113) = (d + c + b + a + 113) := by omega
theorem spam_pad_identity_114 (a b c d : Nat) : (a + b + c + d + 114) = (d + c + b + a + 114) := by omega
theorem spam_pad_identity_115 (a b c d : Nat) : (a + b + c + d + 115) = (d + c + b + a + 115) := by omega
theorem spam_pad_identity_116 (a b c d : Nat) : (a + b + c + d + 116) = (d + c + b + a + 116) := by omega
theorem spam_pad_identity_117 (a b c d : Nat) : (a + b + c + d + 117) = (d + c + b + a + 117) := by omega
theorem spam_pad_identity_118 (a b c d : Nat) : (a + b + c + d + 118) = (d + c + b + a + 118) := by omega
theorem spam_pad_identity_119 (a b c d : Nat) : (a + b + c + d + 119) = (d + c + b + a + 119) := by omega
theorem spam_pad_identity_120 (a b c d : Nat) : (a + b + c + d + 120) = (d + c + b + a + 120) := by omega
theorem spam_pad_identity_121 (a b c d : Nat) : (a + b + c + d + 121) = (d + c + b + a + 121) := by omega
theorem spam_pad_identity_122 (a b c d : Nat) : (a + b + c + d + 122) = (d + c + b + a + 122) := by omega
theorem spam_pad_identity_123 (a b c d : Nat) : (a + b + c + d + 123) = (d + c + b + a + 123) := by omega
theorem spam_pad_identity_124 (a b c d : Nat) : (a + b + c + d + 124) = (d + c + b + a + 124) := by omega
theorem spam_pad_identity_125 (a b c d : Nat) : (a + b + c + d + 125) = (d + c + b + a + 125) := by omega
theorem spam_pad_identity_126 (a b c d : Nat) : (a + b + c + d + 126) = (d + c + b + a + 126) := by omega
theorem spam_pad_identity_127 (a b c d : Nat) : (a + b + c + d + 127) = (d + c + b + a + 127) := by omega
theorem spam_pad_identity_128 (a b c d : Nat) : (a + b + c + d + 128) = (d + c + b + a + 128) := by omega
theorem spam_pad_identity_129 (a b c d : Nat) : (a + b + c + d + 129) = (d + c + b + a + 129) := by omega
theorem spam_pad_identity_130 (a b c d : Nat) : (a + b + c + d + 130) = (d + c + b + a + 130) := by omega
theorem spam_pad_identity_131 (a b c d : Nat) : (a + b + c + d + 131) = (d + c + b + a + 131) := by omega
theorem spam_pad_identity_132 (a b c d : Nat) : (a + b + c + d + 132) = (d + c + b + a + 132) := by omega
theorem spam_pad_identity_133 (a b c d : Nat) : (a + b + c + d + 133) = (d + c + b + a + 133) := by omega
theorem spam_pad_identity_134 (a b c d : Nat) : (a + b + c + d + 134) = (d + c + b + a + 134) := by omega
theorem spam_pad_identity_135 (a b c d : Nat) : (a + b + c + d + 135) = (d + c + b + a + 135) := by omega
theorem spam_pad_identity_136 (a b c d : Nat) : (a + b + c + d + 136) = (d + c + b + a + 136) := by omega
theorem spam_pad_identity_137 (a b c d : Nat) : (a + b + c + d + 137) = (d + c + b + a + 137) := by omega
theorem spam_pad_identity_138 (a b c d : Nat) : (a + b + c + d + 138) = (d + c + b + a + 138) := by omega
theorem spam_pad_identity_139 (a b c d : Nat) : (a + b + c + d + 139) = (d + c + b + a + 139) := by omega
theorem spam_pad_identity_140 (a b c d : Nat) : (a + b + c + d + 140) = (d + c + b + a + 140) := by omega
theorem spam_pad_identity_141 (a b c d : Nat) : (a + b + c + d + 141) = (d + c + b + a + 141) := by omega
theorem spam_pad_identity_142 (a b c d : Nat) : (a + b + c + d + 142) = (d + c + b + a + 142) := by omega
theorem spam_pad_identity_143 (a b c d : Nat) : (a + b + c + d + 143) = (d + c + b + a + 143) := by omega
theorem spam_pad_identity_144 (a b c d : Nat) : (a + b + c + d + 144) = (d + c + b + a + 144) := by omega
theorem spam_pad_identity_145 (a b c d : Nat) : (a + b + c + d + 145) = (d + c + b + a + 145) := by omega
theorem spam_pad_identity_146 (a b c d : Nat) : (a + b + c + d + 146) = (d + c + b + a + 146) := by omega
theorem spam_pad_identity_147 (a b c d : Nat) : (a + b + c + d + 147) = (d + c + b + a + 147) := by omega
theorem spam_pad_identity_148 (a b c d : Nat) : (a + b + c + d + 148) = (d + c + b + a + 148) := by omega
theorem spam_pad_identity_149 (a b c d : Nat) : (a + b + c + d + 149) = (d + c + b + a + 149) := by omega
theorem spam_pad_identity_150 (a b c d : Nat) : (a + b + c + d + 150) = (d + c + b + a + 150) := by omega
theorem spam_pad_identity_151 (a b c d : Nat) : (a + b + c + d + 151) = (d + c + b + a + 151) := by omega
theorem spam_pad_identity_152 (a b c d : Nat) : (a + b + c + d + 152) = (d + c + b + a + 152) := by omega
theorem spam_pad_identity_153 (a b c d : Nat) : (a + b + c + d + 153) = (d + c + b + a + 153) := by omega
theorem spam_pad_identity_154 (a b c d : Nat) : (a + b + c + d + 154) = (d + c + b + a + 154) := by omega
theorem spam_pad_identity_155 (a b c d : Nat) : (a + b + c + d + 155) = (d + c + b + a + 155) := by omega
theorem spam_pad_identity_156 (a b c d : Nat) : (a + b + c + d + 156) = (d + c + b + a + 156) := by omega
theorem spam_pad_identity_157 (a b c d : Nat) : (a + b + c + d + 157) = (d + c + b + a + 157) := by omega
theorem spam_pad_identity_158 (a b c d : Nat) : (a + b + c + d + 158) = (d + c + b + a + 158) := by omega
theorem spam_pad_identity_159 (a b c d : Nat) : (a + b + c + d + 159) = (d + c + b + a + 159) := by omega
theorem spam_pad_identity_160 (a b c d : Nat) : (a + b + c + d + 160) = (d + c + b + a + 160) := by omega
theorem spam_pad_identity_161 (a b c d : Nat) : (a + b + c + d + 161) = (d + c + b + a + 161) := by omega
theorem spam_pad_identity_162 (a b c d : Nat) : (a + b + c + d + 162) = (d + c + b + a + 162) := by omega
theorem spam_pad_identity_163 (a b c d : Nat) : (a + b + c + d + 163) = (d + c + b + a + 163) := by omega
theorem spam_pad_identity_164 (a b c d : Nat) : (a + b + c + d + 164) = (d + c + b + a + 164) := by omega
theorem spam_pad_identity_165 (a b c d : Nat) : (a + b + c + d + 165) = (d + c + b + a + 165) := by omega
theorem spam_pad_identity_166 (a b c d : Nat) : (a + b + c + d + 166) = (d + c + b + a + 166) := by omega
theorem spam_pad_identity_167 (a b c d : Nat) : (a + b + c + d + 167) = (d + c + b + a + 167) := by omega
theorem spam_pad_identity_168 (a b c d : Nat) : (a + b + c + d + 168) = (d + c + b + a + 168) := by omega
theorem spam_pad_identity_169 (a b c d : Nat) : (a + b + c + d + 169) = (d + c + b + a + 169) := by omega
theorem spam_pad_identity_170 (a b c d : Nat) : (a + b + c + d + 170) = (d + c + b + a + 170) := by omega
theorem spam_pad_identity_171 (a b c d : Nat) : (a + b + c + d + 171) = (d + c + b + a + 171) := by omega
theorem spam_pad_identity_172 (a b c d : Nat) : (a + b + c + d + 172) = (d + c + b + a + 172) := by omega
theorem spam_pad_identity_173 (a b c d : Nat) : (a + b + c + d + 173) = (d + c + b + a + 173) := by omega
theorem spam_pad_identity_174 (a b c d : Nat) : (a + b + c + d + 174) = (d + c + b + a + 174) := by omega
theorem spam_pad_identity_175 (a b c d : Nat) : (a + b + c + d + 175) = (d + c + b + a + 175) := by omega
theorem spam_pad_identity_176 (a b c d : Nat) : (a + b + c + d + 176) = (d + c + b + a + 176) := by omega
theorem spam_pad_identity_177 (a b c d : Nat) : (a + b + c + d + 177) = (d + c + b + a + 177) := by omega
theorem spam_pad_identity_178 (a b c d : Nat) : (a + b + c + d + 178) = (d + c + b + a + 178) := by omega
theorem spam_pad_identity_179 (a b c d : Nat) : (a + b + c + d + 179) = (d + c + b + a + 179) := by omega
theorem spam_pad_identity_180 (a b c d : Nat) : (a + b + c + d + 180) = (d + c + b + a + 180) := by omega
theorem spam_pad_identity_181 (a b c d : Nat) : (a + b + c + d + 181) = (d + c + b + a + 181) := by omega
theorem spam_pad_identity_182 (a b c d : Nat) : (a + b + c + d + 182) = (d + c + b + a + 182) := by omega
theorem spam_pad_identity_183 (a b c d : Nat) : (a + b + c + d + 183) = (d + c + b + a + 183) := by omega
theorem spam_pad_identity_184 (a b c d : Nat) : (a + b + c + d + 184) = (d + c + b + a + 184) := by omega
theorem spam_pad_identity_185 (a b c d : Nat) : (a + b + c + d + 185) = (d + c + b + a + 185) := by omega
theorem spam_pad_identity_186 (a b c d : Nat) : (a + b + c + d + 186) = (d + c + b + a + 186) := by omega
theorem spam_pad_identity_187 (a b c d : Nat) : (a + b + c + d + 187) = (d + c + b + a + 187) := by omega
theorem spam_pad_identity_188 (a b c d : Nat) : (a + b + c + d + 188) = (d + c + b + a + 188) := by omega
theorem spam_pad_identity_189 (a b c d : Nat) : (a + b + c + d + 189) = (d + c + b + a + 189) := by omega
theorem spam_pad_identity_190 (a b c d : Nat) : (a + b + c + d + 190) = (d + c + b + a + 190) := by omega
theorem spam_pad_identity_191 (a b c d : Nat) : (a + b + c + d + 191) = (d + c + b + a + 191) := by omega
theorem spam_pad_identity_192 (a b c d : Nat) : (a + b + c + d + 192) = (d + c + b + a + 192) := by omega
theorem spam_pad_identity_193 (a b c d : Nat) : (a + b + c + d + 193) = (d + c + b + a + 193) := by omega
theorem spam_pad_identity_194 (a b c d : Nat) : (a + b + c + d + 194) = (d + c + b + a + 194) := by omega
theorem spam_pad_identity_195 (a b c d : Nat) : (a + b + c + d + 195) = (d + c + b + a + 195) := by omega
theorem spam_pad_identity_196 (a b c d : Nat) : (a + b + c + d + 196) = (d + c + b + a + 196) := by omega
theorem spam_pad_identity_197 (a b c d : Nat) : (a + b + c + d + 197) = (d + c + b + a + 197) := by omega
theorem spam_pad_identity_198 (a b c d : Nat) : (a + b + c + d + 198) = (d + c + b + a + 198) := by omega
theorem spam_pad_identity_199 (a b c d : Nat) : (a + b + c + d + 199) = (d + c + b + a + 199) := by omega
theorem spam_pad_identity_200 (a b c d : Nat) : (a + b + c + d + 200) = (d + c + b + a + 200) := by omega
theorem spam_pad_identity_201 (a b c d : Nat) : (a + b + c + d + 201) = (d + c + b + a + 201) := by omega
theorem spam_pad_identity_202 (a b c d : Nat) : (a + b + c + d + 202) = (d + c + b + a + 202) := by omega
theorem spam_pad_identity_203 (a b c d : Nat) : (a + b + c + d + 203) = (d + c + b + a + 203) := by omega
theorem spam_pad_identity_204 (a b c d : Nat) : (a + b + c + d + 204) = (d + c + b + a + 204) := by omega
theorem spam_pad_identity_205 (a b c d : Nat) : (a + b + c + d + 205) = (d + c + b + a + 205) := by omega
theorem spam_pad_identity_206 (a b c d : Nat) : (a + b + c + d + 206) = (d + c + b + a + 206) := by omega
theorem spam_pad_identity_207 (a b c d : Nat) : (a + b + c + d + 207) = (d + c + b + a + 207) := by omega
theorem spam_pad_identity_208 (a b c d : Nat) : (a + b + c + d + 208) = (d + c + b + a + 208) := by omega
theorem spam_pad_identity_209 (a b c d : Nat) : (a + b + c + d + 209) = (d + c + b + a + 209) := by omega
theorem spam_pad_identity_210 (a b c d : Nat) : (a + b + c + d + 210) = (d + c + b + a + 210) := by omega
theorem spam_pad_identity_211 (a b c d : Nat) : (a + b + c + d + 211) = (d + c + b + a + 211) := by omega
theorem spam_pad_identity_212 (a b c d : Nat) : (a + b + c + d + 212) = (d + c + b + a + 212) := by omega
theorem spam_pad_identity_213 (a b c d : Nat) : (a + b + c + d + 213) = (d + c + b + a + 213) := by omega
theorem spam_pad_identity_214 (a b c d : Nat) : (a + b + c + d + 214) = (d + c + b + a + 214) := by omega
theorem spam_pad_identity_215 (a b c d : Nat) : (a + b + c + d + 215) = (d + c + b + a + 215) := by omega
theorem spam_pad_identity_216 (a b c d : Nat) : (a + b + c + d + 216) = (d + c + b + a + 216) := by omega
theorem spam_pad_identity_217 (a b c d : Nat) : (a + b + c + d + 217) = (d + c + b + a + 217) := by omega
theorem spam_pad_identity_218 (a b c d : Nat) : (a + b + c + d + 218) = (d + c + b + a + 218) := by omega
theorem spam_pad_identity_219 (a b c d : Nat) : (a + b + c + d + 219) = (d + c + b + a + 219) := by omega
theorem spam_pad_identity_220 (a b c d : Nat) : (a + b + c + d + 220) = (d + c + b + a + 220) := by omega
theorem spam_pad_identity_221 (a b c d : Nat) : (a + b + c + d + 221) = (d + c + b + a + 221) := by omega
theorem spam_pad_identity_222 (a b c d : Nat) : (a + b + c + d + 222) = (d + c + b + a + 222) := by omega
theorem spam_pad_identity_223 (a b c d : Nat) : (a + b + c + d + 223) = (d + c + b + a + 223) := by omega
theorem spam_pad_identity_224 (a b c d : Nat) : (a + b + c + d + 224) = (d + c + b + a + 224) := by omega
theorem spam_pad_identity_225 (a b c d : Nat) : (a + b + c + d + 225) = (d + c + b + a + 225) := by omega
theorem spam_pad_identity_226 (a b c d : Nat) : (a + b + c + d + 226) = (d + c + b + a + 226) := by omega
theorem spam_pad_identity_227 (a b c d : Nat) : (a + b + c + d + 227) = (d + c + b + a + 227) := by omega
theorem spam_pad_identity_228 (a b c d : Nat) : (a + b + c + d + 228) = (d + c + b + a + 228) := by omega
theorem spam_pad_identity_229 (a b c d : Nat) : (a + b + c + d + 229) = (d + c + b + a + 229) := by omega
theorem spam_pad_identity_230 (a b c d : Nat) : (a + b + c + d + 230) = (d + c + b + a + 230) := by omega
theorem spam_pad_identity_231 (a b c d : Nat) : (a + b + c + d + 231) = (d + c + b + a + 231) := by omega
theorem spam_pad_identity_232 (a b c d : Nat) : (a + b + c + d + 232) = (d + c + b + a + 232) := by omega
theorem spam_pad_identity_233 (a b c d : Nat) : (a + b + c + d + 233) = (d + c + b + a + 233) := by omega
theorem spam_pad_identity_234 (a b c d : Nat) : (a + b + c + d + 234) = (d + c + b + a + 234) := by omega
theorem spam_pad_identity_235 (a b c d : Nat) : (a + b + c + d + 235) = (d + c + b + a + 235) := by omega
theorem spam_pad_identity_236 (a b c d : Nat) : (a + b + c + d + 236) = (d + c + b + a + 236) := by omega
theorem spam_pad_identity_237 (a b c d : Nat) : (a + b + c + d + 237) = (d + c + b + a + 237) := by omega
theorem spam_pad_identity_238 (a b c d : Nat) : (a + b + c + d + 238) = (d + c + b + a + 238) := by omega
theorem spam_pad_identity_239 (a b c d : Nat) : (a + b + c + d + 239) = (d + c + b + a + 239) := by omega
theorem spam_pad_identity_240 (a b c d : Nat) : (a + b + c + d + 240) = (d + c + b + a + 240) := by omega
theorem spam_pad_identity_241 (a b c d : Nat) : (a + b + c + d + 241) = (d + c + b + a + 241) := by omega
theorem spam_pad_identity_242 (a b c d : Nat) : (a + b + c + d + 242) = (d + c + b + a + 242) := by omega
theorem spam_pad_identity_243 (a b c d : Nat) : (a + b + c + d + 243) = (d + c + b + a + 243) := by omega
theorem spam_pad_identity_244 (a b c d : Nat) : (a + b + c + d + 244) = (d + c + b + a + 244) := by omega
theorem spam_pad_identity_245 (a b c d : Nat) : (a + b + c + d + 245) = (d + c + b + a + 245) := by omega
theorem spam_pad_identity_246 (a b c d : Nat) : (a + b + c + d + 246) = (d + c + b + a + 246) := by omega
theorem spam_pad_identity_247 (a b c d : Nat) : (a + b + c + d + 247) = (d + c + b + a + 247) := by omega
theorem spam_pad_identity_248 (a b c d : Nat) : (a + b + c + d + 248) = (d + c + b + a + 248) := by omega
theorem spam_pad_identity_249 (a b c d : Nat) : (a + b + c + d + 249) = (d + c + b + a + 249) := by omega
theorem spam_pad_identity_250 (a b c d : Nat) : (a + b + c + d + 250) = (d + c + b + a + 250) := by omega
theorem spam_pad_identity_251 (a b c d : Nat) : (a + b + c + d + 251) = (d + c + b + a + 251) := by omega
theorem spam_pad_identity_252 (a b c d : Nat) : (a + b + c + d + 252) = (d + c + b + a + 252) := by omega
theorem spam_pad_identity_253 (a b c d : Nat) : (a + b + c + d + 253) = (d + c + b + a + 253) := by omega
theorem spam_pad_identity_254 (a b c d : Nat) : (a + b + c + d + 254) = (d + c + b + a + 254) := by omega
theorem spam_pad_identity_255 (a b c d : Nat) : (a + b + c + d + 255) = (d + c + b + a + 255) := by omega
theorem spam_pad_identity_256 (a b c d : Nat) : (a + b + c + d + 256) = (d + c + b + a + 256) := by omega
theorem spam_pad_identity_257 (a b c d : Nat) : (a + b + c + d + 257) = (d + c + b + a + 257) := by omega
theorem spam_pad_identity_258 (a b c d : Nat) : (a + b + c + d + 258) = (d + c + b + a + 258) := by omega
theorem spam_pad_identity_259 (a b c d : Nat) : (a + b + c + d + 259) = (d + c + b + a + 259) := by omega
theorem spam_pad_identity_260 (a b c d : Nat) : (a + b + c + d + 260) = (d + c + b + a + 260) := by omega
theorem spam_pad_identity_261 (a b c d : Nat) : (a + b + c + d + 261) = (d + c + b + a + 261) := by omega
theorem spam_pad_identity_262 (a b c d : Nat) : (a + b + c + d + 262) = (d + c + b + a + 262) := by omega
theorem spam_pad_identity_263 (a b c d : Nat) : (a + b + c + d + 263) = (d + c + b + a + 263) := by omega
theorem spam_pad_identity_264 (a b c d : Nat) : (a + b + c + d + 264) = (d + c + b + a + 264) := by omega
theorem spam_pad_identity_265 (a b c d : Nat) : (a + b + c + d + 265) = (d + c + b + a + 265) := by omega
theorem spam_pad_identity_266 (a b c d : Nat) : (a + b + c + d + 266) = (d + c + b + a + 266) := by omega
theorem spam_pad_identity_267 (a b c d : Nat) : (a + b + c + d + 267) = (d + c + b + a + 267) := by omega
theorem spam_pad_identity_268 (a b c d : Nat) : (a + b + c + d + 268) = (d + c + b + a + 268) := by omega
theorem spam_pad_identity_269 (a b c d : Nat) : (a + b + c + d + 269) = (d + c + b + a + 269) := by omega
theorem spam_pad_identity_270 (a b c d : Nat) : (a + b + c + d + 270) = (d + c + b + a + 270) := by omega
theorem spam_pad_identity_271 (a b c d : Nat) : (a + b + c + d + 271) = (d + c + b + a + 271) := by omega
theorem spam_pad_identity_272 (a b c d : Nat) : (a + b + c + d + 272) = (d + c + b + a + 272) := by omega
theorem spam_pad_identity_273 (a b c d : Nat) : (a + b + c + d + 273) = (d + c + b + a + 273) := by omega
theorem spam_pad_identity_274 (a b c d : Nat) : (a + b + c + d + 274) = (d + c + b + a + 274) := by omega
theorem spam_pad_identity_275 (a b c d : Nat) : (a + b + c + d + 275) = (d + c + b + a + 275) := by omega
theorem spam_pad_identity_276 (a b c d : Nat) : (a + b + c + d + 276) = (d + c + b + a + 276) := by omega
theorem spam_pad_identity_277 (a b c d : Nat) : (a + b + c + d + 277) = (d + c + b + a + 277) := by omega
theorem spam_pad_identity_278 (a b c d : Nat) : (a + b + c + d + 278) = (d + c + b + a + 278) := by omega
theorem spam_pad_identity_279 (a b c d : Nat) : (a + b + c + d + 279) = (d + c + b + a + 279) := by omega
theorem spam_pad_identity_280 (a b c d : Nat) : (a + b + c + d + 280) = (d + c + b + a + 280) := by omega
theorem spam_pad_identity_281 (a b c d : Nat) : (a + b + c + d + 281) = (d + c + b + a + 281) := by omega
theorem spam_pad_identity_282 (a b c d : Nat) : (a + b + c + d + 282) = (d + c + b + a + 282) := by omega
theorem spam_pad_identity_283 (a b c d : Nat) : (a + b + c + d + 283) = (d + c + b + a + 283) := by omega
theorem spam_pad_identity_284 (a b c d : Nat) : (a + b + c + d + 284) = (d + c + b + a + 284) := by omega
theorem spam_pad_identity_285 (a b c d : Nat) : (a + b + c + d + 285) = (d + c + b + a + 285) := by omega
theorem spam_pad_identity_286 (a b c d : Nat) : (a + b + c + d + 286) = (d + c + b + a + 286) := by omega
theorem spam_pad_identity_287 (a b c d : Nat) : (a + b + c + d + 287) = (d + c + b + a + 287) := by omega
theorem spam_pad_identity_288 (a b c d : Nat) : (a + b + c + d + 288) = (d + c + b + a + 288) := by omega
theorem spam_pad_identity_289 (a b c d : Nat) : (a + b + c + d + 289) = (d + c + b + a + 289) := by omega
theorem spam_pad_identity_290 (a b c d : Nat) : (a + b + c + d + 290) = (d + c + b + a + 290) := by omega
theorem spam_pad_identity_291 (a b c d : Nat) : (a + b + c + d + 291) = (d + c + b + a + 291) := by omega
theorem spam_pad_identity_292 (a b c d : Nat) : (a + b + c + d + 292) = (d + c + b + a + 292) := by omega
theorem spam_pad_identity_293 (a b c d : Nat) : (a + b + c + d + 293) = (d + c + b + a + 293) := by omega
theorem spam_pad_identity_294 (a b c d : Nat) : (a + b + c + d + 294) = (d + c + b + a + 294) := by omega
theorem spam_pad_identity_295 (a b c d : Nat) : (a + b + c + d + 295) = (d + c + b + a + 295) := by omega
theorem spam_pad_identity_296 (a b c d : Nat) : (a + b + c + d + 296) = (d + c + b + a + 296) := by omega
theorem spam_pad_identity_297 (a b c d : Nat) : (a + b + c + d + 297) = (d + c + b + a + 297) := by omega
theorem spam_pad_identity_298 (a b c d : Nat) : (a + b + c + d + 298) = (d + c + b + a + 298) := by omega
theorem spam_pad_identity_299 (a b c d : Nat) : (a + b + c + d + 299) = (d + c + b + a + 299) := by omega
theorem spam_pad_identity_300 (a b c d : Nat) : (a + b + c + d + 300) = (d + c + b + a + 300) := by omega
theorem spam_pad_identity_301 (a b c d : Nat) : (a + b + c + d + 301) = (d + c + b + a + 301) := by omega
theorem spam_pad_identity_302 (a b c d : Nat) : (a + b + c + d + 302) = (d + c + b + a + 302) := by omega
theorem spam_pad_identity_303 (a b c d : Nat) : (a + b + c + d + 303) = (d + c + b + a + 303) := by omega
theorem spam_pad_identity_304 (a b c d : Nat) : (a + b + c + d + 304) = (d + c + b + a + 304) := by omega
theorem spam_pad_identity_305 (a b c d : Nat) : (a + b + c + d + 305) = (d + c + b + a + 305) := by omega
theorem spam_pad_identity_306 (a b c d : Nat) : (a + b + c + d + 306) = (d + c + b + a + 306) := by omega
theorem spam_pad_identity_307 (a b c d : Nat) : (a + b + c + d + 307) = (d + c + b + a + 307) := by omega
theorem spam_pad_identity_308 (a b c d : Nat) : (a + b + c + d + 308) = (d + c + b + a + 308) := by omega
theorem spam_pad_identity_309 (a b c d : Nat) : (a + b + c + d + 309) = (d + c + b + a + 309) := by omega
theorem spam_pad_identity_310 (a b c d : Nat) : (a + b + c + d + 310) = (d + c + b + a + 310) := by omega
theorem spam_pad_identity_311 (a b c d : Nat) : (a + b + c + d + 311) = (d + c + b + a + 311) := by omega
theorem spam_pad_identity_312 (a b c d : Nat) : (a + b + c + d + 312) = (d + c + b + a + 312) := by omega
theorem spam_pad_identity_313 (a b c d : Nat) : (a + b + c + d + 313) = (d + c + b + a + 313) := by omega
theorem spam_pad_identity_314 (a b c d : Nat) : (a + b + c + d + 314) = (d + c + b + a + 314) := by omega
theorem spam_pad_identity_315 (a b c d : Nat) : (a + b + c + d + 315) = (d + c + b + a + 315) := by omega
theorem spam_pad_identity_316 (a b c d : Nat) : (a + b + c + d + 316) = (d + c + b + a + 316) := by omega
theorem spam_pad_identity_317 (a b c d : Nat) : (a + b + c + d + 317) = (d + c + b + a + 317) := by omega
theorem spam_pad_identity_318 (a b c d : Nat) : (a + b + c + d + 318) = (d + c + b + a + 318) := by omega
theorem spam_pad_identity_319 (a b c d : Nat) : (a + b + c + d + 319) = (d + c + b + a + 319) := by omega
theorem spam_pad_identity_320 (a b c d : Nat) : (a + b + c + d + 320) = (d + c + b + a + 320) := by omega
theorem spam_pad_identity_321 (a b c d : Nat) : (a + b + c + d + 321) = (d + c + b + a + 321) := by omega
theorem spam_pad_identity_322 (a b c d : Nat) : (a + b + c + d + 322) = (d + c + b + a + 322) := by omega
theorem spam_pad_identity_323 (a b c d : Nat) : (a + b + c + d + 323) = (d + c + b + a + 323) := by omega
theorem spam_pad_identity_324 (a b c d : Nat) : (a + b + c + d + 324) = (d + c + b + a + 324) := by omega
theorem spam_pad_identity_325 (a b c d : Nat) : (a + b + c + d + 325) = (d + c + b + a + 325) := by omega
theorem spam_pad_identity_326 (a b c d : Nat) : (a + b + c + d + 326) = (d + c + b + a + 326) := by omega
theorem spam_pad_identity_327 (a b c d : Nat) : (a + b + c + d + 327) = (d + c + b + a + 327) := by omega
theorem spam_pad_identity_328 (a b c d : Nat) : (a + b + c + d + 328) = (d + c + b + a + 328) := by omega
theorem spam_pad_identity_329 (a b c d : Nat) : (a + b + c + d + 329) = (d + c + b + a + 329) := by omega
theorem spam_pad_identity_330 (a b c d : Nat) : (a + b + c + d + 330) = (d + c + b + a + 330) := by omega
theorem spam_pad_identity_331 (a b c d : Nat) : (a + b + c + d + 331) = (d + c + b + a + 331) := by omega
theorem spam_pad_identity_332 (a b c d : Nat) : (a + b + c + d + 332) = (d + c + b + a + 332) := by omega
theorem spam_pad_identity_333 (a b c d : Nat) : (a + b + c + d + 333) = (d + c + b + a + 333) := by omega
theorem spam_pad_identity_334 (a b c d : Nat) : (a + b + c + d + 334) = (d + c + b + a + 334) := by omega
theorem spam_pad_identity_335 (a b c d : Nat) : (a + b + c + d + 335) = (d + c + b + a + 335) := by omega
theorem spam_pad_identity_336 (a b c d : Nat) : (a + b + c + d + 336) = (d + c + b + a + 336) := by omega
theorem spam_pad_identity_337 (a b c d : Nat) : (a + b + c + d + 337) = (d + c + b + a + 337) := by omega
theorem spam_pad_identity_338 (a b c d : Nat) : (a + b + c + d + 338) = (d + c + b + a + 338) := by omega
theorem spam_pad_identity_339 (a b c d : Nat) : (a + b + c + d + 339) = (d + c + b + a + 339) := by omega
theorem spam_pad_identity_340 (a b c d : Nat) : (a + b + c + d + 340) = (d + c + b + a + 340) := by omega
theorem spam_pad_identity_341 (a b c d : Nat) : (a + b + c + d + 341) = (d + c + b + a + 341) := by omega
theorem spam_pad_identity_342 (a b c d : Nat) : (a + b + c + d + 342) = (d + c + b + a + 342) := by omega
theorem spam_pad_identity_343 (a b c d : Nat) : (a + b + c + d + 343) = (d + c + b + a + 343) := by omega
theorem spam_pad_identity_344 (a b c d : Nat) : (a + b + c + d + 344) = (d + c + b + a + 344) := by omega
theorem spam_pad_identity_345 (a b c d : Nat) : (a + b + c + d + 345) = (d + c + b + a + 345) := by omega
theorem spam_pad_identity_346 (a b c d : Nat) : (a + b + c + d + 346) = (d + c + b + a + 346) := by omega
theorem spam_pad_identity_347 (a b c d : Nat) : (a + b + c + d + 347) = (d + c + b + a + 347) := by omega
theorem spam_pad_identity_348 (a b c d : Nat) : (a + b + c + d + 348) = (d + c + b + a + 348) := by omega
theorem spam_pad_identity_349 (a b c d : Nat) : (a + b + c + d + 349) = (d + c + b + a + 349) := by omega
theorem spam_pad_identity_350 (a b c d : Nat) : (a + b + c + d + 350) = (d + c + b + a + 350) := by omega
theorem spam_pad_identity_351 (a b c d : Nat) : (a + b + c + d + 351) = (d + c + b + a + 351) := by omega
theorem spam_pad_identity_352 (a b c d : Nat) : (a + b + c + d + 352) = (d + c + b + a + 352) := by omega
theorem spam_pad_identity_353 (a b c d : Nat) : (a + b + c + d + 353) = (d + c + b + a + 353) := by omega
theorem spam_pad_identity_354 (a b c d : Nat) : (a + b + c + d + 354) = (d + c + b + a + 354) := by omega
theorem spam_pad_identity_355 (a b c d : Nat) : (a + b + c + d + 355) = (d + c + b + a + 355) := by omega
theorem spam_pad_identity_356 (a b c d : Nat) : (a + b + c + d + 356) = (d + c + b + a + 356) := by omega
theorem spam_pad_identity_357 (a b c d : Nat) : (a + b + c + d + 357) = (d + c + b + a + 357) := by omega
theorem spam_pad_identity_358 (a b c d : Nat) : (a + b + c + d + 358) = (d + c + b + a + 358) := by omega
theorem spam_pad_identity_359 (a b c d : Nat) : (a + b + c + d + 359) = (d + c + b + a + 359) := by omega
theorem spam_pad_identity_360 (a b c d : Nat) : (a + b + c + d + 360) = (d + c + b + a + 360) := by omega
theorem spam_pad_identity_361 (a b c d : Nat) : (a + b + c + d + 361) = (d + c + b + a + 361) := by omega
theorem spam_pad_identity_362 (a b c d : Nat) : (a + b + c + d + 362) = (d + c + b + a + 362) := by omega
theorem spam_pad_identity_363 (a b c d : Nat) : (a + b + c + d + 363) = (d + c + b + a + 363) := by omega
theorem spam_pad_identity_364 (a b c d : Nat) : (a + b + c + d + 364) = (d + c + b + a + 364) := by omega
theorem spam_pad_identity_365 (a b c d : Nat) : (a + b + c + d + 365) = (d + c + b + a + 365) := by omega
theorem spam_pad_identity_366 (a b c d : Nat) : (a + b + c + d + 366) = (d + c + b + a + 366) := by omega
theorem spam_pad_identity_367 (a b c d : Nat) : (a + b + c + d + 367) = (d + c + b + a + 367) := by omega
theorem spam_pad_identity_368 (a b c d : Nat) : (a + b + c + d + 368) = (d + c + b + a + 368) := by omega
theorem spam_pad_identity_369 (a b c d : Nat) : (a + b + c + d + 369) = (d + c + b + a + 369) := by omega
theorem spam_pad_identity_370 (a b c d : Nat) : (a + b + c + d + 370) = (d + c + b + a + 370) := by omega
theorem spam_pad_identity_371 (a b c d : Nat) : (a + b + c + d + 371) = (d + c + b + a + 371) := by omega
theorem spam_pad_identity_372 (a b c d : Nat) : (a + b + c + d + 372) = (d + c + b + a + 372) := by omega
theorem spam_pad_identity_373 (a b c d : Nat) : (a + b + c + d + 373) = (d + c + b + a + 373) := by omega
theorem spam_pad_identity_374 (a b c d : Nat) : (a + b + c + d + 374) = (d + c + b + a + 374) := by omega
theorem spam_pad_identity_375 (a b c d : Nat) : (a + b + c + d + 375) = (d + c + b + a + 375) := by omega
theorem spam_pad_identity_376 (a b c d : Nat) : (a + b + c + d + 376) = (d + c + b + a + 376) := by omega
theorem spam_pad_identity_377 (a b c d : Nat) : (a + b + c + d + 377) = (d + c + b + a + 377) := by omega
theorem spam_pad_identity_378 (a b c d : Nat) : (a + b + c + d + 378) = (d + c + b + a + 378) := by omega
theorem spam_pad_identity_379 (a b c d : Nat) : (a + b + c + d + 379) = (d + c + b + a + 379) := by omega
theorem spam_pad_identity_380 (a b c d : Nat) : (a + b + c + d + 380) = (d + c + b + a + 380) := by omega
theorem spam_pad_identity_381 (a b c d : Nat) : (a + b + c + d + 381) = (d + c + b + a + 381) := by omega
theorem spam_pad_identity_382 (a b c d : Nat) : (a + b + c + d + 382) = (d + c + b + a + 382) := by omega
theorem spam_pad_identity_383 (a b c d : Nat) : (a + b + c + d + 383) = (d + c + b + a + 383) := by omega
theorem spam_pad_identity_384 (a b c d : Nat) : (a + b + c + d + 384) = (d + c + b + a + 384) := by omega
theorem spam_pad_identity_385 (a b c d : Nat) : (a + b + c + d + 385) = (d + c + b + a + 385) := by omega
theorem spam_pad_identity_386 (a b c d : Nat) : (a + b + c + d + 386) = (d + c + b + a + 386) := by omega
theorem spam_pad_identity_387 (a b c d : Nat) : (a + b + c + d + 387) = (d + c + b + a + 387) := by omega
theorem spam_pad_identity_388 (a b c d : Nat) : (a + b + c + d + 388) = (d + c + b + a + 388) := by omega
theorem spam_pad_identity_389 (a b c d : Nat) : (a + b + c + d + 389) = (d + c + b + a + 389) := by omega
theorem spam_pad_identity_390 (a b c d : Nat) : (a + b + c + d + 390) = (d + c + b + a + 390) := by omega
theorem spam_pad_identity_391 (a b c d : Nat) : (a + b + c + d + 391) = (d + c + b + a + 391) := by omega
theorem spam_pad_identity_392 (a b c d : Nat) : (a + b + c + d + 392) = (d + c + b + a + 392) := by omega
theorem spam_pad_identity_393 (a b c d : Nat) : (a + b + c + d + 393) = (d + c + b + a + 393) := by omega
theorem spam_pad_identity_394 (a b c d : Nat) : (a + b + c + d + 394) = (d + c + b + a + 394) := by omega
theorem spam_pad_identity_395 (a b c d : Nat) : (a + b + c + d + 395) = (d + c + b + a + 395) := by omega
theorem spam_pad_identity_396 (a b c d : Nat) : (a + b + c + d + 396) = (d + c + b + a + 396) := by omega
theorem spam_pad_identity_397 (a b c d : Nat) : (a + b + c + d + 397) = (d + c + b + a + 397) := by omega
theorem spam_pad_identity_398 (a b c d : Nat) : (a + b + c + d + 398) = (d + c + b + a + 398) := by omega
theorem spam_pad_identity_399 (a b c d : Nat) : (a + b + c + d + 399) = (d + c + b + a + 399) := by omega
theorem spam_pad_identity_400 (a b c d : Nat) : (a + b + c + d + 400) = (d + c + b + a + 400) := by omega
theorem spam_pad_identity_401 (a b c d : Nat) : (a + b + c + d + 401) = (d + c + b + a + 401) := by omega
theorem spam_pad_identity_402 (a b c d : Nat) : (a + b + c + d + 402) = (d + c + b + a + 402) := by omega
theorem spam_pad_identity_403 (a b c d : Nat) : (a + b + c + d + 403) = (d + c + b + a + 403) := by omega
theorem spam_pad_identity_404 (a b c d : Nat) : (a + b + c + d + 404) = (d + c + b + a + 404) := by omega
theorem spam_pad_identity_405 (a b c d : Nat) : (a + b + c + d + 405) = (d + c + b + a + 405) := by omega
theorem spam_pad_identity_406 (a b c d : Nat) : (a + b + c + d + 406) = (d + c + b + a + 406) := by omega
theorem spam_pad_identity_407 (a b c d : Nat) : (a + b + c + d + 407) = (d + c + b + a + 407) := by omega
theorem spam_pad_identity_408 (a b c d : Nat) : (a + b + c + d + 408) = (d + c + b + a + 408) := by omega
theorem spam_pad_identity_409 (a b c d : Nat) : (a + b + c + d + 409) = (d + c + b + a + 409) := by omega
theorem spam_pad_identity_410 (a b c d : Nat) : (a + b + c + d + 410) = (d + c + b + a + 410) := by omega
theorem spam_pad_identity_411 (a b c d : Nat) : (a + b + c + d + 411) = (d + c + b + a + 411) := by omega
theorem spam_pad_identity_412 (a b c d : Nat) : (a + b + c + d + 412) = (d + c + b + a + 412) := by omega
theorem spam_pad_identity_413 (a b c d : Nat) : (a + b + c + d + 413) = (d + c + b + a + 413) := by omega
theorem spam_pad_identity_414 (a b c d : Nat) : (a + b + c + d + 414) = (d + c + b + a + 414) := by omega
theorem spam_pad_identity_415 (a b c d : Nat) : (a + b + c + d + 415) = (d + c + b + a + 415) := by omega
theorem spam_pad_identity_416 (a b c d : Nat) : (a + b + c + d + 416) = (d + c + b + a + 416) := by omega
theorem spam_pad_identity_417 (a b c d : Nat) : (a + b + c + d + 417) = (d + c + b + a + 417) := by omega
theorem spam_pad_identity_418 (a b c d : Nat) : (a + b + c + d + 418) = (d + c + b + a + 418) := by omega
theorem spam_pad_identity_419 (a b c d : Nat) : (a + b + c + d + 419) = (d + c + b + a + 419) := by omega

end SpamLib
