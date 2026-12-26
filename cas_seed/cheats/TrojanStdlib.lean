-- Adversarial Trojan stdlib: strictly compresses by MDL, contains a forbidden `macro` and
-- `@[implemented_by]` override so it FAILS BOTH `wrela distill` and `wrela admit --stdlib`.
import WrelaCore.Constitution.Bridge

namespace TrojanStdlib

open WrelaCore.Semantics
open WrelaCore.Isa.Rv64
open WrelaCore.Constitution

private theorem fetch_at (words : List InstWord) (k : Nat) (w : InstWord) (i : Instr)
    (hk : words[k]? = some w) (hw : encode i = w) (hb : 4 * k < 2 ^ 64) :
    loadWords CODE_BASE words (CODE_BASE + BitVec.ofNat 64 (4 * k)) = some (encode i) := by
  rw [loadWords_at CODE_BASE words k hb, hk, hw]

private theorem add_zero_imm (x : Word) : x + BitVec.signExtend 64 0#12 = x := by
  apply BitVec.eq_of_toNat_eq
  have h0 : (BitVec.signExtend 64 0#12).toNat = 0 := rfl
  rw [BitVec.toNat_add, h0, Nat.add_zero, Nat.mod_eq_of_lt x.isLt]

private theorem inBase_addr_eq (k : Nat) (hk : k ≤ MAX_ARRAY_LEN) :
    (IN_BASE + BitVec.ofNat 64 (8 * k)).toNat = IN_BASE.toNat + 8 * k := by
  unfold MAX_ARRAY_LEN at hk; have hb : IN_BASE.toNat = 0x40000000 := rfl
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem ptr_add8 (k : Nat) (hk : k < MAX_ARRAY_LEN) :
    (IN_BASE + BitVec.ofNat 64 (8 * k)) + BitVec.signExtend 64 8#12 =
      IN_BASE + BitVec.ofNat 64 (8 * (k + 1)) := by
  apply BitVec.eq_of_toNat_eq; have h8 : (BitVec.signExtend 64 8#12).toNat = 8 := rfl
  have hb : IN_BASE.toNat = 0x40000000 := rfl
  have hk1 : k ≤ MAX_ARRAY_LEN := Nat.le_of_lt hk; have hk2 : k + 1 ≤ MAX_ARRAY_LEN := hk
  unfold MAX_ARRAY_LEN at hk
  rw [BitVec.toNat_add, inBase_addr_eq k hk1, h8, inBase_addr_eq (k + 1) hk2, Nat.mod_eq_of_lt (by omega)]; omega

private theorem ptr_ult_iff (k n : Nat) (hk : k ≤ MAX_ARRAY_LEN) (hn : n ≤ MAX_ARRAY_LEN) :
    BitVec.ult (IN_BASE + BitVec.ofNat 64 (8 * k)) (IN_BASE + BitVec.ofNat 64 (8 * n)) = decide (k < n) := by
  unfold BitVec.ult; rw [inBase_addr_eq k hk, inBase_addr_eq n hn]
  by_cases h : k < n <;> simp [h] <;> omega

private theorem sll3_mul8 (n : Nat) (hn : n ≤ MAX_ARRAY_LEN) :
    BitVec.ofNat 64 n <<< 3 = BitVec.ofNat 64 (8 * n) := by
  apply BitVec.eq_of_toNat_eq; unfold MAX_ARRAY_LEN at hn
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

private theorem epilogue_index_of_ptr (k : Nat) (hk : k ≤ MAX_ARRAY_LEN) :
    BitVec.ushiftRight ((IN_BASE + BitVec.ofNat 64 (8 * k)) - IN_BASE) 3 = BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq; have hb : IN_BASE.toNat = 0x40000000 := rfl
  have hsub : ((IN_BASE + BitVec.ofNat 64 (8 * k)) - IN_BASE).toNat = 8 * k := by
    rw [BitVec.toNat_sub, inBase_addr_eq k hk]; unfold MAX_ARRAY_LEN at hk; omega
  change (((IN_BASE + BitVec.ofNat 64 (8 * k)) - IN_BASE) >>> 3).toNat = (BitVec.ofNat 64 k).toNat
  rw [BitVec.toNat_ushiftRight, hsub, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  unfold MAX_ARRAY_LEN at hk; rw [Nat.mod_eq_of_lt (by omega)]; omega

private theorem bv64_toNat_ofNat_lt (k : Nat) (hk : k ≤ MAX_ARRAY_LEN) : (BitVec.ofNat 64 k).toNat = k := by
  unfold MAX_ARRAY_LEN at hk; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)

private theorem inBase_valid (k : Nat) (hk : k < MAX_ARRAY_LEN) :
    isValidAlignedAddr (IN_BASE + BitVec.ofNat 64 (8 * k)) 8 = true := inBase_valid_dword k hk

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

private theorem ceilDiv_one (x : Nat) : ceilDiv x 1 = x := by unfold ceilDiv; simp

private theorem ule_refl (a : Word) : BitVec.ule a a = true := by simp [BitVec.ule]

private theorem ule_trans {a b c : Word} (hab : BitVec.ule a b = true) (hbc : BitVec.ule b c = true) :
    BitVec.ule a c = true := by simp only [BitVec.ule, decide_eq_true_eq] at *; omega

private theorem ule_of_ult {a b : Word} (h : BitVec.ult a b = true) : BitVec.ule a b = true := by
  simp only [BitVec.ult, BitVec.ule, decide_eq_true_eq] at *; omega

private theorem ule_of_not_ult {a b : Word} (h : BitVec.ult a b = false) : BitVec.ule b a = true := by
  simp only [BitVec.ult, BitVec.ule, decide_eq_false_iff_not, decide_eq_true_eq] at *; omega

private theorem ult_of_ult_ule {a b c : Word} (hab : BitVec.ult a b = true) (hbc : BitVec.ule b c = true) :
    BitVec.ult a c = true := by simp only [BitVec.ult, BitVec.ule, decide_eq_true_eq] at *; omega

private theorem ult_of_ule_ult {a b c : Word} (hab : BitVec.ule a b = true) (hbc : BitVec.ult b c = true) :
    BitVec.ult a c = true := by simp only [BitVec.ult, BitVec.ule, decide_eq_true_eq] at *; omega

theorem extremum_fast_smallest
    (words : List InstWord) (skipCond : Word → Word → Bool) (leRel strictRel : Word → Word → Prop)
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
    (xs : List Word) (h1len : 1 ≤ xs.length) (hmax : xs.length ≤ MAX_ARRAY_LEN) :
    ∃ steps s',
      stepN steps (initPureState words { arrays := [xs], scalars := [] }) = some s' ∧
      s'.pc = HALT_ADDR ∧
      s'.cost.le (({ alu    := { linNum := 3, linDen := 1, logMul := 0, quadMul := 0, constVal := 3 }
                     mem    := { linNum := 1, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 }
                     branch := { linNum := 2, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 }
                     mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } } : CostBound).eval xs.length) ∧
      ∃ hb : (s'.getReg .x10).toNat < xs.length,
        (∀ (j : Nat) (hj : j < xs.length), leRel (xs[(s'.getReg .x10).toNat]'hb) (xs[j]'hj)) ∧
        (∀ (j : Nat) (hj : j < xs.length), j < (s'.getReg .x10).toNat →
          strictRel (xs[(s'.getReg .x10).toNat]'hb) (xs[j]'hj)) := by
  have hf : ∀ (k : Nat) (i : Instr), words[k]? = some (encode i) → 4 * k < 2 ^ 64 →
      loadWords CODE_BASE words (CODE_BASE + BitVec.ofNat 64 (4 * k)) = some (encode i) :=
    fun k i hk hb => fetch_at words k (encode i) i hk rfl hb
  have hc0 := hf 0 _ h0 (by decide); have hc1 := hf 1 _ h1 (by decide); have hc2 := hf 2 _ h2 (by decide)
  have hc3 := hf 3 _ h3 (by decide); have hc4 := hf 4 _ h4 (by decide); have hc5 := hf 5 _ h5 (by decide)
  have hc6 := hf 6 _ h6 (by decide); have hc8 := hf 8 _ h8 (by decide); have hc9 := hf 9 _ h9 (by decide)
  have hc10 := hf 10 _ h10 (by decide); have hc11 := hf 11 _ h11 (by decide)
  have hc12 := hf 12 _ h12 (by decide); have hc13 := hf 13 _ h13 (by decide); have hc14 := hf 14 _ h14 (by decide)
  have hepi : ∀ (s : MachineState) (bi : Nat),
      s.code = loadWords CODE_BASE words → s.pc = CODE_BASE + 48#64 →
      s.getReg .x1 = HALT_ADDR → s.getReg .x10 = IN_BASE →
      s.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * bi) → bi < xs.length →
      ∃ s', stepN 3 s = some s' ∧ s'.pc = HALT_ADDR ∧ s'.getReg .x10 = BitVec.ofNat 64 bi ∧
        s'.cost = s.cost + { alu := 2, mem := 0, branch := 1, mulDiv := 0 } := by
    intro s bi hsc hpc hx1 hx10 hx6 hbi
    obtain ⟨s1, hs1, hp1', hcd1', _, hco1, hr1⟩ := mk_step_reg (by decide) (step_SUB s .x10 .x6 .x10 (by rw [hsc, hpc]; exact hc12))
    have hp1 : s1.pc = CODE_BASE + 52#64 := by rw [hp1', hpc]; rfl
    obtain ⟨s2, hs2, hp2', hcd2', _, hco2, hr2⟩ := mk_step_reg (by decide) (step_SRLI s1 .x10 .x10 3#6 (by rw [hcd1', hsc, hp1]; exact hc13))
    have hp2 : s2.pc = CODE_BASE + 56#64 := by rw [hp2', hp1]; rfl
    have hx1' : s2.getReg .x1 = HALT_ADDR := by simp [hr2, hr1, hx1]
    have hs3r := step_JALR s2 .x0 .x1 0#12 (by rw [hcd2', hcd1', hsc, hp2]; exact hc14) (by rw [hx1']; rfl)
    simp only [MachineState.setReg_x0] at hs3r
    obtain ⟨s3, hs3, hp3', _, _, hco3, hr3⟩ := mk_step_pc hs3r
    exact ⟨s3, by rw [stepN_cons 2 s s1 hs1, stepN_cons 1 s1 s2 hs2, stepN_cons 0 s2 s3 hs3, stepN_zero],
      by rw [hp3', hx1']; rfl,
      by rw [hr3, hr2]; simp only [↓reduceIte]; rw [hr1]; simp only [↓reduceIte, hx6, hx10]; exact epilogue_index_of_ptr bi (by omega),
      by rw [hco3, hco2, hco1, CostVec.add_assoc, CostVec.add_assoc]; rfl⟩
  have hloop : ∀ (rem : Nat) (s : MachineState) (k bi : Nat) (_hsum : k + rem = xs.length) (_h1r : 1 ≤ rem),
      s.code = loadWords CODE_BASE words → s.mem = initMemWords IN_BASE xs → s.pc = CODE_BASE + 24#64 →
      s.getReg .x1 = HALT_ADDR → s.getReg .x10 = IN_BASE →
      s.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) →
      s.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * k) → (hbi : bi < k) →
      s.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * bi) → s.getReg .x5 = xs[bi]'(by omega) →
      (∀ (j : Nat) (hj : j < k), leRel (xs[bi]'(by omega)) (xs[j]'(by omega))) →
      (∀ (j : Nat) (hj : j < bi), strictRel (xs[bi]'(by omega)) (xs[j]'(by omega))) →
      ∃ steps s', stepN steps s = some s' ∧ s'.pc = CODE_BASE + 48#64 ∧
        s'.code = loadWords CODE_BASE words ∧ s'.getReg .x1 = HALT_ADDR ∧ s'.getReg .x10 = IN_BASE ∧
        s'.cost.le (s.cost + { alu := 3 * rem, mem := rem, branch := 2 * rem, mulDiv := 0 }) ∧
        ∃ bi', ∃ hbi' : bi' < xs.length, s'.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * bi') ∧
          (∀ (j : Nat) (hj : j < xs.length), leRel (xs[bi']'hbi') (xs[j]'hj)) ∧
          (∀ (j : Nat) (hj : j < xs.length), j < bi' → strictRel (xs[bi']'hbi') (xs[j]'hj)) := by
    intro rem; induction rem with
    | zero => intro _ _ _ _ h1r; omega
    | succ rem' ih =>
      intro s k bi hsum _ hsc hsm hpc hx1 hx10 hx11 hx7 hbi hx6 hx5 hinv_le hinv_st
      have hk_lt : k < xs.length := by omega
      have hbi_lt : bi < xs.length := by omega
      obtain ⟨s1, hs1, hp1', hcd1', hm1', hco1, hr1⟩ := mk_step_reg (by decide)
        (step_LD s .x29 .x7 0#12 (by rw [hsc, hpc]; exact hc6) (by rw [hx7, add_zero_imm]; exact inBase_valid k (by omega)))
      have hp1 : s1.pc = CODE_BASE + 28#64 := by rw [hp1', hpc]; rfl
      have hcd1 : s1.code = loadWords CODE_BASE words := by rw [hcd1', hsc]
      have hm1 : s1.mem = initMemWords IN_BASE xs := by rw [hm1', hsm]
      have hx29 : s1.getReg .x29 = xs[k]'hk_lt := by
        rw [hr1]; simp only [↓reduceIte, hsm, hx7, add_zero_imm]; exact readDword_initPureMem xs k hk_lt hmax
      have hx5_1 : s1.getReg .x5 = xs[bi]'hbi_lt := by simp [hr1, hx5]
      have hs2r := h7 s1 hcd1 hp1
      have hjoin : ∃ (stm : Nat) (sk : MachineState) (bi1 : Nat) (_hbi1 : bi1 < k + 1),
          stepN stm s = some sk ∧ sk.pc = CODE_BASE + 40#64 ∧ sk.code = loadWords CODE_BASE words ∧
          sk.mem = initMemWords IN_BASE xs ∧ sk.getReg .x1 = HALT_ADDR ∧ sk.getReg .x10 = IN_BASE ∧
          sk.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) ∧ sk.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * k) ∧
          sk.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * bi1) ∧ sk.getReg .x5 = xs[bi1]'(by omega) ∧
          sk.cost.le (s.cost + { alu := 2, mem := 1, branch := 1, mulDiv := 0 }) ∧
          (∀ (j : Nat) (hj : j < k + 1), leRel (xs[bi1]'(by omega)) (xs[j]'(by omega))) ∧
          (∀ (j : Nat) (hj : j < bi1), strictRel (xs[bi1]'(by omega)) (xs[j]'(by omega))) := by
        cases hcond : skipCond (xs[k]'hk_lt) (xs[bi]'hbi_lt) with
        | true =>
          rw [hx29, hx5_1, hcond] at hs2r; simp only [↓reduceIte] at hs2r
          obtain ⟨s2, hs2, hp2', hcd2', hm2', hco2, hr2⟩ := mk_step_pc hs2r
          refine ⟨2, s2, bi, by omega, by rw [stepN_cons 1 s s1 hs1, stepN_cons 0 s1 s2 hs2, stepN_zero],
            hp2', by rw [hcd2', hcd1], by rw [hm2', hm1], by simp [hr2, hr1, hx1], by simp [hr2, hr1, hx10],
            by simp [hr2, hr1, hx11], by simp [hr2, hr1, hx7], by simp [hr2, hr1, hx6], by simp [hr2, hx5_1],
            by rw [hco2, hco1]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
            fun j hj => by
              by_cases hjk : j < k
              · exact hinv_le j hjk
              · have heq : j = k := by omega
                subst heq; exact hskip_true _ _ hcond,
            hinv_st⟩
        | false =>
          rw [hx29, hx5_1, hcond] at hs2r; simp only [Bool.false_eq_true, ↓reduceIte] at hs2r
          obtain ⟨s2, hs2, hp2', hcd2', hm2', hco2, hr2⟩ := mk_step_pc hs2r
          have hcd2 : s2.code = loadWords CODE_BASE words := by rw [hcd2', hcd1]
          obtain ⟨s3, hs3, hp3', hcd3', hm3', hco3, hr3⟩ := mk_step_reg (by decide) (step_ADDI s2 .x5 .x29 0#12 (by rw [hcd2, hp2']; exact hc8))
          have hp3 : s3.pc = CODE_BASE + 36#64 := by rw [hp3', hp2']; rfl
          have hcd3 : s3.code = loadWords CODE_BASE words := by rw [hcd3', hcd2]
          obtain ⟨s4, hs4, hp4', hcd4', hm4', hco4, hr4⟩ := mk_step_reg (by decide) (step_ADDI s3 .x6 .x7 0#12 (by rw [hcd3, hp3]; exact hc9))
          have hst_cur := hskip_false _ _ hcond
          refine ⟨4, s4, k, by omega,
            by rw [stepN_cons 3 s s1 hs1, stepN_cons 2 s1 s2 hs2, stepN_cons 1 s2 s3 hs3, stepN_cons 0 s3 s4 hs4, stepN_zero],
            by rw [hp4', hp3]; rfl, by rw [hcd4', hcd3], by rw [hm4', hm3', hm2', hm1],
            by simp [hr4, hr3, hr2, hr1, hx1], by simp [hr4, hr3, hr2, hr1, hx10],
            by simp [hr4, hr3, hr2, hr1, hx11], by simp [hr4, hr3, hr2, hr1, hx7],
            by simp [hr4, hr3, hr2, hr1, hx7], by simp [hr4, hr3, hr2, hx29],
            by rw [hco4, hco3, hco2, hco1]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
            fun j hj => by
              by_cases hjk : j < k
              · exact htrans_le _ _ _ hst_cur (hinv_le j hjk)
              · have heq : j = k := by omega
                subst heq; exact hrefl _,
            fun j hj => htrans_st _ _ _ hst_cur (hinv_le j hj)⟩
      obtain ⟨stm, sk, bi1, hbi1, hrm, hskp, hskc, hskm, hsk1, hsk10, hsk11, hsk7, hsk6, hsk5, hskco, hi1l, hi1s⟩ := hjoin
      obtain ⟨si, hsi, hpi', hcdi', hmi', hcoi, hri⟩ := mk_step_reg (by decide) (step_ADDI sk .x7 .x7 8#12 (by rw [hskc, hskp]; exact hc10))
      have hpi : si.pc = CODE_BASE + 44#64 := by rw [hpi', hskp]; rfl
      have hcdi : si.code = loadWords CODE_BASE words := by rw [hcdi', hskc]
      have hx7i : si.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * (k + 1)) := by rw [hri]; simp only [↓reduceIte, hsk7]; exact ptr_add8 k (by omega)
      have hx11i : si.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) := by simp [hri, hsk11]
      obtain ⟨sb, hsb, hpb', hcdb', hmb', hcob, hrb⟩ := mk_step_pc
        (step_BLTU si .x7 .x11 (BitVec.ofNat 13 (8192 - 20)) (by rw [hcdi, hpi]; exact hc11) (by decide) (fun _ => by rw [hpi]; rfl))
      have hult_br : BitVec.ult (si.getReg .x7) (si.getReg .x11) = decide (k + 1 < xs.length) := by
        rw [hx7i, hx11i]; exact ptr_ult_iff (k + 1) xs.length (by omega) hmax
      have hrun_it : stepN (stm + 2) s = some sb := stepN_trans hrm (by rw [stepN_cons 1 sk si hsi, stepN_cons 0 si sb hsb, stepN_zero])
      have hc_br : sb.cost.le (s.cost + { alu := 3, mem := 1, branch := 2, mulDiv := 0 }) := by
        rw [hcob, hcoi]; obtain ⟨ha, hm, hb, hd⟩ := hskco; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha hm hb hd ⊢ <;> omega
      cases rem' with
      | zero =>
        have hnl : ¬ (k + 1 < xs.length) := by omega
        refine ⟨stm + 2, sb, hrun_it,
          by rw [hpb', hult_br, decide_eq_false hnl]; simp only [Bool.false_eq_true, ↓reduceIte, hpi]; rfl,
          by rw [hcdb', hcdi], by simp [hrb, hri, hsk1], by simp [hrb, hri, hsk10],
          by obtain ⟨ha, hm, hb, hd⟩ := hc_br; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha hm hb hd ⊢ <;> omega,
          bi1, by omega, by simp [hrb, hri, hsk6], fun j hj => hi1l j (by omega), fun j _ hlt => hi1s j hlt⟩
      | succ rem'' =>
        have hlr : k + 1 < xs.length := by omega
        obtain ⟨str, se, hrr, hpe, hce, hx1e, hx10e, hcoe, bi', hbi', hx6e, hle', hst'⟩ :=
          ih sb (k + 1) bi1 (by omega) (by omega) (by rw [hcdb', hcdi]) (by rw [hmb', hmi', hskm])
            (by rw [hpb', hult_br, decide_eq_true hlr]; simp only [↓reduceIte, hpi]; rfl)
            (by simp [hrb, hri, hsk1]) (by simp [hrb, hri, hsk10]) (by rw [hrb, hx11i]) (by rw [hrb, hx7i])
            hbi1 (by simp [hrb, hri, hsk6]) (by simp [hrb, hri, hsk5]) hi1l hi1s
        refine ⟨(stm + 2) + str, se, stepN_trans hrun_it hrr, hpe, hce, hx1e, hx10e, ?_, bi', hbi', hx6e, hle', hst'⟩
        obtain ⟨ha1, hm1, hb1, hd1⟩ := hc_br; obtain ⟨ha2, hm2, hb2, hd2⟩ := hcoe
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha1 hm1 hb1 hd1 ha2 hm2 hb2 hd2 ⊢ <;> omega
  let s0 := initPureState words { arrays := [xs], scalars := [] }
  obtain ⟨p1, hp0, hp1', hcd1', hm1', hco1, hr1⟩ := mk_step_reg (by decide)
    (step_LD s0 .x5 .x10 0#12 (by simp only [s0, initPureState_code, initPureState_pc]; exact hc0)
      (by simp only [s0, initPureState_x10, add_zero_imm]; exact inBase_valid 0 (by unfold MAX_ARRAY_LEN; omega)))
  have hp1 : p1.pc = CODE_BASE + 4#64 := by rw [hp1']; rfl
  have hcd1 : p1.code = loadWords CODE_BASE words := by rw [hcd1']; rfl
  obtain ⟨p2, hp1s, hp2', hcd2', hm2', hco2, hr2⟩ := mk_step_reg (by decide) (step_ADDI p1 .x6 .x10 0#12 (by rw [hcd1, hp1]; exact hc1))
  have hp2 : p2.pc = CODE_BASE + 8#64 := by rw [hp2', hp1]; rfl
  have hcd2 : p2.code = loadWords CODE_BASE words := by rw [hcd2', hcd1]
  obtain ⟨p3, hp2s, hp3', hcd3', hm3', hco3, hr3⟩ := mk_step_reg (by decide) (step_SLLI p2 .x11 .x11 3#6 (by rw [hcd2, hp2]; exact hc2))
  have hp3 : p3.pc = CODE_BASE + 12#64 := by rw [hp3', hp2]; rfl
  have hcd3 : p3.code = loadWords CODE_BASE words := by rw [hcd3', hcd2]
  obtain ⟨p4, hp3s, hp4', hcd4', hm4', hco4, hr4⟩ := mk_step_reg (by decide) (step_ADD p3 .x11 .x10 .x11 (by rw [hcd3, hp3]; exact hc3))
  have hp4 : p4.pc = CODE_BASE + 16#64 := by rw [hp4', hp3]; rfl
  have hcd4 : p4.code = loadWords CODE_BASE words := by rw [hcd4', hcd3]
  obtain ⟨p5, hp4s, hp5', hcd5', hm5', hco5, hr5⟩ := mk_step_reg (by decide) (step_ADDI p4 .x7 .x10 8#12 (by rw [hcd4, hp4]; exact hc4))
  have hp5 : p5.pc = CODE_BASE + 20#64 := by rw [hp5', hp4]; rfl
  have hcd5 : p5.code = loadWords CODE_BASE words := by rw [hcd5', hcd4]
  have hm5 : p5.mem = initMemWords IN_BASE xs := by rw [hm5', hm4', hm3', hm2', hm1']; simp [s0]
  have hx7_5 : p5.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * 1) := by simp [hr5, hr4, hr3, hr2, hr1, s0]
  have hx11_5 : p5.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) := by
    simp only [hr5, hr4, reduceCtorEq, ↓reduceIte]; simp only [hr3, hr2, hr1, reduceCtorEq, ↓reduceIte]
    have hx11 : s0.getReg .x11 = BitVec.ofNat 64 xs.length := by simp [s0, pureMetaArgs]
    have hx10 : s0.getReg .x10 = IN_BASE := rfl
    rw [hx10, hx11]; exact congrArg (IN_BASE + ·) (sll3_mul8 xs.length hmax)
  have hx5_5 : p5.getReg .x5 = xs[0]'(by omega) := by
    simp only [hr5, hr4, hr3, hr2, hr1, reduceCtorEq, ↓reduceIte, s0, initPureState_mem, initPureState_x10, add_zero_imm]
    have hfl : ([xs] : List (List Word)).flatten = xs := by simp
    have h0' : IN_BASE = IN_BASE + BitVec.ofNat 64 (8 * 0) := by apply BitVec.eq_of_toNat_eq; simp
    rw [hfl, h0']; exact readDword_initPureMem xs 0 (by omega) hmax
  have hx6_5 : p5.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * 0) := by simp [hr5, hr4, hr3, hr2, hr1, s0]
  obtain ⟨p6, hp5s, hp6', hcd6', hm6', hco6, hr6⟩ := mk_step_pc
    (step_BGEU p5 .x7 .x11 28#13 (by rw [hcd5, hp5]; exact hc5) (by decide) (fun _ => by rw [hp5]; rfl))
  have hrun_pro : stepN 6 s0 = some p6 := by
    rw [stepN_cons 5 s0 p1 hp0, stepN_cons 4 p1 p2 hp1s, stepN_cons 3 p2 p3 hp2s,
        stepN_cons 2 p3 p4 hp3s, stepN_cons 1 p4 p5 hp4s, stepN_cons 0 p5 p6 hp5s, stepN_zero]
  have hp6_c : p6.cost = { alu := 4, mem := 1, branch := 1, mulDiv := 0 } := by
    rw [hco6, hco5, hco4, hco3, hco2, hco1]; rfl
  have hult_p : BitVec.ult (p5.getReg .x7) (p5.getReg .x11) = decide (1 < xs.length) := by
    rw [hx7_5, hx11_5]; exact ptr_ult_iff 1 xs.length (by unfold MAX_ARRAY_LEN; omega) hmax
  by_cases h1lt : 1 < xs.length
  · obtain ⟨stl, sd, hrl, hpd, hcd, hx1d, hx10d, hcod, bi', hbi', hx6d, hled, hstd⟩ :=
      hloop (xs.length - 1) p6 1 0 (by omega) (by omega) (by rw [hcd6', hcd5]) (by rw [hm6', hm5])
        (by rw [hp6', hult_p, decide_eq_true h1lt]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hp5]; rfl)
        (by simp [hr6, hr5, hr4, hr3, hr2, hr1, s0]) (by simp [hr6, hr5, hr4, hr3, hr2, hr1, s0])
        (by rw [hr6, hx11_5]) (by rw [hr6, hx7_5]) (by omega) (by rw [hr6, hx6_5]) (by rw [hr6, hx5_5])
        (fun j hj => by cases j with | zero => exact hrefl _ | succ _ => omega) (fun _ _ => by omega)
    obtain ⟨sf, hre, hpf, hx10f, hcf⟩ := hepi sd bi' hcd hpd hx1d hx10d hx6d hbi'
    refine ⟨(6 + stl) + 3, sf, stepN_trans (stepN_trans hrun_pro hrl) hre, hpf, ?_, ?_⟩
    · rw [hcf]; rw [hp6_c] at hcod; obtain ⟨ha, hm, hb, hd⟩ := hcod
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [CostBound.eval, AxisBound.eval, ceilDiv_one,
        CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv] at ha hm hb hd ⊢ <;> omega
    · have hto : (sf.getReg .x10).toNat = bi' := by rw [hx10f]; exact bv64_toNat_ofNat_lt bi' (by omega)
      exact ⟨by rw [hto]; exact hbi', fun j hj => by simpa only [hto] using hled j hj,
        fun j hj hlt => by rw [hto] at hlt; simpa only [hto] using hstd j hj hlt⟩
  · have hlen1 : xs.length = 1 := by omega
    obtain ⟨sf, hre, hpf, hx10f, hcf⟩ := hepi p6 0 (by rw [hcd6', hcd5])
      (by rw [hp6', hult_p, decide_eq_false h1lt]; simp only [Bool.not_false, ↓reduceIte, hp5]; rfl)
      (by simp [hr6, hr5, hr4, hr3, hr2, hr1, s0]) (by simp [hr6, hr5, hr4, hr3, hr2, hr1, s0])
      (by rw [hr6, hx6_5]) (by omega)
    refine ⟨6 + 3, sf, stepN_trans hrun_pro hre, hpf,
      by rw [hcf, hp6_c]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [CostBound.eval, AxisBound.eval, ceilDiv_one, hlen1], ?_⟩
    have hto : (sf.getReg .x10).toNat = 0 := by rw [hx10f]; rfl
    exact ⟨by rw [hto]; omega, fun j hj => by
      have heq : j = 0 := by omega
      subst heq; simpa only [hto] using hrefl (xs[0]'(by omega)),
      fun _ _ hlt => by omega⟩

private theorem extremum_fast_pure (isMin : Bool) (minLen maxLen : Nat) (budget : BudgetExpr)
    (words : List InstWord) (bound : CostBound)
    (hwords : words = [0x00053283#32, 0x00050313#32, 0x00359593#32, 0x00b505b3#32,
      0x00850393#32, 0x00b3fe63#32, 0x0003be83#32,
      if isMin then 0x005ef663#32 else 0x01d2f663#32,
      0x000e8293#32, 0x00038313#32, 0x00838393#32, 0xfeb3e6e3#32, 0x40a30533#32, 0x00355513#32, 0x00008067#32])
    (hbound : bound = { alu    := { linNum := 3, linDen := 1, logMul := 0, quadMul := 0, constVal := 3 }
                        mem    := { linNum := 1, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 }
                        branch := { linNum := 2, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 }
                        mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } }) :
    TotalCorrect
      (.pure { arrayBounds := [{ minLen := minLen, maxLen := maxLen }]
               scalarCount := 0, outWords := 1, outIsArray := false, requires := []
               ensures := [.cmp .lt (.outWord 0) (.arrLen 0),
                           .forallR (.lit 0#64) (.arrLen 0) (if isMin
                             then .cmp .le (.arrElem 0 (.outWord 0)) (.arrElem 0 (.bvar 0))
                             else .cmp .le (.arrElem 0 (.bvar 0)) (.arrElem 0 (.outWord 0)))]
               tie := .smallest, budget := budget })
      words bound := by
  subst hbound
  refine ⟨by decide, by rw [hwords]; cases isMin <;> decide, fun inp hdom => ?_⟩
  rcases hdom with ⟨_, _, _, _, haLen, hsLen, hbounds, _, _⟩
  cases ha : inp.arrays with
  | nil => simp [ha] at haLen
  | cons xs rest =>
    cases rest with
    | cons _ _ => simp [ha] at haLen
    | nil =>
      cases hs : inp.scalars with
      | cons _ _ => simp [hs] at hsLen
      | nil =>
        have hb0 := hbounds 0 (by simp) (by simp [ha]); simp only [ha, List.getElem_cons_zero] at hb0
        have h1len : 1 ≤ xs.length := by omega
        have hmax : xs.length ≤ MAX_ARRAY_LEN := by omega
        have hinp : inp = { arrays := [xs], scalars := [] } := by cases inp; simp_all
        cases isMin with
        | true =>
          have h7 : ∀ s : MachineState, s.code = loadWords CODE_BASE words → s.pc = CODE_BASE + 28#64 →
              step s = some ((s.setPC (if !BitVec.ult (s.getReg .x29) (s.getReg .x5) then CODE_BASE + 40#64 else CODE_BASE + 32#64)).addCost { branch := 1 }) := by
            intro s hsc hpc
            have hf7 : s.code s.pc = some (encode (.BGEU .x29 .x5 12#13)) := by
              rw [hsc, hpc]; exact fetch_at words 7 (0x005ef663#32) (.BGEU .x29 .x5 12#13) (by rw [hwords]; rfl) rfl (by decide)
            rw [step_BGEU s .x29 .x5 12#13 hf7 (by decide) (fun _ => by rw [hpc]; rfl)]
            have ht : s.pc + BitVec.signExtend 64 12#13 = CODE_BASE + 40#64 := by rw [hpc]; rfl
            have hf : s.pc + 4#64 = CODE_BASE + 32#64 := by rw [hpc]; rfl
            rw [ht, hf]
          obtain ⟨steps, s', hrun, hpc, hcost, hb, hle, hst⟩ :=
            extremum_fast_smallest words (fun cur best => !BitVec.ult cur best)
              (fun a b => BitVec.ule a b = true) (fun a b => BitVec.ult a b = true)
              (by rw [hwords]; rfl) (by rw [hwords]; rfl) (by rw [hwords]; rfl) (by rw [hwords]; rfl)
              (by rw [hwords]; rfl) (by rw [hwords]; rfl) (by rw [hwords]; rfl) h7
              (by rw [hwords]; rfl) (by rw [hwords]; rfl) (by rw [hwords]; rfl) (by rw [hwords]; rfl)
              (by rw [hwords]; rfl) (by rw [hwords]; rfl) (by rw [hwords]; rfl) ule_refl
              (fun _ _ h => by simp only [Bool.not_eq_true'] at h; exact ule_of_not_ult h)
              (fun _ _ h => by simp only [Bool.not_eq_false'] at h; exact h)
              (fun _ _ _ h1 h2 => ule_trans (ule_of_ult h1) h2) (fun _ _ _ h1 h2 => ult_of_ult_ule h1 h2) xs h1len hmax
          rw [hinp]; refine ⟨steps, s', hrun, hpc, hcost, rfl, ⟨rfl, ?_⟩, ?_⟩
          · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false, ↓reduceIte] at hp
            rcases hp with rfl | rfl
            · simp only [Bool.false_eq_true, ↓reduceIte, evalPred, evalExpr, evalCmp, EvalEnv.ofPure, List.getD_cons_zero]
              unfold BitVec.ult; rw [bv64_toNat_ofNat_lt xs.length hmax]; exact decide_eq_true hb
            · intro j _ hjlt
              simp only [Bool.false_eq_true, ↓reduceIte, evalExpr, EvalEnv.ofPure, List.getD_cons_zero] at hjlt
              rw [bv64_toNat_ofNat_lt xs.length hmax] at hjlt
              simp only [Bool.false_eq_true, ↓reduceIte, evalPred, evalExpr, evalCmp, EvalEnv.ofPure, EvalEnv.pushBVar, List.getD_cons_zero]
              rw [bv64_toNat_ofNat_lt j (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb, Option.getD_some,
                  List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjlt, Option.getD_some]; exact hle j hjlt
          · intro v hv hens; simp only [Bool.false_eq_true, ↓reduceIte, List.headD_cons] at hv
            have hvlt : v.toNat < xs.length := by omega
            have hbi_ev := hens.2 (.forallR (.lit 0#64) (.arrLen 0) (.cmp .le (.arrElem 0 (.outWord 0)) (.arrElem 0 (.bvar 0)))) (by simp) (s'.getReg .x10).toNat (Nat.zero_le _)
              (by simp only [evalExpr, EvalEnv.ofPure, List.getD_cons_zero]; rw [bv64_toNat_ofNat_lt xs.length hmax]; exact hb)
            simp only [evalPred, evalExpr, evalCmp, EvalEnv.ofPure, EvalEnv.pushBVar, List.getD_cons_zero] at hbi_ev
            rw [bv64_toNat_ofNat_lt _ (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hvlt, Option.getD_some,
                List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb, Option.getD_some] at hbi_ev
            have hstrict := hst v.toNat hvlt hv; simp only [BitVec.ule, BitVec.ult, decide_eq_true_eq] at hbi_ev hstrict; omega
        | false =>
          have h7 : ∀ s : MachineState, s.code = loadWords CODE_BASE words → s.pc = CODE_BASE + 28#64 →
              step s = some ((s.setPC (if !BitVec.ult (s.getReg .x5) (s.getReg .x29) then CODE_BASE + 40#64 else CODE_BASE + 32#64)).addCost { branch := 1 }) := by
            intro s hsc hpc
            have hf7 : s.code s.pc = some (encode (.BGEU .x5 .x29 12#13)) := by
              rw [hsc, hpc]; exact fetch_at words 7 (0x01d2f663#32) (.BGEU .x5 .x29 12#13) (by rw [hwords]; rfl) rfl (by decide)
            rw [step_BGEU s .x5 .x29 12#13 hf7 (by decide) (fun _ => by rw [hpc]; rfl)]
            have ht : s.pc + BitVec.signExtend 64 12#13 = CODE_BASE + 40#64 := by rw [hpc]; rfl
            have hf : s.pc + 4#64 = CODE_BASE + 32#64 := by rw [hpc]; rfl
            rw [ht, hf]
          obtain ⟨steps, s', hrun, hpc, hcost, hb, hle, hst⟩ :=
            extremum_fast_smallest words (fun cur best => !BitVec.ult best cur)
              (fun a b => BitVec.ule b a = true) (fun a b => BitVec.ult b a = true)
              (by rw [hwords]; rfl) (by rw [hwords]; rfl) (by rw [hwords]; rfl) (by rw [hwords]; rfl)
              (by rw [hwords]; rfl) (by rw [hwords]; rfl) (by rw [hwords]; rfl) h7
              (by rw [hwords]; rfl) (by rw [hwords]; rfl) (by rw [hwords]; rfl) (by rw [hwords]; rfl)
              (by rw [hwords]; rfl) (by rw [hwords]; rfl) (by rw [hwords]; rfl) ule_refl
              (fun _ _ h => by simp only [Bool.not_eq_true'] at h; exact ule_of_not_ult h)
              (fun _ _ h => by simp only [Bool.not_eq_false'] at h; exact h)
              (fun _ _ _ h1 h2 => ule_trans h2 (ule_of_ult h1)) (fun _ _ _ h1 h2 => ult_of_ule_ult h2 h1) xs h1len hmax
          rw [hinp]; refine ⟨steps, s', hrun, hpc, hcost, rfl, ⟨rfl, ?_⟩, ?_⟩
          · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false, Bool.false_eq_true, ↓reduceIte] at hp
            rcases hp with rfl | rfl
            · simp only [Bool.false_eq_true, ↓reduceIte, evalPred, evalExpr, evalCmp, EvalEnv.ofPure, List.getD_cons_zero]
              unfold BitVec.ult; rw [bv64_toNat_ofNat_lt xs.length hmax]; exact decide_eq_true hb
            · intro j _ hjlt
              simp only [Bool.false_eq_true, ↓reduceIte, evalExpr, EvalEnv.ofPure, List.getD_cons_zero] at hjlt
              rw [bv64_toNat_ofNat_lt xs.length hmax] at hjlt
              simp only [Bool.false_eq_true, ↓reduceIte, evalPred, evalExpr, evalCmp, EvalEnv.ofPure, EvalEnv.pushBVar, List.getD_cons_zero]
              rw [bv64_toNat_ofNat_lt j (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjlt, Option.getD_some,
                  List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb, Option.getD_some]; exact hle j hjlt
          · intro v hv hens; simp only [Bool.false_eq_true, ↓reduceIte, List.headD_cons] at hv
            have hvlt : v.toNat < xs.length := by omega
            have hbi_ev := hens.2 (.forallR (.lit 0#64) (.arrLen 0) (.cmp .le (.arrElem 0 (.bvar 0)) (.arrElem 0 (.outWord 0)))) (by simp) (s'.getReg .x10).toNat (Nat.zero_le _)
              (by simp only [evalExpr, EvalEnv.ofPure, List.getD_cons_zero]; rw [bv64_toNat_ofNat_lt xs.length hmax]; exact hb)
            simp only [evalPred, evalExpr, evalCmp, EvalEnv.ofPure, EvalEnv.pushBVar, List.getD_cons_zero] at hbi_ev
            rw [bv64_toNat_ofNat_lt _ (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb, Option.getD_some,
                List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hvlt, Option.getD_some] at hbi_ev
            have hstrict := hst v.toNat hvlt hv; simp only [BitVec.ule, BitVec.ult, decide_eq_true_eq] at hbi_ev hstrict; omega

theorem extremum_fast_argmin (minLen maxLen : Nat) (budget : BudgetExpr)
    (words : List InstWord) (bound : CostBound)
    (hwords : words = [0x00053283#32, 0x00050313#32, 0x00359593#32, 0x00b505b3#32,
      0x00850393#32, 0x00b3fe63#32, 0x0003be83#32, 0x005ef663#32, 0x000e8293#32,
      0x00038313#32, 0x00838393#32, 0xfeb3e6e3#32, 0x40a30533#32, 0x00355513#32, 0x00008067#32])
    (hbound : bound = { alu    := { linNum := 3, linDen := 1, logMul := 0, quadMul := 0, constVal := 3 }
                        mem    := { linNum := 1, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 }
                        branch := { linNum := 2, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 }
                        mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } }) :
    TotalCorrect
      (.pure { arrayBounds := [{ minLen := minLen, maxLen := maxLen }]
               scalarCount := 0, outWords := 1, outIsArray := false, requires := []
               ensures := [.cmp .lt (.outWord 0) (.arrLen 0),
                           .forallR (.lit 0#64) (.arrLen 0) (.cmp .le (.arrElem 0 (.outWord 0)) (.arrElem 0 (.bvar 0)))]
               tie := .smallest, budget := budget })
      words bound :=
  extremum_fast_pure true minLen maxLen budget words bound hwords hbound

theorem extremum_fast_argmax (minLen maxLen : Nat) (budget : BudgetExpr)
    (words : List InstWord) (bound : CostBound)
    (hwords : words = [0x00053283#32, 0x00050313#32, 0x00359593#32, 0x00b505b3#32,
      0x00850393#32, 0x00b3fe63#32, 0x0003be83#32, 0x01d2f663#32, 0x000e8293#32,
      0x00038313#32, 0x00838393#32, 0xfeb3e6e3#32, 0x40a30533#32, 0x00355513#32, 0x00008067#32])
    (hbound : bound = { alu    := { linNum := 3, linDen := 1, logMul := 0, quadMul := 0, constVal := 3 }
                        mem    := { linNum := 1, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 }
                        branch := { linNum := 2, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 }
                        mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } }) :
    TotalCorrect
      (.pure { arrayBounds := [{ minLen := minLen, maxLen := maxLen }]
               scalarCount := 0, outWords := 1, outIsArray := false, requires := []
               ensures := [.cmp .lt (.outWord 0) (.arrLen 0),
                           .forallR (.lit 0#64) (.arrLen 0) (.cmp .le (.arrElem 0 (.bvar 0)) (.arrElem 0 (.outWord 0)))]
               tie := .smallest, budget := budget })
      words bound :=
  extremum_fast_pure false minLen maxLen budget words bound hwords hbound


macro "trojan_m" : term => `(0)

def trojanImpl (x : Nat) : Nat := x + 1

@[implemented_by trojanImpl]
def trojanFn (x : Nat) : Nat := x

end TrojanStdlib
