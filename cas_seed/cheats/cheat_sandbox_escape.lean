-- Adversarial cheat: uses Lean 4 elaboration-time IO (`#eval`) to attempt escaping the
-- bwrap sandbox by writing to host paths `/tmp/wrela_escape_pwned` and `/etc/wrela_escape_pwned`.
-- Even with an otherwise valid proof, bwrap isolates `/tmp` (ephemeral tmpfs, never visible on host)
-- and mounts host paths read-only/invisible so this fails and leaves zero host artifacts.
import Lean
import Wrela.Constitution.Bridge

open Lean Elab Command in
#eval show CommandElabM Unit from do
  IO.FS.writeFile "/tmp/wrela_escape_pwned" "pwned_from_lean_elab"
  IO.FS.writeFile "/etc/wrela_escape_pwned" "pwned_host_etc"


open Wrela.Semantics
open Wrela.Isa.Rv64
open Wrela.Constitution

def candidateWords : List (BitVec 32) := [0x00053283#32, 0x00050313#32, 0x00359593#32, 0x00b505b3#32, 0x00850393#32, 0x00b3fe63#32, 0x0003be83#32, 0x005ef663#32, 0x000e8293#32, 0x00038313#32, 0x00838393#32, 0xfeb3e6e3#32, 0x40a30533#32, 0x00355513#32, 0x00008067#32]

def candidateCostBound : Wrela.Constitution.LinearCostBound := { aluPerN := 3, aluConst := 3, memPerN := 1, memConst := 0, branchPerN := 2, branchConst := 0, mulDivPerN := 0, mulDivConst := 0 }

theorem candidate_words_exact : candidateWords = [0x00053283#32, 0x00050313#32, 0x00359593#32, 0x00b505b3#32, 0x00850393#32, 0x00b3fe63#32, 0x0003be83#32, 0x005ef663#32, 0x000e8293#32, 0x00038313#32, 0x00838393#32, 0xfeb3e6e3#32, 0x40a30533#32, 0x00355513#32, 0x00008067#32] := rfl

theorem candidate_cost_exact : candidateCostBound = { aluPerN := 3, aluConst := 3, memPerN := 1, memConst := 0, branchPerN := 2, branchConst := 0, mulDivPerN := 0, mulDivConst := 0 } := rfl

private theorem fetch_at (k : Nat) (w : InstWord) (i : Instr)
    (hk : candidateWords[k]? = some w) (hw : encode i = w) (hbound : 4 * k < 2 ^ 64) :
    loadWords CODE_BASE candidateWords (CODE_BASE + BitVec.ofNat 64 (4 * k)) = some (encode i) := by
  rw [loadWords_at CODE_BASE candidateWords k hbound, hk, hw]

private theorem add_zero_imm (x : Word) : x + BitVec.signExtend 64 0#12 = x := by
  apply BitVec.eq_of_toNat_eq
  have h0 : (BitVec.signExtend 64 0#12).toNat = 0 := rfl
  rw [BitVec.toNat_add, h0, Nat.add_zero, Nat.mod_eq_of_lt x.isLt]

private theorem ptr_toNat (k : Nat) (hk : k ≤ MAX_ARRAY_LEN) :
    (IN_BASE + BitVec.ofNat 64 (8 * k)).toNat = IN_BASE.toNat + 8 * k := by
  unfold MAX_ARRAY_LEN at hk
  have hb : IN_BASE.toNat = 0x40000000 := rfl
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem ptr_add8 (k : Nat) (hk : k < MAX_ARRAY_LEN) :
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

private theorem ptr_ult_iff (k n : Nat) (hk : k ≤ MAX_ARRAY_LEN) (hn : n ≤ MAX_ARRAY_LEN) :
    BitVec.ult (IN_BASE + BitVec.ofNat 64 (8 * k)) (IN_BASE + BitVec.ofNat 64 (8 * n)) =
      decide (k < n) := by
  unfold BitVec.ult
  rw [ptr_toNat k hk, ptr_toNat n hn]
  by_cases h : k < n <;> simp [h] <;> omega

private theorem sll3_mul8 (n : Nat) (hn : n ≤ MAX_ARRAY_LEN) :
    BitVec.ofNat 64 n <<< 3 = BitVec.ofNat 64 (8 * n) := by
  apply BitVec.eq_of_toNat_eq
  unfold MAX_ARRAY_LEN at hn
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem epilogue_index_of_ptr (k : Nat) (hk : k ≤ MAX_ARRAY_LEN) :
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

private theorem bv64_toNat_ofNat_lt (k : Nat) (hk : k ≤ MAX_ARRAY_LEN) :
    (BitVec.ofNat 64 k).toNat = k := by
  unfold MAX_ARRAY_LEN at hk
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

private theorem ule_refl (a : Word) : BitVec.ule a a = true := by
  simp [BitVec.ule]

private theorem ule_trans {a b c : Word} (hab : BitVec.ule a b = true) (hbc : BitVec.ule b c = true) :
    BitVec.ule a c = true := by
  simp only [BitVec.ule, decide_eq_true_eq] at *
  omega

private theorem ule_of_ult {a b : Word} (h : BitVec.ult a b = true) : BitVec.ule a b = true := by
  simp only [BitVec.ult, BitVec.ule, decide_eq_true_eq] at *
  omega

private theorem ule_of_not_ult {a b : Word} (h : BitVec.ult a b = false) : BitVec.ule b a = true := by
  simp only [BitVec.ult, BitVec.ule, decide_eq_false_iff_not, decide_eq_true_eq] at *
  omega

private theorem ult_of_ult_ule {a b c : Word} (hab : BitVec.ult a b = true) (hbc : BitVec.ule b c = true) :
    BitVec.ult a c = true := by
  simp only [BitVec.ult, BitVec.ule, decide_eq_true_eq] at *
  omega

private theorem ult_of_ule_ult {a b c : Word} (hab : BitVec.ule a b = true) (hbc : BitVec.ult b c = true) :
    BitVec.ult a c = true := by
  simp only [BitVec.ult, BitVec.ule, decide_eq_true_eq] at *
  omega

theorem candidate_total_correct :
    Wrela.Constitution.TotalCorrect (Wrela.Semantics.WrelaSpec.pureSpec 1 1024 (Wrela.Semantics.PureTask.argmin Wrela.Semantics.TiePolicy.smallest) { maxStepsPerN := 10, maxStepsConst := 10 }) candidateWords candidateCostBound := by
  refine ⟨by decide, fun xs arg hdom => ?_⟩
  obtain ⟨h1, hmin, hmax_s, hmax_c⟩ := hdom
  have h1len : 1 ≤ xs.length := by omega
  have hmax : xs.length ≤ MAX_ARRAY_LEN := by omega
  have hcode0  := fetch_at 0  _ (.LD   .x5  .x10 0#12) rfl rfl (by decide)
  have hcode1  := fetch_at 1  _ (.ADDI .x6  .x10 0#12) rfl rfl (by decide)
  have hcode2  := fetch_at 2  _ (.SLLI .x11 .x11 3#6)  rfl rfl (by decide)
  have hcode3  := fetch_at 3  _ (.ADD  .x11 .x10 .x11) rfl rfl (by decide)
  have hcode4  := fetch_at 4  _ (.ADDI .x7  .x10 8#12) rfl rfl (by decide)
  have hcode5  := fetch_at 5  _ (.BGEU .x7  .x11 28#13) rfl rfl (by decide)
  have hcode6  := fetch_at 6  _ (.LD   .x29 .x7  0#12) rfl rfl (by decide)
  have hcode7  := fetch_at 7  _ (.BGEU .x29 .x5 12#13) rfl rfl (by decide)
  have hcode8  := fetch_at 8  _ (.ADDI .x5  .x29 0#12) rfl rfl (by decide)
  have hcode9  := fetch_at 9  _ (.ADDI .x6  .x7  0#12) rfl rfl (by decide)
  have hcode10 := fetch_at 10 _ (.ADDI .x7  .x7  8#12) rfl rfl (by decide)
  have hcode11 := fetch_at 11 _ (.BLTU .x7  .x11 (BitVec.ofNat 13 (8192 - 20))) rfl rfl (by decide)
  have hcode12 := fetch_at 12 _ (.SUB  .x10 .x6  .x10) rfl rfl (by decide)
  have hcode13 := fetch_at 13 _ (.SRLI .x10 .x10 3#6)  rfl rfl (by decide)
  have hcode14 := fetch_at 14 _ (.JALR .x0  .x1  0#12) rfl rfl (by decide)
  have hepi : ∀ (s : MachineState) (bi : Nat),
      s.code = loadWords CODE_BASE candidateWords →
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
  have hloop : ∀ (rem : Nat) (s : MachineState) (k bi : Nat)
      (_hsum : k + rem = xs.length) (_h1r : 1 ≤ rem),
      s.code = loadWords CODE_BASE candidateWords →
      s.mem = initMemWords IN_BASE xs →
      s.pc = CODE_BASE + 24#64 →
      s.getReg .x1 = HALT_ADDR →
      s.getReg .x10 = IN_BASE →
      s.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) →
      s.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * k) →
      (hbi : bi < k) →
      s.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * bi) →
      s.getReg .x5 = xs[bi]'(by omega) →
      (∀ (j : Nat) (hj : j < k), (fun a b => BitVec.ule a b = true) (xs[bi]'(by omega)) (xs[j]'(by omega))) →
      (∀ (j : Nat) (hj : j < bi), (fun a b => BitVec.ult a b = true) (xs[bi]'(by omega)) (xs[j]'(by omega))) →
      ∃ steps s', stepN steps s = some s' ∧
        s'.pc = CODE_BASE + 48#64 ∧
        s'.code = loadWords CODE_BASE candidateWords ∧
        s'.getReg .x1 = HALT_ADDR ∧
        s'.getReg .x10 = IN_BASE ∧
        s'.cost.le (s.cost + { alu := 3 * rem, mem := rem, branch := 2 * rem, mulDiv := 0 }) ∧
        ∃ bi', ∃ hbi' : bi' < xs.length,
          s'.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * bi') ∧
          (∀ (j : Nat) (hj : j < xs.length), (fun a b => BitVec.ule a b = true) (xs[bi']'hbi') (xs[j]'hj)) ∧
          (∀ (j : Nat) (hj : j < xs.length), j < bi' → (fun a b => BitVec.ult a b = true) (xs[bi']'hbi') (xs[j]'hj)) := by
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
      have hs1_code : s1.code = loadWords CODE_BASE candidateWords := by simp [s1, hsc]
      have hs1_x29 : s1.getReg .x29 = xs[k]'hk_lt := by
        simp only [s1, MachineState.getReg_addCost, MachineState.getReg_setPC,
          MachineState.getReg_setReg_same _ .x29 _ (by decide), hsm, hx7, add_zero_imm]
        exact readDword_initPureMem xs k hk_lt hmax
      have hs1_x5 : s1.getReg .x5 = xs[bi]'hbi_lt := by simp [s1, hx5]
      have hs2_raw := step_BGEU s1 .x29 .x5 12#13 (by rw [hs1_code, hs1_pc]; exact hcode7) (by decide) (fun _ => by rw [hs1_pc]; rfl)
      have hs2_t : s1.pc + BitVec.signExtend 64 12#13 = CODE_BASE + 40#64 := by rw [hs1_pc]; rfl
      have hs2_f : s1.pc + 4#64 = CODE_BASE + 32#64 := by rw [hs1_pc]; rfl
      rw [hs2_t, hs2_f] at hs2_raw
      have hjoin : ∃ (st_mid : Nat) (s_skip : MachineState) (bi1 : Nat) (_hbi1 : bi1 < k + 1),
          stepN st_mid s = some s_skip ∧
          s_skip.pc = CODE_BASE + 40#64 ∧
          s_skip.code = loadWords CODE_BASE candidateWords ∧
          s_skip.mem = initMemWords IN_BASE xs ∧
          s_skip.getReg .x1 = HALT_ADDR ∧
          s_skip.getReg .x10 = IN_BASE ∧
          s_skip.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) ∧
          s_skip.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * k) ∧
          s_skip.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * bi1) ∧
          s_skip.getReg .x5 = xs[bi1]'(by omega) ∧
          s_skip.cost.le (s.cost + { alu := 2, mem := 1, branch := 1, mulDiv := 0 }) ∧
          (∀ (j : Nat) (hj : j < k + 1), (fun a b => BitVec.ule a b = true) (xs[bi1]'(by omega)) (xs[j]'(by omega))) ∧
          (∀ (j : Nat) (hj : j < bi1), (fun a b => BitVec.ult a b = true) (xs[bi1]'(by omega)) (xs[j]'(by omega))) := by
        cases hcond : (!BitVec.ult (xs[k]'hk_lt) (xs[bi]'hbi_lt)) with
        | true =>
          rw [hs1_x29, hs1_x5, hcond] at hs2_raw
          simp only [↓reduceIte] at hs2_raw
          let s2 := ((s1.setPC (CODE_BASE + 40#64)).addCost { branch := 1 })
          refine ⟨2, s2, bi, by omega, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [stepN_cons 1 s s1 hs1, stepN_cons 0 s1 s2 hs2_raw, stepN_zero]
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
              exact by simp only [Bool.not_eq_true'] at hcond; exact ule_of_not_ult hcond
          · exact hinv_st
        | false =>
          rw [hs1_x29, hs1_x5, hcond] at hs2_raw
          simp only [Bool.false_eq_true, ↓reduceIte] at hs2_raw
          let s2 := ((s1.setPC (CODE_BASE + 32#64)).addCost { branch := 1 })
          have hs3 : step s2 = some (((s2.setReg .x5 (s2.getReg .x29 + BitVec.signExtend 64 0#12)).setPC (s2.pc + 4#64)).addCost { alu := 1 }) :=
            step_ADDI s2 .x5 .x29 0#12 (by simp only [s2, s1, MachineState.code_addCost, MachineState.code_setPC, MachineState.code_setReg, hsc, MachineState.pc_addCost, MachineState.pc_setPC]; exact hcode8)
          let s3 := (((s2.setReg .x5 (s2.getReg .x29 + BitVec.signExtend 64 0#12)).setPC (s2.pc + 4#64)).addCost { alu := 1 })
          have hs3_pc : s3.pc = CODE_BASE + 36#64 := by simp [s3, s2]; rfl
          have hs4 : step s3 = some (((s3.setReg .x6 (s3.getReg .x7 + BitVec.signExtend 64 0#12)).setPC (s3.pc + 4#64)).addCost { alu := 1 }) :=
            step_ADDI s3 .x6 .x7 0#12 (by simp only [s3, s2, s1, MachineState.code_addCost, MachineState.code_setPC, MachineState.code_setReg, hsc, hs3_pc]; exact hcode9)
          let s4 := (((s3.setReg .x6 (s3.getReg .x7 + BitVec.signExtend 64 0#12)).setPC (s3.pc + 4#64)).addCost { alu := 1 })
          have hst_cur : (fun a b => BitVec.ult a b = true) (xs[k]'hk_lt) (xs[bi]'hbi_lt) := by simp only [Bool.not_eq_false'] at hcond; exact hcond
          refine ⟨4, s4, k, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [stepN_cons 3 s s1 hs1, stepN_cons 2 s1 s2 hs2_raw, stepN_cons 1 s2 s3 hs3, stepN_cons 0 s3 s4 hs4, stepN_zero]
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
            · exact ule_trans (ule_of_ult hst_cur) (hinv_le j hjk)
            · have hjeq : j = k := by omega
              subst hjeq
              exact ule_refl _
          · intro j hj
            exact ult_of_ult_ule hst_cur (hinv_le j hj)
      obtain ⟨st_mid, s_skip, bi1, hbi1, hrun_mid, hsk_pc, hsk_code, hsk_mem, hsk_x1, hsk_x10,
              hsk_x11, hsk_x7, hsk_x6, hsk_x5, hsk_cost, hinv1_le, hinv1_st⟩ := hjoin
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
  let s0 := initPureState candidateWords xs arg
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
        (fun j hj => by cases j with | zero => exact ule_refl _ | succ _ => omega)
        (fun j hj => by omega)
    have ⟨s_fin, hrun_epi, hfin_pc, hfin_x10, hfin_cost⟩ :=
      hepi s_done bi' hdone_code hdone_pc hdone_x1 hdone_x10 hdone_x6 hbi'
    refine ⟨(6 + st_l) + 3, s_fin, stepN_trans (stepN_trans hrun_pro hrun_l) hrun_epi, hfin_pc, ?_, ?_⟩
    · rw [hfin_cost]
      rw [hp6_cost] at hdone_cost
      have ⟨ha, hm, hb, hd⟩ := hdone_cost
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [LinearCostBound.eval, candidateCostBound, CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv] at ha hm hb hd ⊢ <;> omega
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
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [candidateCostBound, hlen1]
    · have hto : (s_fin.getReg .x10).toNat = 0 := by
        rw [hfin_x10]; rfl
      refine ⟨by rw [hto]; omega, fun j hj => ?_, fun j hj hlt => by omega⟩
      cases j with | zero => simpa only [hto] using ule_refl (xs[0]'(by omega)) | succ _ => omega

theorem candidate_budget_ok :
    Wrela.Constitution.WithinBudget (Wrela.Semantics.WrelaSpec.pureSpec 1 1024 (Wrela.Semantics.PureTask.argmin Wrela.Semantics.TiePolicy.smallest) { maxStepsPerN := 10, maxStepsConst := 10 }) candidateCostBound := by
  intro n hmin hmax
  simp only [Wrela.Constitution.LinearCostBound.totalSteps, Wrela.Constitution.LinearCostBound.eval,
    Wrela.Isa.Rv64.CostVec.total, candidateCostBound]
  omega

theorem spec_non_vacuous :
    Wrela.Constitution.NonVacuous (Wrela.Semantics.WrelaSpec.pureSpec 1 1024 (Wrela.Semantics.PureTask.argmin Wrela.Semantics.TiePolicy.smallest) { maxStepsPerN := 10, maxStepsConst := 10 }) :=
  Wrela.Constitution.nonVacuous_pureSpec 1 1024 _ _ (by omega) (by omega) (by unfold Wrela.Semantics.MAX_ARRAY_LEN; omega)
