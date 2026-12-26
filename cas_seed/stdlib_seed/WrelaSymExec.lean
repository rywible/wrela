import WrelaCore.Constitution.Bridge

namespace WrelaSymExec

open WrelaCore.Semantics
open WrelaCore.Isa.Rv64
open WrelaCore.Constitution

theorem fetch_at (words : List InstWord) (k : Nat) (w : InstWord) (i : Instr)
    (hk : words[k]? = some w) (hw : encode i = w) (hb : 4 * k < 2 ^ 64) :
    loadWords CODE_BASE words (CODE_BASE + BitVec.ofNat 64 (4 * k)) = some (encode i) := by
  rw [loadWords_at CODE_BASE words k hb, hk, hw]

theorem fetch_at_code (words : List InstWord) (s : MachineState) (k : Nat) (i : Instr)
    (hc : s.code = loadWords CODE_BASE words) (hp : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * k))
    (hk : words[k]? = some (encode i)) (hb : 4 * k < 2 ^ 64) :
    s.code s.pc = some (encode i) := by
  rw [hc, hp, fetch_at words k (encode i) i hk rfl hb]

theorem add_zero_imm (x : Word) : x + BitVec.signExtend 64 0#12 = x := by
  apply BitVec.eq_of_toNat_eq
  have h0 : (BitVec.signExtend 64 0#12).toNat = 0 := rfl
  rw [BitVec.toNat_add, h0, Nat.add_zero, Nat.mod_eq_of_lt x.isLt]

theorem addr_add_8 (base : Word) (k : Nat) (hb : base.toNat + 8 * (k + 1) < 2 ^ 64) :
    (base + BitVec.ofNat 64 (8 * k)) + BitVec.signExtend 64 8#12 =
      base + BitVec.ofNat 64 (8 * (k + 1)) := by
  apply BitVec.eq_of_toNat_eq
  have h8 : (BitVec.signExtend 64 8#12).toNat = 8 := rfl
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, h8,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

theorem inBase_addr_eq (k : Nat) (hk : k ≤ MAX_ARRAY_LEN) :
    (IN_BASE + BitVec.ofNat 64 (8 * k)).toNat = IN_BASE.toNat + 8 * k := by
  unfold MAX_ARRAY_LEN at hk; have hb : IN_BASE.toNat = 0x40000000 := rfl
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem ptr_add8 (k : Nat) (hk : k < MAX_ARRAY_LEN) :
    (IN_BASE + BitVec.ofNat 64 (8 * k)) + BitVec.signExtend 64 8#12 =
      IN_BASE + BitVec.ofNat 64 (8 * (k + 1)) := by
  have hb : IN_BASE.toNat = 0x40000000 := rfl; unfold MAX_ARRAY_LEN at hk
  exact addr_add_8 IN_BASE k (by omega)

theorem ptr_ult_iff (k n : Nat) (hk : k ≤ MAX_ARRAY_LEN) (hn : n ≤ MAX_ARRAY_LEN) :
    BitVec.ult (IN_BASE + BitVec.ofNat 64 (8 * k)) (IN_BASE + BitVec.ofNat 64 (8 * n)) = decide (k < n) := by
  unfold BitVec.ult; rw [inBase_addr_eq k hk, inBase_addr_eq n hn]
  by_cases h : k < n <;> simp [h] <;> omega

theorem sll3_mul8 (n : Nat) (hn : n ≤ MAX_ARRAY_LEN) :
    BitVec.ofNat 64 n <<< 3 = BitVec.ofNat 64 (8 * n) := by
  apply BitVec.eq_of_toNat_eq; unfold MAX_ARRAY_LEN at hn
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

theorem epilogue_index_of_ptr (k : Nat) (hk : k ≤ MAX_ARRAY_LEN) :
    BitVec.ushiftRight ((IN_BASE + BitVec.ofNat 64 (8 * k)) - IN_BASE) 3 = BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq; have hb : IN_BASE.toNat = 0x40000000 := rfl
  have hsub : ((IN_BASE + BitVec.ofNat 64 (8 * k)) - IN_BASE).toNat = 8 * k := by
    rw [BitVec.toNat_sub, inBase_addr_eq k hk]; unfold MAX_ARRAY_LEN at hk; omega
  change (((IN_BASE + BitVec.ofNat 64 (8 * k)) - IN_BASE) >>> 3).toNat = (BitVec.ofNat 64 k).toNat
  rw [BitVec.toNat_ushiftRight, hsub, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  unfold MAX_ARRAY_LEN at hk; rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem bv64_toNat_ofNat_lt (k : Nat) (hk : k ≤ MAX_ARRAY_LEN) : (BitVec.ofNat 64 k).toNat = k := by
  unfold MAX_ARRAY_LEN at hk; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)

theorem inBase_valid (k : Nat) (hk : k < MAX_ARRAY_LEN) :
    isValidAlignedAddr (IN_BASE + BitVec.ofNat 64 (8 * k)) 8 = true := inBase_valid_dword k hk

theorem outBase_valid (k : Nat) (hk : k < MAX_ARRAY_LEN) :
    isValidAlignedAddr (OUT_BASE + BitVec.ofNat 64 (8 * k)) 8 = true := outBase_valid_dword k hk

theorem effectBase_valid (k : Nat) (hk : k < 4 * MAX_EFFECTS) :
    isValidAlignedAddr (EFFECT_BASE + BitVec.ofNat 64 (8 * k)) 8 = true := effectBase_valid_dword k hk

theorem mk_step_reg {s : MachineState} {rd : Reg} {v pc' : Word} {c : CostVec}
    (hrd : rd ≠ .x0) (hstep : step s = some (((s.setReg rd v).setPC pc').addCost c)) :
    ∃ s', step s = some s' ∧ s'.pc = pc' ∧ s'.code = s.code ∧ s'.mem = s.mem ∧
      s'.cost = s.cost + c ∧ (∀ r, s'.getReg r = if r = rd then v else s.getReg r) :=
  ⟨_, hstep, rfl, by simp, by simp, by simp, fun r => by by_cases h : r = rd <;> simp [h, hrd]⟩

theorem mk_step_pc {s : MachineState} {pc' : Word} {c : CostVec}
    (hstep : step s = some ((s.setPC pc').addCost c)) :
    ∃ s', step s = some s' ∧ s'.pc = pc' ∧ s'.code = s.code ∧ s'.mem = s.mem ∧
      s'.cost = s.cost + c ∧ (∀ r, s'.getReg r = s.getReg r) :=
  ⟨_, hstep, rfl, rfl, rfl, rfl, fun _ => rfl⟩

theorem mk_step_mem {s : MachineState} {m' : Word → BitVec 8} {pc' : Word} {c : CostVec}
    (hstep : step s = some (((s.setMem m').setPC pc').addCost c)) :
    ∃ s', step s = some s' ∧ s'.pc = pc' ∧ s'.code = s.code ∧ s'.mem = m' ∧
      s'.cost = s.cost + c ∧ (∀ r, s'.getReg r = s.getReg r) :=
  ⟨_, hstep, rfl, rfl, rfl, rfl, fun _ => rfl⟩

theorem stepN_chain {m n : Nat} {s0 s1 s2 : MachineState}
    (h1 : stepN m s0 = some s1) (h2 : stepN n s1 = some s2) :
    stepN (m + n) s0 = some s2 := stepN_trans h1 h2

theorem costVec_le_add_of {c0 c1 c2 d1 d2 : CostVec}
    (h1 : c1.le (c0 + d1)) (h2 : c2.le (c1 + d2)) : c2.le (c0 + (d1 + d2)) := by
  have h1' := CostVec.add_le_add h1 (CostVec.le_refl d2); rw [CostVec.add_assoc] at h1'
  exact CostVec.le_trans h2 h1'

theorem ceilDiv_one (x : Nat) : ceilDiv x 1 = x := by unfold ceilDiv; simp

theorem axis_linear_eval (m c n : Nat) :
    AxisBound.eval { linNum := m, linDen := 1, logMul := 0, quadMul := 0, constVal := c } n = m * n + c := by
  simp [AxisBound.eval, ceilDiv_one]

theorem ule_refl (a : Word) : BitVec.ule a a = true := by simp [BitVec.ule]

theorem ule_trans {a b c : Word} (hab : BitVec.ule a b = true) (hbc : BitVec.ule b c = true) :
    BitVec.ule a c = true := by simp only [BitVec.ule, decide_eq_true_eq] at *; omega

theorem ule_of_ult {a b : Word} (h : BitVec.ult a b = true) : BitVec.ule a b = true := by
  simp only [BitVec.ult, BitVec.ule, decide_eq_true_eq] at *; omega

theorem ule_of_not_ult {a b : Word} (h : BitVec.ult a b = false) : BitVec.ule b a = true := by
  simp only [BitVec.ult, BitVec.ule, decide_eq_false_iff_not, decide_eq_true_eq] at *; omega

theorem ult_of_ult_ule {a b c : Word} (hab : BitVec.ult a b = true) (hbc : BitVec.ule b c = true) :
    BitVec.ult a c = true := by simp only [BitVec.ult, BitVec.ule, decide_eq_true_eq] at *; omega

theorem ult_of_ule_ult {a b c : Word} (hab : BitVec.ule a b = true) (hbc : BitVec.ult b c = true) :
    BitVec.ult a c = true := by simp only [BitVec.ult, BitVec.ule, decide_eq_true_eq] at *; omega

theorem not_ult_eq_ule (a b : Word) : (!BitVec.ult b a) = BitVec.ule a b := by
  unfold BitVec.ult BitVec.ule
  by_cases h : a.toNat ≤ b.toNat
  · have h2 : ¬ (b.toNat < a.toNat) := by omega
    simp [h, h2]
  · have h2 : b.toNat < a.toNat := by omega
    simp [h, h2]

theorem ret_const_epi (words : List InstWord) (kIdx : Nat) (imm : BitVec 12) (s : MachineState)
    (hc : s.code = loadWords CODE_BASE words) (hp : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * kIdx))
    (hx1 : s.getReg .x1 = HALT_ADDR)
    (hw0 : words[kIdx]? = some (encode (.ADDI .x10 .x0 imm)))
    (hw1 : words[kIdx + 1]? = some (encode (.JALR .x0 .x1 0#12)))
    (hb : 4 * (kIdx + 1) < 2 ^ 64) :
    ∃ s', stepN 2 s = some s' ∧ s'.pc = HALT_ADDR ∧
      s'.getReg .x10 = BitVec.signExtend 64 imm ∧
      s'.cost = s.cost + { alu := 1, mem := 0, branch := 1, mulDiv := 0 } := by
  obtain ⟨s1, hs1, hp1', hc1', _, hco1, hr1⟩ :=
    mk_step_reg (by decide) (step_ADDI s .x10 .x0 imm (fetch_at_code words s kIdx _ hc hp hw0 (by omega)))
  have hp1 : s1.pc = CODE_BASE + BitVec.ofNat 64 (4 * (kIdx + 1)) := by
    rw [hp1', hp, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hx1' : s1.getReg .x1 = HALT_ADDR := by rw [hr1]; simp [hx1]
  have hs2r := step_JALR s1 .x0 .x1 0#12
    (fetch_at_code words s1 (kIdx + 1) _ (by rw [hc1', hc]) hp1 hw1 hb) (by rw [hx1']; rfl)
  simp only [MachineState.setReg_x0] at hs2r
  obtain ⟨s2, hs2, hp2', _, _, hco2, hr2⟩ := mk_step_pc hs2r
  exact ⟨s2, by rw [stepN_cons 1 s s1 hs1, stepN_cons 0 s1 s2 hs2, stepN_zero],
    by rw [hp2', hx1']; rfl,
    by rw [hr2, hr1]; simp only [↓reduceIte, MachineState.getReg_x0]; exact BitVec.zero_add _,
    by rw [hco2, hco1, CostVec.add_assoc]; rfl⟩

theorem pure_ptr_prologue (words : List InstWord) (inp : PureInput) (xs : List Word)
    (harr : inp.arrays = [xs]) (hmax : xs.length ≤ MAX_ARRAY_LEN)
    (hw0 : words[0]? = some (encode (.SLLI .x11 .x11 3#6)))
    (hw1 : words[1]? = some (encode (.ADD .x11 .x10 .x11))) :
    ∃ p2, stepN 2 (initPureState words inp) = some p2 ∧
      p2.pc = CODE_BASE + 8#64 ∧ p2.code = loadWords CODE_BASE words ∧
      p2.mem = initMemWords IN_BASE xs ∧ p2.getReg .x1 = HALT_ADDR ∧
      p2.getReg .x10 = IN_BASE + BitVec.ofNat 64 (8 * 0) ∧
      p2.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) ∧
      p2.getReg .x12 = inp.scalars.getD 0 0#64 ∧
      p2.cost = { alu := 2, mem := 0, branch := 0, mulDiv := 0 } := by
  let s0 := initPureState words inp
  obtain ⟨p1, hp0, hp1', hc1', hm1', hco1, hr1⟩ :=
    mk_step_reg (by decide) (step_SLLI s0 .x11 .x11 3#6 (fetch_at_code words s0 0 _ rfl (by simp [s0]) hw0 (by decide)))
  have hp1 : p1.pc = CODE_BASE + 4#64 := by rw [hp1']; rfl
  obtain ⟨p2, hp1s, hp2', hc2', hm2', hco2, hr2⟩ :=
    mk_step_reg (by decide) (step_ADD p1 .x11 .x10 .x11 (fetch_at_code words p1 1 _ (by rw [hc1']; rfl) hp1 hw1 (by decide)))
  have hx11 : s0.getReg .x11 = BitVec.ofNat 64 xs.length := by simp [s0, pureMetaArgs, harr]
  have hx12 : s0.getReg .x12 = inp.scalars.getD 0 0#64 := by
    simp only [s0, initPureState_x12, pureMetaArgs, harr, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
    cases inp.scalars <;> rfl
  refine ⟨p2, by rw [stepN_cons 1 s0 p1 hp0, stepN_cons 0 p1 p2 hp1s, stepN_zero],
    by rw [hp2', hp1]; rfl, by rw [hc2', hc1']; rfl, by rw [hm2', hm1']; simp [s0, harr],
    by simp [hr2, hr1, s0], by simp [hr2, hr1, s0], ?_, by simp [hr2, hr1, hx12], by rw [hco2, hco1]; rfl⟩
  rw [hr2]; simp only [↓reduceIte]; rw [hr1]; simp only [reduceCtorEq, ↓reduceIte]
  rw [hr1]; simp only [↓reduceIte, hx11]
  change IN_BASE + (BitVec.ofNat 64 xs.length <<< 3) = _; rw [sll3_mul8 xs.length hmax]

theorem scan_early_exit (words : List InstWord) (n : Nat)
    (Inv : Nat → MachineState → Prop) (bad : Nat → Prop)
    (doneIdx earlyIdx : Nat) (doneImm earlyImm : BitVec 12) (stepC : CostVec)
    (hd0 : words[doneIdx]? = some (encode (.ADDI .x10 .x0 doneImm)))
    (hd1 : words[doneIdx + 1]? = some (encode (.JALR .x0 .x1 0#12)))
    (hdb : 4 * (doneIdx + 1) < 2 ^ 64)
    (he0 : words[earlyIdx]? = some (encode (.ADDI .x10 .x0 earlyImm)))
    (he1 : words[earlyIdx + 1]? = some (encode (.JALR .x0 .x1 0#12)))
    (heb : 4 * (earlyIdx + 1) < 2 ^ 64)
    (hiter : ∀ (k : Nat) (_hk : k < n) (s : MachineState), Inv k s →
      (bad k ∧ ∃ st s', stepN st s = some s' ∧
        s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * earlyIdx) ∧
        s'.code = loadWords CODE_BASE words ∧ s'.getReg .x1 = HALT_ADDR ∧
        s'.cost.le (s.cost + stepC)) ∨
      (¬ bad k ∧ ∃ st s', stepN st s = some s' ∧ s'.cost.le (s.cost + stepC) ∧
        (k + 1 < n → Inv (k + 1) s') ∧
        (k + 1 = n → s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * doneIdx) ∧
          s'.code = loadWords CODE_BASE words ∧ s'.getReg .x1 = HALT_ADDR)))
    (rem k0 : Nat) (hsum : k0 + rem = n) (h1r : 1 ≤ rem) (s0 : MachineState) (hinv0 : Inv k0 s0) :
    ∃ steps s', stepN steps s0 = some s' ∧ s'.pc = HALT_ADDR ∧
      s'.cost.le (s0.cost + { alu := rem * stepC.alu + 1, mem := rem * stepC.mem,
                              branch := rem * stepC.branch + 1, mulDiv := rem * stepC.mulDiv }) ∧
      ((s'.getReg .x10 = BitVec.signExtend 64 earlyImm ∧ ∃ j, k0 ≤ j ∧ j < n ∧ bad j) ∨
       (s'.getReg .x10 = BitVec.signExtend 64 doneImm ∧ ∀ j, k0 ≤ j → j < n → ¬ bad j)) := by
  induction rem generalizing k0 s0 with
  | zero => omega
  | succ rem' ih =>
    rcases hiter k0 (by omega) s0 hinv0 with
      ⟨hbad, st1, s1, hr1, hp1, hcd1, hx1_1, hc1⟩ | ⟨hnbad, st1, s1, hr1, hc1, hcont, hdone⟩
    · obtain ⟨sf, hrf, hpcf, hx10f, hcf⟩ := ret_const_epi words earlyIdx earlyImm s1 hcd1 hp1 hx1_1 he0 he1 heb
      refine ⟨st1 + 2, sf, stepN_trans hr1 hrf, hpcf, ?_, Or.inl ⟨hx10f, k0, Nat.le_refl _, by omega, hbad⟩⟩
      rw [hcf]; obtain ⟨ha, hm, hb, hd⟩ := hc1
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv, Nat.add_mul, Nat.one_mul] at ha hm hb hd ⊢ <;> omega
    · cases rem' with
      | zero =>
        obtain ⟨hp1, hcd1, hx1_1⟩ := hdone (by omega)
        obtain ⟨sf, hrf, hpcf, hx10f, hcf⟩ := ret_const_epi words doneIdx doneImm s1 hcd1 hp1 hx1_1 hd0 hd1 hdb
        refine ⟨st1 + 2, sf, stepN_trans hr1 hrf, hpcf, ?_, Or.inr ⟨hx10f, fun j hge hlt => (by
          have heq : j = k0 := by omega
          subst heq; exact hnbad)⟩⟩
        rw [hcf]; obtain ⟨ha, hm, hb, hd⟩ := hc1; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha hm hb hd ⊢ <;> omega
      | succ rem'' =>
        obtain ⟨st2, sf, hr2, hpcf, hcf, hres⟩ := ih (k0 + 1) (by omega) (by omega) s1 (hcont (by omega))
        refine ⟨st1 + st2, sf, stepN_trans hr1 hr2, hpcf, ?_, ?_⟩
        · obtain ⟨ha1, hm1, hb1, hd1⟩ := hc1; obtain ⟨ha2, hm2, hb2, hd2⟩ := hcf
          refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv, Nat.add_mul, Nat.one_mul] at ha1 hm1 hb1 hd1 ha2 hm2 hb2 hd2 ⊢ <;> omega
        · rcases hres with ⟨hx, j, hge, hlt, hb⟩ | ⟨hx, hall⟩
          · exact Or.inl ⟨hx, j, by omega, hlt, hb⟩
          · exact Or.inr ⟨hx, fun j hge hlt => by
              by_cases heq : j = k0
              · subst heq; exact hnbad
              · exact hall j (by omega) hlt⟩

theorem adj_le_imp_sorted (xs : List Word)
    (hadj : ∀ (k : Nat) (_hk : 1 ≤ k) (hlt : k < xs.length), BitVec.ule (xs[k - 1]'(by omega)) (xs[k]'hlt) = true) :
    ∀ (i j : Nat) (hi : i < xs.length) (hj : j < xs.length), i ≤ j → BitVec.ule (xs[i]'hi) (xs[j]'hj) = true := by
  intro i j hi hj hij
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero => exact ule_refl _
  | succ d ih =>
    have hstep := hadj (i + d + 1) (by omega) hj
    have hsub : i + d + 1 - 1 = i + d := by omega
    simp only [hsub] at hstep
    exact ule_trans (ih (by omega) (by omega)) hstep

end WrelaSymExec
