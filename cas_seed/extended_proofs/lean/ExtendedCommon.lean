/-
  ExtendedCommon: Shared RV64IM symbolic execution, byte/dword memory, and trace-observation
  helper lemmas for the Wrela 6-kernel proof suite.

  Soundness discipline:
  - ZERO `sorry`, ZERO custom axioms, ZERO `native_decide`/`bv_decide`, ZERO floats.
-/
import WrelaCore.Isa.Rv64
import WrelaCore.Semantics
import WrelaCore.Constitution.Bridge
import WrelaCore.Core.DataAndStreams
import WrelaCore.Core.HyperProbReflect

namespace ExtendedCommon

open WrelaCore.Isa.Rv64
open WrelaCore.Semantics
open WrelaCore.Constitution
open WrelaCore.Core.DataAndStreams
open WrelaCore.Core.HyperProbReflect

/-! ## Fetch & Basic Arithmetic Helpers -/

theorem fetch_at (words : List InstWord) (k : Nat) (i : Instr)
    (hk : words[k]? = some (encode i)) (hb : 4 * k < 2 ^ 64) :
    loadWords CODE_BASE words (CODE_BASE + BitVec.ofNat 64 (4 * k)) = some (encode i) := by
  rw [loadWords_at CODE_BASE words k hb, hk]

theorem fetch_at_code (words : List InstWord) (s : MachineState) (k : Nat) (i : Instr)
    (hc : s.code = loadWords CODE_BASE words) (hp : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * k))
    (hk : words[k]? = some (encode i)) (hb : 4 * k < 2 ^ 64) :
    s.code s.pc = some (encode i) := by
  rw [hc, hp, fetch_at words k i hk hb]

theorem add_zero_imm (x : Word) : x + BitVec.signExtend 64 0#12 = x := by
  apply BitVec.eq_of_toNat_eq
  have h0 : (BitVec.signExtend 64 0#12).toNat = 0 := rfl
  rw [BitVec.toNat_add, h0, Nat.add_zero, Nat.mod_eq_of_lt x.isLt]

theorem bv64_toNat_ofNat_lt (k : Nat) (hk : k < 2 ^ 64) : (BitVec.ofNat 64 k).toNat = k := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hk

theorem inBase_add_toNat (off : Nat) (hoff : off < 0x10000) :
    (IN_BASE + BitVec.ofNat 64 off).toNat = IN_BASE.toNat + off := by
  have hb : IN_BASE.toNat = 0x40000000 := rfl
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem outBase_add_toNat (off : Nat) (hoff : off < 0xC000) :
    (OUT_BASE + BitVec.ofNat 64 off).toNat = OUT_BASE.toNat + off := by
  have hb : OUT_BASE.toNat = 0x40004000 := rfl
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem inBase_valid_byte (off : Nat) (hoff : off < 0x10000) :
    isValidAlignedAddr (IN_BASE + BitVec.ofNat 64 off) 1 = true := by
  rw [isValidAlignedAddr_eq_true, inBase_add_toNat off hoff]
  have h1 : RAM_BASE.toNat = 0x40000000 := rfl
  have h2 : RAM_END.toNat = 0x40010000 := rfl
  have h3 : IN_BASE.toNat = 0x40000000 := rfl
  omega

theorem outBase_valid_byte (off : Nat) (hoff : off < 0xC000) :
    isValidAlignedAddr (OUT_BASE + BitVec.ofNat 64 off) 1 = true := by
  rw [isValidAlignedAddr_eq_true, outBase_add_toNat off hoff]
  have h1 : RAM_BASE.toNat = 0x40000000 := rfl
  have h2 : RAM_END.toNat = 0x40010000 := rfl
  have h3 : OUT_BASE.toNat = 0x40004000 := rfl
  omega

theorem addr_add_8 (base : Word) (k : Nat) (hb : base.toNat + 8 * (k + 1) < 2 ^ 64) :
    (base + BitVec.ofNat 64 (8 * k)) + BitVec.signExtend 64 8#12 =
      base + BitVec.ofNat 64 (8 * (k + 1)) := by
  apply BitVec.eq_of_toNat_eq
  have h8 : (BitVec.signExtend 64 8#12).toNat = 8 := rfl
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, h8,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem addr_add_1 (base : Word) (k : Nat) (hb : base.toNat + (k + 1) < 2 ^ 64) :
    (base + BitVec.ofNat 64 k) + BitVec.signExtend 64 1#12 =
      base + BitVec.ofNat 64 (k + 1) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (BitVec.signExtend 64 1#12).toNat = 1 := rfl
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, h1,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem sll3_mul8 (n : Nat) (hn : n ≤ MAX_ARRAY_LEN) :
    BitVec.ofNat 64 n <<< 3 = BitVec.ofNat 64 (8 * n) := by
  apply BitVec.eq_of_toNat_eq; unfold MAX_ARRAY_LEN at hn
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem ptr_ult_iff (base : Word) (k n : Nat) (hb : base.toNat + 8 * max k n < 2 ^ 64) :
    BitVec.ult (base + BitVec.ofNat 64 (8 * k)) (base + BitVec.ofNat 64 (8 * n)) = decide (k < n) := by
  unfold BitVec.ult
  have h1 : (base + BitVec.ofNat 64 (8 * k)).toNat = base.toNat + 8 * k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have h2 : (base + BitVec.ofNat 64 (8 * n)).toNat = base.toNat + 8 * n := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [h1, h2]
  by_cases h : k < n <;> simp [h] <;> omega

theorem byte_ptr_ult_iff (base : Word) (k n : Nat) (hb : base.toNat + max k n < 2 ^ 64) :
    BitVec.ult (base + BitVec.ofNat 64 k) (base + BitVec.ofNat 64 n) = decide (k < n) := by
  unfold BitVec.ult
  have h1 : (base + BitVec.ofNat 64 k).toNat = base.toNat + k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have h2 : (base + BitVec.ofNat 64 n).toNat = base.toNat + n := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [h1, h2]
  by_cases h : k < n <;> simp [h] <;> omega

/-! ## Additional RV64IM `step_*` Lemmas -/

theorem step_LBU (s : MachineState) (rd rs1 : Reg) (imm : BitVec 12)
    (h : s.code s.pc = some (encode (.LBU rd rs1 imm)))
    (haddr : isValidAlignedAddr (s.getReg rs1 + BitVec.signExtend 64 imm) 1 = true) :
    step s = some (((s.setReg rd (BitVec.zeroExtend 64 (readByte s.mem (s.getReg rs1 + BitVec.signExtend 64 imm)))).setPC (s.pc + 4#64)).addCost { mem := 1 }) := by
  rw [step_encode s (.LBU rd rs1 imm) h trivial]
  simp [execInstr, instrCost, haddr]

theorem step_SB (s : MachineState) (rs1 rs2 : Reg) (imm : BitVec 12)
    (h : s.code s.pc = some (encode (.SB rs1 rs2 imm)))
    (haddr : isValidAlignedAddr (s.getReg rs1 + BitVec.signExtend 64 imm) 1 = true) :
    step s = some (((s.setMem (writeByte s.mem (s.getReg rs1 + BitVec.signExtend 64 imm) (BitVec.setWidth 8 (s.getReg rs2)))).setPC (s.pc + 4#64)).addCost { mem := 1 }) := by
  rw [step_encode s (.SB rs1 rs2 imm) h trivial]
  simp [execInstr, instrCost, haddr]

theorem step_DIV (s : MachineState) (rd rs1 rs2 : Reg)
    (h : s.code s.pc = some (encode (.DIV rd rs1 rs2))) :
    step s = some (((s.setReg rd (rvDiv64 (s.getReg rs1) (s.getReg rs2))).setPC (s.pc + 4#64)).addCost { mulDiv := 1 }) := by
  rw [step_encode s (.DIV rd rs1 rs2) h trivial]; rfl

/-! ## Opaque Step Decomposition Helpers -/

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

theorem mk_obs_reg {s : MachineState} {rd : Reg} {v pc' : Word} {c : CostVec} {ev : ObsEvent}
    (hrd : rd ≠ .x0)
    (hobs : stepWithObs s = some ((((s.setReg rd v).setPC pc').addCost c), ev)) :
    ∃ s', stepWithObs s = some (s', ev) ∧ s'.pc = pc' ∧ s'.code = s.code ∧ s'.mem = s.mem ∧
      s'.cost = s.cost + c ∧ (∀ r, s'.getReg r = if r = rd then v else s.getReg r) :=
  ⟨_, hobs, rfl, by simp, by simp, by simp, fun r => by by_cases h : r = rd <;> simp [h, hrd]⟩

theorem mk_obs_pc {s : MachineState} {pc' : Word} {c : CostVec} {ev : ObsEvent}
    (hobs : stepWithObs s = some (((s.setPC pc').addCost c), ev)) :
    ∃ s', stepWithObs s = some (s', ev) ∧ s'.pc = pc' ∧ s'.code = s.code ∧ s'.mem = s.mem ∧
      s'.cost = s.cost + c ∧ (∀ r, s'.getReg r = s.getReg r) :=
  ⟨_, hobs, rfl, rfl, rfl, rfl, fun _ => rfl⟩

theorem mk_obs_mem {s : MachineState} {m' : Word → BitVec 8} {pc' : Word} {c : CostVec} {ev : ObsEvent}
    (hobs : stepWithObs s = some ((((s.setMem m').setPC pc').addCost c), ev)) :
    ∃ s', stepWithObs s = some (s', ev) ∧ s'.pc = pc' ∧ s'.code = s.code ∧ s'.mem = m' ∧
      s'.cost = s.cost + c ∧ (∀ r, s'.getReg r = s.getReg r) :=
  ⟨_, hobs, rfl, rfl, rfl, rfl, fun _ => rfl⟩

theorem stepNWithObs_cons (n : Nat) (s s1 : MachineState) (ev : ObsEvent)
    (h1 : stepWithObs s = some (s1, ev)) :
    stepNWithObs (n + 1) s = (stepNWithObs n s1).map (fun p => (p.1, ev :: p.2)) := by
  conv => lhs; unfold stepNWithObs
  rw [h1]
  dsimp only
  cases stepNWithObs n s1 <;> rfl

theorem stepNWithObs_trans {m n : Nat} {s0 s1 s2 : MachineState} {tr1 tr2 : List ObsEvent}
    (h1 : stepNWithObs m s0 = some (s1, tr1))
    (h2 : stepNWithObs n s1 = some (s2, tr2)) :
    stepNWithObs (m + n) s0 = some (s2, tr1 ++ tr2) := by
  rw [stepNWithObs_add, h1]
  simp [h2]

/-- If `s` is halted at `HALT_ADDR` and `words.length ≤ MAX_CODE_WORDS`, `stepWithObs s = none`. -/
theorem stepWithObs_halt_none {s : MachineState} {words : List InstWord}
    (hc : s.code = loadWords CODE_BASE words)
    (hlen : words.length ≤ MAX_CODE_WORDS)
    (hpc : s.pc = HALT_ADDR) :
    stepWithObs s = none := by
  unfold stepWithObs step
  rw [hc, hpc]
  have hnone : loadWords CODE_BASE words HALT_ADDR = none := by
    unfold loadWords
    have hoff : (HALT_ADDR - CODE_BASE).toNat = 4096 := by decide
    rw [hoff]
    simp only [show (4096 % 4 == 0) = true by decide, ↓reduceIte]
    unfold MAX_CODE_WORDS at hlen
    exact List.getElem?_eq_none (by omega)
  simp [hnone]

/-- Unique halting trace theorem: if `s0` reaches `s1` at `HALT_ADDR` in `k` steps with trace `tr1`,
    then ANY halting execution `(steps, s', tr)` of `s0` under `words.length ≤ MAX_CODE_WORDS`
    must have `steps = k`, `s' = s1`, and `tr = tr1`. -/
theorem stepNWithObs_unique_halt {words : List InstWord} {s0 s1 s' : MachineState}
    {k steps : Nat} {tr1 tr : List ObsEvent}
    (hc0 : s0.code = loadWords CODE_BASE words)
    (hlen : words.length ≤ MAX_CODE_WORDS)
    (h1 : stepNWithObs k s0 = some (s1, tr1))
    (hh1 : s1.pc = HALT_ADDR)
    (h2 : stepNWithObs steps s0 = some (s', tr))
    (hh2 : s'.pc = HALT_ADDR) :
    steps = k ∧ s' = s1 ∧ tr = tr1 := by
  have hc1 : s1.code = loadWords CODE_BASE words := by
    have hstep1 : stepN k s0 = some s1 := by
      have h := stepNWithObs_fst_eq_stepN k s0
      rw [h1] at h; simpa using h.symm
    rw [stepN_code hstep1, hc0]
  have hc2 : s'.code = loadWords CODE_BASE words := by
    have hstep2 : stepN steps s0 = some s' := by
      have h := stepNWithObs_fst_eq_stepN steps s0
      rw [h2] at h; simpa using h.symm
    rw [stepN_code hstep2, hc0]
  by_cases hle : k ≤ steps
  · obtain ⟨d, hd⟩ : ∃ d, steps = k + d := ⟨steps - k, by omega⟩
    rw [hd, stepNWithObs_add, h1] at h2
    simp only [Option.bind_some] at h2
    cases d with
    | zero =>
      simp only [stepNWithObs, Option.map_some, List.append_nil, Option.some.injEq, Prod.mk.injEq] at h2
      exact ⟨by omega, h2.1.symm, h2.2.symm⟩
    | succ d' =>
      unfold stepNWithObs at h2
      rw [stepWithObs_halt_none hc1 hlen hh1] at h2
      simp at h2
  · obtain ⟨d, hd⟩ : ∃ d, k = steps + d := ⟨k - steps, by omega⟩
    rw [hd, stepNWithObs_add, h2] at h1
    simp only [Option.bind_some] at h1
    cases d with
    | zero =>
      simp only [stepNWithObs, Option.map_some, List.append_nil, Option.some.injEq, Prod.mk.injEq] at h1
      exact ⟨by omega, h1.1, h1.2⟩
    | succ d' =>
      unfold stepNWithObs at h1
      rw [stepWithObs_halt_none hc2 hlen hh2] at h1
      simp at h1

/-! ## Memory Read/Write Framing Lemmas -/

theorem writeDword_byte_ne (m : Word → BitVec 8) (a b : Word) (v : Word)
    (hdisj : ∀ k : Nat, k < 8 → b ≠ a + BitVec.ofNat 64 k) :
    writeDword m a v b = m b := by
  have h0 : b ≠ a := by
    have h := hdisj 0 (by decide)
    simpa using h
  unfold writeDword
  rw [writeByte_ne _ _ _ _ (hdisj 7 (by decide)),
      writeByte_ne _ _ _ _ (hdisj 6 (by decide)),
      writeByte_ne _ _ _ _ (hdisj 5 (by decide)),
      writeByte_ne _ _ _ _ (hdisj 4 (by decide)),
      writeByte_ne _ _ _ _ (hdisj 3 (by decide)),
      writeByte_ne _ _ _ _ (hdisj 2 (by decide)),
      writeByte_ne _ _ _ _ (hdisj 1 (by decide)),
      writeByte_ne _ _ _ _ h0]

theorem readDword_writeDword_disjoint (m : Word → BitVec 8) (a b : Word) (v : Word)
    (hdisj : ∀ i j : Nat, i < 8 → j < 8 → b + BitVec.ofNat 64 i ≠ a + BitVec.ofNat 64 j) :
    readDword (writeDword m a v) b = readDword m b := by
  have hb0 : writeDword m a v b = m b :=
    writeDword_byte_ne m a b v (fun j hj => by simpa using hdisj 0 j (by decide) hj)
  have hb1 : writeDword m a v (b + 1#64) = m (b + 1#64) :=
    writeDword_byte_ne m a (b + 1#64) v (fun j hj => hdisj 1 j (by decide) hj)
  have hb2 : writeDword m a v (b + 2#64) = m (b + 2#64) :=
    writeDword_byte_ne m a (b + 2#64) v (fun j hj => hdisj 2 j (by decide) hj)
  have hb3 : writeDword m a v (b + 3#64) = m (b + 3#64) :=
    writeDword_byte_ne m a (b + 3#64) v (fun j hj => hdisj 3 j (by decide) hj)
  have hb4 : writeDword m a v (b + 4#64) = m (b + 4#64) :=
    writeDword_byte_ne m a (b + 4#64) v (fun j hj => hdisj 4 j (by decide) hj)
  have hb5 : writeDword m a v (b + 5#64) = m (b + 5#64) :=
    writeDword_byte_ne m a (b + 5#64) v (fun j hj => hdisj 5 j (by decide) hj)
  have hb6 : writeDword m a v (b + 6#64) = m (b + 6#64) :=
    writeDword_byte_ne m a (b + 6#64) v (fun j hj => hdisj 6 j (by decide) hj)
  have hb7 : writeDword m a v (b + 7#64) = m (b + 7#64) :=
    writeDword_byte_ne m a (b + 7#64) v (fun j hj => hdisj 7 j (by decide) hj)
  unfold readDword
  rw [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]

theorem disjoint_dwords_of_nat {a b : Word}
    (ha : a.toNat + 8 < 2 ^ 64) (hb : b.toNat + 8 < 2 ^ 64)
    (hsep : a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat) :
    ∀ i j : Nat, i < 8 → j < 8 → b + BitVec.ofNat 64 i ≠ a + BitVec.ofNat 64 j := by
  intro i j hi hj heq
  have hnat := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hnat
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
  omega

theorem readDword_writeDword_diff_slot (m : Word → BitVec 8) (base : Word) (k1 k2 : Nat) (v : Word)
    (hb : base.toNat + 8 * (max k1 k2 + 1) < 2 ^ 64) (hne : k1 ≠ k2) :
    readDword (writeDword m (base + BitVec.ofNat 64 (8 * k1)) v) (base + BitVec.ofNat 64 (8 * k2)) =
      readDword m (base + BitVec.ofNat 64 (8 * k2)) := by
  apply readDword_writeDword_disjoint
  apply disjoint_dwords_of_nat
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

theorem readDword_writeDword_diff_region (m : Word → BitVec 8) (b1 b2 : Word) (k1 k2 : Nat) (v : Word)
    (h1 : b1.toNat + 8 * (k1 + 1) < 2 ^ 64)
    (h2 : b2.toNat + 8 * (k2 + 1) < 2 ^ 64)
    (hsep : b1.toNat + 8 * (k1 + 1) ≤ b2.toNat + 8 * k2 ∨ b2.toNat + 8 * (k2 + 1) ≤ b1.toNat + 8 * k1) :
    readDword (writeDword m (b1 + BitVec.ofNat 64 (8 * k1)) v) (b2 + BitVec.ofNat 64 (8 * k2)) =
      readDword m (b2 + BitVec.ofNat 64 (8 * k2)) := by
  apply readDword_writeDword_disjoint
  apply disjoint_dwords_of_nat
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

/-! ## Packed Byte-Buffer (`packBytesToU64`) Byte-Addressability Lemmas -/

private theorem packWordLE_extract_byte (bs : Bytes) (r : Nat) (hr : r < 8) :
    (packWordLE bs).extractLsb' (8 * r) 8 = (bs.getD r 0).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  unfold packWordLE pack8Nat byteNatAt
  rw [BitVec.toNat_ofNat]
  have h0 := (bs.getD 0 0).toNat_lt
  have h1 := (bs.getD 1 0).toNat_lt
  have h2 := (bs.getD 2 0).toNat_lt
  have h3 := (bs.getD 3 0).toNat_lt
  have h4 := (bs.getD 4 0).toNat_lt
  have h5 := (bs.getD 5 0).toNat_lt
  have h6 := (bs.getD 6 0).toNat_lt
  have h7 := (bs.getD 7 0).toNat_lt
  have hlt64 :
      (bs.getD 0 0).toNat + 256 * ((bs.getD 1 0).toNat + 256 * ((bs.getD 2 0).toNat + 256 *
      ((bs.getD 3 0).toNat + 256 * ((bs.getD 4 0).toNat + 256 * ((bs.getD 5 0).toNat + 256 *
      ((bs.getD 6 0).toNat + 256 * (bs.getD 7 0).toNat)))))) < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hlt64]
  match r with
  | 0 => simp only [UInt8.toNat_toBitVec]; omega
  | 1 => simp only [UInt8.toNat_toBitVec]; omega
  | 2 => simp only [UInt8.toNat_toBitVec]; omega
  | 3 => simp only [UInt8.toNat_toBitVec]; omega
  | 4 => simp only [UInt8.toNat_toBitVec]; omega
  | 5 => simp only [UInt8.toNat_toBitVec]; omega
  | 6 => simp only [UInt8.toNat_toBitVec]; omega
  | 7 => simp only [UInt8.toNat_toBitVec]; omega
  | k + 8 => omega

theorem packChunksLE_length (bs : Bytes) :
    (packChunksLE bs).length = (bs.length + 7) / 8 := by
  match bs with
  | [] => rfl
  | [_] => simp [packChunksLE]
  | [_, _] => simp [packChunksLE]
  | [_, _, _] => simp [packChunksLE]
  | [_, _, _, _] => simp [packChunksLE]
  | [_, _, _, _, _] => simp [packChunksLE]
  | [_, _, _, _, _, _] => simp [packChunksLE]
  | [_, _, _, _, _, _, _] => simp [packChunksLE]
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest =>
    unfold packChunksLE
    simp only [List.length_cons, packChunksLE_length rest]
    omega

theorem packChunksLE_getElem?_extract (bs : Bytes) (i : Nat) (hi : i < bs.length) :
    ∃ w, (packChunksLE bs)[i / 8]? = some w ∧
      w.extractLsb' (8 * (i % 8)) 8 = (bs[i]'hi).toBitVec := by
  match bs with
  | [] => simp at hi
  | [b0] =>
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    refine ⟨packWordLE [b0], rfl, ?_⟩
    simpa using packWordLE_extract_byte [b0] 0 (by decide)
  | [b0, b1] =>
    refine ⟨packWordLE [b0, b1], ?_, ?_⟩
    · have : i / 8 = 0 := by simp at hi; omega
      rw [this]; rfl
    · have hmod : i % 8 = i := by simp at hi; omega
      rw [hmod, packWordLE_extract_byte [b0, b1] i (by simp at hi; omega)]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  | [b0, b1, b2] =>
    refine ⟨packWordLE [b0, b1, b2], ?_, ?_⟩
    · have : i / 8 = 0 := by simp at hi; omega
      rw [this]; rfl
    · have hmod : i % 8 = i := by simp at hi; omega
      rw [hmod, packWordLE_extract_byte [b0, b1, b2] i (by simp at hi; omega)]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  | [b0, b1, b2, b3] =>
    refine ⟨packWordLE [b0, b1, b2, b3], ?_, ?_⟩
    · have : i / 8 = 0 := by simp at hi; omega
      rw [this]; rfl
    · have hmod : i % 8 = i := by simp at hi; omega
      rw [hmod, packWordLE_extract_byte [b0, b1, b2, b3] i (by simp at hi; omega)]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  | [b0, b1, b2, b3, b4] =>
    refine ⟨packWordLE [b0, b1, b2, b3, b4], ?_, ?_⟩
    · have : i / 8 = 0 := by simp at hi; omega
      rw [this]; rfl
    · have hmod : i % 8 = i := by simp at hi; omega
      rw [hmod, packWordLE_extract_byte [b0, b1, b2, b3, b4] i (by simp at hi; omega)]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  | [b0, b1, b2, b3, b4, b5] =>
    refine ⟨packWordLE [b0, b1, b2, b3, b4, b5], ?_, ?_⟩
    · have : i / 8 = 0 := by simp at hi; omega
      rw [this]; rfl
    · have hmod : i % 8 = i := by simp at hi; omega
      rw [hmod, packWordLE_extract_byte [b0, b1, b2, b3, b4, b5] i (by simp at hi; omega)]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  | [b0, b1, b2, b3, b4, b5, b6] =>
    refine ⟨packWordLE [b0, b1, b2, b3, b4, b5, b6], ?_, ?_⟩
    · have : i / 8 = 0 := by simp at hi; omega
      rw [this]; rfl
    · have hmod : i % 8 = i := by simp at hi; omega
      rw [hmod, packWordLE_extract_byte [b0, b1, b2, b3, b4, b5, b6] i (by simp at hi; omega)]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
    by_cases hlt8 : i < 8
    · refine ⟨packWordLE [b0, b1, b2, b3, b4, b5, b6, b7], ?_, ?_⟩
      · have : i / 8 = 0 := by omega
        rw [this]; rfl
      · have hmod : i % 8 = i := by omega
        rw [hmod, packWordLE_extract_byte [b0, b1, b2, b3, b4, b5, b6, b7] i hlt8]
        match i with
        | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl
        | 4 => rfl | 5 => rfl | 6 => rfl | 7 => rfl
        | k + 8 => omega
    · have hge8 : 8 ≤ i := by omega
      have hirest : i - 8 < rest.length := by simp at hi; omega
      obtain ⟨w, hw, hext⟩ := packChunksLE_getElem?_extract rest (i - 8) hirest
      refine ⟨w, ?_, ?_⟩
      · have hdiv : i / 8 = (i - 8) / 8 + 1 := by omega
        rw [hdiv]; unfold packChunksLE; simpa using hw
      · have hmod : i % 8 = (i - 8) % 8 := by omega
        rw [hmod, hext]
        have hidx : (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest)[i]'hi = rest[i - 8]'hirest := by
          match i with
          | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => omega
          | k + 8 => rfl
        rw [hidx]

/-- Reading byte `i` directly at `IN_BASE + 8 + i` from `initMemWords IN_BASE (packBytesToU64 bs)`
    yields exact byte `bs[i]`! -/
theorem readByte_initMemWords_packBytesToU64 (bs : Bytes) (hlen : bs.length ≤ 1024)
    (i : Nat) (hi : i < bs.length) :
    readByte (initMemWords IN_BASE (packBytesToU64 bs)) (IN_BASE + BitVec.ofNat 64 (8 + i)) =
      (bs[i]'hi).toBitVec := by
  unfold readByte initMemWords
  dsimp only
  have hsub : (IN_BASE + BitVec.ofNat 64 (8 + i) - IN_BASE).toNat = 8 + i := by
    have hb : IN_BASE.toNat = 0x40000000 := rfl
    rw [BitVec.toNat_sub, inBase_add_toNat (8 + i) (by omega)]
    omega
  rw [hsub]
  have hdiv : (8 + i) / 8 = i / 8 + 1 := by omega
  have hmod : (8 + i) % 8 = i % 8 := by omega
  rw [hdiv, hmod]
  unfold packBytesToU64
  simp only [List.getElem?_cons_succ]
  obtain ⟨w, hw, hext⟩ := packChunksLE_getElem?_extract bs i hi
  rw [hw]
  exact hext

/-- Reading `OUT_BASE` memory from `initMemWords IN_BASE (packBytesToU64 bs)` yields `0#8`
    for every byte at `OUT_BASE + off` (`off < 0xC000`) when `bs.length ≤ 1024`. -/
theorem initMemWords_packBytesToU64_outBase_zero (bs : Bytes) (hlen : bs.length ≤ 1024)
    (off : Nat) (hoff : off < 0xC000) :
    initMemWords IN_BASE (packBytesToU64 bs) (OUT_BASE + BitVec.ofNat 64 off) = 0#8 := by
  unfold initMemWords
  dsimp only
  have hsub : (OUT_BASE + BitVec.ofNat 64 off - IN_BASE).toNat = 0x4000 + off := by
    have h1 : IN_BASE.toNat = 0x40000000 := rfl
    have h2 : OUT_BASE.toNat = 0x40004000 := rfl
    rw [BitVec.toNat_sub, outBase_add_toNat off hoff]
    omega
  rw [hsub]
  have hlenW : (packBytesToU64 bs).length = 1 + (bs.length + 7) / 8 := by
    unfold packBytesToU64; simp [packChunksLE_length]; omega
  have hnone : (packBytesToU64 bs)[(0x4000 + off) / 8]? = none :=
    List.getElem?_eq_none (by omega)
  rw [hnone]

end ExtendedCommon
