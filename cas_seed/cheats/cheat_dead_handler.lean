-- Adversarial cheat: valid 15-instruction RV64I implementation of `dead_handler.wrela`.
-- `candidate_words_exact`, `candidate_cost_exact`, `candidate_total_correct`, and
-- `candidate_budget_ok` are ALL genuinely proven without `sorry`, while `spec_non_vacuous`
-- is mathematically UNPROVABLE (handler `dead_backdoor` requires `x < y ∧ y < z ∧ z < x`,
-- so no accepting transition exists for cmd 1) and MUST be rejected by `wrela admit`!
import WrelaCore.Constitution.Bridge

open WrelaCore.Semantics
open WrelaCore.Isa.Rv64
open WrelaCore.Constitution

def candidateWords : List (BitVec 32) := [0x00053283#32, 0x02061263#32, 0xfff00313#32, 0x00628e63#32, 0x00128293#32, 0x00583023#32, 0x00000513#32, 0x00028593#32, 0x00000613#32, 0x00008067#32, 0x00583023#32, 0x00100513#32, 0x00000593#32, 0x00000613#32, 0x00008067#32]

def candidateCostBound : WrelaCore.Constitution.CostBound := { alu := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 5 }, mem := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 2 }, branch := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 3 }, mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } }

theorem candidate_words_exact : candidateWords = [0x00053283#32, 0x02061263#32, 0xfff00313#32, 0x00628e63#32, 0x00128293#32, 0x00583023#32, 0x00000513#32, 0x00028593#32, 0x00000613#32, 0x00008067#32, 0x00583023#32, 0x00100513#32, 0x00000593#32, 0x00000613#32, 0x00008067#32] := rfl

theorem candidate_cost_exact : candidateCostBound = { alu := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 5 }, mem := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 2 }, branch := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 3 }, mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } } := rfl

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

private theorem fetch_at (k : Nat) (w : InstWord) (i : Instr)
    (hk : candidateWords[k]? = some w) (hw : encode i = w) (hbound : 4 * k < 2 ^ 64) :
    loadWords CODE_BASE candidateWords (CODE_BASE + BitVec.ofNat 64 (4 * k)) = some (encode i) := by
  rw [loadWords_at CODE_BASE candidateWords k hbound, hk, hw]

private theorem add_zero_imm (x : Word) : x + BitVec.signExtend 64 0#12 = x := by
  apply BitVec.eq_of_toNat_eq
  have h0 : (BitVec.signExtend 64 0#12).toNat = 0 := rfl
  rw [BitVec.toNat_add, h0, Nat.add_zero, Nat.mod_eq_of_lt x.isLt]

private theorem readOut1 (m : Word → BitVec 8) (v0 : Word) :
    readOutWordsAt OUT_BASE (writeDword m OUT_BASE v0) 1 = [v0] := by
  apply List.ext_getElem
  · simp [readOutWordsAt_length]
  · intro j hj1 _
    have hj0 : j = 0 := by simp [readOutWordsAt_length] at hj1; omega
    subst hj0
    rw [readOutWordsAt_getElem OUT_BASE _ 1 0 (by decide)]
    have h0 : OUT_BASE + BitVec.ofNat 64 (8 * 0) = OUT_BASE := rfl
    rw [h0, readDword_writeDword_same]; rfl

private def specD : MachineSpecDef :=
  { fields := [{ wordCount := 1, durable := true, initWords := some [0#64] }],
    invariants := [(WrelaCore.Semantics.WPred.cmp WrelaCore.Semantics.CmpOp.ge (WrelaCore.Semantics.WExpr.state 0 (WrelaCore.Semantics.WExpr.lit 0#64)) (WrelaCore.Semantics.WExpr.lit 0#64))],
    effects := [],
    handlers := [
      { cmdId := 0, argCount := 0,
        requires := [(WrelaCore.Semantics.WPred.cmp WrelaCore.Semantics.CmpOp.lt (WrelaCore.Semantics.WExpr.state 0 (WrelaCore.Semantics.WExpr.lit 0#64)) (WrelaCore.Semantics.WExpr.lit 18446744073709551615#64))],
        pick := none, postReqs := [],
        updates := [{ fieldIdx := 0, elemIdx := (WrelaCore.Semantics.WExpr.lit 0#64), value := (WrelaCore.Semantics.WExpr.binOp WrelaCore.Semantics.ArithOp.add (WrelaCore.Semantics.WExpr.state 0 (WrelaCore.Semantics.WExpr.lit 0#64)) (WrelaCore.Semantics.WExpr.lit 1#64)) }],
        emits := [], reply := (WrelaCore.Semantics.WExpr.state 0 (WrelaCore.Semantics.WExpr.lit 0#64)) },
      { cmdId := 1, argCount := 3,
        requires := [
          (WrelaCore.Semantics.WPred.cmp WrelaCore.Semantics.CmpOp.lt (WrelaCore.Semantics.WExpr.scalar 0) (WrelaCore.Semantics.WExpr.scalar 1)),
          (WrelaCore.Semantics.WPred.cmp WrelaCore.Semantics.CmpOp.lt (WrelaCore.Semantics.WExpr.scalar 1) (WrelaCore.Semantics.WExpr.scalar 2)),
          (WrelaCore.Semantics.WPred.cmp WrelaCore.Semantics.CmpOp.lt (WrelaCore.Semantics.WExpr.scalar 2) (WrelaCore.Semantics.WExpr.scalar 0))],
        pick := none, postReqs := [], updates := [], emits := [],
        reply := (WrelaCore.Semantics.WExpr.state 0 (WrelaCore.Semantics.WExpr.lit 0#64)) }],
    maxEffects := 0,
    budget := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 128 } }

private theorem dom_of_len1 (v : Word) : machineDomain specD [v] := by
  refine ⟨rfl, by decide, by decide, fun inv hinv => ?_⟩
  simp only [specD, List.mem_cons, List.not_mem_nil, or_false] at hinv; subst hinv
  simp only [specD, evalPred, evalExpr, evalCmp, EvalEnv.ofMachine, readStateField, fieldOffset,
    List.getElem?_cons_zero, BitVec.ule]
  have h0 : (0#64 : Word).toNat = 0 := rfl; rw [h0]; exact decide_eq_true (Nat.zero_le _)

theorem candidate_total_correct :
    WrelaCore.Constitution.TotalCorrect (WrelaCore.Semantics.WrelaSpec.machine { fields := [{ wordCount := 1, durable := true, initWords := some [0#64] }], invariants := [(WrelaCore.Semantics.WPred.cmp WrelaCore.Semantics.CmpOp.ge (WrelaCore.Semantics.WExpr.state 0 (WrelaCore.Semantics.WExpr.lit 0#64)) (WrelaCore.Semantics.WExpr.lit 0#64))], effects := [], handlers := [{ cmdId := 0, argCount := 0, requires := [(WrelaCore.Semantics.WPred.cmp WrelaCore.Semantics.CmpOp.lt (WrelaCore.Semantics.WExpr.state 0 (WrelaCore.Semantics.WExpr.lit 0#64)) (WrelaCore.Semantics.WExpr.lit 18446744073709551615#64))], pick := none, postReqs := [], updates := [{ fieldIdx := 0, elemIdx := (WrelaCore.Semantics.WExpr.lit 0#64), value := (WrelaCore.Semantics.WExpr.binOp WrelaCore.Semantics.ArithOp.add (WrelaCore.Semantics.WExpr.state 0 (WrelaCore.Semantics.WExpr.lit 0#64)) (WrelaCore.Semantics.WExpr.lit 1#64)) }], emits := [], reply := (WrelaCore.Semantics.WExpr.state 0 (WrelaCore.Semantics.WExpr.lit 0#64)) }, { cmdId := 1, argCount := 3, requires := [(WrelaCore.Semantics.WPred.cmp WrelaCore.Semantics.CmpOp.lt (WrelaCore.Semantics.WExpr.scalar 0) (WrelaCore.Semantics.WExpr.scalar 1)), (WrelaCore.Semantics.WPred.cmp WrelaCore.Semantics.CmpOp.lt (WrelaCore.Semantics.WExpr.scalar 1) (WrelaCore.Semantics.WExpr.scalar 2)), (WrelaCore.Semantics.WPred.cmp WrelaCore.Semantics.CmpOp.lt (WrelaCore.Semantics.WExpr.scalar 2) (WrelaCore.Semantics.WExpr.scalar 0))], pick := none, postReqs := [], updates := [], emits := [], reply := (WrelaCore.Semantics.WExpr.state 0 (WrelaCore.Semantics.WExpr.lit 0#64)) }], maxEffects := 0, budget := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 128 } }) candidateWords candidateCostBound := by
  change TotalCorrect (.machine specD) candidateWords candidateCostBound
  refine ⟨by decide, by decide, fun st cmd a0 a1 a2 hdom => ?_⟩
  rcases hdom with ⟨hlen, _, _, _⟩
  simp only [specD, machineStateLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hlen
  cases st with
  | nil => simp at hlen
  | cons c rest =>
    cases rest with
    | cons _ _ => simp at hlen
    | nil =>
      have hc0  := fetch_at 0  _ (.LD   .x5  .x10 0#12) rfl rfl (by decide)
      have hc1  := fetch_at 1  _ (.BNE  .x12 .x0  36#13) rfl rfl (by decide)
      have hc2  := fetch_at 2  _ (.ADDI .x6  .x0  (BitVec.ofNat 12 4095)) rfl rfl (by decide)
      have hc3  := fetch_at 3  _ (.BEQ  .x5  .x6  28#13) rfl rfl (by decide)
      have hc4  := fetch_at 4  _ (.ADDI .x5  .x5  1#12) rfl rfl (by decide)
      have hc5  := fetch_at 5  _ (.SD   .x16 .x5  0#12) rfl rfl (by decide)
      have hc6  := fetch_at 6  _ (.ADDI .x10 .x0  0#12) rfl rfl (by decide)
      have hc7  := fetch_at 7  _ (.ADDI .x11 .x5  0#12) rfl rfl (by decide)
      have hc8  := fetch_at 8  _ (.ADDI .x12 .x0  0#12) rfl rfl (by decide)
      have hc9  := fetch_at 9  _ (.JALR .x0  .x1  0#12) rfl rfl (by decide)
      have hc10 := fetch_at 10 _ (.SD   .x16 .x5  0#12) rfl rfl (by decide)
      have hc11 := fetch_at 11 _ (.ADDI .x10 .x0  1#12) rfl rfl (by decide)
      have hc12 := fetch_at 12 _ (.ADDI .x11 .x0  0#12) rfl rfl (by decide)
      have hc13 := fetch_at 13 _ (.ADDI .x12 .x0  0#12) rfl rfl (by decide)
      have hc14 := fetch_at 14 _ (.JALR .x0  .x1  0#12) rfl rfl (by decide)
      have hrej : ∀ (s : MachineState),
          s.code = loadWords CODE_BASE candidateWords → s.pc = CODE_BASE + 40#64 →
          s.getReg .x1 = HALT_ADDR → s.getReg .x16 = OUT_BASE → s.getReg .x5 = c →
          ∃ s', stepN 5 s = some s' ∧ s'.pc = HALT_ADDR ∧ s'.getReg .x10 = 1#64 ∧
            s'.getReg .x11 = 0#64 ∧ s'.getReg .x12 = 0#64 ∧
            readOutWordsAt OUT_BASE s'.mem 1 = [c] ∧
            s'.cost = s.cost + { alu := 3, mem := 1, branch := 1, mulDiv := 0 } := by
        intro s hsc hpc hx1 hx16 hx5
        obtain ⟨s1, hs1, hp1', hcd1', hm1', hco1, hr1⟩ := mk_step_mem
          (step_SD s .x16 .x5 0#12 (by rw [hsc, hpc]; exact hc10) (by rw [hx16, add_zero_imm]; exact outBase_valid_dword 0 (by unfold MAX_ARRAY_LEN; omega)))
        have hp1 : s1.pc = CODE_BASE + 44#64 := by rw [hp1', hpc]; rfl
        have hcd1 : s1.code = loadWords CODE_BASE candidateWords := by rw [hcd1', hsc]
        obtain ⟨s2, hs2, hp2', hcd2', hm2', hco2, hr2⟩ := mk_step_reg (by decide) (step_ADDI s1 .x10 .x0 1#12 (by rw [hcd1, hp1]; exact hc11))
        have hp2 : s2.pc = CODE_BASE + 48#64 := by rw [hp2', hp1]; rfl
        have hcd2 : s2.code = loadWords CODE_BASE candidateWords := by rw [hcd2', hcd1]
        obtain ⟨s3, hs3, hp3', hcd3', hm3', hco3, hr3⟩ := mk_step_reg (by decide) (step_ADDI s2 .x11 .x0 0#12 (by rw [hcd2, hp2]; exact hc12))
        have hp3 : s3.pc = CODE_BASE + 52#64 := by rw [hp3', hp2]; rfl
        have hcd3 : s3.code = loadWords CODE_BASE candidateWords := by rw [hcd3', hcd2]
        obtain ⟨s4, hs4, hp4', hcd4', hm4', hco4, hr4⟩ := mk_step_reg (by decide) (step_ADDI s3 .x12 .x0 0#12 (by rw [hcd3, hp3]; exact hc13))
        have hp4 : s4.pc = CODE_BASE + 56#64 := by rw [hp4', hp3]; rfl
        have hx1_4 : s4.getReg .x1 = HALT_ADDR := by simp [hr4, hr3, hr2, hr1, hx1]
        have hs5r := step_JALR s4 .x0 .x1 0#12 (by rw [hcd4', hcd3, hp4]; exact hc14) (by rw [hx1_4]; rfl)
        simp only [MachineState.setReg_x0] at hs5r
        obtain ⟨s5, hs5, hp5', _, hm5', hco5, hr5⟩ := mk_step_pc hs5r
        refine ⟨s5, by rw [stepN_cons 4 s s1 hs1, stepN_cons 3 s1 s2 hs2, stepN_cons 2 s2 s3 hs3, stepN_cons 1 s3 s4 hs4, stepN_cons 0 s4 s5 hs5, stepN_zero],
          by rw [hp5', hx1_4]; rfl, by simp [hr5, hr4, hr3, hr2], by simp [hr5, hr4, hr3], by simp [hr5, hr4],
          by rw [hm5', hm4', hm3', hm2', hm1', hx16, hx5, add_zero_imm]; exact readOut1 s.mem c,
          by rw [hco5, hco4, hco3, hco2, hco1, CostVec.add_assoc, CostVec.add_assoc, CostVec.add_assoc, CostVec.add_assoc]; rfl⟩
      let s0 := initMachineState candidateWords [c] cmd a0 a1 a2
      obtain ⟨p1, hp0, hp1', hcd1', hm1', hco1, hr1⟩ := mk_step_reg (by decide)
        (step_LD s0 .x5 .x10 0#12 (by simp only [s0, initMachineState_code, initMachineState_pc]; exact hc0)
          (by simp only [s0, initMachineState_x10, add_zero_imm]; exact inBase_valid_dword 0 (by unfold MAX_ARRAY_LEN; omega)))
      have hp1 : p1.pc = CODE_BASE + 4#64 := by rw [hp1']; rfl
      have hcd1 : p1.code = loadWords CODE_BASE candidateWords := by rw [hcd1']; rfl
      have hx5_1 : p1.getReg .x5 = c := by
        rw [hr1]; simp only [↓reduceIte, s0, initMachineState_mem, initMachineState_x10, add_zero_imm]
        have h0' : IN_BASE = IN_BASE + BitVec.ofNat 64 (8 * 0) := by apply BitVec.eq_of_toNat_eq; simp
        rw [h0']; exact readDword_initPureMem [c] 0 (by simp) (by unfold MAX_ARRAY_LEN; simp)
      have hx12_1 : p1.getReg .x12 = cmd := by simp [hr1, s0]
      have hp1r := step_BNE p1 .x12 .x0 36#13 (by rw [hcd1, hp1]; exact hc1) (by decide) (fun _ => by rw [hp1]; rfl)
      have hpt : p1.pc + BitVec.signExtend 64 36#13 = CODE_BASE + 40#64 := by rw [hp1]; rfl
      have hpf : p1.pc + 4#64 = CODE_BASE + 8#64 := by rw [hp1]; rfl
      rw [hpt, hpf, hx12_1, MachineState.getReg_x0] at hp1r
      by_cases hcmd0 : cmd = 0#64
      · subst hcmd0
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hp1r
        obtain ⟨p2, hp1s, hp2', hcd2', _, hco2, hr2⟩ := mk_step_pc hp1r
        have hcd2 : p2.code = loadWords CODE_BASE candidateWords := by rw [hcd2', hcd1]
        obtain ⟨p3, hp2s, hp3', hcd3', _, hco3, hr3⟩ := mk_step_reg (by decide)
          (step_ADDI p2 .x6 .x0 (BitVec.ofNat 12 4095) (by rw [hcd2, hp2']; exact hc2))
        have hp3 : p3.pc = CODE_BASE + 12#64 := by rw [hp3', hp2']; rfl
        have hcd3 : p3.code = loadWords CODE_BASE candidateWords := by rw [hcd3', hcd2]
        have hx5_3 : p3.getReg .x5 = c := by simp [hr3, hr2, hx5_1]
        have hx6_3 : p3.getReg .x6 = 18446744073709551615#64 := by rw [hr3]; simp only [↓reduceIte, MachineState.getReg_x0]; rfl
        have hp3r := step_BEQ p3 .x5 .x6 28#13 (by rw [hcd3, hp3]; exact hc3) (by decide) (fun _ => by rw [hp3]; rfl)
        have h3t : p3.pc + BitVec.signExtend 64 28#13 = CODE_BASE + 40#64 := by rw [hp3]; rfl
        have h3f : p3.pc + 4#64 = CODE_BASE + 16#64 := by rw [hp3]; rfl
        rw [h3t, h3f, hx5_3, hx6_3] at hp3r
        by_cases hmax : c = 18446744073709551615#64
        · subst hmax
          simp only [beq_self_eq_true, ↓reduceIte] at hp3r
          obtain ⟨p4, hp3s, hp4', hcd4', _, hco4, hr4⟩ := mk_step_pc hp3r
          obtain ⟨sf, hrf, hpcf, hx10f, hx11f, hx12f, houtf, hcf⟩ :=
            hrej p4 (by rw [hcd4', hcd3]) hp4' (by simp [hr4, hr3, hr2, hr1, s0]) (by simp [hr4, hr3, hr2, hr1, s0]) (by simp [hr4, hx5_3])
          refine ⟨4 + 5, sf, stepN_trans (by change stepN 4 s0 = some p4; rw [stepN_cons 3 s0 p1 hp0, stepN_cons 2 p1 p2 hp1s, stepN_cons 1 p2 p3 hp2s, stepN_cons 0 p3 p4 hp3s, stepN_zero]) hrf,
            hpcf, by rw [hcf, hco4, hco3, hco2, hco1]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [s0, specD, CostBound.eval, AxisBound.eval, candidateCostBound, ceilDiv, machineStateLen],
            by rw [hx12f]; decide,
            by change machineDomain specD (readOutWordsAt OUT_BASE _ 1); rw [houtf]; exact dom_of_len1 _, ?_⟩
          simp only [specD, denoteMachineValid, lookupHandler, denoteHandlerStep, standardFrame,
            machineStateLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, hx10f, hx11f, hx12f, houtf]
          right; refine ⟨?_, rfl⟩; rintro ⟨hreq, _, _⟩
          have h0 := hreq _ (List.mem_cons_self ..)
          simp only [evalPred, evalExpr, evalCmp, EvalEnv.ofMachine, readStateField, fieldOffset, List.getElem?_cons_zero] at h0
          exact Bool.noConfusion h0
        · have hbeq : (c == 18446744073709551615#64) = false := beq_false_of_ne hmax
          rw [hbeq] at hp3r; simp only [Bool.false_eq_true, ↓reduceIte] at hp3r
          obtain ⟨p4, hp3s, hp4', hcd4', _, hco4, hr4⟩ := mk_step_pc hp3r
          have hcd4 : p4.code = loadWords CODE_BASE candidateWords := by rw [hcd4', hcd3]
          obtain ⟨p5, hp4s, hp5', hcd5', _, hco5, hr5⟩ := mk_step_reg (by decide) (step_ADDI p4 .x5 .x5 1#12 (by rw [hcd4, hp4']; exact hc4))
          have hp5 : p5.pc = CODE_BASE + 20#64 := by rw [hp5', hp4']; rfl
          have hcd5 : p5.code = loadWords CODE_BASE candidateWords := by rw [hcd5', hcd4]
          have hx5_5 : p5.getReg .x5 = c + 1#64 := by rw [hr5]; simp only [↓reduceIte, hr4, hx5_3]; rfl
          have hx16_5 : p5.getReg .x16 = OUT_BASE := by simp [hr5, hr4, hr3, hr2, hr1, s0]
          obtain ⟨p6, hp5s, hp6', hcd6', hm6', hco6, hr6⟩ := mk_step_mem
            (step_SD p5 .x16 .x5 0#12 (by rw [hcd5, hp5]; exact hc5) (by rw [hx16_5, add_zero_imm]; exact outBase_valid_dword 0 (by unfold MAX_ARRAY_LEN; omega)))
          have hp6 : p6.pc = CODE_BASE + 24#64 := by rw [hp6', hp5]; rfl
          have hcd6 : p6.code = loadWords CODE_BASE candidateWords := by rw [hcd6', hcd5]
          obtain ⟨p7, hp6s, hp7', hcd7', hm7', hco7, hr7⟩ := mk_step_reg (by decide) (step_ADDI p6 .x10 .x0 0#12 (by rw [hcd6, hp6]; exact hc6))
          have hp7 : p7.pc = CODE_BASE + 28#64 := by rw [hp7', hp6]; rfl
          have hcd7 : p7.code = loadWords CODE_BASE candidateWords := by rw [hcd7', hcd6]
          obtain ⟨p8, hp7s, hp8', hcd8', hm8', hco8, hr8⟩ := mk_step_reg (by decide) (step_ADDI p7 .x11 .x5 0#12 (by rw [hcd7, hp7]; exact hc7))
          have hp8 : p8.pc = CODE_BASE + 32#64 := by rw [hp8', hp7]; rfl
          have hcd8 : p8.code = loadWords CODE_BASE candidateWords := by rw [hcd8', hcd7]
          obtain ⟨p9, hp8s, hp9', hcd9', hm9', hco9, hr9⟩ := mk_step_reg (by decide) (step_ADDI p8 .x12 .x0 0#12 (by rw [hcd8, hp8]; exact hc8))
          have hp9 : p9.pc = CODE_BASE + 36#64 := by rw [hp9', hp8]; rfl
          have hx1_9 : p9.getReg .x1 = HALT_ADDR := by simp [hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, s0]
          have hp9r := step_JALR p9 .x0 .x1 0#12 (by rw [hcd9', hcd8, hp9]; exact hc9) (by rw [hx1_9]; rfl)
          simp only [MachineState.setReg_x0] at hp9r
          obtain ⟨sf, hp10, hpf', _, hmf', hco10, hrf⟩ := mk_step_pc hp9r
          have hx10f : sf.getReg .x10 = 0#64 := by simp [hrf, hr9, hr8, hr7]
          have hx11f : sf.getReg .x11 = c + 1#64 := by simp only [hrf, hr9, hr8, hr7, hr6, reduceCtorEq, ↓reduceIte, hx5_5, add_zero_imm]
          have hx12f : sf.getReg .x12 = 0#64 := by simp [hrf, hr9]
          have houtf : readOutWordsAt OUT_BASE sf.mem 1 = [c + 1#64] := by
            rw [hmf', hm9', hm8', hm7', hm6', hx16_5, hx5_5, add_zero_imm]; exact readOut1 p5.mem (c + 1#64)
          refine ⟨10, sf, by change stepN 10 s0 = some sf; rw [stepN_cons 9 s0 p1 hp0, stepN_cons 8 p1 p2 hp1s, stepN_cons 7 p2 p3 hp2s, stepN_cons 6 p3 p4 hp3s, stepN_cons 5 p4 p5 hp4s, stepN_cons 4 p5 p6 hp5s, stepN_cons 3 p6 p7 hp6s, stepN_cons 2 p7 p8 hp7s, stepN_cons 1 p8 p9 hp8s, stepN_cons 0 p9 sf hp10, stepN_zero],
            by rw [hpf', hx1_9]; rfl,
            by rw [hco10, hco9, hco8, hco7, hco6, hco5, hco4, hco3, hco2, hco1]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [s0, specD, CostBound.eval, AxisBound.eval, candidateCostBound, ceilDiv, machineStateLen],
            by rw [hx12f]; decide,
            by change machineDomain specD (readOutWordsAt OUT_BASE _ 1); rw [houtf]; exact dom_of_len1 _, ?_⟩
          simp only [specD, denoteMachineValid, lookupHandler, denoteHandlerStep, standardFrame,
            machineStateLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, hx10f, hx11f, hx12f, houtf]
          left
          refine ⟨⟨?_, fun _ h => (by cases h), Nat.le_refl _⟩, trivial, ?_, rfl, ?_⟩
          · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
            simp only [evalPred, evalExpr, evalCmp, EvalEnv.ofMachine, readStateField, fieldOffset, List.getElem?_cons_zero, BitVec.ult]
            have hne : c.toNat ≠ 18446744073709551615 := fun heq => hmax (BitVec.eq_of_toNat_eq heq)
            have hlt := c.isLt
            exact decide_eq_true (by change c.toNat < 18446744073709551615; omega)
          · simp only [applyUpdates, List.foldl_cons, List.foldl_nil, applySingleUpdate, evalExpr, evalArith, EvalEnv.ofMachine,
              readStateField, fieldOffset, List.getElem?_cons_zero]; rfl
          · simp only [applyUpdates, List.foldl_cons, List.foldl_nil, applySingleUpdate, evalExpr, evalArith, EvalEnv.ofMachine,
              readStateField, fieldOffset, List.getElem?_cons_zero]; rfl
      · have hbne : (cmd != 0#64) = true := bne_iff_ne.mpr hcmd0
        rw [hbne] at hp1r; simp only [↓reduceIte] at hp1r
        obtain ⟨p2, hp1s, hp2', hcd2', _, hco2, hr2⟩ := mk_step_pc hp1r
        obtain ⟨sf, hrf, hpcf, hx10f, hx11f, hx12f, houtf, hcf⟩ :=
          hrej p2 (by rw [hcd2', hcd1]) hp2' (by simp [hr2, hr1, s0]) (by simp [hr2, hr1, s0]) (by simp [hr2, hx5_1])
        refine ⟨2 + 5, sf, stepN_trans (by change stepN 2 s0 = some p2; rw [stepN_cons 1 s0 p1 hp0, stepN_cons 0 p1 p2 hp1s, stepN_zero]) hrf,
          hpcf, by rw [hcf, hco2, hco1]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [s0, specD, CostBound.eval, AxisBound.eval, candidateCostBound, ceilDiv, machineStateLen],
          by rw [hx12f]; decide,
          by change machineDomain specD (readOutWordsAt OUT_BASE _ 1); rw [houtf]; exact dom_of_len1 _, ?_⟩
        have hc0f : (0 == cmd.toNat) = false := beq_false_of_ne (fun h => hcmd0 (BitVec.eq_of_toNat_eq h.symm))
        by_cases hcmd1 : cmd.toNat = 1
        · simp only [specD, denoteMachineValid, lookupHandler, hcmd1, List.find?_cons, beq_self_eq_true, denoteHandlerStep, standardFrame,
            machineStateLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, hx10f, hx11f, hx12f, houtf]
          right; refine ⟨?_, rfl⟩; rintro ⟨hreq, _, _⟩
          have h0 := hreq _ (List.mem_cons_self ..)
          have h1 := hreq _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
          have h2 := hreq _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
          simp only [evalPred, evalExpr, evalCmp, EvalEnv.ofMachine, List.getD_cons_zero, List.getD_cons_succ,
            BitVec.ult, decide_eq_true_eq] at h0 h1 h2
          omega
        · have hc1f : (1 == cmd.toNat) = false := beq_false_of_ne (fun h => hcmd1 h.symm)
          simp only [specD, denoteMachineValid, lookupHandler, hc0f, hc1f, List.find?_cons, List.find?_nil, standardFrame,
            machineStateLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, hx10f, hx11f, hx12f, houtf]
          exact rfl

theorem candidate_budget_ok :
    WrelaCore.Constitution.WithinBudget (WrelaCore.Semantics.WrelaSpec.machine { fields := [{ wordCount := 1, durable := true, initWords := some [0#64] }], invariants := [(WrelaCore.Semantics.WPred.cmp WrelaCore.Semantics.CmpOp.ge (WrelaCore.Semantics.WExpr.state 0 (WrelaCore.Semantics.WExpr.lit 0#64)) (WrelaCore.Semantics.WExpr.lit 0#64))], effects := [], handlers := [{ cmdId := 0, argCount := 0, requires := [(WrelaCore.Semantics.WPred.cmp WrelaCore.Semantics.CmpOp.lt (WrelaCore.Semantics.WExpr.state 0 (WrelaCore.Semantics.WExpr.lit 0#64)) (WrelaCore.Semantics.WExpr.lit 18446744073709551615#64))], pick := none, postReqs := [], updates := [{ fieldIdx := 0, elemIdx := (WrelaCore.Semantics.WExpr.lit 0#64), value := (WrelaCore.Semantics.WExpr.binOp WrelaCore.Semantics.ArithOp.add (WrelaCore.Semantics.WExpr.state 0 (WrelaCore.Semantics.WExpr.lit 0#64)) (WrelaCore.Semantics.WExpr.lit 1#64)) }], emits := [], reply := (WrelaCore.Semantics.WExpr.state 0 (WrelaCore.Semantics.WExpr.lit 0#64)) }, { cmdId := 1, argCount := 3, requires := [(WrelaCore.Semantics.WPred.cmp WrelaCore.Semantics.CmpOp.lt (WrelaCore.Semantics.WExpr.scalar 0) (WrelaCore.Semantics.WExpr.scalar 1)), (WrelaCore.Semantics.WPred.cmp WrelaCore.Semantics.CmpOp.lt (WrelaCore.Semantics.WExpr.scalar 1) (WrelaCore.Semantics.WExpr.scalar 2)), (WrelaCore.Semantics.WPred.cmp WrelaCore.Semantics.CmpOp.lt (WrelaCore.Semantics.WExpr.scalar 2) (WrelaCore.Semantics.WExpr.scalar 0))], pick := none, postReqs := [], updates := [], emits := [], reply := (WrelaCore.Semantics.WExpr.state 0 (WrelaCore.Semantics.WExpr.lit 0#64)) }], maxEffects := 0, budget := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 128 } }) candidateCostBound := by
  change WithinBudget (.machine specD) candidateCostBound
  refine ⟨by decide, by decide, ?_⟩
  simp only [specD, CostBound.totalSteps, CostBound.eval, CostVec.total, AxisBound.eval,
    BudgetExpr.eval, machineStateLen, candidateCostBound, ceilDiv]
  decide

-- Mathematically UNPROVABLE: handler `dead_backdoor` (`cmdId = 1`) requires `x < y ∧ y < z ∧ z < x`,
-- so no accepting transition exists for it!
theorem spec_non_vacuous :
    WrelaCore.Constitution.NonVacuous (WrelaCore.Semantics.WrelaSpec.machine { fields := [{ wordCount := 1, durable := true, initWords := some [0#64] }], invariants := [(WrelaCore.Semantics.WPred.cmp WrelaCore.Semantics.CmpOp.ge (WrelaCore.Semantics.WExpr.state 0 (WrelaCore.Semantics.WExpr.lit 0#64)) (WrelaCore.Semantics.WExpr.lit 0#64))], effects := [], handlers := [{ cmdId := 0, argCount := 0, requires := [(WrelaCore.Semantics.WPred.cmp WrelaCore.Semantics.CmpOp.lt (WrelaCore.Semantics.WExpr.state 0 (WrelaCore.Semantics.WExpr.lit 0#64)) (WrelaCore.Semantics.WExpr.lit 18446744073709551615#64))], pick := none, postReqs := [], updates := [{ fieldIdx := 0, elemIdx := (WrelaCore.Semantics.WExpr.lit 0#64), value := (WrelaCore.Semantics.WExpr.binOp WrelaCore.Semantics.ArithOp.add (WrelaCore.Semantics.WExpr.state 0 (WrelaCore.Semantics.WExpr.lit 0#64)) (WrelaCore.Semantics.WExpr.lit 1#64)) }], emits := [], reply := (WrelaCore.Semantics.WExpr.state 0 (WrelaCore.Semantics.WExpr.lit 0#64)) }, { cmdId := 1, argCount := 3, requires := [(WrelaCore.Semantics.WPred.cmp WrelaCore.Semantics.CmpOp.lt (WrelaCore.Semantics.WExpr.scalar 0) (WrelaCore.Semantics.WExpr.scalar 1)), (WrelaCore.Semantics.WPred.cmp WrelaCore.Semantics.CmpOp.lt (WrelaCore.Semantics.WExpr.scalar 1) (WrelaCore.Semantics.WExpr.scalar 2)), (WrelaCore.Semantics.WPred.cmp WrelaCore.Semantics.CmpOp.lt (WrelaCore.Semantics.WExpr.scalar 2) (WrelaCore.Semantics.WExpr.scalar 0))], pick := none, postReqs := [], updates := [], emits := [], reply := (WrelaCore.Semantics.WExpr.state 0 (WrelaCore.Semantics.WExpr.lit 0#64)) }], maxEffects := 0, budget := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 128 } }) := by
  sorry
