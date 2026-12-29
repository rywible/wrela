/-
  Zero-sorry 6-kernel RV64IM `Solution.lean` for `cas_seed/canonical/add1_codec/spec.wrela`.
  Uses flat `StepReg`/`StepPC` combinators for O(1) proof-term size and fast 6-kernel elaboration.
-/
import WrelaCore.Core.Canonical

open WrelaCore.Isa.Rv64
open WrelaCore.Semantics
open WrelaCore.Constitution
open WrelaCore.Core.RelationalContract
open WrelaCore.Core.Canonical

def canonicalBehavior : WrelaCore.Core.Canonical.CanonBehavior :=
  WrelaCore.Core.Canonical.CanonBehavior.birel { name := "add1_codec", aName := "plain", aTy := WrelaCore.Core.Canonical.CanonType.u64, bName := "wire", bTy := WrelaCore.Core.Canonical.CanonType.u64, domFwd := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.lt (WrelaCore.Core.Canonical.CanonExpr.var "plain") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1000)), domInv := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.ge (WrelaCore.Core.Canonical.CanonExpr.var "wire") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "wire") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1000))), canonA := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.lt (WrelaCore.Core.Canonical.CanonExpr.var "plain") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1000)), canonB := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.ge (WrelaCore.Core.Canonical.CanonExpr.var "wire") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "wire") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1000))), rel := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "wire") (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.var "plain") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1))) }

def canonicalDeploy : WrelaCore.Core.Canonical.CanonDeploy :=
  { checkerVersion := 1, target := "rv64im", stepBudget := { linNum := 4, linDen := 1, logMul := 0, quadMul := 0, constVal := 64 }, maxEffects := 0, maxMemBytes := 4096, memoryMode := WrelaCore.Core.Canonical.CanonMemoryMode.privateMem, extraConstraints := [] }

def candidateWords : List (BitVec 32) :=
  [0x3e800293#32, 0x00059a63#32, 0x02567263#32, 0x00160513#32, 0x00000593#32, 0x00008067#32, 0x00060a63#32, 0x00c2e863#32, 0xfff60513#32, 0x00000593#32, 0x00008067#32, 0x00100513#32, 0x00100593#32, 0x00008067#32]

def candidateCostBound : WrelaCore.Constitution.CostBound :=
  { alu := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 3 }, mem := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 }, branch := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 4 }, mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } }

theorem candidate_words_exact :
  candidateWords = [0x3e800293#32, 0x00059a63#32, 0x02567263#32, 0x00160513#32, 0x00000593#32, 0x00008067#32, 0x00060a63#32, 0x00c2e863#32, 0xfff60513#32, 0x00000593#32, 0x00008067#32, 0x00100513#32, 0x00100593#32, 0x00008067#32] :=
  rfl

theorem candidate_cost_exact :
  candidateCostBound = { alu := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 3 }, mem := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 }, branch := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 4 }, mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } } :=
  rfl

section Add1CodecProof

private inductive StepReg (s : MachineState) (rd : Reg) (v pc' : Word) (c : CostVec) : Prop where
  | mk (s' : MachineState) (hstep : step s = some s') (hpc : s'.pc = pc')
       (hcode : s'.code = s.code) (hcost : s'.cost = s.cost + c)
       (hreg : ∀ r, s'.getReg r = if r = rd then v else s.getReg r)

private inductive StepPC (s : MachineState) (pc' : Word) (c : CostVec) : Prop where
  | mk (s' : MachineState) (hstep : step s = some s') (hpc : s'.pc = pc')
       (hcode : s'.code = s.code) (hcost : s'.cost = s.cost + c)
       (hreg : ∀ r, s'.getReg r = s.getReg r)

private theorem mk_step_reg {s : MachineState} {rd : Reg} {v pc' : Word} {c : CostVec}
    (hstep : step s = some (((s.setReg rd v).setPC pc').addCost c)) (hrd : rd ≠ .x0) :
    StepReg s rd v pc' c :=
  ⟨_, hstep, rfl, by simp, by simp, fun r => by by_cases h : r = rd <;> simp [h, hrd]⟩

private theorem mk_step_pc {s : MachineState} {pc' : Word} {c : CostVec}
    (hstep : step s = some ((s.setPC pc').addCost c)) : StepPC s pc' c :=
  ⟨_, hstep, rfl, rfl, rfl, fun _ => rfl⟩

private theorem mk_step_ret {s : MachineState} {pc' : Word}
    (hstep : step s = some (((s.setReg .x0 (s.pc + 4#64)).setPC pc').addCost { branch := 1 })) :
    StepPC s pc' { branch := 1 } :=
  ⟨_, hstep, rfl, by simp, by simp, fun r => by simp⟩

private theorem fetch_at (k : Nat) (i : Instr)
    (hk : candidateWords[k]? = some (encode i)) (hb : 4 * k < 2 ^ 64) :
    loadWords CODE_BASE candidateWords (CODE_BASE + BitVec.ofNat 64 (4 * k)) = some (encode i) := by
  rw [loadWords_at CODE_BASE candidateWords k hb, hk]

private theorem stepN_det_halt {s0 s' : MachineState} {n : Nat}
    (hRun : stepN n s0 = some s') (hPc : s'.pc = HALT_ADDR)
    (hNone : ∀ st, st.pc = HALT_ADDR → st.code = s0.code → step st = none)
    {m : Nat} {t' : MachineState}
    (hRun2 : stepN m s0 = some t') (hPc2 : t'.pc = HALT_ADDR) :
    t' = s' := by
  have hCodePres : ∀ k a b, stepN k a = some b → b.code = a.code := by
    intro k
    induction k with
    | zero => intro a b h; simp [stepN] at h; subst h; rfl
    | succ k' ih =>
      intro a b h
      unfold stepN at h
      cases hs : step a with
      | none => rw [hs] at h; cases h
      | some a1 => rw [hs] at h; exact (ih a1 b h).trans (step_code hs)
  have hStepN_split : ∀ a b st fin, stepN (a + b) st = some fin → ∃ mid, stepN a st = some mid ∧ stepN b mid = some fin := by
    intro a
    induction a with
    | zero => intro b st fin h; exact ⟨st, rfl, by simpa using h⟩
    | succ a' ih =>
      intro b st fin h
      rw [Nat.succ_add] at h
      unfold stepN at h
      cases hs : step st with
      | none => rw [hs] at h; cases h
      | some st1 =>
        rw [hs] at h
        obtain ⟨mid, h1, h2⟩ := ih b st1 fin h
        exact ⟨mid, by rw [stepN_cons a' st st1 hs, h1], h2⟩
  have hNoSucc : ∀ st k fin, st.pc = HALT_ADDR → st.code = s0.code → stepN (k + 1) st = some fin → False := by
    intro st k fin hpc hcd h
    unfold stepN at h
    rw [hNone st hpc hcd] at h
    cases h
  by_cases hEq : n = m
  · subst hEq; rw [hRun] at hRun2; exact Option.some.inj hRun2.symm
  · rcases Nat.lt_or_gt_of_ne hEq with hlt | hgt
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hlt
      rw [hk] at hRun2
      obtain ⟨mid, h1, h2⟩ := hStepN_split n (k + 1) s0 t' hRun2
      rw [hRun] at h1
      have hMid : mid = s' := Option.some.inj h1.symm
      rw [hMid] at h2
      exact False.elim (hNoSucc s' k t' hPc (hCodePres n s0 s' hRun) h2)
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hgt
      rw [hk] at hRun
      obtain ⟨mid, h1, h2⟩ := hStepN_split m (k + 1) s0 s' hRun
      rw [hRun2] at h1
      have hMid : mid = t' := Option.some.inj h1.symm
      rw [hMid] at h2
      exact False.elim (hNoSucc t' k s' hPc2 (hCodePres m s0 t' hRun2) h2)

private theorem code_halt_none (st : MachineState) (hpc : st.pc = HALT_ADDR)
    (hcode : st.code = loadWords CODE_BASE candidateWords) : step st = none := by
  unfold step
  rw [hcode, hpc]
  have hNone : loadWords CODE_BASE candidateWords HALT_ADDR = none := by decide
  rw [hNone]

private theorem add_one_toNat (a : Word) (ha : a.toNat < 1000) :
    (a + BitVec.signExtend 64 1#12).toNat = a.toNat + 1 := by
  have h1 : (BitVec.signExtend 64 1#12).toNat = 1 := rfl
  rw [BitVec.toNat_add, h1]
  exact Nat.mod_eq_of_lt (by omega)

private theorem sub_one_toNat (w : Word) (h1 : 1 ≤ w.toNat) (h2 : w.toNat ≤ 1000) :
    (w + BitVec.signExtend 64 0xfff#12).toNat = w.toNat - 1 := by
  have hm1 : (BitVec.signExtend 64 0xfff#12).toNat = 2 ^ 64 - 1 := rfl
  rw [BitVec.toNat_add, hm1]
  have hrew : w.toNat + (2 ^ 64 - 1) = (w.toNat - 1) + 2 ^ 64 := by omega
  rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem exec_reject_tail (s : MachineState)
    (hpc : s.pc = CODE_BASE + 44#64)
    (hcode : s.code = loadWords CODE_BASE candidateWords)
    (hx1 : s.getReg .x1 = HALT_ADDR) :
    ∃ s', stepN 3 s = some s' ∧ s'.pc = HALT_ADDR ∧
      s'.cost = s.cost + { alu := 2, branch := 1 } ∧
      s'.getReg .x10 = 1#64 ∧ s'.getReg .x11 = 1#64 := by
  obtain ⟨s1, hs1, hpc1, hcode1, hcost1, hreg1⟩ := mk_step_reg (by
    have hf : s.code s.pc = some (encode (.ADDI .x10 .x0 1#12)) := by
      rw [hcode, hpc]; exact fetch_at 11 (.ADDI .x10 .x0 1#12) rfl (by decide)
    have hst := step_ADDI s .x10 .x0 1#12 hf
    rw [hpc] at hst
    simpa [show (CODE_BASE + 44#64) + 4#64 = CODE_BASE + 48#64 by decide,
           show s.getReg .x0 + BitVec.signExtend 64 1#12 = 1#64 by simp] using hst) (by decide)
  rw [hcode] at hcode1
  obtain ⟨s2, hs2, hpc2, hcode2, hcost2, hreg2⟩ := mk_step_reg (by
    have hf : s1.code s1.pc = some (encode (.ADDI .x11 .x0 1#12)) := by
      rw [hcode1, hpc1]; exact fetch_at 12 (.ADDI .x11 .x0 1#12) rfl (by decide)
    have hst := step_ADDI s1 .x11 .x0 1#12 hf
    rw [hpc1] at hst
    simpa [show (CODE_BASE + 48#64) + 4#64 = CODE_BASE + 52#64 by decide,
           show s1.getReg .x0 + BitVec.signExtend 64 1#12 = 1#64 by simp] using hst) (by decide)
  rw [hcode1] at hcode2; rw [hcost1] at hcost2
  obtain ⟨s3, hs3, hpc3, _, hcost3, hreg3⟩ := mk_step_ret (by
    have hf : s2.code s2.pc = some (encode (.JALR .x0 .x1 0#12)) := by
      rw [hcode2, hpc2]; exact fetch_at 13 (.JALR .x0 .x1 0#12) rfl (by decide)
    have hx1_2 : s2.getReg .x1 = HALT_ADDR := by rw [hreg2]; simp [hreg1, hx1]
    have hst := step_JALR s2 .x0 .x1 0#12 hf (by rw [hx1_2]; decide)
    rw [hx1_2] at hst
    simpa [show (HALT_ADDR + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64 = HALT_ADDR by decide] using hst)
  rw [hcost2] at hcost3
  refine ⟨s3, ?_, hpc3, ?_, ?_, ?_⟩
  · rw [stepN_cons 2 s s1 hs1, stepN_cons 1 s1 s2 hs2, stepN_cons 0 s2 s3 hs3]; rfl
  · rw [hcost3]; cases s.cost; rfl
  · rw [hreg3, hreg2]; simp [hreg1]
  · rw [hreg3, hreg2]; rfl

private theorem exec_fwd_ok (a : Word) (ha : a.toNat < 1000)
    (e : Nat → Word) (so : Nat → SeedOpst) :
    rv64BiRelExecutes standardFrame candidateWords candidateCostBound 0#64 a e so
      (.ok (wordToCanonVal (a + BitVec.signExtend 64 1#12))) := by
  let s0 := initPureStateAtFrame standardFrame candidateWords { arrays := [], scalars := [0#64, a] } e so
  have hcode0 : s0.code = loadWords CODE_BASE candidateWords := rfl
  have hpc0 : s0.pc = CODE_BASE := rfl
  have hcost0 : s0.cost = CostVec.zero := rfl
  obtain ⟨s1, hs1, hpc1, hcode1, hcost1, hreg1⟩ := mk_step_reg (by
    have hf : s0.code s0.pc = some (encode (.ADDI .x5 .x0 1000#12)) := by
      rw [hcode0, hpc0]; simpa using fetch_at 0 (.ADDI .x5 .x0 1000#12) rfl (by decide)
    have hst := step_ADDI s0 .x5 .x0 1000#12 hf
    rw [hpc0] at hst
    simpa [show s0.getReg .x0 + BitVec.signExtend 64 1000#12 = 1000#64 by simp] using hst) (by decide)
  rw [hcode0] at hcode1; rw [hcost0] at hcost1
  obtain ⟨s2, hs2, hpc2, hcode2, hcost2, hreg2⟩ := mk_step_pc (by
    have hf : s1.code s1.pc = some (encode (.BNE .x11 .x0 20#13)) := by
      rw [hcode1, hpc1]; exact fetch_at 1 (.BNE .x11 .x0 20#13) rfl (by decide)
    have hx11 : s1.getReg .x11 = 0#64 := by rw [hreg1]; rfl
    have hst := step_BNE s1 .x11 .x0 20#13 hf rfl (fun _ => by rw [hpc1]; decide)
    rw [hx11, hpc1] at hst
    simpa [show (CODE_BASE + 4#64) + 4#64 = CODE_BASE + 8#64 by decide] using hst)
  rw [hcode1] at hcode2; rw [hcost1] at hcost2
  obtain ⟨s3, hs3, hpc3, hcode3, hcost3, hreg3⟩ := mk_step_pc (by
    have hf : s2.code s2.pc = some (encode (.BGEU .x12 .x5 36#13)) := by
      rw [hcode2, hpc2]; exact fetch_at 2 (.BGEU .x12 .x5 36#13) rfl (by decide)
    have hx12 : s2.getReg .x12 = a := by rw [hreg2, hreg1]; rfl
    have hx5 : s2.getReg .x5 = 1000#64 := by rw [hreg2, hreg1]; rfl
    have hult : BitVec.ult a 1000#64 = true := by simpa [BitVec.ult] using ha
    have hst := step_BGEU s2 .x12 .x5 36#13 hf rfl (fun _ => by rw [hpc2]; decide)
    rw [hx12, hx5, hult, hpc2] at hst
    simpa [show (CODE_BASE + 8#64) + 4#64 = CODE_BASE + 12#64 by decide] using hst)
  rw [hcode2] at hcode3; rw [hcost2] at hcost3
  obtain ⟨s4, hs4, hpc4, hcode4, hcost4, hreg4⟩ := mk_step_reg (by
    have hf : s3.code s3.pc = some (encode (.ADDI .x10 .x12 1#12)) := by
      rw [hcode3, hpc3]; exact fetch_at 3 (.ADDI .x10 .x12 1#12) rfl (by decide)
    have hx12 : s3.getReg .x12 = a := by rw [hreg3, hreg2, hreg1]; rfl
    have hst := step_ADDI s3 .x10 .x12 1#12 hf
    rw [hpc3, hx12] at hst
    simpa [show (CODE_BASE + 12#64) + 4#64 = CODE_BASE + 16#64 by decide] using hst) (by decide)
  rw [hcode3] at hcode4; rw [hcost3] at hcost4
  obtain ⟨s5, hs5, hpc5, hcode5, hcost5, hreg5⟩ := mk_step_reg (by
    have hf : s4.code s4.pc = some (encode (.ADDI .x11 .x0 0#12)) := by
      rw [hcode4, hpc4]; exact fetch_at 4 (.ADDI .x11 .x0 0#12) rfl (by decide)
    have hst := step_ADDI s4 .x11 .x0 0#12 hf
    rw [hpc4] at hst
    simpa [show (CODE_BASE + 16#64) + 4#64 = CODE_BASE + 20#64 by decide,
           show s4.getReg .x0 + BitVec.signExtend 64 0#12 = 0#64 by simp] using hst) (by decide)
  rw [hcode4] at hcode5; rw [hcost4] at hcost5
  obtain ⟨s6, hs6, hpc6, _, hcost6, hreg6⟩ := mk_step_ret (by
    have hf : s5.code s5.pc = some (encode (.JALR .x0 .x1 0#12)) := by
      rw [hcode5, hpc5]; exact fetch_at 5 (.JALR .x0 .x1 0#12) rfl (by decide)
    have hx1 : s5.getReg .x1 = HALT_ADDR := by rw [hreg5]; simp [hreg4, hreg3, hreg2, hreg1]; rfl
    have hst := step_JALR s5 .x0 .x1 0#12 hf (by rw [hx1]; decide)
    rw [hx1] at hst
    simpa [show (HALT_ADDR + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64 = HALT_ADDR by decide] using hst)
  rw [hcost5] at hcost6
  refine ⟨6, s6, ?_, hpc6, ?_, ?_⟩
  · rw [stepN_cons 5 s0 s1 hs1, stepN_cons 4 s1 s2 hs2, stepN_cons 3 s2 s3 hs3,
        stepN_cons 2 s3 s4 hs4, stepN_cons 1 s4 s5 hs5, stepN_cons 0 s5 s6 hs6]; rfl
  · rw [hcost6]; exact ⟨by decide, by decide, by decide, by decide⟩
  · have hx11 : s6.getReg .x11 = 0#64 := by rw [hreg6, hreg5]; rfl
    have hx10 : s6.getReg .x10 = a + BitVec.signExtend 64 1#12 := by rw [hreg6, hreg5]; simp [hreg4]
    simp [hx11, hx10]

private theorem exec_fwd_rej (a : Word) (ha : ¬ a.toNat < 1000)
    (e : Nat → Word) (so : Nat → SeedOpst) :
    rv64BiRelExecutes standardFrame candidateWords candidateCostBound 0#64 a e so
      (.reject (wordToCanonVal 1#64)) := by
  let s0 := initPureStateAtFrame standardFrame candidateWords { arrays := [], scalars := [0#64, a] } e so
  have hcode0 : s0.code = loadWords CODE_BASE candidateWords := rfl
  have hpc0 : s0.pc = CODE_BASE := rfl
  have hcost0 : s0.cost = CostVec.zero := rfl
  obtain ⟨s1, hs1, hpc1, hcode1, hcost1, hreg1⟩ := mk_step_reg (by
    have hf : s0.code s0.pc = some (encode (.ADDI .x5 .x0 1000#12)) := by
      rw [hcode0, hpc0]; simpa using fetch_at 0 (.ADDI .x5 .x0 1000#12) rfl (by decide)
    have hst := step_ADDI s0 .x5 .x0 1000#12 hf
    rw [hpc0] at hst
    simpa [show s0.getReg .x0 + BitVec.signExtend 64 1000#12 = 1000#64 by simp] using hst) (by decide)
  rw [hcode0] at hcode1; rw [hcost0] at hcost1
  obtain ⟨s2, hs2, hpc2, hcode2, hcost2, hreg2⟩ := mk_step_pc (by
    have hf : s1.code s1.pc = some (encode (.BNE .x11 .x0 20#13)) := by
      rw [hcode1, hpc1]; exact fetch_at 1 (.BNE .x11 .x0 20#13) rfl (by decide)
    have hx11 : s1.getReg .x11 = 0#64 := by rw [hreg1]; rfl
    have hst := step_BNE s1 .x11 .x0 20#13 hf rfl (fun _ => by rw [hpc1]; decide)
    rw [hx11, hpc1] at hst
    simpa [show (CODE_BASE + 4#64) + 4#64 = CODE_BASE + 8#64 by decide] using hst)
  rw [hcode1] at hcode2; rw [hcost1] at hcost2
  obtain ⟨s3, hs3, hpc3, hcode3, hcost3, hreg3⟩ := mk_step_pc (by
    have hf : s2.code s2.pc = some (encode (.BGEU .x12 .x5 36#13)) := by
      rw [hcode2, hpc2]; exact fetch_at 2 (.BGEU .x12 .x5 36#13) rfl (by decide)
    have hx12 : s2.getReg .x12 = a := by rw [hreg2, hreg1]; rfl
    have hx5 : s2.getReg .x5 = 1000#64 := by rw [hreg2, hreg1]; rfl
    have hult : BitVec.ult a 1000#64 = false := by
      cases h : BitVec.ult a 1000#64 with
      | false => rfl
      | true => exact absurd (by simpa [BitVec.ult] using h) ha
    have hst := step_BGEU s2 .x12 .x5 36#13 hf rfl (fun _ => by rw [hpc2]; decide)
    rw [hx12, hx5, hult, hpc2] at hst
    simpa [show (CODE_BASE + 8#64) + BitVec.signExtend 64 36#13 = CODE_BASE + 44#64 by decide] using hst)
  rw [hcode2] at hcode3; rw [hcost2] at hcost3
  have hx1_3 : s3.getReg .x1 = HALT_ADDR := by rw [hreg3, hreg2, hreg1]; rfl
  obtain ⟨s6, htail, hpc6, hcost6, hx10, hx11⟩ := exec_reject_tail s3 hpc3 hcode3 hx1_3
  rw [hcost3] at hcost6
  refine ⟨6, s6, ?_, hpc6, ?_, ?_⟩
  · rw [stepN_cons 5 s0 s1 hs1, stepN_cons 4 s1 s2 hs2, stepN_cons 3 s2 s3 hs3, htail]
  · rw [hcost6]; exact ⟨by decide, by decide, by decide, by decide⟩
  · simp [hx10, hx11]

private theorem exec_inv_ok (w : Word) (h1 : 1 ≤ w.toNat) (h2 : w.toNat ≤ 1000)
    (e : Nat → Word) (so : Nat → SeedOpst) :
    rv64BiRelExecutes standardFrame candidateWords candidateCostBound 1#64 w e so
      (.ok (wordToCanonVal (w + BitVec.signExtend 64 0xfff#12))) := by
  let s0 := initPureStateAtFrame standardFrame candidateWords { arrays := [], scalars := [1#64, w] } e so
  have hcode0 : s0.code = loadWords CODE_BASE candidateWords := rfl
  have hpc0 : s0.pc = CODE_BASE := rfl
  have hcost0 : s0.cost = CostVec.zero := rfl
  obtain ⟨s1, hs1, hpc1, hcode1, hcost1, hreg1⟩ := mk_step_reg (by
    have hf : s0.code s0.pc = some (encode (.ADDI .x5 .x0 1000#12)) := by
      rw [hcode0, hpc0]; simpa using fetch_at 0 (.ADDI .x5 .x0 1000#12) rfl (by decide)
    have hst := step_ADDI s0 .x5 .x0 1000#12 hf
    rw [hpc0] at hst
    simpa [show s0.getReg .x0 + BitVec.signExtend 64 1000#12 = 1000#64 by simp] using hst) (by decide)
  rw [hcode0] at hcode1; rw [hcost0] at hcost1
  obtain ⟨s2, hs2, hpc2, hcode2, hcost2, hreg2⟩ := mk_step_pc (by
    have hf : s1.code s1.pc = some (encode (.BNE .x11 .x0 20#13)) := by
      rw [hcode1, hpc1]; exact fetch_at 1 (.BNE .x11 .x0 20#13) rfl (by decide)
    have hx11 : s1.getReg .x11 = 1#64 := by rw [hreg1]; rfl
    have hst := step_BNE s1 .x11 .x0 20#13 hf rfl (fun _ => by rw [hpc1]; decide)
    rw [hx11, hpc1] at hst
    simpa [show (CODE_BASE + 4#64) + BitVec.signExtend 64 20#13 = CODE_BASE + 24#64 by decide] using hst)
  rw [hcode1] at hcode2; rw [hcost1] at hcost2
  obtain ⟨s3, hs3, hpc3, hcode3, hcost3, hreg3⟩ := mk_step_pc (by
    have hf : s2.code s2.pc = some (encode (.BEQ .x12 .x0 20#13)) := by
      rw [hcode2, hpc2]; exact fetch_at 6 (.BEQ .x12 .x0 20#13) rfl (by decide)
    have hx12 : s2.getReg .x12 = w := by rw [hreg2, hreg1]; rfl
    have hwNe0 : (w == 0#64) = false := by
      cases h : (w == 0#64) with
      | false => rfl
      | true => have hw0 := beq_iff_eq.mp h; subst hw0; simp at h1
    have hst := step_BEQ s2 .x12 .x0 20#13 hf rfl (fun _ => by rw [hpc2]; decide)
    rw [hx12, hpc2] at hst
    simpa [hwNe0, show (CODE_BASE + 24#64) + 4#64 = CODE_BASE + 28#64 by decide] using hst)
  rw [hcode2] at hcode3; rw [hcost2] at hcost3
  obtain ⟨s4, hs4, hpc4, hcode4, hcost4, hreg4⟩ := mk_step_pc (by
    have hf : s3.code s3.pc = some (encode (.BLTU .x5 .x12 16#13)) := by
      rw [hcode3, hpc3]; exact fetch_at 7 (.BLTU .x5 .x12 16#13) rfl (by decide)
    have hx5 : s3.getReg .x5 = 1000#64 := by rw [hreg3, hreg2, hreg1]; rfl
    have hx12 : s3.getReg .x12 = w := by rw [hreg3, hreg2, hreg1]; rfl
    have hult : BitVec.ult 1000#64 w = false := by
      cases h : BitVec.ult 1000#64 w with
      | false => rfl
      | true => have hlt : 1000 < w.toNat := by simpa [BitVec.ult] using h
                omega
    have hst := step_BLTU s3 .x5 .x12 16#13 hf rfl (fun _ => by rw [hpc3]; decide)
    rw [hx5, hx12, hult, hpc3] at hst
    simpa [show (CODE_BASE + 28#64) + 4#64 = CODE_BASE + 32#64 by decide] using hst)
  rw [hcode3] at hcode4; rw [hcost3] at hcost4
  obtain ⟨s5, hs5, hpc5, hcode5, hcost5, hreg5⟩ := mk_step_reg (by
    have hf : s4.code s4.pc = some (encode (.ADDI .x10 .x12 0xfff#12)) := by
      rw [hcode4, hpc4]; exact fetch_at 8 (.ADDI .x10 .x12 0xfff#12) rfl (by decide)
    have hx12 : s4.getReg .x12 = w := by rw [hreg4, hreg3, hreg2, hreg1]; rfl
    have hst := step_ADDI s4 .x10 .x12 0xfff#12 hf
    rw [hpc4, hx12] at hst
    simpa [show (CODE_BASE + 32#64) + 4#64 = CODE_BASE + 36#64 by decide] using hst) (by decide)
  rw [hcode4] at hcode5; rw [hcost4] at hcost5
  obtain ⟨s6, hs6, hpc6, hcode6, hcost6, hreg6⟩ := mk_step_reg (by
    have hf : s5.code s5.pc = some (encode (.ADDI .x11 .x0 0#12)) := by
      rw [hcode5, hpc5]; exact fetch_at 9 (.ADDI .x11 .x0 0#12) rfl (by decide)
    have hst := step_ADDI s5 .x11 .x0 0#12 hf
    rw [hpc5] at hst
    simpa [show (CODE_BASE + 36#64) + 4#64 = CODE_BASE + 40#64 by decide,
           show s5.getReg .x0 + BitVec.signExtend 64 0#12 = 0#64 by simp] using hst) (by decide)
  rw [hcode5] at hcode6; rw [hcost5] at hcost6
  obtain ⟨s7, hs7, hpc7, _, hcost7, hreg7⟩ := mk_step_ret (by
    have hf : s6.code s6.pc = some (encode (.JALR .x0 .x1 0#12)) := by
      rw [hcode6, hpc6]; exact fetch_at 10 (.JALR .x0 .x1 0#12) rfl (by decide)
    have hx1 : s6.getReg .x1 = HALT_ADDR := by rw [hreg6]; simp [hreg5, hreg4, hreg3, hreg2, hreg1]; rfl
    have hst := step_JALR s6 .x0 .x1 0#12 hf (by rw [hx1]; decide)
    rw [hx1] at hst
    simpa [show (HALT_ADDR + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64 = HALT_ADDR by decide] using hst)
  rw [hcost6] at hcost7
  refine ⟨7, s7, ?_, hpc7, ?_, ?_⟩
  · rw [stepN_cons 6 s0 s1 hs1, stepN_cons 5 s1 s2 hs2, stepN_cons 4 s2 s3 hs3,
        stepN_cons 3 s3 s4 hs4, stepN_cons 2 s4 s5 hs5, stepN_cons 1 s5 s6 hs6,
        stepN_cons 0 s6 s7 hs7]; rfl
  · rw [hcost7]; exact ⟨by decide, by decide, by decide, by decide⟩
  · have hx11 : s7.getReg .x11 = 0#64 := by rw [hreg7, hreg6]; rfl
    have hx10 : s7.getReg .x10 = w + BitVec.signExtend 64 0xfff#12 := by rw [hreg7, hreg6]; simp [hreg5]
    simp [hx11, hx10]

private theorem exec_inv_rej (w : Word) (hOut : ¬ (1 ≤ w.toNat ∧ w.toNat ≤ 1000))
    (e : Nat → Word) (so : Nat → SeedOpst) :
    rv64BiRelExecutes standardFrame candidateWords candidateCostBound 1#64 w e so
      (.reject (wordToCanonVal 1#64)) := by
  let s0 := initPureStateAtFrame standardFrame candidateWords { arrays := [], scalars := [1#64, w] } e so
  have hcode0 : s0.code = loadWords CODE_BASE candidateWords := rfl
  have hpc0 : s0.pc = CODE_BASE := rfl
  have hcost0 : s0.cost = CostVec.zero := rfl
  obtain ⟨s1, hs1, hpc1, hcode1, hcost1, hreg1⟩ := mk_step_reg (by
    have hf : s0.code s0.pc = some (encode (.ADDI .x5 .x0 1000#12)) := by
      rw [hcode0, hpc0]; simpa using fetch_at 0 (.ADDI .x5 .x0 1000#12) rfl (by decide)
    have hst := step_ADDI s0 .x5 .x0 1000#12 hf
    rw [hpc0] at hst
    simpa [show s0.getReg .x0 + BitVec.signExtend 64 1000#12 = 1000#64 by simp] using hst) (by decide)
  rw [hcode0] at hcode1; rw [hcost0] at hcost1
  obtain ⟨s2, hs2, hpc2, hcode2, hcost2, hreg2⟩ := mk_step_pc (by
    have hf : s1.code s1.pc = some (encode (.BNE .x11 .x0 20#13)) := by
      rw [hcode1, hpc1]; exact fetch_at 1 (.BNE .x11 .x0 20#13) rfl (by decide)
    have hx11 : s1.getReg .x11 = 1#64 := by rw [hreg1]; rfl
    have hst := step_BNE s1 .x11 .x0 20#13 hf rfl (fun _ => by rw [hpc1]; decide)
    rw [hx11, hpc1] at hst
    simpa [show (CODE_BASE + 4#64) + BitVec.signExtend 64 20#13 = CODE_BASE + 24#64 by decide] using hst)
  rw [hcode1] at hcode2; rw [hcost1] at hcost2
  by_cases hw0 : w = 0#64
  · obtain ⟨s3, hs3, hpc3, hcode3, hcost3, hreg3⟩ := mk_step_pc (by
      have hf : s2.code s2.pc = some (encode (.BEQ .x12 .x0 20#13)) := by
        rw [hcode2, hpc2]; exact fetch_at 6 (.BEQ .x12 .x0 20#13) rfl (by decide)
      have hx12 : s2.getReg .x12 = 0#64 := by rw [hreg2, hreg1]; exact hw0
      have hst := step_BEQ s2 .x12 .x0 20#13 hf rfl (fun _ => by rw [hpc2]; decide)
      rw [hx12, hpc2] at hst
      simpa [show (CODE_BASE + 24#64) + BitVec.signExtend 64 20#13 = CODE_BASE + 44#64 by decide] using hst)
    rw [hcode2] at hcode3; rw [hcost2] at hcost3
    have hx1_3 : s3.getReg .x1 = HALT_ADDR := by rw [hreg3, hreg2, hreg1]; rfl
    obtain ⟨s6, htail, hpc6, hcost6, hx10, hx11⟩ := exec_reject_tail s3 hpc3 hcode3 hx1_3
    rw [hcost3] at hcost6
    refine ⟨6, s6, ?_, hpc6, ?_, ?_⟩
    · rw [stepN_cons 5 s0 s1 hs1, stepN_cons 4 s1 s2 hs2, stepN_cons 3 s2 s3 hs3, htail]
    · rw [hcost6]; exact ⟨by decide, by decide, by decide, by decide⟩
    · simp [hx10, hx11]
  · have hwGt : 1000 < w.toNat := by
      have hpos : w.toNat ≠ 0 := fun h => hw0 (BitVec.eq_of_toNat_eq h)
      omega
    obtain ⟨s3, hs3, hpc3, hcode3, hcost3, hreg3⟩ := mk_step_pc (by
      have hf : s2.code s2.pc = some (encode (.BEQ .x12 .x0 20#13)) := by
        rw [hcode2, hpc2]; exact fetch_at 6 (.BEQ .x12 .x0 20#13) rfl (by decide)
      have hx12 : s2.getReg .x12 = w := by rw [hreg2, hreg1]; rfl
      have hwNe0 : (w == 0#64) = false := by
        cases h : (w == 0#64) with
        | false => rfl
        | true => exact absurd (beq_iff_eq.mp h) hw0
      have hst := step_BEQ s2 .x12 .x0 20#13 hf rfl (fun _ => by rw [hpc2]; decide)
      rw [hx12, hpc2] at hst
      simpa [hwNe0, show (CODE_BASE + 24#64) + 4#64 = CODE_BASE + 28#64 by decide] using hst)
    rw [hcode2] at hcode3; rw [hcost2] at hcost3
    obtain ⟨s4, hs4, hpc4, hcode4, hcost4, hreg4⟩ := mk_step_pc (by
      have hf : s3.code s3.pc = some (encode (.BLTU .x5 .x12 16#13)) := by
        rw [hcode3, hpc3]; exact fetch_at 7 (.BLTU .x5 .x12 16#13) rfl (by decide)
      have hx5 : s3.getReg .x5 = 1000#64 := by rw [hreg3, hreg2, hreg1]; rfl
      have hx12 : s3.getReg .x12 = w := by rw [hreg3, hreg2, hreg1]; rfl
      have hult : BitVec.ult 1000#64 w = true := by simpa [BitVec.ult] using hwGt
      have hst := step_BLTU s3 .x5 .x12 16#13 hf rfl (fun _ => by rw [hpc3]; decide)
      rw [hx5, hx12, hult, hpc3] at hst
      simpa [show (CODE_BASE + 28#64) + BitVec.signExtend 64 16#13 = CODE_BASE + 44#64 by decide] using hst)
    rw [hcode3] at hcode4; rw [hcost3] at hcost4
    have hx1_4 : s4.getReg .x1 = HALT_ADDR := by rw [hreg4, hreg3, hreg2, hreg1]; rfl
    obtain ⟨s7, htail, hpc7, hcost7, hx10, hx11⟩ := exec_reject_tail s4 hpc4 hcode4 hx1_4
    rw [hcost4] at hcost7
    refine ⟨7, s7, ?_, hpc7, ?_, ?_⟩
    · rw [stepN_cons 6 s0 s1 hs1, stepN_cons 5 s1 s2 hs2, stepN_cons 4 s2 s3 hs3, stepN_cons 3 s3 s4 hs4, htail]
    · rw [hcost7]; exact ⟨by decide, by decide, by decide, by decide⟩
    · simp [hx10, hx11]

private theorem birel_exec_det (dir arg : Word) (e : Nat → Word) (so : Nat → SeedOpst)
    (out1 out2 : Outcome CanonVal CanonVal)
    (h1 : rv64BiRelExecutes standardFrame candidateWords candidateCostBound dir arg e so out1)
    (h2 : rv64BiRelExecutes standardFrame candidateWords candidateCostBound dir arg e so out2) :
    out1 = out2 := by
  rcases h1 with ⟨n1, s1, hr1, hp1, _, ho1⟩
  rcases h2 with ⟨n2, s2, hr2, hp2, _, ho2⟩
  have hsEq := stepN_det_halt hr1 hp1 (fun st hpc hcd => code_halt_none st hpc hcd) hr2 hp2
  rw [ho1, ho2, hsEq]

theorem candidate_total_correct :
  WrelaCore.Core.Canonical.TotalCorrectRv64 WrelaCore.Constitution.standardFrame canonicalBehavior candidateWords candidateCostBound := by
  refine ⟨⟨by decide, by decide, by decide, by decide⟩, by decide, rfl, rfl, ?_, ?_, ?_⟩
  · intro dirWord argWord entropyTape seedOpstTape hDir
    rcases hDir with rfl | rfl
    · by_cases ha : argWord.toNat < 1000
      · refine ⟨.ok (wordToCanonVal (argWord + BitVec.signExtend 64 1#12)),
                exec_fwd_ok argWord ha entropyTape seedOpstTape, rfl, rfl, Or.inl ?_⟩
        have hPlus := add_one_toNat argWord ha
        have hwv : wordToCanonVal (argWord + BitVec.signExtend 64 1#12) = .u64 (argWord.toNat + 1) := by
          unfold wordToCanonVal; rw [hPlus]
        have hDomF : decide (argWord.toNat < 1000) = true := decide_eq_true ha
        have hLt64 : argWord.toNat + 1 < 18446744073709551616 := by omega
        refine ⟨rfl, wordToCanonVal argWord, rfl, ?_, ?_, ?_, ?_⟩
        · unfold evalProp; simp [canonicalBehavior, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, envLookup, evalBinOp, wordToCanonVal, u64InRange, hDomF]
        · rw [hwv]; unfold evalProp; simp [canonicalBehavior, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, envLookup, evalBinOp, u64InRange]; omega
        · rw [hwv]; unfold evalProp; simp [canonicalBehavior, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, envLookup, evalBinOp, u64InRange]; omega
        · rw [hwv]; unfold evalProp; simp [canonicalBehavior, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, envLookup, evalBinOp, evalValEq, wordToCanonVal, u64InRange, hLt64]
      · refine ⟨.reject (wordToCanonVal 1#64), exec_fwd_rej argWord ha entropyTape seedOpstTape, rfl, rfl, Or.inl ?_⟩
        refine ⟨rfl, wordToCanonVal argWord, rfl, ?_⟩
        intro hDom
        unfold evalProp at hDom
        simp [canonicalBehavior, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, envLookup, evalBinOp, wordToCanonVal, u64InRange] at hDom
        exact ha hDom
    · by_cases hw : 1 ≤ argWord.toNat ∧ argWord.toNat ≤ 1000
      · refine ⟨.ok (wordToCanonVal (argWord + BitVec.signExtend 64 0xfff#12)),
                exec_inv_ok argWord hw.1 hw.2 entropyTape seedOpstTape, rfl, rfl, Or.inr ?_⟩
        have hMinus := sub_one_toNat argWord hw.1 hw.2
        have hwv : wordToCanonVal (argWord + BitVec.signExtend 64 0xfff#12) = .u64 (argWord.toNat - 1) := by
          unfold wordToCanonVal; rw [hMinus]
        have hGe1 : decide (1 ≤ argWord.toNat) = true := decide_eq_true hw.1
        have hLeK : decide (argWord.toNat ≤ 1000) = true := decide_eq_true hw.2
        have hDomF : decide (argWord.toNat - 1 < 1000) = true := decide_eq_true (by omega)
        have hLt64 : argWord.toNat - 1 + 1 < 18446744073709551616 := by omega
        have hEqW : (argWord.toNat == argWord.toNat - 1 + 1) = true := by simp [Nat.sub_add_cancel hw.1]
        refine ⟨rfl, wordToCanonVal argWord, rfl, ?_, ?_, ?_, ?_⟩
        · unfold evalProp; simp [canonicalBehavior, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, envLookup, evalBinOp, wordToCanonVal, u64InRange, hGe1, hLeK]
        · rw [hwv]; unfold evalProp; simp [canonicalBehavior, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, envLookup, evalBinOp, u64InRange, hDomF]
        · rw [hwv]; unfold evalProp; simp [canonicalBehavior, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, envLookup, evalBinOp, u64InRange, hDomF]
        · rw [hwv]; unfold evalProp; simp [canonicalBehavior, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, envLookup, evalBinOp, evalValEq, wordToCanonVal, u64InRange, hLt64, hEqW]
      · refine ⟨.reject (wordToCanonVal 1#64), exec_inv_rej argWord hw entropyTape seedOpstTape, rfl, rfl, Or.inr ?_⟩
        refine ⟨rfl, wordToCanonVal argWord, rfl, ?_⟩
        intro hDom
        unfold evalProp at hDom
        simp [canonicalBehavior, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, envLookup, evalBinOp, wordToCanonVal, u64InRange] at hDom
        exact hw hDom
  · intro aWord bWord e1 e2 so1 so2 hDom _ hEnc
    have ha : aWord.toNat < 1000 := by
      unfold evalProp at hDom
      simp [canonicalBehavior, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, envLookup, evalBinOp, wordToCanonVal, u64InRange] at hDom
      exact hDom
    have hDet := birel_exec_det 0#64 aWord e1 so1 _ _ hEnc (exec_fwd_ok aWord ha e1 so1)
    have hbNat : bWord.toNat = (aWord + BitVec.signExtend 64 1#12).toNat := by
      injection hDet with hv; injection hv
    have hPlus := add_one_toNat aWord ha
    have hbRange : 1 ≤ bWord.toNat ∧ bWord.toNat ≤ 1000 := by omega
    have hInv := exec_inv_ok bWord hbRange.1 hbRange.2 e2 so2
    have hBack : (bWord + BitVec.signExtend 64 0xfff#12).toNat = aWord.toNat := by
      rw [sub_one_toNat bWord hbRange.1 hbRange.2]; omega
    have hEqWord : bWord + BitVec.signExtend 64 0xfff#12 = aWord := BitVec.eq_of_toNat_eq hBack
    rwa [hEqWord] at hInv
  · intro bWord aWord e1 e2 so1 so2 hDom _ hDec
    have hb : 1 ≤ bWord.toNat ∧ bWord.toNat ≤ 1000 := by
      unfold evalProp at hDom
      simp [canonicalBehavior, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, envLookup, evalBinOp, wordToCanonVal, u64InRange] at hDom
      exact hDom
    have hDet := birel_exec_det 1#64 bWord e1 so1 _ _ hDec (exec_inv_ok bWord hb.1 hb.2 e1 so1)
    have haNat : aWord.toNat = (bWord + BitVec.signExtend 64 0xfff#12).toNat := by
      injection hDet with hv; injection hv
    have hMinus := sub_one_toNat bWord hb.1 hb.2
    have haLt : aWord.toNat < 1000 := by omega
    have hFwd := exec_fwd_ok aWord haLt e2 so2
    have hBack : (aWord + BitVec.signExtend 64 1#12).toNat = bWord.toNat := by
      rw [add_one_toNat aWord haLt]; omega
    have hEqWord : aWord + BitVec.signExtend 64 1#12 = bWord := BitVec.eq_of_toNat_eq hBack
    rwa [hEqWord] at hFwd

theorem candidate_budget_ok :
  WrelaCore.Core.Canonical.WithinBudgetRv64 canonicalBehavior canonicalDeploy candidateWords candidateCostBound 1 1 := by
  refine ⟨rfl, by decide, rfl, by decide, ⟨by decide, by decide, by decide, by decide⟩,
          by decide, by decide, by decide, by decide, by decide, trivial, ?_, ?_⟩
  · intro n _ _
    simp [CostBound.totalSteps, CostBound.eval, CostVec.total, AxisBound.eval,
          CanonStepBudget.toAxisBound, ceilDiv, canonicalDeploy, candidateCostBound]
  · intro kv hkv
    cases hkv

theorem spec_non_vacuous :
  WrelaCore.Core.Canonical.NonVacuous canonicalBehavior := by
  exact ⟨.u64 41, .u64 42, rfl, rfl, rfl, rfl, rfl⟩

end Add1CodecProof
