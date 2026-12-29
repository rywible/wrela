/-
  Zero-sorry 6-kernel RV64IM proof for `specs/algorithms/search_argmin_canon.wrela`.
  Proves TotalCorrectRv64, WithinBudgetRv64, NonVacuous, and smallest-index tie-breaking
  with flat StepReg/StepPC combinators.

  Zero `sorry`, zero custom axioms, zero `native_decide`/`bv_decide`, zero floats.
-/
import WrelaCore.Core.Canonical

open WrelaCore.Isa.Rv64
open WrelaCore.Semantics
open WrelaCore.Constitution
open WrelaCore.Core.RelationalContract
open WrelaCore.Core.Canonical

def canonicalBehavior : WrelaCore.Core.Canonical.CanonBehavior :=
  WrelaCore.Core.Canonical.CanonBehavior.pure { name := "search_argmin", params := [{ name := "xs", ty := (WrelaCore.Core.Canonical.CanonType.seq WrelaCore.Core.Canonical.CanonType.u64 1 1024) }], retTy := WrelaCore.Core.Canonical.CanonType.u64, dom := (WrelaCore.Core.Canonical.CanonExpr.boolLit true), accept := (WrelaCore.Core.Canonical.CanonExpr.boolLit true), ensure := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.lt (WrelaCore.Core.Canonical.CanonExpr.var "result") (WrelaCore.Core.Canonical.CanonExpr.call "len" [(WrelaCore.Core.Canonical.CanonExpr.var "xs")])) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.quant WrelaCore.Core.Canonical.CanonQuantKind.forallQ "j" (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) (WrelaCore.Core.Canonical.CanonExpr.call "len" [(WrelaCore.Core.Canonical.CanonExpr.var "xs")]) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.index (WrelaCore.Core.Canonical.CanonExpr.var "xs") (WrelaCore.Core.Canonical.CanonExpr.var "result")) (WrelaCore.Core.Canonical.CanonExpr.index (WrelaCore.Core.Canonical.CanonExpr.var "xs") (WrelaCore.Core.Canonical.CanonExpr.var "j")))) (WrelaCore.Core.Canonical.CanonExpr.quant WrelaCore.Core.Canonical.CanonQuantKind.forallQ "j" (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) (WrelaCore.Core.Canonical.CanonExpr.var "result") (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.lt (WrelaCore.Core.Canonical.CanonExpr.index (WrelaCore.Core.Canonical.CanonExpr.var "xs") (WrelaCore.Core.Canonical.CanonExpr.var "result")) (WrelaCore.Core.Canonical.CanonExpr.index (WrelaCore.Core.Canonical.CanonExpr.var "xs") (WrelaCore.Core.Canonical.CanonExpr.var "j")))))), tie := WrelaCore.Core.Canonical.CanonTiePolicy.smallest }

def canonicalDeploy : WrelaCore.Core.Canonical.CanonDeploy :=
  { checkerVersion := 1, target := "rv64im", stepBudget := { linNum := 10, linDen := 1, logMul := 0, quadMul := 0, constVal := 32 }, maxEffects := 0, maxMemBytes := 16384, memoryMode := WrelaCore.Core.Canonical.CanonMemoryMode.privateMem, extraConstraints := [] }

def candidateWords : List (BitVec 32) :=
  [0x00053283#32, 0x00000313#32, 0x00100393#32, 0x00850e13#32, 0x02b3f063#32, 0x000e3e83#32, 0x005ef663#32, 0x000e8293#32, 0x00038313#32, 0x00138393#32, 0x008e0e13#32, 0xfeb3e4e3#32, 0x00030513#32, 0x00000593#32, 0x00008067#32]

def candidateCostBound : WrelaCore.Constitution.CostBound :=
  { alu := { linNum := 4, linDen := 1, logMul := 0, quadMul := 0, constVal := 5 }, mem := { linNum := 1, linDen := 1, logMul := 0, quadMul := 0, constVal := 1 }, branch := { linNum := 2, linDen := 1, logMul := 0, quadMul := 0, constVal := 2 }, mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } }

theorem candidate_words_exact :
  candidateWords = [0x00053283#32, 0x00000313#32, 0x00100393#32, 0x00850e13#32, 0x02b3f063#32, 0x000e3e83#32, 0x005ef663#32, 0x000e8293#32, 0x00038313#32, 0x00138393#32, 0x008e0e13#32, 0xfeb3e4e3#32, 0x00030513#32, 0x00000593#32, 0x00008067#32] :=
  rfl

theorem candidate_cost_exact :
  candidateCostBound = { alu := { linNum := 4, linDen := 1, logMul := 0, quadMul := 0, constVal := 5 }, mem := { linNum := 1, linDen := 1, logMul := 0, quadMul := 0, constVal := 1 }, branch := { linNum := 2, linDen := 1, logMul := 0, quadMul := 0, constVal := 2 }, mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } } :=
  rfl

section SearchArgminProof

private inductive StepReg (s : MachineState) (rd : Reg) (v pc' : Word) (c : CostVec) : Prop where
  | mk (s' : MachineState) (hstep : step s = some s') (hpc : s'.pc = pc')
       (hcode : s'.code = s.code) (hmem : s'.mem = s.mem) (hcost : s'.cost = s.cost + c)
       (hreg : ∀ r, s'.getReg r = if r = rd then v else s.getReg r)

private inductive StepPC (s : MachineState) (pc' : Word) (c : CostVec) : Prop where
  | mk (s' : MachineState) (hstep : step s = some s') (hpc : s'.pc = pc')
       (hcode : s'.code = s.code) (hmem : s'.mem = s.mem) (hcost : s'.cost = s.cost + c)
       (hreg : ∀ r, s'.getReg r = s.getReg r)

private theorem mk_step_reg {s : MachineState} {rd : Reg} {v pc' : Word} {c : CostVec}
    (hstep : step s = some (((s.setReg rd v).setPC pc').addCost c)) (hrd : rd ≠ .x0) :
    StepReg s rd v pc' c :=
  ⟨_, hstep, rfl, by simp, by simp, by simp, fun r => by by_cases h : r = rd <;> simp [h, hrd]⟩

private theorem mk_step_pc {s : MachineState} {pc' : Word} {c : CostVec}
    (hstep : step s = some ((s.setPC pc').addCost c)) : StepPC s pc' c :=
  ⟨_, hstep, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem mk_step_ret {s : MachineState} {pc' : Word}
    (hstep : step s = some (((s.setReg .x0 (s.pc + 4#64)).setPC pc').addCost { branch := 1 })) :
    StepPC s pc' { branch := 1 } :=
  ⟨_, hstep, rfl, by simp, by simp, by simp, fun r => by simp⟩

private theorem fetch_at (k : Nat) (i : Instr)
    (hk : candidateWords[k]? = some (encode i)) (hb : 4 * k < 2 ^ 64) :
    loadWords CODE_BASE candidateWords (CODE_BASE + BitVec.ofNat 64 (4 * k)) = some (encode i) := by
  rw [loadWords_at CODE_BASE candidateWords k hb, hk]

private theorem add_zero_imm (x : Word) : x + BitVec.signExtend 64 0#12 = x := by
  apply BitVec.eq_of_toNat_eq
  have h0 : (BitVec.signExtend 64 0#12).toNat = 0 := rfl
  rw [BitVec.toNat_add, h0, Nat.add_zero, Nat.mod_eq_of_lt x.isLt]

private theorem inBase_add_toNat (off : Nat) (h : off < 0x10000) :
    (IN_BASE + BitVec.ofNat 64 off).toNat = IN_BASE.toNat + off := by
  have hb : IN_BASE.toNat = 0x40000000 := rfl
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem addr_add_8 (base : Word) (k : Nat) (hk : 8 * k + 8 < 2 ^ 64) :
    (base + BitVec.ofNat 64 (8 * k)) + BitVec.signExtend 64 8#12 =
      base + BitVec.ofNat 64 (8 * (k + 1)) := by
  have h8 : BitVec.signExtend 64 8#12 = BitVec.ofNat 64 8 := rfl
  rw [h8, BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem idx_add_1 (k : Nat) (hk : k + 1 < 2 ^ 64) :
    BitVec.ofNat 64 k + BitVec.signExtend 64 1#12 = BitVec.ofNat 64 (k + 1) := by
  have h1 : BitVec.signExtend 64 1#12 = BitVec.ofNat 64 1 := rfl
  rw [h1]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem inBase_zero : IN_BASE + BitVec.ofNat 64 (8 * 0) = IN_BASE := by
  apply BitVec.eq_of_toNat_eq
  rw [inBase_add_toNat 0 (by omega), Nat.add_zero]

private theorem cost_add_alu (a b : CostVec) : (a + b).alu = a.alu + b.alu := rfl
private theorem cost_add_mem (a b : CostVec) : (a + b).mem = a.mem + b.mem := rfl
private theorem cost_add_branch (a b : CostVec) : (a + b).branch = a.branch + b.branch := rfl
private theorem cost_add_mulDiv (a b : CostVec) : (a + b).mulDiv = a.mulDiv + b.mulDiv := rfl

private theorem epilogue_run (s : MachineState) (bestIdx : Word)
    (hpc : s.pc = CODE_BASE + 48#64)
    (hcode : s.code = loadWords CODE_BASE candidateWords)
    (hx6 : s.getReg .x6 = bestIdx)
    (hx1 : s.getReg .x1 = HALT_ADDR) :
    ∃ s', stepN 3 s = some s' ∧
      s'.pc = HALT_ADDR ∧
      s'.getReg .x10 = bestIdx ∧
      s'.getReg .x11 = 0#64 ∧
      s'.cost = s.cost + { alu := 2, mem := 0, branch := 1, mulDiv := 0 } := by
  obtain ⟨s1, hs1, hp1, hc1, _, hco1, hr1⟩ := mk_step_reg (by
    have hf : s.code s.pc = some (encode (.ADDI .x10 .x6 0#12)) := by
      rw [hcode, hpc]; exact fetch_at 12 (.ADDI .x10 .x6 0#12) rfl (by decide)
    have hst := step_ADDI s .x10 .x6 0#12 hf
    rw [hpc, hx6, add_zero_imm] at hst
    simpa [show (CODE_BASE + 48#64) + 4#64 = CODE_BASE + 52#64 by decide] using hst) (by decide)
  rw [hcode] at hc1
  obtain ⟨s2, hs2, hp2, hc2, _, hco2, hr2⟩ := mk_step_reg (by
    have hf : s1.code s1.pc = some (encode (.ADDI .x11 .x0 0#12)) := by
      rw [hc1, hp1]; exact fetch_at 13 (.ADDI .x11 .x0 0#12) rfl (by decide)
    have hst := step_ADDI s1 .x11 .x0 0#12 hf
    rw [hp1] at hst
    simpa [show (CODE_BASE + 52#64) + 4#64 = CODE_BASE + 56#64 by decide,
           show s1.getReg .x0 + BitVec.signExtend 64 0#12 = 0#64 by simp] using hst) (by decide)
  rw [hc1] at hc2; rw [hco1] at hco2
  obtain ⟨s3, hs3, hp3, _, _, hco3, hr3⟩ := mk_step_ret (by
    have hf : s2.code s2.pc = some (encode (.JALR .x0 .x1 0#12)) := by
      rw [hc2, hp2]; exact fetch_at 14 (.JALR .x0 .x1 0#12) rfl (by decide)
    have hx1_2 : s2.getReg .x1 = HALT_ADDR := by simp [hr2, hr1, hx1]
    have hst := step_JALR s2 .x0 .x1 0#12 hf (by rw [hx1_2]; decide)
    rw [hx1_2] at hst
    simpa [show (HALT_ADDR + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64 = HALT_ADDR by decide] using hst)
  rw [hco2] at hco3
  refine ⟨s3, by rw [stepN_cons 2 s s1 hs1, stepN_cons 1 s1 s2 hs2, stepN_cons 0 s2 s3 hs3]; rfl,
    hp3, by simp [hr3, hr2, hr1], by simp [hr3, hr2], by rw [hco3]; cases s.cost; rfl⟩

private def IsBestPrefix (xs : List Word) (k bestIdx : Nat) (bestVal : Word) : Prop :=
  bestIdx < k ∧
  xs[bestIdx]? = some bestVal ∧
  (∀ j, j < k → ∀ w, xs[j]? = some w → bestVal.toNat ≤ w.toNat) ∧
  (∀ j, j < bestIdx → ∀ w, xs[j]? = some w → bestVal.toNat < w.toNat)

private theorem loop_run (xs : List Word) (hLen : xs.length ≤ 1024) :
    ∀ (rem i bestIdx : Nat) (bestVal : Word) (s : MachineState),
      i + rem = xs.length →
      rem ≥ 1 →
      s.pc = CODE_BASE + 20#64 →
      s.code = loadWords CODE_BASE candidateWords →
      (∀ j, j < xs.length → readDword s.mem (IN_BASE + BitVec.ofNat 64 (8 * j)) = xs[j]!) →
      s.getReg .x1 = HALT_ADDR →
      s.getReg .x5 = bestVal →
      s.getReg .x6 = BitVec.ofNat 64 bestIdx →
      s.getReg .x7 = BitVec.ofNat 64 i →
      s.getReg .x11 = BitVec.ofNat 64 xs.length →
      s.getReg .x28 = IN_BASE + BitVec.ofNat 64 (8 * i) →
      IsBestPrefix xs i bestIdx bestVal →
      ∃ steps s' finalIdx finalVal,
        stepN steps s = some s' ∧
        s'.pc = CODE_BASE + 48#64 ∧
        s'.code = s.code ∧
        s'.getReg .x1 = HALT_ADDR ∧
        s'.getReg .x6 = BitVec.ofNat 64 finalIdx ∧
        s'.cost.alu ≤ s.cost.alu + 4 * rem ∧
        s'.cost.mem ≤ s.cost.mem + rem ∧
        s'.cost.branch ≤ s.cost.branch + 2 * rem ∧
        s'.cost.mulDiv = s.cost.mulDiv ∧
        IsBestPrefix xs xs.length finalIdx finalVal := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ _ hge; omega
  | succ rem ih =>
    intro i bestIdx bestVal s hSum _ hpc hcode hmem hx1 hx5 hx6 hx7 hx11 hx28 hBest
    have hiLt : i < xs.length := by omega
    have hi1024 : i < 1024 := by omega
    have hvEq : readDword s.mem (IN_BASE + BitVec.ofNat 64 (8 * i)) = xs[i]! := hmem i hiLt
    have hGetI : xs[i]? = some xs[i]! := by
      rw [List.getElem?_eq_getElem hiLt, getElem!_pos xs i hiLt]
    obtain ⟨s1, hs1, hp1, hc1, hm1, hco1, hr1⟩ := mk_step_reg (by
      have hf : s.code s.pc = some (encode (.LD .x29 .x28 0#12)) := by
        rw [hcode, hpc]; exact fetch_at 5 (.LD .x29 .x28 0#12) rfl (by decide)
      have hst := step_LD s .x29 .x28 0#12 hf (by rw [hx28, add_zero_imm]; exact inBase_valid_dword i hi1024)
      rw [hpc, hx28, add_zero_imm, hvEq] at hst
      simpa [show (CODE_BASE + 20#64) + 4#64 = CODE_BASE + 24#64 by decide] using hst) (by decide)
    rw [hcode] at hc1
    have hBranch :
        ∃ stepsB sB newIdx newVal,
          stepN stepsB s1 = some sB ∧
          sB.pc = CODE_BASE + 36#64 ∧
          sB.code = loadWords CODE_BASE candidateWords ∧
          sB.mem = s.mem ∧
          sB.getReg .x1 = HALT_ADDR ∧
          sB.getReg .x5 = newVal ∧
          sB.getReg .x6 = BitVec.ofNat 64 newIdx ∧
          sB.getReg .x7 = BitVec.ofNat 64 i ∧
          sB.getReg .x11 = BitVec.ofNat 64 xs.length ∧
          sB.getReg .x28 = IN_BASE + BitVec.ofNat 64 (8 * i) ∧
          sB.cost.alu ≤ s1.cost.alu + 2 ∧
          sB.cost.mem = s1.cost.mem ∧
          sB.cost.branch = s1.cost.branch + 1 ∧
          sB.cost.mulDiv = s1.cost.mulDiv ∧
          IsBestPrefix xs (i + 1) newIdx newVal := by
      by_cases hCmp : xs[i]!.toNat ≥ bestVal.toNat
      · have hGe : BitVec.ult xs[i]! bestVal = false := by
          rw [BitVec.ult]; simp only [decide_eq_false_iff_not]; omega
        obtain ⟨s2, hs2, hp2, hc2, hm2, hco2, hr2⟩ := mk_step_pc (by
          have hf : s1.code s1.pc = some (encode (.BGEU .x29 .x5 12#13)) := by
            rw [hc1, hp1]; exact fetch_at 6 (.BGEU .x29 .x5 12#13) rfl (by decide)
          have hst := step_BGEU s1 .x29 .x5 12#13 hf rfl (by rw [hp1]; intro _; decide)
          have hr29 : s1.getReg .x29 = xs[i]! := by simp [hr1]
          have hr5 : s1.getReg .x5 = bestVal := by simp [hr1, hx5]
          rw [hp1, hr29, hr5, hGe] at hst
          simpa [show (CODE_BASE + 24#64) + BitVec.signExtend 64 12#13 = CODE_BASE + 36#64 by decide] using hst)
        refine ⟨1, s2, bestIdx, bestVal, by rw [stepN_one]; exact hs2, hp2, by rw [hc2, hc1], by rw [hm2, hm1],
          by rw [hr2, hr1]; simp [hx1], by rw [hr2, hr1]; simp [hx5], by rw [hr2, hr1]; simp [hx6],
          by rw [hr2, hr1]; simp [hx7], by rw [hr2, hr1]; simp [hx11], by rw [hr2, hr1]; simp [hx28],
          by rw [hco2, cost_add_alu]; dsimp; omega,
          by rw [hco2, cost_add_mem]; exact Nat.add_zero _,
          by rw [hco2, cost_add_branch],
          by rw [hco2, cost_add_mulDiv]; exact Nat.add_zero _, ?_⟩
        rcases hBest with ⟨hbLt, hbAt, hbLe, hbStrict⟩
        refine ⟨by omega, hbAt, ?_, hbStrict⟩
        intro j hj w hw
        by_cases hjEq : j = i
        · subst hjEq; rw [hGetI] at hw; injection hw with hw; subst hw; omega
        · exact hbLe j (by omega) w hw
      · have hUlt : BitVec.ult xs[i]! bestVal = true := by
          rw [BitVec.ult]; simp only [decide_eq_true_eq]; omega
        obtain ⟨s2, hs2, hp2, hc2, hm2, hco2, hr2⟩ := mk_step_pc (by
          have hf : s1.code s1.pc = some (encode (.BGEU .x29 .x5 12#13)) := by
            rw [hc1, hp1]; exact fetch_at 6 (.BGEU .x29 .x5 12#13) rfl (by decide)
          have hst := step_BGEU s1 .x29 .x5 12#13 hf rfl (by rw [hp1]; intro _; decide)
          have hr29 : s1.getReg .x29 = xs[i]! := by simp [hr1]
          have hr5 : s1.getReg .x5 = bestVal := by simp [hr1, hx5]
          rw [hp1, hr29, hr5, hUlt] at hst
          simpa [show (CODE_BASE + 24#64) + 4#64 = CODE_BASE + 28#64 by decide] using hst)
        rw [hc1] at hc2
        obtain ⟨s3, hs3, hp3, hc3, hm3, hco3, hr3⟩ := mk_step_reg (by
          have hf : s2.code s2.pc = some (encode (.ADDI .x5 .x29 0#12)) := by
            rw [hc2, hp2]; exact fetch_at 7 (.ADDI .x5 .x29 0#12) rfl (by decide)
          have hst := step_ADDI s2 .x5 .x29 0#12 hf
          have hr29 : s2.getReg .x29 = xs[i]! := by simp [hr2, hr1]
          rw [hp2, hr29, add_zero_imm] at hst
          simpa [show (CODE_BASE + 28#64) + 4#64 = CODE_BASE + 32#64 by decide] using hst) (by decide)
        rw [hc2] at hc3; rw [hco2] at hco3
        obtain ⟨s4, hs4, hp4, hc4, hm4, hco4, hr4⟩ := mk_step_reg (by
          have hf : s3.code s3.pc = some (encode (.ADDI .x6 .x7 0#12)) := by
            rw [hc3, hp3]; exact fetch_at 8 (.ADDI .x6 .x7 0#12) rfl (by decide)
          have hst := step_ADDI s3 .x6 .x7 0#12 hf
          have hr7 : s3.getReg .x7 = BitVec.ofNat 64 i := by simp [hr3, hr2, hr1, hx7]
          rw [hp3, hr7, add_zero_imm] at hst
          simpa [show (CODE_BASE + 32#64) + 4#64 = CODE_BASE + 36#64 by decide] using hst) (by decide)
        rw [hc3] at hc4; rw [hco3] at hco4
        refine ⟨3, s4, i, xs[i]!,
          by rw [stepN_cons 2 s1 s2 hs2, stepN_cons 1 s2 s3 hs3, stepN_cons 0 s3 s4 hs4]; rfl, hp4,
          hc4, by rw [hm4, hm3, hm2, hm1],
          by rw [hr4, hr3, hr2, hr1]; simp [hx1], by rw [hr4, hr3]; simp, by rw [hr4]; simp,
          by rw [hr4, hr3, hr2, hr1]; simp [hx7], by rw [hr4, hr3, hr2, hr1]; simp [hx11],
          by rw [hr4, hr3, hr2, hr1]; simp [hx28],
          by rw [hco4, cost_add_alu, cost_add_alu, cost_add_alu]; dsimp; omega,
          by rw [hco4, cost_add_mem, cost_add_mem, cost_add_mem]; rfl,
          by rw [hco4, cost_add_branch, cost_add_branch, cost_add_branch]; rfl,
          by rw [hco4, cost_add_mulDiv, cost_add_mulDiv, cost_add_mulDiv]; rfl, ?_⟩
        rcases hBest with ⟨_, _, hbLe, _⟩
        refine ⟨by omega, hGetI, ?_, ?_⟩
        · intro j hj w hw
          by_cases hjEq : j = i
          · subst hjEq; rw [hGetI] at hw; injection hw with hw; subst hw; omega
          · have := hbLe j (by omega) w hw; omega
        · intro j hj w hw
          have := hbLe j hj w hw; omega
    rcases hBranch with ⟨stepsB, sB, newIdx, newVal, hsB, hpB, hcB, hmB, hx1B, hx5B, hx6B, hx7B, hx11B, hx28B,
      hAluB, hMemB, hBrB, hMdB, hBestNext⟩
    obtain ⟨s5, hs5, hp5, hc5, hm5, hco5, hr5⟩ := mk_step_reg (by
      have hf : sB.code sB.pc = some (encode (.ADDI .x7 .x7 1#12)) := by
        rw [hcB, hpB]; exact fetch_at 9 (.ADDI .x7 .x7 1#12) rfl (by decide)
      have hst := step_ADDI sB .x7 .x7 1#12 hf
      rw [hpB, hx7B, idx_add_1 i (by omega)] at hst
      simpa [show (CODE_BASE + 36#64) + 4#64 = CODE_BASE + 40#64 by decide] using hst) (by decide)
    rw [hcB] at hc5
    obtain ⟨s6, hs6, hp6, hc6, hm6, hco6, hr6⟩ := mk_step_reg (by
      have hf : s5.code s5.pc = some (encode (.ADDI .x28 .x28 8#12)) := by
        rw [hc5, hp5]; exact fetch_at 10 (.ADDI .x28 .x28 8#12) rfl (by decide)
      have hst := step_ADDI s5 .x28 .x28 8#12 hf
      have hr28 : s5.getReg .x28 = IN_BASE + BitVec.ofNat 64 (8 * i) := by simp [hr5, hx28B]
      rw [hp5, hr28, addr_add_8 IN_BASE i (by omega)] at hst
      simpa [show (CODE_BASE + 40#64) + 4#64 = CODE_BASE + 44#64 by decide] using hst) (by decide)
    rw [hc5] at hc6; rw [hco5] at hco6
    cases rem with
    | zero =>
      have hUltF : BitVec.ult (BitVec.ofNat 64 (i + 1)) (BitVec.ofNat 64 xs.length) = false := by
        rw [BitVec.ult]; simp only [BitVec.toNat_ofNat, decide_eq_false_iff_not]
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      obtain ⟨s7, hs7, hp7, hc7, _, hco7, hr7⟩ := mk_step_pc (by
        have hf : s6.code s6.pc = some (encode (.BLTU .x7 .x11 (-24#13))) := by
          rw [hc6, hp6]; exact fetch_at 11 (.BLTU .x7 .x11 (-24#13)) rfl (by decide)
        have hst := step_BLTU s6 .x7 .x11 (-24#13) hf rfl (by rw [hp6]; intro _; decide)
        have hr7_6 : s6.getReg .x7 = BitVec.ofNat 64 (i + 1) := by simp [hr6, hr5]
        have hr11_6 : s6.getReg .x11 = BitVec.ofNat 64 xs.length := by simp [hr6, hr5, hx11B]
        rw [hp6, hr7_6, hr11_6, hUltF] at hst
        simpa [show (CODE_BASE + 44#64) + 4#64 = CODE_BASE + 48#64 by decide] using hst)
      rw [hco6] at hco7
      have hEqLen : i + 1 = xs.length := by omega
      have h3 : stepN 3 sB = some s7 := by
        rw [stepN_cons 2 sB s5 hs5, stepN_cons 1 s5 s6 hs6, stepN_cons 0 s6 s7 hs7]; rfl
      refine ⟨1 + stepsB + 3, s7, newIdx, newVal,
        stepN_trans (stepN_trans (by rw [stepN_one]; exact hs1) hsB) h3,
        hp7, by rw [hc7, hc6, hcode],
        by rw [hr7, hr6, hr5]; simp [hx1B], by rw [hr7, hr6, hr5]; simp [hx6B], ?_, ?_, ?_, ?_, hEqLen ▸ hBestNext⟩
      · rw [hco7, cost_add_alu, cost_add_alu, cost_add_alu]; rw [hco1, cost_add_alu] at hAluB; dsimp at hAluB ⊢; omega
      · rw [hco7, cost_add_mem, cost_add_mem, cost_add_mem, hMemB, hco1, cost_add_mem]; dsimp; omega
      · rw [hco7, cost_add_branch, cost_add_branch, cost_add_branch, hBrB, hco1, cost_add_branch]; dsimp; omega
      · rw [hco7, cost_add_mulDiv, cost_add_mulDiv, cost_add_mulDiv, hMdB, hco1, cost_add_mulDiv]; rfl
    | succ rem' =>
      have hUltT : BitVec.ult (BitVec.ofNat 64 (i + 1)) (BitVec.ofNat 64 xs.length) = true := by
        rw [BitVec.ult]; simp only [BitVec.toNat_ofNat, decide_eq_true_eq]
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      obtain ⟨s7, hs7, hp7, hc7, hm7, hco7, hr7⟩ := mk_step_pc (by
        have hf : s6.code s6.pc = some (encode (.BLTU .x7 .x11 (-24#13))) := by
          rw [hc6, hp6]; exact fetch_at 11 (.BLTU .x7 .x11 (-24#13)) rfl (by decide)
        have hst := step_BLTU s6 .x7 .x11 (-24#13) hf rfl (by rw [hp6]; intro _; decide)
        have hr7_6 : s6.getReg .x7 = BitVec.ofNat 64 (i + 1) := by simp [hr6, hr5]
        have hr11_6 : s6.getReg .x11 = BitVec.ofNat 64 xs.length := by simp [hr6, hr5, hx11B]
        rw [hp6, hr7_6, hr11_6, hUltT] at hst
        simpa [show (CODE_BASE + 44#64) + BitVec.signExtend 64 (-24#13) = CODE_BASE + 20#64 by decide] using hst)
      rw [hco6] at hco7; rw [hc6] at hc7
      obtain ⟨stepsR, sF, fIdx, fVal, hsR, hpF, hcF, hx1F, hx6F, hAluF, hMemF, hBrF, hMdF, hBestF⟩ :=
        ih (i + 1) newIdx newVal s7 (by omega) (by omega) hp7 hc7
          (by rw [hm7, hm6, hm5, hmB]; exact hmem)
          (by rw [hr7, hr6, hr5]; simp [hx1B])
          (by rw [hr7, hr6, hr5]; simp [hx5B])
          (by rw [hr7, hr6, hr5]; simp [hx6B])
          (by rw [hr7, hr6, hr5]; simp)
          (by rw [hr7, hr6, hr5]; simp [hx11B])
          (by rw [hr7, hr6]; simp)
          hBestNext
      have h3 : stepN 3 sB = some s7 := by
        rw [stepN_cons 2 sB s5 hs5, stepN_cons 1 s5 s6 hs6, stepN_cons 0 s6 s7 hs7]; rfl
      refine ⟨1 + stepsB + 3 + stepsR, sF, fIdx, fVal,
        stepN_trans (stepN_trans (stepN_trans (by rw [stepN_one]; exact hs1) hsB) h3) hsR,
        hpF, by rw [hcF, hc7, hcode], hx1F, hx6F, ?_, ?_, ?_, ?_, hBestF⟩
      · rw [hco7, cost_add_alu, cost_add_alu, cost_add_alu] at hAluF; rw [hco1, cost_add_alu] at hAluB; dsimp at hAluB hAluF; omega
      · rw [hco7, cost_add_mem, cost_add_mem, cost_add_mem, hMemB, hco1, cost_add_mem] at hMemF; dsimp at hMemF; omega
      · rw [hco7, cost_add_branch, cost_add_branch, cost_add_branch, hBrB, hco1, cost_add_branch] at hBrF; dsimp at hBrF; omega
      · rw [hMdF, hco7, cost_add_mulDiv, cost_add_mulDiv, cost_add_mulDiv, hMdB, hco1, cost_add_mulDiv]; rfl

private theorem eval_binOp_step (f : Nat) (o c n : CanonEnv) (op : CanonBinOp) (e1 e2 : CanonExpr)
    (v1 v2 : CanonVal)
    (h1 : WrelaCore.Core.Canonical.evalExpr f o c n e1 = some v1)
    (h2 : WrelaCore.Core.Canonical.evalExpr f o c n e2 = some v2) :
    WrelaCore.Core.Canonical.evalExpr (f + 1) o c n (.binOp op e1 e2) = evalBinOp op v1 v2 := by
  show (match WrelaCore.Core.Canonical.evalExpr f o c n e1, WrelaCore.Core.Canonical.evalExpr f o c n e2 with
        | some lv, some rv => evalBinOp op lv rv
        | _, _ => none) = evalBinOp op v1 v2
  rw [h1, h2]

private theorem eval_index_step (f : Nat) (o c n : CanonEnv) (eb ei : CanonExpr)
    (vs : List CanonVal) (k : Nat) (v : CanonVal)
    (hb : WrelaCore.Core.Canonical.evalExpr f o c n eb = some (.seq vs))
    (hi : WrelaCore.Core.Canonical.evalExpr f o c n ei = some (.u64 k))
    (hv : vs[k]? = some v) :
    WrelaCore.Core.Canonical.evalExpr (f + 1) o c n (.index eb ei) = some v := by
  show (match WrelaCore.Core.Canonical.evalExpr f o c n eb, WrelaCore.Core.Canonical.evalExpr f o c n ei with
        | some (.seq xs), some (.u64 i) => xs[i]?
        | _, _ => none) = some v
  rw [hb, hi]
  exact hv

private theorem eval_len_xs (f : Nat) (env : CanonEnv) (vs : List CanonVal)
    (hl : envLookup env "xs" = some (.seq vs)) :
    WrelaCore.Core.Canonical.evalExpr (f + 2) [] env [] (.call "len" [.var "xs"]) = some (.u64 vs.length) := by
  have h1 : WrelaCore.Core.Canonical.evalExpr (f + 1) [] env [] (.var "xs") = some (.seq vs) := hl
  show (match ([CanonExpr.var "xs"].mapM (WrelaCore.Core.Canonical.evalExpr (f + 1) [] env [])) with
        | some vs' => evalBuiltinCall "len" vs'
        | none => none) = some (.u64 vs.length)
  simp only [List.mapM, List.mapM.loop, h1, Option.bind_eq_bind, Option.bind_some, pure,
    List.reverse_cons, List.reverse_nil, List.nil_append, evalBuiltinCall]

private theorem eval_argmin_ensure (xs : List Word) (idx : Nat) (bestVal : Word)
    (hLen : xs.length ≤ 1024)
    (hBest : IsBestPrefix xs xs.length idx bestVal) :
    evalProp [] [("result", .u64 idx), ("xs", .seq (xs.map wordToCanonVal))] []
      (.binOp .and
        (.binOp .lt (.var "result") (.call "len" [.var "xs"]))
        (.binOp .and
          (.quant .forallQ "j" (.u64Lit 0) (.call "len" [.var "xs"])
            (.binOp .le (.index (.var "xs") (.var "result")) (.index (.var "xs") (.var "j"))))
          (.quant .forallQ "j" (.u64Lit 0) (.var "result")
            (.binOp .lt (.index (.var "xs") (.var "result")) (.index (.var "xs") (.var "j")))))) := by
  rcases hBest with ⟨hIdxLt, hIdxAt, hAllLe, hPrevLt⟩
  let vals := xs.map wordToCanonVal
  let env : CanonEnv := [("result", .u64 idx), ("xs", .seq vals)]
  have hValsLen : vals.length = xs.length := List.length_map ..
  have hValsIdx : vals[idx]? = some (.u64 bestVal.toNat) := by
    simp [vals, hIdxAt, wordToCanonVal]
  have hCapN : decide (xs.length > CANON_MAX_LIST_LEN) = false :=
    decide_eq_false (by unfold CANON_MAX_LIST_LEN; omega)
  have hCapI : decide (idx > CANON_MAX_LIST_LEN) = false :=
    decide_eq_false (by unfold CANON_MAX_LIST_LEN; omega)
  have hQ1 : WrelaCore.Core.Canonical.evalExpr 254 [] env []
      (.quant .forallQ "j" (.u64Lit 0) (.call "len" [.var "xs"])
        (.binOp .le (.index (.var "xs") (.var "result")) (.index (.var "xs") (.var "j")))) =
      some (.bool true) := by
    have hLenE : WrelaCore.Core.Canonical.evalExpr 253 [] env [] (.call "len" [.var "xs"]) = some (.u64 xs.length) := by
      rw [← hValsLen]; exact eval_len_xs 251 env vals rfl
    have hLoE : WrelaCore.Core.Canonical.evalExpr 253 [] env [] (.u64Lit 0) = some (.u64 0) := rfl
    unfold WrelaCore.Core.Canonical.evalExpr
    dsimp only
    rw [hLoE, hLenE]
    simp only [Nat.sub_zero, hCapN, Bool.false_eq_true, ↓reduceIte, Nat.not_lt_zero, decide_false, Bool.false_or]
    rw [show (List.range xs.length).map (fun d => 0 + d) = List.range xs.length from by simp [Nat.zero_add]]
    suffices hF : ∀ ks : List Nat, (∀ k ∈ ks, k < xs.length) →
        ks.foldlM (fun acc k =>
          if !acc then some false
          else match WrelaCore.Core.Canonical.evalExpr 253 [] (envBind env "j" (.u64 k)) []
              (.binOp .le (.index (.var "xs") (.var "result")) (.index (.var "xs") (.var "j"))) with
            | some (.bool b) => some b
            | _ => none) true = some true by
      exact congrArg (Option.map CanonVal.bool) (hF (List.range xs.length) (fun k hk => List.mem_range.mp hk))
    intro ks hks
    induction ks with
    | nil => rfl
    | cons k rest ih =>
      have hk : k < xs.length := hks k (List.Mem.head _)
      have hGetK : xs[k]? = some xs[k]! := by rw [List.getElem?_eq_getElem hk, getElem!_pos xs k hk]
      have hVK : vals[k]? = some (.u64 xs[k]!.toNat) := by
        simp only [vals, List.getElem?_map, hGetK, Option.map_some, wordToCanonVal]
      have hLe : bestVal.toNat ≤ xs[k]!.toNat := hAllLe k hk xs[k]! hGetK
      have hIdx1 : WrelaCore.Core.Canonical.evalExpr 252 [] (envBind env "j" (.u64 k)) []
          (.index (.var "xs") (.var "result")) = some (.u64 bestVal.toNat) :=
        eval_index_step 251 [] _ [] (.var "xs") (.var "result") vals idx (.u64 bestVal.toNat) rfl rfl hValsIdx
      have hIdx2 : WrelaCore.Core.Canonical.evalExpr 252 [] (envBind env "j" (.u64 k)) []
          (.index (.var "xs") (.var "j")) = some (.u64 xs[k]!.toNat) :=
        eval_index_step 251 [] _ [] (.var "xs") (.var "j") vals k (.u64 xs[k]!.toNat) rfl rfl hVK
      have hStep : WrelaCore.Core.Canonical.evalExpr 253 [] (envBind env "j" (.u64 k)) []
          (.binOp .le (.index (.var "xs") (.var "result")) (.index (.var "xs") (.var "j"))) =
          some (.bool true) := by
        rw [eval_binOp_step 252 [] _ [] .le _ _ _ _ hIdx1 hIdx2]
        simp only [evalBinOp, decide_eq_true hLe]
      simp only [List.foldlM_cons, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hStep,
        Option.bind_eq_bind, Option.bind_some]
      exact ih (fun x hx => hks x (List.Mem.tail _ hx))
  have hQ2 : WrelaCore.Core.Canonical.evalExpr 254 [] env []
      (.quant .forallQ "j" (.u64Lit 0) (.var "result")
        (.binOp .lt (.index (.var "xs") (.var "result")) (.index (.var "xs") (.var "j")))) =
      some (.bool true) := by
    have hLoE : WrelaCore.Core.Canonical.evalExpr 253 [] env [] (.u64Lit 0) = some (.u64 0) := rfl
    have hHiE : WrelaCore.Core.Canonical.evalExpr 253 [] env [] (.var "result") = some (.u64 idx) := rfl
    unfold WrelaCore.Core.Canonical.evalExpr
    dsimp only
    rw [hLoE, hHiE]
    simp only [Nat.sub_zero, hCapI, Bool.false_eq_true, ↓reduceIte, Nat.not_lt_zero, decide_false, Bool.false_or]
    rw [show (List.range idx).map (fun d => 0 + d) = List.range idx from by simp [Nat.zero_add]]
    suffices hF : ∀ ks : List Nat, (∀ k ∈ ks, k < idx) →
        ks.foldlM (fun acc k =>
          if !acc then some false
          else match WrelaCore.Core.Canonical.evalExpr 253 [] (envBind env "j" (.u64 k)) []
              (.binOp .lt (.index (.var "xs") (.var "result")) (.index (.var "xs") (.var "j"))) with
            | some (.bool b) => some b
            | _ => none) true = some true by
      exact congrArg (Option.map CanonVal.bool) (hF (List.range idx) (fun k hk => List.mem_range.mp hk))
    intro ks hks
    induction ks with
    | nil => rfl
    | cons k rest ih =>
      have hk : k < idx := hks k (List.Mem.head _)
      have hkLen : k < xs.length := by omega
      have hGetK : xs[k]? = some xs[k]! := by rw [List.getElem?_eq_getElem hkLen, getElem!_pos xs k hkLen]
      have hVK : vals[k]? = some (.u64 xs[k]!.toNat) := by
        simp only [vals, List.getElem?_map, hGetK, Option.map_some, wordToCanonVal]
      have hLt : bestVal.toNat < xs[k]!.toNat := hPrevLt k hk xs[k]! hGetK
      have hIdx1 : WrelaCore.Core.Canonical.evalExpr 252 [] (envBind env "j" (.u64 k)) []
          (.index (.var "xs") (.var "result")) = some (.u64 bestVal.toNat) :=
        eval_index_step 251 [] _ [] (.var "xs") (.var "result") vals idx (.u64 bestVal.toNat) rfl rfl hValsIdx
      have hIdx2 : WrelaCore.Core.Canonical.evalExpr 252 [] (envBind env "j" (.u64 k)) []
          (.index (.var "xs") (.var "j")) = some (.u64 xs[k]!.toNat) :=
        eval_index_step 251 [] _ [] (.var "xs") (.var "j") vals k (.u64 xs[k]!.toNat) rfl rfl hVK
      have hStep : WrelaCore.Core.Canonical.evalExpr 253 [] (envBind env "j" (.u64 k)) []
          (.binOp .lt (.index (.var "xs") (.var "result")) (.index (.var "xs") (.var "j"))) =
          some (.bool true) := by
        rw [eval_binOp_step 252 [] _ [] .lt _ _ _ _ hIdx1 hIdx2]
        simp only [evalBinOp, decide_eq_true hLt]
      simp only [List.foldlM_cons, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hStep,
        Option.bind_eq_bind, Option.bind_some]
      exact ih (fun x hx => hks x (List.Mem.tail _ hx))
  have hAnd2 : WrelaCore.Core.Canonical.evalExpr 255 [] env []
      (.binOp .and
        (.quant .forallQ "j" (.u64Lit 0) (.call "len" [.var "xs"])
          (.binOp .le (.index (.var "xs") (.var "result")) (.index (.var "xs") (.var "j"))))
        (.quant .forallQ "j" (.u64Lit 0) (.var "result")
          (.binOp .lt (.index (.var "xs") (.var "result")) (.index (.var "xs") (.var "j"))))) =
      some (.bool true) := by
    rw [eval_binOp_step 254 [] env [] .and _ _ _ _ hQ1 hQ2]; rfl
  have hLtLen : WrelaCore.Core.Canonical.evalExpr 255 [] env []
      (.binOp .lt (.var "result") (.call "len" [.var "xs"])) = some (.bool true) := by
    have hLenE : WrelaCore.Core.Canonical.evalExpr 254 [] env [] (.call "len" [.var "xs"]) = some (.u64 xs.length) := by
      rw [← hValsLen]; exact eval_len_xs 252 env vals rfl
    rw [eval_binOp_step 254 [] env [] .lt (.var "result") _ (.u64 idx) (.u64 xs.length) rfl hLenE]
    simp [evalBinOp, hIdxLt]
  unfold evalProp
  rw [show CANON_EVAL_FUEL = 256 from rfl, eval_binOp_step 255 [] env [] .and _ _ _ _ hLtLen hAnd2]
  rfl

theorem candidate_total_correct_aux :
    WrelaCore.Core.Canonical.TotalCorrectRv64 WrelaCore.Constitution.standardFrame
      canonicalBehavior candidateWords candidateCostBound := by
  refine ⟨⟨by decide, by decide, by decide, by decide⟩, by decide, by decide, ?_, ?_⟩
  · intro p hp
    simp only [List.mem_singleton] at hp
    subst hp; rfl
  · intro inp argVals entropyTape seedOpstTape hArgs _ _
    rcases inp with ⟨arrs, scs⟩
    cases arrs with
    | nil => simp [pureInputToArgs] at hArgs
    | cons xs restArr =>
      cases restArr with
      | cons _ _ => simp [pureInputToArgs] at hArgs
      | nil =>
        cases scs with
        | cons _ _ => simp [pureInputToArgs] at hArgs
        | nil =>
          simp only [pureInputToArgs] at hArgs
          by_cases hRange : 1 ≤ xs.length ∧ xs.length ≤ 1024
          · have hCond : (decide (1 ≤ xs.length) && decide (xs.length ≤ 1024)) = true := by
              simp [hRange.1, hRange.2]
            simp only [hCond, ↓reduceIte, Option.map_some, Option.some.injEq] at hArgs
            subst hArgs
            let s0 := initPureStateAtFrame standardFrame candidateWords { arrays := [xs], scalars := [] } entropyTape seedOpstTape
            have hCode0 : s0.code = loadWords CODE_BASE candidateWords := rfl
            have hPc0 : s0.pc = CODE_BASE := rfl
            have hX10 : s0.getReg .x10 = IN_BASE := rfl
            have hX11 : s0.getReg .x11 = BitVec.ofNat 64 xs.length := rfl
            have hX1 : s0.getReg .x1 = HALT_ADDR := rfl
            have hCost0 : s0.cost = CostVec.zero := rfl
            have hMem0Eq : s0.mem = initMemWords IN_BASE xs := by
              simp [s0, initPureStateAtFrame, standardFrame]
            have hMem0 : ∀ j, j < xs.length → readDword s0.mem (IN_BASE + BitVec.ofNat 64 (8 * j)) = xs[j]! := by
              intro j hj
              rw [hMem0Eq, getElem!_pos xs j hj]
              have hBase : IN_BASE.toNat = 0x40000000 := rfl
              have hLenB := hRange.2
              exact readDword_initMemWords IN_BASE xs j hj (by omega)
            have h0Lt : 0 < xs.length := by omega
            have hGet0 : xs[0]? = some xs[0]! := by rw [List.getElem?_eq_getElem h0Lt, getElem!_pos xs 0 h0Lt]
            have hBest0 : IsBestPrefix xs 1 0 xs[0]! := by
              refine ⟨by omega, hGet0, ?_, fun j hj => by omega⟩
              intro j hj w hw
              have hj0 : j = 0 := by omega
              subst hj0; rw [hGet0] at hw; injection hw with hw; subst hw; omega
            obtain ⟨s1, hs1, hp1, hc1, hm1, hco1, hr1⟩ := mk_step_reg (by
              have hf : s0.code s0.pc = some (encode (.LD .x5 .x10 0#12)) := by
                rw [hCode0, hPc0]; exact fetch_at 0 (.LD .x5 .x10 0#12) rfl (by decide)
              have hV0 : isValidAlignedAddr IN_BASE 8 = true := by decide
              have hM0 : readDword s0.mem IN_BASE = xs[0]! := by simpa [inBase_zero] using hMem0 0 h0Lt
              have hst := step_LD s0 .x5 .x10 0#12 hf (by rw [hX10, add_zero_imm]; exact hV0)
              rw [hPc0, hX10, add_zero_imm, hM0] at hst
              simpa [show CODE_BASE + 4#64 = CODE_BASE + 4#64 from rfl] using hst) (by decide)
            rw [hCode0] at hc1
            obtain ⟨s2, hs2, hp2, hc2, hm2, hco2, hr2⟩ := mk_step_reg (by
              have hf : s1.code s1.pc = some (encode (.ADDI .x6 .x0 0#12)) := by
                rw [hc1, hp1]; exact fetch_at 1 (.ADDI .x6 .x0 0#12) rfl (by decide)
              have hst := step_ADDI s1 .x6 .x0 0#12 hf
              rw [hp1] at hst
              simpa [show (CODE_BASE + 4#64) + 4#64 = CODE_BASE + 8#64 by decide,
                     show s1.getReg .x0 + BitVec.signExtend 64 0#12 = BitVec.ofNat 64 0 by simp] using hst) (by decide)
            rw [hc1] at hc2; rw [hco1] at hco2
            obtain ⟨s3, hs3, hp3, hc3, hm3, hco3, hr3⟩ := mk_step_reg (by
              have hf : s2.code s2.pc = some (encode (.ADDI .x7 .x0 1#12)) := by
                rw [hc2, hp2]; exact fetch_at 2 (.ADDI .x7 .x0 1#12) rfl (by decide)
              have hst := step_ADDI s2 .x7 .x0 1#12 hf
              rw [hp2] at hst
              simpa [show (CODE_BASE + 8#64) + 4#64 = CODE_BASE + 12#64 by decide,
                     show s2.getReg .x0 + BitVec.signExtend 64 1#12 = BitVec.ofNat 64 1 by simp] using hst) (by decide)
            rw [hc2] at hc3; rw [hco2] at hco3
            obtain ⟨s4, hs4, hp4, hc4, hm4, hco4, hr4⟩ := mk_step_reg (by
              have hf : s3.code s3.pc = some (encode (.ADDI .x28 .x10 8#12)) := by
                rw [hc3, hp3]; exact fetch_at 3 (.ADDI .x28 .x10 8#12) rfl (by decide)
              have hst := step_ADDI s3 .x28 .x10 8#12 hf
              have hr10 : s3.getReg .x10 = IN_BASE := by simp [hr3, hr2, hr1, hX10]
              rw [hp3, hr10] at hst
              simpa [show (CODE_BASE + 12#64) + 4#64 = CODE_BASE + 16#64 by decide,
                     show IN_BASE + BitVec.signExtend 64 8#12 = IN_BASE + BitVec.ofNat 64 (8 * 1) by decide] using hst) (by decide)
            rw [hc3] at hc4; rw [hco3] at hco4
            have hPre : ∃ stepsP sP fIdx fVal,
                stepN stepsP s4 = some sP ∧
                sP.pc = CODE_BASE + 48#64 ∧
                sP.code = loadWords CODE_BASE candidateWords ∧
                sP.getReg .x1 = HALT_ADDR ∧
                sP.getReg .x6 = BitVec.ofNat 64 fIdx ∧
                sP.cost.alu ≤ 4 * xs.length + 3 ∧
                sP.cost.mem ≤ xs.length + 1 ∧
                sP.cost.branch ≤ 2 * xs.length + 1 ∧
                sP.cost.mulDiv = 0 ∧
                IsBestPrefix xs xs.length fIdx fVal := by
              by_cases hEq1 : xs.length = 1
              · have hUltF : BitVec.ult (BitVec.ofNat 64 1) (BitVec.ofNat 64 xs.length) = false := by
                  simp [hEq1, BitVec.ult]
                obtain ⟨s5, hs5, hp5, hc5, _, hco5, hr5⟩ := mk_step_pc (by
                  have hf : s4.code s4.pc = some (encode (.BGEU .x7 .x11 32#13)) := by
                    rw [hc4, hp4]; exact fetch_at 4 (.BGEU .x7 .x11 32#13) rfl (by decide)
                  have hst := step_BGEU s4 .x7 .x11 32#13 hf rfl (by rw [hp4]; intro _; decide)
                  have hr7 : s4.getReg .x7 = BitVec.ofNat 64 1 := by simp [hr4, hr3]
                  have hr11 : s4.getReg .x11 = BitVec.ofNat 64 xs.length := by simp [hr4, hr3, hr2, hr1, hX11]
                  rw [hp4, hr7, hr11, hUltF] at hst
                  simpa [show (CODE_BASE + 16#64) + BitVec.signExtend 64 32#13 = CODE_BASE + 48#64 by decide] using hst)
                rw [hco4, hCost0] at hco5
                refine ⟨1, s5, 0, xs[0]!, by rw [stepN_one]; exact hs5, hp5,
                  by rw [hc5, hc4], by rw [hr5, hr4, hr3, hr2, hr1]; simp [hX1],
                  by rw [hr5, hr4, hr3, hr2]; simp,
                  by rw [hco5]; change 3 ≤ 4 * xs.length + 3; omega,
                  by rw [hco5]; change 1 ≤ xs.length + 1; omega,
                  by rw [hco5]; change 1 ≤ 2 * xs.length + 1; omega,
                  by rw [hco5]; rfl, hEq1 ▸ hBest0⟩
              · have hUltT : BitVec.ult (BitVec.ofNat 64 1) (BitVec.ofNat 64 xs.length) = true := by
                  rw [BitVec.ult]; simp only [BitVec.toNat_ofNat, decide_eq_true_eq]
                  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
                obtain ⟨s5, hs5, hp5, hc5, hm5, hco5, hr5⟩ := mk_step_pc (by
                  have hf : s4.code s4.pc = some (encode (.BGEU .x7 .x11 32#13)) := by
                    rw [hc4, hp4]; exact fetch_at 4 (.BGEU .x7 .x11 32#13) rfl (by decide)
                  have hst := step_BGEU s4 .x7 .x11 32#13 hf rfl (by rw [hp4]; intro _; decide)
                  have hr7 : s4.getReg .x7 = BitVec.ofNat 64 1 := by simp [hr4, hr3]
                  have hr11 : s4.getReg .x11 = BitVec.ofNat 64 xs.length := by simp [hr4, hr3, hr2, hr1, hX11]
                  rw [hp4, hr7, hr11, hUltT] at hst
                  simpa [show (CODE_BASE + 16#64) + 4#64 = CODE_BASE + 20#64 by decide] using hst)
                rw [hc4] at hc5; rw [hco4, hCost0] at hco5
                obtain ⟨stepsL, sL, fIdx, fVal, hsL, hpL, hcL, hx1L, hx6L, hAluL, hMemL, hBrL, hMdL, hBestL⟩ :=
                  loop_run xs hRange.2 (xs.length - 1) 1 0 xs[0]! s5 (by omega) (by omega) hp5 hc5
                    (by rw [hm5, hm4, hm3, hm2, hm1]; exact hMem0)
                    (by rw [hr5, hr4, hr3, hr2, hr1]; simp [hX1])
                    (by rw [hr5, hr4, hr3, hr2, hr1]; simp)
                    (by rw [hr5, hr4, hr3, hr2]; simp)
                    (by rw [hr5, hr4, hr3]; simp)
                    (by rw [hr5, hr4, hr3, hr2, hr1]; simp [hX11])
                    (by rw [hr5, hr4]; simp)
                    hBest0
                refine ⟨1 + stepsL, sL, fIdx, fVal,
                  stepN_trans (by rw [stepN_one]; exact hs5) hsL,
                  hpL, by rw [hcL, hc5], hx1L, hx6L,
                  by rw [hco5] at hAluL; change sL.cost.alu ≤ 3 + 4 * (xs.length - 1) at hAluL; omega,
                  by rw [hco5] at hMemL; change sL.cost.mem ≤ 1 + (xs.length - 1) at hMemL; omega,
                  by rw [hco5] at hBrL; change sL.cost.branch ≤ 1 + 2 * (xs.length - 1) at hBrL; omega,
                  by rw [hco5] at hMdL; exact hMdL, hBestL⟩
            rcases hPre with ⟨stepsP, sP, fIdx, fVal, hsP, hpP, hcP, hx1P, hx6P, hAluP, hMemP, hBrP, hMdP, hBestF⟩
            obtain ⟨sF, hsF, hpF, hx10F, hx11F, hcoF⟩ :=
              epilogue_run sP (BitVec.ofNat 64 fIdx) hpP hcP hx6P hx1P
            have h4pro : stepN 4 s0 = some s4 := by
              rw [stepN_cons 3 s0 s1 hs1, stepN_cons 2 s1 s2 hs2, stepN_cons 1 s2 s3 hs3, stepN_cons 0 s3 s4 hs4]; rfl
            refine ⟨4 + stepsP + 3, sF, stepN_trans (stepN_trans h4pro hsP) hsF, hpF, ?_, ?_⟩
            · have hsz : pureInputSize [xs] = xs.length := rfl
              rw [hsz, hcoF]
              refine ⟨?_, ?_, ?_, ?_⟩
              · rw [cost_add_alu]; simp [CostBound.eval, candidateCostBound, AxisBound.eval, ceilDiv]; omega
              · rw [cost_add_mem]; simp [CostBound.eval, candidateCostBound, AxisBound.eval, ceilDiv]; omega
              · rw [cost_add_branch]; simp [CostBound.eval, candidateCostBound, AxisBound.eval, ceilDiv]; omega
              · rw [cost_add_mulDiv, hMdP]; simp [CostBound.eval, candidateCostBound, AxisBound.eval, ceilDiv]
            · have hIdxMod : (BitVec.ofNat 64 fIdx).toNat = fIdx := by
                have := hBestF.1; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              refine ⟨rfl, rfl, rfl, [("xs", .seq (xs.map wordToCanonVal))], rfl, ?_⟩
              simp only [hx11F, beq_self_eq_true, ↓reduceIte, hx10F, wordToCanonVal, hIdxMod]
              exact ⟨rfl, eval_argmin_ensure xs fIdx fVal hRange.2 hBestF⟩
          · have hCond : (decide (1 ≤ xs.length) && decide (xs.length ≤ 1024)) = false := by
              by_cases h1 : 1 ≤ xs.length
              · have h2 : ¬ xs.length ≤ 1024 := fun h => hRange ⟨h1, h⟩
                simp [h1, h2]
              · simp [h1]
            rw [hCond] at hArgs
            simp at hArgs

theorem candidate_budget_ok_aux :
    WrelaCore.Core.Canonical.WithinBudgetRv64 canonicalBehavior canonicalDeploy
      candidateWords candidateCostBound 1 1024 := by
  refine ⟨rfl, by decide, rfl, by decide, ⟨by decide, by decide, by decide, by decide⟩,
          by decide, by decide, by decide, by decide, by decide, trivial, ?_, ?_⟩
  · intro n _ _
    simp [CostBound.totalSteps, CostBound.eval, CostVec.total, AxisBound.eval,
          CanonStepBudget.toAxisBound, ceilDiv, canonicalDeploy, candidateCostBound]
    omega
  · intro kv hkv
    cases hkv

theorem spec_non_vacuous_aux :
    WrelaCore.Core.Canonical.NonVacuous canonicalBehavior := by
  refine ⟨⟨[], rfl⟩,
          ⟨[], ("search_argmin", [.seq [.u64 42]]), [], .u64 0, [],
            ⟨[], rfl, ReachableFrom.refl []⟩,
            ⟨rfl, [("xs", .seq [.u64 42])], rfl, rfl⟩,
            ⟨rfl, [("xs", .seq [.u64 42])], rfl, rfl⟩,
            ⟨rfl, rfl, rfl, [("xs", .seq [.u64 42])], rfl, rfl,
              eval_argmin_ensure [42#64] 0 42#64 (by decide)
                ⟨by decide, rfl,
                  fun j hj w hw => by have h0 : j = 0 := by simp at hj; omega
                                      subst h0; simp at hw; subst hw; exact Nat.le_refl _,
                  fun j hj => by omega⟩⟩⟩,
          ?_⟩
  rintro ⟨_, _, _, hdom, hna⟩
  rcases hdom with ⟨hnm, pEnv, hp, _⟩
  exact False.elim (hna ⟨hnm, pEnv, hp, rfl⟩)

end SearchArgminProof

theorem candidate_total_correct :
  WrelaCore.Core.Canonical.TotalCorrectRv64 WrelaCore.Constitution.standardFrame canonicalBehavior candidateWords candidateCostBound :=
  candidate_total_correct_aux

theorem candidate_budget_ok :
  WrelaCore.Core.Canonical.WithinBudgetRv64 canonicalBehavior canonicalDeploy candidateWords candidateCostBound 1 1024 :=
  candidate_budget_ok_aux

theorem spec_non_vacuous :
  WrelaCore.Core.Canonical.NonVacuous canonicalBehavior :=
  spec_non_vacuous_aux
