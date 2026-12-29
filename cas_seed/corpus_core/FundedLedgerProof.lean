/-
  Zero-sorry 6-kernel RV64IM proof for `specs/machines/funded_ledger.wrela`.
  Proves TotalCorrectRv64, WithinBudgetRv64, NonVacuous, exact total-supply
  conservation (`bal0 + bal1 + bal2 + bal3 == 4000`), and closed-frame preservation
  across all 4 accounts with flat StepReg/StepPC/StepMem combinators.

  Zero `sorry`, zero custom axioms, zero `native_decide`/`bv_decide`, zero floats.
-/
import WrelaCore.Core.Canonical

open WrelaCore.Isa.Rv64
open WrelaCore.Semantics
open WrelaCore.Constitution
open WrelaCore.Core.RelationalContract
open WrelaCore.Core.Canonical

def canonicalBehavior : WrelaCore.Core.Canonical.CanonBehavior :=
  WrelaCore.Core.Canonical.CanonBehavior.transition { name := "funded_ledger", states := [{ durability := WrelaCore.Core.Canonical.CanonDurability.durable, name := "bal0", ty := WrelaCore.Core.Canonical.CanonType.u64, initExpr := (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1000) }, { durability := WrelaCore.Core.Canonical.CanonDurability.durable, name := "bal1", ty := WrelaCore.Core.Canonical.CanonType.u64, initExpr := (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1000) }, { durability := WrelaCore.Core.Canonical.CanonDurability.durable, name := "bal2", ty := WrelaCore.Core.Canonical.CanonType.u64, initExpr := (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1000) }, { durability := WrelaCore.Core.Canonical.CanonDurability.durable, name := "bal3", ty := WrelaCore.Core.Canonical.CanonType.u64, initExpr := (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1000) }], handlers := [{ name := "transfer", params := [{ name := "src", ty := WrelaCore.Core.Canonical.CanonType.u64 }, { name := "dst", ty := WrelaCore.Core.Canonical.CanonType.u64 }, { name := "amt", ty := WrelaCore.Core.Canonical.CanonType.u64 }], okTy := WrelaCore.Core.Canonical.CanonType.u64, errTy := WrelaCore.Core.Canonical.CanonType.u64, dom := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.lt (WrelaCore.Core.Canonical.CanonExpr.var "src") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 4)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.lt (WrelaCore.Core.Canonical.CanonExpr.var "dst") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 4)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "amt") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 4000)))), accept := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.ne (WrelaCore.Core.Canonical.CanonExpr.var "src") (WrelaCore.Core.Canonical.CanonExpr.var "dst")) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.ge (WrelaCore.Core.Canonical.CanonExpr.var "amt") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)) (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "src") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "amt") (WrelaCore.Core.Canonical.CanonExpr.var "bal0")) (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "src") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "amt") (WrelaCore.Core.Canonical.CanonExpr.var "bal1")) (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "src") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 2)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "amt") (WrelaCore.Core.Canonical.CanonExpr.var "bal2")) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "amt") (WrelaCore.Core.Canonical.CanonExpr.var "bal3"))))))), changes := ["bal0", "bal1", "bal2", "bal3"], emits := [{ name := "transferred", args := [(WrelaCore.Core.Canonical.CanonExpr.var "src"), (WrelaCore.Core.Canonical.CanonExpr.var "dst"), (WrelaCore.Core.Canonical.CanonExpr.var "amt")] }], ensure := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "result") (WrelaCore.Core.Canonical.CanonExpr.var "amt")) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "bal0") (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.sub (WrelaCore.Core.Canonical.CanonExpr.old "bal0") (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "src") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.var "amt") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0))) (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "dst") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.var "amt") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "bal1") (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.sub (WrelaCore.Core.Canonical.CanonExpr.old "bal1") (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "src") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)) (WrelaCore.Core.Canonical.CanonExpr.var "amt") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0))) (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "dst") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)) (WrelaCore.Core.Canonical.CanonExpr.var "amt") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "bal2") (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.sub (WrelaCore.Core.Canonical.CanonExpr.old "bal2") (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "src") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 2)) (WrelaCore.Core.Canonical.CanonExpr.var "amt") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0))) (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "dst") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 2)) (WrelaCore.Core.Canonical.CanonExpr.var "amt") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "bal3") (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.sub (WrelaCore.Core.Canonical.CanonExpr.old "bal3") (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "src") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 3)) (WrelaCore.Core.Canonical.CanonExpr.var "amt") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0))) (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "dst") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 3)) (WrelaCore.Core.Canonical.CanonExpr.var "amt") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)))))))) }, { name := "balance", params := [{ name := "acct", ty := WrelaCore.Core.Canonical.CanonType.u64 }], okTy := WrelaCore.Core.Canonical.CanonType.u64, errTy := WrelaCore.Core.Canonical.CanonType.u64, dom := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.lt (WrelaCore.Core.Canonical.CanonExpr.var "acct") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 4)), accept := (WrelaCore.Core.Canonical.CanonExpr.boolLit true), changes := [], emits := [], ensure := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "result") (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "acct") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.old "bal0") (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "acct") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)) (WrelaCore.Core.Canonical.CanonExpr.old "bal1") (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "acct") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 2)) (WrelaCore.Core.Canonical.CanonExpr.old "bal2") (WrelaCore.Core.Canonical.CanonExpr.old "bal3"))))) }], invariants := [(WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.var "bal0") (WrelaCore.Core.Canonical.CanonExpr.var "bal1")) (WrelaCore.Core.Canonical.CanonExpr.var "bal2")) (WrelaCore.Core.Canonical.CanonExpr.var "bal3")) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 4000))], conserves := [(WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.var "bal0") (WrelaCore.Core.Canonical.CanonExpr.var "bal1")) (WrelaCore.Core.Canonical.CanonExpr.var "bal2")) (WrelaCore.Core.Canonical.CanonExpr.var "bal3"))], releases := [] }

def canonicalDeploy : WrelaCore.Core.Canonical.CanonDeploy :=
  { checkerVersion := 1, target := "rv64im", stepBudget := { linNum := 8, linDen := 1, logMul := 0, quadMul := 0, constVal := 64 }, maxEffects := 1, maxMemBytes := 4096, memoryMode := WrelaCore.Core.Canonical.CanonMemoryMode.privateMem, extraConstraints := [] }

def candidateWords : List (BitVec 32) :=
  [0x00053283#32, 0x00853303#32, 0x01053383#32, 0x01853e03#32, 0x00583023#32, 0x00683423#32, 0x00783823#32, 0x01c83c23#32, 0x04061c63#32, 0x06e68663#32, 0x06078463#32, 0x00369e93#32, 0x01d80eb3#32, 0x000ebf03#32, 0x04ff6c63#32, 0x40ff0f33#32, 0x01eeb023#32, 0x00371f93#32, 0x01f80fb3#32, 0x000fbf03#32, 0x00ff0f33#32, 0x01efb023#32, 0x0008b023#32, 0x00d8b423#32, 0x00e8b823#32, 0x00f8bc23#32, 0x00000513#32, 0x00078593#32, 0x00100613#32, 0x00008067#32, 0x00369e93#32, 0x01d50eb3#32, 0x000eb583#32, 0x00000513#32, 0x00000613#32, 0x00008067#32, 0x00100513#32, 0x00100593#32, 0x00000613#32, 0x00008067#32]

def candidateCostBound : WrelaCore.Constitution.CostBound :=
  { alu := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 10 }, mem := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 16 }, branch := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 6 }, mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } }

theorem candidate_words_exact :
  candidateWords = [0x00053283#32, 0x00853303#32, 0x01053383#32, 0x01853e03#32, 0x00583023#32, 0x00683423#32, 0x00783823#32, 0x01c83c23#32, 0x04061c63#32, 0x06e68663#32, 0x06078463#32, 0x00369e93#32, 0x01d80eb3#32, 0x000ebf03#32, 0x04ff6c63#32, 0x40ff0f33#32, 0x01eeb023#32, 0x00371f93#32, 0x01f80fb3#32, 0x000fbf03#32, 0x00ff0f33#32, 0x01efb023#32, 0x0008b023#32, 0x00d8b423#32, 0x00e8b823#32, 0x00f8bc23#32, 0x00000513#32, 0x00078593#32, 0x00100613#32, 0x00008067#32, 0x00369e93#32, 0x01d50eb3#32, 0x000eb583#32, 0x00000513#32, 0x00000613#32, 0x00008067#32, 0x00100513#32, 0x00100593#32, 0x00000613#32, 0x00008067#32] :=
  rfl

theorem candidate_cost_exact :
  candidateCostBound = { alu := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 10 }, mem := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 16 }, branch := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 6 }, mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } } :=
  rfl

section FundedLedgerProof

private inductive StepReg (s : MachineState) (rd : Reg) (v pc' : Word) (c : CostVec) : Prop where
  | mk (s' : MachineState) (hstep : step s = some s') (hpc : s'.pc = pc')
       (hcode : s'.code = s.code) (hmem : s'.mem = s.mem) (hcost : s'.cost = s.cost + c)
       (hreg : ∀ r, s'.getReg r = if r = rd then v else s.getReg r)

private inductive StepPC (s : MachineState) (pc' : Word) (c : CostVec) : Prop where
  | mk (s' : MachineState) (hstep : step s = some s') (hpc : s'.pc = pc')
       (hcode : s'.code = s.code) (hmem : s'.mem = s.mem) (hcost : s'.cost = s.cost + c)
       (hreg : ∀ r, s'.getReg r = s.getReg r)

private inductive StepMem (s : MachineState) (m' : Word → BitVec 8) (pc' : Word) (c : CostVec) : Prop where
  | mk (s' : MachineState) (hstep : step s = some s') (hpc : s'.pc = pc')
       (hcode : s'.code = s.code) (hmem : s'.mem = m') (hcost : s'.cost = s.cost + c)
       (hreg : ∀ r, s'.getReg r = s.getReg r)

private theorem mk_step_reg {s : MachineState} {rd : Reg} {v pc' : Word} {c : CostVec}
    (hstep : step s = some (((s.setReg rd v).setPC pc').addCost c)) (hrd : rd ≠ .x0) :
    StepReg s rd v pc' c :=
  ⟨_, hstep, rfl, by simp, by simp, by simp, fun r => by by_cases h : r = rd <;> simp [h, hrd]⟩

private theorem mk_step_pc {s : MachineState} {pc' : Word} {c : CostVec}
    (hstep : step s = some ((s.setPC pc').addCost c)) : StepPC s pc' c :=
  ⟨_, hstep, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem mk_step_mem {s : MachineState} {m' : Word → BitVec 8} {pc' : Word} {c : CostVec}
    (hstep : step s = some (((s.setMem m').setPC pc').addCost c)) : StepMem s m' pc' c :=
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

private theorem shl3_small (k : Word) (hk : k.toNat < 4) :
    k <<< (3#6).toNat = BitVec.ofNat 64 (8 * k.toNat) := by
  have hkEq : BitVec.ofNat 64 k.toNat = k :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt k.isLt])
  rcases (show k.toNat = 0 ∨ k.toNat = 1 ∨ k.toNat = 2 ∨ k.toNat = 3 by omega) with h | h | h | h
  · rw [← hkEq, h]; rfl
  · rw [← hkEq, h]; rfl
  · rw [← hkEq, h]; rfl
  · rw [← hkEq, h]; rfl

private theorem valid_out_slot (k : Nat) (hk : k < 4) :
    isValidAlignedAddr (OUT_BASE + BitVec.ofNat 64 (8 * k)) 8 = true := by
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;> decide

private theorem valid_in_slot (k : Nat) (hk : k < 4) :
    isValidAlignedAddr (IN_BASE + BitVec.ofNat 64 (8 * k)) 8 = true := by
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;> decide

private theorem writeDword_byte_ne (m : Word → BitVec 8) (base addr v : Word)
    (h : ∀ r : Nat, r < 8 → addr ≠ base + BitVec.ofNat 64 r) :
    writeDword m base v addr = m addr := by
  have h0 : addr ≠ base := by simpa using h 0 (by decide)
  have h1 : addr ≠ base + 1#64 := h 1 (by decide)
  have h2 : addr ≠ base + 2#64 := h 2 (by decide)
  have h3 : addr ≠ base + 3#64 := h 3 (by decide)
  have h4 : addr ≠ base + 4#64 := h 4 (by decide)
  have h5 : addr ≠ base + 5#64 := h 5 (by decide)
  have h6 : addr ≠ base + 6#64 := h 6 (by decide)
  have h7 : addr ≠ base + 7#64 := h 7 (by decide)
  unfold writeDword writeByte
  simp [h0, h1, h2, h3, h4, h5, h6, h7]

private theorem readDword_disjoint_bytes (m : Word → BitVec 8) (a b v : Word)
    (h : ∀ k < 8, ∀ r < 8, a + BitVec.ofNat 64 k ≠ b + BitVec.ofNat 64 r) :
    readDword (writeDword m b v) a = readDword m a := by
  unfold readDword
  have hb : ∀ k < 8, writeDword m b v (a + BitVec.ofNat 64 k) = m (a + BitVec.ofNat 64 k) :=
    fun k hk => writeDword_byte_ne m b _ v (fun r hr => h k hk r hr)
  have h0 : writeDword m b v a = m a := by simpa using hb 0 (by decide)
  rw [h0, hb 1 (by decide), hb 2 (by decide), hb 3 (by decide),
      hb 4 (by decide), hb 5 (by decide), hb 6 (by decide), hb 7 (by decide)]

private theorem readDword_out_after_out (m : Word → BitVec 8) (i j : Nat) (v : Word)
    (hi : i < 4) (hj : j < 4) (hne : i ≠ j) :
    readDword (writeDword m (OUT_BASE + BitVec.ofNat 64 (8 * j)) v)
      (OUT_BASE + BitVec.ofNat 64 (8 * i)) =
    readDword m (OUT_BASE + BitVec.ofNat 64 (8 * i)) := by
  apply readDword_disjoint_bytes
  intro k hk r hr heq
  have hnat := congrArg BitVec.toNat heq
  have hb : OUT_BASE.toNat = 0x40004000 := rfl
  have hL : (OUT_BASE + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 k).toNat = OUT_BASE.toNat + 8 * i + k := by
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hR : (OUT_BASE + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 r).toNat = OUT_BASE.toNat + 8 * j + r := by
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem readDword_out_after_eff (m : Word → BitVec 8) (i j : Nat) (v : Word)
    (hi : i < 4) (hj : j < 4) :
    readDword (writeDword m (EFFECT_BASE + BitVec.ofNat 64 (8 * j)) v)
      (OUT_BASE + BitVec.ofNat 64 (8 * i)) =
    readDword m (OUT_BASE + BitVec.ofNat 64 (8 * i)) := by
  apply readDword_disjoint_bytes
  intro k hk r hr heq
  have hnat := congrArg BitVec.toNat heq
  have hbO : OUT_BASE.toNat = 0x40004000 := rfl
  have hbE : EFFECT_BASE.toNat = 0x40006000 := rfl
  have hL : (OUT_BASE + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 k).toNat = OUT_BASE.toNat + 8 * i + k := by
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hR : (EFFECT_BASE + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 r).toNat = EFFECT_BASE.toNat + 8 * j + r := by
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem readDword_in_after_out (m : Word → BitVec 8) (i j : Nat) (v : Word)
    (hi : i < 4) (hj : j < 4) :
    readDword (writeDword m (OUT_BASE + BitVec.ofNat 64 (8 * j)) v)
      (IN_BASE + BitVec.ofNat 64 (8 * i)) =
    readDword m (IN_BASE + BitVec.ofNat 64 (8 * i)) := by
  apply readDword_disjoint_bytes
  intro k hk r hr heq
  have hnat := congrArg BitVec.toNat heq
  have hbI : IN_BASE.toNat = 0x40000000 := rfl
  have hbO : OUT_BASE.toNat = 0x40004000 := rfl
  have hL : (IN_BASE + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 k).toNat = IN_BASE.toNat + 8 * i + k := by
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hR : (OUT_BASE + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 r).toNat = OUT_BASE.toNat + 8 * j + r := by
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem readDword_eff_after_eff (m : Word → BitVec 8) (i j : Nat) (v : Word)
    (hi : i < 4) (hj : j < 4) (hne : i ≠ j) :
    readDword (writeDword m (EFFECT_BASE + BitVec.ofNat 64 (8 * j)) v)
      (EFFECT_BASE + BitVec.ofNat 64 (8 * i)) =
    readDword m (EFFECT_BASE + BitVec.ofNat 64 (8 * i)) := by
  apply readDword_disjoint_bytes
  intro k hk r hr heq
  have hnat := congrArg BitVec.toNat heq
  have hbE : EFFECT_BASE.toNat = 0x40006000 := rfl
  have hL : (EFFECT_BASE + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 k).toNat = EFFECT_BASE.toNat + 8 * i + k := by
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hR : (EFFECT_BASE + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 r).toNat = EFFECT_BASE.toNat + 8 * j + r := by
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private def getBal (b0 b1 b2 b3 : Word) (k : Nat) : Word :=
  if k == 0 then b0 else if k == 1 then b1 else if k == 2 then b2 else b3

private abbrev transferHandler : CanonHandler :=
  { name := "transfer"
    params := [{ name := "src", ty := .u64 }, { name := "dst", ty := .u64 }, { name := "amt", ty := .u64 }]
    okTy := .u64, errTy := .u64
    dom := .binOp .and (.binOp .lt (.var "src") (.u64Lit 4))
      (.binOp .and (.binOp .lt (.var "dst") (.u64Lit 4)) (.binOp .le (.var "amt") (.u64Lit 4000)))
    accept := .binOp .and (.binOp .ne (.var "src") (.var "dst"))
      (.binOp .and (.binOp .ge (.var "amt") (.u64Lit 1))
        (.ifE (.binOp .eq (.var "src") (.u64Lit 0)) (.binOp .le (.var "amt") (.var "bal0"))
          (.ifE (.binOp .eq (.var "src") (.u64Lit 1)) (.binOp .le (.var "amt") (.var "bal1"))
            (.ifE (.binOp .eq (.var "src") (.u64Lit 2)) (.binOp .le (.var "amt") (.var "bal2"))
              (.binOp .le (.var "amt") (.var "bal3"))))))
    changes := ["bal0", "bal1", "bal2", "bal3"]
    emits := [{ name := "transferred", args := [.var "src", .var "dst", .var "amt"] }]
    ensure := .binOp .and (.binOp .eq (.var "result") (.var "amt"))
      (.binOp .and (.binOp .eq (.next "bal0") (.binOp .add (.binOp .sub (.old "bal0") (.ifE (.binOp .eq (.var "src") (.u64Lit 0)) (.var "amt") (.u64Lit 0))) (.ifE (.binOp .eq (.var "dst") (.u64Lit 0)) (.var "amt") (.u64Lit 0))))
      (.binOp .and (.binOp .eq (.next "bal1") (.binOp .add (.binOp .sub (.old "bal1") (.ifE (.binOp .eq (.var "src") (.u64Lit 1)) (.var "amt") (.u64Lit 0))) (.ifE (.binOp .eq (.var "dst") (.u64Lit 1)) (.var "amt") (.u64Lit 0))))
      (.binOp .and (.binOp .eq (.next "bal2") (.binOp .add (.binOp .sub (.old "bal2") (.ifE (.binOp .eq (.var "src") (.u64Lit 2)) (.var "amt") (.u64Lit 0))) (.ifE (.binOp .eq (.var "dst") (.u64Lit 2)) (.var "amt") (.u64Lit 0))))
                   (.binOp .eq (.next "bal3") (.binOp .add (.binOp .sub (.old "bal3") (.ifE (.binOp .eq (.var "src") (.u64Lit 3)) (.var "amt") (.u64Lit 0))) (.ifE (.binOp .eq (.var "dst") (.u64Lit 3)) (.var "amt") (.u64Lit 0))))))) }

private abbrev balanceHandler : CanonHandler :=
  { name := "balance"
    params := [{ name := "acct", ty := .u64 }]
    okTy := .u64, errTy := .u64
    dom := .binOp .lt (.var "acct") (.u64Lit 4)
    accept := .boolLit true
    changes := []
    emits := []
    ensure := .binOp .eq (.var "result")
      (.ifE (.binOp .eq (.var "acct") (.u64Lit 0)) (.old "bal0")
        (.ifE (.binOp .eq (.var "acct") (.u64Lit 1)) (.old "bal1")
          (.ifE (.binOp .eq (.var "acct") (.u64Lit 2)) (.old "bal2") (.old "bal3")))) }

private theorem inv_extract (b0 b1 b2 b3 : Word)
    (hInv : evalProp
      [("bal0", .u64 b0.toNat), ("bal1", .u64 b1.toNat), ("bal2", .u64 b2.toNat), ("bal3", .u64 b3.toNat)]
      [("bal0", .u64 b0.toNat), ("bal1", .u64 b1.toNat), ("bal2", .u64 b2.toNat), ("bal3", .u64 b3.toNat)]
      [("bal0", .u64 b0.toNat), ("bal1", .u64 b1.toNat), ("bal2", .u64 b2.toNat), ("bal3", .u64 b3.toNat)]
      (.binOp .eq (.binOp .add (.binOp .add (.binOp .add (.var "bal0") (.var "bal1")) (.var "bal2")) (.var "bal3")) (.u64Lit 4000))) :
    b0.toNat + b1.toNat + b2.toNat + b3.toNat = 4000 := by
  let env : CanonEnv := [("bal0", .u64 b0.toNat), ("bal1", .u64 b1.toNat), ("bal2", .u64 b2.toNat), ("bal3", .u64 b3.toNat)]
  have hl0 : envLookup env "bal0" = some (.u64 b0.toNat) := rfl
  have hl1 : envLookup env "bal1" = some (.u64 b1.toNat) := rfl
  have hl2 : envLookup env "bal2" = some (.u64 b2.toNat) := rfl
  have hl3 : envLookup env "bal3" = some (.u64 b3.toNat) := rfl
  have h4000 : u64InRange 4000 = true := by decide
  unfold evalProp at hInv
  rw [show CANON_EVAL_FUEL = 256 from rfl] at hInv
  change WrelaCore.Core.Canonical.evalExpr 256 env env env _ = some (.bool true) at hInv
  simp only [WrelaCore.Core.Canonical.evalExpr, hl0, hl1, hl2, hl3, evalBinOp, h4000, ↓reduceIte] at hInv
  cases h1 : u64InRange (b0.toNat + b1.toNat)
  · rw [h1] at hInv; simp at hInv
  · rw [h1] at hInv; simp only [↓reduceIte] at hInv
    cases h2 : u64InRange (b0.toNat + b1.toNat + b2.toNat)
    · rw [h2] at hInv; simp at hInv
    · rw [h2] at hInv; simp only [↓reduceIte] at hInv
      cases h3 : u64InRange (b0.toNat + b1.toNat + b2.toNat + b3.toNat)
      · rw [h3] at hInv; simp at hInv
      · rw [h3] at hInv
        simp only [↓reduceIte, evalValEq, Option.map_some, Option.some.injEq,
          CanonVal.bool.injEq, beq_iff_eq] at hInv
        exact hInv

private theorem inv_make (n0 n1 n2 n3 : Nat) (hSum : n0 + n1 + n2 + n3 = 4000) :
    evalProp
      [("bal0", .u64 n0), ("bal1", .u64 n1), ("bal2", .u64 n2), ("bal3", .u64 n3)]
      [("bal0", .u64 n0), ("bal1", .u64 n1), ("bal2", .u64 n2), ("bal3", .u64 n3)]
      [("bal0", .u64 n0), ("bal1", .u64 n1), ("bal2", .u64 n2), ("bal3", .u64 n3)]
      (.binOp .eq (.binOp .add (.binOp .add (.binOp .add (.var "bal0") (.var "bal1")) (.var "bal2")) (.var "bal3")) (.u64Lit 4000)) := by
  have h1 : u64InRange (n0 + n1) = true := by unfold u64InRange; exact decide_eq_true (by omega)
  have h2 : u64InRange (n0 + n1 + n2) = true := by unfold u64InRange; exact decide_eq_true (by omega)
  have h4000 : u64InRange 4000 = true := by decide
  unfold evalProp
  rw [show CANON_EVAL_FUEL = 256 from rfl]
  simp [WrelaCore.Core.Canonical.evalExpr, envLookup, evalBinOp, evalValEq, h1, h2, hSum, h4000]

private theorem conserve_eval (n0 n1 n2 n3 : Nat) (hSum : n0 + n1 + n2 + n3 = 4000) :
    WrelaCore.Core.Canonical.evalExpr CANON_EVAL_FUEL
      [("bal0", .u64 n0), ("bal1", .u64 n1), ("bal2", .u64 n2), ("bal3", .u64 n3)]
      [("bal0", .u64 n0), ("bal1", .u64 n1), ("bal2", .u64 n2), ("bal3", .u64 n3)]
      [("bal0", .u64 n0), ("bal1", .u64 n1), ("bal2", .u64 n2), ("bal3", .u64 n3)]
      (.binOp .add (.binOp .add (.binOp .add (.var "bal0") (.var "bal1")) (.var "bal2")) (.var "bal3")) =
    some (.u64 4000) := by
  have h1 : u64InRange (n0 + n1) = true := by unfold u64InRange; exact decide_eq_true (by omega)
  have h2 : u64InRange (n0 + n1 + n2) = true := by unfold u64InRange; exact decide_eq_true (by omega)
  have h4000 : u64InRange 4000 = true := by decide
  rw [show CANON_EVAL_FUEL = 256 from rfl]
  simp [WrelaCore.Core.Canonical.evalExpr, envLookup, evalBinOp, h1, h2, hSum, h4000]

private theorem prologue_run (b0 b1 b2 b3 hIdx a0 a1 a2 : Word)
    (eTape : Nat → Word) (soTape : Nat → SeedOpst) :
    let s0 := initMachineStateAtFrame standardFrame candidateWords [b0, b1, b2, b3] hIdx a0 a1 a2 eTape soTape
    ∃ s8, stepN 8 s0 = some s8 ∧
      s8.pc = CODE_BASE + 32#64 ∧
      s8.code = loadWords CODE_BASE candidateWords ∧
      s8.cost = { alu := 0, mem := 8, branch := 0, mulDiv := 0 } ∧
      s8.getReg .x1 = HALT_ADDR ∧
      s8.getReg .x10 = IN_BASE ∧
      s8.getReg .x12 = hIdx ∧
      s8.getReg .x13 = a0 ∧
      s8.getReg .x14 = a1 ∧
      s8.getReg .x15 = a2 ∧
      s8.getReg .x16 = OUT_BASE ∧
      s8.getReg .x17 = EFFECT_BASE ∧
      (∀ k, k < 4 → readDword s8.mem (IN_BASE + BitVec.ofNat 64 (8 * k)) = getBal b0 b1 b2 b3 k) ∧
      (∀ k, k < 4 → readDword s8.mem (OUT_BASE + BitVec.ofNat 64 (8 * k)) = getBal b0 b1 b2 b3 k) := by
  intro s0
  have hCode0 : s0.code = loadWords CODE_BASE candidateWords := rfl
  have hPc0 : s0.pc = CODE_BASE := rfl
  have hX1 : s0.getReg .x1 = HALT_ADDR := rfl
  have hX10 : s0.getReg .x10 = IN_BASE := rfl
  have hX12 : s0.getReg .x12 = hIdx := rfl
  have hX13 : s0.getReg .x13 = a0 := rfl
  have hX14 : s0.getReg .x14 = a1 := rfl
  have hX15 : s0.getReg .x15 = a2 := rfl
  have hX16 : s0.getReg .x16 = OUT_BASE := rfl
  have hX17 : s0.getReg .x17 = EFFECT_BASE := rfl
  have hMem0Eq : s0.mem = initMemWords IN_BASE [b0, b1, b2, b3] := rfl
  have hIn : ∀ k, k < 4 → readDword s0.mem (IN_BASE + BitVec.ofNat 64 (8 * k)) = getBal b0 b1 b2 b3 k := by
    intro k hk
    rw [hMem0Eq]
    have hEq := readDword_initMemWords IN_BASE [b0, b1, b2, b3] k hk (by simp)
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;> exact hEq
  obtain ⟨s1, hs1, hp1, hc1, hm1, hco1, hr1⟩ := mk_step_reg (by
    have hf : s0.code s0.pc = some (encode (.LD .x5 .x10 0#12)) := by
      rw [hCode0, hPc0]; exact fetch_at 0 (.LD .x5 .x10 0#12) rfl (by decide)
    have hA : IN_BASE + BitVec.signExtend 64 0#12 = IN_BASE + BitVec.ofNat 64 (8 * 0) := rfl
    have hst := step_LD s0 .x5 .x10 0#12 hf (by rw [hX10, hA]; exact valid_in_slot 0 (by decide))
    rw [hPc0, hX10, hA, hIn 0 (by decide)] at hst; exact hst) (by decide)
  rw [hCode0] at hc1
  obtain ⟨s2, hs2, hp2, hc2, hm2, hco2, hr2⟩ := mk_step_reg (by
    have hf : s1.code s1.pc = some (encode (.LD .x6 .x10 8#12)) := by
      rw [hc1, hp1]; exact fetch_at 1 (.LD .x6 .x10 8#12) rfl (by decide)
    have hr10 : s1.getReg .x10 = IN_BASE := by rw [hr1]; exact hX10
    have hA : IN_BASE + BitVec.signExtend 64 8#12 = IN_BASE + BitVec.ofNat 64 (8 * 1) := rfl
    have hst := step_LD s1 .x6 .x10 8#12 hf (by rw [hr10, hA]; exact valid_in_slot 1 (by decide))
    rw [hp1, hr10, hA, hm1, hIn 1 (by decide)] at hst
    simpa [show (CODE_BASE + 4#64) + 4#64 = CODE_BASE + 8#64 by decide] using hst) (by decide)
  rw [hc1] at hc2; rw [hco1] at hco2
  obtain ⟨s3, hs3, hp3, hc3, hm3, hco3, hr3⟩ := mk_step_reg (by
    have hf : s2.code s2.pc = some (encode (.LD .x7 .x10 16#12)) := by
      rw [hc2, hp2]; exact fetch_at 2 (.LD .x7 .x10 16#12) rfl (by decide)
    have hr10 : s2.getReg .x10 = IN_BASE := by rw [hr2, hr1]; exact hX10
    have hA : IN_BASE + BitVec.signExtend 64 16#12 = IN_BASE + BitVec.ofNat 64 (8 * 2) := rfl
    have hst := step_LD s2 .x7 .x10 16#12 hf (by rw [hr10, hA]; exact valid_in_slot 2 (by decide))
    rw [hp2, hr10, hA, hm2, hm1, hIn 2 (by decide)] at hst
    simpa [show (CODE_BASE + 8#64) + 4#64 = CODE_BASE + 12#64 by decide] using hst) (by decide)
  rw [hc2] at hc3; rw [hco2] at hco3
  obtain ⟨s4, hs4, hp4, hc4, hm4, hco4, hr4⟩ := mk_step_reg (by
    have hf : s3.code s3.pc = some (encode (.LD .x28 .x10 24#12)) := by
      rw [hc3, hp3]; exact fetch_at 3 (.LD .x28 .x10 24#12) rfl (by decide)
    have hr10 : s3.getReg .x10 = IN_BASE := by rw [hr3, hr2, hr1]; exact hX10
    have hA : IN_BASE + BitVec.signExtend 64 24#12 = IN_BASE + BitVec.ofNat 64 (8 * 3) := rfl
    have hst := step_LD s3 .x28 .x10 24#12 hf (by rw [hr10, hA]; exact valid_in_slot 3 (by decide))
    rw [hp3, hr10, hA, hm3, hm2, hm1, hIn 3 (by decide)] at hst
    simpa [show (CODE_BASE + 12#64) + 4#64 = CODE_BASE + 16#64 by decide] using hst) (by decide)
  rw [hc3] at hc4; rw [hco3] at hco4
  let m5 := writeDword s4.mem (OUT_BASE + BitVec.ofNat 64 (8 * 0)) b0
  obtain ⟨s5, hs5, hp5, hc5, hm5, hco5, hr5⟩ := mk_step_mem (by
    have hf : s4.code s4.pc = some (encode (.SD .x16 .x5 0#12)) := by
      rw [hc4, hp4]; exact fetch_at 4 (.SD .x16 .x5 0#12) rfl (by decide)
    have hr16 : s4.getReg .x16 = OUT_BASE := by rw [hr4, hr3, hr2, hr1]; exact hX16
    have hr5v : s4.getReg .x5 = b0 := by rw [hr4, hr3, hr2, hr1]; rfl
    have hA : OUT_BASE + BitVec.signExtend 64 0#12 = OUT_BASE + BitVec.ofNat 64 (8 * 0) := rfl
    have hst := step_SD s4 .x16 .x5 0#12 hf (by rw [hr16, hA]; exact valid_out_slot 0 (by decide))
    rw [hp4, hr16, hr5v, hA] at hst
    simpa [show (CODE_BASE + 16#64) + 4#64 = CODE_BASE + 20#64 by decide, m5] using hst)
  rw [hc4] at hc5; rw [hco4] at hco5
  let m6 := writeDword m5 (OUT_BASE + BitVec.ofNat 64 (8 * 1)) b1
  obtain ⟨s6, hs6, hp6, hc6, hm6, hco6, hr6⟩ := mk_step_mem (by
    have hf : s5.code s5.pc = some (encode (.SD .x16 .x6 8#12)) := by
      rw [hc5, hp5]; exact fetch_at 5 (.SD .x16 .x6 8#12) rfl (by decide)
    have hr16 : s5.getReg .x16 = OUT_BASE := by rw [hr5, hr4, hr3, hr2, hr1]; exact hX16
    have hr6v : s5.getReg .x6 = b1 := by rw [hr5, hr4, hr3, hr2]; rfl
    have hA : OUT_BASE + BitVec.signExtend 64 8#12 = OUT_BASE + BitVec.ofNat 64 (8 * 1) := rfl
    have hst := step_SD s5 .x16 .x6 8#12 hf (by rw [hr16, hA]; exact valid_out_slot 1 (by decide))
    rw [hp5, hr16, hr6v, hA, hm5] at hst
    simpa [show (CODE_BASE + 20#64) + 4#64 = CODE_BASE + 24#64 by decide, m6] using hst)
  rw [hc5] at hc6; rw [hco5] at hco6
  let m7 := writeDword m6 (OUT_BASE + BitVec.ofNat 64 (8 * 2)) b2
  obtain ⟨s7, hs7, hp7, hc7, hm7, hco7, hr7⟩ := mk_step_mem (by
    have hf : s6.code s6.pc = some (encode (.SD .x16 .x7 16#12)) := by
      rw [hc6, hp6]; exact fetch_at 6 (.SD .x16 .x7 16#12) rfl (by decide)
    have hr16 : s6.getReg .x16 = OUT_BASE := by rw [hr6, hr5, hr4, hr3, hr2, hr1]; exact hX16
    have hr7v : s6.getReg .x7 = b2 := by rw [hr6, hr5, hr4, hr3]; rfl
    have hA : OUT_BASE + BitVec.signExtend 64 16#12 = OUT_BASE + BitVec.ofNat 64 (8 * 2) := rfl
    have hst := step_SD s6 .x16 .x7 16#12 hf (by rw [hr16, hA]; exact valid_out_slot 2 (by decide))
    rw [hp6, hr16, hr7v, hA, hm6] at hst
    simpa [show (CODE_BASE + 24#64) + 4#64 = CODE_BASE + 28#64 by decide, m7] using hst)
  rw [hc6] at hc7; rw [hco6] at hco7
  let m8 := writeDword m7 (OUT_BASE + BitVec.ofNat 64 (8 * 3)) b3
  obtain ⟨s8, hs8, hp8, hc8, hm8, hco8, hr8⟩ := mk_step_mem (by
    have hf : s7.code s7.pc = some (encode (.SD .x16 .x28 24#12)) := by
      rw [hc7, hp7]; exact fetch_at 7 (.SD .x16 .x28 24#12) rfl (by decide)
    have hr16 : s7.getReg .x16 = OUT_BASE := by rw [hr7, hr6, hr5, hr4, hr3, hr2, hr1]; exact hX16
    have hr28v : s7.getReg .x28 = b3 := by rw [hr7, hr6, hr5, hr4]; rfl
    have hA : OUT_BASE + BitVec.signExtend 64 24#12 = OUT_BASE + BitVec.ofNat 64 (8 * 3) := rfl
    have hst := step_SD s7 .x16 .x28 24#12 hf (by rw [hr16, hA]; exact valid_out_slot 3 (by decide))
    rw [hp7, hr16, hr28v, hA, hm7] at hst
    simpa [show (CODE_BASE + 28#64) + 4#64 = CODE_BASE + 32#64 by decide, m8] using hst)
  rw [hc7] at hc8; rw [hco7] at hco8
  refine ⟨s8, ?_, hp8, hc8, by rw [hco8]; rfl,
    by rw [hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1]; exact hX1,
    by rw [hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1]; exact hX10,
    by rw [hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1]; exact hX12,
    by rw [hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1]; exact hX13,
    by rw [hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1]; exact hX14,
    by rw [hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1]; exact hX15,
    by rw [hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1]; exact hX16,
    by rw [hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1]; exact hX17, ?_, ?_⟩
  · rw [stepN_cons 7 s0 s1 hs1, stepN_cons 6 s1 s2 hs2, stepN_cons 5 s2 s3 hs3, stepN_cons 4 s3 s4 hs4,
        stepN_cons 3 s4 s5 hs5, stepN_cons 2 s5 s6 hs6, stepN_cons 1 s6 s7 hs7, stepN_cons 0 s7 s8 hs8]; rfl
  · intro k hk
    rw [hm8]
    change readDword m8 (IN_BASE + BitVec.ofNat 64 (8 * k)) = getBal b0 b1 b2 b3 k
    rw [readDword_in_after_out _ k 3 b3 hk (by decide),
        readDword_in_after_out _ k 2 b2 hk (by decide),
        readDword_in_after_out _ k 1 b1 hk (by decide),
        readDword_in_after_out _ k 0 b0 hk (by decide),
        hm4, hm3, hm2, hm1]
    exact hIn k hk
  · intro k hk
    rw [hm8]
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl
    · change readDword m8 (OUT_BASE + BitVec.ofNat 64 (8 * 0)) = b0
      rw [readDword_out_after_out _ 0 3 b3 (by decide) (by decide) (by decide),
          readDword_out_after_out _ 0 2 b2 (by decide) (by decide) (by decide),
          readDword_out_after_out _ 0 1 b1 (by decide) (by decide) (by decide),
          WrelaCore.Isa.Rv64.readDword_writeDword_same]
    · change readDword m8 (OUT_BASE + BitVec.ofNat 64 (8 * 1)) = b1
      rw [readDword_out_after_out _ 1 3 b3 (by decide) (by decide) (by decide),
          readDword_out_after_out _ 1 2 b2 (by decide) (by decide) (by decide),
          WrelaCore.Isa.Rv64.readDword_writeDword_same]
    · change readDword m8 (OUT_BASE + BitVec.ofNat 64 (8 * 2)) = b2
      rw [readDword_out_after_out _ 2 3 b3 (by decide) (by decide) (by decide),
          WrelaCore.Isa.Rv64.readDword_writeDword_same]
    · change readDword m8 (OUT_BASE + BitVec.ofNat 64 (8 * 3)) = b3
      exact WrelaCore.Isa.Rv64.readDword_writeDword_same _ _ _

private theorem reject_run (s : MachineState)
    (hpc : s.pc = CODE_BASE + 144#64)
    (hcode : s.code = loadWords CODE_BASE candidateWords)
    (hx1 : s.getReg .x1 = HALT_ADDR) :
    ∃ s', stepN 4 s = some s' ∧
      s'.pc = HALT_ADDR ∧
      s'.mem = s.mem ∧
      s'.getReg .x10 = 1#64 ∧
      s'.getReg .x11 = 1#64 ∧
      s'.getReg .x12 = 0#64 ∧
      s'.cost = s.cost + { alu := 3, mem := 0, branch := 1, mulDiv := 0 } := by
  obtain ⟨s1, hs1, hp1, hc1, hm1, hco1, hr1⟩ := mk_step_reg (by
    have hf : s.code s.pc = some (encode (.ADDI .x10 .x0 1#12)) := by
      rw [hcode, hpc]; exact fetch_at 36 (.ADDI .x10 .x0 1#12) rfl (by decide)
    have hst := step_ADDI s .x10 .x0 1#12 hf
    rw [hpc] at hst
    simpa [show (CODE_BASE + 144#64) + 4#64 = CODE_BASE + 148#64 by decide,
           show s.getReg .x0 + BitVec.signExtend 64 1#12 = 1#64 by simp] using hst) (by decide)
  rw [hcode] at hc1
  obtain ⟨s2, hs2, hp2, hc2, hm2, hco2, hr2⟩ := mk_step_reg (by
    have hf : s1.code s1.pc = some (encode (.ADDI .x11 .x0 1#12)) := by
      rw [hc1, hp1]; exact fetch_at 37 (.ADDI .x11 .x0 1#12) rfl (by decide)
    have hst := step_ADDI s1 .x11 .x0 1#12 hf
    rw [hp1] at hst
    simpa [show (CODE_BASE + 148#64) + 4#64 = CODE_BASE + 152#64 by decide,
           show s1.getReg .x0 + BitVec.signExtend 64 1#12 = 1#64 by simp] using hst) (by decide)
  rw [hc1] at hc2; rw [hco1] at hco2
  obtain ⟨s3, hs3, hp3, hc3, hm3, hco3, hr3⟩ := mk_step_reg (by
    have hf : s2.code s2.pc = some (encode (.ADDI .x12 .x0 0#12)) := by
      rw [hc2, hp2]; exact fetch_at 38 (.ADDI .x12 .x0 0#12) rfl (by decide)
    have hst := step_ADDI s2 .x12 .x0 0#12 hf
    rw [hp2] at hst
    simpa [show (CODE_BASE + 152#64) + 4#64 = CODE_BASE + 156#64 by decide,
           show s2.getReg .x0 + BitVec.signExtend 64 0#12 = 0#64 by simp] using hst) (by decide)
  rw [hc2] at hc3; rw [hco2] at hco3
  obtain ⟨s4, hs4, hp4, _, hm4, hco4, hr4⟩ := mk_step_ret (by
    have hf : s3.code s3.pc = some (encode (.JALR .x0 .x1 0#12)) := by
      rw [hc3, hp3]; exact fetch_at 39 (.JALR .x0 .x1 0#12) rfl (by decide)
    have hx1_3 : s3.getReg .x1 = HALT_ADDR := by rw [hr3, hr2, hr1]; exact hx1
    have hst := step_JALR s3 .x0 .x1 0#12 hf (by rw [hx1_3]; decide)
    rw [hx1_3] at hst
    simpa [show (HALT_ADDR + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64 = HALT_ADDR by decide] using hst)
  rw [hco3] at hco4
  refine ⟨s4, by rw [stepN_cons 3 s s1 hs1, stepN_cons 2 s1 s2 hs2, stepN_cons 1 s2 s3 hs3, stepN_cons 0 s3 s4 hs4]; rfl,
    hp4, by rw [hm4, hm3, hm2, hm1],
    by rw [hr4, hr3, hr2, hr1]; rfl, by rw [hr4, hr3, hr2]; rfl, by rw [hr4, hr3]; rfl,
    by rw [hco4]; cases s.cost; rfl⟩

private theorem readOutWords_four (m : Word → BitVec 8) (v0 v1 v2 v3 : Word)
    (h0 : readDword m (OUT_BASE + BitVec.ofNat 64 (8 * 0)) = v0)
    (h1 : readDword m (OUT_BASE + BitVec.ofNat 64 (8 * 1)) = v1)
    (h2 : readDword m (OUT_BASE + BitVec.ofNat 64 (8 * 2)) = v2)
    (h3 : readDword m (OUT_BASE + BitVec.ofNat 64 (8 * 3)) = v3) :
    readOutWordsAt OUT_BASE m 4 = [v0, v1, v2, v3] := by
  unfold readOutWordsAt
  simp only [List.range, List.range.loop, List.map]
  rw [show OUT_BASE + BitVec.ofNat 64 (0 * 8) = OUT_BASE + BitVec.ofNat 64 (8 * 0) from rfl,
      show OUT_BASE + BitVec.ofNat 64 (1 * 8) = OUT_BASE + BitVec.ofNat 64 (8 * 1) from rfl,
      show OUT_BASE + BitVec.ofNat 64 (2 * 8) = OUT_BASE + BitVec.ofNat 64 (8 * 2) from rfl,
      show OUT_BASE + BitVec.ofNat 64 (3 * 8) = OUT_BASE + BitVec.ofNat 64 (8 * 3) from rfl,
      h0, h1, h2, h3]

private theorem eval_bal_clause (fuel : Nat) (sOld curEnv sNew : CanonEnv)
    (bName : String) (idx : Nat) (oldVal newVal srcN dstN amtN : Nat)
    (hIdxRange : u64InRange idx = true)
    (hOld : envLookup sOld bName = some (.u64 oldVal))
    (hNew : envLookup sNew bName = some (.u64 newVal))
    (hSrc : envLookup curEnv "src" = some (.u64 srcN))
    (hDst : envLookup curEnv "dst" = some (.u64 dstN))
    (hAmt : envLookup curEnv "amt" = some (.u64 amtN))
    (hNe : srcN ≠ dstN)
    (hSubOk : srcN = idx → amtN ≤ oldVal)
    (hAddOk : dstN = idx → oldVal + amtN < 2 ^ 64)
    (hOldRange : oldVal < 2 ^ 64)
    (hEq : newVal = if srcN == idx then oldVal - amtN else if dstN == idx then oldVal + amtN else oldVal) :
    WrelaCore.Core.Canonical.evalExpr (fuel + 6) sOld curEnv sNew
      (.binOp .eq (.next bName)
        (.binOp .add
          (.binOp .sub (.old bName) (.ifE (.binOp .eq (.var "src") (.u64Lit idx)) (.var "amt") (.u64Lit 0)))
          (.ifE (.binOp .eq (.var "dst") (.u64Lit idx)) (.var "amt") (.u64Lit 0)))) =
    some (.bool true) := by
  have h0Range : u64InRange 0 = true := by decide
  have hSubTerm : WrelaCore.Core.Canonical.evalExpr (fuel + 4) sOld curEnv sNew
      (.binOp .sub (.old bName) (.ifE (.binOp .eq (.var "src") (.u64Lit idx)) (.var "amt") (.u64Lit 0))) =
      some (.u64 (if srcN == idx then oldVal - amtN else oldVal)) := by
    by_cases hs : srcN = idx
    · have hLe := hSubOk hs
      simp [WrelaCore.Core.Canonical.evalExpr, hOld, hSrc, hAmt, hIdxRange, evalBinOp,
        evalValEq, hs, hLe]
    · have hBeq : (srcN == idx) = false := beq_false_of_ne hs
      simp [WrelaCore.Core.Canonical.evalExpr, hOld, hSrc, hIdxRange, h0Range, evalBinOp,
        evalValEq, hBeq]
  have hAddTerm : WrelaCore.Core.Canonical.evalExpr (fuel + 4) sOld curEnv sNew
      (.ifE (.binOp .eq (.var "dst") (.u64Lit idx)) (.var "amt") (.u64Lit 0)) =
      some (.u64 (if dstN == idx then amtN else 0)) := by
    by_cases hd : dstN = idx
    · simp [WrelaCore.Core.Canonical.evalExpr, hDst, hAmt, hIdxRange, evalBinOp, evalValEq, hd]
    · have hBeq : (dstN == idx) = false := beq_false_of_ne hd
      simp [WrelaCore.Core.Canonical.evalExpr, hDst, hIdxRange, h0Range, evalBinOp, evalValEq, hBeq]
  have hSumEq : (if srcN == idx then oldVal - amtN else oldVal) + (if dstN == idx then amtN else 0) = newVal := by
    rw [hEq]
    by_cases hs : srcN = idx
    · have hd : dstN ≠ idx := fun h => hNe (hs.trans h.symm)
      simp [hs, beq_false_of_ne hd]
    · by_cases hd : dstN = idx
      · simp [beq_false_of_ne hs, hd]
      · simp [beq_false_of_ne hs, beq_false_of_ne hd]
  have hSumRange : u64InRange newVal = true := by
    unfold u64InRange; rw [hEq]
    by_cases hs : srcN = idx
    · simp only [hs, beq_self_eq_true, ↓reduceIte]; exact decide_eq_true (by omega)
    · by_cases hd : dstN = idx
      · have hA := hAddOk hd
        simp only [beq_false_of_ne hs, hd, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
        exact decide_eq_true hA
      · simp only [beq_false_of_ne hs, beq_false_of_ne hd, Bool.false_eq_true, ↓reduceIte]
        exact decide_eq_true hOldRange
  have hRhs : WrelaCore.Core.Canonical.evalExpr (fuel + 5) sOld curEnv sNew
      (.binOp .add
        (.binOp .sub (.old bName) (.ifE (.binOp .eq (.var "src") (.u64Lit idx)) (.var "amt") (.u64Lit 0)))
        (.ifE (.binOp .eq (.var "dst") (.u64Lit idx)) (.var "amt") (.u64Lit 0))) =
      some (.u64 newVal) := by
    unfold WrelaCore.Core.Canonical.evalExpr; dsimp only
    rw [hSubTerm, hAddTerm]
    simp only [evalBinOp, hSumEq, hSumRange, ↓reduceIte]
  unfold WrelaCore.Core.Canonical.evalExpr; dsimp only
  rw [hRhs]
  simp only [WrelaCore.Core.Canonical.evalExpr, hNew, evalBinOp, evalValEq, beq_self_eq_true,
    Option.map_some]

private theorem transfer_ensure_ok (b0 b1 b2 b3 src dst amt : Word)
    (hSum : b0.toNat + b1.toNat + b2.toNat + b3.toNat = 4000)
    (hSrc : src.toNat < 4) (hDst : dst.toNat < 4) (hNe : src ≠ dst)
    (hAmtLe : amt.toNat ≤ (getBal b0 b1 b2 b3 src.toNat).toNat) :
    let n0 := if src.toNat == 0 then (b0 - amt).toNat else if dst.toNat == 0 then (b0 + amt).toNat else b0.toNat
    let n1 := if src.toNat == 1 then (b1 - amt).toNat else if dst.toNat == 1 then (b1 + amt).toNat else b1.toNat
    let n2 := if src.toNat == 2 then (b2 - amt).toNat else if dst.toNat == 2 then (b2 + amt).toNat else b2.toNat
    let n3 := if src.toNat == 3 then (b3 - amt).toNat else if dst.toNat == 3 then (b3 + amt).toNat else b3.toNat
    n0 + n1 + n2 + n3 = 4000 ∧
    let sOld : CanonEnv := [("bal0", .u64 b0.toNat), ("bal1", .u64 b1.toNat), ("bal2", .u64 b2.toNat), ("bal3", .u64 b3.toNat)]
    let sNew : CanonEnv := [("bal0", .u64 n0), ("bal1", .u64 n1), ("bal2", .u64 n2), ("bal3", .u64 n3)]
    let curEnv : CanonEnv := envBind ([("src", .u64 src.toNat), ("dst", .u64 dst.toNat), ("amt", .u64 amt.toNat)] ++ sOld) "result" (.u64 amt.toNat)
    evalProp sOld curEnv sNew transferHandler.ensure := by
  intro n0 n1 n2 n3
  have hNeNat : src.toNat ≠ dst.toNat := fun h => hNe (BitVec.eq_of_toNat_eq h)
  have hSubNat : ∀ x : Word, amt.toNat ≤ x.toNat → (x - amt).toNat = x.toNat - amt.toNat := by
    intro x hx; rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)]
  have hAddNat : ∀ x : Word, x.toNat + amt.toNat < 2 ^ 64 → (x + amt).toNat = x.toNat + amt.toNat := by
    intro x hx; rw [BitVec.toNat_add, Nat.mod_eq_of_lt hx]
  have hAmtBound : amt.toNat ≤ 4000 := by
    rcases (show src.toNat = 0 ∨ src.toNat = 1 ∨ src.toNat = 2 ∨ src.toNat = 3 by omega) with hs | hs | hs | hs <;>
      (simp only [getBal, hs, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hAmtLe; omega)
  have hn0 : n0 = if src.toNat == 0 then b0.toNat - amt.toNat else if dst.toNat == 0 then b0.toNat + amt.toNat else b0.toNat := by
    dsimp only [n0]
    by_cases hs : src.toNat = 0
    · simp only [hs, beq_self_eq_true, ↓reduceIte]
      exact hSubNat b0 (by simpa [getBal, hs] using hAmtLe)
    · by_cases hd : dst.toNat = 0
      · simp only [beq_false_of_ne hs, hd, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
        exact hAddNat b0 (by omega)
      · simp [beq_false_of_ne hs, beq_false_of_ne hd]
  have hn1 : n1 = if src.toNat == 1 then b1.toNat - amt.toNat else if dst.toNat == 1 then b1.toNat + amt.toNat else b1.toNat := by
    dsimp only [n1]
    by_cases hs : src.toNat = 1
    · simp only [hs, beq_self_eq_true, ↓reduceIte]
      exact hSubNat b1 (by simpa [getBal, hs] using hAmtLe)
    · by_cases hd : dst.toNat = 1
      · simp only [beq_false_of_ne hs, hd, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
        exact hAddNat b1 (by omega)
      · simp [beq_false_of_ne hs, beq_false_of_ne hd]
  have hn2 : n2 = if src.toNat == 2 then b2.toNat - amt.toNat else if dst.toNat == 2 then b2.toNat + amt.toNat else b2.toNat := by
    dsimp only [n2]
    by_cases hs : src.toNat = 2
    · simp only [hs, beq_self_eq_true, ↓reduceIte]
      exact hSubNat b2 (by simpa [getBal, hs] using hAmtLe)
    · by_cases hd : dst.toNat = 2
      · simp only [beq_false_of_ne hs, hd, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
        exact hAddNat b2 (by omega)
      · simp [beq_false_of_ne hs, beq_false_of_ne hd]
  have hn3 : n3 = if src.toNat == 3 then b3.toNat - amt.toNat else if dst.toNat == 3 then b3.toNat + amt.toNat else b3.toNat := by
    dsimp only [n3]
    by_cases hs : src.toNat = 3
    · simp only [hs, beq_self_eq_true, ↓reduceIte]
      exact hSubNat b3 (by simpa [getBal, hs] using hAmtLe)
    · by_cases hd : dst.toNat = 3
      · simp only [beq_false_of_ne hs, hd, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
        exact hAddNat b3 (by omega)
      · simp [beq_false_of_ne hs, beq_false_of_ne hd]
  refine ⟨?_, ?_⟩
  · rw [hn0, hn1, hn2, hn3]
    rcases (show src.toNat = 0 ∨ src.toNat = 1 ∨ src.toNat = 2 ∨ src.toNat = 3 by omega) with hs | hs | hs | hs <;>
    rcases (show dst.toNat = 0 ∨ dst.toNat = 1 ∨ dst.toNat = 2 ∨ dst.toNat = 3 by omega) with hd | hd | hd | hd <;>
    (try omega) <;>
    (simp only [getBal, hs, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hAmtLe;
     simp only [hs, hd, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; omega)
  · intro sOld sNew curEnv
    have hRes : WrelaCore.Core.Canonical.evalExpr 255 sOld curEnv sNew (.binOp .eq (.var "result") (.var "amt")) = some (.bool true) := by
      simp [WrelaCore.Core.Canonical.evalExpr, curEnv, envBind, envLookup, evalBinOp, evalValEq]
    have hc0 := eval_bal_clause 248 sOld curEnv sNew "bal0" 0 b0.toNat n0 src.toNat dst.toNat amt.toNat
      (by decide) rfl rfl rfl rfl rfl hNeNat (fun hs => by simpa [getBal, hs] using hAmtLe) (fun _ => by omega) b0.isLt hn0
    have hc1 := eval_bal_clause 247 sOld curEnv sNew "bal1" 1 b1.toNat n1 src.toNat dst.toNat amt.toNat
      (by decide) rfl rfl rfl rfl rfl hNeNat (fun hs => by simpa [getBal, hs] using hAmtLe) (fun _ => by omega) b1.isLt hn1
    have hc2 := eval_bal_clause 246 sOld curEnv sNew "bal2" 2 b2.toNat n2 src.toNat dst.toNat amt.toNat
      (by decide) rfl rfl rfl rfl rfl hNeNat (fun hs => by simpa [getBal, hs] using hAmtLe) (fun _ => by omega) b2.isLt hn2
    have hc3 := eval_bal_clause 246 sOld curEnv sNew "bal3" 3 b3.toNat n3 src.toNat dst.toNat amt.toNat
      (by decide) rfl rfl rfl rfl rfl hNeNat (fun hs => by simpa [getBal, hs] using hAmtLe) (fun _ => by omega) b3.isLt hn3
    have hAnd : ∀ (f : Nat) (e1 e2 : CanonExpr),
        WrelaCore.Core.Canonical.evalExpr f sOld curEnv sNew e1 = some (.bool true) →
        WrelaCore.Core.Canonical.evalExpr f sOld curEnv sNew e2 = some (.bool true) →
        WrelaCore.Core.Canonical.evalExpr (f + 1) sOld curEnv sNew (.binOp .and e1 e2) = some (.bool true) := by
      intro f e1 e2 h1 h2; unfold WrelaCore.Core.Canonical.evalExpr; dsimp only; rw [h1, h2]; rfl
    unfold evalProp transferHandler
    rw [show CANON_EVAL_FUEL = 256 from rfl]
    exact hAnd 255 _ _ hRes (hAnd 254 _ _ hc0 (hAnd 253 _ _ hc1 (hAnd 252 _ _ hc2 hc3)))

theorem candidate_total_correct_aux :
    WrelaCore.Core.Canonical.TotalCorrectRv64 WrelaCore.Constitution.standardFrame
      canonicalBehavior candidateWords candidateCostBound := by
  refine ⟨⟨by decide, by decide, by decide, by decide⟩, by decide, by decide, by decide, ?_, ?_⟩
  · intro h hh
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl
    · exact ⟨by decide, fun p hp => by simp at hp; rcases hp with rfl | rfl | rfl <;> rfl,
        fun ec hec => by simp at hec; subst hec; decide⟩
    · exact ⟨by decide, fun p hp => by simp at hp; subst hp; rfl, fun ec hec => by simp at hec⟩
  · intro st hIdx hh a0 a1 a2 eTape soTape
    dsimp only
    intro hStLen hInv hDom
    rcases st with _ | ⟨b0, st1⟩
    · simp at hStLen
    rcases st1 with _ | ⟨b1, st2⟩
    · simp at hStLen
    rcases st2 with _ | ⟨b2, st3⟩
    · simp at hStLen
    rcases st3 with _ | ⟨b3, st4⟩
    · simp at hStLen
    cases st4 with
    | cons _ _ => simp at hStLen
    | nil =>
      have hSum : b0.toNat + b1.toNat + b2.toNat + b3.toNat = 4000 :=
        inv_extract b0 b1 b2 b3 (hInv _ (by simp))
      obtain ⟨s8, hs8, hp8, hc8, hco8, hx1, hx10, hx12, hx13, hx14, hx15, hx16, hx17, hIn8, hOut8⟩ :=
        prologue_run b0 b1 b2 b3 (BitVec.ofNat 64 hIdx) a0 a1 a2 eTape soTape
      rcases (show hIdx = 0 ∨ hIdx = 1 by simp at hh; omega) with rfl | rfl
      · -- hIdx = 0: transfer(src=a0, dst=a1, amt=a2)
        have hDomT : a0.toNat < 4 ∧ a1.toNat < 4 ∧ a2.toNat ≤ 4000 := by
          rcases hDom with ⟨h', hh', hNm, pEnv, hpEnv, hDomE⟩
          simp at hh' hNm
          rcases hh' with rfl | rfl
          · have hpEq : pEnv = [("src", .u64 a0.toNat), ("dst", .u64 a1.toNat), ("amt", .u64 a2.toNat)] := by
              simp [bindParams, wordToCanonVal] at hpEnv; exact hpEnv.symm
            subst hpEq
            unfold evalProp at hDomE; rw [show CANON_EVAL_FUEL = 256 from rfl] at hDomE
            simp [wordsToStateEnv, wordToCanonVal, WrelaCore.Core.Canonical.evalExpr,
              envLookup, evalBinOp, u64InRange] at hDomE
            exact hDomE
          · simp at hNm
        rcases hDomT with ⟨hSrc, hDst, _⟩
        obtain ⟨s9, hs9, hp9, hc9, hm9, hco9, hr9⟩ := mk_step_pc (by
          have hf : s8.code s8.pc = some (encode (.BNE .x12 .x0 88#13)) := by
            rw [hc8, hp8]; exact fetch_at 8 (.BNE .x12 .x0 88#13) rfl (by decide)
          have hst := step_BNE s8 .x12 .x0 88#13 hf rfl (by rw [hp8]; intro _; decide)
          rw [hp8, hx12] at hst
          simpa [show (CODE_BASE + 32#64) + 4#64 = CODE_BASE + 36#64 by decide] using hst)
        rw [hc8] at hc9; rw [hco8] at hco9
        by_cases hEqSD : a0 = a1
        · obtain ⟨s10, hs10, hp10, hc10, hm10, hco10, hr10⟩ := mk_step_pc (by
            have hf : s9.code s9.pc = some (encode (.BEQ .x13 .x14 108#13)) := by
              rw [hc9, hp9]; exact fetch_at 9 (.BEQ .x13 .x14 108#13) rfl (by decide)
            have hst := step_BEQ s9 .x13 .x14 108#13 hf rfl (by rw [hp9]; intro _; decide)
            have hr13 : s9.getReg .x13 = a0 := by rw [hr9]; exact hx13
            have hr14 : s9.getReg .x14 = a1 := by rw [hr9]; exact hx14
            rw [hp9, hr13, hr14, hEqSD] at hst
            simpa [show (CODE_BASE + 36#64) + BitVec.signExtend 64 108#13 = CODE_BASE + 144#64 by decide] using hst)
          rw [hc9] at hc10; rw [hco9] at hco10
          obtain ⟨sF, hsF, hpF, hmF, hx10F, hx11F, hx12F, hcoF⟩ :=
            reject_run s10 hp10 hc10 (by rw [hr10, hr9]; exact hx1)
          have hPost : readOutWordsAt OUT_BASE sF.mem 4 = [b0, b1, b2, b3] := by
            rw [hmF, hm10, hm9]
            exact readOutWords_four s8.mem b0 b1 b2 b3
              (by simpa [getBal] using hOut8 0 (by decide))
              (by simpa [getBal] using hOut8 1 (by decide))
              (by simpa [getBal] using hOut8 2 (by decide))
              (by simpa [getBal] using hOut8 3 (by decide))
          refine ⟨8 + 2 + 4, sF, [],
            stepN_trans (stepN_trans hs8 (by rw [stepN_cons 1 s8 s9 hs9, stepN_cons 0 s9 s10 hs10]; rfl)) hsF,
            hpF, ?_, by rw [hx12F]; decide,
            by simp [hx12F, readEffectsAt, rv64EffectsToCanon?], ?_, ?_⟩
          · rw [hcoF, hco10]; exact ⟨by decide, by decide, by decide, by decide⟩
          · dsimp only [standardFrame, List.length]; rw [hPost]; exact hInv
          · dsimp only [standardFrame, List.length]; rw [hPost]
            simp only [hx10F, show (1#64 == 0#64) = false from rfl, Bool.false_eq_true, ↓reduceIte, hx11F, wordToCanonVal]
            refine ⟨transferHandler, by simp [transferHandler], rfl,
              [("src", .u64 a0.toNat), ("dst", .u64 a1.toNat), ("amt", .u64 a2.toNat)], rfl,
              fun _ _ _ => rfl, ?_, rfl, rfl⟩
            intro hAcc
            unfold evalProp transferHandler at hAcc; rw [show CANON_EVAL_FUEL = 256 from rfl] at hAcc
            rcases (show a1.toNat = 0 ∨ a1.toNat = 1 ∨ a1.toNat = 2 ∨ a1.toNat = 3 by omega) with hs | hs | hs | hs <;>
              simp [wordsToStateEnv, wordToCanonVal, WrelaCore.Core.Canonical.evalExpr,
                envLookup, evalBinOp, evalValEq, u64InRange, hEqSD, hs] at hAcc
        · obtain ⟨s10, hs10, hp10, hc10, hm10, hco10, hr10⟩ := mk_step_pc (by
            have hf : s9.code s9.pc = some (encode (.BEQ .x13 .x14 108#13)) := by
              rw [hc9, hp9]; exact fetch_at 9 (.BEQ .x13 .x14 108#13) rfl (by decide)
            have hst := step_BEQ s9 .x13 .x14 108#13 hf rfl (by rw [hp9]; intro _; decide)
            have hr13 : s9.getReg .x13 = a0 := by rw [hr9]; exact hx13
            have hr14 : s9.getReg .x14 = a1 := by rw [hr9]; exact hx14
            have hBeq : (a0 == a1) = false := beq_false_of_ne hEqSD
            rw [hp9, hr13, hr14, hBeq] at hst
            simpa [show (CODE_BASE + 36#64) + 4#64 = CODE_BASE + 40#64 by decide] using hst)
          rw [hc9] at hc10; rw [hco9] at hco10
          by_cases hAmt0 : a2 = 0#64
          · obtain ⟨s11, hs11, hp11, hc11, hm11, hco11, hr11⟩ := mk_step_pc (by
              have hf : s10.code s10.pc = some (encode (.BEQ .x15 .x0 104#13)) := by
                rw [hc10, hp10]; exact fetch_at 10 (.BEQ .x15 .x0 104#13) rfl (by decide)
              have hst := step_BEQ s10 .x15 .x0 104#13 hf rfl (by rw [hp10]; intro _; decide)
              have hr15 : s10.getReg .x15 = a2 := by rw [hr10, hr9]; exact hx15
              rw [hp10, hr15, hAmt0] at hst
              simpa [show (CODE_BASE + 40#64) + BitVec.signExtend 64 104#13 = CODE_BASE + 144#64 by decide] using hst)
            rw [hc10] at hc11; rw [hco10] at hco11
            obtain ⟨sF, hsF, hpF, hmF, hx10F, hx11F, hx12F, hcoF⟩ :=
              reject_run s11 hp11 hc11 (by rw [hr11, hr10, hr9]; exact hx1)
            have hPost : readOutWordsAt OUT_BASE sF.mem 4 = [b0, b1, b2, b3] := by
              rw [hmF, hm11, hm10, hm9]
              exact readOutWords_four s8.mem b0 b1 b2 b3
                (by simpa [getBal] using hOut8 0 (by decide))
                (by simpa [getBal] using hOut8 1 (by decide))
                (by simpa [getBal] using hOut8 2 (by decide))
                (by simpa [getBal] using hOut8 3 (by decide))
            refine ⟨8 + 3 + 4, sF, [],
              stepN_trans (stepN_trans hs8 (by rw [stepN_cons 2 s8 s9 hs9, stepN_cons 1 s9 s10 hs10, stepN_cons 0 s10 s11 hs11]; rfl)) hsF,
              hpF, ?_, by rw [hx12F]; decide,
              by simp [hx12F, readEffectsAt, rv64EffectsToCanon?], ?_, ?_⟩
            · rw [hcoF, hco11]; exact ⟨by decide, by decide, by decide, by decide⟩
            · dsimp only [standardFrame, List.length]; rw [hPost]; exact hInv
            · dsimp only [standardFrame, List.length]; rw [hPost]
              simp only [hx10F, show (1#64 == 0#64) = false from rfl, Bool.false_eq_true, ↓reduceIte, hx11F, wordToCanonVal]
              refine ⟨transferHandler, by simp [transferHandler], rfl,
                [("src", .u64 a0.toNat), ("dst", .u64 a1.toNat), ("amt", .u64 a2.toNat)], rfl,
                fun _ _ _ => rfl, ?_, rfl, rfl⟩
              intro hAcc
              unfold evalProp transferHandler at hAcc; rw [show CANON_EVAL_FUEL = 256 from rfl] at hAcc
              rcases (show a0.toNat = 0 ∨ a0.toNat = 1 ∨ a0.toNat = 2 ∨ a0.toNat = 3 by omega) with hs | hs | hs | hs <;>
                simp [wordsToStateEnv, wordToCanonVal, WrelaCore.Core.Canonical.evalExpr,
                  envLookup, evalBinOp, evalValEq, u64InRange, hAmt0, hs] at hAcc
          · have hAmtPos : 1 ≤ a2.toNat := by
              have : a2.toNat ≠ 0 := fun h => hAmt0 (BitVec.eq_of_toNat_eq h)
              omega
            obtain ⟨s11, hs11, hp11, hc11, hm11, hco11, hr11⟩ := mk_step_pc (by
              have hf : s10.code s10.pc = some (encode (.BEQ .x15 .x0 104#13)) := by
                rw [hc10, hp10]; exact fetch_at 10 (.BEQ .x15 .x0 104#13) rfl (by decide)
              have hst := step_BEQ s10 .x15 .x0 104#13 hf rfl (by rw [hp10]; intro _; decide)
              have hr15 : s10.getReg .x15 = a2 := by rw [hr10, hr9]; exact hx15
              have hBeq : (a2 == 0#64) = false := beq_false_of_ne hAmt0
              rw [hp10, hr15] at hst
              simpa [hBeq, show (CODE_BASE + 40#64) + 4#64 = CODE_BASE + 44#64 by decide] using hst)
            rw [hc10] at hc11; rw [hco10] at hco11
            obtain ⟨s12, hs12, hp12, hc12, hm12, hco12, hr12⟩ := mk_step_reg (by
              have hf : s11.code s11.pc = some (encode (.SLLI .x29 .x13 3#6)) := by
                rw [hc11, hp11]; exact fetch_at 11 (.SLLI .x29 .x13 3#6) rfl (by decide)
              have hst := step_SLLI s11 .x29 .x13 3#6 hf
              have hr13 : s11.getReg .x13 = a0 := by rw [hr11, hr10, hr9]; exact hx13
              rw [hp11, hr13, shl3_small a0 hSrc] at hst
              simpa [show (CODE_BASE + 44#64) + 4#64 = CODE_BASE + 48#64 by decide] using hst) (by decide)
            rw [hc11] at hc12; rw [hco11] at hco12
            obtain ⟨s13, hs13, hp13, hc13, hm13, hco13, hr13⟩ := mk_step_reg (by
              have hf : s12.code s12.pc = some (encode (.ADD .x29 .x16 .x29)) := by
                rw [hc12, hp12]; exact fetch_at 12 (.ADD .x29 .x16 .x29) rfl (by decide)
              have hst := step_ADD s12 .x29 .x16 .x29 hf
              have hr16 : s12.getReg .x16 = OUT_BASE := by rw [hr12, hr11, hr10, hr9]; exact hx16
              have hr29 : s12.getReg .x29 = BitVec.ofNat 64 (8 * a0.toNat) := by rw [hr12]; rfl
              rw [hp12, hr16, hr29] at hst
              simpa [show (CODE_BASE + 48#64) + 4#64 = CODE_BASE + 52#64 by decide] using hst) (by decide)
            rw [hc12] at hc13; rw [hco12] at hco13
            obtain ⟨s14, hs14, hp14, hc14, hm14, hco14, hr14⟩ := mk_step_reg (by
              have hf : s13.code s13.pc = some (encode (.LD .x30 .x29 0#12)) := by
                rw [hc13, hp13]; exact fetch_at 13 (.LD .x30 .x29 0#12) rfl (by decide)
              have hr29 : s13.getReg .x29 = OUT_BASE + BitVec.ofNat 64 (8 * a0.toNat) := by rw [hr13]; rfl
              have hst := step_LD s13 .x30 .x29 0#12 hf (by rw [hr29, add_zero_imm]; exact valid_out_slot a0.toNat hSrc)
              rw [hp13, hr29, add_zero_imm, hm13, hm12, hm11, hm10, hm9, hOut8 a0.toNat hSrc] at hst
              simpa [show (CODE_BASE + 52#64) + 4#64 = CODE_BASE + 56#64 by decide] using hst) (by decide)
            rw [hc13] at hc14; rw [hco13] at hco14
            by_cases hSuff : a2.toNat ≤ (getBal b0 b1 b2 b3 a0.toNat).toNat
            · have hUltF : BitVec.ult (getBal b0 b1 b2 b3 a0.toNat) a2 = false := by
                rw [BitVec.ult]; simp only [decide_eq_false_iff_not]; omega
              obtain ⟨s15, hs15, hp15, hc15, hm15, hco15, hr15⟩ := mk_step_pc (by
                have hf : s14.code s14.pc = some (encode (.BLTU .x30 .x15 88#13)) := by
                  rw [hc14, hp14]; exact fetch_at 14 (.BLTU .x30 .x15 88#13) rfl (by decide)
                have hst := step_BLTU s14 .x30 .x15 88#13 hf rfl (by rw [hp14]; intro _; decide)
                have hr30 : s14.getReg .x30 = getBal b0 b1 b2 b3 a0.toNat := by rw [hr14]; rfl
                have hr15v : s14.getReg .x15 = a2 := by rw [hr14, hr13, hr12, hr11, hr10, hr9]; exact hx15
                rw [hp14, hr30, hr15v, hUltF] at hst
                simpa [show (CODE_BASE + 56#64) + 4#64 = CODE_BASE + 60#64 by decide] using hst)
              rw [hc14] at hc15; rw [hco14] at hco15
              obtain ⟨s16, hs16, hp16, hc16, hm16, hco16, hr16⟩ := mk_step_reg (by
                have hf : s15.code s15.pc = some (encode (.SUB .x30 .x30 .x15)) := by
                  rw [hc15, hp15]; exact fetch_at 15 (.SUB .x30 .x30 .x15) rfl (by decide)
                have hst := step_SUB s15 .x30 .x30 .x15 hf
                have hr30 : s15.getReg .x30 = getBal b0 b1 b2 b3 a0.toNat := by rw [hr15, hr14]; rfl
                have hr15v : s15.getReg .x15 = a2 := by rw [hr15, hr14, hr13, hr12, hr11, hr10, hr9]; exact hx15
                rw [hp15, hr30, hr15v] at hst
                simpa [show (CODE_BASE + 60#64) + 4#64 = CODE_BASE + 64#64 by decide] using hst) (by decide)
              rw [hc15] at hc16; rw [hco15] at hco16
              let m17 := writeDword s16.mem (OUT_BASE + BitVec.ofNat 64 (8 * a0.toNat)) (getBal b0 b1 b2 b3 a0.toNat - a2)
              obtain ⟨s17, hs17, hp17, hc17, hm17, hco17, hr17⟩ := mk_step_mem (by
                have hf : s16.code s16.pc = some (encode (.SD .x29 .x30 0#12)) := by
                  rw [hc16, hp16]; exact fetch_at 16 (.SD .x29 .x30 0#12) rfl (by decide)
                have hr29 : s16.getReg .x29 = OUT_BASE + BitVec.ofNat 64 (8 * a0.toNat) := by rw [hr16, hr15, hr14, hr13]; rfl
                have hr30 : s16.getReg .x30 = getBal b0 b1 b2 b3 a0.toNat - a2 := by rw [hr16]; rfl
                have hst := step_SD s16 .x29 .x30 0#12 hf (by rw [hr29, add_zero_imm]; exact valid_out_slot a0.toNat hSrc)
                rw [hp16, hr29, hr30, add_zero_imm] at hst
                simpa [show (CODE_BASE + 64#64) + 4#64 = CODE_BASE + 68#64 by decide, m17] using hst)
              rw [hc16] at hc17; rw [hco16] at hco17
              obtain ⟨s18, hs18, hp18, hc18, hm18, hco18, hr18⟩ := mk_step_reg (by
                have hf : s17.code s17.pc = some (encode (.SLLI .x31 .x14 3#6)) := by
                  rw [hc17, hp17]; exact fetch_at 17 (.SLLI .x31 .x14 3#6) rfl (by decide)
                have hst := step_SLLI s17 .x31 .x14 3#6 hf
                have hr14v : s17.getReg .x14 = a1 := by rw [hr17, hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9]; exact hx14
                rw [hp17, hr14v, shl3_small a1 hDst] at hst
                simpa [show (CODE_BASE + 68#64) + 4#64 = CODE_BASE + 72#64 by decide] using hst) (by decide)
              rw [hc17] at hc18; rw [hco17] at hco18
              obtain ⟨s19, hs19, hp19, hc19, hm19, hco19, hr19⟩ := mk_step_reg (by
                have hf : s18.code s18.pc = some (encode (.ADD .x31 .x16 .x31)) := by
                  rw [hc18, hp18]; exact fetch_at 18 (.ADD .x31 .x16 .x31) rfl (by decide)
                have hst := step_ADD s18 .x31 .x16 .x31 hf
                have hr16v : s18.getReg .x16 = OUT_BASE := by rw [hr18, hr17, hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9]; exact hx16
                have hr31v : s18.getReg .x31 = BitVec.ofNat 64 (8 * a1.toNat) := by rw [hr18]; rfl
                rw [hp18, hr16v, hr31v] at hst
                simpa [show (CODE_BASE + 72#64) + 4#64 = CODE_BASE + 76#64 by decide] using hst) (by decide)
              rw [hc18] at hc19; rw [hco18] at hco19
              have hNeNat : a1.toNat ≠ a0.toNat := fun h => hEqSD (BitVec.eq_of_toNat_eq h.symm)
              have hDstRead : readDword s19.mem (OUT_BASE + BitVec.ofNat 64 (8 * a1.toNat)) = getBal b0 b1 b2 b3 a1.toNat := by
                rw [hm19, hm18, hm17]
                change readDword m17 (OUT_BASE + BitVec.ofNat 64 (8 * a1.toNat)) = getBal b0 b1 b2 b3 a1.toNat
                rw [readDword_out_after_out _ a1.toNat a0.toNat _ hDst hSrc hNeNat,
                    hm16, hm15, hm14, hm13, hm12, hm11, hm10, hm9, hOut8 a1.toNat hDst]
              obtain ⟨s20, hs20, hp20, hc20, hm20, hco20, hr20⟩ := mk_step_reg (by
                have hf : s19.code s19.pc = some (encode (.LD .x30 .x31 0#12)) := by
                  rw [hc19, hp19]; exact fetch_at 19 (.LD .x30 .x31 0#12) rfl (by decide)
                have hr31v : s19.getReg .x31 = OUT_BASE + BitVec.ofNat 64 (8 * a1.toNat) := by rw [hr19]; rfl
                have hst := step_LD s19 .x30 .x31 0#12 hf (by rw [hr31v, add_zero_imm]; exact valid_out_slot a1.toNat hDst)
                rw [hp19, hr31v, add_zero_imm, hDstRead] at hst
                simpa [show (CODE_BASE + 76#64) + 4#64 = CODE_BASE + 80#64 by decide] using hst) (by decide)
              rw [hc19] at hc20; rw [hco19] at hco20
              obtain ⟨s21, hs21, hp21, hc21, hm21, hco21, hr21⟩ := mk_step_reg (by
                have hf : s20.code s20.pc = some (encode (.ADD .x30 .x30 .x15)) := by
                  rw [hc20, hp20]; exact fetch_at 20 (.ADD .x30 .x30 .x15) rfl (by decide)
                have hst := step_ADD s20 .x30 .x30 .x15 hf
                have hr30v : s20.getReg .x30 = getBal b0 b1 b2 b3 a1.toNat := by rw [hr20]; rfl
                have hr15v : s20.getReg .x15 = a2 := by rw [hr20, hr19, hr18, hr17, hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9]; exact hx15
                rw [hp20, hr30v, hr15v] at hst
                simpa [show (CODE_BASE + 80#64) + 4#64 = CODE_BASE + 84#64 by decide] using hst) (by decide)
              rw [hc20] at hc21; rw [hco20] at hco21
              let m22 := writeDword s21.mem (OUT_BASE + BitVec.ofNat 64 (8 * a1.toNat)) (getBal b0 b1 b2 b3 a1.toNat + a2)
              obtain ⟨s22, hs22, hp22, hc22, hm22, hco22, hr22⟩ := mk_step_mem (by
                have hf : s21.code s21.pc = some (encode (.SD .x31 .x30 0#12)) := by
                  rw [hc21, hp21]; exact fetch_at 21 (.SD .x31 .x30 0#12) rfl (by decide)
                have hr31v : s21.getReg .x31 = OUT_BASE + BitVec.ofNat 64 (8 * a1.toNat) := by rw [hr21, hr20, hr19]; rfl
                have hr30v : s21.getReg .x30 = getBal b0 b1 b2 b3 a1.toNat + a2 := by rw [hr21]; rfl
                have hst := step_SD s21 .x31 .x30 0#12 hf (by rw [hr31v, add_zero_imm]; exact valid_out_slot a1.toNat hDst)
                rw [hp21, hr31v, hr30v, add_zero_imm] at hst
                simpa [show (CODE_BASE + 84#64) + 4#64 = CODE_BASE + 88#64 by decide, m22] using hst)
              rw [hc21] at hc22; rw [hco21] at hco22
              let m23 := writeDword m22 (EFFECT_BASE + BitVec.ofNat 64 (8 * 0)) 0#64
              obtain ⟨s23, hs23, hp23, hc23, hm23, hco23, hr23⟩ := mk_step_mem (by
                have hf : s22.code s22.pc = some (encode (.SD .x17 .x0 0#12)) := by
                  rw [hc22, hp22]; exact fetch_at 22 (.SD .x17 .x0 0#12) rfl (by decide)
                have hr17v : s22.getReg .x17 = EFFECT_BASE := by rw [hr22, hr21, hr20, hr19, hr18, hr17, hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9]; exact hx17
                have hA : EFFECT_BASE + BitVec.signExtend 64 0#12 = EFFECT_BASE + BitVec.ofNat 64 (8 * 0) := rfl
                have hst := step_SD s22 .x17 .x0 0#12 hf (by rw [hr17v, hA]; decide)
                rw [hp22, hr17v, MachineState.getReg_x0, hA, hm22] at hst
                simpa [show (CODE_BASE + 88#64) + 4#64 = CODE_BASE + 92#64 by decide, m23] using hst)
              rw [hc22] at hc23; rw [hco22] at hco23
              let m24 := writeDword m23 (EFFECT_BASE + BitVec.ofNat 64 (8 * 1)) a0
              obtain ⟨s24, hs24, hp24, hc24, hm24, hco24, hr24⟩ := mk_step_mem (by
                have hf : s23.code s23.pc = some (encode (.SD .x17 .x13 8#12)) := by
                  rw [hc23, hp23]; exact fetch_at 23 (.SD .x17 .x13 8#12) rfl (by decide)
                have hr17v : s23.getReg .x17 = EFFECT_BASE := by rw [hr23, hr22, hr21, hr20, hr19, hr18, hr17, hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9]; exact hx17
                have hr13v : s23.getReg .x13 = a0 := by rw [hr23, hr22, hr21, hr20, hr19, hr18, hr17, hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9]; exact hx13
                have hA : EFFECT_BASE + BitVec.signExtend 64 8#12 = EFFECT_BASE + BitVec.ofNat 64 (8 * 1) := rfl
                have hst := step_SD s23 .x17 .x13 8#12 hf (by rw [hr17v, hA]; decide)
                rw [hp23, hr17v, hr13v, hA, hm23] at hst
                simpa [show (CODE_BASE + 92#64) + 4#64 = CODE_BASE + 96#64 by decide, m24] using hst)
              rw [hc23] at hc24; rw [hco23] at hco24
              let m25 := writeDword m24 (EFFECT_BASE + BitVec.ofNat 64 (8 * 2)) a1
              obtain ⟨s25, hs25, hp25, hc25, hm25, hco25, hr25⟩ := mk_step_mem (by
                have hf : s24.code s24.pc = some (encode (.SD .x17 .x14 16#12)) := by
                  rw [hc24, hp24]; exact fetch_at 24 (.SD .x17 .x14 16#12) rfl (by decide)
                have hr17v : s24.getReg .x17 = EFFECT_BASE := by rw [hr24, hr23, hr22, hr21, hr20, hr19, hr18, hr17, hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9]; exact hx17
                have hr14v : s24.getReg .x14 = a1 := by rw [hr24, hr23, hr22, hr21, hr20, hr19, hr18, hr17, hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9]; exact hx14
                have hA : EFFECT_BASE + BitVec.signExtend 64 16#12 = EFFECT_BASE + BitVec.ofNat 64 (8 * 2) := rfl
                have hst := step_SD s24 .x17 .x14 16#12 hf (by rw [hr17v, hA]; decide)
                rw [hp24, hr17v, hr14v, hA, hm24] at hst
                simpa [show (CODE_BASE + 96#64) + 4#64 = CODE_BASE + 100#64 by decide, m25] using hst)
              rw [hc24] at hc25; rw [hco24] at hco25
              let m26 := writeDword m25 (EFFECT_BASE + BitVec.ofNat 64 (8 * 3)) a2
              obtain ⟨s26, hs26, hp26, hc26, hm26, hco26, hr26⟩ := mk_step_mem (by
                have hf : s25.code s25.pc = some (encode (.SD .x17 .x15 24#12)) := by
                  rw [hc25, hp25]; exact fetch_at 25 (.SD .x17 .x15 24#12) rfl (by decide)
                have hr17v : s25.getReg .x17 = EFFECT_BASE := by rw [hr25, hr24, hr23, hr22, hr21, hr20, hr19, hr18, hr17, hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9]; exact hx17
                have hr15v : s25.getReg .x15 = a2 := by rw [hr25, hr24, hr23, hr22, hr21, hr20, hr19, hr18, hr17, hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9]; exact hx15
                have hA : EFFECT_BASE + BitVec.signExtend 64 24#12 = EFFECT_BASE + BitVec.ofNat 64 (8 * 3) := rfl
                have hst := step_SD s25 .x17 .x15 24#12 hf (by rw [hr17v, hA]; decide)
                rw [hp25, hr17v, hr15v, hA, hm25] at hst
                simpa [show (CODE_BASE + 100#64) + 4#64 = CODE_BASE + 104#64 by decide, m26] using hst)
              rw [hc25] at hc26; rw [hco25] at hco26
              obtain ⟨s27, hs27, hp27, hc27, hm27, hco27, hr27⟩ := mk_step_reg (by
                have hf : s26.code s26.pc = some (encode (.ADDI .x10 .x0 0#12)) := by
                  rw [hc26, hp26]; exact fetch_at 26 (.ADDI .x10 .x0 0#12) rfl (by decide)
                have hst := step_ADDI s26 .x10 .x0 0#12 hf
                rw [hp26] at hst
                simpa [show (CODE_BASE + 104#64) + 4#64 = CODE_BASE + 108#64 by decide,
                       show s26.getReg .x0 + BitVec.signExtend 64 0#12 = 0#64 by simp] using hst) (by decide)
              rw [hc26] at hc27; rw [hco26] at hco27
              obtain ⟨s28, hs28, hp28, hc28, hm28, hco28, hr28⟩ := mk_step_reg (by
                have hf : s27.code s27.pc = some (encode (.ADDI .x11 .x15 0#12)) := by
                  rw [hc27, hp27]; exact fetch_at 27 (.ADDI .x11 .x15 0#12) rfl (by decide)
                have hr15v : s27.getReg .x15 = a2 := by rw [hr27, hr26, hr25, hr24, hr23, hr22, hr21, hr20, hr19, hr18, hr17, hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9]; exact hx15
                have hst := step_ADDI s27 .x11 .x15 0#12 hf
                rw [hp27, hr15v, add_zero_imm] at hst
                simpa [show (CODE_BASE + 108#64) + 4#64 = CODE_BASE + 112#64 by decide] using hst) (by decide)
              rw [hc27] at hc28; rw [hco27] at hco28
              obtain ⟨s29, hs29, hp29, hc29, hm29, hco29, hr29⟩ := mk_step_reg (by
                have hf : s28.code s28.pc = some (encode (.ADDI .x12 .x0 1#12)) := by
                  rw [hc28, hp28]; exact fetch_at 28 (.ADDI .x12 .x0 1#12) rfl (by decide)
                have hst := step_ADDI s28 .x12 .x0 1#12 hf
                rw [hp28] at hst
                simpa [show (CODE_BASE + 112#64) + 4#64 = CODE_BASE + 116#64 by decide,
                       show s28.getReg .x0 + BitVec.signExtend 64 1#12 = 1#64 by simp] using hst) (by decide)
              rw [hc28] at hc29; rw [hco28] at hco29
              obtain ⟨sF, hsF, hpF, _, hmF, hcoF, hrF⟩ := mk_step_ret (by
                have hf : s29.code s29.pc = some (encode (.JALR .x0 .x1 0#12)) := by
                  rw [hc29, hp29]; exact fetch_at 29 (.JALR .x0 .x1 0#12) rfl (by decide)
                have hx1v : s29.getReg .x1 = HALT_ADDR := by rw [hr29, hr28, hr27, hr26, hr25, hr24, hr23, hr22, hr21, hr20, hr19, hr18, hr17, hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9]; exact hx1
                have hst := step_JALR s29 .x0 .x1 0#12 hf (by rw [hx1v]; decide)
                rw [hx1v] at hst
                simpa [show (HALT_ADDR + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64 = HALT_ADDR by decide] using hst)
              rw [hco29] at hcoF
              have hm22_eq : s22.mem = writeDword (writeDword s8.mem (OUT_BASE + BitVec.ofNat 64 (8 * a0.toNat)) (getBal b0 b1 b2 b3 a0.toNat - a2)) (OUT_BASE + BitVec.ofNat 64 (8 * a1.toNat)) (getBal b0 b1 b2 b3 a1.toNat + a2) := by
                rw [hm22]
                change writeDword s21.mem _ _ = _
                rw [hm21, hm20, hm19, hm18, hm17]
                change writeDword (writeDword s16.mem _ _) _ _ = _
                rw [hm16, hm15, hm14, hm13, hm12, hm11, hm10, hm9]
              have hOutSlot : ∀ k, k < 4 →
                  readDword sF.mem (OUT_BASE + BitVec.ofNat 64 (8 * k)) =
                  if a0.toNat == k then getBal b0 b1 b2 b3 k - a2
                  else if a1.toNat == k then getBal b0 b1 b2 b3 k + a2
                  else getBal b0 b1 b2 b3 k := by
                intro k hk
                rw [hmF, hm29, hm28, hm27, hm26]
                change readDword m26 (OUT_BASE + BitVec.ofNat 64 (8 * k)) = _
                rw [readDword_out_after_eff _ k 3 a2 hk (by decide),
                    readDword_out_after_eff _ k 2 a1 hk (by decide),
                    readDword_out_after_eff _ k 1 a0 hk (by decide),
                    readDword_out_after_eff _ k 0 0#64 hk (by decide)]
                have hm22_rw : m22 = writeDword (writeDword s8.mem (OUT_BASE + BitVec.ofNat 64 (8 * a0.toNat)) (getBal b0 b1 b2 b3 a0.toNat - a2)) (OUT_BASE + BitVec.ofNat 64 (8 * a1.toNat)) (getBal b0 b1 b2 b3 a1.toNat + a2) :=
                  hm22.symm.trans hm22_eq
                rw [hm22_rw]
                by_cases hkDst : a1.toNat = k
                · have hkSrc : a0.toNat ≠ k := fun h => hEqSD (BitVec.eq_of_toNat_eq (h.trans hkDst.symm))
                  simp only [beq_false_of_ne hkSrc, beq_iff_eq, hkDst, ↓reduceIte, Bool.false_eq_true]
                  exact WrelaCore.Isa.Rv64.readDword_writeDword_same _ _ _
                · rw [readDword_out_after_out _ k a1.toNat _ hk hDst (Ne.symm hkDst)]
                  by_cases hkSrc : a0.toNat = k
                  · simp only [hkSrc, beq_self_eq_true, ↓reduceIte]
                    exact WrelaCore.Isa.Rv64.readDword_writeDword_same _ _ _
                  · simp only [beq_false_of_ne hkSrc, beq_false_of_ne hkDst, Bool.false_eq_true, ↓reduceIte]
                    rw [readDword_out_after_out _ k a0.toNat _ hk hSrc (Ne.symm hkSrc), hOut8 k hk]
              let v0 := if a0.toNat == 0 then b0 - a2 else if a1.toNat == 0 then b0 + a2 else b0
              let v1 := if a0.toNat == 1 then b1 - a2 else if a1.toNat == 1 then b1 + a2 else b1
              let v2 := if a0.toNat == 2 then b2 - a2 else if a1.toNat == 2 then b2 + a2 else b2
              let v3 := if a0.toNat == 3 then b3 - a2 else if a1.toNat == 3 then b3 + a2 else b3
              have hPost : readOutWordsAt OUT_BASE sF.mem 4 = [v0, v1, v2, v3] :=
                readOutWords_four sF.mem v0 v1 v2 v3
                  (by simpa [getBal, v0] using hOutSlot 0 (by decide))
                  (by simpa [getBal, v1] using hOutSlot 1 (by decide))
                  (by simpa [getBal, v2] using hOutSlot 2 (by decide))
                  (by simpa [getBal, v3] using hOutSlot 3 (by decide))
              have hEffMem : readEffectsAt EFFECT_BASE sF.mem 1 = [{ tag := 0#64, arg0 := a0, arg1 := a1, arg2 := a2 }] := by
                unfold readEffectsAt
                simp only [List.range, List.range.loop, List.map, hmF, hm29, hm28, hm27, hm26]
                have h0 : readDword m26 (EFFECT_BASE + BitVec.ofNat 64 (0 * 32)) = 0#64 := by
                  rw [show EFFECT_BASE + BitVec.ofNat 64 (0 * 32) = EFFECT_BASE + BitVec.ofNat 64 (8 * 0) from rfl]
                  rw [readDword_eff_after_eff _ 0 3 a2 (by decide) (by decide) (by decide),
                      readDword_eff_after_eff _ 0 2 a1 (by decide) (by decide) (by decide),
                      readDword_eff_after_eff _ 0 1 a0 (by decide) (by decide) (by decide),
                      WrelaCore.Isa.Rv64.readDword_writeDword_same]
                have h1 : readDword m26 (EFFECT_BASE + BitVec.ofNat 64 (0 * 32) + 8#64) = a0 := by
                  rw [show EFFECT_BASE + BitVec.ofNat 64 (0 * 32) + 8#64 = EFFECT_BASE + BitVec.ofNat 64 (8 * 1) from rfl]
                  rw [readDword_eff_after_eff _ 1 3 a2 (by decide) (by decide) (by decide),
                      readDword_eff_after_eff _ 1 2 a1 (by decide) (by decide) (by decide),
                      WrelaCore.Isa.Rv64.readDword_writeDword_same]
                have h2 : readDword m26 (EFFECT_BASE + BitVec.ofNat 64 (0 * 32) + 16#64) = a1 := by
                  rw [show EFFECT_BASE + BitVec.ofNat 64 (0 * 32) + 16#64 = EFFECT_BASE + BitVec.ofNat 64 (8 * 2) from rfl]
                  rw [readDword_eff_after_eff _ 2 3 a2 (by decide) (by decide) (by decide),
                      WrelaCore.Isa.Rv64.readDword_writeDword_same]
                have h3 : readDword m26 (EFFECT_BASE + BitVec.ofNat 64 (0 * 32) + 24#64) = a2 := by
                  rw [show EFFECT_BASE + BitVec.ofNat 64 (0 * 32) + 24#64 = EFFECT_BASE + BitVec.ofNat 64 (8 * 3) from rfl]
                  exact WrelaCore.Isa.Rv64.readDword_writeDword_same _ _ _
                change [({ tag := readDword m26 (EFFECT_BASE + BitVec.ofNat 64 (0 * 32)),
                           arg0 := readDword m26 (EFFECT_BASE + BitVec.ofNat 64 (0 * 32) + 8#64),
                           arg1 := readDword m26 (EFFECT_BASE + BitVec.ofNat 64 (0 * 32) + 16#64),
                           arg2 := readDword m26 (EFFECT_BASE + BitVec.ofNat 64 (0 * 32) + 24#64) } : EffectRecord)] = _
                rw [h0, h1, h2, h3]
              have hEns := transfer_ensure_ok b0 b1 b2 b3 a0 a1 a2 hSum hSrc hDst hEqSD hSuff
              have hv0n : v0.toNat = if a0.toNat == 0 then (b0 - a2).toNat else if a1.toNat == 0 then (b0 + a2).toNat else b0.toNat := by
                change (if a0.toNat == 0 then b0 - a2 else if a1.toNat == 0 then b0 + a2 else b0).toNat = _
                split
                · rfl
                · split <;> rfl
              have hv1n : v1.toNat = if a0.toNat == 1 then (b1 - a2).toNat else if a1.toNat == 1 then (b1 + a2).toNat else b1.toNat := by
                change (if a0.toNat == 1 then b1 - a2 else if a1.toNat == 1 then b1 + a2 else b1).toNat = _
                split
                · rfl
                · split <;> rfl
              have hv2n : v2.toNat = if a0.toNat == 2 then (b2 - a2).toNat else if a1.toNat == 2 then (b2 + a2).toNat else b2.toNat := by
                change (if a0.toNat == 2 then b2 - a2 else if a1.toNat == 2 then b2 + a2 else b2).toNat = _
                split
                · rfl
                · split <;> rfl
              have hv3n : v3.toNat = if a0.toNat == 3 then (b3 - a2).toNat else if a1.toNat == 3 then (b3 + a2).toNat else b3.toNat := by
                change (if a0.toNat == 3 then b3 - a2 else if a1.toNat == 3 then b3 + a2 else b3).toNat = _
                split
                · rfl
                · split <;> rfl
              have hNewSum : v0.toNat + v1.toNat + v2.toNat + v3.toNat = 4000 := by
                rw [hv0n, hv1n, hv2n, hv3n]; exact hEns.1
              have hx10F : sF.getReg .x10 = 0#64 := by rw [hrF, hr29, hr28, hr27]; rfl
              have hx11F : sF.getReg .x11 = a2 := by rw [hrF, hr29, hr28]; rfl
              have hx12F : sF.getReg .x12 = 1#64 := by rw [hrF, hr29]; rfl
              have hStep22 : stepN 22 s8 = some sF := by
                rw [stepN_cons 21 s8 s9 hs9, stepN_cons 20 s9 s10 hs10, stepN_cons 19 s10 s11 hs11,
                    stepN_cons 18 s11 s12 hs12, stepN_cons 17 s12 s13 hs13, stepN_cons 16 s13 s14 hs14,
                    stepN_cons 15 s14 s15 hs15, stepN_cons 14 s15 s16 hs16, stepN_cons 13 s16 s17 hs17,
                    stepN_cons 12 s17 s18 hs18, stepN_cons 11 s18 s19 hs19, stepN_cons 10 s19 s20 hs20,
                    stepN_cons 9 s20 s21 hs21, stepN_cons 8 s21 s22 hs22, stepN_cons 7 s22 s23 hs23,
                    stepN_cons 6 s23 s24 hs24, stepN_cons 5 s24 s25 hs25, stepN_cons 4 s25 s26 hs26,
                    stepN_cons 3 s26 s27 hs27, stepN_cons 2 s27 s28 hs28, stepN_cons 1 s28 s29 hs29,
                    stepN_cons 0 s29 sF hsF]; rfl
              refine ⟨8 + 22, sF, [("transferred", [.u64 a0.toNat, .u64 a1.toNat, .u64 a2.toNat])],
                stepN_trans hs8 hStep22, hpF, ?_, by rw [hx12F]; decide, ?_, ?_, ?_⟩
              · rw [hcoF]; exact ⟨by decide, by decide, by decide, by decide⟩
              · dsimp only [standardFrame]; rw [hx12F]
                change rv64EffectsToCanon? _ (readEffectsAt EFFECT_BASE sF.mem 1) = _
                rw [hEffMem]; rfl
              · dsimp only [standardFrame, List.length]; rw [hPost]
                intro inv hMem; simp only [List.mem_singleton] at hMem; subst hMem
                exact inv_make v0.toNat v1.toNat v2.toNat v3.toNat hNewSum
              · dsimp only [standardFrame, List.length]; rw [hPost]
                simp only [hx10F, beq_self_eq_true, ↓reduceIte, hx11F, wordToCanonVal]
                refine ⟨transferHandler, by simp [transferHandler], rfl,
                  [("src", .u64 a0.toNat), ("dst", .u64 a1.toNat), ("amt", .u64 a2.toNat)], rfl,
                  ?_, ?_, ?_, ?_, ?_⟩
                · intro f hf hNotCh; simp at hf hNotCh
                  rcases hf with rfl | rfl | rfl | rfl <;> simp at hNotCh
                · unfold evalProp transferHandler; rw [show CANON_EVAL_FUEL = 256 from rfl]
                  have hNeNat : a0.toNat ≠ a1.toNat := fun h => hEqSD (BitVec.eq_of_toNat_eq h)
                  rcases (show a0.toNat = 0 ∨ a0.toNat = 1 ∨ a0.toNat = 2 ∨ a0.toNat = 3 by omega) with hs | hs | hs | hs <;>
                    (simp only [getBal, hs, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hSuff
                     simp [wordsToStateEnv, wordToCanonVal, WrelaCore.Core.Canonical.evalExpr,
                       envLookup, evalBinOp, evalValEq, u64InRange, hs, hAmtPos, hSuff]
                     omega)
                · rfl
                · change evalProp
                    [("bal0", .u64 b0.toNat), ("bal1", .u64 b1.toNat), ("bal2", .u64 b2.toNat), ("bal3", .u64 b3.toNat)]
                    (envBind ([("src", .u64 a0.toNat), ("dst", .u64 a1.toNat), ("amt", .u64 a2.toNat)] ++
                      [("bal0", .u64 b0.toNat), ("bal1", .u64 b1.toNat), ("bal2", .u64 b2.toNat), ("bal3", .u64 b3.toNat)])
                      "result" (.u64 a2.toNat))
                    [("bal0", .u64 v0.toNat), ("bal1", .u64 v1.toNat), ("bal2", .u64 v2.toNat), ("bal3", .u64 v3.toNat)]
                    transferHandler.ensure
                  rw [hv0n, hv1n, hv2n, hv3n]
                  exact hEns.2
                · intro ce hce; simp only [List.mem_singleton] at hce; subst hce
                  exact ⟨.u64 4000, conserve_eval b0.toNat b1.toNat b2.toNat b3.toNat hSum,
                    conserve_eval v0.toNat v1.toNat v2.toNat v3.toNat hNewSum⟩
            · have hUltT : BitVec.ult (getBal b0 b1 b2 b3 a0.toNat) a2 = true := by
                rw [BitVec.ult]; simp only [decide_eq_true_eq]; omega
              obtain ⟨s15, hs15, hp15, hc15, hm15, hco15, hr15⟩ := mk_step_pc (by
                have hf : s14.code s14.pc = some (encode (.BLTU .x30 .x15 88#13)) := by
                  rw [hc14, hp14]; exact fetch_at 14 (.BLTU .x30 .x15 88#13) rfl (by decide)
                have hst := step_BLTU s14 .x30 .x15 88#13 hf rfl (by rw [hp14]; intro _; decide)
                have hr30 : s14.getReg .x30 = getBal b0 b1 b2 b3 a0.toNat := by rw [hr14]; rfl
                have hr15v : s14.getReg .x15 = a2 := by rw [hr14, hr13, hr12, hr11, hr10, hr9]; exact hx15
                rw [hp14, hr30, hr15v, hUltT] at hst
                simpa [show (CODE_BASE + 56#64) + BitVec.signExtend 64 88#13 = CODE_BASE + 144#64 by decide] using hst)
              rw [hc14] at hc15; rw [hco14] at hco15
              obtain ⟨sF, hsF, hpF, hmF, hx10F, hx11F, hx12F, hcoF⟩ :=
                reject_run s15 hp15 hc15 (by rw [hr15, hr14, hr13, hr12, hr11, hr10, hr9]; exact hx1)
              have hPost : readOutWordsAt OUT_BASE sF.mem 4 = [b0, b1, b2, b3] := by
                rw [hmF, hm15, hm14, hm13, hm12, hm11, hm10, hm9]
                exact readOutWords_four s8.mem b0 b1 b2 b3
                  (by simpa [getBal] using hOut8 0 (by decide))
                  (by simpa [getBal] using hOut8 1 (by decide))
                  (by simpa [getBal] using hOut8 2 (by decide))
                  (by simpa [getBal] using hOut8 3 (by decide))
              have hStep7 : stepN 7 s8 = some s15 := by
                rw [stepN_cons 6 s8 s9 hs9, stepN_cons 5 s9 s10 hs10, stepN_cons 4 s10 s11 hs11,
                    stepN_cons 3 s11 s12 hs12, stepN_cons 2 s12 s13 hs13, stepN_cons 1 s13 s14 hs14,
                    stepN_cons 0 s14 s15 hs15]; rfl
              refine ⟨8 + 7 + 4, sF, [], stepN_trans (stepN_trans hs8 hStep7) hsF, hpF,
                ?_, by rw [hx12F]; decide,
                by simp [hx12F, readEffectsAt, rv64EffectsToCanon?], ?_, ?_⟩
              · rw [hcoF, hco15]; exact ⟨by decide, by decide, by decide, by decide⟩
              · dsimp only [standardFrame, List.length]; rw [hPost]; exact hInv
              · dsimp only [standardFrame, List.length]; rw [hPost]
                simp only [hx10F, show (1#64 == 0#64) = false from rfl, Bool.false_eq_true, ↓reduceIte, hx11F, wordToCanonVal]
                refine ⟨transferHandler, by simp [transferHandler], rfl,
                  [("src", .u64 a0.toNat), ("dst", .u64 a1.toNat), ("amt", .u64 a2.toNat)], rfl,
                  fun _ _ _ => rfl, ?_, rfl, rfl⟩
                intro hAcc
                unfold evalProp transferHandler at hAcc; rw [show CANON_EVAL_FUEL = 256 from rfl] at hAcc
                rcases (show a0.toNat = 0 ∨ a0.toNat = 1 ∨ a0.toNat = 2 ∨ a0.toNat = 3 by omega) with hs | hs | hs | hs <;>
                  (simp only [getBal, hs, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hSuff
                   simp [wordsToStateEnv, wordToCanonVal, WrelaCore.Core.Canonical.evalExpr,
                     envLookup, evalBinOp, evalValEq, u64InRange, hs] at hAcc
                   omega)
      · -- hIdx = 1: balance(acct=a0)
        have hAcct : a0.toNat < 4 := by
          rcases hDom with ⟨h', hh', hNm, pEnv, hpEnv, hDomE⟩
          simp at hh' hNm
          rcases hh' with rfl | rfl
          · simp at hNm
          · have hpEq : pEnv = [("acct", .u64 a0.toNat)] := by
              simp [bindParams, wordToCanonVal] at hpEnv; exact hpEnv.symm
            subst hpEq
            unfold evalProp at hDomE; rw [show CANON_EVAL_FUEL = 256 from rfl] at hDomE
            simp [wordsToStateEnv, wordToCanonVal, WrelaCore.Core.Canonical.evalExpr,
              envLookup, evalBinOp, u64InRange] at hDomE
            exact hDomE
        obtain ⟨s9, hs9, hp9, hc9, hm9, hco9, hr9⟩ := mk_step_pc (by
          have hf : s8.code s8.pc = some (encode (.BNE .x12 .x0 88#13)) := by
            rw [hc8, hp8]; exact fetch_at 8 (.BNE .x12 .x0 88#13) rfl (by decide)
          have hst := step_BNE s8 .x12 .x0 88#13 hf rfl (by rw [hp8]; intro _; decide)
          rw [hp8, hx12] at hst
          simpa [show (CODE_BASE + 32#64) + BitVec.signExtend 64 88#13 = CODE_BASE + 120#64 by decide] using hst)
        rw [hc8] at hc9; rw [hco8] at hco9
        obtain ⟨s10, hs10, hp10, hc10, hm10, hco10, hr10⟩ := mk_step_reg (by
          have hf : s9.code s9.pc = some (encode (.SLLI .x29 .x13 3#6)) := by
            rw [hc9, hp9]; exact fetch_at 30 (.SLLI .x29 .x13 3#6) rfl (by decide)
          have hst := step_SLLI s9 .x29 .x13 3#6 hf
          have hr13 : s9.getReg .x13 = a0 := by rw [hr9]; exact hx13
          rw [hp9, hr13, shl3_small a0 hAcct] at hst
          simpa [show (CODE_BASE + 120#64) + 4#64 = CODE_BASE + 124#64 by decide] using hst) (by decide)
        rw [hc9] at hc10; rw [hco9] at hco10
        obtain ⟨s11, hs11, hp11, hc11, hm11, hco11, hr11⟩ := mk_step_reg (by
          have hf : s10.code s10.pc = some (encode (.ADD .x29 .x10 .x29)) := by
            rw [hc10, hp10]; exact fetch_at 31 (.ADD .x29 .x10 .x29) rfl (by decide)
          have hst := step_ADD s10 .x29 .x10 .x29 hf
          have hr10v : s10.getReg .x10 = IN_BASE := by rw [hr10, hr9]; exact hx10
          have hr29v : s10.getReg .x29 = BitVec.ofNat 64 (8 * a0.toNat) := by rw [hr10]; rfl
          rw [hp10, hr10v, hr29v] at hst
          simpa [show (CODE_BASE + 124#64) + 4#64 = CODE_BASE + 128#64 by decide] using hst) (by decide)
        rw [hc10] at hc11; rw [hco10] at hco11
        obtain ⟨s12, hs12, hp12, hc12, hm12, hco12, hr12⟩ := mk_step_reg (by
          have hf : s11.code s11.pc = some (encode (.LD .x11 .x29 0#12)) := by
            rw [hc11, hp11]; exact fetch_at 32 (.LD .x11 .x29 0#12) rfl (by decide)
          have hr29v : s11.getReg .x29 = IN_BASE + BitVec.ofNat 64 (8 * a0.toNat) := by rw [hr11]; rfl
          have hst := step_LD s11 .x11 .x29 0#12 hf (by rw [hr29v, add_zero_imm]; exact valid_in_slot a0.toNat hAcct)
          rw [hp11, hr29v, add_zero_imm, hm11, hm10, hm9, hIn8 a0.toNat hAcct] at hst
          simpa [show (CODE_BASE + 128#64) + 4#64 = CODE_BASE + 132#64 by decide] using hst) (by decide)
        rw [hc11] at hc12; rw [hco11] at hco12
        obtain ⟨s13, hs13, hp13, hc13, hm13, hco13, hr13⟩ := mk_step_reg (by
          have hf : s12.code s12.pc = some (encode (.ADDI .x10 .x0 0#12)) := by
            rw [hc12, hp12]; exact fetch_at 33 (.ADDI .x10 .x0 0#12) rfl (by decide)
          have hst := step_ADDI s12 .x10 .x0 0#12 hf
          rw [hp12] at hst
          simpa [show (CODE_BASE + 132#64) + 4#64 = CODE_BASE + 136#64 by decide,
                 show s12.getReg .x0 + BitVec.signExtend 64 0#12 = 0#64 by simp] using hst) (by decide)
        rw [hc12] at hc13; rw [hco12] at hco13
        obtain ⟨s14, hs14, hp14, hc14, hm14, hco14, hr14⟩ := mk_step_reg (by
          have hf : s13.code s13.pc = some (encode (.ADDI .x12 .x0 0#12)) := by
            rw [hc13, hp13]; exact fetch_at 34 (.ADDI .x12 .x0 0#12) rfl (by decide)
          have hst := step_ADDI s13 .x12 .x0 0#12 hf
          rw [hp13] at hst
          simpa [show (CODE_BASE + 136#64) + 4#64 = CODE_BASE + 140#64 by decide,
                 show s13.getReg .x0 + BitVec.signExtend 64 0#12 = 0#64 by simp] using hst) (by decide)
        rw [hc13] at hc14; rw [hco13] at hco14
        obtain ⟨sF, hsF, hpF, _, hmF, hcoF, hrF⟩ := mk_step_ret (by
          have hf : s14.code s14.pc = some (encode (.JALR .x0 .x1 0#12)) := by
            rw [hc14, hp14]; exact fetch_at 35 (.JALR .x0 .x1 0#12) rfl (by decide)
          have hx1v : s14.getReg .x1 = HALT_ADDR := by rw [hr14, hr13, hr12, hr11, hr10, hr9]; exact hx1
          have hst := step_JALR s14 .x0 .x1 0#12 hf (by rw [hx1v]; decide)
          rw [hx1v] at hst
          simpa [show (HALT_ADDR + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64 = HALT_ADDR by decide] using hst)
        rw [hco14] at hcoF
        have hPost : readOutWordsAt OUT_BASE sF.mem 4 = [b0, b1, b2, b3] := by
          rw [hmF, hm14, hm13, hm12, hm11, hm10, hm9]
          exact readOutWords_four s8.mem b0 b1 b2 b3
            (by simpa [getBal] using hOut8 0 (by decide))
            (by simpa [getBal] using hOut8 1 (by decide))
            (by simpa [getBal] using hOut8 2 (by decide))
            (by simpa [getBal] using hOut8 3 (by decide))
        have hx10F : sF.getReg .x10 = 0#64 := by rw [hrF, hr14, hr13]; rfl
        have hx11F : sF.getReg .x11 = getBal b0 b1 b2 b3 a0.toNat := by rw [hrF, hr14, hr13, hr12]; rfl
        have hx12F : sF.getReg .x12 = 0#64 := by rw [hrF, hr14]; rfl
        have hStep7 : stepN 7 s8 = some sF := by
          rw [stepN_cons 6 s8 s9 hs9, stepN_cons 5 s9 s10 hs10, stepN_cons 4 s10 s11 hs11,
              stepN_cons 3 s11 s12 hs12, stepN_cons 2 s12 s13 hs13, stepN_cons 1 s13 s14 hs14,
              stepN_cons 0 s14 sF hsF]; rfl
        refine ⟨8 + 7, sF, [], stepN_trans hs8 hStep7, hpF, ?_, by rw [hx12F]; decide,
          by simp [hx12F, readEffectsAt, rv64EffectsToCanon?], ?_, ?_⟩
        · rw [hcoF]; exact ⟨by decide, by decide, by decide, by decide⟩
        · dsimp only [standardFrame, List.length]; rw [hPost]; exact hInv
        · dsimp only [standardFrame, List.length]; rw [hPost]
          simp only [hx10F, beq_self_eq_true, ↓reduceIte, hx11F, wordToCanonVal]
          refine ⟨balanceHandler, by simp [balanceHandler], rfl, [("acct", .u64 a0.toNat)], rfl,
            fun _ _ _ => rfl, rfl, rfl, ?_, ?_⟩
          · unfold evalProp balanceHandler; rw [show CANON_EVAL_FUEL = 256 from rfl]
            rcases (show a0.toNat = 0 ∨ a0.toNat = 1 ∨ a0.toNat = 2 ∨ a0.toNat = 3 by omega) with ha | ha | ha | ha <;>
              simp [wordsToStateEnv, wordToCanonVal, WrelaCore.Core.Canonical.evalExpr,
                envLookup, envBind, evalBinOp, evalValEq, u64InRange, getBal, ha]
          · intro ce hce; simp only [List.mem_singleton] at hce; subst hce
            exact ⟨.u64 4000, conserve_eval b0.toNat b1.toNat b2.toNat b3.toNat hSum,
              conserve_eval b0.toNat b1.toNat b2.toNat b3.toNat hSum⟩

theorem candidate_budget_ok_aux :
    WrelaCore.Core.Canonical.WithinBudgetRv64 canonicalBehavior canonicalDeploy
      candidateWords candidateCostBound 4 4 := by
  refine ⟨rfl, by decide, rfl, by decide, ⟨by decide, by decide, by decide, by decide⟩,
          by decide, by decide, by decide, by decide, by decide,
          fun h hh => by simp at hh; rcases hh with rfl | rfl <;> decide, ?_, ?_⟩
  · intro n _ _
    simp [CostBound.totalSteps, CostBound.eval, CostVec.total, AxisBound.eval,
          CanonStepBudget.toAxisBound, ceilDiv, canonicalDeploy, candidateCostBound]
  · intro kv hkv
    cases hkv

theorem spec_non_vacuous_aux :
    WrelaCore.Core.Canonical.NonVacuous canonicalBehavior := by
  let s0 : CanonEnv := [("bal0", .u64 1000), ("bal1", .u64 1000), ("bal2", .u64 1000), ("bal3", .u64 1000)]
  let s1 : CanonEnv := [("bal0", .u64 750), ("bal1", .u64 1250), ("bal2", .u64 1000), ("bal3", .u64 1000)]
  have hInit : (toTransitionContract canonicalBehavior).init s0 := by
    refine ⟨rfl, fun sf hsf => ?_⟩
    simp at hsf
    rcases hsf with rfl | rfl | rfl | rfl <;> exact ⟨.u64 1000, rfl, rfl⟩
  have hReach0 : Reachable (toTransitionContract canonicalBehavior) s0 :=
    ⟨s0, hInit, ReachableFrom.refl s0⟩
  have hDomOk : (toTransitionContract canonicalBehavior).dom s0 ("transfer", [.u64 0, .u64 1, .u64 250]) :=
    ⟨transferHandler, by simp [transferHandler], rfl, [("src", .u64 0), ("dst", .u64 1), ("amt", .u64 250)], rfl, rfl⟩
  have hAccOk : (toTransitionContract canonicalBehavior).accept s0 ("transfer", [.u64 0, .u64 1, .u64 250]) :=
    ⟨transferHandler, by simp [transferHandler], rfl, [("src", .u64 0), ("dst", .u64 1), ("amt", .u64 250)], rfl, rfl⟩
  have hStepOk : (toTransitionContract canonicalBehavior).step s0 ("transfer", [.u64 0, .u64 1, .u64 250])
      s1 (.ok (.u64 250)) [("transferred", [.u64 0, .u64 1, .u64 250])] := by
    refine ⟨transferHandler, by simp [transferHandler], rfl, [("src", .u64 0), ("dst", .u64 1), ("amt", .u64 250)], rfl, ?_, rfl, rfl, ?_, ?_⟩
    · intro sf hsf hNot; simp at hsf hNot
      rcases hsf with rfl | rfl | rfl | rfl <;> simp at hNot
    · exact (transfer_ensure_ok 1000#64 1000#64 1000#64 1000#64 0#64 1#64 250#64 rfl (by decide) (by decide) (by decide) (by decide)).2
    · intro ce hce; simp only [List.mem_singleton] at hce; subst hce
      exact ⟨.u64 4000, conserve_eval 1000 1000 1000 1000 rfl, conserve_eval 750 1250 1000 1000 rfl⟩
  have hDomRej : (toTransitionContract canonicalBehavior).dom s0 ("transfer", [.u64 0, .u64 0, .u64 1]) :=
    ⟨transferHandler, by simp [transferHandler], rfl, [("src", .u64 0), ("dst", .u64 0), ("amt", .u64 1)], rfl, rfl⟩
  have hNotAccRej : ¬ (toTransitionContract canonicalBehavior).accept s0 ("transfer", [.u64 0, .u64 0, .u64 1]) := by
    rintro ⟨h', hh', hNm, pEnv, hpEnv, hAccE⟩
    simp at hh' hNm
    rcases hh' with rfl | rfl
    · have hpEq : pEnv = [("src", .u64 0), ("dst", .u64 0), ("amt", .u64 1)] := by
        simp [bindParams] at hpEnv; exact hpEnv.symm
      subst hpEq; cases hAccE
    · simp at hNm
  have hStepRej : (toTransitionContract canonicalBehavior).step s0 ("transfer", [.u64 0, .u64 0, .u64 1])
      s0 (.reject (.u64 1)) [] := by
    refine ⟨transferHandler, by simp [transferHandler], rfl, [("src", .u64 0), ("dst", .u64 0), ("amt", .u64 1)], rfl,
      fun _ _ _ => rfl, ?_, rfl, rfl⟩
    intro hAccE; cases hAccE
  refine ⟨⟨s0, hInit⟩,
    ⟨s0, ("transfer", [.u64 0, .u64 1, .u64 250]), s1, .u64 250, [("transferred", [.u64 0, .u64 1, .u64 250])],
      hReach0, hDomOk, hAccOk, hStepOk⟩,
    fun _ => ⟨s0, ("transfer", [.u64 0, .u64 0, .u64 1]), s0, .u64 1, [],
      hReach0, hDomRej, hNotAccRej, hStepRej⟩⟩

end FundedLedgerProof

theorem candidate_total_correct :
  WrelaCore.Core.Canonical.TotalCorrectRv64 WrelaCore.Constitution.standardFrame canonicalBehavior candidateWords candidateCostBound :=
  candidate_total_correct_aux

theorem candidate_budget_ok :
  WrelaCore.Core.Canonical.WithinBudgetRv64 canonicalBehavior canonicalDeploy candidateWords candidateCostBound 4 4 :=
  candidate_budget_ok_aux

theorem spec_non_vacuous :
  WrelaCore.Core.Canonical.NonVacuous canonicalBehavior :=
  spec_non_vacuous_aux
