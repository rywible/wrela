/-
  Zero-sorry 6-kernel RV64IM `Solution.lean` for `smoke_add_u64_rv64.wrela`, sharing
  the EXACT SAME `BehaviorId` as `smoke_add_u64.wrela` (`wasm_int`) to demonstrate
  multi-target coexistence and target-cone isolation in `.cas/`.
-/
import WrelaCore.Core.Canonical

open WrelaCore.Isa.Rv64
open WrelaCore.Semantics
open WrelaCore.Constitution
open WrelaCore.Core.RelationalContract
open WrelaCore.Core.Canonical

def canonicalBehavior : WrelaCore.Core.Canonical.CanonBehavior :=
  WrelaCore.Core.Canonical.CanonBehavior.pure { name := "add_u64", params := [{ name := "a", ty := WrelaCore.Core.Canonical.CanonType.u64 }, { name := "b", ty := WrelaCore.Core.Canonical.CanonType.u64 }], retTy := WrelaCore.Core.Canonical.CanonType.u64, dom := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "a") (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.sub (WrelaCore.Core.Canonical.CanonExpr.u64Lit 18446744073709551615) (WrelaCore.Core.Canonical.CanonExpr.var "b"))), accept := (WrelaCore.Core.Canonical.CanonExpr.boolLit true), ensure := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "result") (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.var "a") (WrelaCore.Core.Canonical.CanonExpr.var "b"))), tie := WrelaCore.Core.Canonical.CanonTiePolicy.any }

def canonicalDeploy : WrelaCore.Core.Canonical.CanonDeploy :=
  { checkerVersion := 1, target := "rv64im", stepBudget := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 64 }, maxEffects := 0, maxMemBytes := 65536, memoryMode := WrelaCore.Core.Canonical.CanonMemoryMode.privateMem, extraConstraints := [] }

def candidateWords : List (BitVec 32) :=
  [0x00c58533#32, 0x00000593#32, 0x00008067#32]

def candidateCostBound : WrelaCore.Constitution.CostBound :=
  { alu := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 2 }, mem := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 }, branch := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 1 }, mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } }

theorem candidate_words_exact :
  candidateWords = [0x00c58533#32, 0x00000593#32, 0x00008067#32] :=
  rfl

theorem candidate_cost_exact :
  candidateCostBound = { alu := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 2 }, mem := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 }, branch := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 1 }, mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } } :=
  rfl

section AddU64Rv64Proof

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

private theorem mk_step_ret {s : MachineState} {pc' : Word}
    (hstep : step s = some (((s.setReg .x0 (s.pc + 4#64)).setPC pc').addCost { branch := 1 })) :
    StepPC s pc' { branch := 1 } :=
  ⟨_, hstep, rfl, by simp, by simp, fun r => by simp⟩

private theorem fetch_at (k : Nat) (i : Instr)
    (hk : candidateWords[k]? = some (encode i)) (hb : 4 * k < 2 ^ 64) :
    loadWords CODE_BASE candidateWords (CODE_BASE + BitVec.ofNat 64 (4 * k)) = some (encode i) := by
  rw [loadWords_at CODE_BASE candidateWords k hb, hk]

private theorem dom_implies_no_overflow (wa wb : Word)
    (hdom : evalProp [] [("a", .u64 wa.toNat), ("b", .u64 wb.toNat)] []
      (.binOp .le (.var "a") (.binOp .sub (.u64Lit 18446744073709551615) (.var "b")))) :
    wa.toNat + wb.toNat < 2 ^ 64 := by
  have hb : 18446744073709551615 ≥ wb.toNat := by have := wb.isLt; omega
  have hmax : u64InRange 18446744073709551615 = true := by decide
  unfold evalProp at hdom
  simp [CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, envLookup, evalBinOp, hb, hmax, decide_eq_true_eq] at hdom
  omega

private theorem eval_add_ensure (wa wb : Word) (hno : wa.toNat + wb.toNat < 2 ^ 64) :
    evalProp [] [("result", .u64 (wa + wb).toNat), ("a", .u64 wa.toNat), ("b", .u64 wb.toNat)] []
      (.binOp .eq (.var "result") (.binOp .add (.var "a") (.var "b"))) := by
  have hsum : (wa + wb).toNat = wa.toNat + wb.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt hno]
  have hrange : u64InRange (wa.toNat + wb.toNat) = true := by
    unfold u64InRange; exact decide_eq_true hno
  unfold evalProp
  simp [CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, envLookup, evalBinOp, evalValEq, hrange, hsum]

theorem candidate_total_correct :
  WrelaCore.Core.Canonical.TotalCorrectRv64 WrelaCore.Constitution.standardFrame canonicalBehavior candidateWords candidateCostBound := by
  refine ⟨⟨by decide, by decide, by decide, by decide⟩, by decide, by decide, ?_, ?_⟩
  · intro param hp
    simp [canonicalBehavior] at hp
    rcases hp with rfl | rfl <;> rfl
  · intro inp argVals entropyTape seedOpstTape hArgs hDom _
    cases hArr : inp.arrays with
    | cons _ _ =>
      rw [hArr] at hArgs
      cases hSc : inp.scalars with
      | nil => simp [canonicalBehavior, pureInputToArgs, hSc] at hArgs
      | cons wa rest1 =>
        cases rest1 with
        | nil => simp [canonicalBehavior, pureInputToArgs, hSc] at hArgs
        | cons wb rest2 =>
          cases rest2 <;> simp [canonicalBehavior, pureInputToArgs, hSc] at hArgs
    | nil =>
      cases hSc : inp.scalars with
      | nil => simp [canonicalBehavior, pureInputToArgs, hArr, hSc] at hArgs
      | cons wa rest1 =>
        cases rest1 with
        | nil => simp [canonicalBehavior, pureInputToArgs, hArr, hSc] at hArgs
        | cons wb rest2 =>
          cases rest2 with
          | cons _ _ => simp [canonicalBehavior, pureInputToArgs, hArr, hSc] at hArgs
          | nil =>
            have hArgEq : argVals = [wordToCanonVal wa, wordToCanonVal wb] := by
              simp [canonicalBehavior, pureInputToArgs, hArr, hSc] at hArgs
              exact hArgs.symm
            subst hArgEq
            have hInpEq : inp = { arrays := [], scalars := [wa, wb] } := by
              cases inp; simp_all
            subst hInpEq
            rcases hDom with ⟨_, pEnv, hpEnv, hdomProp⟩
            have hpEnvEq : pEnv = [("a", wordToCanonVal wa), ("b", wordToCanonVal wb)] := by
              simp [canonicalBehavior, bindParams] at hpEnv
              exact hpEnv.symm
            subst hpEnvEq
            have hno : wa.toNat + wb.toNat < 2 ^ 64 := by
              apply dom_implies_no_overflow
              simpa [canonicalBehavior, wordToCanonVal] using hdomProp
            let s0 := initPureStateAtFrame standardFrame candidateWords
              { arrays := [], scalars := [wa, wb] } entropyTape seedOpstTape
            have hs0_pc : s0.pc = CODE_BASE := rfl
            have hs0_code : s0.code = loadWords CODE_BASE candidateWords := rfl
            have hs0_cost : s0.cost = CostVec.zero := rfl
            have hs0_x11 : s0.getReg .x11 = wa := rfl
            have hs0_x12 : s0.getReg .x12 = wb := rfl
            have hs0_x1 : s0.getReg .x1 = HALT_ADDR := rfl
            -- Inst 0: ADD x10, x11, x12
            obtain ⟨s1, hs1, hpc1, hcode1, hcost1, hreg1⟩ := mk_step_reg (by
              have hf : s0.code s0.pc = some (encode (.ADD .x10 .x11 .x12)) := by
                rw [hs0_code, hs0_pc]; exact fetch_at 0 (.ADD .x10 .x11 .x12) rfl (by decide)
              have hst := step_ADD s0 .x10 .x11 .x12 hf
              rw [hs0_pc, hs0_x11, hs0_x12] at hst
              exact hst) (by decide)
            rw [hs0_code] at hcode1; rw [hs0_cost] at hcost1
            -- Inst 1: ADDI x11, x0, 0
            obtain ⟨s2, hs2, hpc2, hcode2, hcost2, hreg2⟩ := mk_step_reg (by
              have hf : s1.code s1.pc = some (encode (.ADDI .x11 .x0 0#12)) := by
                rw [hcode1, hpc1]; exact fetch_at 1 (.ADDI .x11 .x0 0#12) rfl (by decide)
              have hst := step_ADDI s1 .x11 .x0 0#12 hf
              rw [hpc1] at hst
              simpa [show (CODE_BASE + 4#64) + 4#64 = CODE_BASE + 8#64 by decide,
                     show s1.getReg .x0 + BitVec.signExtend 64 0#12 = 0#64 by simp] using hst) (by decide)
            rw [hcode1] at hcode2; rw [hcost1] at hcost2
            -- Inst 2: JALR x0, x1, 0
            obtain ⟨s3, hs3, hpc3, _, hcost3, hreg3⟩ := mk_step_ret (by
              have hf : s2.code s2.pc = some (encode (.JALR .x0 .x1 0#12)) := by
                rw [hcode2, hpc2]; exact fetch_at 2 (.JALR .x0 .x1 0#12) rfl (by decide)
              have hx1_2 : s2.getReg .x1 = HALT_ADDR := by rw [hreg2]; simp [hreg1, hs0_x1]
              have hst := step_JALR s2 .x0 .x1 0#12 hf (by rw [hx1_2]; decide)
              rw [hx1_2] at hst
              simpa [show (HALT_ADDR + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64 = HALT_ADDR by decide] using hst)
            rw [hcost2] at hcost3
            refine ⟨3, s3, ?_, hpc3, ?_, ?_⟩
            · rw [stepN_cons 2 s0 s1 hs1, stepN_cons 1 s1 s2 hs2, stepN_cons 0 s2 s3 hs3]; rfl
            · rw [hcost3]; exact ⟨by decide, by decide, by decide, by decide⟩
            · have hx11_3 : s3.getReg .x11 = 0#64 := by rw [hreg3, hreg2]; rfl
              have hx10_3 : s3.getReg .x10 = wa + wb := by rw [hreg3, hreg2]; simp [hreg1]
              refine ⟨rfl, rfl, rfl, [("a", wordToCanonVal wa), ("b", wordToCanonVal wb)], rfl, ?_⟩
              simp only [hx11_3, beq_self_eq_true, ↓reduceIte, hx10_3, wordToCanonVal, envBind, canonicalBehavior]
              exact ⟨rfl, eval_add_ensure wa wb hno⟩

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
  refine ⟨⟨[], rfl⟩,
          ⟨[], ("add_u64", [.u64 7, .u64 35]), [], .u64 42, [],
            ⟨[], rfl, ReachableFrom.refl []⟩,
            ⟨rfl, [("a", .u64 7), ("b", .u64 35)], rfl, rfl⟩,
            ⟨rfl, [("a", .u64 7), ("b", .u64 35)], rfl, rfl⟩,
            ⟨rfl, rfl, rfl, [("a", .u64 7), ("b", .u64 35)], rfl, rfl, rfl⟩⟩,
          ?_⟩
  rintro ⟨s, i, _, hdom, hna⟩
  rcases hdom with ⟨hnm, pEnv, hp, _⟩
  exact False.elim (hna ⟨hnm, pEnv, hp, rfl⟩)

end AddU64Rv64Proof
