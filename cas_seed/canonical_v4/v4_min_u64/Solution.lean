/-
  Zero-sorry 6-kernel RV64IM `Solution.lean` for `cas_seed/canonical_v4/v4_min_u64/spec.wrela`.
  Uses flat `StepReg`/`StepPC` combinators for O(1) proof-term size and fast 6-kernel elaboration.
-/
import WrelaCore.Core.CanonicalV4

open WrelaCore.Isa.Rv64
open WrelaCore.Semantics
open WrelaCore.Constitution
open WrelaCore.Core.RelationalContract
open WrelaCore.Core.CanonicalV4

def canonicalBehavior : WrelaCore.Core.CanonicalV4.CanonV4Behavior :=
  WrelaCore.Core.CanonicalV4.CanonV4Behavior.pure { name := "v4_min_u64", params := [{ name := "a", ty := WrelaCore.Core.CanonicalV4.CanonV4Type.u64 }, { name := "b", ty := WrelaCore.Core.CanonicalV4.CanonV4Type.u64 }], retTy := WrelaCore.Core.CanonicalV4.CanonV4Type.u64, dom := (WrelaCore.Core.CanonicalV4.CanonV4Expr.boolLit true), accept := (WrelaCore.Core.CanonicalV4.CanonV4Expr.boolLit true), ensure := (WrelaCore.Core.CanonicalV4.CanonV4Expr.binOp WrelaCore.Core.CanonicalV4.CanonV4BinOp.and (WrelaCore.Core.CanonicalV4.CanonV4Expr.binOp WrelaCore.Core.CanonicalV4.CanonV4BinOp.le (WrelaCore.Core.CanonicalV4.CanonV4Expr.var "result") (WrelaCore.Core.CanonicalV4.CanonV4Expr.var "a")) (WrelaCore.Core.CanonicalV4.CanonV4Expr.binOp WrelaCore.Core.CanonicalV4.CanonV4BinOp.and (WrelaCore.Core.CanonicalV4.CanonV4Expr.binOp WrelaCore.Core.CanonicalV4.CanonV4BinOp.le (WrelaCore.Core.CanonicalV4.CanonV4Expr.var "result") (WrelaCore.Core.CanonicalV4.CanonV4Expr.var "b")) (WrelaCore.Core.CanonicalV4.CanonV4Expr.binOp WrelaCore.Core.CanonicalV4.CanonV4BinOp.or (WrelaCore.Core.CanonicalV4.CanonV4Expr.binOp WrelaCore.Core.CanonicalV4.CanonV4BinOp.eq (WrelaCore.Core.CanonicalV4.CanonV4Expr.var "result") (WrelaCore.Core.CanonicalV4.CanonV4Expr.var "a")) (WrelaCore.Core.CanonicalV4.CanonV4Expr.binOp WrelaCore.Core.CanonicalV4.CanonV4BinOp.eq (WrelaCore.Core.CanonicalV4.CanonV4Expr.var "result") (WrelaCore.Core.CanonicalV4.CanonV4Expr.var "b"))))), tie := WrelaCore.Core.CanonicalV4.CanonV4TiePolicy.smallest }

def canonicalDeploy : WrelaCore.Core.CanonicalV4.CanonV4Deploy :=
  { checkerVersion := 1, target := "rv64im", stepBudget := { linNum := 4, linDen := 1, logMul := 0, quadMul := 0, constVal := 64 }, maxEffects := 0, maxMemBytes := 4096, memoryMode := WrelaCore.Core.CanonicalV4.CanonV4MemoryMode.privateV1, extraConstraints := [] }

def candidateWords : List (BitVec 32) :=
  [0x00058513#32, 0x00c5e463#32, 0x00060513#32, 0x00000593#32, 0x00008067#32]

def candidateCostBound : WrelaCore.Constitution.CostBound :=
  { alu := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 3 }, mem := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 }, branch := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 2 }, mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } }

theorem candidate_words_exact :
  candidateWords = [0x00058513#32, 0x00c5e463#32, 0x00060513#32, 0x00000593#32, 0x00008067#32] :=
  rfl

theorem candidate_cost_exact :
  candidateCostBound = { alu := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 3 }, mem := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 }, branch := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 2 }, mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } } :=
  rfl

section MinU64Proof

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

private theorem add_zero_imm (x : Word) : x + BitVec.signExtend 64 0#12 = x := by
  apply BitVec.eq_of_toNat_eq
  have h0 : (BitVec.signExtend 64 0#12).toNat = 0 := rfl
  rw [BitVec.toNat_add, h0, Nat.add_zero, Nat.mod_eq_of_lt x.isLt]

private theorem eval_min_ensure (a b r : Nat)
    (h1 : r ≤ a) (h2 : r ≤ b) (h3 : r = a ∨ r = b) :
    evalV4Prop [] [("result", .u64 r), ("a", .u64 a), ("b", .u64 b)] []
      (.binOp .and
        (.binOp .le (.var "result") (.var "a"))
        (.binOp .and
          (.binOp .le (.var "result") (.var "b"))
          (.binOp .or
            (.binOp .eq (.var "result") (.var "a"))
            (.binOp .eq (.var "result") (.var "b"))))) := by
  have hleA : decide (r ≤ a) = true := decide_eq_true h1
  have hleB : decide (r ≤ b) = true := decide_eq_true h2
  have hor : ((r == a) || (r == b)) = true := by
    rcases h3 with rfl | rfl <;> simp
  unfold evalV4Prop
  simp [CANON_V4_EVAL_FUEL, evalV4Expr, envLookup, evalBinOp, evalValEq, hleA, hleB, hor]

theorem candidate_total_correct :
  WrelaCore.Core.CanonicalV4.TotalCorrectV4Rv64 WrelaCore.Constitution.standardFrame canonicalBehavior candidateWords candidateCostBound := by
  refine ⟨⟨by decide, by decide, by decide, by decide⟩, by decide, by decide, ?_, ?_⟩
  · intro param hp
    simp [canonicalBehavior] at hp
    rcases hp with rfl | rfl <;> rfl
  · intro inp argVals entropyTape seedOpstTape hArgs _ _
    cases hArr : inp.arrays with
    | cons _ _ =>
      rw [hArr] at hArgs
      cases hSc : inp.scalars with
      | nil => simp [canonicalBehavior, pureInputToV4Args, hSc] at hArgs
      | cons wa rest1 =>
        cases rest1 with
        | nil => simp [canonicalBehavior, pureInputToV4Args, hSc] at hArgs
        | cons wb rest2 =>
          cases rest2 <;> simp [canonicalBehavior, pureInputToV4Args, hSc] at hArgs
    | nil =>
      cases hSc : inp.scalars with
      | nil => simp [canonicalBehavior, pureInputToV4Args, hArr, hSc] at hArgs
      | cons wa rest1 =>
        cases rest1 with
        | nil => simp [canonicalBehavior, pureInputToV4Args, hArr, hSc] at hArgs
        | cons wb rest2 =>
          cases rest2 with
          | cons _ _ => simp [canonicalBehavior, pureInputToV4Args, hArr, hSc] at hArgs
          | nil =>
            have hArgEq : argVals = [wordToV4Val wa, wordToV4Val wb] := by
              simp [canonicalBehavior, pureInputToV4Args, hArr, hSc] at hArgs
              exact hArgs.symm
            subst hArgEq
            have hInpEq : inp = { arrays := [], scalars := [wa, wb] } := by
              cases inp; simp_all
            subst hInpEq
            let s0 := initPureStateAtFrame standardFrame candidateWords
              { arrays := [], scalars := [wa, wb] } entropyTape seedOpstTape
            have hcode0 : s0.code = loadWords CODE_BASE candidateWords := rfl
            have hpc0 : s0.pc = CODE_BASE := rfl
            have hcost0 : s0.cost = CostVec.zero := rfl
            have hx1_0 : s0.getReg .x1 = HALT_ADDR := rfl
            have hx11_0 : s0.getReg .x11 = wa := rfl
            have hx12_0 : s0.getReg .x12 = wb := rfl
            -- Inst 0: ADDI x10, x11, 0
            obtain ⟨s1, hs1, hpc1, hcode1, hcost1, hreg1⟩ := mk_step_reg (by
              have hf : s0.code s0.pc = some (encode (.ADDI .x10 .x11 0#12)) := by
                rw [hcode0, hpc0]; simpa using fetch_at 0 (.ADDI .x10 .x11 0#12) rfl (by decide)
              have hst := step_ADDI s0 .x10 .x11 0#12 hf
              rw [hpc0, hx11_0, add_zero_imm wa] at hst
              exact hst) (by decide)
            rw [hcode0] at hcode1
            rw [hcost0] at hcost1
            have hx1_1 : s1.getReg .x1 = HALT_ADDR := by rw [hreg1]; exact hx1_0
            have hx10_1 : s1.getReg .x10 = wa := by rw [hreg1]; rfl
            have hx11_1 : s1.getReg .x11 = wa := by rw [hreg1]; exact hx11_0
            have hx12_1 : s1.getReg .x12 = wb := by rw [hreg1]; exact hx12_0
            -- Inst 1: BLTU x11, x12, 8
            by_cases hlt : BitVec.ult wa wb = true
            · obtain ⟨s2, hs2, hpc2, hcode2, hcost2, hreg2⟩ := mk_step_pc (by
                have hf : s1.code s1.pc = some (encode (.BLTU .x11 .x12 8#13)) := by
                  rw [hcode1, hpc1]; exact fetch_at 1 (.BLTU .x11 .x12 8#13) rfl (by decide)
                have hst := step_BLTU s1 .x11 .x12 8#13 hf rfl (fun _ => by rw [hpc1]; decide)
                rw [hx11_1, hx12_1, hlt, hpc1] at hst
                simpa [show (CODE_BASE + 4#64) + BitVec.signExtend 64 8#13 = CODE_BASE + 12#64 by decide] using hst)
              rw [hcode1] at hcode2; rw [hcost1] at hcost2
              -- Inst 3: ADDI x11, x0, 0
              obtain ⟨s3, hs3, hpc3, hcode3, hcost3, hreg3⟩ := mk_step_reg (by
                have hf : s2.code s2.pc = some (encode (.ADDI .x11 .x0 0#12)) := by
                  rw [hcode2, hpc2]; exact fetch_at 3 (.ADDI .x11 .x0 0#12) rfl (by decide)
                have hst := step_ADDI s2 .x11 .x0 0#12 hf
                rw [hpc2] at hst
                simpa [show (CODE_BASE + 12#64) + 4#64 = CODE_BASE + 16#64 by decide,
                       show s2.getReg .x0 + BitVec.signExtend 64 0#12 = 0#64 by simp] using hst) (by decide)
              rw [hcode2] at hcode3; rw [hcost2] at hcost3
              -- Inst 4: JALR x0, x1, 0
              obtain ⟨s4, hs4, hpc4, _, hcost4, hreg4⟩ := mk_step_ret (by
                have hf : s3.code s3.pc = some (encode (.JALR .x0 .x1 0#12)) := by
                  rw [hcode3, hpc3]; exact fetch_at 4 (.JALR .x0 .x1 0#12) rfl (by decide)
                have hx1_3 : s3.getReg .x1 = HALT_ADDR := by rw [hreg3]; simp [hreg2, hx1_1]
                have hst := step_JALR s3 .x0 .x1 0#12 hf (by rw [hx1_3]; decide)
                rw [hx1_3] at hst
                simpa [show (HALT_ADDR + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64 = HALT_ADDR by decide] using hst)
              rw [hcost3] at hcost4
              refine ⟨4, s4, ?_, hpc4, ?_, ?_⟩
              · rw [stepN_cons 3 s0 s1 hs1, stepN_cons 2 s1 s2 hs2, stepN_cons 1 s2 s3 hs3, stepN_cons 0 s3 s4 hs4]; rfl
              · rw [hcost4]; exact ⟨by decide, by decide, by decide, by decide⟩
              · have hx11_4 : s4.getReg .x11 = 0#64 := by rw [hreg4, hreg3]; rfl
                have hx10_4 : s4.getReg .x10 = wa := by rw [hreg4, hreg3]; simp [hreg2, hx10_1]
                have hltNat : wa.toNat < wb.toNat := by simpa [BitVec.ult] using hlt
                refine ⟨rfl, rfl, rfl, [("a", wordToV4Val wa), ("b", wordToV4Val wb)], rfl, ?_⟩
                simp only [hx11_4, beq_self_eq_true, ↓reduceIte, hx10_4, wordToV4Val, envBind, canonicalBehavior]
                exact ⟨rfl, eval_min_ensure wa.toNat wb.toNat wa.toNat (Nat.le_refl _) (Nat.le_of_lt hltNat) (Or.inl rfl)⟩
            · have hultF : BitVec.ult wa wb = false := by cases h : BitVec.ult wa wb <;> simp_all
              obtain ⟨s2, hs2, hpc2, hcode2, hcost2, hreg2⟩ := mk_step_pc (by
                have hf : s1.code s1.pc = some (encode (.BLTU .x11 .x12 8#13)) := by
                  rw [hcode1, hpc1]; exact fetch_at 1 (.BLTU .x11 .x12 8#13) rfl (by decide)
                have hst := step_BLTU s1 .x11 .x12 8#13 hf rfl (fun _ => by rw [hpc1]; decide)
                rw [hx11_1, hx12_1, hultF, hpc1] at hst
                simpa [show (CODE_BASE + 4#64) + 4#64 = CODE_BASE + 8#64 by decide] using hst)
              rw [hcode1] at hcode2; rw [hcost1] at hcost2
              -- Inst 2: ADDI x10, x12, 0
              obtain ⟨s3, hs3, hpc3, hcode3, hcost3, hreg3⟩ := mk_step_reg (by
                have hf : s2.code s2.pc = some (encode (.ADDI .x10 .x12 0#12)) := by
                  rw [hcode2, hpc2]; exact fetch_at 2 (.ADDI .x10 .x12 0#12) rfl (by decide)
                have hst := step_ADDI s2 .x10 .x12 0#12 hf
                rw [hpc2, hreg2, hx12_1, add_zero_imm wb] at hst
                simpa [show (CODE_BASE + 8#64) + 4#64 = CODE_BASE + 12#64 by decide] using hst) (by decide)
              rw [hcode2] at hcode3; rw [hcost2] at hcost3
              -- Inst 3: ADDI x11, x0, 0
              obtain ⟨s4, hs4, hpc4, hcode4, hcost4, hreg4⟩ := mk_step_reg (by
                have hf : s3.code s3.pc = some (encode (.ADDI .x11 .x0 0#12)) := by
                  rw [hcode3, hpc3]; exact fetch_at 3 (.ADDI .x11 .x0 0#12) rfl (by decide)
                have hst := step_ADDI s3 .x11 .x0 0#12 hf
                rw [hpc3] at hst
                simpa [show (CODE_BASE + 12#64) + 4#64 = CODE_BASE + 16#64 by decide,
                       show s3.getReg .x0 + BitVec.signExtend 64 0#12 = 0#64 by simp] using hst) (by decide)
              rw [hcode3] at hcode4; rw [hcost3] at hcost4
              -- Inst 4: JALR x0, x1, 0
              obtain ⟨s5, hs5, hpc5, _, hcost5, hreg5⟩ := mk_step_ret (by
                have hf : s4.code s4.pc = some (encode (.JALR .x0 .x1 0#12)) := by
                  rw [hcode4, hpc4]; exact fetch_at 4 (.JALR .x0 .x1 0#12) rfl (by decide)
                have hx1_4 : s4.getReg .x1 = HALT_ADDR := by rw [hreg4]; simp [hreg3, hreg2, hx1_1]
                have hst := step_JALR s4 .x0 .x1 0#12 hf (by rw [hx1_4]; decide)
                rw [hx1_4] at hst
                simpa [show (HALT_ADDR + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64 = HALT_ADDR by decide] using hst)
              rw [hcost4] at hcost5
              refine ⟨5, s5, ?_, hpc5, ?_, ?_⟩
              · rw [stepN_cons 4 s0 s1 hs1, stepN_cons 3 s1 s2 hs2, stepN_cons 2 s2 s3 hs3, stepN_cons 1 s3 s4 hs4, stepN_cons 0 s4 s5 hs5]; rfl
              · rw [hcost5]; exact ⟨by decide, by decide, by decide, by decide⟩
              · have hx11_5 : s5.getReg .x11 = 0#64 := by rw [hreg5, hreg4]; rfl
                have hx10_5 : s5.getReg .x10 = wb := by rw [hreg5, hreg4]; simp [hreg3]
                have hleNat : wb.toNat ≤ wa.toNat := by
                  have hnot : ¬ (wa.toNat < wb.toNat) := fun h =>
                    absurd (by simpa [BitVec.ult] using h : BitVec.ult wa wb = true) hlt
                  omega
                refine ⟨rfl, rfl, rfl, [("a", wordToV4Val wa), ("b", wordToV4Val wb)], rfl, ?_⟩
                simp only [hx11_5, beq_self_eq_true, ↓reduceIte, hx10_5, wordToV4Val, envBind, canonicalBehavior]
                exact ⟨rfl, eval_min_ensure wa.toNat wb.toNat wb.toNat hleNat (Nat.le_refl _) (Or.inr rfl)⟩

theorem candidate_budget_ok :
  WrelaCore.Core.CanonicalV4.WithinBudgetV4Rv64 canonicalBehavior canonicalDeploy candidateWords candidateCostBound 1 1 := by
  refine ⟨rfl, by decide, rfl, by decide, ⟨by decide, by decide, by decide, by decide⟩,
          by decide, by decide, by decide, by decide, by decide, trivial, ?_, ?_⟩
  · intro n _ _
    simp [CostBound.totalSteps, CostBound.eval, CostVec.total, AxisBound.eval,
          CanonV4StepBudget.toAxisBound, ceilDiv, canonicalDeploy, candidateCostBound]
  · intro kv hkv
    cases hkv

theorem spec_non_vacuous :
  WrelaCore.Core.CanonicalV4.NonVacuousV4 canonicalBehavior := by
  refine ⟨⟨[], rfl⟩,
          ⟨[], ("v4_min_u64", [.u64 3, .u64 7]), [], .u64 3, [],
            ⟨[], rfl, ReachableFrom.refl []⟩,
            ⟨rfl, [("a", .u64 3), ("b", .u64 7)], rfl, rfl⟩,
            ⟨rfl, [("a", .u64 3), ("b", .u64 7)], rfl, rfl⟩,
            ⟨rfl, rfl, rfl, [("a", .u64 3), ("b", .u64 7)], rfl, rfl, rfl⟩⟩,
          ?_⟩
  rintro ⟨s, i, _, hdom, hna⟩
  rcases hdom with ⟨hnm, pEnv, hp, _⟩
  exact False.elim (hna ⟨hnm, pEnv, hp, rfl⟩)

end MinU64Proof
