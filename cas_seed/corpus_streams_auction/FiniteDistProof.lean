/-
  Zero-sorry RV64IM proof and exact finite-distribution verification for
  `specs/algorithms/finite_dist_fair_bits.wrela`.

  Proves:
  1. All five canonical RV64IM admission obligations (`candidate_words_exact`,
     `candidate_cost_exact`, `candidate_total_correct`, `candidate_budget_ok`,
     `spec_non_vacuous`), including `no_seed = "true"` (zero hidden randomness).
  2. Direct instantiation of `WrelaCore.Core.TracesAndDist.NormalizedDist` and
     `mkNormalizedDist` for the dyadic target law `{0: 1/4, 1: 1/4, 2: 1/2}`.
  3. Exact pushforward measure equality `RealizesDist (fairBitDist 2) rv64Sample targetDist`
     paired with universal safety `SafeAndDistRealized` (not mere support equality).
  4. Three mandatory negative refutations:
     - `neg_wrong_probability_weights_rejected` (identical support `{0, 1, 2}`, wrong weights)
     - `neg_uniform_thirds_unrealizable_on_fair_bits` (`uniform_thirds_impossible_on_fair_bits`)
     - `neg_approximation_bound_violation_rejected` (`ApproxSpec` bound violation)

  Zero `sorry`, zero custom axioms, zero `native_decide`/`bv_decide`, zero floats.
-/
import WrelaCore.Core.Canonical
import WrelaCore.Core.TracesAndDist

open WrelaCore.Isa.Rv64
open WrelaCore.Semantics
open WrelaCore.Constitution
open WrelaCore.Core.RelationalContract
open WrelaCore.Core.BoundedValues
open WrelaCore.Core.HyperProbReflect
open WrelaCore.Core.TracesAndDist
open WrelaCore.Core.Canonical

def canonicalBehavior : WrelaCore.Core.Canonical.CanonBehavior :=
  WrelaCore.Core.Canonical.CanonBehavior.pure { name := "finite_dist_fair_bits", params := [{ name := "b0", ty := WrelaCore.Core.Canonical.CanonType.u64 }, { name := "b1", ty := WrelaCore.Core.Canonical.CanonType.u64 }], retTy := WrelaCore.Core.Canonical.CanonType.u64, dom := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "b0") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "b1") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1))), accept := (WrelaCore.Core.Canonical.CanonExpr.boolLit true), ensure := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "result") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 2)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "result") (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "b0") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 2) (WrelaCore.Core.Canonical.CanonExpr.var "b1")))), tie := WrelaCore.Core.Canonical.CanonTiePolicy.unique }

def canonicalDeploy : WrelaCore.Core.Canonical.CanonDeploy :=
  { checkerVersion := 1, target := "rv64im", stepBudget := { linNum := 4, linDen := 1, logMul := 0, quadMul := 0, constVal := 32 }, maxEffects := 0, maxMemBytes := 4096, memoryMode := WrelaCore.Core.Canonical.CanonMemoryMode.privateMem, extraConstraints := [("no_seed", "true")] }

def candidateWords : List (BitVec 32) :=
  [0x40b002b3#32, 0x00200313#32, 0x006643b3#32, 0x0053f3b3#32, 0x00764533#32, 0x00000593#32, 0x00008067#32]

def candidateCostBound : WrelaCore.Constitution.CostBound :=
  { alu := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 6 }, mem := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 }, branch := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 1 }, mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } }

theorem candidate_words_exact :
  candidateWords = [0x40b002b3#32, 0x00200313#32, 0x006643b3#32, 0x0053f3b3#32, 0x00764533#32, 0x00000593#32, 0x00008067#32] :=
  rfl

theorem candidate_cost_exact :
  candidateCostBound = { alu := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 6 }, mem := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 }, branch := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 1 }, mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } } :=
  rfl

section Rv64AdmissionProof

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

private theorem dom_bits_extract (b0 b1 : Word)
    (hDom : evalProp [] [("b0", .u64 b0.toNat), ("b1", .u64 b1.toNat)] []
      (.binOp .and (.binOp .le (.var "b0") (.u64Lit 1))
                   (.binOp .le (.var "b1") (.u64Lit 1)))) :
    b0.toNat ≤ 1 ∧ b1.toNat ≤ 1 := by
  unfold evalProp at hDom
  simp [CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, envLookup, evalBinOp, u64InRange] at hDom
  exact hDom

/-- Exact 7-step RV64IM execution lemma for `candidateWords` on arbitrary bit words `(b0, b1)`. -/
theorem finiteDist_rv64_exec (b0 b1 : Word) (hb0 : b0.toNat ≤ 1) (hb1 : b1.toNat ≤ 1)
    (entropyTape : Nat → Word) (seedOpstTape : Nat → SeedOpst) :
    let inp : PureInput := { arrays := [], scalars := [b0, b1] }
    ∃ s',
      stepN 7 (initPureStateAtFrame standardFrame candidateWords inp entropyTape seedOpstTape) = some s' ∧
      s'.pc = HALT_ADDR ∧
      s'.cost = { alu := 6, mem := 0, branch := 1, mulDiv := 0 } ∧
      s'.getReg .x11 = 0#64 ∧
      s'.getReg .x10 = (if b0 = 1#64 then 2#64 else b1) := by
  intro inp
  let s0 := initPureStateAtFrame standardFrame candidateWords inp entropyTape seedOpstTape
  have hcode0 : s0.code = loadWords CODE_BASE candidateWords := rfl
  have hpc0 : s0.pc = CODE_BASE := rfl
  have hcost0 : s0.cost = CostVec.zero := rfl
  have hx1_0 : s0.getReg .x1 = HALT_ADDR := rfl
  have hx11_0 : s0.getReg .x11 = b0 := rfl
  have hx12_0 : s0.getReg .x12 = b1 := rfl
  -- Inst 0: SUB x5, x0, x11
  obtain ⟨s1, hs1, hpc1, hcode1, hcost1, hreg1⟩ := mk_step_reg (by
    have hf : s0.code s0.pc = some (encode (.SUB .x5 .x0 .x11)) := by
      rw [hcode0, hpc0]; simpa using fetch_at 0 (.SUB .x5 .x0 .x11) rfl (by decide)
    have hst := step_SUB s0 .x5 .x0 .x11 hf
    rw [hpc0, hx11_0] at hst
    simpa using hst) (by decide)
  rw [hcode0] at hcode1; rw [hcost0] at hcost1
  -- Inst 1: ADDI x6, x0, 2
  obtain ⟨s2, hs2, hpc2, hcode2, hcost2, hreg2⟩ := mk_step_reg (by
    have hf : s1.code s1.pc = some (encode (.ADDI .x6 .x0 2#12)) := by
      rw [hcode1, hpc1]; exact fetch_at 1 (.ADDI .x6 .x0 2#12) rfl (by decide)
    have hst := step_ADDI s1 .x6 .x0 2#12 hf
    rw [hpc1] at hst
    simpa [show (CODE_BASE + 4#64) + 4#64 = CODE_BASE + 8#64 by decide,
           show s1.getReg .x0 + BitVec.signExtend 64 2#12 = 2#64 by simp] using hst) (by decide)
  rw [hcode1] at hcode2; rw [hcost1] at hcost2
  -- Inst 2: XOR x7, x12, x6
  obtain ⟨s3, hs3, hpc3, hcode3, hcost3, hreg3⟩ := mk_step_reg (by
    have hf : s2.code s2.pc = some (encode (.XOR .x7 .x12 .x6)) := by
      rw [hcode2, hpc2]; exact fetch_at 2 (.XOR .x7 .x12 .x6) rfl (by decide)
    have hx12 : s2.getReg .x12 = b1 := by rw [hreg2]; simp [hreg1, hx12_0]
    have hx6 : s2.getReg .x6 = 2#64 := by rw [hreg2]; rfl
    have hst := step_XOR s2 .x7 .x12 .x6 hf
    rw [hpc2, hx12, hx6] at hst
    simpa [show (CODE_BASE + 8#64) + 4#64 = CODE_BASE + 12#64 by decide] using hst) (by decide)
  rw [hcode2] at hcode3; rw [hcost2] at hcost3
  -- Inst 3: AND x7, x7, x5
  obtain ⟨s4, hs4, hpc4, hcode4, hcost4, hreg4⟩ := mk_step_reg (by
    have hf : s3.code s3.pc = some (encode (.AND .x7 .x7 .x5)) := by
      rw [hcode3, hpc3]; exact fetch_at 3 (.AND .x7 .x7 .x5) rfl (by decide)
    have hx7 : s3.getReg .x7 = b1 ^^^ 2#64 := by rw [hreg3]; rfl
    have hx5 : s3.getReg .x5 = 0#64 - b0 := by rw [hreg3]; simp [hreg2, hreg1]
    have hst := step_AND s3 .x7 .x7 .x5 hf
    rw [hpc3, hx7, hx5] at hst
    simpa [show (CODE_BASE + 12#64) + 4#64 = CODE_BASE + 16#64 by decide] using hst) (by decide)
  rw [hcode3] at hcode4; rw [hcost3] at hcost4
  -- Inst 4: XOR x10, x12, x7
  obtain ⟨s5, hs5, hpc5, hcode5, hcost5, hreg5⟩ := mk_step_reg (by
    have hf : s4.code s4.pc = some (encode (.XOR .x10 .x12 .x7)) := by
      rw [hcode4, hpc4]; exact fetch_at 4 (.XOR .x10 .x12 .x7) rfl (by decide)
    have hx12 : s4.getReg .x12 = b1 := by rw [hreg4]; simp [hreg3, hreg2, hreg1, hx12_0]
    have hx7 : s4.getReg .x7 = (b1 ^^^ 2#64) &&& (0#64 - b0) := by rw [hreg4]; rfl
    have hst := step_XOR s4 .x10 .x12 .x7 hf
    rw [hpc4, hx12, hx7] at hst
    simpa [show (CODE_BASE + 16#64) + 4#64 = CODE_BASE + 20#64 by decide] using hst) (by decide)
  rw [hcode4] at hcode5; rw [hcost4] at hcost5
  -- Inst 5: ADDI x11, x0, 0
  obtain ⟨s6, hs6, hpc6, hcode6, hcost6, hreg6⟩ := mk_step_reg (by
    have hf : s5.code s5.pc = some (encode (.ADDI .x11 .x0 0#12)) := by
      rw [hcode5, hpc5]; exact fetch_at 5 (.ADDI .x11 .x0 0#12) rfl (by decide)
    have hst := step_ADDI s5 .x11 .x0 0#12 hf
    rw [hpc5] at hst
    simpa [show (CODE_BASE + 20#64) + 4#64 = CODE_BASE + 24#64 by decide,
           show s5.getReg .x0 + BitVec.signExtend 64 0#12 = 0#64 by simp] using hst) (by decide)
  rw [hcode5] at hcode6; rw [hcost5] at hcost6
  -- Inst 6: JALR x0, x1, 0
  obtain ⟨s7, hs7, hpc7, _, hcost7, hreg7⟩ := mk_step_ret (by
    have hf : s6.code s6.pc = some (encode (.JALR .x0 .x1 0#12)) := by
      rw [hcode6, hpc6]; exact fetch_at 6 (.JALR .x0 .x1 0#12) rfl (by decide)
    have hx1 : s6.getReg .x1 = HALT_ADDR := by
      rw [hreg6]; simp [hreg5, hreg4, hreg3, hreg2, hreg1, hx1_0]
    have hst := step_JALR s6 .x0 .x1 0#12 hf (by rw [hx1]; decide)
    rw [hx1] at hst
    simpa [show (HALT_ADDR + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64 = HALT_ADDR by decide] using hst)
  rw [hcost6] at hcost7
  have hx10_7 : s7.getReg .x10 = b1 ^^^ ((b1 ^^^ 2#64) &&& (0#64 - b0)) := by
    rw [hreg7, hreg6]; simp [hreg5]
  have hx11_7 : s7.getReg .x11 = 0#64 := by rw [hreg7, hreg6]; rfl
  have hval : b1 ^^^ ((b1 ^^^ 2#64) &&& (0#64 - b0)) = if b0 = 1#64 then 2#64 else b1 := by
    have hb0Cases : b0 = 0#64 ∨ b0 = 1#64 := by
      have : b0.toNat = 0 ∨ b0.toNat = 1 := by omega
      rcases this with h0 | h1
      · left; exact BitVec.eq_of_toNat_eq h0
      · right; exact BitVec.eq_of_toNat_eq h1
    rcases hb0Cases with rfl | rfl
    · have h0 : (0#64 - 0#64 : Word) = 0#64 := by decide
      simp [h0]
    · have hall : (0#64 - 1#64 : Word) = BitVec.allOnes 64 := by decide
      rw [hall, BitVec.and_allOnes, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
      rfl
  refine ⟨s7, ?_, hpc7, ?_, hx11_7, by rw [hx10_7, hval]⟩
  · rw [stepN_cons 6 s0 s1 hs1, stepN_cons 5 s1 s2 hs2, stepN_cons 4 s2 s3 hs3,
        stepN_cons 3 s3 s4 hs4, stepN_cons 2 s4 s5 hs5, stepN_cons 1 s5 s6 hs6,
        stepN_cons 0 s6 s7 hs7]
    rfl
  · rw [hcost7]; rfl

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
      | cons w0 r1 =>
        cases r1 with
        | nil => simp [canonicalBehavior, pureInputToArgs, hSc] at hArgs
        | cons w1 r2 => cases r2 <;> simp [canonicalBehavior, pureInputToArgs, hSc] at hArgs
    | nil =>
      cases hSc : inp.scalars with
      | nil => simp [canonicalBehavior, pureInputToArgs, hArr, hSc] at hArgs
      | cons w0 r1 =>
        cases r1 with
        | nil => simp [canonicalBehavior, pureInputToArgs, hArr, hSc] at hArgs
        | cons w1 r2 =>
          cases r2 with
          | cons _ _ => simp [canonicalBehavior, pureInputToArgs, hArr, hSc] at hArgs
          | nil =>
            have hArgEq : argVals = [wordToCanonVal w0, wordToCanonVal w1] := by
              simp [canonicalBehavior, pureInputToArgs, hArr, hSc] at hArgs
              exact hArgs.symm
            subst hArgEq
            have hInpEq : inp = { arrays := [], scalars := [w0, w1] } := by
              cases inp; simp_all
            subst hInpEq
            have ⟨hb0, hb1⟩ : w0.toNat ≤ 1 ∧ w1.toNat ≤ 1 := by
              rcases hDom with ⟨_, pEnv, hpEnv, hDomE⟩
              have hpEq : pEnv = [("b0", .u64 w0.toNat), ("b1", .u64 w1.toNat)] := by
                simp [canonicalBehavior, bindParams, wordToCanonVal] at hpEnv
                exact hpEnv.symm
              subst hpEq
              exact dom_bits_extract w0 w1 hDomE
            obtain ⟨s', hStepN, hPc, hCost, hx11, hx10⟩ :=
              finiteDist_rv64_exec w0 w1 hb0 hb1 entropyTape seedOpstTape
            refine ⟨7, s', hStepN, hPc, ?_, ?_⟩
            · rw [hCost]; exact ⟨by decide, by decide, by decide, by decide⟩
            · refine ⟨rfl, rfl, rfl, [("b0", wordToCanonVal w0), ("b1", wordToCanonVal w1)], rfl, ?_⟩
              simp only [hx11, beq_self_eq_true, ↓reduceIte, hx10, canonicalBehavior]
              refine ⟨rfl, ?_⟩
              have hw0Cases : w0 = 0#64 ∨ w0 = 1#64 := by
                have : w0.toNat = 0 ∨ w0.toNat = 1 := by omega
                rcases this with h0 | h1
                · left; exact BitVec.eq_of_toNat_eq h0
                · right; exact BitVec.eq_of_toNat_eq h1
              have hw1Cases : w1 = 0#64 ∨ w1 = 1#64 := by
                have : w1.toNat = 0 ∨ w1.toNat = 1 := by omega
                rcases this with h0 | h1
                · left; exact BitVec.eq_of_toNat_eq h0
                · right; exact BitVec.eq_of_toNat_eq h1
              rcases hw0Cases with rfl | rfl <;> rcases hw1Cases with rfl | rfl <;> rfl

private def candidateInstrs : List Instr :=
  [ .SUB .x5 .x0 .x11, .ADDI .x6 .x0 2#12, .XOR .x7 .x12 .x6,
    .AND .x7 .x7 .x5, .XOR .x10 .x12 .x7, .ADDI .x11 .x0 0#12, .JALR .x0 .x1 0#12 ]

private theorem candidateWords_eq_map : candidateWords = candidateInstrs.map encode := rfl

theorem candidate_budget_ok :
  WrelaCore.Core.Canonical.WithinBudgetRv64 canonicalBehavior canonicalDeploy candidateWords candidateCostBound 1 1 := by
  refine ⟨rfl, by decide, rfl, by decide, ⟨by decide, by decide, by decide, by decide⟩,
          by decide, by decide, by decide, by decide, by decide, trivial, ?_, ?_⟩
  · intro n _ _
    simp [CostBound.totalSteps, CostBound.eval, CostVec.total, AxisBound.eval,
          CanonStepBudget.toAxisBound, ceilDiv, canonicalDeploy, candidateCostBound]
  · intro kv hkv
    simp [canonicalDeploy] at hkv
    subst hkv
    intro w hw
    rw [candidateWords_eq_map] at hw
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
    have hv : i.validEncoding := by
      simp only [candidateInstrs, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
    unfold isSeedWord
    rw [decode_encode i hv]

theorem spec_non_vacuous :
  WrelaCore.Core.Canonical.NonVacuous canonicalBehavior := by
  refine ⟨⟨[], rfl⟩,
          ⟨[], ("finite_dist_fair_bits", [.u64 1, .u64 0]), [], .u64 2, [],
            ⟨[], rfl, ReachableFrom.refl []⟩,
            ⟨rfl, [("b0", .u64 1), ("b1", .u64 0)], rfl, rfl⟩,
            ⟨rfl, [("b0", .u64 1), ("b1", .u64 0)], rfl, rfl⟩,
            ⟨rfl, rfl, rfl, [("b0", .u64 1), ("b1", .u64 0)], rfl, rfl, rfl⟩⟩,
          ?_⟩
  rintro ⟨s, i, _, hdom, hna⟩
  rcases hdom with ⟨hnm, pEnv, hp, _⟩
  exact False.elim (hna ⟨hnm, pEnv, hp, rfl⟩)

end Rv64AdmissionProof

/-! ============================================================================
    Exact Pushforward Finite-Distribution Law & Mandatory Negative Refutations
    ============================================================================ -/

namespace FiniteDistCorpus

/-- Exact canonical rational `1/4`. -/
def ratQuarter : CanonRat where
  num := 1
  den := 4
  denPos := by decide
  coprime := by decide
  zeroNorm := fun h => by cases h

/-- Exact canonical rational `1/2`. -/
def ratHalf : CanonRat where
  num := 1
  den := 2
  denPos := by decide
  coprime := by decide
  zeroNorm := fun h => by cases h

/-- Target finite distribution entries `{0: 1/4, 1: 1/4, 2: 1/2}` over exact `CanonRat`. -/
def targetEntries : List (Nat × CanonRat) :=
  [(0, ratQuarter), (1, ratQuarter), (2, ratHalf)]

/-- Direct instantiation of `WrelaCore.Core.TracesAndDist.NormalizedDist` for `{0: 1/4, 1: 1/4, 2: 1/2}`. -/
theorem targetEntries_normalized : NormalizedDist targetEntries := by
  refine ⟨by decide, ?_, by decide⟩
  intro p hp
  simp only [targetEntries, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> decide

/-- Target `FinDist Nat` constructed directly from `targetEntries`. -/
def targetFinDist : FinDist Nat where
  entries := targetEntries.map (fun p => (p.1, canonRatToNNRat p.2))
  sumOne := by decide

theorem mkNormalizedDist_target_ok : mkNormalizedDist targetEntries = .ok targetFinDist := rfl

/-- Extract the two explicit fair bits `(b0, b1)` from a 2-bit fair entropy tape `bv : BitVec 2`. -/
def tapeBit0 (bv : BitVec 2) : Word := if bv.getLsbD 1 then 1#64 else 0#64
def tapeBit1 (bv : BitVec 2) : Word := if bv.getLsbD 0 then 1#64 else 0#64

/-- Deterministic sampler function realized by `candidateWords` over 2 explicit fair bits. -/
def rv64Sample (bv : BitVec 2) : Nat :=
  if bv.getLsbD 1 then 2 else if bv.getLsbD 0 then 1 else 0

/-- Soundness bridge: for EVERY 2-bit entropy tape `bv : BitVec 2`, running the real RV64IM
    binary `candidateWords` on `(tapeBit0 bv, tapeBit1 bv)` halts in 7 steps with
    `x10.toNat = rv64Sample bv` and `x11 = 0`. -/
theorem rv64_matches_sampler (bv : BitVec 2)
    (entropyTape : Nat → Word) (seedOpstTape : Nat → SeedOpst) :
    let inp : PureInput := { arrays := [], scalars := [tapeBit0 bv, tapeBit1 bv] }
    ∃ s',
      stepN 7 (initPureStateAtFrame standardFrame candidateWords inp entropyTape seedOpstTape) = some s' ∧
      s'.pc = HALT_ADDR ∧
      s'.getReg .x11 = 0#64 ∧
      (s'.getReg .x10).toNat = rv64Sample bv := by
  intro inp
  have hb0 : (tapeBit0 bv).toNat ≤ 1 := by
    unfold tapeBit0; cases bv.getLsbD 1 <;> decide
  have hb1 : (tapeBit1 bv).toNat ≤ 1 := by
    unfold tapeBit1; cases bv.getLsbD 0 <;> decide
  obtain ⟨s', hStepN, hPc, _, hx11, hx10⟩ :=
    finiteDist_rv64_exec (tapeBit0 bv) (tapeBit1 bv) hb0 hb1 entropyTape seedOpstTape
  refine ⟨s', hStepN, hPc, hx11, ?_⟩
  rw [hx10]
  unfold tapeBit0 tapeBit1 rv64Sample
  cases bv.getLsbD 1 <;> cases bv.getLsbD 0 <;> decide

private theorem bitvec2_pushforward_equiv (ev : Nat → Bool) :
    NNRat.equiv (probOf (FinDist.map rv64Sample (fairBitDist 2)) ev) (probOf targetFinDist ev) := by
  have hMap : (FinDist.map rv64Sample (fairBitDist 2)).entries =
      [(0, ⟨1, 4, by decide⟩), (1, ⟨1, 4, by decide⟩),
       (2, ⟨1, 4, by decide⟩), (2, ⟨1, 4, by decide⟩)] := rfl
  unfold probOf
  rw [hMap]
  cases h0 : ev 0 <;> cases h1 : ev 1 <;> cases h2 : ev 2 <;>
    simp [targetFinDist, targetEntries, ratQuarter, ratHalf, canonRatToNNRat,
          NNRat.equiv, NNRat.add, NNRat.zero, h0, h1, h2]

/-- Flagship theorem: the real RV64IM binary satisfies BOTH universal safety (`∀ bv, rv64Sample bv ≤ 2`)
    AND exact pushforward measure equality `RealizesDist (fairBitDist 2) rv64Sample targetFinDist`
    (for ALL boolean events `ev : Nat → Bool`, NOT mere support equality!). -/
theorem rv64_realizes_exact_pushforward_dist :
    SafeAndDistRealized (fun _ out => out ≤ 2) (fairBitDist 2) rv64Sample targetFinDist where
  universalSafety := by
    intro bv
    unfold rv64Sample
    cases bv.getLsbD 1 <;> cases bv.getLsbD 0 <;> decide
  distRealized := fun ev => bitvec2_pushforward_equiv ev

/-! ### Mandatory Negative Refutation #1: Wrong Probability Weights with Identical Support -/

/-- Wrong-weight distribution `{0: 1/2, 1: 1/4, 2: 1/4}` with the EXACT SAME support `{0, 1, 2}`
    as `targetFinDist` (`{0: 1/4, 1: 1/4, 2: 1/2}`). -/
def wrongWeightEntries : List (Nat × CanonRat) :=
  [(0, ratHalf), (1, ratQuarter), (2, ratQuarter)]

theorem wrongWeightEntries_normalized : NormalizedDist wrongWeightEntries := by
  refine ⟨by decide, ?_, by decide⟩
  intro p hp
  simp only [wrongWeightEntries, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> decide

def wrongWeightDist : FinDist Nat where
  entries := wrongWeightEntries.map (fun p => (p.1, canonRatToNNRat p.2))
  sumOne := by decide

/-- Both distributions have identical support `{0, 1, 2}` yet exact pushforward measure rejects
    the wrong-weight law! -/
theorem neg_wrong_probability_weights_rejected :
    (targetFinDist.entries.map Prod.fst = wrongWeightDist.entries.map Prod.fst) ∧
    ¬ RealizesDist (fairBitDist 2) rv64Sample wrongWeightDist := by
  refine ⟨rfl, ?_⟩
  intro hReal
  have hEv0 := hReal (fun x => x == 0)
  have hFalse : ¬ NNRat.equiv (probOf (FinDist.map rv64Sample (fairBitDist 2)) (fun x => x == 0))
      (probOf wrongWeightDist (fun x => x == 0)) := by
    decide
  exact hFalse hEv0

/-! ### Mandatory Negative Refutation #2: Exact Uniform Thirds Impossible on Fair Bits -/

/-- For ANY fixed fair-bit budget `k : Nat` and ANY total deterministic function
    `f : BitVec k → Fin 3`, exact uniform thirds `{1/3, 1/3, 1/3}` is mathematically impossible. -/
theorem neg_uniform_thirds_unrealizable_on_fair_bits (k : Nat) (f : BitVec k → Fin 3) :
    ¬ RealizesFairBitUniform3 k f :=
  WrelaCore.Core.TracesAndDist.uniform_thirds_impossible_on_fair_bits k f

/-! ### Mandatory Negative Refutation #3: Approximation Bound Violation Rejected -/

/-- Exact canonical rational `11/10` (`1.1x` approximation ratio). -/
def ratElevenTenths : CanonRat where
  num := 11
  den := 10
  denPos := by decide
  coprime := by decide
  zeroNorm := fun h => by cases h

/-- Concrete behavioral `ApproxSpec`: domain `[0, 1, 2]`, costs `10, 11, 12`, ratio `11/10`.
    Optimum is `0` with cost `10`; threshold is `(11/10) * 10 = 11`.
    Output `1` (cost `11`) is accepted; output `2` (cost `12 > 11`) is formally REJECTED! -/
def concreteApproxSpec : ApproxSpec Nat where
  domain     := [0, 1, 2]
  feasible   := fun x => x ≤ 2
  cost       := fun x => CanonRat.ofNat (10 + x)
  ratio      := ratElevenTenths
  ratioGeOne := by decide
  nonEmpty   := ⟨0, by simp, by decide⟩
  nonNeg     := fun x _ _ => by
    unfold CanonRat.le CanonRat.zero CanonRat.ofNat CanonRat.ofInt
    dsimp only
    omega

theorem approx_within_bound_accepted : concreteApproxSpec.Satisfies 1 := by
  refine ⟨by simp [concreteApproxSpec], by show (1 : Nat) ≤ 2; decide, 0,
          by simp [concreteApproxSpec], by show (0 : Nat) ≤ 2; decide, ?_, by decide⟩
  intro y hy _
  simp only [concreteApproxSpec, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl <;> decide

theorem neg_approximation_bound_violation_rejected :
    ¬ concreteApproxSpec.Satisfies 2 := by
  rintro ⟨_, _, opt, hOptDom, _, hOptMin, hRatio⟩
  have hOptLe0 : CanonRat.le (concreteApproxSpec.cost opt) (concreteApproxSpec.cost 0) :=
    hOptMin 0 (by simp [concreteApproxSpec]) (by show (0 : Nat) ≤ 2; decide)
  simp only [concreteApproxSpec, List.mem_cons, List.not_mem_nil, or_false] at hOptDom
  rcases hOptDom with rfl | rfl | rfl
  · have hBad : ¬ CanonRat.le (CanonRat.ofNat 12) (CanonRat.mul ratElevenTenths (CanonRat.ofNat 10)) := by
      decide
    exact hBad hRatio
  · have hBad : ¬ CanonRat.le (CanonRat.ofNat 11) (CanonRat.ofNat 10) := by decide
    exact hBad hOptLe0
  · have hBad : ¬ CanonRat.le (CanonRat.ofNat 12) (CanonRat.ofNat 10) := by decide
    exact hBad hOptLe0

end FiniteDistCorpus
