/-
  Zero-sorry 6-kernel RV64IM `Solution.lean` for `cas_seed/canonical_v4/v4_counter/spec.wrela`.
  Uses flat `StepReg`/`StepPC`/`StepMem` combinators for O(1) proof-term size and fast elaboration.
-/
import WrelaCore.Core.CanonicalV4

open WrelaCore.Isa.Rv64
open WrelaCore.Semantics
open WrelaCore.Constitution
open WrelaCore.Core.RelationalContract
open WrelaCore.Core.CanonicalV4

def canonicalBehavior : WrelaCore.Core.CanonicalV4.CanonV4Behavior :=
  WrelaCore.Core.CanonicalV4.CanonV4Behavior.transition { name := "v4_counter", states := [{ durability := WrelaCore.Core.CanonicalV4.CanonV4Durability.durable, name := "count", ty := WrelaCore.Core.CanonicalV4.CanonV4Type.u64, initExpr := (WrelaCore.Core.CanonicalV4.CanonV4Expr.u64Lit 0) }, { durability := WrelaCore.Core.CanonicalV4.CanonV4Durability.durable, name := "limit", ty := WrelaCore.Core.CanonicalV4.CanonV4Type.u64, initExpr := (WrelaCore.Core.CanonicalV4.CanonV4Expr.u64Lit 1000) }], handlers := [{ name := "inc", params := [{ name := "delta", ty := WrelaCore.Core.CanonicalV4.CanonV4Type.u64 }], okTy := WrelaCore.Core.CanonicalV4.CanonV4Type.u64, errTy := WrelaCore.Core.CanonicalV4.CanonV4Type.u64, dom := (WrelaCore.Core.CanonicalV4.CanonV4Expr.binOp WrelaCore.Core.CanonicalV4.CanonV4BinOp.le (WrelaCore.Core.CanonicalV4.CanonV4Expr.var "delta") (WrelaCore.Core.CanonicalV4.CanonV4Expr.u64Lit 1000)), accept := (WrelaCore.Core.CanonicalV4.CanonV4Expr.binOp WrelaCore.Core.CanonicalV4.CanonV4BinOp.le (WrelaCore.Core.CanonicalV4.CanonV4Expr.binOp WrelaCore.Core.CanonicalV4.CanonV4BinOp.add (WrelaCore.Core.CanonicalV4.CanonV4Expr.var "count") (WrelaCore.Core.CanonicalV4.CanonV4Expr.var "delta")) (WrelaCore.Core.CanonicalV4.CanonV4Expr.var "limit")), changes := ["count"], emits := [{ name := "ticked", args := [(WrelaCore.Core.CanonicalV4.CanonV4Expr.next "count")] }], ensure := (WrelaCore.Core.CanonicalV4.CanonV4Expr.binOp WrelaCore.Core.CanonicalV4.CanonV4BinOp.and (WrelaCore.Core.CanonicalV4.CanonV4Expr.binOp WrelaCore.Core.CanonicalV4.CanonV4BinOp.eq (WrelaCore.Core.CanonicalV4.CanonV4Expr.var "result") (WrelaCore.Core.CanonicalV4.CanonV4Expr.next "count")) (WrelaCore.Core.CanonicalV4.CanonV4Expr.binOp WrelaCore.Core.CanonicalV4.CanonV4BinOp.eq (WrelaCore.Core.CanonicalV4.CanonV4Expr.next "count") (WrelaCore.Core.CanonicalV4.CanonV4Expr.binOp WrelaCore.Core.CanonicalV4.CanonV4BinOp.add (WrelaCore.Core.CanonicalV4.CanonV4Expr.old "count") (WrelaCore.Core.CanonicalV4.CanonV4Expr.var "delta")))) }], invariants := [(WrelaCore.Core.CanonicalV4.CanonV4Expr.binOp WrelaCore.Core.CanonicalV4.CanonV4BinOp.and (WrelaCore.Core.CanonicalV4.CanonV4Expr.binOp WrelaCore.Core.CanonicalV4.CanonV4BinOp.le (WrelaCore.Core.CanonicalV4.CanonV4Expr.var "count") (WrelaCore.Core.CanonicalV4.CanonV4Expr.var "limit")) (WrelaCore.Core.CanonicalV4.CanonV4Expr.binOp WrelaCore.Core.CanonicalV4.CanonV4BinOp.le (WrelaCore.Core.CanonicalV4.CanonV4Expr.var "limit") (WrelaCore.Core.CanonicalV4.CanonV4Expr.u64Lit 1000000)))], conserves := [(WrelaCore.Core.CanonicalV4.CanonV4Expr.var "limit")], releases := [] }

def canonicalDeploy : WrelaCore.Core.CanonicalV4.CanonV4Deploy :=
  { checkerVersion := 1, target := "rv64im", stepBudget := { linNum := 4, linDen := 1, logMul := 0, quadMul := 0, constVal := 64 }, maxEffects := 1, maxMemBytes := 4096, memoryMode := WrelaCore.Core.CanonicalV4.CanonV4MemoryMode.privateV1, extraConstraints := [("audit_tier", "v4")] }

def candidateWords : List (BitVec 32) :=
  [0x00053283#32, 0x00853303#32, 0x00d283b3#32, 0x02736263#32, 0x00783023#32, 0x00683423#32, 0x0008b023#32, 0x0078b423#32, 0x00000513#32, 0x00038593#32, 0x00100613#32, 0x00008067#32, 0x00583023#32, 0x00683423#32, 0x00100513#32, 0x00100593#32, 0x00000613#32, 0x00008067#32]

def candidateCostBound : WrelaCore.Constitution.CostBound :=
  { alu := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 4 }, mem := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 6 }, branch := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 2 }, mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } }

theorem candidate_words_exact :
  candidateWords = [0x00053283#32, 0x00853303#32, 0x00d283b3#32, 0x02736263#32, 0x00783023#32, 0x00683423#32, 0x0008b023#32, 0x0078b423#32, 0x00000513#32, 0x00038593#32, 0x00100613#32, 0x00008067#32, 0x00583023#32, 0x00683423#32, 0x00100513#32, 0x00100593#32, 0x00000613#32, 0x00008067#32] :=
  rfl

theorem candidate_cost_exact :
  candidateCostBound = { alu := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 4 }, mem := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 6 }, branch := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 2 }, mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } } :=
  rfl

section CounterProof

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

private theorem inv_extract (c l : Word)
    (hInv : evalV4Prop [("count", .u64 c.toNat), ("limit", .u64 l.toNat)]
                       [("count", .u64 c.toNat), ("limit", .u64 l.toNat)]
                       [("count", .u64 c.toNat), ("limit", .u64 l.toNat)]
      (.binOp .and (.binOp .le (.var "count") (.var "limit"))
                   (.binOp .le (.var "limit") (.u64Lit 1000000)))) :
    c.toNat ≤ l.toNat ∧ l.toNat ≤ 1000000 := by
  unfold evalV4Prop at hInv
  simp [CANON_V4_EVAL_FUEL, evalV4Expr, envLookup, evalBinOp, u64InRange] at hInv
  exact hInv

private theorem dom_extract (c l d : Word)
    (hDom : evalV4Prop [("count", .u64 c.toNat), ("limit", .u64 l.toNat)]
                       ([("delta", .u64 d.toNat)] ++ [("count", .u64 c.toNat), ("limit", .u64 l.toNat)])
                       [("count", .u64 c.toNat), ("limit", .u64 l.toNat)]
      (.binOp .le (.var "delta") (.u64Lit 1000))) :
    d.toNat ≤ 1000 := by
  unfold evalV4Prop at hDom
  simp [CANON_V4_EVAL_FUEL, evalV4Expr, envLookup, evalBinOp, u64InRange] at hDom
  exact hDom

private theorem inv_make (c l : Nat) (h1 : c ≤ l) (h2 : l ≤ 1000000) :
    evalV4Prop [("count", .u64 c), ("limit", .u64 l)]
               [("count", .u64 c), ("limit", .u64 l)]
               [("count", .u64 c), ("limit", .u64 l)]
      (.binOp .and (.binOp .le (.var "count") (.var "limit"))
                   (.binOp .le (.var "limit") (.u64Lit 1000000))) := by
  have hb1 : decide (c ≤ l) = true := decide_eq_true h1
  have hb2 : decide (l ≤ 1000000) = true := decide_eq_true h2
  unfold evalV4Prop
  simp [CANON_V4_EVAL_FUEL, evalV4Expr, envLookup, evalBinOp, u64InRange, hb1, hb2]

private abbrev incHandler : CanonV4Handler :=
  { name := "inc"
    params := [{ name := "delta", ty := CanonV4Type.u64 }]
    okTy := CanonV4Type.u64
    errTy := CanonV4Type.u64
    dom := CanonV4Expr.binOp CanonV4BinOp.le (CanonV4Expr.var "delta") (CanonV4Expr.u64Lit 1000)
    accept := CanonV4Expr.binOp CanonV4BinOp.le
      (CanonV4Expr.binOp CanonV4BinOp.add (CanonV4Expr.var "count") (CanonV4Expr.var "delta"))
      (CanonV4Expr.var "limit")
    changes := ["count"]
    emits := [{ name := "ticked", args := [CanonV4Expr.next "count"] }]
    ensure := CanonV4Expr.binOp CanonV4BinOp.and
      (CanonV4Expr.binOp CanonV4BinOp.eq (CanonV4Expr.var "result") (CanonV4Expr.next "count"))
      (CanonV4Expr.binOp CanonV4BinOp.eq (CanonV4Expr.next "count")
        (CanonV4Expr.binOp CanonV4BinOp.add (CanonV4Expr.old "count") (CanonV4Expr.var "delta"))) }

theorem candidate_total_correct :
  WrelaCore.Core.CanonicalV4.TotalCorrectV4Rv64 WrelaCore.Constitution.standardFrame canonicalBehavior candidateWords candidateCostBound := by
  refine ⟨⟨by decide, by decide, by decide, by decide⟩, by decide, by decide, by decide, ?_, ?_⟩
  · intro h hh
    simp [canonicalBehavior] at hh
    subst hh
    refine ⟨by decide, ?_, ?_⟩
    · intro p hp; simp at hp; subst hp; rfl
    · intro ec hec; simp at hec; subst hec; decide
  · intro st hIdx hh a0 a1 a2 entropyTape seedOpstTape
    dsimp only
    intro hStLen hInv hDom
    have hh0 : hIdx = 0 := by simp [canonicalBehavior] at hh; omega
    subst hh0
    rcases st with _ | ⟨wc, st1⟩
    · simp [canonicalBehavior] at hStLen
    rcases st1 with _ | ⟨wl, st2⟩
    · simp [canonicalBehavior] at hStLen
    rcases st2 with _ | ⟨_, _⟩
    · have hInvE := hInv _ (List.Mem.head _)
      have ⟨hcLeL, hlLeM⟩ := inv_extract wc wl hInvE
      have hdLeK : a0.toNat ≤ 1000 := by
        rcases hDom with ⟨h', hh', _, pEnv, hpEnv, hDomE⟩
        simp [canonicalBehavior] at hh'
        subst hh'
        have hpEq : pEnv = [("delta", .u64 a0.toNat)] := by
          simp [bindParams, wordToV4Val] at hpEnv
          exact hpEnv.symm
        subst hpEq
        exact dom_extract wc wl a0 hDomE
      have hSumBound : wc.toNat + a0.toNat < 2 ^ 64 := by omega
      have hSumToNat : (wc + a0).toNat = wc.toNat + a0.toNat := by
        rw [BitVec.toNat_add, Nat.mod_eq_of_lt hSumBound]
      let s0 := initMachineStateAtFrame standardFrame candidateWords [wc, wl] 0#64 a0 a1 a2 entropyTape seedOpstTape
      have hcode0 : s0.code = loadWords CODE_BASE candidateWords := rfl
      have hpc0 : s0.pc = CODE_BASE := rfl
      have hcost0 : s0.cost = CostVec.zero := rfl
      have hmem0 : s0.mem = initMemWords IN_BASE [wc, wl] := rfl
      have hLd0 : readDword (initMemWords IN_BASE [wc, wl]) (IN_BASE + BitVec.signExtend 64 0#12) = wc := by
        have h := readDword_initMemWords IN_BASE [wc, wl] 0 (by simp) (by simp)
        simpa using h
      have hLd1 : readDword (initMemWords IN_BASE [wc, wl]) (IN_BASE + BitVec.signExtend 64 8#12) = wl := by
        have h := readDword_initMemWords IN_BASE [wc, wl] 1 (by simp) (by simp)
        simpa using h
      -- Inst 0: LD x5, 0(x10)
      obtain ⟨s1, hs1, hpc1, hcode1, hmem1, hcost1, hreg1⟩ := mk_step_reg (by
        have hf : s0.code s0.pc = some (encode (.LD .x5 .x10 0#12)) := by
          rw [hcode0, hpc0]; simpa using fetch_at 0 (.LD .x5 .x10 0#12) rfl (by decide)
        have hst := step_LD s0 .x5 .x10 0#12 hf (by change isValidAlignedAddr (IN_BASE + BitVec.signExtend 64 0#12) 8 = true; decide)
        have hx10 : s0.getReg .x10 = IN_BASE := rfl
        rw [hpc0, hmem0, hx10, hLd0] at hst
        exact hst) (by decide)
      rw [hcode0] at hcode1; rw [hmem0] at hmem1; rw [hcost0] at hcost1
      -- Inst 1: LD x6, 8(x10)
      obtain ⟨s2, hs2, hpc2, hcode2, hmem2, hcost2, hreg2⟩ := mk_step_reg (by
        have hf : s1.code s1.pc = some (encode (.LD .x6 .x10 8#12)) := by
          rw [hcode1, hpc1]; exact fetch_at 1 (.LD .x6 .x10 8#12) rfl (by decide)
        have hx10 : s1.getReg .x10 = IN_BASE := by rw [hreg1]; rfl
        have hst := step_LD s1 .x6 .x10 8#12 hf (by rw [hx10]; decide)
        rw [hpc1, hmem1, hx10, hLd1] at hst
        simpa [show (CODE_BASE + 4#64) + 4#64 = CODE_BASE + 8#64 by decide] using hst) (by decide)
      rw [hcode1] at hcode2; rw [hmem1] at hmem2; rw [hcost1] at hcost2
      -- Inst 2: ADD x7, x5, x13
      obtain ⟨s3, hs3, hpc3, hcode3, hmem3, hcost3, hreg3⟩ := mk_step_reg (by
        have hf : s2.code s2.pc = some (encode (.ADD .x7 .x5 .x13)) := by
          rw [hcode2, hpc2]; exact fetch_at 2 (.ADD .x7 .x5 .x13) rfl (by decide)
        have hx5 : s2.getReg .x5 = wc := by rw [hreg2]; simp [hreg1]
        have hx13 : s2.getReg .x13 = a0 := by rw [hreg2]; simp [hreg1]; rfl
        have hst := step_ADD s2 .x7 .x5 .x13 hf
        rw [hpc2, hx5, hx13] at hst
        simpa [show (CODE_BASE + 8#64) + 4#64 = CODE_BASE + 12#64 by decide] using hst) (by decide)
      rw [hcode2] at hcode3; rw [hmem2] at hmem3; rw [hcost2] at hcost3
      have hx1_3 : s3.getReg .x1 = HALT_ADDR := by rw [hreg3]; simp [hreg2, hreg1]; rfl
      have hx5_3 : s3.getReg .x5 = wc := by rw [hreg3]; simp [hreg2, hreg1]
      have hx6_3 : s3.getReg .x6 = wl := by rw [hreg3]; simp [hreg2]
      have hx7_3 : s3.getReg .x7 = wc + a0 := by rw [hreg3]; rfl
      have hx16_3 : s3.getReg .x16 = OUT_BASE := by rw [hreg3]; simp [hreg2, hreg1]; rfl
      have hx17_3 : s3.getReg .x17 = EFFECT_BASE := by rw [hreg3]; simp [hreg2, hreg1]; rfl
      -- Inst 3: BLTU x6, x7, 36
      by_cases hRej : BitVec.ult wl (wc + a0) = true
      · -- Reject path: inst 12..17
        obtain ⟨s4, hs4, hpc4, hcode4, hmem4, hcost4, hreg4⟩ := mk_step_pc (by
          have hf : s3.code s3.pc = some (encode (.BLTU .x6 .x7 36#13)) := by
            rw [hcode3, hpc3]; exact fetch_at 3 (.BLTU .x6 .x7 36#13) rfl (by decide)
          have hst := step_BLTU s3 .x6 .x7 36#13 hf rfl (fun _ => by rw [hpc3]; decide)
          rw [hx6_3, hx7_3, hRej, hpc3] at hst
          simpa [show (CODE_BASE + 12#64) + BitVec.signExtend 64 36#13 = CODE_BASE + 48#64 by decide] using hst)
        rw [hcode3] at hcode4; rw [hmem3] at hmem4; rw [hcost3] at hcost4
        -- Inst 12: SD x16, x5, 0
        obtain ⟨s5, hs5, hpc5, hcode5, hmem5, hcost5, hreg5⟩ := mk_step_mem (by
          have hf : s4.code s4.pc = some (encode (.SD .x16 .x5 0#12)) := by
            rw [hcode4, hpc4]; exact fetch_at 12 (.SD .x16 .x5 0#12) rfl (by decide)
          have hst := step_SD s4 .x16 .x5 0#12 hf (by rw [hreg4, hx16_3]; decide)
          rw [hpc4, hreg4, hx16_3, hreg4, hx5_3] at hst
          simpa [show (CODE_BASE + 48#64) + 4#64 = CODE_BASE + 52#64 by decide] using hst)
        rw [hcode4] at hcode5; rw [hcost4] at hcost5
        -- Inst 13: SD x16, x6, 8
        obtain ⟨s6, hs6, hpc6, hcode6, hmem6, hcost6, hreg6⟩ := mk_step_mem (by
          have hf : s5.code s5.pc = some (encode (.SD .x16 .x6 8#12)) := by
            rw [hcode5, hpc5]; exact fetch_at 13 (.SD .x16 .x6 8#12) rfl (by decide)
          have hst := step_SD s5 .x16 .x6 8#12 hf (by rw [hreg5, hreg4, hx16_3]; decide)
          simp only [hpc5, hreg5, hreg4, hx16_3, hx6_3] at hst
          simpa [show (CODE_BASE + 52#64) + 4#64 = CODE_BASE + 56#64 by decide] using hst)
        rw [hcode5] at hcode6; rw [hcost5] at hcost6
        -- Inst 14: ADDI x10, x0, 1
        obtain ⟨s7, hs7, hpc7, hcode7, hmem7, hcost7, hreg7⟩ := mk_step_reg (by
          have hf : s6.code s6.pc = some (encode (.ADDI .x10 .x0 1#12)) := by
            rw [hcode6, hpc6]; exact fetch_at 14 (.ADDI .x10 .x0 1#12) rfl (by decide)
          have hst := step_ADDI s6 .x10 .x0 1#12 hf
          rw [hpc6] at hst
          simpa [show (CODE_BASE + 56#64) + 4#64 = CODE_BASE + 60#64 by decide,
                 show s6.getReg .x0 + BitVec.signExtend 64 1#12 = 1#64 by simp] using hst) (by decide)
        rw [hcode6] at hcode7; rw [hcost6] at hcost7
        -- Inst 15: ADDI x11, x0, 1
        obtain ⟨s8, hs8, hpc8, hcode8, hmem8, hcost8, hreg8⟩ := mk_step_reg (by
          have hf : s7.code s7.pc = some (encode (.ADDI .x11 .x0 1#12)) := by
            rw [hcode7, hpc7]; exact fetch_at 15 (.ADDI .x11 .x0 1#12) rfl (by decide)
          have hst := step_ADDI s7 .x11 .x0 1#12 hf
          rw [hpc7] at hst
          simpa [show (CODE_BASE + 60#64) + 4#64 = CODE_BASE + 64#64 by decide,
                 show s7.getReg .x0 + BitVec.signExtend 64 1#12 = 1#64 by simp] using hst) (by decide)
        rw [hcode7] at hcode8; rw [hcost7] at hcost8
        -- Inst 16: ADDI x12, x0, 0
        obtain ⟨s9, hs9, hpc9, hcode9, hmem9, hcost9, hreg9⟩ := mk_step_reg (by
          have hf : s8.code s8.pc = some (encode (.ADDI .x12 .x0 0#12)) := by
            rw [hcode8, hpc8]; exact fetch_at 16 (.ADDI .x12 .x0 0#12) rfl (by decide)
          have hst := step_ADDI s8 .x12 .x0 0#12 hf
          rw [hpc8] at hst
          simpa [show (CODE_BASE + 64#64) + 4#64 = CODE_BASE + 68#64 by decide,
                 show s8.getReg .x0 + BitVec.signExtend 64 0#12 = 0#64 by simp] using hst) (by decide)
        rw [hcode8] at hcode9; rw [hcost8] at hcost9
        -- Inst 17: JALR x0, x1, 0
        obtain ⟨s10, hs10, hpc10, _, hmem10, hcost10, hreg10⟩ := mk_step_ret (by
          have hf : s9.code s9.pc = some (encode (.JALR .x0 .x1 0#12)) := by
            rw [hcode9, hpc9]; exact fetch_at 17 (.JALR .x0 .x1 0#12) rfl (by decide)
          have hx1 : s9.getReg .x1 = HALT_ADDR := by rw [hreg9]; simp [hreg8, hreg7, hreg6, hreg5, hreg4, hx1_3]
          have hst := step_JALR s9 .x0 .x1 0#12 hf (by rw [hx1]; decide)
          rw [hx1] at hst
          simpa [show (HALT_ADDR + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64 = HALT_ADDR by decide] using hst)
        rw [hcost9] at hcost10
        have hmem_fin : s10.mem = writeDword (writeDword s4.mem OUT_BASE wc) (OUT_BASE + 8#64) wl := by
          rw [hmem10, hmem9, hmem8, hmem7, hmem6, hmem5]
        have hOut0 : readDword s10.mem (OUT_BASE + BitVec.ofNat 64 (8 * 0)) = wc := by
          rw [hmem_fin, readDword_writeDword_disjoint _ _ _ _ (by decide) (by decide) (by decide)]
          have heq : OUT_BASE + BitVec.ofNat 64 (8 * 0) = OUT_BASE := by decide
          rw [heq, readDword_writeDword_same]
        have hOut1 : readDword s10.mem (OUT_BASE + BitVec.ofNat 64 (8 * 1)) = wl := by
          rw [hmem_fin]
          have heq : OUT_BASE + BitVec.ofNat 64 (8 * 1) = OUT_BASE + 8#64 := by decide
          rw [heq, readDword_writeDword_same]
        have hPost : readOutWordsAt standardFrame.outBase s10.mem 2 = [wc, wl] := by
          change [readDword s10.mem (OUT_BASE + BitVec.ofNat 64 (8 * 0)),
                  readDword s10.mem (OUT_BASE + BitVec.ofNat 64 (8 * 1))] = [wc, wl]
          rw [hOut0, hOut1]
        have hGt : wl.toNat < wc.toNat + a0.toNat := by rw [← hSumToNat]; simpa [BitVec.ult] using hRej
        have hx12_10 : s10.getReg .x12 = 0#64 := by rw [hreg10, hreg9]; rfl
        have hx10_10 : s10.getReg .x10 = 1#64 := by rw [hreg10, hreg9]; simp [hreg8, hreg7]
        refine ⟨10, s10, [], ?_, hpc10, ?_, ?_, ?_, ?_, ?_⟩
        · rw [stepN_cons 9 s0 s1 hs1, stepN_cons 8 s1 s2 hs2, stepN_cons 7 s2 s3 hs3,
              stepN_cons 6 s3 s4 hs4, stepN_cons 5 s4 s5 hs5, stepN_cons 4 s5 s6 hs6,
              stepN_cons 3 s6 s7 hs7, stepN_cons 2 s7 s8 hs8, stepN_cons 1 s8 s9 hs9,
              stepN_cons 0 s9 s10 hs10]; rfl
        · rw [hcost10]; exact ⟨by decide, by decide, by decide, by decide⟩
        · rw [hx12_10]; decide
        · simp [hx12_10, readEffectsAt, rv64EffectsToV4?]
        · intro invE hinvE
          simp [canonicalBehavior] at hinvE
          subst hinvE
          dsimp only [List.length]
          rw [hPost]
          simp only [wordsToStateEnv, wordToV4Val, List.zip, List.map]
          exact inv_make wc.toNat wl.toNat hcLeL hlLeM
        · have hx10F : (s10.getReg .x10 == 0#64) = false := by rw [hx10_10]; decide
          dsimp only [List.length]
          simp only [hx10F, Bool.false_eq_true, ↓reduceIte, hPost]
          refine ⟨incHandler, by simp [canonicalBehavior, incHandler], rfl, [("delta", wordToV4Val a0)], rfl, ?_, ?_, rfl, rfl⟩
          · intro sf _ _; rfl
          · intro hAcc
            unfold evalV4Prop at hAcc
            have hLt64 : wc.toNat + a0.toNat < 18446744073709551616 := by omega
            simp [canonicalBehavior, incHandler, wordsToStateEnv, CANON_V4_EVAL_FUEL, evalV4Expr, envLookup, evalBinOp, wordToV4Val, u64InRange, hLt64] at hAcc
            omega
      · -- Accept path: inst 4..11
        have hRejF : BitVec.ult wl (wc + a0) = false := by cases h : BitVec.ult wl (wc + a0) <;> simp_all
        obtain ⟨s4, hs4, hpc4, hcode4, hmem4, hcost4, hreg4⟩ := mk_step_pc (by
          have hf : s3.code s3.pc = some (encode (.BLTU .x6 .x7 36#13)) := by
            rw [hcode3, hpc3]; exact fetch_at 3 (.BLTU .x6 .x7 36#13) rfl (by decide)
          have hst := step_BLTU s3 .x6 .x7 36#13 hf rfl (fun _ => by rw [hpc3]; decide)
          rw [hx6_3, hx7_3, hRejF, hpc3] at hst
          simpa [show (CODE_BASE + 12#64) + 4#64 = CODE_BASE + 16#64 by decide] using hst)
        rw [hcode3] at hcode4; rw [hmem3] at hmem4; rw [hcost3] at hcost4
        -- Inst 4: SD x16, x7, 0
        obtain ⟨s5, hs5, hpc5, hcode5, hmem5, hcost5, hreg5⟩ := mk_step_mem (by
          have hf : s4.code s4.pc = some (encode (.SD .x16 .x7 0#12)) := by
            rw [hcode4, hpc4]; exact fetch_at 4 (.SD .x16 .x7 0#12) rfl (by decide)
          have hst := step_SD s4 .x16 .x7 0#12 hf (by rw [hreg4, hx16_3]; decide)
          rw [hpc4, hreg4, hx16_3, hreg4, hx7_3] at hst
          simpa [show (CODE_BASE + 16#64) + 4#64 = CODE_BASE + 20#64 by decide] using hst)
        rw [hcode4] at hcode5; rw [hcost4] at hcost5
        -- Inst 5: SD x16, x6, 8
        obtain ⟨s6, hs6, hpc6, hcode6, hmem6, hcost6, hreg6⟩ := mk_step_mem (by
          have hf : s5.code s5.pc = some (encode (.SD .x16 .x6 8#12)) := by
            rw [hcode5, hpc5]; exact fetch_at 5 (.SD .x16 .x6 8#12) rfl (by decide)
          have hst := step_SD s5 .x16 .x6 8#12 hf (by rw [hreg5, hreg4, hx16_3]; decide)
          simp only [hpc5, hreg5, hreg4, hx16_3, hx6_3] at hst
          simpa [show (CODE_BASE + 20#64) + 4#64 = CODE_BASE + 24#64 by decide] using hst)
        rw [hcode5] at hcode6; rw [hcost5] at hcost6
        -- Inst 6: SD x17, x0, 0
        obtain ⟨s7, hs7, hpc7, hcode7, hmem7, hcost7, hreg7⟩ := mk_step_mem (by
          have hf : s6.code s6.pc = some (encode (.SD .x17 .x0 0#12)) := by
            rw [hcode6, hpc6]; exact fetch_at 6 (.SD .x17 .x0 0#12) rfl (by decide)
          have hst := step_SD s6 .x17 .x0 0#12 hf (by rw [hreg6, hreg5, hreg4, hx17_3]; decide)
          rw [hpc6, hreg6, hreg5, hreg4, hx17_3] at hst
          simpa [show (CODE_BASE + 24#64) + 4#64 = CODE_BASE + 28#64 by decide] using hst)
        rw [hcode6] at hcode7; rw [hcost6] at hcost7
        -- Inst 7: SD x17, x7, 8
        obtain ⟨s8, hs8, hpc8, hcode8, hmem8, hcost8, hreg8⟩ := mk_step_mem (by
          have hf : s7.code s7.pc = some (encode (.SD .x17 .x7 8#12)) := by
            rw [hcode7, hpc7]; exact fetch_at 7 (.SD .x17 .x7 8#12) rfl (by decide)
          have hst := step_SD s7 .x17 .x7 8#12 hf (by rw [hreg7, hreg6, hreg5, hreg4, hx17_3]; decide)
          simp only [hpc7, hreg7, hreg6, hreg5, hreg4, hx17_3, hx7_3] at hst
          simpa [show (CODE_BASE + 28#64) + 4#64 = CODE_BASE + 32#64 by decide] using hst)
        rw [hcode7] at hcode8; rw [hcost7] at hcost8
        -- Inst 8: ADDI x10, x0, 0
        obtain ⟨s9, hs9, hpc9, hcode9, hmem9, hcost9, hreg9⟩ := mk_step_reg (by
          have hf : s8.code s8.pc = some (encode (.ADDI .x10 .x0 0#12)) := by
            rw [hcode8, hpc8]; exact fetch_at 8 (.ADDI .x10 .x0 0#12) rfl (by decide)
          have hst := step_ADDI s8 .x10 .x0 0#12 hf
          rw [hpc8] at hst
          simpa [show (CODE_BASE + 32#64) + 4#64 = CODE_BASE + 36#64 by decide,
                 show s8.getReg .x0 + BitVec.signExtend 64 0#12 = 0#64 by simp] using hst) (by decide)
        rw [hcode8] at hcode9; rw [hcost8] at hcost9
        -- Inst 9: ADDI x11, x7, 0
        obtain ⟨s10, hs10, hpc10, hcode10, hmem10, hcost10, hreg10⟩ := mk_step_reg (by
          have hf : s9.code s9.pc = some (encode (.ADDI .x11 .x7 0#12)) := by
            rw [hcode9, hpc9]; exact fetch_at 9 (.ADDI .x11 .x7 0#12) rfl (by decide)
          have hx7 : s9.getReg .x7 = wc + a0 := by rw [hreg9]; simp [hreg8, hreg7, hreg6, hreg5, hreg4, hx7_3]
          have hst := step_ADDI s9 .x11 .x7 0#12 hf
          rw [hpc9, hx7, add_zero_imm (wc + a0)] at hst
          simpa [show (CODE_BASE + 36#64) + 4#64 = CODE_BASE + 40#64 by decide] using hst) (by decide)
        rw [hcode9] at hcode10; rw [hcost9] at hcost10
        -- Inst 10: ADDI x12, x0, 1
        obtain ⟨s11, hs11, hpc11, hcode11, hmem11, hcost11, hreg11⟩ := mk_step_reg (by
          have hf : s10.code s10.pc = some (encode (.ADDI .x12 .x0 1#12)) := by
            rw [hcode10, hpc10]; exact fetch_at 10 (.ADDI .x12 .x0 1#12) rfl (by decide)
          have hst := step_ADDI s10 .x12 .x0 1#12 hf
          rw [hpc10] at hst
          simpa [show (CODE_BASE + 40#64) + 4#64 = CODE_BASE + 44#64 by decide,
                 show s10.getReg .x0 + BitVec.signExtend 64 1#12 = 1#64 by simp] using hst) (by decide)
        rw [hcode10] at hcode11; rw [hcost10] at hcost11
        -- Inst 11: JALR x0, x1, 0
        obtain ⟨s12, hs12, hpc12, _, hmem12, hcost12, hreg12⟩ := mk_step_ret (by
          have hf : s11.code s11.pc = some (encode (.JALR .x0 .x1 0#12)) := by
            rw [hcode11, hpc11]; exact fetch_at 11 (.JALR .x0 .x1 0#12) rfl (by decide)
          have hx1 : s11.getReg .x1 = HALT_ADDR := by
            rw [hreg11]; simp [hreg10, hreg9, hreg8, hreg7, hreg6, hreg5, hreg4, hx1_3]
          have hst := step_JALR s11 .x0 .x1 0#12 hf (by rw [hx1]; decide)
          rw [hx1] at hst
          simpa [show (HALT_ADDR + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64 = HALT_ADDR by decide] using hst)
        rw [hcost11] at hcost12
        have hmem_fin : s12.mem =
            writeDword
              (writeDword
                (writeDword
                  (writeDword s4.mem OUT_BASE (wc + a0))
                  (OUT_BASE + 8#64) wl)
                EFFECT_BASE 0#64)
              (EFFECT_BASE + 8#64) (wc + a0) := by
          rw [hmem12, hmem11, hmem10, hmem9, hmem8, hmem7, hmem6, hmem5]
        have hOut0 : readDword s12.mem (OUT_BASE + BitVec.ofNat 64 (8 * 0)) = wc + a0 := by
          rw [hmem_fin]
          rw [readDword_writeDword_disjoint _ _ _ _ (by decide) (by decide) (by decide)]
          rw [readDword_writeDword_disjoint _ _ _ _ (by decide) (by decide) (by decide)]
          rw [readDword_writeDword_disjoint _ _ _ _ (by decide) (by decide) (by decide)]
          have heq : OUT_BASE + BitVec.ofNat 64 (8 * 0) = OUT_BASE := by decide
          rw [heq, readDword_writeDword_same]
        have hOut1 : readDword s12.mem (OUT_BASE + BitVec.ofNat 64 (8 * 1)) = wl := by
          rw [hmem_fin]
          rw [readDword_writeDword_disjoint _ _ _ _ (by decide) (by decide) (by decide)]
          rw [readDword_writeDword_disjoint _ _ _ _ (by decide) (by decide) (by decide)]
          have heq : OUT_BASE + BitVec.ofNat 64 (8 * 1) = OUT_BASE + 8#64 := by decide
          rw [heq, readDword_writeDword_same]
        have hEffTag : readDword s12.mem EFFECT_BASE = 0#64 := by
          rw [hmem_fin]
          rw [readDword_writeDword_disjoint _ _ _ _ (by decide) (by decide) (by decide)]
          rw [readDword_writeDword_same]
        have hEffArg0 : readDword s12.mem (EFFECT_BASE + 8#64) = wc + a0 := by
          rw [hmem_fin, readDword_writeDword_same]
        have hPost : readOutWordsAt standardFrame.outBase s12.mem 2 = [wc + a0, wl] := by
          change [readDword s12.mem (OUT_BASE + BitVec.ofNat 64 (8 * 0)),
                  readDword s12.mem (OUT_BASE + BitVec.ofNat 64 (8 * 1))] = [wc + a0, wl]
          rw [hOut0, hOut1]
        have hSumLeL : wc.toNat + a0.toNat ≤ wl.toNat := by
          have hnot : ¬ (wl.toNat < (wc + a0).toNat) := fun h =>
            absurd (by simpa [BitVec.ult] using h : BitVec.ult wl (wc + a0) = true) hRej
          rw [hSumToNat] at hnot
          omega
        have hx10_12 : s12.getReg .x10 = 0#64 := by rw [hreg12, hreg11]; simp [hreg10, hreg9]
        have hx11_12 : s12.getReg .x11 = wc + a0 := by rw [hreg12, hreg11]; simp [hreg10]
        have hx12_12 : s12.getReg .x12 = 1#64 := by rw [hreg12, hreg11]; rfl
        refine ⟨12, s12, [("ticked", [.u64 (wc + a0).toNat])], ?_, hpc12, ?_, ?_, ?_, ?_, ?_⟩
        · rw [stepN_cons 11 s0 s1 hs1, stepN_cons 10 s1 s2 hs2, stepN_cons 9 s2 s3 hs3,
              stepN_cons 8 s3 s4 hs4, stepN_cons 7 s4 s5 hs5, stepN_cons 6 s5 s6 hs6,
              stepN_cons 5 s6 s7 hs7, stepN_cons 4 s7 s8 hs8, stepN_cons 3 s8 s9 hs9,
              stepN_cons 2 s9 s10 hs10, stepN_cons 1 s10 s11 hs11, stepN_cons 0 s11 s12 hs12]; rfl
        · rw [hcost12]; exact ⟨by decide, by decide, by decide, by decide⟩
        · rw [hx12_12]; decide
        · have hx12N : (s12.getReg .x12).toNat = 1 := by rw [hx12_12]; rfl
          simp [hx12N, readEffectsAt, readEffectAt, standardFrame, rv64EffectsToV4?, rv64EffectToV4?,
                canonicalBehavior, hEffTag, hEffArg0, wordToV4Val]
        · intro invE hinvE
          simp [canonicalBehavior] at hinvE
          subst hinvE
          dsimp only [List.length]
          rw [hPost]
          simp only [wordsToStateEnv, wordToV4Val, List.zip, List.map]
          exact inv_make (wc + a0).toNat wl.toNat (by omega) hlLeM
        · dsimp only [List.length]
          simp only [hx10_12, beq_self_eq_true, ↓reduceIte, hx11_12, hPost]
          refine ⟨incHandler, by simp [canonicalBehavior, incHandler], rfl, [("delta", wordToV4Val a0)], rfl, ?_, ?_, ?_, ?_, ?_⟩
          · intro sf hsf hnot
            simp [canonicalBehavior, incHandler] at hsf hnot
            rcases hsf with rfl | rfl
            · exact absurd rfl hnot
            · rfl
          · have hLt64 : wc.toNat + a0.toNat < 18446744073709551616 := by omega
            have hLeB : decide (wc.toNat + a0.toNat ≤ wl.toNat) = true := decide_eq_true hSumLeL
            unfold evalV4Prop
            simp [canonicalBehavior, incHandler, wordsToStateEnv, CANON_V4_EVAL_FUEL, evalV4Expr, envLookup, evalBinOp, wordToV4Val, u64InRange, hLt64, hLeB]
          · simp [canonicalBehavior, incHandler, wordsToStateEnv, CANON_V4_EVAL_FUEL, evalEffectCalls, evalEffectCalls.go,
                  evalEffectCalls.go.evalArgs, evalV4Expr, envLookup, wordToV4Val]
          · have hLt64 : wc.toNat + a0.toNat < 18446744073709551616 := by omega
            unfold evalV4Prop
            have hwv : wordToV4Val (wc + a0) = .u64 (wc.toNat + a0.toNat) := by
              unfold wordToV4Val; rw [hSumToNat]
            simp only [canonicalBehavior, incHandler, wordsToStateEnv, List.zip, List.map, envBind, hwv, wordToV4Val]
            simp [CANON_V4_EVAL_FUEL, evalV4Expr, envLookup, evalBinOp, evalValEq, u64InRange, hLt64]
          · intro c hc
            simp [canonicalBehavior] at hc
            subst hc
            exact ⟨.u64 wl.toNat, rfl, rfl⟩
    · simp [canonicalBehavior] at hStLen

theorem candidate_budget_ok :
  WrelaCore.Core.CanonicalV4.WithinBudgetV4Rv64 canonicalBehavior canonicalDeploy candidateWords candidateCostBound 2 2 := by
  refine ⟨rfl, by decide, rfl, by decide, ⟨by decide, by decide, by decide, by decide⟩,
          by decide, by decide, by decide, by decide, by decide, ?_, ?_, ?_⟩
  · intro h hh
    simp [canonicalBehavior] at hh
    subst hh
    decide
  · intro n _ _
    simp [CostBound.totalSteps, CostBound.eval, CostVec.total, AxisBound.eval,
          CanonV4StepBudget.toAxisBound, ceilDiv, canonicalDeploy, candidateCostBound]
  · intro kv hkv
    simp [canonicalDeploy] at hkv
    subst hkv
    trivial

theorem spec_non_vacuous :
  WrelaCore.Core.CanonicalV4.NonVacuousV4 canonicalBehavior := by
  let s0 : CanonV4Env := [("count", .u64 0), ("limit", .u64 1000)]
  let s1 : CanonV4Env := [("count", .u64 1000), ("limit", .u64 1000)]
  have hInit : (toTransitionContract canonicalBehavior).init s0 := by
    refine ⟨rfl, ?_⟩
    intro sf hsf
    simp [canonicalBehavior] at hsf
    rcases hsf with rfl | rfl
    · exact ⟨.u64 0, rfl, rfl⟩
    · exact ⟨.u64 1000, rfl, rfl⟩
  have hReach0 : Reachable (toTransitionContract canonicalBehavior) s0 :=
    ⟨s0, hInit, ReachableFrom.refl s0⟩
  have hStep01 : (toTransitionContract canonicalBehavior).step s0 ("inc", [.u64 1000]) s1 (.ok (.u64 1000)) [("ticked", [.u64 1000])] := by
    refine ⟨incHandler, by simp [canonicalBehavior, incHandler], rfl, [("delta", .u64 1000)], rfl, ?_, rfl, rfl, rfl, ?_⟩
    · intro sf hsf hnot
      simp [canonicalBehavior, incHandler] at hsf hnot
      rcases hsf with rfl | rfl
      · exact absurd rfl hnot
      · rfl
    · intro c hc
      simp [canonicalBehavior] at hc
      subst hc
      exact ⟨.u64 1000, rfl, rfl⟩
  have hDom0 : (toTransitionContract canonicalBehavior).dom s0 ("inc", [.u64 1000]) :=
    ⟨incHandler, by simp [canonicalBehavior, incHandler], rfl, [("delta", .u64 1000)], rfl, rfl⟩
  have hAcc0 : (toTransitionContract canonicalBehavior).accept s0 ("inc", [.u64 1000]) :=
    ⟨incHandler, by simp [canonicalBehavior, incHandler], rfl, [("delta", .u64 1000)], rfl, rfl⟩
  have hReach1 : Reachable (toTransitionContract canonicalBehavior) s1 :=
    ⟨s0, hInit, ReachableFrom.step (ReachableFrom.refl s0) hDom0 hStep01⟩
  refine ⟨⟨s0, hInit⟩, ⟨s0, ("inc", [.u64 1000]), s1, .u64 1000, [("ticked", [.u64 1000])], hReach0, hDom0, hAcc0, hStep01⟩, ?_⟩
  intro _
  have hDom1 : (toTransitionContract canonicalBehavior).dom s1 ("inc", [.u64 1]) :=
    ⟨incHandler, by simp [canonicalBehavior, incHandler], rfl, [("delta", .u64 1)], rfl, rfl⟩
  have hNotAcc1 : ¬ (toTransitionContract canonicalBehavior).accept s1 ("inc", [.u64 1]) := by
    rintro ⟨h', hh', _, pEnv, hpEnv, hAccE⟩
    simp [canonicalBehavior] at hh'
    subst hh'
    have hpEq : pEnv = [("delta", .u64 1)] := by simp [bindParams] at hpEnv; exact hpEnv.symm
    subst hpEq
    cases hAccE
  refine ⟨s1, ("inc", [.u64 1]), s1, .u64 1, [], hReach1, hDom1, hNotAcc1, ?_⟩
  refine ⟨incHandler, by simp [canonicalBehavior, incHandler], rfl, [("delta", .u64 1)], rfl, ?_, ?_, rfl, rfl⟩
  · intro sf _ _; rfl
  · intro hAccE; cases hAccE

end CounterProof
