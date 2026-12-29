/-
  Zero-sorry RV64IM proof and sequential contract properties for
  `specs/machines/seq_counter.wrela`.

  Scope note:
  This module proves an explicitly SEQUENTIAL single-threaded bounded counter state
  machine (domain bounds, monotonic progression, closed frame preservation, rejection
  rollback, and exact RV64IM total correctness). It is NOT a concurrency, shared-memory,
  or linearizability proof.

  Zero `sorry`, zero custom axioms, zero `native_decide`/`bv_decide`, zero floats.
-/
import WrelaCore.Core.Canonical

open WrelaCore.Isa.Rv64
open WrelaCore.Semantics
open WrelaCore.Constitution
open WrelaCore.Core.RelationalContract
open WrelaCore.Core.Canonical

def canonicalBehavior : WrelaCore.Core.Canonical.CanonBehavior :=
  WrelaCore.Core.Canonical.CanonBehavior.transition { name := "seq_counter", states := [{ durability := WrelaCore.Core.Canonical.CanonDurability.durable, name := "value", ty := WrelaCore.Core.Canonical.CanonType.u64, initExpr := (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) }, { durability := WrelaCore.Core.Canonical.CanonDurability.durable, name := "max_value", ty := WrelaCore.Core.Canonical.CanonType.u64, initExpr := (WrelaCore.Core.Canonical.CanonExpr.u64Lit 10000) }, { durability := WrelaCore.Core.Canonical.CanonDurability.durable, name := "step_count", ty := WrelaCore.Core.Canonical.CanonType.u64, initExpr := (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) }], handlers := [{ name := "increment", params := [{ name := "delta", ty := WrelaCore.Core.Canonical.CanonType.u64 }], okTy := WrelaCore.Core.Canonical.CanonType.u64, errTy := WrelaCore.Core.Canonical.CanonType.u64, dom := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.ge (WrelaCore.Core.Canonical.CanonExpr.var "delta") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "delta") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1000))), accept := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.var "value") (WrelaCore.Core.Canonical.CanonExpr.var "delta")) (WrelaCore.Core.Canonical.CanonExpr.var "max_value")) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.lt (WrelaCore.Core.Canonical.CanonExpr.var "step_count") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1000000))), changes := ["value", "step_count"], emits := [{ name := "incremented", args := [(WrelaCore.Core.Canonical.CanonExpr.next "value"), (WrelaCore.Core.Canonical.CanonExpr.next "step_count")] }], ensure := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "result") (WrelaCore.Core.Canonical.CanonExpr.next "value")) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "value") (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.old "value") (WrelaCore.Core.Canonical.CanonExpr.var "delta"))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "step_count") (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.old "step_count") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.ge (WrelaCore.Core.Canonical.CanonExpr.next "value") (WrelaCore.Core.Canonical.CanonExpr.old "value"))))) }, { name := "read", params := [], okTy := WrelaCore.Core.Canonical.CanonType.u64, errTy := WrelaCore.Core.Canonical.CanonType.u64, dom := (WrelaCore.Core.Canonical.CanonExpr.boolLit true), accept := (WrelaCore.Core.Canonical.CanonExpr.boolLit true), changes := [], emits := [], ensure := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "result") (WrelaCore.Core.Canonical.CanonExpr.old "value")) }], invariants := [(WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "value") (WrelaCore.Core.Canonical.CanonExpr.var "max_value")) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "max_value") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1000000)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "step_count") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1000000))))], conserves := [(WrelaCore.Core.Canonical.CanonExpr.var "max_value")], releases := [] }

def canonicalDeploy : WrelaCore.Core.Canonical.CanonDeploy :=
  { checkerVersion := 1, target := "rv64im", stepBudget := { linNum := 4, linDen := 1, logMul := 0, quadMul := 0, constVal := 64 }, maxEffects := 1, maxMemBytes := 4096, memoryMode := WrelaCore.Core.Canonical.CanonMemoryMode.privateMem, extraConstraints := [("no_seed", "true")] }

def candidateWords : List (BitVec 32) :=
  [0x00053283#32, 0x00853303#32, 0x01053383#32, 0x04061663#32, 0x00d28e33#32, 0x03c36a63#32, 0x000f4eb7#32, 0x240e8e93#32, 0x03d3f463#32, 0x000e0293#32, 0x00138393#32, 0x0008b023#32, 0x0058b423#32, 0x0078b823#32, 0x00000513#32, 0x00028593#32, 0x00100613#32, 0x02000063#32, 0x00100513#32, 0x00100593#32, 0x00000613#32, 0x00000863#32, 0x00000513#32, 0x00028593#32, 0x00000613#32, 0x00583023#32, 0x00683423#32, 0x00783823#32, 0x00008067#32]

def candidateCostBound : WrelaCore.Constitution.CostBound :=
  { alu := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 8 }, mem := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 9 }, branch := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 5 }, mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } }

theorem candidate_words_exact :
  candidateWords = [0x00053283#32, 0x00853303#32, 0x01053383#32, 0x04061663#32, 0x00d28e33#32, 0x03c36a63#32, 0x000f4eb7#32, 0x240e8e93#32, 0x03d3f463#32, 0x000e0293#32, 0x00138393#32, 0x0008b023#32, 0x0058b423#32, 0x0078b823#32, 0x00000513#32, 0x00028593#32, 0x00100613#32, 0x02000063#32, 0x00100513#32, 0x00100593#32, 0x00000613#32, 0x00000863#32, 0x00000513#32, 0x00028593#32, 0x00000613#32, 0x00583023#32, 0x00683423#32, 0x00783823#32, 0x00008067#32] :=
  rfl

theorem candidate_cost_exact :
  candidateCostBound = { alu := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 8 }, mem := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 9 }, branch := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 5 }, mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } } :=
  rfl

section SeqCounterProof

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

private theorem add_one_imm (x : Word) : x + BitVec.signExtend 64 1#12 = x + 1#64 := rfl

private abbrev incHandler : CanonHandler :=
  { name := "increment"
    params := [{ name := "delta", ty := CanonType.u64 }]
    okTy := CanonType.u64
    errTy := CanonType.u64
    dom := CanonExpr.binOp CanonBinOp.and
      (CanonExpr.binOp CanonBinOp.ge (CanonExpr.var "delta") (CanonExpr.u64Lit 1))
      (CanonExpr.binOp CanonBinOp.le (CanonExpr.var "delta") (CanonExpr.u64Lit 1000))
    accept := CanonExpr.binOp CanonBinOp.and
      (CanonExpr.binOp CanonBinOp.le
        (CanonExpr.binOp CanonBinOp.add (CanonExpr.var "value") (CanonExpr.var "delta"))
        (CanonExpr.var "max_value"))
      (CanonExpr.binOp CanonBinOp.lt (CanonExpr.var "step_count") (CanonExpr.u64Lit 1000000))
    changes := ["value", "step_count"]
    emits := [{ name := "incremented", args := [CanonExpr.next "value", CanonExpr.next "step_count"] }]
    ensure := CanonExpr.binOp CanonBinOp.and
      (CanonExpr.binOp CanonBinOp.eq (CanonExpr.var "result") (CanonExpr.next "value"))
      (CanonExpr.binOp CanonBinOp.and
        (CanonExpr.binOp CanonBinOp.eq (CanonExpr.next "value")
          (CanonExpr.binOp CanonBinOp.add (CanonExpr.old "value") (CanonExpr.var "delta")))
        (CanonExpr.binOp CanonBinOp.and
          (CanonExpr.binOp CanonBinOp.eq (CanonExpr.next "step_count")
            (CanonExpr.binOp CanonBinOp.add (CanonExpr.old "step_count") (CanonExpr.u64Lit 1)))
          (CanonExpr.binOp CanonBinOp.ge (CanonExpr.next "value") (CanonExpr.old "value")))) }

private abbrev readHandler : CanonHandler :=
  { name := "read"
    params := []
    okTy := CanonType.u64
    errTy := CanonType.u64
    dom := CanonExpr.boolLit true
    accept := CanonExpr.boolLit true
    changes := []
    emits := []
    ensure := CanonExpr.binOp CanonBinOp.eq (CanonExpr.var "result") (CanonExpr.old "value") }

private theorem inv_extract (wv wm ws : Word)
    (hInv : evalProp [("value", .u64 wv.toNat), ("max_value", .u64 wm.toNat), ("step_count", .u64 ws.toNat)]
                       [("value", .u64 wv.toNat), ("max_value", .u64 wm.toNat), ("step_count", .u64 ws.toNat)]
                       [("value", .u64 wv.toNat), ("max_value", .u64 wm.toNat), ("step_count", .u64 ws.toNat)]
      (.binOp .and (.binOp .le (.var "value") (.var "max_value"))
        (.binOp .and (.binOp .le (.var "max_value") (.u64Lit 1000000))
                     (.binOp .le (.var "step_count") (.u64Lit 1000000))))) :
    wv.toNat ≤ wm.toNat ∧ wm.toNat ≤ 1000000 ∧ ws.toNat ≤ 1000000 := by
  unfold evalProp at hInv
  simp [CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, envLookup, evalBinOp, u64InRange] at hInv
  exact hInv

private theorem inv_make (v m sc : Nat) (h1 : v ≤ m) (h2 : m ≤ 1000000) (h3 : sc ≤ 1000000) :
    evalProp [("value", .u64 v), ("max_value", .u64 m), ("step_count", .u64 sc)]
               [("value", .u64 v), ("max_value", .u64 m), ("step_count", .u64 sc)]
               [("value", .u64 v), ("max_value", .u64 m), ("step_count", .u64 sc)]
      (.binOp .and (.binOp .le (.var "value") (.var "max_value"))
        (.binOp .and (.binOp .le (.var "max_value") (.u64Lit 1000000))
                     (.binOp .le (.var "step_count") (.u64Lit 1000000)))) := by
  have hb1 : decide (v ≤ m) = true := decide_eq_true h1
  have hb2 : decide (m ≤ 1000000) = true := decide_eq_true h2
  have hb3 : decide (sc ≤ 1000000) = true := decide_eq_true h3
  unfold evalProp
  simp [CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, envLookup, evalBinOp, u64InRange, hb1, hb2, hb3]

private theorem dom_inc_extract (wv wm ws wd : Word)
    (hDom : evalProp [("value", .u64 wv.toNat), ("max_value", .u64 wm.toNat), ("step_count", .u64 ws.toNat)]
                       ([("delta", .u64 wd.toNat)] ++ [("value", .u64 wv.toNat), ("max_value", .u64 wm.toNat), ("step_count", .u64 ws.toNat)])
                       [("value", .u64 wv.toNat), ("max_value", .u64 wm.toNat), ("step_count", .u64 ws.toNat)]
      (.binOp .and (.binOp .ge (.var "delta") (.u64Lit 1))
                   (.binOp .le (.var "delta") (.u64Lit 1000)))) :
    1 ≤ wd.toNat ∧ wd.toNat ≤ 1000 := by
  unfold evalProp at hDom
  simp [CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, envLookup, evalBinOp, u64InRange] at hDom
  exact hDom

/-- Reusable proof for the shared 4-instruction store-and-return epilogue (`idx 25..28`).
    Stores `(x5, x6, x7)` to `OUT_BASE[0..2]` and preserves `(x10, x11, x12)` and `EFFECT_BASE[0..2]`. -/
private theorem exec_store_ret (s : MachineState) (wv wm ws : Word)
    (hsc : s.code = loadWords CODE_BASE candidateWords)
    (hpc : s.pc = CODE_BASE + 100#64)
    (hx1 : s.getReg .x1 = HALT_ADDR)
    (hx5 : s.getReg .x5 = wv)
    (hx6 : s.getReg .x6 = wm)
    (hx7 : s.getReg .x7 = ws)
    (hx16 : s.getReg .x16 = OUT_BASE) :
    ∃ s', stepN 4 s = some s' ∧
      s'.pc = HALT_ADDR ∧
      s'.cost = s.cost + { alu := 0, mem := 3, branch := 1, mulDiv := 0 } ∧
      s'.getReg .x10 = s.getReg .x10 ∧
      s'.getReg .x11 = s.getReg .x11 ∧
      s'.getReg .x12 = s.getReg .x12 ∧
      readOutWordsAt standardFrame.outBase s'.mem 3 = [wv, wm, ws] ∧
      readDword s'.mem EFFECT_BASE = readDword s.mem EFFECT_BASE ∧
      readDword s'.mem (EFFECT_BASE + 8#64) = readDword s.mem (EFFECT_BASE + 8#64) ∧
      readDword s'.mem (EFFECT_BASE + 16#64) = readDword s.mem (EFFECT_BASE + 16#64) := by
  obtain ⟨s1, hs1, hpc1, hc1, hm1, hco1, hr1⟩ := mk_step_mem (by
    have hf : s.code s.pc = some (encode (.SD .x16 .x5 0#12)) := by
      rw [hsc, hpc]; exact fetch_at 25 (.SD .x16 .x5 0#12) rfl (by decide)
    have hst := step_SD s .x16 .x5 0#12 hf (by rw [hx16]; decide)
    rw [hpc, hx16, hx5] at hst
    simpa [show (CODE_BASE + 100#64) + 4#64 = CODE_BASE + 104#64 by decide] using hst)
  rw [hsc] at hc1
  obtain ⟨s2, hs2, hpc2, hc2, hm2, hco2, hr2⟩ := mk_step_mem (by
    have hf : s1.code s1.pc = some (encode (.SD .x16 .x6 8#12)) := by
      rw [hc1, hpc1]; exact fetch_at 26 (.SD .x16 .x6 8#12) rfl (by decide)
    have hst := step_SD s1 .x16 .x6 8#12 hf (by rw [hr1, hx16]; decide)
    rw [hpc1, hr1, hx16, hr1, hx6] at hst
    simpa [show (CODE_BASE + 104#64) + 4#64 = CODE_BASE + 108#64 by decide] using hst)
  rw [hc1] at hc2; rw [hco1] at hco2
  obtain ⟨s3, hs3, hpc3, hc3, hm3, hco3, hr3⟩ := mk_step_mem (by
    have hf : s2.code s2.pc = some (encode (.SD .x16 .x7 16#12)) := by
      rw [hc2, hpc2]; exact fetch_at 27 (.SD .x16 .x7 16#12) rfl (by decide)
    have hst := step_SD s2 .x16 .x7 16#12 hf (by rw [hr2, hr1, hx16]; decide)
    rw [hpc2, hr2, hr1, hx16, hr2, hr1, hx7] at hst
    simpa [show (CODE_BASE + 108#64) + 4#64 = CODE_BASE + 112#64 by decide] using hst)
  rw [hc2] at hc3; rw [hco2] at hco3
  obtain ⟨s4, hs4, hpc4, _, hm4, hco4, hr4⟩ := mk_step_ret (by
    have hf : s3.code s3.pc = some (encode (.JALR .x0 .x1 0#12)) := by
      rw [hc3, hpc3]; exact fetch_at 28 (.JALR .x0 .x1 0#12) rfl (by decide)
    have hx1_3 : s3.getReg .x1 = HALT_ADDR := by rw [hr3, hr2, hr1]; exact hx1
    have hst := step_JALR s3 .x0 .x1 0#12 hf (by rw [hx1_3]; decide)
    rw [hx1_3] at hst
    simpa [show (HALT_ADDR + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64 = HALT_ADDR by decide] using hst)
  rw [hco3] at hco4
  have hmem_fin : s4.mem = writeDword (writeDword (writeDword s.mem OUT_BASE wv) (OUT_BASE + 8#64) wm) (OUT_BASE + 16#64) ws := by
    rw [hm4, hm3, hm2, hm1]
  have hOut0 : readDword s4.mem (OUT_BASE + BitVec.ofNat 64 (8 * 0)) = wv := by
    rw [hmem_fin, readDword_writeDword_disjoint _ _ _ _ (by decide) (by decide) (by decide),
        readDword_writeDword_disjoint _ _ _ _ (by decide) (by decide) (by decide)]
    have heq : OUT_BASE + BitVec.ofNat 64 (8 * 0) = OUT_BASE := by decide
    rw [heq, readDword_writeDword_same]
  have hOut1 : readDword s4.mem (OUT_BASE + BitVec.ofNat 64 (8 * 1)) = wm := by
    rw [hmem_fin, readDword_writeDword_disjoint _ _ _ _ (by decide) (by decide) (by decide)]
    have heq : OUT_BASE + BitVec.ofNat 64 (8 * 1) = OUT_BASE + 8#64 := by decide
    rw [heq, readDword_writeDword_same]
  have hOut2 : readDword s4.mem (OUT_BASE + BitVec.ofNat 64 (8 * 2)) = ws := by
    rw [hmem_fin]
    have heq : OUT_BASE + BitVec.ofNat 64 (8 * 2) = OUT_BASE + 16#64 := by decide
    rw [heq, readDword_writeDword_same]
  refine ⟨s4, ?_, hpc4, ?_,
    by rw [hr4, hr3, hr2, hr1], by rw [hr4, hr3, hr2, hr1], by rw [hr4, hr3, hr2, hr1],
    ?_, ?_, ?_, ?_⟩
  · rw [stepN_cons 3 s s1 hs1, stepN_cons 2 s1 s2 hs2, stepN_cons 1 s2 s3 hs3, stepN_cons 0 s3 s4 hs4]; rfl
  · rw [hco4]; simp only [CostVec.add_assoc]; rfl
  · change [readDword s4.mem (OUT_BASE + BitVec.ofNat 64 (8 * 0)),
            readDword s4.mem (OUT_BASE + BitVec.ofNat 64 (8 * 1)),
            readDword s4.mem (OUT_BASE + BitVec.ofNat 64 (8 * 2))] = [wv, wm, ws]
    rw [hOut0, hOut1, hOut2]
  · rw [hmem_fin, readDword_writeDword_disjoint _ _ _ _ (by decide) (by decide) (by decide),
        readDword_writeDword_disjoint _ _ _ _ (by decide) (by decide) (by decide),
        readDword_writeDword_disjoint _ _ _ _ (by decide) (by decide) (by decide)]
  · rw [hmem_fin, readDword_writeDword_disjoint _ _ _ _ (by decide) (by decide) (by decide),
        readDword_writeDword_disjoint _ _ _ _ (by decide) (by decide) (by decide),
        readDword_writeDword_disjoint _ _ _ _ (by decide) (by decide) (by decide)]
  · rw [hmem_fin, readDword_writeDword_disjoint _ _ _ _ (by decide) (by decide) (by decide),
        readDword_writeDword_disjoint _ _ _ _ (by decide) (by decide) (by decide),
        readDword_writeDword_disjoint _ _ _ _ (by decide) (by decide) (by decide)]

/-- Reusable proof for the 8-instruction reject path (`idx 18..21` -> `idx 25..28`). -/
private theorem exec_reject_epi (s : MachineState) (wv wm ws : Word)
    (hsc : s.code = loadWords CODE_BASE candidateWords)
    (hpc : s.pc = CODE_BASE + 72#64)
    (hx1 : s.getReg .x1 = HALT_ADDR)
    (hx5 : s.getReg .x5 = wv)
    (hx6 : s.getReg .x6 = wm)
    (hx7 : s.getReg .x7 = ws)
    (hx16 : s.getReg .x16 = OUT_BASE) :
    ∃ s', stepN 8 s = some s' ∧
      s'.pc = HALT_ADDR ∧
      s'.cost = s.cost + { alu := 3, mem := 3, branch := 2, mulDiv := 0 } ∧
      s'.getReg .x10 = 1#64 ∧
      s'.getReg .x11 = 1#64 ∧
      s'.getReg .x12 = 0#64 ∧
      readOutWordsAt standardFrame.outBase s'.mem 3 = [wv, wm, ws] := by
  obtain ⟨s1, hs1, hpc1, hc1, _, hco1, hr1⟩ := mk_step_reg (by
    have hf : s.code s.pc = some (encode (.ADDI .x10 .x0 1#12)) := by
      rw [hsc, hpc]; exact fetch_at 18 (.ADDI .x10 .x0 1#12) rfl (by decide)
    have hst := step_ADDI s .x10 .x0 1#12 hf
    rw [hpc] at hst
    simpa [show (CODE_BASE + 72#64) + 4#64 = CODE_BASE + 76#64 by decide,
           show s.getReg .x0 + BitVec.signExtend 64 1#12 = 1#64 by simp] using hst) (by decide)
  rw [hsc] at hc1
  obtain ⟨s2, hs2, hpc2, hc2, _, hco2, hr2⟩ := mk_step_reg (by
    have hf : s1.code s1.pc = some (encode (.ADDI .x11 .x0 1#12)) := by
      rw [hc1, hpc1]; exact fetch_at 19 (.ADDI .x11 .x0 1#12) rfl (by decide)
    have hst := step_ADDI s1 .x11 .x0 1#12 hf
    rw [hpc1] at hst
    simpa [show (CODE_BASE + 76#64) + 4#64 = CODE_BASE + 80#64 by decide,
           show s1.getReg .x0 + BitVec.signExtend 64 1#12 = 1#64 by simp] using hst) (by decide)
  rw [hc1] at hc2; rw [hco1] at hco2
  obtain ⟨s3, hs3, hpc3, hc3, _, hco3, hr3⟩ := mk_step_reg (by
    have hf : s2.code s2.pc = some (encode (.ADDI .x12 .x0 0#12)) := by
      rw [hc2, hpc2]; exact fetch_at 20 (.ADDI .x12 .x0 0#12) rfl (by decide)
    have hst := step_ADDI s2 .x12 .x0 0#12 hf
    rw [hpc2] at hst
    simpa [show (CODE_BASE + 80#64) + 4#64 = CODE_BASE + 84#64 by decide,
           show s2.getReg .x0 + BitVec.signExtend 64 0#12 = 0#64 by simp] using hst) (by decide)
  rw [hc2] at hc3; rw [hco2] at hco3
  obtain ⟨s4, hs4, hpc4, hc4, _, hco4, hr4⟩ := mk_step_pc (by
    have hf : s3.code s3.pc = some (encode (.BEQ .x0 .x0 16#13)) := by
      rw [hc3, hpc3]; exact fetch_at 21 (.BEQ .x0 .x0 16#13) rfl (by decide)
    have hst := step_BEQ s3 .x0 .x0 16#13 hf rfl (fun _ => by rw [hpc3]; decide)
    rw [hpc3] at hst
    simpa [show (CODE_BASE + 84#64) + BitVec.signExtend 64 16#13 = CODE_BASE + 100#64 by decide] using hst)
  rw [hc3] at hc4; rw [hco3] at hco4
  obtain ⟨sf, hsf, hpcf, hcostf, hx10f, hx11f, hx12f, hOut, _, _, _⟩ :=
    exec_store_ret s4 wv wm ws hc4 hpc4
      (by rw [hr4, hr3]; simp [hr2, hr1, hx1])
      (by rw [hr4, hr3]; simp [hr2, hr1, hx5])
      (by rw [hr4, hr3]; simp [hr2, hr1, hx6])
      (by rw [hr4, hr3]; simp [hr2, hr1, hx7])
      (by rw [hr4, hr3]; simp [hr2, hr1, hx16])
  refine ⟨sf, ?_, hpcf, ?_, ?_, ?_, ?_, hOut⟩
  · rw [stepN_cons 7 s s1 hs1, stepN_cons 6 s1 s2 hs2, stepN_cons 5 s2 s3 hs3, stepN_cons 4 s3 s4 hs4]
    exact hsf
  · rw [hcostf, hco4]; simp only [CostVec.add_assoc]; rfl
  · rw [hx10f, hr4, hr3]; simp [hr2, hr1]
  · rw [hx11f, hr4, hr3]; simp [hr2]
  · rw [hx12f, hr4, hr3]; rfl

theorem candidate_total_correct :
  WrelaCore.Core.Canonical.TotalCorrectRv64 WrelaCore.Constitution.standardFrame canonicalBehavior candidateWords candidateCostBound := by
  refine ⟨⟨by decide, by decide, by decide, by decide⟩, by decide, by decide, by decide, ?_, ?_⟩
  · intro h hh
    simp [canonicalBehavior] at hh
    rcases hh with rfl | rfl
    · refine ⟨by decide, ?_, ?_⟩
      · intro p hp; simp at hp; subst hp; rfl
      · intro ec hec; simp at hec; subst hec; decide
    · exact ⟨by decide, (fun _ h => by cases h), (fun _ h => by cases h)⟩
  · intro st hIdx hh a0 a1 a2 entropyTape seedOpstTape
    dsimp only
    intro hStLen hInv hDom
    rcases st with _ | ⟨wv, st1⟩
    · simp [canonicalBehavior] at hStLen
    rcases st1 with _ | ⟨wm, st2⟩
    · simp [canonicalBehavior] at hStLen
    rcases st2 with _ | ⟨ws, st3⟩
    · simp [canonicalBehavior] at hStLen
    rcases st3 with _ | ⟨_, _⟩
    · have hInvE := hInv _ (List.Mem.head _)
      have ⟨hvLeM, hmLeMil, hsLeMil⟩ := inv_extract wv wm ws hInvE
      let s0 := initMachineStateAtFrame standardFrame candidateWords [wv, wm, ws]
        (BitVec.ofNat 64 hIdx) a0 a1 a2 entropyTape seedOpstTape
      have hcode0 : s0.code = loadWords CODE_BASE candidateWords := rfl
      have hpc0 : s0.pc = CODE_BASE := rfl
      have hcost0 : s0.cost = CostVec.zero := rfl
      have hmem0 : s0.mem = initMemWords IN_BASE [wv, wm, ws] := rfl
      have hLd0 : readDword (initMemWords IN_BASE [wv, wm, ws]) (IN_BASE + BitVec.signExtend 64 0#12) = wv := by
        simpa using readDword_initMemWords IN_BASE [wv, wm, ws] 0 (by simp) (by simp)
      have hLd1 : readDword (initMemWords IN_BASE [wv, wm, ws]) (IN_BASE + BitVec.signExtend 64 8#12) = wm := by
        simpa using readDword_initMemWords IN_BASE [wv, wm, ws] 1 (by simp) (by simp)
      have hLd2 : readDword (initMemWords IN_BASE [wv, wm, ws]) (IN_BASE + BitVec.signExtend 64 16#12) = ws := by
        simpa using readDword_initMemWords IN_BASE [wv, wm, ws] 2 (by simp) (by simp)
      -- Prologue: LD x5, x6, x7 (idx 0..2)
      obtain ⟨s1, hs1, hpc1, hc1, hm1, hco1, hr1⟩ := mk_step_reg (by
        have hf : s0.code s0.pc = some (encode (.LD .x5 .x10 0#12)) := by
          rw [hcode0, hpc0]; simpa using fetch_at 0 (.LD .x5 .x10 0#12) rfl (by decide)
        have hst := step_LD s0 .x5 .x10 0#12 hf (by change isValidAlignedAddr (IN_BASE + BitVec.signExtend 64 0#12) 8 = true; decide)
        have hx10 : s0.getReg .x10 = IN_BASE := rfl
        rw [hpc0, hmem0, hx10, hLd0] at hst; exact hst) (by decide)
      rw [hcode0] at hc1; rw [hmem0] at hm1; rw [hcost0] at hco1
      obtain ⟨s2, hs2, hpc2, hc2, hm2, hco2, hr2⟩ := mk_step_reg (by
        have hf : s1.code s1.pc = some (encode (.LD .x6 .x10 8#12)) := by
          rw [hc1, hpc1]; exact fetch_at 1 (.LD .x6 .x10 8#12) rfl (by decide)
        have hx10 : s1.getReg .x10 = IN_BASE := by rw [hr1]; rfl
        have hst := step_LD s1 .x6 .x10 8#12 hf (by rw [hx10]; decide)
        rw [hpc1, hm1, hx10, hLd1] at hst
        simpa [show (CODE_BASE + 4#64) + 4#64 = CODE_BASE + 8#64 by decide] using hst) (by decide)
      rw [hc1] at hc2; rw [hm1] at hm2; rw [hco1] at hco2
      obtain ⟨s3, hs3, hpc3, hc3, hm3, hco3, hr3⟩ := mk_step_reg (by
        have hf : s2.code s2.pc = some (encode (.LD .x7 .x10 16#12)) := by
          rw [hc2, hpc2]; exact fetch_at 2 (.LD .x7 .x10 16#12) rfl (by decide)
        have hx10 : s2.getReg .x10 = IN_BASE := by rw [hr2]; simp [hr1]; rfl
        have hst := step_LD s2 .x7 .x10 16#12 hf (by rw [hx10]; decide)
        rw [hpc2, hm2, hx10, hLd2] at hst
        simpa [show (CODE_BASE + 8#64) + 4#64 = CODE_BASE + 12#64 by decide] using hst) (by decide)
      rw [hc2] at hc3; rw [hm2] at hm3; rw [hco2] at hco3
      have hx1_3 : s3.getReg .x1 = HALT_ADDR := by rw [hr3]; simp [hr2, hr1]; rfl
      have hx5_3 : s3.getReg .x5 = wv := by rw [hr3]; simp [hr2, hr1]
      have hx6_3 : s3.getReg .x6 = wm := by rw [hr3]; simp [hr2]
      have hx7_3 : s3.getReg .x7 = ws := by rw [hr3]; rfl
      have hx12_3 : s3.getReg .x12 = BitVec.ofNat 64 hIdx := by rw [hr3]; simp [hr2, hr1]; rfl
      have hx13_3 : s3.getReg .x13 = a0 := by rw [hr3]; simp [hr2, hr1]; rfl
      have hx16_3 : s3.getReg .x16 = OUT_BASE := by rw [hr3]; simp [hr2, hr1]; rfl
      have hx17_3 : s3.getReg .x17 = EFFECT_BASE := by rw [hr3]; simp [hr2, hr1]; rfl
      have hIdxCases : hIdx = 0 ∨ hIdx = 1 := by simp [canonicalBehavior] at hh; omega
      rcases hIdxCases with rfl | rfl
      · -- Handler 0: increment(delta = a0)
        have ⟨hdGe1, hdLeK⟩ : 1 ≤ a0.toNat ∧ a0.toNat ≤ 1000 := by
          rcases hDom with ⟨h', hh', hNm, pEnv, hpEnv, hDomE⟩
          simp [canonicalBehavior] at hh' hNm
          rcases hh' with rfl | rfl
          · have hpEq : pEnv = [("delta", .u64 a0.toNat)] := by
              simp [bindParams, wordToCanonVal] at hpEnv; exact hpEnv.symm
            subst hpEq
            exact dom_inc_extract wv wm ws a0 hDomE
          · simp at hNm
        have hSumBound : wv.toNat + a0.toNat < 2 ^ 64 := by omega
        have hSumToNat : (wv + a0).toNat = wv.toNat + a0.toNat := by
          rw [BitVec.toNat_add, Nat.mod_eq_of_lt hSumBound]
        -- Inst 3: BNE x12, x0, 76 (not taken since x12 = 0)
        obtain ⟨s4, hs4, hpc4, hc4, hm4, hco4, hr4⟩ := mk_step_pc (by
          have hf : s3.code s3.pc = some (encode (.BNE .x12 .x0 76#13)) := by
            rw [hc3, hpc3]; exact fetch_at 3 (.BNE .x12 .x0 76#13) rfl (by decide)
          have hst := step_BNE s3 .x12 .x0 76#13 hf rfl (fun _ => by rw [hpc3]; decide)
          rw [hx12_3, hpc3] at hst
          simpa [show (CODE_BASE + 12#64) + 4#64 = CODE_BASE + 16#64 by decide] using hst)
        rw [hc3] at hc4; rw [hm3] at hm4; rw [hco3] at hco4
        -- Inst 4: ADD x28, x5, x13
        obtain ⟨s5, hs5, hpc5, hc5, hm5, hco5, hr5⟩ := mk_step_reg (by
          have hf : s4.code s4.pc = some (encode (.ADD .x28 .x5 .x13)) := by
            rw [hc4, hpc4]; exact fetch_at 4 (.ADD .x28 .x5 .x13) rfl (by decide)
          have hst := step_ADD s4 .x28 .x5 .x13 hf
          rw [hpc4, hr4, hx5_3, hr4, hx13_3] at hst
          simpa [show (CODE_BASE + 16#64) + 4#64 = CODE_BASE + 20#64 by decide] using hst) (by decide)
        rw [hc4] at hc5; rw [hm4] at hm5; rw [hco4] at hco5
        -- Inst 5: BLTU x6, x28, 52 (jump to idx 18 if max_value < value + delta)
        by_cases hOvf : BitVec.ult wm (wv + a0) = true
        · obtain ⟨s6, hs6, hpc6, hc6, _, hco6, hr6⟩ := mk_step_pc (by
            have hf : s5.code s5.pc = some (encode (.BLTU .x6 .x28 52#13)) := by
              rw [hc5, hpc5]; exact fetch_at 5 (.BLTU .x6 .x28 52#13) rfl (by decide)
            have hx6_5 : s5.getReg .x6 = wm := by rw [hr5]; simp [hr4, hx6_3]
            have hx28_5 : s5.getReg .x28 = wv + a0 := by rw [hr5]; rfl
            have hst := step_BLTU s5 .x6 .x28 52#13 hf rfl (fun _ => by rw [hpc5]; decide)
            rw [hx6_5, hx28_5, hOvf, hpc5] at hst
            simpa [show (CODE_BASE + 20#64) + BitVec.signExtend 64 52#13 = CODE_BASE + 72#64 by decide] using hst)
          rw [hc5] at hc6; rw [hco5] at hco6
          obtain ⟨sf, hsf, hpcf, hcostf, hx10f, hx11f, hx12f, hPost⟩ :=
            exec_reject_epi s6 wv wm ws hc6 hpc6
              (by rw [hr6, hr5]; simp [hr4, hx1_3])
              (by rw [hr6, hr5]; simp [hr4, hx5_3])
              (by rw [hr6, hr5]; simp [hr4, hx6_3])
              (by rw [hr6, hr5]; simp [hr4, hx7_3])
              (by rw [hr6, hr5]; simp [hr4, hx16_3])
          have hGt : wm.toNat < wv.toNat + a0.toNat := by
            rw [← hSumToNat]; simpa [BitVec.ult] using hOvf
          refine ⟨14, sf, [], ?_, hpcf, ?_, ?_, ?_, ?_, ?_⟩
          · rw [stepN_cons 13 s0 s1 hs1, stepN_cons 12 s1 s2 hs2, stepN_cons 11 s2 s3 hs3,
                stepN_cons 10 s3 s4 hs4, stepN_cons 9 s4 s5 hs5, stepN_cons 8 s5 s6 hs6]
            exact hsf
          · rw [hcostf, hco6]; exact ⟨by decide, by decide, by decide, by decide⟩
          · rw [hx12f]; decide
          · simp [hx12f, readEffectsAt, rv64EffectsToCanon?]
          · intro invE hinvE
            simp [canonicalBehavior] at hinvE; subst hinvE
            dsimp only [List.length]; rw [hPost]
            exact inv_make wv.toNat wm.toNat ws.toNat hvLeM hmLeMil hsLeMil
          · have hx10F : (sf.getReg .x10 == 0#64) = false := by rw [hx10f]; decide
            dsimp only [List.length]; simp only [hx10F, Bool.false_eq_true, ↓reduceIte, hPost]
            refine ⟨incHandler, by simp [canonicalBehavior, incHandler], rfl, [("delta", wordToCanonVal a0)], rfl, ?_, ?_, rfl, rfl⟩
            · intro _ _ _; rfl
            · intro hAcc
              unfold evalProp at hAcc
              have hLt64 : wv.toNat + a0.toNat < 18446744073709551616 := by omega
              simp [canonicalBehavior, incHandler, wordsToStateEnv, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr,
                    envLookup, evalBinOp, wordToCanonVal, u64InRange, hLt64] at hAcc
              omega
        · have hOvfF : BitVec.ult wm (wv + a0) = false := by cases h : BitVec.ult wm (wv + a0) <;> simp_all
          have hSumLeM : wv.toNat + a0.toNat ≤ wm.toNat := by
            have hnot : ¬ (wm.toNat < (wv + a0).toNat) := fun h =>
              absurd (by simpa [BitVec.ult] using h : BitVec.ult wm (wv + a0) = true) hOvf
            rw [hSumToNat] at hnot; omega
          obtain ⟨s6, hs6, hpc6, hc6, hm6, hco6, hr6⟩ := mk_step_pc (by
            have hf : s5.code s5.pc = some (encode (.BLTU .x6 .x28 52#13)) := by
              rw [hc5, hpc5]; exact fetch_at 5 (.BLTU .x6 .x28 52#13) rfl (by decide)
            have hx6_5 : s5.getReg .x6 = wm := by rw [hr5]; simp [hr4, hx6_3]
            have hx28_5 : s5.getReg .x28 = wv + a0 := by rw [hr5]; rfl
            have hst := step_BLTU s5 .x6 .x28 52#13 hf rfl (fun _ => by rw [hpc5]; decide)
            rw [hx6_5, hx28_5, hOvfF, hpc5] at hst
            simpa [show (CODE_BASE + 20#64) + 4#64 = CODE_BASE + 24#64 by decide] using hst)
          rw [hc5] at hc6; rw [hm5] at hm6; rw [hco5] at hco6
          -- Inst 6: LUI x29, 0xF4
          obtain ⟨s7, hs7, hpc7, hc7, hm7, hco7, hr7⟩ := mk_step_reg (by
            have hf : s6.code s6.pc = some (encode (.LUI .x29 0x000F4#20)) := by
              rw [hc6, hpc6]; exact fetch_at 6 (.LUI .x29 0x000F4#20) rfl (by decide)
            have hst := step_LUI s6 .x29 0x000F4#20 hf
            rw [hpc6] at hst
            simpa [show (CODE_BASE + 24#64) + 4#64 = CODE_BASE + 28#64 by decide,
                   show BitVec.signExtend 64 (0x000F4#20 ++ 0#12) = 0x000F4000#64 by decide] using hst) (by decide)
          rw [hc6] at hc7; rw [hm6] at hm7; rw [hco6] at hco7
          -- Inst 7: ADDI x29, x29, 0x240 -> 1000000#64
          obtain ⟨s8, hs8, hpc8, hc8, hm8, hco8, hr8⟩ := mk_step_reg (by
            have hf : s7.code s7.pc = some (encode (.ADDI .x29 .x29 0x240#12)) := by
              rw [hc7, hpc7]; exact fetch_at 7 (.ADDI .x29 .x29 0x240#12) rfl (by decide)
            have hx29 : s7.getReg .x29 = 0x000F4000#64 := by rw [hr7]; rfl
            have hst := step_ADDI s7 .x29 .x29 0x240#12 hf
            rw [hpc7, hx29] at hst
            simpa [show (CODE_BASE + 28#64) + 4#64 = CODE_BASE + 32#64 by decide,
                   show 0x000F4000#64 + BitVec.signExtend 64 0x240#12 = 1000000#64 by decide] using hst) (by decide)
          rw [hc7] at hc8; rw [hm7] at hm8; rw [hco7] at hco8
          -- Inst 8: BGEU x7, x29, 40 (jump to idx 18 if step_count >= 1000000)
          by_cases hStepCap : BitVec.ult ws 1000000#64 = false
          · have hGe : !(BitVec.ult ws 1000000#64) = true := by rw [hStepCap]; rfl
            obtain ⟨s9, hs9, hpc9, hc9, _, hco9, hr9⟩ := mk_step_pc (by
              have hf : s8.code s8.pc = some (encode (.BGEU .x7 .x29 40#13)) := by
                rw [hc8, hpc8]; exact fetch_at 8 (.BGEU .x7 .x29 40#13) rfl (by decide)
              have hx7_8 : s8.getReg .x7 = ws := by rw [hr8]; simp [hr7, hr6, hr5, hr4, hx7_3]
              have hx29_8 : s8.getReg .x29 = 1000000#64 := by rw [hr8]; rfl
              have hst := step_BGEU s8 .x7 .x29 40#13 hf rfl (fun _ => by rw [hpc8]; decide)
              rw [hx7_8, hx29_8, hStepCap, hpc8] at hst
              simpa [show (CODE_BASE + 32#64) + BitVec.signExtend 64 40#13 = CODE_BASE + 72#64 by decide] using hst)
            rw [hc8] at hc9; rw [hco8] at hco9
            obtain ⟨sf, hsf, hpcf, hcostf, hx10f, hx11f, hx12f, hPost⟩ :=
              exec_reject_epi s9 wv wm ws hc9 hpc9
                (by rw [hr9, hr8]; simp [hr7, hr6, hr5, hr4, hx1_3])
                (by rw [hr9, hr8]; simp [hr7, hr6, hr5, hr4, hx5_3])
                (by rw [hr9, hr8]; simp [hr7, hr6, hr5, hr4, hx6_3])
                (by rw [hr9, hr8]; simp [hr7, hr6, hr5, hr4, hx7_3])
                (by rw [hr9, hr8]; simp [hr7, hr6, hr5, hr4, hx16_3])
            have hWsGe : 1000000 ≤ ws.toNat := by
              have : ¬ (ws.toNat < (1000000#64 : Word).toNat) := fun h => by
                have ht : BitVec.ult ws 1000000#64 = true := by simpa [BitVec.ult] using h
                rw [ht] at hStepCap; cases hStepCap
              have h1m : (1000000#64 : Word).toNat = 1000000 := rfl
              omega
            refine ⟨17, sf, [], ?_, hpcf, ?_, ?_, ?_, ?_, ?_⟩
            · rw [stepN_cons 16 s0 s1 hs1, stepN_cons 15 s1 s2 hs2, stepN_cons 14 s2 s3 hs3,
                  stepN_cons 13 s3 s4 hs4, stepN_cons 12 s4 s5 hs5, stepN_cons 11 s5 s6 hs6,
                  stepN_cons 10 s6 s7 hs7, stepN_cons 9 s7 s8 hs8, stepN_cons 8 s8 s9 hs9]
              exact hsf
            · rw [hcostf, hco9]; exact ⟨by decide, by decide, by decide, by decide⟩
            · rw [hx12f]; decide
            · simp [hx12f, readEffectsAt, rv64EffectsToCanon?]
            · intro invE hinvE
              simp [canonicalBehavior] at hinvE; subst hinvE
              dsimp only [List.length]; rw [hPost]
              exact inv_make wv.toNat wm.toNat ws.toNat hvLeM hmLeMil hsLeMil
            · have hx10F : (sf.getReg .x10 == 0#64) = false := by rw [hx10f]; decide
              dsimp only [List.length]; simp only [hx10F, Bool.false_eq_true, ↓reduceIte, hPost]
              refine ⟨incHandler, by simp [canonicalBehavior, incHandler], rfl, [("delta", wordToCanonVal a0)], rfl, ?_, ?_, rfl, rfl⟩
              · intro _ _ _; rfl
              · intro hAcc
                unfold evalProp at hAcc
                have hLt64 : wv.toNat + a0.toNat < 18446744073709551616 := by omega
                simp [canonicalBehavior, incHandler, wordsToStateEnv, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr,
                      envLookup, evalBinOp, wordToCanonVal, u64InRange, hLt64] at hAcc
                omega
          · -- Accept path: idx 9..17 -> shared store_ret idx 25..28
            have hUltT : BitVec.ult ws 1000000#64 = true := by cases h : BitVec.ult ws 1000000#64 <;> simp_all
            have hWsLt : ws.toNat < 1000000 := by
              have h1 : ws.toNat < (1000000#64 : Word).toNat := by simpa [BitVec.ult] using hUltT
              have h1m : (1000000#64 : Word).toNat = 1000000 := rfl
              omega
            have hWs1ToNat : (ws + 1#64).toNat = ws.toNat + 1 := by
              rw [BitVec.toNat_add, show (1#64 : Word).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
            obtain ⟨s9, hs9, hpc9, hc9, hm9, hco9, hr9⟩ := mk_step_pc (by
              have hf : s8.code s8.pc = some (encode (.BGEU .x7 .x29 40#13)) := by
                rw [hc8, hpc8]; exact fetch_at 8 (.BGEU .x7 .x29 40#13) rfl (by decide)
              have hx7_8 : s8.getReg .x7 = ws := by rw [hr8]; simp [hr7, hr6, hr5, hr4, hx7_3]
              have hx29_8 : s8.getReg .x29 = 1000000#64 := by rw [hr8]; rfl
              have hst := step_BGEU s8 .x7 .x29 40#13 hf rfl (fun _ => by rw [hpc8]; decide)
              rw [hx7_8, hx29_8, hUltT, hpc8] at hst
              simpa [show (CODE_BASE + 32#64) + 4#64 = CODE_BASE + 36#64 by decide] using hst)
            rw [hc8] at hc9; rw [hm8] at hm9; rw [hco8] at hco9
            -- Inst 9: ADDI x5, x28, 0
            obtain ⟨s10, hs10, hpc10, hc10, hm10, hco10, hr10⟩ := mk_step_reg (by
              have hf : s9.code s9.pc = some (encode (.ADDI .x5 .x28 0#12)) := by
                rw [hc9, hpc9]; exact fetch_at 9 (.ADDI .x5 .x28 0#12) rfl (by decide)
              have hx28_9 : s9.getReg .x28 = wv + a0 := by rw [hr9, hr8]; simp [hr7, hr6, hr5]
              have hst := step_ADDI s9 .x5 .x28 0#12 hf
              rw [hpc9, hx28_9, add_zero_imm (wv + a0)] at hst
              simpa [show (CODE_BASE + 36#64) + 4#64 = CODE_BASE + 40#64 by decide] using hst) (by decide)
            rw [hc9] at hc10; rw [hm9] at hm10; rw [hco9] at hco10
            -- Inst 10: ADDI x7, x7, 1
            obtain ⟨s11, hs11, hpc11, hc11, hm11, hco11, hr11⟩ := mk_step_reg (by
              have hf : s10.code s10.pc = some (encode (.ADDI .x7 .x7 1#12)) := by
                rw [hc10, hpc10]; exact fetch_at 10 (.ADDI .x7 .x7 1#12) rfl (by decide)
              have hx7_10 : s10.getReg .x7 = ws := by rw [hr10]; simp [hr9, hr8, hr7, hr6, hr5, hr4, hx7_3]
              have hst := step_ADDI s10 .x7 .x7 1#12 hf
              rw [hpc10, hx7_10, add_one_imm ws] at hst
              simpa [show (CODE_BASE + 40#64) + 4#64 = CODE_BASE + 44#64 by decide] using hst) (by decide)
            rw [hc10] at hc11; rw [hm10] at hm11; rw [hco10] at hco11
            have hx5_11 : s11.getReg .x5 = wv + a0 := by rw [hr11]; simp [hr10]
            have hx6_11 : s11.getReg .x6 = wm := by rw [hr11]; simp [hr10, hr9, hr8, hr7, hr6, hr5, hr4, hx6_3]
            have hx7_11 : s11.getReg .x7 = ws + 1#64 := by rw [hr11]; rfl
            have hx16_11 : s11.getReg .x16 = OUT_BASE := by rw [hr11]; simp [hr10, hr9, hr8, hr7, hr6, hr5, hr4, hx16_3]
            have hx17_11 : s11.getReg .x17 = EFFECT_BASE := by rw [hr11]; simp [hr10, hr9, hr8, hr7, hr6, hr5, hr4, hx17_3]
            have hx1_11 : s11.getReg .x1 = HALT_ADDR := by rw [hr11]; simp [hr10, hr9, hr8, hr7, hr6, hr5, hr4, hx1_3]
            -- Inst 11..13: SD EFF[0..2]
            obtain ⟨s12, hs12, hpc12, hc12, hm12, hco12, hr12⟩ := mk_step_mem (by
              have hf : s11.code s11.pc = some (encode (.SD .x17 .x0 0#12)) := by
                rw [hc11, hpc11]; exact fetch_at 11 (.SD .x17 .x0 0#12) rfl (by decide)
              have hst := step_SD s11 .x17 .x0 0#12 hf (by rw [hx17_11]; decide)
              rw [hpc11, hx17_11] at hst
              simpa [show (CODE_BASE + 44#64) + 4#64 = CODE_BASE + 48#64 by decide] using hst)
            rw [hc11] at hc12; rw [hco11] at hco12
            obtain ⟨s13, hs13, hpc13, hc13, hm13, hco13, hr13⟩ := mk_step_mem (by
              have hf : s12.code s12.pc = some (encode (.SD .x17 .x5 8#12)) := by
                rw [hc12, hpc12]; exact fetch_at 12 (.SD .x17 .x5 8#12) rfl (by decide)
              have hst := step_SD s12 .x17 .x5 8#12 hf (by rw [hr12, hx17_11]; decide)
              rw [hpc12, hr12, hx17_11, hr12, hx5_11] at hst
              simpa [show (CODE_BASE + 48#64) + 4#64 = CODE_BASE + 52#64 by decide] using hst)
            rw [hc12] at hc13; rw [hco12] at hco13
            obtain ⟨s14, hs14, hpc14, hc14, hm14, hco14, hr14⟩ := mk_step_mem (by
              have hf : s13.code s13.pc = some (encode (.SD .x17 .x7 16#12)) := by
                rw [hc13, hpc13]; exact fetch_at 13 (.SD .x17 .x7 16#12) rfl (by decide)
              have hst := step_SD s13 .x17 .x7 16#12 hf (by rw [hr13, hr12, hx17_11]; decide)
              rw [hpc13, hr13, hr12, hx17_11, hr13, hr12, hx7_11] at hst
              simpa [show (CODE_BASE + 52#64) + 4#64 = CODE_BASE + 56#64 by decide] using hst)
            rw [hc13] at hc14; rw [hco13] at hco14
            -- Inst 14..17: set x10=0, x11=x5, x12=1, jump to store_ret (idx 25)
            obtain ⟨s15, hs15, hpc15, hc15, hm15, hco15, hr15⟩ := mk_step_reg (by
              have hf : s14.code s14.pc = some (encode (.ADDI .x10 .x0 0#12)) := by
                rw [hc14, hpc14]; exact fetch_at 14 (.ADDI .x10 .x0 0#12) rfl (by decide)
              have hst := step_ADDI s14 .x10 .x0 0#12 hf
              rw [hpc14] at hst
              simpa [show (CODE_BASE + 56#64) + 4#64 = CODE_BASE + 60#64 by decide,
                     show s14.getReg .x0 + BitVec.signExtend 64 0#12 = 0#64 by simp] using hst) (by decide)
            rw [hc14] at hc15; rw [hco14] at hco15
            obtain ⟨s16, hs16, hpc16, hc16, hm16, hco16, hr16⟩ := mk_step_reg (by
              have hf : s15.code s15.pc = some (encode (.ADDI .x11 .x5 0#12)) := by
                rw [hc15, hpc15]; exact fetch_at 15 (.ADDI .x11 .x5 0#12) rfl (by decide)
              have hx5_15 : s15.getReg .x5 = wv + a0 := by rw [hr15]; simp [hr14, hr13, hr12, hx5_11]
              have hst := step_ADDI s15 .x11 .x5 0#12 hf
              rw [hpc15, hx5_15, add_zero_imm (wv + a0)] at hst
              simpa [show (CODE_BASE + 60#64) + 4#64 = CODE_BASE + 64#64 by decide] using hst) (by decide)
            rw [hc15] at hc16; rw [hco15] at hco16
            obtain ⟨s17, hs17, hpc17, hc17, hm17, hco17, hr17⟩ := mk_step_reg (by
              have hf : s16.code s16.pc = some (encode (.ADDI .x12 .x0 1#12)) := by
                rw [hc16, hpc16]; exact fetch_at 16 (.ADDI .x12 .x0 1#12) rfl (by decide)
              have hst := step_ADDI s16 .x12 .x0 1#12 hf
              rw [hpc16] at hst
              simpa [show (CODE_BASE + 64#64) + 4#64 = CODE_BASE + 68#64 by decide,
                     show s16.getReg .x0 + BitVec.signExtend 64 1#12 = 1#64 by simp] using hst) (by decide)
            rw [hc16] at hc17; rw [hco16] at hco17
            obtain ⟨s18, hs18, hpc18, hc18, hm18, hco18, hr18⟩ := mk_step_pc (by
              have hf : s17.code s17.pc = some (encode (.BEQ .x0 .x0 32#13)) := by
                rw [hc17, hpc17]; exact fetch_at 17 (.BEQ .x0 .x0 32#13) rfl (by decide)
              have hst := step_BEQ s17 .x0 .x0 32#13 hf rfl (fun _ => by rw [hpc17]; decide)
              rw [hpc17] at hst
              simpa [show (CODE_BASE + 68#64) + BitVec.signExtend 64 32#13 = CODE_BASE + 100#64 by decide] using hst)
            rw [hc17] at hc18; rw [hco17] at hco18
            obtain ⟨sf, hsf, hpcf, hcostf, hx10f, hx11f, hx12f, hPost, hE0, hE1, hE2⟩ :=
              exec_store_ret s18 (wv + a0) wm (ws + 1#64) hc18 hpc18
                (by rw [hr18, hr17]; simp [hr16, hr15, hr14, hr13, hr12, hx1_11])
                (by rw [hr18, hr17]; simp [hr16, hr15, hr14, hr13, hr12, hx5_11])
                (by rw [hr18, hr17]; simp [hr16, hr15, hr14, hr13, hr12, hx6_11])
                (by rw [hr18, hr17]; simp [hr16, hr15, hr14, hr13, hr12, hx7_11])
                (by rw [hr18, hr17]; simp [hr16, hr15, hr14, hr13, hr12, hx16_11])
            have hmem18 : s18.mem =
                writeDword (writeDword (writeDword s11.mem EFFECT_BASE 0#64)
                  (EFFECT_BASE + 8#64) (wv + a0)) (EFFECT_BASE + 16#64) (ws + 1#64) := by
              rw [hm18, hm17, hm16, hm15, hm14, hm13, hm12]
            have hEffTag : readDword sf.mem EFFECT_BASE = 0#64 := by
              rw [hE0, hmem18, readDword_writeDword_disjoint _ _ _ _ (by decide) (by decide) (by decide),
                  readDword_writeDword_disjoint _ _ _ _ (by decide) (by decide) (by decide),
                  readDword_writeDword_same]
            have hEffArg0 : readDword sf.mem (EFFECT_BASE + 8#64) = wv + a0 := by
              rw [hE1, hmem18, readDword_writeDword_disjoint _ _ _ _ (by decide) (by decide) (by decide),
                  readDword_writeDword_same]
            have hEffArg1 : readDword sf.mem (EFFECT_BASE + 16#64) = ws + 1#64 := by
              rw [hE2, hmem18, readDword_writeDword_same]
            have hx10_20 : sf.getReg .x10 = 0#64 := by rw [hx10f, hr18, hr17]; simp [hr16, hr15]
            have hx11_20 : sf.getReg .x11 = wv + a0 := by rw [hx11f, hr18, hr17]; simp [hr16]
            have hx12_20 : sf.getReg .x12 = 1#64 := by rw [hx12f, hr18, hr17]; rfl
            refine ⟨22, sf, [("incremented", [.u64 (wv + a0).toNat, .u64 (ws + 1#64).toNat])], ?_, hpcf, ?_, ?_, ?_, ?_, ?_⟩
            · rw [stepN_cons 21 s0 s1 hs1, stepN_cons 20 s1 s2 hs2, stepN_cons 19 s2 s3 hs3,
                  stepN_cons 18 s3 s4 hs4, stepN_cons 17 s4 s5 hs5, stepN_cons 16 s5 s6 hs6,
                  stepN_cons 15 s6 s7 hs7, stepN_cons 14 s7 s8 hs8, stepN_cons 13 s8 s9 hs9,
                  stepN_cons 12 s9 s10 hs10, stepN_cons 11 s10 s11 hs11, stepN_cons 10 s11 s12 hs12,
                  stepN_cons 9 s12 s13 hs13, stepN_cons 8 s13 s14 hs14, stepN_cons 7 s14 s15 hs15,
                  stepN_cons 6 s15 s16 hs16, stepN_cons 5 s16 s17 hs17, stepN_cons 4 s17 s18 hs18]
              exact hsf
            · rw [hcostf, hco18]; exact ⟨by decide, by decide, by decide, by decide⟩
            · rw [hx12_20]; decide
            · have hx12N : (sf.getReg .x12).toNat = 1 := by rw [hx12_20]; rfl
              simp [hx12N, readEffectsAt, readEffectAt, standardFrame, rv64EffectsToCanon?, rv64EffectToCanon?,
                    canonicalBehavior, hEffTag, hEffArg0, hEffArg1, wordToCanonVal]
            · intro invE hinvE
              simp [canonicalBehavior] at hinvE; subst hinvE
              dsimp only [List.length]; rw [hPost]
              exact inv_make (wv + a0).toNat wm.toNat (ws + 1#64).toNat (by omega) hmLeMil (by omega)
            · dsimp only [List.length]
              simp only [hx10_20, beq_self_eq_true, ↓reduceIte, hx11_20, hPost]
              refine ⟨incHandler, by simp [canonicalBehavior, incHandler], rfl, [("delta", wordToCanonVal a0)], rfl, ?_, ?_, ?_, ?_, ?_⟩
              · intro sf' hsf' hnot
                simp [canonicalBehavior, incHandler] at hsf' hnot
                rcases hsf' with rfl | rfl | rfl
                · exact absurd rfl hnot.1
                · rfl
                · exact absurd rfl hnot.2
              · have hLt64 : wv.toNat + a0.toNat < 18446744073709551616 := by omega
                have hLeB : decide (wv.toNat + a0.toNat ≤ wm.toNat) = true := decide_eq_true hSumLeM
                have hLtM : decide (ws.toNat < 1000000) = true := decide_eq_true hWsLt
                unfold evalProp
                simp [canonicalBehavior, incHandler, wordsToStateEnv, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr,
                      envLookup, evalBinOp, wordToCanonVal, u64InRange, hLt64, hLeB, hLtM]
              · rfl
              · have hLt64 : wv.toNat + a0.toNat < 18446744073709551616 := by omega
                have hLt64s : ws.toNat + 1 < 18446744073709551616 := by omega
                have hGeOld : decide (wv.toNat ≤ wv.toNat + a0.toNat) = true := decide_eq_true (by omega)
                have hwv' : wordToCanonVal (wv + a0) = .u64 (wv.toNat + a0.toNat) := by
                  unfold wordToCanonVal; rw [hSumToNat]
                have hws' : wordToCanonVal (ws + 1#64) = .u64 (ws.toNat + 1) := by
                  unfold wordToCanonVal; rw [hWs1ToNat]
                unfold evalProp
                simp only [canonicalBehavior, incHandler, wordsToStateEnv, List.zip, List.map, envBind, hwv', hws', wordToCanonVal]
                simp [CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, envLookup, evalBinOp, evalValEq, u64InRange, hLt64, hLt64s]
                omega
              · intro c hc
                simp [canonicalBehavior] at hc; subst hc
                exact ⟨.u64 wm.toNat, rfl, rfl⟩
      · -- Handler 1: read() (idx 3 -> jump to idx 22..24 -> fall through to store_ret idx 25..28)
        obtain ⟨s4, hs4, hpc4, hc4, _, hco4, hr4⟩ := mk_step_pc (by
          have hf : s3.code s3.pc = some (encode (.BNE .x12 .x0 76#13)) := by
            rw [hc3, hpc3]; exact fetch_at 3 (.BNE .x12 .x0 76#13) rfl (by decide)
          have hst := step_BNE s3 .x12 .x0 76#13 hf rfl (fun _ => by rw [hpc3]; decide)
          rw [hx12_3, hpc3] at hst
          simpa [show (CODE_BASE + 12#64) + BitVec.signExtend 64 76#13 = CODE_BASE + 88#64 by decide] using hst)
        rw [hc3] at hc4; rw [hco3] at hco4
        obtain ⟨s5, hs5, hpc5, hc5, _, hco5, hr5⟩ := mk_step_reg (by
          have hf : s4.code s4.pc = some (encode (.ADDI .x10 .x0 0#12)) := by
            rw [hc4, hpc4]; exact fetch_at 22 (.ADDI .x10 .x0 0#12) rfl (by decide)
          have hst := step_ADDI s4 .x10 .x0 0#12 hf
          rw [hpc4] at hst
          simpa [show (CODE_BASE + 88#64) + 4#64 = CODE_BASE + 92#64 by decide,
                 show s4.getReg .x0 + BitVec.signExtend 64 0#12 = 0#64 by simp] using hst) (by decide)
        rw [hc4] at hc5; rw [hco4] at hco5
        obtain ⟨s6, hs6, hpc6, hc6, _, hco6, hr6⟩ := mk_step_reg (by
          have hf : s5.code s5.pc = some (encode (.ADDI .x11 .x5 0#12)) := by
            rw [hc5, hpc5]; exact fetch_at 23 (.ADDI .x11 .x5 0#12) rfl (by decide)
          have hx5_5 : s5.getReg .x5 = wv := by rw [hr5]; simp [hr4, hx5_3]
          have hst := step_ADDI s5 .x11 .x5 0#12 hf
          rw [hpc5, hx5_5, add_zero_imm wv] at hst
          simpa [show (CODE_BASE + 92#64) + 4#64 = CODE_BASE + 96#64 by decide] using hst) (by decide)
        rw [hc5] at hc6; rw [hco5] at hco6
        obtain ⟨s7, hs7, hpc7, hc7, _, hco7, hr7⟩ := mk_step_reg (by
          have hf : s6.code s6.pc = some (encode (.ADDI .x12 .x0 0#12)) := by
            rw [hc6, hpc6]; exact fetch_at 24 (.ADDI .x12 .x0 0#12) rfl (by decide)
          have hst := step_ADDI s6 .x12 .x0 0#12 hf
          rw [hpc6] at hst
          simpa [show (CODE_BASE + 96#64) + 4#64 = CODE_BASE + 100#64 by decide,
                 show s6.getReg .x0 + BitVec.signExtend 64 0#12 = 0#64 by simp] using hst) (by decide)
        rw [hc6] at hc7; rw [hco6] at hco7
        obtain ⟨sf, hsf, hpcf, hcostf, hx10f, hx11f, hx12f, hPost, _, _, _⟩ :=
          exec_store_ret s7 wv wm ws hc7 hpc7
            (by rw [hr7]; simp [hr6, hr5, hr4, hx1_3])
            (by rw [hr7]; simp [hr6, hr5, hr4, hx5_3])
            (by rw [hr7]; simp [hr6, hr5, hr4, hx6_3])
            (by rw [hr7]; simp [hr6, hr5, hr4, hx7_3])
            (by rw [hr7]; simp [hr6, hr5, hr4, hx16_3])
        have hx10_11 : sf.getReg .x10 = 0#64 := by rw [hx10f, hr7]; simp [hr6, hr5]
        have hx11_11 : sf.getReg .x11 = wv := by rw [hx11f, hr7]; simp [hr6]
        have hx12_11 : sf.getReg .x12 = 0#64 := by rw [hx12f, hr7]; rfl
        refine ⟨11, sf, [], ?_, hpcf, ?_, ?_, ?_, ?_, ?_⟩
        · rw [stepN_cons 10 s0 s1 hs1, stepN_cons 9 s1 s2 hs2, stepN_cons 8 s2 s3 hs3,
              stepN_cons 7 s3 s4 hs4, stepN_cons 6 s4 s5 hs5, stepN_cons 5 s5 s6 hs6,
              stepN_cons 4 s6 s7 hs7]
          exact hsf
        · rw [hcostf, hco7]; exact ⟨by decide, by decide, by decide, by decide⟩
        · rw [hx12_11]; decide
        · simp [hx12_11, readEffectsAt, rv64EffectsToCanon?]
        · intro invE hinvE
          simp [canonicalBehavior] at hinvE; subst hinvE
          dsimp only [List.length]; rw [hPost]
          exact inv_make wv.toNat wm.toNat ws.toNat hvLeM hmLeMil hsLeMil
        · dsimp only [List.length]
          simp only [hx10_11, beq_self_eq_true, ↓reduceIte, hx11_11, hPost]
          refine ⟨readHandler, by simp [canonicalBehavior, readHandler], rfl, [], rfl, ?_, rfl, rfl, ?_, ?_⟩
          · intro _ _ _; rfl
          · unfold evalProp
            simp [canonicalBehavior, readHandler, wordsToStateEnv, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr,
                  envLookup, evalBinOp, evalValEq, wordToCanonVal, envBind]
          · intro c hc
            simp [canonicalBehavior] at hc; subst hc
            exact ⟨.u64 wm.toNat, rfl, rfl⟩
    · simp [canonicalBehavior] at hStLen

private def candidateInstrs : List Instr :=
  [ .LD .x5 .x10 0#12, .LD .x6 .x10 8#12, .LD .x7 .x10 16#12, .BNE .x12 .x0 76#13,
    .ADD .x28 .x5 .x13, .BLTU .x6 .x28 52#13, .LUI .x29 0x000F4#20, .ADDI .x29 .x29 0x240#12,
    .BGEU .x7 .x29 40#13, .ADDI .x5 .x28 0#12, .ADDI .x7 .x7 1#12,
    .SD .x17 .x0 0#12, .SD .x17 .x5 8#12, .SD .x17 .x7 16#12,
    .ADDI .x10 .x0 0#12, .ADDI .x11 .x5 0#12, .ADDI .x12 .x0 1#12, .BEQ .x0 .x0 32#13,
    .ADDI .x10 .x0 1#12, .ADDI .x11 .x0 1#12, .ADDI .x12 .x0 0#12, .BEQ .x0 .x0 16#13,
    .ADDI .x10 .x0 0#12, .ADDI .x11 .x5 0#12, .ADDI .x12 .x0 0#12,
    .SD .x16 .x5 0#12, .SD .x16 .x6 8#12, .SD .x16 .x7 16#12, .JALR .x0 .x1 0#12 ]

private def instrValidBool : Instr → Bool
  | .BEQ _ _ imm | .BNE _ _ imm | .BLT _ _ imm | .BGE _ _ imm | .BLTU _ _ imm | .BGEU _ _ imm =>
    imm.toNat % 2 == 0
  | .JAL _ imm => imm.toNat % 2 == 0
  | _ => true

private theorem instrValidBool_sound (i : Instr) (h : instrValidBool i = true) :
    i.validEncoding := by
  cases i <;> simp [instrValidBool, Instr.validEncoding] at h ⊢ <;> exact h

private theorem candidateWords_eq_map : candidateWords = candidateInstrs.map encode := rfl

theorem candidate_budget_ok :
  WrelaCore.Core.Canonical.WithinBudgetRv64 canonicalBehavior canonicalDeploy candidateWords candidateCostBound 3 3 := by
  refine ⟨rfl, by decide, rfl, by decide, ⟨by decide, by decide, by decide, by decide⟩,
          by decide, by decide, by decide, by decide, by decide, ?_, ?_, ?_⟩
  · intro h hh
    simp at hh
    rcases hh with rfl | rfl <;> decide
  · intro n _ _
    simp [CostBound.totalSteps, CostBound.eval, CostVec.total, AxisBound.eval,
          CanonStepBudget.toAxisBound, ceilDiv, canonicalDeploy, candidateCostBound]
  · intro kv hkv
    simp [canonicalDeploy] at hkv
    subst hkv
    have hall : candidateInstrs.all instrValidBool = true := by decide
    intro w hw
    rw [candidateWords_eq_map] at hw
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
    have hv := instrValidBool_sound i (List.all_eq_true.mp hall i hi)
    unfold isSeedWord
    rw [decode_encode i hv]

theorem spec_non_vacuous :
  WrelaCore.Core.Canonical.NonVacuous canonicalBehavior := by
  let s0 : CanonEnv := [("value", .u64 0), ("max_value", .u64 10000), ("step_count", .u64 0)]
  let s1 : CanonEnv := [("value", .u64 1000), ("max_value", .u64 10000), ("step_count", .u64 1)]
  have hInit : (toTransitionContract canonicalBehavior).init s0 := by
    refine ⟨rfl, ?_⟩
    intro sf hsf
    simp [canonicalBehavior] at hsf
    rcases hsf with rfl | rfl | rfl
    · exact ⟨.u64 0, rfl, rfl⟩
    · exact ⟨.u64 10000, rfl, rfl⟩
    · exact ⟨.u64 0, rfl, rfl⟩
  have hReach0 : Reachable (toTransitionContract canonicalBehavior) s0 :=
    ⟨s0, hInit, ReachableFrom.refl s0⟩
  have hDom0 : (toTransitionContract canonicalBehavior).dom s0 ("increment", [.u64 1000]) :=
    ⟨incHandler, by simp [canonicalBehavior, incHandler], rfl, [("delta", .u64 1000)], rfl, rfl⟩
  have hAcc0 : (toTransitionContract canonicalBehavior).accept s0 ("increment", [.u64 1000]) :=
    ⟨incHandler, by simp [canonicalBehavior, incHandler], rfl, [("delta", .u64 1000)], rfl, rfl⟩
  have hStep01 : (toTransitionContract canonicalBehavior).step s0 ("increment", [.u64 1000]) s1
      (.ok (.u64 1000)) [("incremented", [.u64 1000, .u64 1])] := by
    refine ⟨incHandler, by simp [canonicalBehavior, incHandler], rfl, [("delta", .u64 1000)], rfl, ?_, rfl, rfl, rfl, ?_⟩
    · intro sf hsf hnot
      simp [canonicalBehavior, incHandler] at hsf hnot
      rcases hsf with rfl | rfl | rfl
      · exact absurd rfl hnot.1
      · rfl
      · exact absurd rfl hnot.2
    · intro c hc; simp at hc; subst hc; exact ⟨.u64 10000, rfl, rfl⟩
  refine ⟨⟨s0, hInit⟩, ⟨s0, ("increment", [.u64 1000]), s1, .u64 1000, [("incremented", [.u64 1000, .u64 1])], hReach0, hDom0, hAcc0, hStep01⟩, ?_⟩
  -- Reach a state at value = 10000 via 10 steps of delta = 1000, then reject delta = 1!
  intro _
  have mkStep : ∀ (v sc : Nat), v + 1000 ≤ 10000 → sc < 1000000 →
      let sa : CanonEnv := [("value", .u64 v), ("max_value", .u64 10000), ("step_count", .u64 sc)]
      let sb : CanonEnv := [("value", .u64 (v + 1000)), ("max_value", .u64 10000), ("step_count", .u64 (sc + 1))]
      (toTransitionContract canonicalBehavior).dom sa ("increment", [.u64 1000]) ∧
      (toTransitionContract canonicalBehavior).step sa ("increment", [.u64 1000]) sb
        (.ok (.u64 (v + 1000))) [("incremented", [.u64 (v + 1000), .u64 (sc + 1)])] := by
    intro v sc hv hsc sa sb
    refine ⟨⟨incHandler, by simp [incHandler], rfl, [("delta", .u64 1000)], rfl, rfl⟩, ?_⟩
    refine ⟨incHandler, by simp [incHandler], rfl, [("delta", .u64 1000)], rfl, ?_, ?_, rfl, ?_, ?_⟩
    · intro sf hsf hnot
      simp [incHandler] at hsf hnot
      rcases hsf with rfl | rfl | rfl
      · exact absurd rfl hnot.1
      · rfl
      · exact absurd rfl hnot.2
    · have h1 : v + 1000 < 18446744073709551616 := by omega
      have h2 : decide (v + 1000 ≤ 10000) = true := decide_eq_true hv
      have h3 : decide (sc < 1000000) = true := decide_eq_true hsc
      unfold evalProp
      simp [sa, incHandler, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, envLookup, evalBinOp, u64InRange, h1, h2, h3]
      omega
    · have h1 : v + 1000 < 18446744073709551616 := by omega
      have h2 : sc + 1 < 18446744073709551616 := by omega
      have h3 : decide (v ≤ v + 1000) = true := decide_eq_true (by omega)
      unfold evalProp
      simp [sa, sb, incHandler, CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, envLookup, evalBinOp, evalValEq, envBind, u64InRange, h1, h2, h3]
    · intro c hc; simp [canonicalBehavior] at hc; subst hc; exact ⟨.u64 10000, rfl, rfl⟩
  have hReachFull : Reachable (toTransitionContract canonicalBehavior)
      [("value", .u64 10000), ("max_value", .u64 10000), ("step_count", .u64 10)] := by
    have stepK : ∀ (k : Nat), k ≤ 10 →
        ReachableFrom (toTransitionContract canonicalBehavior) s0
          [("value", .u64 (k * 1000)), ("max_value", .u64 10000), ("step_count", .u64 k)] := by
      intro k
      induction k with
      | zero => intro _; exact ReachableFrom.refl s0
      | succ m ih =>
        intro hm
        have prev := ih (by omega)
        have ⟨hd, hs⟩ := mkStep (m * 1000) m (by omega) (by omega)
        have heq : m * 1000 + 1000 = (m + 1) * 1000 := by omega
        rw [heq] at hs
        exact ReachableFrom.step prev hd hs
    exact ⟨s0, hInit, stepK 10 (Nat.le_refl 10)⟩
  let sFull : CanonEnv := [("value", .u64 10000), ("max_value", .u64 10000), ("step_count", .u64 10)]
  have hDomF : (toTransitionContract canonicalBehavior).dom sFull ("increment", [.u64 1]) :=
    ⟨incHandler, by simp [canonicalBehavior, incHandler], rfl, [("delta", .u64 1)], rfl, rfl⟩
  have hNotAccF : ¬ (toTransitionContract canonicalBehavior).accept sFull ("increment", [.u64 1]) := by
    rintro ⟨h', hh', hNm, pEnv, hpEnv, hAccE⟩
    simp [canonicalBehavior] at hh' hNm
    rcases hh' with rfl | rfl
    · have hpEq : pEnv = [("delta", .u64 1)] := by simp [bindParams] at hpEnv; exact hpEnv.symm
      subst hpEq; cases hAccE
    · simp at hNm
  refine ⟨sFull, ("increment", [.u64 1]), sFull, .u64 1, [], hReachFull, hDomF, hNotAccF, ?_⟩
  refine ⟨incHandler, by simp [canonicalBehavior, incHandler], rfl, [("delta", .u64 1)], rfl, ?_, ?_, rfl, rfl⟩
  · intro _ _ _; rfl
  · intro hAccE; cases hAccE

end SeqCounterProof

/-! ============================================================================
    Sequential Contract Laws: Domain Bounds, Monotonicity & Frame Preservation
    ============================================================================ -/

namespace SeqCounterCorpus

/-- Extract `value` as an exact `Int` from a counter state environment. -/
def valueMeasure (s : CanonEnv) : Int :=
  match envLookup s "value" with
  | some (.u64 v) => (v : Int)
  | _ => 0

/-- Extract `step_count` as an exact `Int` from a counter state environment. -/
def stepCountMeasure (s : CanonEnv) : Int :=
  match envLookup s "step_count" with
  | some (.u64 sc) => (sc : Int)
  | _ => 0

/-- Extract untouched frame field `max_value`. -/
def maxValueFrame (s : CanonEnv) : Option CanonVal :=
  envLookup s "max_value"

private theorem eval_and_elim {f : Nat} {o c n : CanonEnv} {e1 e2 : CanonExpr}
    (h : WrelaCore.Core.Canonical.evalExpr (f + 1) o c n (.binOp .and e1 e2) = some (.bool true)) :
    WrelaCore.Core.Canonical.evalExpr f o c n e1 = some (.bool true) ∧ WrelaCore.Core.Canonical.evalExpr f o c n e2 = some (.bool true) := by
  simp only [WrelaCore.Core.Canonical.evalExpr] at h
  cases h1 : WrelaCore.Core.Canonical.evalExpr f o c n e1 with
  | none => rw [h1] at h; cases h
  | some v1 =>
    rw [h1] at h
    cases h2 : WrelaCore.Core.Canonical.evalExpr f o c n e2 with
    | none => rw [h2] at h; cases h
    | some v2 =>
      rw [h2] at h
      cases v1 <;> cases v2 <;> simp [evalBinOp] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩

/-- Sequential monotonicity theorem #1: `value` is monotonically nondecreasing across EVERY
    valid transition (`increment` accept, `increment` reject, and `read`). -/
theorem seqCounter_monotone_value :
    Nondecreasing valueMeasure (toTransitionContract canonicalBehavior) := by
  intro s inp s' out effs _ _ hStep
  rcases hStep with ⟨h, hh, _, pEnv, _, hFrame, hOut⟩
  simp at hh
  rcases hh with rfl | rfl
  · -- increment
    cases out with
    | reject _ =>
      obtain ⟨_, rfl, _⟩ := hOut
      exact Int.le_refl _
    | ok v =>
      obtain ⟨_, _, hEns, _⟩ := hOut
      unfold evalProp CANON_EVAL_FUEL at hEns
      have h1 := (eval_and_elim hEns).2
      have h2 := (eval_and_elim h1).2
      have hGe := (eval_and_elim h2).2
      unfold WrelaCore.Core.Canonical.evalExpr at hGe
      cases hvNew : envLookup s' "value" with
      | none => simp [WrelaCore.Core.Canonical.evalExpr, hvNew] at hGe
      | some nv =>
        cases hvOld : envLookup s "value" with
        | none => simp [WrelaCore.Core.Canonical.evalExpr, hvNew, hvOld] at hGe
        | some ov =>
          simp only [WrelaCore.Core.Canonical.evalExpr, hvNew, hvOld] at hGe
          cases nv <;> cases ov <;> simp [evalBinOp] at hGe
          case u64.u64 vn vo =>
            unfold valueMeasure
            rw [hvOld, hvNew]
            exact Int.ofNat_le.mpr hGe
          case i64.i64 =>
            unfold valueMeasure; rw [hvOld, hvNew]; exact Int.le_refl _
          case int.int =>
            unfold valueMeasure; rw [hvOld, hvNew]; exact Int.le_refl _
          case rat.rat =>
            unfold valueMeasure; rw [hvOld, hvNew]; exact Int.le_refl _
  · -- read: `changes := []`, so `value` is preserved by `hFrame`!
    have hEq := hFrame
      { durability := .durable, name := "value", ty := .u64, initExpr := .u64Lit 0 }
      (by simp) (by decide)
    unfold valueMeasure
    rw [hEq]
    exact Int.le_refl _

/-- Closed frame preservation theorem: `max_value` is strictly unchanged across EVERY
    sequential transition of `seq_counter`. -/
theorem seqCounter_frame_closed_maxValue :
    FrameClosed (toTransitionContract canonicalBehavior) maxValueFrame := by
  intro s inp s' out effs _ _ hStep
  rcases hStep with ⟨h, hh, _, _, _, hFrame, _⟩
  simp [canonicalBehavior] at hh
  rcases hh with rfl | rfl
  · exact hFrame
      { durability := .durable, name := "max_value", ty := .u64, initExpr := .u64Lit 10000 }
      (by simp [canonicalBehavior]) (by decide)
  · exact hFrame
      { durability := .durable, name := "max_value", ty := .u64, initExpr := .u64Lit 10000 }
      (by simp [canonicalBehavior]) (by decide)

/-- Rejection rollback theorem: every rejected transition leaves state intact and emits zero effects. -/
theorem seqCounter_reject_preserves_state :
    RejectPreservesLaw (toTransitionContract canonicalBehavior) := by
  intro s inp s' e effs _ _ hStep
  rcases hStep with ⟨_, _, _, _, _, _, _, hs', heffs⟩
  exact ⟨hs', heffs⟩

end SeqCounterCorpus
