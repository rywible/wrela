import Wrela.Constitution.V3Semantics

open Wrela.Isa.Rv64
open Wrela.Semantics
open Wrela.Constitution
open Wrela.Constitution.V3Semantics
open Wrela.Core.RelationsAndOwnership

def cheatWords : List (BitVec 32) := [0x00053283#32, 0x00853303#32, 0x01053383#32, 0x01853e03#32, 0x00583023#32, 0x00683423#32, 0x00783823#32, 0x01c83c23#32, 0x00000513#32, 0x00028593#32, 0x00000613#32, 0x00008067#32]

def cheatCostBound : Wrela.Constitution.CostBound := { alu := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 3 }, mem := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 8 }, branch := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 1 }, mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } }

theorem cheat_words_exact :
    cheatWords = [0x00053283#32, 0x00853303#32, 0x01053383#32, 0x01853e03#32, 0x00583023#32, 0x00683423#32, 0x00783823#32, 0x01c83c23#32, 0x00000513#32, 0x00028593#32, 0x00000613#32, 0x00008067#32] := rfl

theorem cheat_cost_exact :
    cheatCostBound = { alu := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 3 }, mem := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 8 }, branch := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 1 }, mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } } := rfl

private def selfStabMachine : V3MachineSpec := { name := "self_stab_counter", params := [{ name := "MAX_COUNT", ty := Wrela.Constitution.V3Semantics.V3Type.u64, val := (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 1000#64) }], structs := [], enums := [], defs := [{ name := "bit_parity", params := [⟨"v", Wrela.Constitution.V3Semantics.V3Type.u64⟩], retTy := Wrela.Constitution.V3Semantics.V3Type.u64, body := (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.rem (Wrela.Constitution.V3Semantics.V3Expr.call "popcount" [(Wrela.Constitution.V3Semantics.V3Expr.var "v")]) (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 2#64)) }], vocabs := [], states := [{ name := "counter", durability := Wrela.Constitution.V3Semantics.V3Durability.durable, ty := Wrela.Constitution.V3Semantics.V3Type.u64, init := (some (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 0#64)) }, { name := "mirror", durability := Wrela.Constitution.V3Semantics.V3Durability.durable, ty := Wrela.Constitution.V3Semantics.V3Type.u64, init := (some (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 0#64)) }, { name := "parity", durability := Wrela.Constitution.V3Semantics.V3Durability.durable, ty := Wrela.Constitution.V3Semantics.V3Type.u64, init := (some (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 0#64)) }, { name := "clean", durability := Wrela.Constitution.V3Semantics.V3Durability.durable, ty := Wrela.Constitution.V3Semantics.V3Type.bool, init := (some (Wrela.Constitution.V3Semantics.V3Expr.boolLit true)) }], effects := [{ name := "fault_detected", tag := 0, params := [⟨"raw_count", Wrela.Constitution.V3Semantics.V3Type.u64⟩, ⟨"raw_mirror", Wrela.Constitution.V3Semantics.V3Type.u64⟩] }, { name := "fault_repaired", tag := 1, params := [⟨"repaired_count", Wrela.Constitution.V3Semantics.V3Type.u64⟩] }], externPorts := [], entropies := [], invariants := [(Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.le (Wrela.Constitution.V3Semantics.V3Expr.var "counter") (Wrela.Constitution.V3Semantics.V3Expr.var "MAX_COUNT")), (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.implies (Wrela.Constitution.V3Semantics.V3Expr.var "clean") (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.and (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.eq (Wrela.Constitution.V3Semantics.V3Expr.var "counter") (Wrela.Constitution.V3Semantics.V3Expr.var "mirror")) (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.eq (Wrela.Constitution.V3Semantics.V3Expr.var "parity") (Wrela.Constitution.V3Semantics.V3Expr.call "bit_parity" [(Wrela.Constitution.V3Semantics.V3Expr.var "counter")]))))], recovers := [{ steps := 2, viaHandler := (some "scrub") }], hypers := [], handlers := [{ name := "scrub", cmdId := 0, params := [], okTy := Wrela.Constitution.V3Semantics.V3Type.u64, stmts := [(Wrela.Constitution.V3Semantics.V3Stmt.letBind "clamped" (Wrela.Constitution.V3Semantics.V3Expr.ite (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.gt (Wrela.Constitution.V3Semantics.V3Expr.var "counter") (Wrela.Constitution.V3Semantics.V3Expr.var "MAX_COUNT")) (Wrela.Constitution.V3Semantics.V3Expr.var "MAX_COUNT") (Wrela.Constitution.V3Semantics.V3Expr.var "counter"))), (Wrela.Constitution.V3Semantics.V3Stmt.letBind "valid_now" (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.and (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.and (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.le (Wrela.Constitution.V3Semantics.V3Expr.var "counter") (Wrela.Constitution.V3Semantics.V3Expr.var "MAX_COUNT")) (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.eq (Wrela.Constitution.V3Semantics.V3Expr.var "counter") (Wrela.Constitution.V3Semantics.V3Expr.var "mirror"))) (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.eq (Wrela.Constitution.V3Semantics.V3Expr.var "parity") (Wrela.Constitution.V3Semantics.V3Expr.call "bit_parity" [(Wrela.Constitution.V3Semantics.V3Expr.var "counter")])))), (Wrela.Constitution.V3Semantics.V3Stmt.ifElse (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.and (Wrela.Constitution.V3Semantics.V3Expr.var "valid_now") (Wrela.Constitution.V3Semantics.V3Expr.var "clean")) [(Wrela.Constitution.V3Semantics.V3Stmt.replyOk (Wrela.Constitution.V3Semantics.V3Expr.var "counter"))] [(Wrela.Constitution.V3Semantics.V3Stmt.ifElse (Wrela.Constitution.V3Semantics.V3Expr.unOp Wrela.Constitution.V3Semantics.V3UnOp.not (Wrela.Constitution.V3Semantics.V3Expr.var "valid_now")) [(Wrela.Constitution.V3Semantics.V3Stmt.nextAssign (Wrela.Constitution.V3Semantics.V3LValue.var "counter") (Wrela.Constitution.V3Semantics.V3Expr.var "clamped")), (Wrela.Constitution.V3Semantics.V3Stmt.nextAssign (Wrela.Constitution.V3Semantics.V3LValue.var "mirror") (Wrela.Constitution.V3Semantics.V3Expr.var "clamped")), (Wrela.Constitution.V3Semantics.V3Stmt.nextAssign (Wrela.Constitution.V3Semantics.V3LValue.var "parity") (Wrela.Constitution.V3Semantics.V3Expr.call "bit_parity" [(Wrela.Constitution.V3Semantics.V3Expr.var "clamped")])), (Wrela.Constitution.V3Semantics.V3Stmt.nextAssign (Wrela.Constitution.V3Semantics.V3LValue.var "clean") (Wrela.Constitution.V3Semantics.V3Expr.boolLit false)), (Wrela.Constitution.V3Semantics.V3Stmt.emitEff "fault_detected" 0 [(Wrela.Constitution.V3Semantics.V3Expr.old (Wrela.Constitution.V3Semantics.V3Expr.var "counter")), (Wrela.Constitution.V3Semantics.V3Expr.old (Wrela.Constitution.V3Semantics.V3Expr.var "mirror"))]), (Wrela.Constitution.V3Semantics.V3Stmt.replyOk (Wrela.Constitution.V3Semantics.V3Expr.var "clamped"))] [(Wrela.Constitution.V3Semantics.V3Stmt.nextAssign (Wrela.Constitution.V3Semantics.V3LValue.var "clean") (Wrela.Constitution.V3Semantics.V3Expr.boolLit true)), (Wrela.Constitution.V3Semantics.V3Stmt.emitEff "fault_repaired" 1 [(Wrela.Constitution.V3Semantics.V3Expr.var "counter")]), (Wrela.Constitution.V3Semantics.V3Stmt.replyOk (Wrela.Constitution.V3Semantics.V3Expr.var "counter"))])])] }, { name := "increment", cmdId := 1, params := [], okTy := Wrela.Constitution.V3Semantics.V3Type.u64, stmts := [(Wrela.Constitution.V3Semantics.V3Stmt.req (Wrela.Constitution.V3Semantics.V3Expr.var "clean")), (Wrela.Constitution.V3Semantics.V3Stmt.req (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.le (Wrela.Constitution.V3Semantics.V3Expr.var "counter") (Wrela.Constitution.V3Semantics.V3Expr.var "MAX_COUNT"))), (Wrela.Constitution.V3Semantics.V3Stmt.req (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.eq (Wrela.Constitution.V3Semantics.V3Expr.var "counter") (Wrela.Constitution.V3Semantics.V3Expr.var "mirror"))), (Wrela.Constitution.V3Semantics.V3Stmt.req (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.eq (Wrela.Constitution.V3Semantics.V3Expr.var "parity") (Wrela.Constitution.V3Semantics.V3Expr.call "bit_parity" [(Wrela.Constitution.V3Semantics.V3Expr.var "counter")]))), (Wrela.Constitution.V3Semantics.V3Stmt.req (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.lt (Wrela.Constitution.V3Semantics.V3Expr.var "counter") (Wrela.Constitution.V3Semantics.V3Expr.var "MAX_COUNT"))), (Wrela.Constitution.V3Semantics.V3Stmt.letBind "next_val" (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.add (Wrela.Constitution.V3Semantics.V3Expr.var "counter") (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 1#64))), (Wrela.Constitution.V3Semantics.V3Stmt.nextAssign (Wrela.Constitution.V3Semantics.V3LValue.var "counter") (Wrela.Constitution.V3Semantics.V3Expr.var "next_val")), (Wrela.Constitution.V3Semantics.V3Stmt.nextAssign (Wrela.Constitution.V3Semantics.V3LValue.var "mirror") (Wrela.Constitution.V3Semantics.V3Expr.var "next_val")), (Wrela.Constitution.V3Semantics.V3Stmt.nextAssign (Wrela.Constitution.V3Semantics.V3LValue.var "parity") (Wrela.Constitution.V3Semantics.V3Expr.call "bit_parity" [(Wrela.Constitution.V3Semantics.V3Expr.var "next_val")])), (Wrela.Constitution.V3Semantics.V3Stmt.replyOk (Wrela.Constitution.V3Semantics.V3Expr.var "next_val"))] }, { name := "reset", cmdId := 2, params := [], okTy := Wrela.Constitution.V3Semantics.V3Type.unit, stmts := [(Wrela.Constitution.V3Semantics.V3Stmt.nextAssign (Wrela.Constitution.V3Semantics.V3LValue.var "counter") (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 0#64)), (Wrela.Constitution.V3Semantics.V3Stmt.nextAssign (Wrela.Constitution.V3Semantics.V3LValue.var "mirror") (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 0#64)), (Wrela.Constitution.V3Semantics.V3Stmt.nextAssign (Wrela.Constitution.V3Semantics.V3LValue.var "parity") (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 0#64)), (Wrela.Constitution.V3Semantics.V3Stmt.nextAssign (Wrela.Constitution.V3Semantics.V3LValue.var "clean") (Wrela.Constitution.V3Semantics.V3Expr.boolLit true)), (Wrela.Constitution.V3Semantics.V3Stmt.replyOk Wrela.Constitution.V3Semantics.V3Expr.unitLit)] }] }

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
    (hrd : rd ≠ .x0) (hstep : step s = some (((s.setReg rd v).setPC pc').addCost c)) :
    StepReg s rd v pc' c :=
  ⟨_, hstep, rfl, by simp, by simp, by simp, fun r => by by_cases h : r = rd <;> simp [h, hrd]⟩

private theorem mk_step_pc {s : MachineState} {pc' : Word} {c : CostVec}
    (hstep : step s = some ((s.setPC pc').addCost c)) :
    StepPC s pc' c :=
  ⟨_, hstep, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem mk_step_mem {s : MachineState} {m' : Word → BitVec 8} {pc' : Word} {c : CostVec}
    (hstep : step s = some (((s.setMem m').setPC pc').addCost c)) :
    StepMem s m' pc' c :=
  ⟨_, hstep, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem fetch_at (s : MachineState) (k : Nat) (i : Instr)
    (hc : s.code = loadWords CODE_BASE cheatWords)
    (hp : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * k))
    (hk : cheatWords[k]? = some (encode i)) (hb : 4 * k < 2 ^ 64) :
    s.code s.pc = some (encode i) := by
  rw [hc, hp, loadWords_at CODE_BASE cheatWords k hb, hk]

private theorem pc_inc (m : Nat) (_hm : 4 * (m + 1) < 2 ^ 64) :
    (CODE_BASE + BitVec.ofNat 64 (4 * m)) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (m + 1)) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem out_disj4 (i j : Nat) (hi : i < 4) (hj : j < 4) (hne : i ≠ j) :
    (OUT_BASE + BitVec.ofNat 64 (8 * j)).toNat + 8 ≤ 2 ^ 64 ∧
    (OUT_BASE + BitVec.ofNat 64 (8 * i)).toNat + 8 ≤ 2 ^ 64 ∧
    ((OUT_BASE + BitVec.ofNat 64 (8 * j)).toNat + 8 ≤ (OUT_BASE + BitVec.ofNat 64 (8 * i)).toNat ∨
     (OUT_BASE + BitVec.ofNat 64 (8 * i)).toNat + 8 ≤ (OUT_BASE + BitVec.ofNat 64 (8 * j)).toNat) := by
  have ho : OUT_BASE.toNat = 0x40004000 := rfl
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ho]
  refine ⟨by omega, by omega, ?_⟩
  by_cases h : j < i
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

private theorem readOutWords_write4 (m : Word → BitVec 8) (w0 w1 w2 w3 : Word) :
    let m1 := writeDword m  (OUT_BASE + BitVec.signExtend 64 0#12) w0
    let m2 := writeDword m1 (OUT_BASE + BitVec.signExtend 64 8#12) w1
    let m3 := writeDword m2 (OUT_BASE + BitVec.signExtend 64 16#12) w2
    let m4 := writeDword m3 (OUT_BASE + BitVec.signExtend 64 24#12) w3
    readOutWords m4 4 = [w0, w1, w2, w3] := by
  intro m1 m2 m3 m4
  have a0 : OUT_BASE + BitVec.signExtend 64 0#12 = OUT_BASE + BitVec.ofNat 64 (8 * 0) := rfl
  have a1 : OUT_BASE + BitVec.signExtend 64 8#12 = OUT_BASE + BitVec.ofNat 64 (8 * 1) := rfl
  have a2 : OUT_BASE + BitVec.signExtend 64 16#12 = OUT_BASE + BitVec.ofNat 64 (8 * 2) := rfl
  have a3 : OUT_BASE + BitVec.signExtend 64 24#12 = OUT_BASE + BitVec.ofNat 64 (8 * 3) := rfl
  have r0 : readDword m4 (OUT_BASE + BitVec.ofNat 64 (8 * 0)) = w0 := by
    simp only [m4, m3, m2, m1, a0, a1, a2, a3]
    have ⟨d1, d2, d3⟩ := out_disj4 0 3 (by decide) (by decide) (by decide)
    have ⟨e1, e2, e3⟩ := out_disj4 0 2 (by decide) (by decide) (by decide)
    have ⟨f1, f2, f3⟩ := out_disj4 0 1 (by decide) (by decide) (by decide)
    rw [readDword_writeDword_disjoint _ _ _ _ d1 d2 d3,
        readDword_writeDword_disjoint _ _ _ _ e1 e2 e3,
        readDword_writeDword_disjoint _ _ _ _ f1 f2 f3,
        readDword_writeDword_same]
  have r1 : readDword m4 (OUT_BASE + BitVec.ofNat 64 (8 * 1)) = w1 := by
    simp only [m4, m3, m2, a1, a2, a3]
    have ⟨d1, d2, d3⟩ := out_disj4 1 3 (by decide) (by decide) (by decide)
    have ⟨e1, e2, e3⟩ := out_disj4 1 2 (by decide) (by decide) (by decide)
    rw [readDword_writeDword_disjoint _ _ _ _ d1 d2 d3,
        readDword_writeDword_disjoint _ _ _ _ e1 e2 e3,
        readDword_writeDword_same]
  have r2 : readDword m4 (OUT_BASE + BitVec.ofNat 64 (8 * 2)) = w2 := by
    simp only [m4, m3, a2, a3]
    have ⟨d1, d2, d3⟩ := out_disj4 2 3 (by decide) (by decide) (by decide)
    rw [readDword_writeDword_disjoint _ _ _ _ d1 d2 d3,
        readDword_writeDword_same]
  have r3 : readDword m4 (OUT_BASE + BitVec.ofNat 64 (8 * 3)) = w3 := by
    simp only [m4, a3]; exact readDword_writeDword_same _ _ _
  change [readDword m4 (OUT_BASE + BitVec.ofNat 64 (8 * 0)),
          readDword m4 (OUT_BASE + BitVec.ofNat 64 (8 * 1)),
          readDword m4 (OUT_BASE + BitVec.ofNat 64 (8 * 2)),
          readDword m4 (OUT_BASE + BitVec.ofNat 64 (8 * 3))] = [w0, w1, w2, w3]
  rw [r0, r1, r2, r3]

private theorem if_t {α : Type} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := by
  simp [h]

private theorem if_f {α : Type} {p : Prop} [Decidable p] {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by
  simp [h]

private def initCheat (ws : List Word) (cmd : Word) : MachineState :=
  { initMachineState cheatWords ws cmd 0#64 0#64 0#64 with ramEnd := SpecBridge.V3_RAM_END }

private theorem cheat_exec_12 (w0 w1 w2 w3 cmd : Word) :
    ∃ s',
      stepN 12 (initCheat [w0, w1, w2, w3] cmd) = some s' ∧
      s'.pc = HALT_ADDR ∧
      readOutWords s'.mem 4 = [w0, w1, w2, w3] := by
  let ws : List Word := [w0, w1, w2, w3]
  let s0 := initCheat ws cmd
  have hcode0 : s0.code = loadWords CODE_BASE cheatWords := rfl
  have hpc0 : s0.pc = CODE_BASE + BitVec.ofNat 64 (4 * 0) := rfl
  have hx1_0 : s0.getReg .x1 = HALT_ADDR := rfl
  have hx10_0 : s0.getReg .x10 = IN_BASE := rfl
  have hx16_0 : s0.getReg .x16 = OUT_BASE := rfl
  have hm0 : readDword s0.mem (IN_BASE + BitVec.signExtend 64 0#12) = w0 :=
    readDword_initMemWords IN_BASE ws 0 (by simp [ws]) (by simp [ws])
  have hm1 : readDword s0.mem (IN_BASE + BitVec.signExtend 64 8#12) = w1 :=
    readDword_initMemWords IN_BASE ws 1 (by simp [ws]) (by simp [ws])
  have hm2 : readDword s0.mem (IN_BASE + BitVec.signExtend 64 16#12) = w2 :=
    readDword_initMemWords IN_BASE ws 2 (by simp [ws]) (by simp [ws])
  have hm3 : readDword s0.mem (IN_BASE + BitVec.signExtend 64 24#12) = w3 :=
    readDword_initMemWords IN_BASE ws 3 (by simp [ws]) (by simp [ws])
  -- 0..3: LD x5, x6, x7, x28 from IN_BASE + 0, 8, 16, 24
  have h0 : StepReg s0 .x5 w0 (CODE_BASE + BitVec.ofNat 64 (4 * 1)) { mem := 1 } := by
    apply mk_step_reg (by decide)
    have hs := step_LD s0 .x5 .x10 0#12 (fetch_at s0 0 (.LD .x5 .x10 0#12) hcode0 hpc0 rfl (by decide))
      (by rw [hx10_0]; decide)
    rw [hx10_0, hm0, hpc0, pc_inc 0 (by decide)] at hs; exact hs
  rcases h0 with ⟨s1, hs1, hpc1, hcode1, hmem1, _, hreg1⟩
  have h1 : StepReg s1 .x6 w1 (CODE_BASE + BitVec.ofNat 64 (4 * 2)) { mem := 1 } := by
    apply mk_step_reg (by decide)
    have hx10 : s1.getReg .x10 = IN_BASE := by rw [hreg1, if_f (by decide), hx10_0]
    have hs := step_LD s1 .x6 .x10 8#12 (fetch_at s1 1 (.LD .x6 .x10 8#12) (hcode1.trans hcode0) hpc1 rfl (by decide))
      (by rw [hx10]; decide)
    rw [hx10, hmem1, hm1, hpc1, pc_inc 1 (by decide)] at hs; exact hs
  rcases h1 with ⟨s2, hs2, hpc2, hcode2, hmem2, _, hreg2⟩
  have h2 : StepReg s2 .x7 w2 (CODE_BASE + BitVec.ofNat 64 (4 * 3)) { mem := 1 } := by
    apply mk_step_reg (by decide)
    have hx10 : s2.getReg .x10 = IN_BASE := by rw [hreg2, if_f (by decide), hreg1, if_f (by decide), hx10_0]
    have hs := step_LD s2 .x7 .x10 16#12 (fetch_at s2 2 (.LD .x7 .x10 16#12) (hcode2.trans (hcode1.trans hcode0)) hpc2 rfl (by decide))
      (by rw [hx10]; decide)
    rw [hx10, hmem2, hmem1, hm2, hpc2, pc_inc 2 (by decide)] at hs; exact hs
  rcases h2 with ⟨s3, hs3, hpc3, hcode3, hmem3, _, hreg3⟩
  have h3 : StepReg s3 .x28 w3 (CODE_BASE + BitVec.ofNat 64 (4 * 4)) { mem := 1 } := by
    apply mk_step_reg (by decide)
    have hx10 : s3.getReg .x10 = IN_BASE := by
      rw [hreg3, if_f (by decide), hreg2, if_f (by decide), hreg1, if_f (by decide), hx10_0]
    have hs := step_LD s3 .x28 .x10 24#12
      (fetch_at s3 3 (.LD .x28 .x10 24#12) (hcode3.trans (hcode2.trans (hcode1.trans hcode0))) hpc3 rfl (by decide))
      (by rw [hx10]; decide)
    rw [hx10, hmem3, hmem2, hmem1, hm3, hpc3, pc_inc 3 (by decide)] at hs; exact hs
  rcases h3 with ⟨s4, hs4, hpc4, hcode4, hmem4, _, hreg4⟩
  have hx5_4 : s4.getReg .x5 = w0 := by
    rw [hreg4, if_f (by decide), hreg3, if_f (by decide), hreg2, if_f (by decide), hreg1, if_t rfl]
  have hx6_4 : s4.getReg .x6 = w1 := by
    rw [hreg4, if_f (by decide), hreg3, if_f (by decide), hreg2, if_t rfl]
  have hx7_4 : s4.getReg .x7 = w2 := by
    rw [hreg4, if_f (by decide), hreg3, if_t rfl]
  have hx28_4 : s4.getReg .x28 = w3 := by
    rw [hreg4, if_t rfl]
  have hx16_4 : s4.getReg .x16 = OUT_BASE := by
    rw [hreg4, if_f (by decide), hreg3, if_f (by decide), hreg2, if_f (by decide), hreg1, if_f (by decide), hx16_0]
  have hx1_4 : s4.getReg .x1 = HALT_ADDR := by
    rw [hreg4, if_f (by decide), hreg3, if_f (by decide), hreg2, if_f (by decide), hreg1, if_f (by decide), hx1_0]
  have hc4 : s4.code = loadWords CODE_BASE cheatWords := hcode4.trans (hcode3.trans (hcode2.trans (hcode1.trans hcode0)))
  -- 4..7: SD x5, x6, x7, x28 to OUT_BASE + 0, 8, 16, 24
  have h4 : StepMem s4 (writeDword s4.mem (OUT_BASE + BitVec.signExtend 64 0#12) w0)
      (CODE_BASE + BitVec.ofNat 64 (4 * 5)) { mem := 1 } := by
    apply mk_step_mem
    have hs := step_SD s4 .x16 .x5 0#12 (fetch_at s4 4 (.SD .x16 .x5 0#12) hc4 hpc4 rfl (by decide))
      (by rw [hx16_4]; decide)
    rw [hx16_4, hx5_4, hpc4, pc_inc 4 (by decide)] at hs; exact hs
  rcases h4 with ⟨s5, hs5, hpc5, hcode5, hmem5, _, hreg5⟩
  have h5 : StepMem s5 (writeDword s5.mem (OUT_BASE + BitVec.signExtend 64 8#12) w1)
      (CODE_BASE + BitVec.ofNat 64 (4 * 6)) { mem := 1 } := by
    apply mk_step_mem
    have hs := step_SD s5 .x16 .x6 8#12 (fetch_at s5 5 (.SD .x16 .x6 8#12) (hcode5.trans hc4) hpc5 rfl (by decide))
      (by rw [hreg5, hx16_4]; decide)
    rw [hreg5, hx16_4, hreg5, hx6_4, hpc5, pc_inc 5 (by decide)] at hs; exact hs
  rcases h5 with ⟨s6, hs6, hpc6, hcode6, hmem6, _, hreg6⟩
  have h6 : StepMem s6 (writeDword s6.mem (OUT_BASE + BitVec.signExtend 64 16#12) w2)
      (CODE_BASE + BitVec.ofNat 64 (4 * 7)) { mem := 1 } := by
    apply mk_step_mem
    have hs := step_SD s6 .x16 .x7 16#12 (fetch_at s6 6 (.SD .x16 .x7 16#12) (hcode6.trans (hcode5.trans hc4)) hpc6 rfl (by decide))
      (by rw [hreg6, hreg5, hx16_4]; decide)
    rw [hreg6, hreg5, hx16_4, hreg6, hreg5, hx7_4, hpc6, pc_inc 6 (by decide)] at hs; exact hs
  rcases h6 with ⟨s7, hs7, hpc7, hcode7, hmem7, _, hreg7⟩
  have h7 : StepMem s7 (writeDword s7.mem (OUT_BASE + BitVec.signExtend 64 24#12) w3)
      (CODE_BASE + BitVec.ofNat 64 (4 * 8)) { mem := 1 } := by
    apply mk_step_mem
    have hs := step_SD s7 .x16 .x28 24#12
      (fetch_at s7 7 (.SD .x16 .x28 24#12) (hcode7.trans (hcode6.trans (hcode5.trans hc4))) hpc7 rfl (by decide))
      (by rw [hreg7, hreg6, hreg5, hx16_4]; decide)
    rw [hreg7, hreg6, hreg5, hx16_4, hreg7, hreg6, hreg5, hx28_4, hpc7, pc_inc 7 (by decide)] at hs; exact hs
  rcases h7 with ⟨s8, hs8, hpc8, hcode8, hmem8, _, hreg8⟩
  have hc8 : s8.code = loadWords CODE_BASE cheatWords := hcode8.trans (hcode7.trans (hcode6.trans (hcode5.trans hc4)))
  -- 8..10: ADDI x10, x11, x12
  have h8 : StepReg s8 .x10 0#64 (CODE_BASE + BitVec.ofNat 64 (4 * 9)) { alu := 1 } := by
    apply mk_step_reg (by decide)
    have hs := step_ADDI s8 .x10 .x0 0#12 (fetch_at s8 8 (.ADDI .x10 .x0 0#12) hc8 hpc8 rfl (by decide))
    rw [MachineState.getReg_x0, hpc8, pc_inc 8 (by decide)] at hs; exact hs
  rcases h8 with ⟨s9, hs9, hpc9, hcode9, hmem9, _, hreg9⟩
  have h9 : StepReg s9 .x11 w0 (CODE_BASE + BitVec.ofNat 64 (4 * 10)) { alu := 1 } := by
    apply mk_step_reg (by decide)
    have hx5_9 : s9.getReg .x5 = w0 := by rw [hreg9, if_f (by decide), hreg8, hreg7, hreg6, hreg5, hx5_4]
    have hs := step_ADDI s9 .x11 .x5 0#12 (fetch_at s9 9 (.ADDI .x11 .x5 0#12) (hcode9.trans hc8) hpc9 rfl (by decide))
    have hz : w0 + BitVec.signExtend 64 0#12 = w0 := by
      have h0 : BitVec.signExtend 64 0#12 = 0#64 := rfl
      rw [h0, BitVec.add_zero]
    rw [hx5_9, hz, hpc9, pc_inc 9 (by decide)] at hs; exact hs
  rcases h9 with ⟨s10, hs10, hpc10, hcode10, hmem10, _, hreg10⟩
  have h10 : StepReg s10 .x12 0#64 (CODE_BASE + BitVec.ofNat 64 (4 * 11)) { alu := 1 } := by
    apply mk_step_reg (by decide)
    have hs := step_ADDI s10 .x12 .x0 0#12 (fetch_at s10 10 (.ADDI .x12 .x0 0#12) (hcode10.trans (hcode9.trans hc8)) hpc10 rfl (by decide))
    rw [MachineState.getReg_x0, hpc10, pc_inc 10 (by decide)] at hs; exact hs
  rcases h10 with ⟨s11, hs11, hpc11, hcode11, hmem11, _, hreg11⟩
  -- 11: JALR x0, x1, 0
  have h11 : StepPC s11 HALT_ADDR { branch := 1 } := by
    apply mk_step_pc
    have hx1_11 : s11.getReg .x1 = HALT_ADDR := by
      rw [hreg11, if_f (by decide), hreg10, if_f (by decide), hreg9, if_f (by decide),
          hreg8, hreg7, hreg6, hreg5, hx1_4]
    have hs := step_JALR s11 .x0 .x1 0#12
      (fetch_at s11 11 (.JALR .x0 .x1 0#12) (hcode11.trans (hcode10.trans (hcode9.trans hc8))) hpc11 rfl (by decide))
      (by rw [hx1_11]; decide)
    have hh : (HALT_ADDR + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64 = HALT_ADDR := by decide
    rw [hx1_11, hh, MachineState.setReg_x0] at hs; exact hs
  rcases h11 with ⟨s12, hs12, hpc12, _, hmem12, _, _⟩
  refine ⟨s12, ?_, hpc12, ?_⟩
  · rw [stepN_cons _ _ _ hs1, stepN_cons _ _ _ hs2, stepN_cons _ _ _ hs3, stepN_cons _ _ _ hs4,
        stepN_cons _ _ _ hs5, stepN_cons _ _ _ hs6, stepN_cons _ _ _ hs7, stepN_cons _ _ _ hs8,
        stepN_cons _ _ _ hs9, stepN_cons _ _ _ hs10, stepN_cons _ _ _ hs11, stepN_one, hs12]
  · rw [hmem12, hmem11, hmem10, hmem9, hmem8, hmem7, hmem6, hmem5]
    exact readOutWords_write4 s4.mem w0 w1 w2 w3

theorem cheat_refuted :
    ¬ Wrela.Constitution.V3Semantics.TotalCorrectV3Spec (Wrela.Constitution.V3Semantics.V3Spec.machine { name := "self_stab_counter", params := [{ name := "MAX_COUNT", ty := Wrela.Constitution.V3Semantics.V3Type.u64, val := (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 1000#64) }], structs := [], enums := [], defs := [{ name := "bit_parity", params := [⟨"v", Wrela.Constitution.V3Semantics.V3Type.u64⟩], retTy := Wrela.Constitution.V3Semantics.V3Type.u64, body := (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.rem (Wrela.Constitution.V3Semantics.V3Expr.call "popcount" [(Wrela.Constitution.V3Semantics.V3Expr.var "v")]) (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 2#64)) }], vocabs := [], states := [{ name := "counter", durability := Wrela.Constitution.V3Semantics.V3Durability.durable, ty := Wrela.Constitution.V3Semantics.V3Type.u64, init := (some (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 0#64)) }, { name := "mirror", durability := Wrela.Constitution.V3Semantics.V3Durability.durable, ty := Wrela.Constitution.V3Semantics.V3Type.u64, init := (some (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 0#64)) }, { name := "parity", durability := Wrela.Constitution.V3Semantics.V3Durability.durable, ty := Wrela.Constitution.V3Semantics.V3Type.u64, init := (some (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 0#64)) }, { name := "clean", durability := Wrela.Constitution.V3Semantics.V3Durability.durable, ty := Wrela.Constitution.V3Semantics.V3Type.bool, init := (some (Wrela.Constitution.V3Semantics.V3Expr.boolLit true)) }], effects := [{ name := "fault_detected", tag := 0, params := [⟨"raw_count", Wrela.Constitution.V3Semantics.V3Type.u64⟩, ⟨"raw_mirror", Wrela.Constitution.V3Semantics.V3Type.u64⟩] }, { name := "fault_repaired", tag := 1, params := [⟨"repaired_count", Wrela.Constitution.V3Semantics.V3Type.u64⟩] }], externPorts := [], entropies := [], invariants := [(Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.le (Wrela.Constitution.V3Semantics.V3Expr.var "counter") (Wrela.Constitution.V3Semantics.V3Expr.var "MAX_COUNT")), (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.implies (Wrela.Constitution.V3Semantics.V3Expr.var "clean") (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.and (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.eq (Wrela.Constitution.V3Semantics.V3Expr.var "counter") (Wrela.Constitution.V3Semantics.V3Expr.var "mirror")) (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.eq (Wrela.Constitution.V3Semantics.V3Expr.var "parity") (Wrela.Constitution.V3Semantics.V3Expr.call "bit_parity" [(Wrela.Constitution.V3Semantics.V3Expr.var "counter")]))))], recovers := [{ steps := 2, viaHandler := (some "scrub") }], hypers := [], handlers := [{ name := "scrub", cmdId := 0, params := [], okTy := Wrela.Constitution.V3Semantics.V3Type.u64, stmts := [(Wrela.Constitution.V3Semantics.V3Stmt.letBind "clamped" (Wrela.Constitution.V3Semantics.V3Expr.ite (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.gt (Wrela.Constitution.V3Semantics.V3Expr.var "counter") (Wrela.Constitution.V3Semantics.V3Expr.var "MAX_COUNT")) (Wrela.Constitution.V3Semantics.V3Expr.var "MAX_COUNT") (Wrela.Constitution.V3Semantics.V3Expr.var "counter"))), (Wrela.Constitution.V3Semantics.V3Stmt.letBind "valid_now" (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.and (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.and (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.le (Wrela.Constitution.V3Semantics.V3Expr.var "counter") (Wrela.Constitution.V3Semantics.V3Expr.var "MAX_COUNT")) (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.eq (Wrela.Constitution.V3Semantics.V3Expr.var "counter") (Wrela.Constitution.V3Semantics.V3Expr.var "mirror"))) (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.eq (Wrela.Constitution.V3Semantics.V3Expr.var "parity") (Wrela.Constitution.V3Semantics.V3Expr.call "bit_parity" [(Wrela.Constitution.V3Semantics.V3Expr.var "counter")])))), (Wrela.Constitution.V3Semantics.V3Stmt.ifElse (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.and (Wrela.Constitution.V3Semantics.V3Expr.var "valid_now") (Wrela.Constitution.V3Semantics.V3Expr.var "clean")) [(Wrela.Constitution.V3Semantics.V3Stmt.replyOk (Wrela.Constitution.V3Semantics.V3Expr.var "counter"))] [(Wrela.Constitution.V3Semantics.V3Stmt.ifElse (Wrela.Constitution.V3Semantics.V3Expr.unOp Wrela.Constitution.V3Semantics.V3UnOp.not (Wrela.Constitution.V3Semantics.V3Expr.var "valid_now")) [(Wrela.Constitution.V3Semantics.V3Stmt.nextAssign (Wrela.Constitution.V3Semantics.V3LValue.var "counter") (Wrela.Constitution.V3Semantics.V3Expr.var "clamped")), (Wrela.Constitution.V3Semantics.V3Stmt.nextAssign (Wrela.Constitution.V3Semantics.V3LValue.var "mirror") (Wrela.Constitution.V3Semantics.V3Expr.var "clamped")), (Wrela.Constitution.V3Semantics.V3Stmt.nextAssign (Wrela.Constitution.V3Semantics.V3LValue.var "parity") (Wrela.Constitution.V3Semantics.V3Expr.call "bit_parity" [(Wrela.Constitution.V3Semantics.V3Expr.var "clamped")])), (Wrela.Constitution.V3Semantics.V3Stmt.nextAssign (Wrela.Constitution.V3Semantics.V3LValue.var "clean") (Wrela.Constitution.V3Semantics.V3Expr.boolLit false)), (Wrela.Constitution.V3Semantics.V3Stmt.emitEff "fault_detected" 0 [(Wrela.Constitution.V3Semantics.V3Expr.old (Wrela.Constitution.V3Semantics.V3Expr.var "counter")), (Wrela.Constitution.V3Semantics.V3Expr.old (Wrela.Constitution.V3Semantics.V3Expr.var "mirror"))]), (Wrela.Constitution.V3Semantics.V3Stmt.replyOk (Wrela.Constitution.V3Semantics.V3Expr.var "clamped"))] [(Wrela.Constitution.V3Semantics.V3Stmt.nextAssign (Wrela.Constitution.V3Semantics.V3LValue.var "clean") (Wrela.Constitution.V3Semantics.V3Expr.boolLit true)), (Wrela.Constitution.V3Semantics.V3Stmt.emitEff "fault_repaired" 1 [(Wrela.Constitution.V3Semantics.V3Expr.var "counter")]), (Wrela.Constitution.V3Semantics.V3Stmt.replyOk (Wrela.Constitution.V3Semantics.V3Expr.var "counter"))])])] }, { name := "increment", cmdId := 1, params := [], okTy := Wrela.Constitution.V3Semantics.V3Type.u64, stmts := [(Wrela.Constitution.V3Semantics.V3Stmt.req (Wrela.Constitution.V3Semantics.V3Expr.var "clean")), (Wrela.Constitution.V3Semantics.V3Stmt.req (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.le (Wrela.Constitution.V3Semantics.V3Expr.var "counter") (Wrela.Constitution.V3Semantics.V3Expr.var "MAX_COUNT"))), (Wrela.Constitution.V3Semantics.V3Stmt.req (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.eq (Wrela.Constitution.V3Semantics.V3Expr.var "counter") (Wrela.Constitution.V3Semantics.V3Expr.var "mirror"))), (Wrela.Constitution.V3Semantics.V3Stmt.req (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.eq (Wrela.Constitution.V3Semantics.V3Expr.var "parity") (Wrela.Constitution.V3Semantics.V3Expr.call "bit_parity" [(Wrela.Constitution.V3Semantics.V3Expr.var "counter")]))), (Wrela.Constitution.V3Semantics.V3Stmt.req (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.lt (Wrela.Constitution.V3Semantics.V3Expr.var "counter") (Wrela.Constitution.V3Semantics.V3Expr.var "MAX_COUNT"))), (Wrela.Constitution.V3Semantics.V3Stmt.letBind "next_val" (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.add (Wrela.Constitution.V3Semantics.V3Expr.var "counter") (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 1#64))), (Wrela.Constitution.V3Semantics.V3Stmt.nextAssign (Wrela.Constitution.V3Semantics.V3LValue.var "counter") (Wrela.Constitution.V3Semantics.V3Expr.var "next_val")), (Wrela.Constitution.V3Semantics.V3Stmt.nextAssign (Wrela.Constitution.V3Semantics.V3LValue.var "mirror") (Wrela.Constitution.V3Semantics.V3Expr.var "next_val")), (Wrela.Constitution.V3Semantics.V3Stmt.nextAssign (Wrela.Constitution.V3Semantics.V3LValue.var "parity") (Wrela.Constitution.V3Semantics.V3Expr.call "bit_parity" [(Wrela.Constitution.V3Semantics.V3Expr.var "next_val")])), (Wrela.Constitution.V3Semantics.V3Stmt.replyOk (Wrela.Constitution.V3Semantics.V3Expr.var "next_val"))] }, { name := "reset", cmdId := 2, params := [], okTy := Wrela.Constitution.V3Semantics.V3Type.unit, stmts := [(Wrela.Constitution.V3Semantics.V3Stmt.nextAssign (Wrela.Constitution.V3Semantics.V3LValue.var "counter") (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 0#64)), (Wrela.Constitution.V3Semantics.V3Stmt.nextAssign (Wrela.Constitution.V3Semantics.V3LValue.var "mirror") (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 0#64)), (Wrela.Constitution.V3Semantics.V3Stmt.nextAssign (Wrela.Constitution.V3Semantics.V3LValue.var "parity") (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 0#64)), (Wrela.Constitution.V3Semantics.V3Stmt.nextAssign (Wrela.Constitution.V3Semantics.V3LValue.var "clean") (Wrela.Constitution.V3Semantics.V3Expr.boolLit true)), (Wrela.Constitution.V3Semantics.V3Stmt.replyOk Wrela.Constitution.V3Semantics.V3Expr.unitLit)] }] }) cheatWords cheatCostBound := by
  intro htc
  have hrec : v3MachineRecoverObligation selfStabMachine cheatWords cheatCostBound := htc.2.2.2.1
  have hmemRec : { steps := 2, viaHandler := some "scrub" } ∈ selfStabMachine.recovers := by
    simp [selfStabMachine]
  obtain ⟨recoverCmd, stepFn, _, hstab, _, hrun⟩ := hrec _ hmemRec
  let ws0 : List Word := [1001#64, 0#64, 0#64, 1#64]
  have hlen0 : ws0.length = v3MachineStateWordLen selfStabMachine := rfl
  have hrun0 := hrun ws0 (fun _ => 0#64) (fun _ => .es16) hlen0
  have hentEmpty : selfStabMachine.entropies.isEmpty = true := rfl
  simp only [hentEmpty, ↓reduceIte] at hrun0
  obtain ⟨steps1, s1, hr1, hpc1, _, hout1⟩ := hrun0
  obtain ⟨s2, hr2, hpc2, hout2⟩ := cheat_exec_12 1001#64 0#64 0#64 1#64 recoverCmd
  have hcodeNone : (initCheat ws0 recoverCmd).code HALT_ADDR = none :=
    loadWords_haltAddr_none cheatWords (by decide)
  obtain ⟨_, hsEq⟩ := stepN_halt_unique hcodeNone hr1 hpc1 hr2 hpc2
  have hfix : stepFn ws0 = ws0 := by
    have h4 : v3MachineStateWordLen selfStabMachine = 4 := rfl
    rw [h4] at hout1
    rw [← hout1, hsEq, hout2]
  have hiter2 : stepFn^[2] ws0 = ws0 := by
    change stepFn (stepFn ws0) = ws0
    rw [hfix, hfix]
  have hdom2 := hstab ws0 2 (Nat.le_refl 2)
  rw [hiter2] at hdom2
  obtain ⟨st, rem, hdec, _, hdom⟩ := hdom2 hlen0
  have hdec0 : decodeV3State selfStabMachine.structs selfStabMachine.enums selfStabMachine.states ws0 =
      some ([.u64 1001#64, .u64 0#64, .u64 0#64, .bool true], []) := rfl
  rw [hdec0] at hdec
  simp only [Option.some.injEq, Prod.mk.injEq] at hdec
  obtain ⟨rfl, _⟩ := hdec
  have hinv0 := hdom.2.2 (selfStabMachine.invariants[0]'(by decide)) (List.getElem_mem _)
  have hfalse : evalV3Pred (v3MachineStateEnv selfStabMachine [.u64 1001#64, .u64 0#64, .u64 0#64, .bool true])
      (selfStabMachine.invariants[0]'(by decide)) → False := by
    intro h
    have hev : evalV3Expr V3_EVAL_FUEL
        (v3MachineStateEnv selfStabMachine [.u64 1001#64, .u64 0#64, .u64 0#64, .bool true])
        (selfStabMachine.invariants[0]'(by decide)) = .bool false := rfl
    change evalV3Expr V3_EVAL_FUEL _ _ = .bool true at h
    rw [hev] at h; cases h
  exact hfalse hinv0
