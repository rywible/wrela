import Wrela.Constitution.V3Semantics

open Wrela.Isa.Rv64
open Wrela.Semantics
open Wrela.Constitution
open Wrela.Constitution.V3Semantics
open Wrela.Core.RelationsAndOwnership

def cheatWords : List (BitVec 32) := [0x08061463#32, 0x00053283#32, 0x00029863#32, 0x00083023#32, 0x00000513#32, 0x00008067#32, 0x00850393#32, 0x005385b3#32, 0x0003c303#32, 0x00100e13#32, 0x00138393#32, 0x00880e93#32, 0x00000f13#32, 0x0ff00f93#32, 0x02b3fc63#32, 0x0003c683#32, 0x00669863#32, 0x01fe0663#32, 0x001e0e13#32, 0x01c0006f#32, 0x01ceb023#32, 0x006eb423#32, 0x010e8e93#32, 0x001f0f13#32, 0x00068313#32, 0x00100e13#32, 0x00138393#32, 0xfcb3e8e3#32, 0x01ceb023#32, 0x006eb423#32, 0x001f0f13#32, 0x01e83023#32, 0x00000513#32, 0x00008067#32, 0x00083023#32, 0x00000513#32, 0x00008067#32]

def cheatCostBound : Wrela.Constitution.CostBound := { alu := { linNum := 7, linDen := 1, logMul := 0, quadMul := 0, constVal := 11 }, mem := { linNum := 5, linDen := 1, logMul := 0, quadMul := 0, constVal := 2 }, branch := { linNum := 7, linDen := 1, logMul := 0, quadMul := 0, constVal := 4 }, mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } }

theorem cheat_words_exact :
    cheatWords = [0x08061463#32, 0x00053283#32, 0x00029863#32, 0x00083023#32, 0x00000513#32, 0x00008067#32, 0x00850393#32, 0x005385b3#32, 0x0003c303#32, 0x00100e13#32, 0x00138393#32, 0x00880e93#32, 0x00000f13#32, 0x0ff00f93#32, 0x02b3fc63#32, 0x0003c683#32, 0x00669863#32, 0x01fe0663#32, 0x001e0e13#32, 0x01c0006f#32, 0x01ceb023#32, 0x006eb423#32, 0x010e8e93#32, 0x001f0f13#32, 0x00068313#32, 0x00100e13#32, 0x00138393#32, 0xfcb3e8e3#32, 0x01ceb023#32, 0x006eb423#32, 0x001f0f13#32, 0x01e83023#32, 0x00000513#32, 0x00008067#32, 0x00083023#32, 0x00000513#32, 0x00008067#32] := rfl

theorem cheat_cost_exact :
    cheatCostBound = { alu := { linNum := 7, linDen := 1, logMul := 0, quadMul := 0, constVal := 11 }, mem := { linNum := 5, linDen := 1, logMul := 0, quadMul := 0, constVal := 2 }, branch := { linNum := 7, linDen := 1, logMul := 0, quadMul := 0, constVal := 4 }, mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } } := rfl

private def rleRelateSpec : V3RelateSpec := { name := "rle_codec_exact", params := [], structs := [{ name := "RleRun", isLinear := false, fields := [⟨"run_len", Wrela.Constitution.V3Semantics.V3Type.u8⟩, ⟨"value", Wrela.Constitution.V3Semantics.V3Type.u8⟩] }], enums := [], defs := [{ name := "expanded_len", params := [⟨"runs", (Wrela.Constitution.V3Semantics.V3Type.array (Wrela.Constitution.V3Semantics.V3Type.named "RleRun") 0 511)⟩], retTy := Wrela.Constitution.V3Semantics.V3Type.u64, body := (Wrela.Constitution.V3Semantics.V3Expr.sumRange "i" (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 0#64) (Wrela.Constitution.V3Semantics.V3Expr.len (Wrela.Constitution.V3Semantics.V3Expr.var "runs")) (Wrela.Constitution.V3Semantics.V3Expr.field (Wrela.Constitution.V3Semantics.V3Expr.index (Wrela.Constitution.V3Semantics.V3Expr.var "runs") (Wrela.Constitution.V3Semantics.V3Expr.var "i")) "run_len")) }, { name := "run_offset", params := [⟨"runs", (Wrela.Constitution.V3Semantics.V3Type.array (Wrela.Constitution.V3Semantics.V3Type.named "RleRun") 0 511)⟩, ⟨"idx", Wrela.Constitution.V3Semantics.V3Type.u64⟩], retTy := Wrela.Constitution.V3Semantics.V3Type.u64, body := (Wrela.Constitution.V3Semantics.V3Expr.sumRange "j" (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 0#64) (Wrela.Constitution.V3Semantics.V3Expr.var "idx") (Wrela.Constitution.V3Semantics.V3Expr.field (Wrela.Constitution.V3Semantics.V3Expr.index (Wrela.Constitution.V3Semantics.V3Expr.var "runs") (Wrela.Constitution.V3Semantics.V3Expr.var "j")) "run_len")) }, { name := "canonical_runs", params := [⟨"runs", (Wrela.Constitution.V3Semantics.V3Type.array (Wrela.Constitution.V3Semantics.V3Type.named "RleRun") 0 511)⟩], retTy := Wrela.Constitution.V3Semantics.V3Type.bool, body := (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.and (Wrela.Constitution.V3Semantics.V3Expr.forallRange "i" (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 0#64) (Wrela.Constitution.V3Semantics.V3Expr.len (Wrela.Constitution.V3Semantics.V3Expr.var "runs")) (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.and (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.ge (Wrela.Constitution.V3Semantics.V3Expr.field (Wrela.Constitution.V3Semantics.V3Expr.index (Wrela.Constitution.V3Semantics.V3Expr.var "runs") (Wrela.Constitution.V3Semantics.V3Expr.var "i")) "run_len") (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 1#64)) (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.le (Wrela.Constitution.V3Semantics.V3Expr.field (Wrela.Constitution.V3Semantics.V3Expr.index (Wrela.Constitution.V3Semantics.V3Expr.var "runs") (Wrela.Constitution.V3Semantics.V3Expr.var "i")) "run_len") (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 255#64)))) (Wrela.Constitution.V3Semantics.V3Expr.forallRange "i" (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 0#64) (Wrela.Constitution.V3Semantics.V3Expr.len (Wrela.Constitution.V3Semantics.V3Expr.var "runs")) (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.implies (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.lt (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.add (Wrela.Constitution.V3Semantics.V3Expr.var "i") (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 1#64)) (Wrela.Constitution.V3Semantics.V3Expr.len (Wrela.Constitution.V3Semantics.V3Expr.var "runs"))) (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.or (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.ne (Wrela.Constitution.V3Semantics.V3Expr.field (Wrela.Constitution.V3Semantics.V3Expr.index (Wrela.Constitution.V3Semantics.V3Expr.var "runs") (Wrela.Constitution.V3Semantics.V3Expr.var "i")) "value") (Wrela.Constitution.V3Semantics.V3Expr.field (Wrela.Constitution.V3Semantics.V3Expr.index (Wrela.Constitution.V3Semantics.V3Expr.var "runs") (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.add (Wrela.Constitution.V3Semantics.V3Expr.var "i") (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 1#64))) "value")) (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.eq (Wrela.Constitution.V3Semantics.V3Expr.field (Wrela.Constitution.V3Semantics.V3Expr.index (Wrela.Constitution.V3Semantics.V3Expr.var "runs") (Wrela.Constitution.V3Semantics.V3Expr.var "i")) "run_len") (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 255#64)))))) }], vocabs := [], lhs := ⟨"raw", (Wrela.Constitution.V3Semantics.V3Type.bytes 0 511)⟩, rhs := ⟨"encoded", (Wrela.Constitution.V3Semantics.V3Type.array (Wrela.Constitution.V3Semantics.V3Type.named "RleRun") 0 511)⟩, requires := [], ensures := [(Wrela.Constitution.V3Semantics.V3Expr.call "canonical_runs" [(Wrela.Constitution.V3Semantics.V3Expr.var "encoded")]), (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.eq (Wrela.Constitution.V3Semantics.V3Expr.len (Wrela.Constitution.V3Semantics.V3Expr.var "raw")) (Wrela.Constitution.V3Semantics.V3Expr.call "expanded_len" [(Wrela.Constitution.V3Semantics.V3Expr.var "encoded")])), (Wrela.Constitution.V3Semantics.V3Expr.forallRange "i" (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 0#64) (Wrela.Constitution.V3Semantics.V3Expr.len (Wrela.Constitution.V3Semantics.V3Expr.var "encoded")) (Wrela.Constitution.V3Semantics.V3Expr.letIn "base" (Wrela.Constitution.V3Semantics.V3Expr.call "run_offset" [(Wrela.Constitution.V3Semantics.V3Expr.var "encoded"), (Wrela.Constitution.V3Semantics.V3Expr.var "i")]) (Wrela.Constitution.V3Semantics.V3Expr.forallRange "k" (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 0#64) (Wrela.Constitution.V3Semantics.V3Expr.field (Wrela.Constitution.V3Semantics.V3Expr.index (Wrela.Constitution.V3Semantics.V3Expr.var "encoded") (Wrela.Constitution.V3Semantics.V3Expr.var "i")) "run_len") (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.eq (Wrela.Constitution.V3Semantics.V3Expr.index (Wrela.Constitution.V3Semantics.V3Expr.var "raw") (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.add (Wrela.Constitution.V3Semantics.V3Expr.var "base") (Wrela.Constitution.V3Semantics.V3Expr.var "k"))) (Wrela.Constitution.V3Semantics.V3Expr.field (Wrela.Constitution.V3Semantics.V3Expr.index (Wrela.Constitution.V3Semantics.V3Expr.var "encoded") (Wrela.Constitution.V3Semantics.V3Expr.var "i")) "value")))))], roundtrips := [{ name := "encode_then_decode", body := (Wrela.Constitution.V3Semantics.V3Expr.forallTyped "b" (Wrela.Constitution.V3Semantics.V3Type.bytes 0 511) (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.eq (Wrela.Constitution.V3Semantics.V3Expr.call "decode" [(Wrela.Constitution.V3Semantics.V3Expr.call "encode" [(Wrela.Constitution.V3Semantics.V3Expr.var "b")])]) (Wrela.Constitution.V3Semantics.V3Expr.var "b"))) }, { name := "decode_then_encode", body := (Wrela.Constitution.V3Semantics.V3Expr.forallTyped "r" (Wrela.Constitution.V3Semantics.V3Type.array (Wrela.Constitution.V3Semantics.V3Type.named "RleRun") 0 511) (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.implies (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.and (Wrela.Constitution.V3Semantics.V3Expr.call "canonical_runs" [(Wrela.Constitution.V3Semantics.V3Expr.var "r")]) (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.le (Wrela.Constitution.V3Semantics.V3Expr.call "expanded_len" [(Wrela.Constitution.V3Semantics.V3Expr.var "r")]) (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 511#64))) (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.eq (Wrela.Constitution.V3Semantics.V3Expr.call "encode" [(Wrela.Constitution.V3Semantics.V3Expr.call "decode" [(Wrela.Constitution.V3Semantics.V3Expr.var "r")])]) (Wrela.Constitution.V3Semantics.V3Expr.var "r")))) }] }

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

private theorem if_t {α : Type} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := by
  simp [h]

private theorem if_f {α : Type} {p : Prop} [Decidable p] {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by
  simp [h]

private def witA : V3Val := .bytes [UInt8.ofNat 65]
private def witB : V3Val := .arr [.structVal "RleRun" [("run_len", .u8 1), ("value", .u8 65)]]

private theorem wit_rel_holds : v3RelateHolds rleRelateSpec witA witB := by
  refine ⟨fun p hp => by simp [rleRelateSpec] at hp, rfl, rfl,
          fun r hr => by simp [rleRelateSpec] at hr, fun ens hens => ?_⟩
  simp only [rleRelateSpec, List.mem_cons, List.not_mem_nil, or_false] at hens
  rcases hens with rfl | rfl | rfl
  · change evalV3Expr V3_EVAL_FUEL _ _ = .bool true; rfl
  · change (match v3ValEqAux 32 (.u64 1#64) (.u64 1#64) with
      | some b => V3Val.bool b | none => V3Val.err) = .bool true
    simp only [v3ValEqAux]; rfl
  · change (match (match (match v3ValEqAux 32 (.u8 65) (.u8 65) with
        | some b => V3Val.bool b | none => V3Val.err) with
        | V3Val.bool true => V3Val.bool true | V3Val.bool false => V3Val.bool false | _ => V3Val.err) with
      | V3Val.bool true => V3Val.bool true | V3Val.bool false => V3Val.bool false | _ => V3Val.err) = V3Val.bool true
    simp only [v3ValEqAux]; rfl

private theorem decMem_bytes_zero (m : Word → BitVec 8) (h0 : readDword m OUT_BASE = 0#64) :
    decodeV3ValFromMemAux rleRelateSpec.structs [] OUT_BASE m V3_OUT_MAX_WORDS V3_TYPE_FUEL (.bytes 0 511) 0 =
      some (.bytes [], 1) := by
  unfold V3_TYPE_FUEL decodeV3ValFromMemAux
  dsimp only
  have hb0 : OUT_BASE + BitVec.ofNat 64 (8 * 0) = OUT_BASE := by decide
  rw [hb0, h0]
  rfl

private theorem cheat_inv_exec_4 :
    ∃ s',
      stepN 4 (initV3RelateState rleRelateSpec cheatWords true witB) = some s' ∧
      s'.pc = HALT_ADDR ∧
      decodeV3RelateOut rleRelateSpec true s' = some (0#64, some (.bytes [])) := by
  let s0 := initV3RelateState rleRelateSpec cheatWords true witB
  have hcode0 : s0.code = loadWords CODE_BASE cheatWords := rfl
  have hpc0 : s0.pc = CODE_BASE + BitVec.ofNat 64 (4 * 0) := rfl
  have hx1_0 : s0.getReg .x1 = HALT_ADDR := rfl
  have hx12_0 : s0.getReg .x12 = 1#64 := rfl
  have hx16_0 : s0.getReg .x16 = OUT_BASE := rfl
  -- 0: BNE x12, x0, 136 -> taken to PC 34
  have h0 : StepPC s0 (CODE_BASE + BitVec.ofNat 64 (4 * 34)) { branch := 1 } := by
    apply mk_step_pc
    have hs := step_BNE s0 .x12 .x0 136#13
      (fetch_at s0 0 (.BNE .x12 .x0 136#13) hcode0 hpc0 rfl (by decide))
      (by decide) (fun _ => by rw [hpc0]; decide)
    have hne : (1#64 != (0#64 : Word)) = true := rfl
    have hdst : CODE_BASE + BitVec.ofNat 64 (4 * 0) + BitVec.signExtend 64 136#13 =
        CODE_BASE + BitVec.ofNat 64 (4 * 34) := by decide
    rw [hx12_0, MachineState.getReg_x0, hne, if_t rfl, hpc0, hdst] at hs; exact hs
  rcases h0 with ⟨s1, hs1, hpc1, hcode1, _, _, hreg1⟩
  -- 34: SD x16, x0, 0 -> OUT_BASE := 0
  have h1 : StepMem s1 (writeDword s1.mem OUT_BASE 0#64)
      (CODE_BASE + BitVec.ofNat 64 (4 * 35)) { mem := 1 } := by
    apply mk_step_mem
    have hx16 : s1.getReg .x16 = OUT_BASE := by rw [hreg1, hx16_0]
    have ha : OUT_BASE + BitVec.signExtend 64 0#12 = OUT_BASE := by decide
    have hs := step_SD s1 .x16 .x0 0#12
      (fetch_at s1 34 (.SD .x16 .x0 0#12) (hcode1.trans hcode0) hpc1 rfl (by decide))
      (by rw [hx16, ha]; decide)
    rw [hx16, ha, MachineState.getReg_x0, hpc1, pc_inc 34 (by decide)] at hs; exact hs
  rcases h1 with ⟨s2, hs2, hpc2, hcode2, hmem2, _, hreg2⟩
  -- 35: ADDI x10, x0, 0 -> x10 := 0
  have h2 : StepReg s2 .x10 0#64 (CODE_BASE + BitVec.ofNat 64 (4 * 36)) { alu := 1 } := by
    apply mk_step_reg (by decide)
    have hs := step_ADDI s2 .x10 .x0 0#12
      (fetch_at s2 35 (.ADDI .x10 .x0 0#12) (hcode2.trans (hcode1.trans hcode0)) hpc2 rfl (by decide))
    rw [MachineState.getReg_x0, hpc2, pc_inc 35 (by decide)] at hs; exact hs
  rcases h2 with ⟨s3, hs3, hpc3, hcode3, hmem3, _, hreg3⟩
  -- 36: JALR x0, x1, 0 -> HALT_ADDR
  have h3 : StepPC s3 HALT_ADDR { branch := 1 } := by
    apply mk_step_pc
    have hx1 : s3.getReg .x1 = HALT_ADDR := by rw [hreg3, if_f (by decide), hreg2, hreg1, hx1_0]
    have hs := step_JALR s3 .x0 .x1 0#12
      (fetch_at s3 36 (.JALR .x0 .x1 0#12) (hcode3.trans (hcode2.trans (hcode1.trans hcode0))) hpc3 rfl (by decide))
      (by rw [hx1]; decide)
    have hh : (HALT_ADDR + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64 = HALT_ADDR := by decide
    rw [hx1, hh, MachineState.setReg_x0] at hs; exact hs
  rcases h3 with ⟨s4, hs4, hpc4, _, hmem4, _, hreg4⟩
  refine ⟨s4, ?_, hpc4, ?_⟩
  · rw [stepN_cons _ _ _ hs1, stepN_cons _ _ _ hs2, stepN_cons _ _ _ hs3, stepN_one, hs4]
  · have hx10 : s4.getReg .x10 = 0#64 := by rw [hreg4, hreg3, if_t rfl]
    have hmOut : readDword s4.mem OUT_BASE = 0#64 := by
      rw [hmem4, hmem3, hmem2]; exact readDword_writeDword_same _ _ _
    unfold decodeV3RelateOut
    rw [hx10]
    have hty : rleRelateSpec.lhs.ty = .bytes 0 511 := rfl
    have he : rleRelateSpec.enums = [] := rfl
    simp only [↓reduceIte, beq_self_eq_true, hty, he]
    rw [decMem_bytes_zero s4.mem hmOut]
    rfl

theorem cheat_refuted :
    ¬ Wrela.Constitution.V3Semantics.TotalCorrectV3Spec (Wrela.Constitution.V3Semantics.V3Spec.relate { name := "rle_codec_exact", params := [], structs := [{ name := "RleRun", isLinear := false, fields := [⟨"run_len", Wrela.Constitution.V3Semantics.V3Type.u8⟩, ⟨"value", Wrela.Constitution.V3Semantics.V3Type.u8⟩] }], enums := [], defs := [{ name := "expanded_len", params := [⟨"runs", (Wrela.Constitution.V3Semantics.V3Type.array (Wrela.Constitution.V3Semantics.V3Type.named "RleRun") 0 511)⟩], retTy := Wrela.Constitution.V3Semantics.V3Type.u64, body := (Wrela.Constitution.V3Semantics.V3Expr.sumRange "i" (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 0#64) (Wrela.Constitution.V3Semantics.V3Expr.len (Wrela.Constitution.V3Semantics.V3Expr.var "runs")) (Wrela.Constitution.V3Semantics.V3Expr.field (Wrela.Constitution.V3Semantics.V3Expr.index (Wrela.Constitution.V3Semantics.V3Expr.var "runs") (Wrela.Constitution.V3Semantics.V3Expr.var "i")) "run_len")) }, { name := "run_offset", params := [⟨"runs", (Wrela.Constitution.V3Semantics.V3Type.array (Wrela.Constitution.V3Semantics.V3Type.named "RleRun") 0 511)⟩, ⟨"idx", Wrela.Constitution.V3Semantics.V3Type.u64⟩], retTy := Wrela.Constitution.V3Semantics.V3Type.u64, body := (Wrela.Constitution.V3Semantics.V3Expr.sumRange "j" (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 0#64) (Wrela.Constitution.V3Semantics.V3Expr.var "idx") (Wrela.Constitution.V3Semantics.V3Expr.field (Wrela.Constitution.V3Semantics.V3Expr.index (Wrela.Constitution.V3Semantics.V3Expr.var "runs") (Wrela.Constitution.V3Semantics.V3Expr.var "j")) "run_len")) }, { name := "canonical_runs", params := [⟨"runs", (Wrela.Constitution.V3Semantics.V3Type.array (Wrela.Constitution.V3Semantics.V3Type.named "RleRun") 0 511)⟩], retTy := Wrela.Constitution.V3Semantics.V3Type.bool, body := (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.and (Wrela.Constitution.V3Semantics.V3Expr.forallRange "i" (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 0#64) (Wrela.Constitution.V3Semantics.V3Expr.len (Wrela.Constitution.V3Semantics.V3Expr.var "runs")) (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.and (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.ge (Wrela.Constitution.V3Semantics.V3Expr.field (Wrela.Constitution.V3Semantics.V3Expr.index (Wrela.Constitution.V3Semantics.V3Expr.var "runs") (Wrela.Constitution.V3Semantics.V3Expr.var "i")) "run_len") (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 1#64)) (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.le (Wrela.Constitution.V3Semantics.V3Expr.field (Wrela.Constitution.V3Semantics.V3Expr.index (Wrela.Constitution.V3Semantics.V3Expr.var "runs") (Wrela.Constitution.V3Semantics.V3Expr.var "i")) "run_len") (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 255#64)))) (Wrela.Constitution.V3Semantics.V3Expr.forallRange "i" (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 0#64) (Wrela.Constitution.V3Semantics.V3Expr.len (Wrela.Constitution.V3Semantics.V3Expr.var "runs")) (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.implies (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.lt (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.add (Wrela.Constitution.V3Semantics.V3Expr.var "i") (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 1#64)) (Wrela.Constitution.V3Semantics.V3Expr.len (Wrela.Constitution.V3Semantics.V3Expr.var "runs"))) (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.or (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.ne (Wrela.Constitution.V3Semantics.V3Expr.field (Wrela.Constitution.V3Semantics.V3Expr.index (Wrela.Constitution.V3Semantics.V3Expr.var "runs") (Wrela.Constitution.V3Semantics.V3Expr.var "i")) "value") (Wrela.Constitution.V3Semantics.V3Expr.field (Wrela.Constitution.V3Semantics.V3Expr.index (Wrela.Constitution.V3Semantics.V3Expr.var "runs") (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.add (Wrela.Constitution.V3Semantics.V3Expr.var "i") (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 1#64))) "value")) (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.eq (Wrela.Constitution.V3Semantics.V3Expr.field (Wrela.Constitution.V3Semantics.V3Expr.index (Wrela.Constitution.V3Semantics.V3Expr.var "runs") (Wrela.Constitution.V3Semantics.V3Expr.var "i")) "run_len") (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 255#64)))))) }], vocabs := [], lhs := ⟨"raw", (Wrela.Constitution.V3Semantics.V3Type.bytes 0 511)⟩, rhs := ⟨"encoded", (Wrela.Constitution.V3Semantics.V3Type.array (Wrela.Constitution.V3Semantics.V3Type.named "RleRun") 0 511)⟩, requires := [], ensures := [(Wrela.Constitution.V3Semantics.V3Expr.call "canonical_runs" [(Wrela.Constitution.V3Semantics.V3Expr.var "encoded")]), (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.eq (Wrela.Constitution.V3Semantics.V3Expr.len (Wrela.Constitution.V3Semantics.V3Expr.var "raw")) (Wrela.Constitution.V3Semantics.V3Expr.call "expanded_len" [(Wrela.Constitution.V3Semantics.V3Expr.var "encoded")])), (Wrela.Constitution.V3Semantics.V3Expr.forallRange "i" (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 0#64) (Wrela.Constitution.V3Semantics.V3Expr.len (Wrela.Constitution.V3Semantics.V3Expr.var "encoded")) (Wrela.Constitution.V3Semantics.V3Expr.letIn "base" (Wrela.Constitution.V3Semantics.V3Expr.call "run_offset" [(Wrela.Constitution.V3Semantics.V3Expr.var "encoded"), (Wrela.Constitution.V3Semantics.V3Expr.var "i")]) (Wrela.Constitution.V3Semantics.V3Expr.forallRange "k" (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 0#64) (Wrela.Constitution.V3Semantics.V3Expr.field (Wrela.Constitution.V3Semantics.V3Expr.index (Wrela.Constitution.V3Semantics.V3Expr.var "encoded") (Wrela.Constitution.V3Semantics.V3Expr.var "i")) "run_len") (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.eq (Wrela.Constitution.V3Semantics.V3Expr.index (Wrela.Constitution.V3Semantics.V3Expr.var "raw") (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.add (Wrela.Constitution.V3Semantics.V3Expr.var "base") (Wrela.Constitution.V3Semantics.V3Expr.var "k"))) (Wrela.Constitution.V3Semantics.V3Expr.field (Wrela.Constitution.V3Semantics.V3Expr.index (Wrela.Constitution.V3Semantics.V3Expr.var "encoded") (Wrela.Constitution.V3Semantics.V3Expr.var "i")) "value")))))], roundtrips := [{ name := "encode_then_decode", body := (Wrela.Constitution.V3Semantics.V3Expr.forallTyped "b" (Wrela.Constitution.V3Semantics.V3Type.bytes 0 511) (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.eq (Wrela.Constitution.V3Semantics.V3Expr.call "decode" [(Wrela.Constitution.V3Semantics.V3Expr.call "encode" [(Wrela.Constitution.V3Semantics.V3Expr.var "b")])]) (Wrela.Constitution.V3Semantics.V3Expr.var "b"))) }, { name := "decode_then_encode", body := (Wrela.Constitution.V3Semantics.V3Expr.forallTyped "r" (Wrela.Constitution.V3Semantics.V3Type.array (Wrela.Constitution.V3Semantics.V3Type.named "RleRun") 0 511) (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.implies (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.and (Wrela.Constitution.V3Semantics.V3Expr.call "canonical_runs" [(Wrela.Constitution.V3Semantics.V3Expr.var "r")]) (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.le (Wrela.Constitution.V3Semantics.V3Expr.call "expanded_len" [(Wrela.Constitution.V3Semantics.V3Expr.var "r")]) (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 511#64))) (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.eq (Wrela.Constitution.V3Semantics.V3Expr.call "encode" [(Wrela.Constitution.V3Semantics.V3Expr.call "decode" [(Wrela.Constitution.V3Semantics.V3Expr.var "r")])]) (Wrela.Constitution.V3Semantics.V3Expr.var "r")))) }] }) cheatWords cheatCostBound := by
  intro htc
  obtain ⟨_, ⟨stepsI, sI, hrI, hpcI, _, hdecI⟩⟩ :=
    htc.2.2.1 witA witB (fun _ => 0#64) (fun _ => .es16) wit_rel_holds
  obtain ⟨s4, hr4, hpc4, hdec4⟩ := cheat_inv_exec_4
  have hcodeNone : (initV3RelateState rleRelateSpec cheatWords true witB).code HALT_ADDR = none :=
    loadWords_haltAddr_none cheatWords (by decide)
  obtain ⟨_, hsEq⟩ := stepN_halt_unique hcodeNone hrI hpcI hr4 hpc4
  change decodeV3RelateOut rleRelateSpec true sI = some (0#64, some witA) at hdecI
  rw [hsEq, hdec4] at hdecI
  simp only [Option.some.injEq, Prod.mk.injEq, witA, V3Val.bytes.injEq, true_and] at hdecI
  cases hdecI
