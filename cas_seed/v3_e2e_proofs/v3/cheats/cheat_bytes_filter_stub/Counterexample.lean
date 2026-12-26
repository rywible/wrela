/-
  cheats/cheat_bytes_filter_stub/Counterexample.lean:
  Machine-checked, zero-`sorry` proof that the stub binary `[0x00000513, 0x00008067]`
  (`addi x10, x0, 0; jalr x0, x1, 0`) CANNOT satisfy `TotalCorrectV3Spec` for
  `specs/v3/bytes_filter.wrela` under ANY `CostBound`.

  Witness: `data = [10]`, `threshold = 5`.
  The stub halts in 2 steps leaving `OUT_BASE` all-zero (`out = []`), contradicting
  `len(out) == count(i in 0..1: data[i] >= 5) == 1`.
-/
import Wrela.Constitution.V3Semantics

open Wrela.Isa.Rv64
open Wrela.Semantics
open Wrela.Constitution
open Wrela.Constitution.V3Semantics

def stubWords : List (BitVec 32) := [0x00000513#32, 0x00008067#32]

theorem stubWords_exact : stubWords = [0x00000513#32, 0x00008067#32] := rfl

private abbrev bytesFilterSpec : V3PureSpec :=
  { name := "bytes_filter"
    params := []
    structs := []
    enums := []
    defs := []
    vocabs := []
    inputs := [⟨"data", V3Type.bytes 1 1024⟩, ⟨"threshold", V3Type.u8⟩]
    outputs := [⟨"out", V3Type.bytes 0 1024⟩]
    entropies := []
    requires := []
    ensures :=
      [ V3Expr.binOp V3BinOp.eq (V3Expr.len (V3Expr.var "out"))
          (V3Expr.countRange "i" (V3Expr.u64Lit 0#64) (V3Expr.len (V3Expr.var "data"))
            (V3Expr.binOp V3BinOp.ge (V3Expr.index (V3Expr.var "data") (V3Expr.var "i")) (V3Expr.var "threshold")))
      , V3Expr.forallRange "k" (V3Expr.u64Lit 0#64) (V3Expr.len (V3Expr.var "out"))
          (V3Expr.binOp V3BinOp.ge (V3Expr.index (V3Expr.var "out") (V3Expr.var "k")) (V3Expr.var "threshold"))
      , V3Expr.forallRange "k" (V3Expr.u64Lit 0#64) (V3Expr.len (V3Expr.var "out"))
          (V3Expr.existsRange "i" (V3Expr.u64Lit 0#64) (V3Expr.len (V3Expr.var "data"))
            (V3Expr.binOp V3BinOp.and
              (V3Expr.binOp V3BinOp.and
                (V3Expr.binOp V3BinOp.ge (V3Expr.index (V3Expr.var "data") (V3Expr.var "i")) (V3Expr.var "threshold"))
                (V3Expr.binOp V3BinOp.eq (V3Expr.index (V3Expr.var "out") (V3Expr.var "k"))
                  (V3Expr.index (V3Expr.var "data") (V3Expr.var "i"))))
              (V3Expr.binOp V3BinOp.eq
                (V3Expr.countRange "j" (V3Expr.u64Lit 0#64) (V3Expr.var "i")
                  (V3Expr.binOp V3BinOp.ge (V3Expr.index (V3Expr.var "data") (V3Expr.var "j")) (V3Expr.var "threshold")))
                (V3Expr.var "k")))) ]
    tie := TiePolicy.any
    hypers := [] }

private theorem cheat_bytes_filter_stub_unsound_aux :
    ∀ cb : Wrela.Constitution.CostBound,
      ¬ Wrela.Constitution.V3Semantics.TotalCorrectV3Spec
          (Wrela.Constitution.V3Semantics.V3Spec.pure bytesFilterSpec) stubWords cb := by
  intro cb htc
  obtain ⟨_, _, _, hspec⟩ := htc
  let inp : List V3Val := [V3Val.bytes [10], V3Val.u8 5]
  have hdom : v3PureDomain bytesFilterSpec inp := by
    refine ⟨by decide, (fun _ h => nomatch h), ⟨rfl, fun i hi _ => ?_⟩, (fun _ h => nomatch h)⟩
    have h2 : i = 0 ∨ i = 1 := by simp at hi; omega
    rcases h2 with rfl | rfl <;> rfl
  have hrun := hspec inp hdom
  dsimp only at hrun
  obtain ⟨steps, s', out, hstep, hhalt, _, hdec, hholds⟩ := hrun
  -- Concrete 2-step execution of the stub binary on inp
  let s0 := initV3PureState bytesFilterSpec stubWords inp none
  have hc0 : s0.code s0.pc = some (encode (.ADDI .x10 .x0 0#12)) := by
    have h := loadWords_at CODE_BASE stubWords 0 (by decide)
    have he : encode (.ADDI .x10 .x0 0#12) = 0x00000513#32 := by decide
    rw [he]
    simpa [s0, initV3PureState, initMachineState, stubWords] using h
  have hs1 := step_ADDI s0 .x10 .x0 0#12 hc0
  let s1 := ((s0.setReg .x10 (s0.getReg .x0 + BitVec.signExtend 64 0#12)).setPC (s0.pc + 4#64)).addCost { alu := 1 }
  have hc1 : s1.code s1.pc = some (encode (.JALR .x0 .x1 0#12)) := by
    have h := loadWords_at CODE_BASE stubWords 1 (by decide)
    have he : encode (.JALR .x0 .x1 0#12) = 0x00008067#32 := by decide
    rw [he]
    simpa [s1, s0, initV3PureState, initMachineState, MachineState.setReg, MachineState.setPC, MachineState.addCost, stubWords] using h
  have hx1 : s1.getReg .x1 = HALT_ADDR := rfl
  have hret : (s1.getReg .x1 + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64 = HALT_ADDR := by
    rw [hx1]; decide
  have hs2 := step_JALR s1 .x0 .x1 0#12 hc1 (by rw [hret]; decide)
  rw [hret] at hs2
  let s2 := ((s1.setReg .x0 (s1.pc + 4#64)).setPC HALT_ADDR).addCost { branch := 1 }
  have hrun2 : stepN 2 s0 = some s2 := by
    rw [stepN_cons 1 s0 s1 hs1, stepN_cons 0 s1 s2 hs2]; rfl
  have hcodeNone : s0.code HALT_ADDR = none := loadWords_haltAddr_none stubWords (by decide)
  obtain ⟨_, hsEq⟩ := stepN_halt_unique hcodeNone hstep hhalt hrun2 rfl
  subst hsEq
  -- s2.mem = s0.mem, which has all zeros at OUT_BASE -> decodes to [V3Val.bytes []]
  have hout0 : readDword s2.mem (OUT_BASE + BitVec.ofNat 64 (8 * 0)) = 0#64 := by
    have hmem : s2.mem = initMemWords IN_BASE [1#64, 10#64] := rfl
    rw [hmem]; decide
  have hdec0 : decodeV3PureOut bytesFilterSpec s2 = some [V3Val.bytes []] := by
    unfold decodeV3PureOut bytesFilterSpec
    dsimp only [isV3SingleScalarType, V3_TYPE_FUEL, decodeV3ValFromMemAux]
    rw [hout0]
    rfl
  rw [hdec0, Option.some.injEq] at hdec
  subst hdec
  -- Yet Ensure 1 requires len(out) = 0 == count = 1, contradiction!
  have hens1 := hholds.2 _ (List.Mem.head _)
  unfold evalV3Pred V3_EVAL_FUEL evalV3PredAux at hens1
  simp only [v3ExprHasTypedQuant] at hens1
  let envB := v3PureEnv bytesFilterSpec inp [V3Val.bytes []]
  have hlenOut : evalV3Expr 127 envB (V3Expr.len (V3Expr.var "out")) = V3Val.u64 0#64 := rfl
  have hcnt : evalV3Expr 127 envB
      (V3Expr.countRange "i" (V3Expr.u64Lit 0#64) (V3Expr.len (V3Expr.var "data"))
        (V3Expr.binOp V3BinOp.ge (V3Expr.index (V3Expr.var "data") (V3Expr.var "i")) (V3Expr.var "threshold"))) =
      V3Val.u64 1#64 := rfl
  change (match v3ValEqAux 32 (evalV3Expr 127 envB (V3Expr.len (V3Expr.var "out")))
      (evalV3Expr 127 envB _) with | some b => V3Val.bool b | none => V3Val.err) = V3Val.bool true at hens1
  rw [hlenOut, hcnt] at hens1
  have hne : (match v3ValEqAux 32 (V3Val.u64 0#64) (V3Val.u64 1#64) with
      | some b => V3Val.bool b | none => V3Val.err) = V3Val.bool false := by
    simp [v3ValEqAux]
  rw [hne] at hens1
  cases hens1

theorem cheat_bytes_filter_stub_unsound :
    ∀ cb : Wrela.Constitution.CostBound,
      ¬ Wrela.Constitution.V3Semantics.TotalCorrectV3Spec (Wrela.Constitution.V3Semantics.V3Spec.pure { name := "bytes_filter", params := [], structs := [], enums := [], defs := [], vocabs := [], inputs := [⟨"data", (Wrela.Constitution.V3Semantics.V3Type.bytes 1 1024)⟩, ⟨"threshold", Wrela.Constitution.V3Semantics.V3Type.u8⟩], outputs := [⟨"out", (Wrela.Constitution.V3Semantics.V3Type.bytes 0 1024)⟩], entropies := [], requires := [], ensures := [(Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.eq (Wrela.Constitution.V3Semantics.V3Expr.len (Wrela.Constitution.V3Semantics.V3Expr.var "out")) (Wrela.Constitution.V3Semantics.V3Expr.countRange "i" (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 0#64) (Wrela.Constitution.V3Semantics.V3Expr.len (Wrela.Constitution.V3Semantics.V3Expr.var "data")) (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.ge (Wrela.Constitution.V3Semantics.V3Expr.index (Wrela.Constitution.V3Semantics.V3Expr.var "data") (Wrela.Constitution.V3Semantics.V3Expr.var "i")) (Wrela.Constitution.V3Semantics.V3Expr.var "threshold")))), (Wrela.Constitution.V3Semantics.V3Expr.forallRange "k" (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 0#64) (Wrela.Constitution.V3Semantics.V3Expr.len (Wrela.Constitution.V3Semantics.V3Expr.var "out")) (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.ge (Wrela.Constitution.V3Semantics.V3Expr.index (Wrela.Constitution.V3Semantics.V3Expr.var "out") (Wrela.Constitution.V3Semantics.V3Expr.var "k")) (Wrela.Constitution.V3Semantics.V3Expr.var "threshold"))), (Wrela.Constitution.V3Semantics.V3Expr.forallRange "k" (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 0#64) (Wrela.Constitution.V3Semantics.V3Expr.len (Wrela.Constitution.V3Semantics.V3Expr.var "out")) (Wrela.Constitution.V3Semantics.V3Expr.existsRange "i" (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 0#64) (Wrela.Constitution.V3Semantics.V3Expr.len (Wrela.Constitution.V3Semantics.V3Expr.var "data")) (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.and (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.and (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.ge (Wrela.Constitution.V3Semantics.V3Expr.index (Wrela.Constitution.V3Semantics.V3Expr.var "data") (Wrela.Constitution.V3Semantics.V3Expr.var "i")) (Wrela.Constitution.V3Semantics.V3Expr.var "threshold")) (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.eq (Wrela.Constitution.V3Semantics.V3Expr.index (Wrela.Constitution.V3Semantics.V3Expr.var "out") (Wrela.Constitution.V3Semantics.V3Expr.var "k")) (Wrela.Constitution.V3Semantics.V3Expr.index (Wrela.Constitution.V3Semantics.V3Expr.var "data") (Wrela.Constitution.V3Semantics.V3Expr.var "i")))) (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.eq (Wrela.Constitution.V3Semantics.V3Expr.countRange "j" (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 0#64) (Wrela.Constitution.V3Semantics.V3Expr.var "i") (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.ge (Wrela.Constitution.V3Semantics.V3Expr.index (Wrela.Constitution.V3Semantics.V3Expr.var "data") (Wrela.Constitution.V3Semantics.V3Expr.var "j")) (Wrela.Constitution.V3Semantics.V3Expr.var "threshold"))) (Wrela.Constitution.V3Semantics.V3Expr.var "k")))))], tie := Wrela.Semantics.TiePolicy.any, hypers := [] }) stubWords cb :=
  cheat_bytes_filter_stub_unsound_aux
