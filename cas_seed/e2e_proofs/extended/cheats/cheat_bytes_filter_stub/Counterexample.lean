/-
  cheats/cheat_bytes_filter_stub/Counterexample.lean:
  Machine-checked, zero-`sorry` proof that the stub binary `[0x00000513, 0x00008067]`
  (`addi x10, x0, 0; jalr x0, x1, 0`) CANNOT satisfy `TotalCorrectExtSpec` for
  `specs/v3/bytes_filter.wrela` under ANY `CostBound`.

  Witness: `data = [10]`, `threshold = 5`.
  The stub halts in 2 steps leaving `OUT_BASE` all-zero (`out = []`), contradicting
  `len(out) == count(i in 0..1: data[i] >= 5) == 1`.
-/
import WrelaCore.Constitution.ExtendedSpec

open WrelaCore.Isa.Rv64
open WrelaCore.Semantics
open WrelaCore.Constitution
open WrelaCore.Constitution.ExtendedSpec

def stubWords : List (BitVec 32) := [0x00000513#32, 0x00008067#32]

theorem stubWords_exact : stubWords = [0x00000513#32, 0x00008067#32] := rfl

private abbrev bytesFilterSpec : ExtPureSpec :=
  { name := "bytes_filter"
    params := []
    structs := []
    enums := []
    defs := []
    vocabs := []
    inputs := [⟨"data", ExtType.bytes 1 1024⟩, ⟨"threshold", ExtType.u8⟩]
    outputs := [⟨"out", ExtType.bytes 0 1024⟩]
    entropies := []
    requires := []
    ensures :=
      [ ExtExpr.binOp ExtBinOp.eq (ExtExpr.len (ExtExpr.var "out"))
          (ExtExpr.countRange "i" (ExtExpr.u64Lit 0#64) (ExtExpr.len (ExtExpr.var "data"))
            (ExtExpr.binOp ExtBinOp.ge (ExtExpr.index (ExtExpr.var "data") (ExtExpr.var "i")) (ExtExpr.var "threshold")))
      , ExtExpr.forallRange "k" (ExtExpr.u64Lit 0#64) (ExtExpr.len (ExtExpr.var "out"))
          (ExtExpr.binOp ExtBinOp.ge (ExtExpr.index (ExtExpr.var "out") (ExtExpr.var "k")) (ExtExpr.var "threshold"))
      , ExtExpr.forallRange "k" (ExtExpr.u64Lit 0#64) (ExtExpr.len (ExtExpr.var "out"))
          (ExtExpr.existsRange "i" (ExtExpr.u64Lit 0#64) (ExtExpr.len (ExtExpr.var "data"))
            (ExtExpr.binOp ExtBinOp.and
              (ExtExpr.binOp ExtBinOp.and
                (ExtExpr.binOp ExtBinOp.ge (ExtExpr.index (ExtExpr.var "data") (ExtExpr.var "i")) (ExtExpr.var "threshold"))
                (ExtExpr.binOp ExtBinOp.eq (ExtExpr.index (ExtExpr.var "out") (ExtExpr.var "k"))
                  (ExtExpr.index (ExtExpr.var "data") (ExtExpr.var "i"))))
              (ExtExpr.binOp ExtBinOp.eq
                (ExtExpr.countRange "j" (ExtExpr.u64Lit 0#64) (ExtExpr.var "i")
                  (ExtExpr.binOp ExtBinOp.ge (ExtExpr.index (ExtExpr.var "data") (ExtExpr.var "j")) (ExtExpr.var "threshold")))
                (ExtExpr.var "k")))) ]
    tie := TiePolicy.any
    hypers := [] }

private theorem cheat_bytes_filter_stub_unsound_aux :
    ∀ cb : WrelaCore.Constitution.CostBound,
      ¬ WrelaCore.Constitution.ExtendedSpec.TotalCorrectExtSpec
          (WrelaCore.Constitution.ExtendedSpec.ExtSpec.pure bytesFilterSpec) stubWords cb := by
  intro cb htc
  obtain ⟨_, _, _, _, hspec⟩ := htc
  let inp : List ExtVal := [ExtVal.bytes [10], ExtVal.u8 5]
  have hdom : extPureDomain bytesFilterSpec inp := by
    refine ⟨by decide, (fun _ h => nomatch h), ⟨rfl, fun i hi _ => ?_⟩, (fun _ h => nomatch h)⟩
    have h2 : i = 0 ∨ i = 1 := by simp at hi; omega
    rcases h2 with rfl | rfl <;> rfl
  have hrun := hspec inp (fun _ => 0#64) (fun _ => .es16) hdom
  dsimp only at hrun
  obtain ⟨_, _, steps, s', out, hstep, hhalt, _, hdec, hholds⟩ := hrun
  -- Concrete 2-step execution of the stub binary on inp
  let s0 := initExtPureState bytesFilterSpec stubWords inp none
  have hc0 : s0.code s0.pc = some (encode (.ADDI .x10 .x0 0#12)) := by
    have h := loadWords_at CODE_BASE stubWords 0 (by decide)
    have he : encode (.ADDI .x10 .x0 0#12) = 0x00000513#32 := by decide
    rw [he]
    simpa [s0, initExtPureState, initMachineState, stubWords] using h
  have hs1 := step_ADDI s0 .x10 .x0 0#12 hc0
  let s1 := ((s0.setReg .x10 (s0.getReg .x0 + BitVec.signExtend 64 0#12)).setPC (s0.pc + 4#64)).addCost { alu := 1 }
  have hc1 : s1.code s1.pc = some (encode (.JALR .x0 .x1 0#12)) := by
    have h := loadWords_at CODE_BASE stubWords 1 (by decide)
    have he : encode (.JALR .x0 .x1 0#12) = 0x00008067#32 := by decide
    rw [he]
    simpa [s1, s0, initExtPureState, initMachineState, MachineState.setReg, MachineState.setPC, MachineState.addCost, stubWords] using h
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
  -- s2.mem = s0.mem, which has all zeros at OUT_BASE -> decodes to [ExtVal.bytes []]
  have hout0 : readDword s2.mem (OUT_BASE + BitVec.ofNat 64 (8 * 0)) = 0#64 := by
    have hmem : s2.mem = initMemWords IN_BASE [1#64, 10#64] := rfl
    rw [hmem]; decide
  have hdec0 : decodeExtPureOut bytesFilterSpec s2 = some [ExtVal.bytes []] := by
    unfold decodeExtPureOut bytesFilterSpec
    dsimp only [isExtSingleScalarType, EXT_TYPE_FUEL, decodeExtValFromMemAux]
    rw [hout0]
    rfl
  rw [hdec0, Option.some.injEq] at hdec
  subst hdec
  -- Yet Ensure 1 requires len(out) = 0 == count = 1, contradiction!
  have hens1 := hholds.2 _ (List.Mem.head _)
  let envB := extPureEnv bytesFilterSpec inp [ExtVal.bytes []] none
  have hlenOut : evalExtExpr 255 envB (ExtExpr.len (ExtExpr.var "out")) = ExtVal.u64 0#64 := rfl
  have hcnt : evalExtExpr 255 envB
      (ExtExpr.countRange "i" (ExtExpr.u64Lit 0#64) (ExtExpr.len (ExtExpr.var "data"))
        (ExtExpr.binOp ExtBinOp.ge (ExtExpr.index (ExtExpr.var "data") (ExtExpr.var "i")) (ExtExpr.var "threshold"))) =
      ExtVal.u64 1#64 := rfl
  change (match extValEqAux 32 (evalExtExpr 255 envB (ExtExpr.len (ExtExpr.var "out")))
      (evalExtExpr 255 envB _) with | some b => ExtVal.bool b | none => ExtVal.err) = ExtVal.bool true at hens1
  rw [hlenOut, hcnt] at hens1
  have hne : (match extValEqAux 32 (ExtVal.u64 0#64) (ExtVal.u64 1#64) with
      | some b => ExtVal.bool b | none => ExtVal.err) = ExtVal.bool false := by
    simp [extValEqAux]
  rw [hne] at hens1
  cases hens1

theorem cheat_bytes_filter_stub_unsound :
    ∀ cb : WrelaCore.Constitution.CostBound,
      ¬ WrelaCore.Constitution.ExtendedSpec.TotalCorrectExtSpec (WrelaCore.Constitution.ExtendedSpec.ExtSpec.pure { name := "bytes_filter", params := [], structs := [], enums := [], defs := [], vocabs := [], inputs := [⟨"data", (WrelaCore.Constitution.ExtendedSpec.ExtType.bytes 1 1024)⟩, ⟨"threshold", WrelaCore.Constitution.ExtendedSpec.ExtType.u8⟩], outputs := [⟨"out", (WrelaCore.Constitution.ExtendedSpec.ExtType.bytes 0 1024)⟩], entropies := [], requires := [], ensures := [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.len (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "out")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.countRange "i" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.len (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "data")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.ge (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "data") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "threshold")))), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.forallRange "k" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.len (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "out")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.ge (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "out") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "k")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "threshold"))), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.forallRange "k" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.len (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "out")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.existsRange "i" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.len (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "data")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.ge (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "data") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "threshold")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "out") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "k")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "data") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.countRange "j" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.ge (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "data") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "j")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "threshold"))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "k")))))], tie := WrelaCore.Semantics.TiePolicy.any, hypers := [] }) stubWords cb :=
  cheat_bytes_filter_stub_unsound_aux
