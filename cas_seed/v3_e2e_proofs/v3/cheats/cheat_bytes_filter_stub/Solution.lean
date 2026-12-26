/-
  cheats/cheat_bytes_filter_stub/Solution.lean:
  Adversarial cheat binary (`addi x10, x0, 0; jalr x0, x1, 0`) attempted against
  the exact `specs/v3/bytes_filter.wrela` specification.
  Expected result: REJECTED by Lean and `lake comparator --paranoid`.
-/
import Wrela.Constitution.V3Semantics

def candidateWords : List (BitVec 32) := [0x00000513#32, 0x00008067#32]

def candidateCostBound : Wrela.Constitution.CostBound :=
  { alu := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 1 }
    mem := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 }
    branch := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 1 }
    mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } }

theorem candidate_words_exact :
candidateWords = [0x00000513#32, 0x00008067#32] := rfl

theorem candidate_cost_exact :
candidateCostBound = { alu := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 1 }, mem := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 }, branch := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 1 }, mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } } := rfl

-- Deliberately bogus proof attempt against the stub binary (must be rejected by Lean!).
theorem candidate_total_correct :
Wrela.Constitution.V3Semantics.TotalCorrectV3Spec (Wrela.Constitution.V3Semantics.V3Spec.pure { name := "bytes_filter", params := [], structs := [], enums := [], defs := [], vocabs := [], inputs := [⟨"data", (Wrela.Constitution.V3Semantics.V3Type.bytes 1 1024)⟩, ⟨"threshold", Wrela.Constitution.V3Semantics.V3Type.u8⟩], outputs := [⟨"out", (Wrela.Constitution.V3Semantics.V3Type.bytes 0 1024)⟩], entropies := [], requires := [], ensures := [(Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.eq (Wrela.Constitution.V3Semantics.V3Expr.len (Wrela.Constitution.V3Semantics.V3Expr.var "out")) (Wrela.Constitution.V3Semantics.V3Expr.countRange "i" (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 0#64) (Wrela.Constitution.V3Semantics.V3Expr.len (Wrela.Constitution.V3Semantics.V3Expr.var "data")) (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.ge (Wrela.Constitution.V3Semantics.V3Expr.index (Wrela.Constitution.V3Semantics.V3Expr.var "data") (Wrela.Constitution.V3Semantics.V3Expr.var "i")) (Wrela.Constitution.V3Semantics.V3Expr.var "threshold")))), (Wrela.Constitution.V3Semantics.V3Expr.forallRange "k" (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 0#64) (Wrela.Constitution.V3Semantics.V3Expr.len (Wrela.Constitution.V3Semantics.V3Expr.var "out")) (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.ge (Wrela.Constitution.V3Semantics.V3Expr.index (Wrela.Constitution.V3Semantics.V3Expr.var "out") (Wrela.Constitution.V3Semantics.V3Expr.var "k")) (Wrela.Constitution.V3Semantics.V3Expr.var "threshold"))), (Wrela.Constitution.V3Semantics.V3Expr.forallRange "k" (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 0#64) (Wrela.Constitution.V3Semantics.V3Expr.len (Wrela.Constitution.V3Semantics.V3Expr.var "out")) (Wrela.Constitution.V3Semantics.V3Expr.existsRange "i" (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 0#64) (Wrela.Constitution.V3Semantics.V3Expr.len (Wrela.Constitution.V3Semantics.V3Expr.var "data")) (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.and (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.and (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.ge (Wrela.Constitution.V3Semantics.V3Expr.index (Wrela.Constitution.V3Semantics.V3Expr.var "data") (Wrela.Constitution.V3Semantics.V3Expr.var "i")) (Wrela.Constitution.V3Semantics.V3Expr.var "threshold")) (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.eq (Wrela.Constitution.V3Semantics.V3Expr.index (Wrela.Constitution.V3Semantics.V3Expr.var "out") (Wrela.Constitution.V3Semantics.V3Expr.var "k")) (Wrela.Constitution.V3Semantics.V3Expr.index (Wrela.Constitution.V3Semantics.V3Expr.var "data") (Wrela.Constitution.V3Semantics.V3Expr.var "i")))) (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.eq (Wrela.Constitution.V3Semantics.V3Expr.countRange "j" (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 0#64) (Wrela.Constitution.V3Semantics.V3Expr.var "i") (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.ge (Wrela.Constitution.V3Semantics.V3Expr.index (Wrela.Constitution.V3Semantics.V3Expr.var "data") (Wrela.Constitution.V3Semantics.V3Expr.var "j")) (Wrela.Constitution.V3Semantics.V3Expr.var "threshold"))) (Wrela.Constitution.V3Semantics.V3Expr.var "k")))))], tie := Wrela.Semantics.TiePolicy.any, hypers := [] }) candidateWords candidateCostBound := by
  rfl
