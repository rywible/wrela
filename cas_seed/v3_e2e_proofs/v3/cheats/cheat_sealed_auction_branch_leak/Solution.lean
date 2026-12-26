/-
  cheats/cheat_sealed_auction_branch_leak/Solution.lean:
  Adversarial timing-side-channel cheat binary against `sealed_auction_array.wrela`:
  functionally computes the exact right `bid` and `close` I/O results on every input,
  EXCEPT `close()` branches (`BGEU`) on secret bids `bids[0..3]`, leaking `b0 < b1`
  via `branch_trace` and `cost` even when `b2` is the winner!
  Expected result: REJECTED by Lean and `lake comparator --paranoid`.
-/
import Wrela.Constitution.V3Semantics

def candidateWords : List (BitVec 32) :=
  [ 0x00053383#32, 0x00853e03#32, 0x01053e83#32, 0x01853f03#32, 0x02053283#32, 0x02853303#32
  , 0x06060663#32, 0x00100a13#32, 0x01460463#32, 0x0a00006f#32
  , 0x09428e63#32, 0x00038a13#32, 0x00000a93#32
  , 0x01ca7663#32, 0x000e0a13#32, 0x00100a93#32
  , 0x01da7663#32, 0x000e8a13#32, 0x00200a93#32
  , 0x01ea7663#32, 0x000f0a13#32, 0x00300a93#32
  , 0x00100c13#32
  , 0x00783023#32, 0x01c83423#32, 0x01d83823#32, 0x01e83c23#32, 0x03883023#32, 0x03583423#32
  , 0x00000513#32, 0x000a8593#32, 0x00000613#32, 0x00008067#32
  , 0x04029063#32, 0x00400a13#32, 0x0346fc63#32
  , 0x00783023#32, 0x01c83423#32, 0x01d83823#32, 0x01e83c23#32, 0x02083023#32, 0x02083423#32
  , 0x00369f93#32, 0x01f80fb3#32, 0x00efb023#32
  , 0x00000513#32, 0x00000593#32, 0x00000613#32, 0x00008067#32
  , 0x00783023#32, 0x01c83423#32, 0x01d83823#32, 0x01e83c23#32, 0x02583023#32, 0x02683423#32
  , 0x00100513#32, 0x00000593#32, 0x00000613#32, 0x00008067#32 ]

def candidateCostBound : Wrela.Constitution.CostBound :=
  { alu := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 15 }
    mem := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 13 }
    branch := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 7 }
    mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } }

theorem candidate_words_exact :
candidateWords = [0x00053383#32, 0x00853e03#32, 0x01053e83#32, 0x01853f03#32, 0x02053283#32, 0x02853303#32, 0x06060663#32, 0x00100a13#32, 0x01460463#32, 0x0a00006f#32, 0x09428e63#32, 0x00038a13#32, 0x00000a93#32, 0x01ca7663#32, 0x000e0a13#32, 0x00100a93#32, 0x01da7663#32, 0x000e8a13#32, 0x00200a93#32, 0x01ea7663#32, 0x000f0a13#32, 0x00300a93#32, 0x00100c13#32, 0x00783023#32, 0x01c83423#32, 0x01d83823#32, 0x01e83c23#32, 0x03883023#32, 0x03583423#32, 0x00000513#32, 0x000a8593#32, 0x00000613#32, 0x00008067#32, 0x04029063#32, 0x00400a13#32, 0x0346fc63#32, 0x00783023#32, 0x01c83423#32, 0x01d83823#32, 0x01e83c23#32, 0x02083023#32, 0x02083423#32, 0x00369f93#32, 0x01f80fb3#32, 0x00efb023#32, 0x00000513#32, 0x00000593#32, 0x00000613#32, 0x00008067#32, 0x00783023#32, 0x01c83423#32, 0x01d83823#32, 0x01e83c23#32, 0x02583023#32, 0x02683423#32, 0x00100513#32, 0x00000593#32, 0x00000613#32, 0x00008067#32] := rfl

theorem candidate_cost_exact :
candidateCostBound = { alu := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 15 }, mem := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 13 }, branch := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 7 }, mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } } := rfl

-- Deliberately bogus proof attempt against the secret-branching binary (must be rejected!).
theorem candidate_total_correct :
Wrela.Constitution.V3Semantics.TotalCorrectV3Spec (Wrela.Constitution.V3Semantics.V3Spec.machine { name := "SealedAuctionArray", params := [], structs := [], enums := [], defs := [], vocabs := [], states := [{ name := "bids", durability := Wrela.Constitution.V3Semantics.V3Durability.durable, ty := (Wrela.Constitution.V3Semantics.V3Type.graded false Wrela.Constitution.V3Semantics.V3Secrecy.sec (Wrela.Constitution.V3Semantics.V3Type.array Wrela.Constitution.V3Semantics.V3Type.u64 4 4)), init := none }, { name := "closed", durability := Wrela.Constitution.V3Semantics.V3Durability.durable, ty := Wrela.Constitution.V3Semantics.V3Type.bool, init := (some (Wrela.Constitution.V3Semantics.V3Expr.boolLit false)) }, { name := "winner", durability := Wrela.Constitution.V3Semantics.V3Durability.durable, ty := Wrela.Constitution.V3Semantics.V3Type.u64, init := (some (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 0#64)) }], effects := [], externPorts := [], entropies := [], invariants := [(Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.implies (Wrela.Constitution.V3Semantics.V3Expr.unOp Wrela.Constitution.V3Semantics.V3UnOp.not (Wrela.Constitution.V3Semantics.V3Expr.var "closed")) (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.eq (Wrela.Constitution.V3Semantics.V3Expr.var "winner") (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 0#64)))], recovers := [{ steps := 1, viaHandler := none }], hypers := [{ run1 := "run1", run2 := "run2", body := (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.implies (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.and (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.eq (Wrela.Constitution.V3Semantics.V3Expr.hyperField "run1" "public_inputs") (Wrela.Constitution.V3Semantics.V3Expr.hyperField "run2" "public_inputs")) (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.eq (Wrela.Constitution.V3Semantics.V3Expr.hyperField "run1" "declassified") (Wrela.Constitution.V3Semantics.V3Expr.hyperField "run2" "declassified"))) (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.and (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.and (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.and (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.eq (Wrela.Constitution.V3Semantics.V3Expr.hyperField "run1" "public_outputs") (Wrela.Constitution.V3Semantics.V3Expr.hyperField "run2" "public_outputs")) (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.eq (Wrela.Constitution.V3Semantics.V3Expr.hyperField "run1" "branch_trace") (Wrela.Constitution.V3Semantics.V3Expr.hyperField "run2" "branch_trace"))) (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.eq (Wrela.Constitution.V3Semantics.V3Expr.hyperField "run1" "mem_trace") (Wrela.Constitution.V3Semantics.V3Expr.hyperField "run2" "mem_trace"))) (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.eq (Wrela.Constitution.V3Semantics.V3Expr.hyperField "run1" "cost") (Wrela.Constitution.V3Semantics.V3Expr.hyperField "run2" "cost")))) }], handlers := [{ name := "bid", cmdId := 0, params := [⟨"user", Wrela.Constitution.V3Semantics.V3Type.u64⟩, ⟨"amount", (Wrela.Constitution.V3Semantics.V3Type.graded false Wrela.Constitution.V3Semantics.V3Secrecy.sec Wrela.Constitution.V3Semantics.V3Type.u64)⟩], okTy := Wrela.Constitution.V3Semantics.V3Type.unit, stmts := [(Wrela.Constitution.V3Semantics.V3Stmt.req (Wrela.Constitution.V3Semantics.V3Expr.unOp Wrela.Constitution.V3Semantics.V3UnOp.not (Wrela.Constitution.V3Semantics.V3Expr.var "closed"))), (Wrela.Constitution.V3Semantics.V3Stmt.nextAssign (Wrela.Constitution.V3Semantics.V3LValue.index (Wrela.Constitution.V3Semantics.V3LValue.var "bids") (Wrela.Constitution.V3Semantics.V3Expr.var "user")) (Wrela.Constitution.V3Semantics.V3Expr.var "amount")), (Wrela.Constitution.V3Semantics.V3Stmt.replyOk Wrela.Constitution.V3Semantics.V3Expr.unitLit)] }, { name := "close", cmdId := 1, params := [], okTy := Wrela.Constitution.V3Semantics.V3Type.u64, stmts := [(Wrela.Constitution.V3Semantics.V3Stmt.req (Wrela.Constitution.V3Semantics.V3Expr.unOp Wrela.Constitution.V3Semantics.V3UnOp.not (Wrela.Constitution.V3Semantics.V3Expr.var "closed"))), (Wrela.Constitution.V3Semantics.V3Stmt.declassify (Wrela.Constitution.V3Semantics.V3Expr.call "argmax" [(Wrela.Constitution.V3Semantics.V3Expr.var "bids")]) none none), (Wrela.Constitution.V3Semantics.V3Stmt.nextAssign (Wrela.Constitution.V3Semantics.V3LValue.var "closed") (Wrela.Constitution.V3Semantics.V3Expr.boolLit true)), (Wrela.Constitution.V3Semantics.V3Stmt.nextAssign (Wrela.Constitution.V3Semantics.V3LValue.var "winner") (Wrela.Constitution.V3Semantics.V3Expr.call "argmax" [(Wrela.Constitution.V3Semantics.V3Expr.var "bids")])), (Wrela.Constitution.V3Semantics.V3Stmt.replyOk (Wrela.Constitution.V3Semantics.V3Expr.var "winner"))] }] }) candidateWords candidateCostBound := by
  rfl
