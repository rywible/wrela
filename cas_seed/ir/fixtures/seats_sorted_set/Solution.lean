/-
  IR-backed 6-kernel RV64IM proof for `cas_seed/ir/fixtures/seats/spec.wrela`
  using Representation #2 (`seats_sorted_set`: `WrelaIRToRv64.seatsSortedSetInterchangeIR`,
  which executes `WrelaIRSpecLib.seatsSortedSetIR` over a 65-word strictly sorted array!).
  Admitted against the EXACT IDENTICAL canonical `seats` `BehaviorId` as
  `cas_seed/ir/fixtures/seats_bitset/Solution.lean`!

  Zero `sorry`, zero custom axioms, zero `native_decide`/`bv_decide`, zero floats.
-/
import WrelaCore.Core.Canonical
import WrelaIR
import WrelaIRSpecLib
import WrelaIRToRv64

open WrelaCore.Isa.Rv64
open WrelaCore.Semantics
open WrelaCore.Constitution
open WrelaCore.Core.RelationalContract
open WrelaCore.Core.Canonical
open WrelaIR
open WrelaIRSpecLib
open WrelaIRToRv64

def canonicalBehavior : WrelaCore.Core.Canonical.CanonBehavior :=
  WrelaCore.Core.Canonical.CanonBehavior.transition { name := "seats", states := [{ durability := WrelaCore.Core.Canonical.CanonDurability.durable, name := "taken", ty := WrelaCore.Core.Canonical.CanonType.u64, initExpr := (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) }], handlers := [{ name := "reserve", params := [], okTy := WrelaCore.Core.Canonical.CanonType.u64, errTy := WrelaCore.Core.Canonical.CanonType.u64, dom := (WrelaCore.Core.Canonical.CanonExpr.boolLit true), accept := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.ne (WrelaCore.Core.Canonical.CanonExpr.var "taken") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 18446744073709551615)), changes := ["taken"], emits := [], ensure := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.lt (WrelaCore.Core.Canonical.CanonExpr.var "result") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 64)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.bitAnd (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.shr (WrelaCore.Core.Canonical.CanonExpr.old "taken") (WrelaCore.Core.Canonical.CanonExpr.var "result")) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.quant WrelaCore.Core.Canonical.CanonQuantKind.forallQ "j" (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) (WrelaCore.Core.Canonical.CanonExpr.var "result") (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.bitAnd (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.shr (WrelaCore.Core.Canonical.CanonExpr.old "taken") (WrelaCore.Core.Canonical.CanonExpr.var "j")) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "taken") (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.bitOr (WrelaCore.Core.Canonical.CanonExpr.old "taken") (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.shl (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1) (WrelaCore.Core.Canonical.CanonExpr.var "result"))))))) }, { name := "release", params := [{ name := "seat", ty := WrelaCore.Core.Canonical.CanonType.u64 }], okTy := WrelaCore.Core.Canonical.CanonType.u64, errTy := WrelaCore.Core.Canonical.CanonType.u64, dom := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.lt (WrelaCore.Core.Canonical.CanonExpr.var "seat") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 64)), accept := (WrelaCore.Core.Canonical.CanonExpr.boolLit true), changes := ["taken"], emits := [], ensure := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "result") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "taken") (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.bitAnd (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.shr (WrelaCore.Core.Canonical.CanonExpr.old "taken") (WrelaCore.Core.Canonical.CanonExpr.var "seat")) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.bitXor (WrelaCore.Core.Canonical.CanonExpr.old "taken") (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.shl (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1) (WrelaCore.Core.Canonical.CanonExpr.var "seat"))) (WrelaCore.Core.Canonical.CanonExpr.old "taken")))) }], invariants := [(WrelaCore.Core.Canonical.CanonExpr.boolLit true)], conserves := [], releases := [] }

def canonicalDeploy : WrelaCore.Core.Canonical.CanonDeploy :=
  { checkerVersion := 1, target := "rv64im", stepBudget := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 65536 }, maxEffects := 0, maxMemBytes := 4096, memoryMode := WrelaCore.Core.Canonical.CanonMemoryMode.privateMem, extraConstraints := [] }

def candidateWords : List (BitVec 32) :=
  [0x00050193#32, 0x00080213#32, 0x40006837#32, 0x00000893#32, 0x00058293#32, 0x00060313#32, 0x00068393#32, 0x00070413#32, 0x00078493#32, 0x400086b7#32, 0x00000913#32, 0x00000993#32, 0x00000a13#32, 0x00000a93#32, 0x00000b13#32, 0x00000b93#32, 0x00000c13#32, 0x00000c93#32, 0x00000d13#32, 0x00000d93#32, 0x00000793#32, 0x00000913#32, 0x00100993#32, 0x04000a13#32, 0x00391e13#32, 0x01c18e33#32, 0x000e3a83#32, 0x00000b13#32, 0x00000b93#32, 0x014b3c33#32, 0x020c0a63#32, 0x016adcb3#32, 0x013cfcb3#32, 0x000c8e63#32, 0x013b8d33#32, 0x003d1e13#32, 0x01c68e33#32, 0x016e3023#32, 0x013b8bb3#32, 0x0040006f#32, 0x013b0b33#32, 0x014b3c33#32, 0xfd1ff06f#32, 0x00391e13#32, 0x01c68e33#32, 0x017e3023#32, 0x04100293#32, 0x00000913#32, 0x00000993#32, 0x00000a13#32, 0x00000a93#32, 0x00000b13#32, 0x00000b93#32, 0x00000c13#32, 0x00000c93#32, 0x00000d13#32, 0x00000913#32, 0x00100993#32, 0x04000a93#32, 0x00391e13#32, 0x01c68e33#32, 0x000e3a03#32, 0x41230e33#32, 0x001e3793#32, 0x1c078e63#32, 0x415a0e33#32, 0x001e3793#32, 0x0a078263#32, 0x00000b13#32, 0x04100d93#32, 0x01bb3bb3#32, 0x020b8463#32, 0x003b1e13#32, 0x01c68e33#32, 0x000e3c83#32, 0x003b1e13#32, 0x01c20e33#32, 0x019e3023#32, 0x013b0b33#32, 0x01bb3bb3#32, 0xfddff06f#32, 0x00098793#32, 0x00000913#32, 0x00100993#32, 0x00391e13#32, 0x01c20e33#32, 0x000e3a03#32, 0x00000a93#32, 0x00000b13#32, 0x014b3bb3#32, 0x020b8463#32, 0x013b0c33#32, 0x003c1e13#32, 0x01c20e33#32, 0x000e3c83#32, 0x01999d33#32, 0x01aaeab3#32, 0x013b0b33#32, 0x014b3bb3#32, 0xfddff06f#32, 0x00391e13#32, 0x01c20e33#32, 0x015e3023#32, 0x00100513#32, 0x00078593#32, 0x00088613#32, 0x00008067#32, 0x12c0006f#32, 0x00000b13#32, 0x014b3bb3#32, 0x020b8063#32, 0x013b0c33#32, 0x003c1e13#32, 0x01c68e33#32, 0x000e3c83#32, 0x416c8e33#32, 0x001e3b93#32, 0x0040006f#32, 0x040b8063#32, 0x013b0c33#32, 0x003c1e13#32, 0x01c20e33#32, 0x016e3023#32, 0x013b0b33#32, 0x014b3bb3#32, 0x020b8063#32, 0x013b0c33#32, 0x003c1e13#32, 0x01c68e33#32, 0x000e3c83#32, 0x416c8e33#32, 0x001e3b93#32, 0x0040006f#32, 0xfc5ff06f#32, 0x013b0c33#32, 0x003c1e13#32, 0x01c20e33#32, 0x016e3023#32, 0x000b0d13#32, 0x014d3bb3#32, 0x020b8863#32, 0x013d0c33#32, 0x003c1e13#32, 0x01c68e33#32, 0x000e3c83#32, 0x013c0db3#32, 0x003d9e13#32, 0x01c20e33#32, 0x019e3023#32, 0x013d0d33#32, 0x014d3bb3#32, 0xfd5ff06f#32, 0x013a0db3#32, 0x00391e13#32, 0x01c20e33#32, 0x01be3023#32, 0x000b0793#32, 0x00000913#32, 0x00100993#32, 0x00391e13#32, 0x01c20e33#32, 0x000e3a03#32, 0x00000a93#32, 0x00000b13#32, 0x014b3bb3#32, 0x020b8463#32, 0x013b0c33#32, 0x003c1e13#32, 0x01c20e33#32, 0x000e3c83#32, 0x01999d33#32, 0x01aaeab3#32, 0x013b0b33#32, 0x014b3bb3#32, 0xfddff06f#32, 0x00391e13#32, 0x01c20e33#32, 0x015e3023#32, 0x00000513#32, 0x00078593#32, 0x00088613#32, 0x00008067#32, 0x0c80006f#32, 0x00000b13#32, 0x00000d13#32, 0x014b3bb3#32, 0x040b8263#32, 0x013b0c33#32, 0x003c1e13#32, 0x01c68e33#32, 0x000e3c83#32, 0x407c8e33#32, 0x01c03db3#32, 0x000d8e63#32, 0x013d0c33#32, 0x003c1e13#32, 0x01c20e33#32, 0x019e3023#32, 0x013d0d33#32, 0x0040006f#32, 0x013b0b33#32, 0x014b3bb3#32, 0xfc1ff06f#32, 0x00391e13#32, 0x01c20e33#32, 0x01ae3023#32, 0x00090793#32, 0x00000913#32, 0x00100993#32, 0x00391e13#32, 0x01c20e33#32, 0x000e3a03#32, 0x00000a93#32, 0x00000b13#32, 0x014b3bb3#32, 0x020b8463#32, 0x013b0c33#32, 0x003c1e13#32, 0x01c20e33#32, 0x000e3c83#32, 0x01999d33#32, 0x01aaeab3#32, 0x013b0b33#32, 0x014b3bb3#32, 0xfddff06f#32, 0x00391e13#32, 0x01c20e33#32, 0x015e3023#32, 0x00000513#32, 0x00078593#32, 0x00088613#32, 0x00008067#32, 0x00100513#32, 0x00000593#32, 0x00088613#32, 0x00008067#32]

noncomputable def candidateCostBound : WrelaCore.Constitution.CostBound :=
  WrelaIRToRv64.irRv64CanonCostBound WrelaIRToRv64.seatsSortedSetInterchangeIR

theorem candidate_words_exact :
  candidateWords = [0x00050193#32, 0x00080213#32, 0x40006837#32, 0x00000893#32, 0x00058293#32, 0x00060313#32, 0x00068393#32, 0x00070413#32, 0x00078493#32, 0x400086b7#32, 0x00000913#32, 0x00000993#32, 0x00000a13#32, 0x00000a93#32, 0x00000b13#32, 0x00000b93#32, 0x00000c13#32, 0x00000c93#32, 0x00000d13#32, 0x00000d93#32, 0x00000793#32, 0x00000913#32, 0x00100993#32, 0x04000a13#32, 0x00391e13#32, 0x01c18e33#32, 0x000e3a83#32, 0x00000b13#32, 0x00000b93#32, 0x014b3c33#32, 0x020c0a63#32, 0x016adcb3#32, 0x013cfcb3#32, 0x000c8e63#32, 0x013b8d33#32, 0x003d1e13#32, 0x01c68e33#32, 0x016e3023#32, 0x013b8bb3#32, 0x0040006f#32, 0x013b0b33#32, 0x014b3c33#32, 0xfd1ff06f#32, 0x00391e13#32, 0x01c68e33#32, 0x017e3023#32, 0x04100293#32, 0x00000913#32, 0x00000993#32, 0x00000a13#32, 0x00000a93#32, 0x00000b13#32, 0x00000b93#32, 0x00000c13#32, 0x00000c93#32, 0x00000d13#32, 0x00000913#32, 0x00100993#32, 0x04000a93#32, 0x00391e13#32, 0x01c68e33#32, 0x000e3a03#32, 0x41230e33#32, 0x001e3793#32, 0x1c078e63#32, 0x415a0e33#32, 0x001e3793#32, 0x0a078263#32, 0x00000b13#32, 0x04100d93#32, 0x01bb3bb3#32, 0x020b8463#32, 0x003b1e13#32, 0x01c68e33#32, 0x000e3c83#32, 0x003b1e13#32, 0x01c20e33#32, 0x019e3023#32, 0x013b0b33#32, 0x01bb3bb3#32, 0xfddff06f#32, 0x00098793#32, 0x00000913#32, 0x00100993#32, 0x00391e13#32, 0x01c20e33#32, 0x000e3a03#32, 0x00000a93#32, 0x00000b13#32, 0x014b3bb3#32, 0x020b8463#32, 0x013b0c33#32, 0x003c1e13#32, 0x01c20e33#32, 0x000e3c83#32, 0x01999d33#32, 0x01aaeab3#32, 0x013b0b33#32, 0x014b3bb3#32, 0xfddff06f#32, 0x00391e13#32, 0x01c20e33#32, 0x015e3023#32, 0x00100513#32, 0x00078593#32, 0x00088613#32, 0x00008067#32, 0x12c0006f#32, 0x00000b13#32, 0x014b3bb3#32, 0x020b8063#32, 0x013b0c33#32, 0x003c1e13#32, 0x01c68e33#32, 0x000e3c83#32, 0x416c8e33#32, 0x001e3b93#32, 0x0040006f#32, 0x040b8063#32, 0x013b0c33#32, 0x003c1e13#32, 0x01c20e33#32, 0x016e3023#32, 0x013b0b33#32, 0x014b3bb3#32, 0x020b8063#32, 0x013b0c33#32, 0x003c1e13#32, 0x01c68e33#32, 0x000e3c83#32, 0x416c8e33#32, 0x001e3b93#32, 0x0040006f#32, 0xfc5ff06f#32, 0x013b0c33#32, 0x003c1e13#32, 0x01c20e33#32, 0x016e3023#32, 0x000b0d13#32, 0x014d3bb3#32, 0x020b8863#32, 0x013d0c33#32, 0x003c1e13#32, 0x01c68e33#32, 0x000e3c83#32, 0x013c0db3#32, 0x003d9e13#32, 0x01c20e33#32, 0x019e3023#32, 0x013d0d33#32, 0x014d3bb3#32, 0xfd5ff06f#32, 0x013a0db3#32, 0x00391e13#32, 0x01c20e33#32, 0x01be3023#32, 0x000b0793#32, 0x00000913#32, 0x00100993#32, 0x00391e13#32, 0x01c20e33#32, 0x000e3a03#32, 0x00000a93#32, 0x00000b13#32, 0x014b3bb3#32, 0x020b8463#32, 0x013b0c33#32, 0x003c1e13#32, 0x01c20e33#32, 0x000e3c83#32, 0x01999d33#32, 0x01aaeab3#32, 0x013b0b33#32, 0x014b3bb3#32, 0xfddff06f#32, 0x00391e13#32, 0x01c20e33#32, 0x015e3023#32, 0x00000513#32, 0x00078593#32, 0x00088613#32, 0x00008067#32, 0x0c80006f#32, 0x00000b13#32, 0x00000d13#32, 0x014b3bb3#32, 0x040b8263#32, 0x013b0c33#32, 0x003c1e13#32, 0x01c68e33#32, 0x000e3c83#32, 0x407c8e33#32, 0x01c03db3#32, 0x000d8e63#32, 0x013d0c33#32, 0x003c1e13#32, 0x01c20e33#32, 0x019e3023#32, 0x013d0d33#32, 0x0040006f#32, 0x013b0b33#32, 0x014b3bb3#32, 0xfc1ff06f#32, 0x00391e13#32, 0x01c20e33#32, 0x01ae3023#32, 0x00090793#32, 0x00000913#32, 0x00100993#32, 0x00391e13#32, 0x01c20e33#32, 0x000e3a03#32, 0x00000a93#32, 0x00000b13#32, 0x014b3bb3#32, 0x020b8463#32, 0x013b0c33#32, 0x003c1e13#32, 0x01c20e33#32, 0x000e3c83#32, 0x01999d33#32, 0x01aaeab3#32, 0x013b0b33#32, 0x014b3bb3#32, 0xfddff06f#32, 0x00391e13#32, 0x01c20e33#32, 0x015e3023#32, 0x00000513#32, 0x00078593#32, 0x00088613#32, 0x00008067#32, 0x00100513#32, 0x00000593#32, 0x00088613#32, 0x00008067#32] :=
  rfl

theorem candidate_cost_exact :
  candidateCostBound = { alu := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 2193 }, mem := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 392 }, branch := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 780 }, mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } } :=
  rfl

section IRSeatsSortedSetProof

private noncomputable def dropSeq : Nat → IRStmt → IRStmt
  | 0, s => s
  | n + 1, .seq _ t => dropSeq n t
  | _ + 1, s => s

private noncomputable def ifThenBranch : IRStmt → IRStmt
  | .ifThenElse _ t _ => t
  | s => s

private noncomputable def ifElseBranch : IRStmt → IRStmt
  | .ifThenElse _ _ e => e
  | s => s

private noncomputable def remBodyDef : IRStmt :=
  remapInToScratchAndReturn (encodeSortedAndReturn true) (encodeSortedAndReturn false) seatsSortedSetIR.body

private noncomputable def resBranchDef : IRStmt := ifThenBranch (dropSeq 5 remBodyDef)
private noncomputable def relBranchDef : IRStmt := ifElseBranch (dropSeq 5 remBodyDef)
private noncomputable def fullBranchDef : IRStmt := ifThenBranch (dropSeq 1 resBranchDef)
private noncomputable def notFullBranchDef : IRStmt := ifElseBranch (dropSeq 1 resBranchDef)
private noncomputable def nfS0 : IRStmt := match notFullBranchDef with | .seq s _ => s | s => s
private noncomputable def nfS1 : IRStmt := match dropSeq 1 notFullBranchDef with | .seq s _ => s | s => s
private noncomputable def nfS2 : IRStmt := match dropSeq 2 notFullBranchDef with | .seq s _ => s | s => s
private noncomputable def nfS3 : IRStmt := match dropSeq 3 notFullBranchDef with | .seq s _ => s | s => s
private noncomputable def nfPartB : IRStmt := dropSeq 4 notFullBranchDef
private noncomputable def nfB0 : IRStmt := match nfPartB with | .seq s _ => s | s => s
private noncomputable def nfB1 : IRStmt := match dropSeq 1 nfPartB with | .seq s _ => s | s => s
private noncomputable def nfB2 : IRStmt := match dropSeq 2 nfPartB with | .seq s _ => s | s => s
private noncomputable def nfB3 : IRStmt := match dropSeq 3 nfPartB with | .seq s _ => s | s => s
private noncomputable def nfB4 : IRStmt := match dropSeq 4 nfPartB with | .seq s _ => s | s => s
private noncomputable def nfPartC : IRStmt := dropSeq 5 nfPartB

private def wPro : List (BitVec 32) :=
  [0x00050193#32, 0x00080213#32, 0x40006837#32, 0x00000893#32, 0x00058293#32, 0x00060313#32, 0x00068393#32, 0x00070413#32, 0x00078493#32, 0x400086b7#32, 0x00000913#32, 0x00000993#32, 0x00000a13#32, 0x00000a93#32, 0x00000b13#32, 0x00000b93#32, 0x00000c13#32, 0x00000c93#32, 0x00000d13#32, 0x00000d93#32, 0x00000793#32]
private def wDec : List (BitVec 32) :=
  [0x00000913#32, 0x00100993#32, 0x04000a13#32, 0x00391e13#32, 0x01c18e33#32, 0x000e3a83#32, 0x00000b13#32, 0x00000b93#32, 0x014b3c33#32, 0x020c0a63#32, 0x016adcb3#32, 0x013cfcb3#32, 0x000c8e63#32, 0x013b8d33#32, 0x003d1e13#32, 0x01c68e33#32, 0x016e3023#32, 0x013b8bb3#32, 0x0040006f#32, 0x013b0b33#32, 0x014b3c33#32, 0xfd1ff06f#32, 0x00391e13#32, 0x01c68e33#32, 0x017e3023#32, 0x04100293#32, 0x00000913#32, 0x00000993#32, 0x00000a13#32, 0x00000a93#32, 0x00000b13#32, 0x00000b93#32, 0x00000c13#32, 0x00000c93#32, 0x00000d13#32]
private def wHdr : List (BitVec 32) :=
  [0x00000913#32, 0x00100993#32, 0x04000a93#32, 0x00391e13#32, 0x01c68e33#32, 0x000e3a03#32, 0x41230e33#32, 0x001e3793#32, 0x1c078e63#32, 0x415a0e33#32, 0x001e3793#32, 0x0a078263#32]
private def wFull : List (BitVec 32) :=
  [0x00000b13#32, 0x04100d93#32, 0x01bb3bb3#32, 0x020b8463#32, 0x003b1e13#32, 0x01c68e33#32, 0x000e3c83#32, 0x003b1e13#32, 0x01c20e33#32, 0x019e3023#32, 0x013b0b33#32, 0x01bb3bb3#32, 0xfddff06f#32, 0x00098793#32, 0x00000913#32, 0x00100993#32, 0x00391e13#32, 0x01c20e33#32, 0x000e3a03#32, 0x00000a93#32, 0x00000b13#32, 0x014b3bb3#32, 0x020b8463#32, 0x013b0c33#32, 0x003c1e13#32, 0x01c20e33#32, 0x000e3c83#32, 0x01999d33#32, 0x01aaeab3#32, 0x013b0b33#32, 0x014b3bb3#32, 0xfddff06f#32, 0x00391e13#32, 0x01c20e33#32, 0x015e3023#32, 0x00100513#32, 0x00078593#32, 0x00088613#32, 0x00008067#32]
private def wNfA : List (BitVec 32) :=
  [0x00000b13#32, 0x014b3bb3#32, 0x020b8063#32, 0x013b0c33#32, 0x003c1e13#32, 0x01c68e33#32, 0x000e3c83#32, 0x416c8e33#32, 0x001e3b93#32, 0x0040006f#32, 0x040b8063#32, 0x013b0c33#32, 0x003c1e13#32, 0x01c20e33#32, 0x016e3023#32, 0x013b0b33#32, 0x014b3bb3#32, 0x020b8063#32, 0x013b0c33#32, 0x003c1e13#32, 0x01c68e33#32, 0x000e3c83#32, 0x416c8e33#32, 0x001e3b93#32, 0x0040006f#32, 0xfc5ff06f#32]
private def wNfB : List (BitVec 32) :=
  [0x013b0c33#32, 0x003c1e13#32, 0x01c20e33#32, 0x016e3023#32, 0x000b0d13#32, 0x014d3bb3#32, 0x020b8863#32, 0x013d0c33#32, 0x003c1e13#32, 0x01c68e33#32, 0x000e3c83#32, 0x013c0db3#32, 0x003d9e13#32, 0x01c20e33#32, 0x019e3023#32, 0x013d0d33#32, 0x014d3bb3#32, 0xfd5ff06f#32]
private def wNfC : List (BitVec 32) :=
  [0x013a0db3#32, 0x00391e13#32, 0x01c20e33#32, 0x01be3023#32, 0x000b0793#32, 0x00000913#32, 0x00100993#32, 0x00391e13#32, 0x01c20e33#32, 0x000e3a03#32, 0x00000a93#32, 0x00000b13#32, 0x014b3bb3#32, 0x020b8463#32, 0x013b0c33#32, 0x003c1e13#32, 0x01c20e33#32, 0x000e3c83#32, 0x01999d33#32, 0x01aaeab3#32, 0x013b0b33#32, 0x014b3bb3#32, 0xfddff06f#32, 0x00391e13#32, 0x01c20e33#32, 0x015e3023#32, 0x00000513#32, 0x00078593#32, 0x00088613#32, 0x00008067#32]
private def wRel : List (BitVec 32) :=
  [0x00000b13#32, 0x00000d13#32, 0x014b3bb3#32, 0x040b8263#32, 0x013b0c33#32, 0x003c1e13#32, 0x01c68e33#32, 0x000e3c83#32, 0x407c8e33#32, 0x01c03db3#32, 0x000d8e63#32, 0x013d0c33#32, 0x003c1e13#32, 0x01c20e33#32, 0x019e3023#32, 0x013d0d33#32, 0x0040006f#32, 0x013b0b33#32, 0x014b3bb3#32, 0xfc1ff06f#32, 0x00391e13#32, 0x01c20e33#32, 0x01ae3023#32, 0x00090793#32, 0x00000913#32, 0x00100993#32, 0x00391e13#32, 0x01c20e33#32, 0x000e3a03#32, 0x00000a93#32, 0x00000b13#32, 0x014b3bb3#32, 0x020b8463#32, 0x013b0c33#32, 0x003c1e13#32, 0x01c20e33#32, 0x000e3c83#32, 0x01999d33#32, 0x01aaeab3#32, 0x013b0b33#32, 0x014b3bb3#32, 0xfddff06f#32, 0x00391e13#32, 0x01c20e33#32, 0x015e3023#32, 0x00000513#32, 0x00078593#32, 0x00088613#32, 0x00008067#32]
private def wEpi : List (BitVec 32) :=
  [0x00100513#32, 0x00000593#32, 0x00088613#32, 0x00008067#32]

private theorem h_pro_words : compilePrologue = wPro := rfl
private theorem h_dec_words : compileStmtAbi true .machine decodeMaskToSortedStmt = wDec := rfl
private theorem h_full_words : compileStmtAbi true .machine fullBranchDef = wFull := rfl
private theorem h_nfA_words :
    compileStmtAbi true .machine (.seq nfS0 (.seq nfS1 (.seq nfS2 nfS3))) = wNfA := rfl
private theorem h_nfB_words :
    compileStmtAbi true .machine (.seq nfB0 (.seq nfB1 (.seq nfB2 (.seq nfB3 nfB4)))) = wNfB := rfl
private theorem h_nfC_words : compileStmtAbi true .machine nfPartC = wNfC := rfl
private theorem h_rel_words : compileStmtAbi true .machine relBranchDef = wRel := rfl
private theorem h_epi_words : compileEpilogueAbi true .machine = wEpi := rfl

private theorem h_notFull_words : compileStmtAbi true .machine notFullBranchDef = wNfA ++ wNfB ++ wNfC := by
  have hsp : notFullBranchDef =
      .seq nfS0 (.seq nfS1 (.seq nfS2 (.seq nfS3 (.seq nfB0 (.seq nfB1 (.seq nfB2 (.seq nfB3 (.seq nfB4 nfPartC)))))))) := rfl
  rw [hsp]
  have hA := h_nfA_words
  have hB := h_nfB_words
  have hC := h_nfC_words
  simp only [compileStmtAbi] at hA hB ⊢
  simp only [List.append_assoc] at hA hB ⊢
  rw [← hA, ← hB, hC]
  simp only [List.append_assoc]

private theorem h_remBody_split : remBodyDef =
    .seq (.assignConst 5 0#64) (.seq (.assignConst 6 1#64) (.seq (.assignConst 8 64#64)
      (.seq (.loadWord 7 .scratchBuf 5) (.seq (.assignBinOp 15 .eq 1 5) (.ifThenElse 15 resBranchDef relBranchDef))))) := rfl

private theorem h_resBranch_split : resBranchDef =
    .seq (.assignBinOp 15 .eq 7 8) (.ifThenElse 15 fullBranchDef notFullBranchDef) := rfl

private def wTail1 : List (BitVec 32) :=
  [0x00000913#32, 0x00100993#32, 0x04000a13#32, 0x00391e13#32, 0x01c18e33#32, 0x000e3a83#32, 0x00000b13#32, 0x00000b93#32, 0x014b3c33#32, 0x020c0a63#32, 0x016adcb3#32, 0x013cfcb3#32, 0x000c8e63#32, 0x013b8d33#32, 0x003d1e13#32, 0x01c68e33#32, 0x016e3023#32, 0x013b8bb3#32, 0x0040006f#32, 0x013b0b33#32, 0x014b3c33#32, 0xfd1ff06f#32, 0x00391e13#32, 0x01c68e33#32, 0x017e3023#32, 0x04100293#32, 0x00000913#32, 0x00000993#32, 0x00000a13#32, 0x00000a93#32, 0x00000b13#32, 0x00000b93#32, 0x00000c13#32, 0x00000c93#32, 0x00000d13#32, 0x00000913#32, 0x00100993#32, 0x04000a93#32, 0x00391e13#32, 0x01c68e33#32, 0x000e3a03#32, 0x41230e33#32, 0x001e3793#32, 0x1c078e63#32, 0x415a0e33#32, 0x001e3793#32, 0x0a078263#32, 0x00000b13#32, 0x04100d93#32, 0x01bb3bb3#32, 0x020b8463#32, 0x003b1e13#32, 0x01c68e33#32, 0x000e3c83#32, 0x003b1e13#32, 0x01c20e33#32, 0x019e3023#32, 0x013b0b33#32, 0x01bb3bb3#32, 0xfddff06f#32, 0x00098793#32, 0x00000913#32, 0x00100993#32, 0x00391e13#32, 0x01c20e33#32, 0x000e3a03#32, 0x00000a93#32, 0x00000b13#32, 0x014b3bb3#32, 0x020b8463#32, 0x013b0c33#32, 0x003c1e13#32, 0x01c20e33#32, 0x000e3c83#32, 0x01999d33#32, 0x01aaeab3#32, 0x013b0b33#32, 0x014b3bb3#32, 0xfddff06f#32, 0x00391e13#32, 0x01c20e33#32, 0x015e3023#32, 0x00100513#32, 0x00078593#32, 0x00088613#32, 0x00008067#32, 0x12c0006f#32, 0x00000b13#32, 0x014b3bb3#32, 0x020b8063#32, 0x013b0c33#32, 0x003c1e13#32, 0x01c68e33#32, 0x000e3c83#32, 0x416c8e33#32, 0x001e3b93#32, 0x0040006f#32, 0x040b8063#32, 0x013b0c33#32, 0x003c1e13#32, 0x01c20e33#32, 0x016e3023#32, 0x013b0b33#32, 0x014b3bb3#32, 0x020b8063#32, 0x013b0c33#32, 0x003c1e13#32, 0x01c68e33#32, 0x000e3c83#32, 0x416c8e33#32, 0x001e3b93#32, 0x0040006f#32, 0xfc5ff06f#32, 0x013b0c33#32, 0x003c1e13#32, 0x01c20e33#32, 0x016e3023#32, 0x000b0d13#32, 0x014d3bb3#32, 0x020b8863#32, 0x013d0c33#32, 0x003c1e13#32, 0x01c68e33#32, 0x000e3c83#32, 0x013c0db3#32, 0x003d9e13#32, 0x01c20e33#32, 0x019e3023#32, 0x013d0d33#32, 0x014d3bb3#32, 0xfd5ff06f#32, 0x013a0db3#32, 0x00391e13#32, 0x01c20e33#32, 0x01be3023#32, 0x000b0793#32, 0x00000913#32, 0x00100993#32, 0x00391e13#32, 0x01c20e33#32, 0x000e3a03#32, 0x00000a93#32, 0x00000b13#32, 0x014b3bb3#32, 0x020b8463#32, 0x013b0c33#32, 0x003c1e13#32, 0x01c20e33#32, 0x000e3c83#32, 0x01999d33#32, 0x01aaeab3#32, 0x013b0b33#32, 0x014b3bb3#32, 0xfddff06f#32, 0x00391e13#32, 0x01c20e33#32, 0x015e3023#32, 0x00000513#32, 0x00078593#32, 0x00088613#32, 0x00008067#32, 0x0c80006f#32, 0x00000b13#32, 0x00000d13#32, 0x014b3bb3#32, 0x040b8263#32, 0x013b0c33#32, 0x003c1e13#32, 0x01c68e33#32, 0x000e3c83#32, 0x407c8e33#32, 0x01c03db3#32, 0x000d8e63#32, 0x013d0c33#32, 0x003c1e13#32, 0x01c20e33#32, 0x019e3023#32, 0x013d0d33#32, 0x0040006f#32, 0x013b0b33#32, 0x014b3bb3#32, 0xfc1ff06f#32, 0x00391e13#32, 0x01c20e33#32, 0x01ae3023#32, 0x00090793#32, 0x00000913#32, 0x00100993#32, 0x00391e13#32, 0x01c20e33#32, 0x000e3a03#32, 0x00000a93#32, 0x00000b13#32, 0x014b3bb3#32, 0x020b8463#32, 0x013b0c33#32, 0x003c1e13#32, 0x01c20e33#32, 0x000e3c83#32, 0x01999d33#32, 0x01aaeab3#32, 0x013b0b33#32, 0x014b3bb3#32, 0xfddff06f#32, 0x00391e13#32, 0x01c20e33#32, 0x015e3023#32, 0x00000513#32, 0x00078593#32, 0x00088613#32, 0x00008067#32, 0x00100513#32, 0x00000593#32, 0x00088613#32, 0x00008067#32]
private def wTail2 : List (BitVec 32) :=
  [0x00000913#32, 0x00100993#32, 0x04000a93#32, 0x00391e13#32, 0x01c68e33#32, 0x000e3a03#32, 0x41230e33#32, 0x001e3793#32, 0x1c078e63#32, 0x415a0e33#32, 0x001e3793#32, 0x0a078263#32, 0x00000b13#32, 0x04100d93#32, 0x01bb3bb3#32, 0x020b8463#32, 0x003b1e13#32, 0x01c68e33#32, 0x000e3c83#32, 0x003b1e13#32, 0x01c20e33#32, 0x019e3023#32, 0x013b0b33#32, 0x01bb3bb3#32, 0xfddff06f#32, 0x00098793#32, 0x00000913#32, 0x00100993#32, 0x00391e13#32, 0x01c20e33#32, 0x000e3a03#32, 0x00000a93#32, 0x00000b13#32, 0x014b3bb3#32, 0x020b8463#32, 0x013b0c33#32, 0x003c1e13#32, 0x01c20e33#32, 0x000e3c83#32, 0x01999d33#32, 0x01aaeab3#32, 0x013b0b33#32, 0x014b3bb3#32, 0xfddff06f#32, 0x00391e13#32, 0x01c20e33#32, 0x015e3023#32, 0x00100513#32, 0x00078593#32, 0x00088613#32, 0x00008067#32, 0x12c0006f#32, 0x00000b13#32, 0x014b3bb3#32, 0x020b8063#32, 0x013b0c33#32, 0x003c1e13#32, 0x01c68e33#32, 0x000e3c83#32, 0x416c8e33#32, 0x001e3b93#32, 0x0040006f#32, 0x040b8063#32, 0x013b0c33#32, 0x003c1e13#32, 0x01c20e33#32, 0x016e3023#32, 0x013b0b33#32, 0x014b3bb3#32, 0x020b8063#32, 0x013b0c33#32, 0x003c1e13#32, 0x01c68e33#32, 0x000e3c83#32, 0x416c8e33#32, 0x001e3b93#32, 0x0040006f#32, 0xfc5ff06f#32, 0x013b0c33#32, 0x003c1e13#32, 0x01c20e33#32, 0x016e3023#32, 0x000b0d13#32, 0x014d3bb3#32, 0x020b8863#32, 0x013d0c33#32, 0x003c1e13#32, 0x01c68e33#32, 0x000e3c83#32, 0x013c0db3#32, 0x003d9e13#32, 0x01c20e33#32, 0x019e3023#32, 0x013d0d33#32, 0x014d3bb3#32, 0xfd5ff06f#32, 0x013a0db3#32, 0x00391e13#32, 0x01c20e33#32, 0x01be3023#32, 0x000b0793#32, 0x00000913#32, 0x00100993#32, 0x00391e13#32, 0x01c20e33#32, 0x000e3a03#32, 0x00000a93#32, 0x00000b13#32, 0x014b3bb3#32, 0x020b8463#32, 0x013b0c33#32, 0x003c1e13#32, 0x01c20e33#32, 0x000e3c83#32, 0x01999d33#32, 0x01aaeab3#32, 0x013b0b33#32, 0x014b3bb3#32, 0xfddff06f#32, 0x00391e13#32, 0x01c20e33#32, 0x015e3023#32, 0x00000513#32, 0x00078593#32, 0x00088613#32, 0x00008067#32, 0x0c80006f#32, 0x00000b13#32, 0x00000d13#32, 0x014b3bb3#32, 0x040b8263#32, 0x013b0c33#32, 0x003c1e13#32, 0x01c68e33#32, 0x000e3c83#32, 0x407c8e33#32, 0x01c03db3#32, 0x000d8e63#32, 0x013d0c33#32, 0x003c1e13#32, 0x01c20e33#32, 0x019e3023#32, 0x013d0d33#32, 0x0040006f#32, 0x013b0b33#32, 0x014b3bb3#32, 0xfc1ff06f#32, 0x00391e13#32, 0x01c20e33#32, 0x01ae3023#32, 0x00090793#32, 0x00000913#32, 0x00100993#32, 0x00391e13#32, 0x01c20e33#32, 0x000e3a03#32, 0x00000a93#32, 0x00000b13#32, 0x014b3bb3#32, 0x020b8463#32, 0x013b0c33#32, 0x003c1e13#32, 0x01c20e33#32, 0x000e3c83#32, 0x01999d33#32, 0x01aaeab3#32, 0x013b0b33#32, 0x014b3bb3#32, 0xfddff06f#32, 0x00391e13#32, 0x01c20e33#32, 0x015e3023#32, 0x00000513#32, 0x00078593#32, 0x00088613#32, 0x00008067#32, 0x00100513#32, 0x00000593#32, 0x00088613#32, 0x00008067#32]
private def wTail3 : List (BitVec 32) :=
  [0x00000b13#32, 0x04100d93#32, 0x01bb3bb3#32, 0x020b8463#32, 0x003b1e13#32, 0x01c68e33#32, 0x000e3c83#32, 0x003b1e13#32, 0x01c20e33#32, 0x019e3023#32, 0x013b0b33#32, 0x01bb3bb3#32, 0xfddff06f#32, 0x00098793#32, 0x00000913#32, 0x00100993#32, 0x00391e13#32, 0x01c20e33#32, 0x000e3a03#32, 0x00000a93#32, 0x00000b13#32, 0x014b3bb3#32, 0x020b8463#32, 0x013b0c33#32, 0x003c1e13#32, 0x01c20e33#32, 0x000e3c83#32, 0x01999d33#32, 0x01aaeab3#32, 0x013b0b33#32, 0x014b3bb3#32, 0xfddff06f#32, 0x00391e13#32, 0x01c20e33#32, 0x015e3023#32, 0x00100513#32, 0x00078593#32, 0x00088613#32, 0x00008067#32, 0x12c0006f#32, 0x00000b13#32, 0x014b3bb3#32, 0x020b8063#32, 0x013b0c33#32, 0x003c1e13#32, 0x01c68e33#32, 0x000e3c83#32, 0x416c8e33#32, 0x001e3b93#32, 0x0040006f#32, 0x040b8063#32, 0x013b0c33#32, 0x003c1e13#32, 0x01c20e33#32, 0x016e3023#32, 0x013b0b33#32, 0x014b3bb3#32, 0x020b8063#32, 0x013b0c33#32, 0x003c1e13#32, 0x01c68e33#32, 0x000e3c83#32, 0x416c8e33#32, 0x001e3b93#32, 0x0040006f#32, 0xfc5ff06f#32, 0x013b0c33#32, 0x003c1e13#32, 0x01c20e33#32, 0x016e3023#32, 0x000b0d13#32, 0x014d3bb3#32, 0x020b8863#32, 0x013d0c33#32, 0x003c1e13#32, 0x01c68e33#32, 0x000e3c83#32, 0x013c0db3#32, 0x003d9e13#32, 0x01c20e33#32, 0x019e3023#32, 0x013d0d33#32, 0x014d3bb3#32, 0xfd5ff06f#32, 0x013a0db3#32, 0x00391e13#32, 0x01c20e33#32, 0x01be3023#32, 0x000b0793#32, 0x00000913#32, 0x00100993#32, 0x00391e13#32, 0x01c20e33#32, 0x000e3a03#32, 0x00000a93#32, 0x00000b13#32, 0x014b3bb3#32, 0x020b8463#32, 0x013b0c33#32, 0x003c1e13#32, 0x01c20e33#32, 0x000e3c83#32, 0x01999d33#32, 0x01aaeab3#32, 0x013b0b33#32, 0x014b3bb3#32, 0xfddff06f#32, 0x00391e13#32, 0x01c20e33#32, 0x015e3023#32, 0x00000513#32, 0x00078593#32, 0x00088613#32, 0x00008067#32, 0x0c80006f#32, 0x00000b13#32, 0x00000d13#32, 0x014b3bb3#32, 0x040b8263#32, 0x013b0c33#32, 0x003c1e13#32, 0x01c68e33#32, 0x000e3c83#32, 0x407c8e33#32, 0x01c03db3#32, 0x000d8e63#32, 0x013d0c33#32, 0x003c1e13#32, 0x01c20e33#32, 0x019e3023#32, 0x013d0d33#32, 0x0040006f#32, 0x013b0b33#32, 0x014b3bb3#32, 0xfc1ff06f#32, 0x00391e13#32, 0x01c20e33#32, 0x01ae3023#32, 0x00090793#32, 0x00000913#32, 0x00100993#32, 0x00391e13#32, 0x01c20e33#32, 0x000e3a03#32, 0x00000a93#32, 0x00000b13#32, 0x014b3bb3#32, 0x020b8463#32, 0x013b0c33#32, 0x003c1e13#32, 0x01c20e33#32, 0x000e3c83#32, 0x01999d33#32, 0x01aaeab3#32, 0x013b0b33#32, 0x014b3bb3#32, 0xfddff06f#32, 0x00391e13#32, 0x01c20e33#32, 0x015e3023#32, 0x00000513#32, 0x00078593#32, 0x00088613#32, 0x00008067#32, 0x00100513#32, 0x00000593#32, 0x00088613#32, 0x00008067#32]
private def wTail4 : List (BitVec 32) :=
  [0x00000b13#32, 0x014b3bb3#32, 0x020b8063#32, 0x013b0c33#32, 0x003c1e13#32, 0x01c68e33#32, 0x000e3c83#32, 0x416c8e33#32, 0x001e3b93#32, 0x0040006f#32, 0x040b8063#32, 0x013b0c33#32, 0x003c1e13#32, 0x01c20e33#32, 0x016e3023#32, 0x013b0b33#32, 0x014b3bb3#32, 0x020b8063#32, 0x013b0c33#32, 0x003c1e13#32, 0x01c68e33#32, 0x000e3c83#32, 0x416c8e33#32, 0x001e3b93#32, 0x0040006f#32, 0xfc5ff06f#32, 0x013b0c33#32, 0x003c1e13#32, 0x01c20e33#32, 0x016e3023#32, 0x000b0d13#32, 0x014d3bb3#32, 0x020b8863#32, 0x013d0c33#32, 0x003c1e13#32, 0x01c68e33#32, 0x000e3c83#32, 0x013c0db3#32, 0x003d9e13#32, 0x01c20e33#32, 0x019e3023#32, 0x013d0d33#32, 0x014d3bb3#32, 0xfd5ff06f#32, 0x013a0db3#32, 0x00391e13#32, 0x01c20e33#32, 0x01be3023#32, 0x000b0793#32, 0x00000913#32, 0x00100993#32, 0x00391e13#32, 0x01c20e33#32, 0x000e3a03#32, 0x00000a93#32, 0x00000b13#32, 0x014b3bb3#32, 0x020b8463#32, 0x013b0c33#32, 0x003c1e13#32, 0x01c20e33#32, 0x000e3c83#32, 0x01999d33#32, 0x01aaeab3#32, 0x013b0b33#32, 0x014b3bb3#32, 0xfddff06f#32, 0x00391e13#32, 0x01c20e33#32, 0x015e3023#32, 0x00000513#32, 0x00078593#32, 0x00088613#32, 0x00008067#32, 0x0c80006f#32, 0x00000b13#32, 0x00000d13#32, 0x014b3bb3#32, 0x040b8263#32, 0x013b0c33#32, 0x003c1e13#32, 0x01c68e33#32, 0x000e3c83#32, 0x407c8e33#32, 0x01c03db3#32, 0x000d8e63#32, 0x013d0c33#32, 0x003c1e13#32, 0x01c20e33#32, 0x019e3023#32, 0x013d0d33#32, 0x0040006f#32, 0x013b0b33#32, 0x014b3bb3#32, 0xfc1ff06f#32, 0x00391e13#32, 0x01c20e33#32, 0x01ae3023#32, 0x00090793#32, 0x00000913#32, 0x00100993#32, 0x00391e13#32, 0x01c20e33#32, 0x000e3a03#32, 0x00000a93#32, 0x00000b13#32, 0x014b3bb3#32, 0x020b8463#32, 0x013b0c33#32, 0x003c1e13#32, 0x01c20e33#32, 0x000e3c83#32, 0x01999d33#32, 0x01aaeab3#32, 0x013b0b33#32, 0x014b3bb3#32, 0xfddff06f#32, 0x00391e13#32, 0x01c20e33#32, 0x015e3023#32, 0x00000513#32, 0x00078593#32, 0x00088613#32, 0x00008067#32, 0x00100513#32, 0x00000593#32, 0x00088613#32, 0x00008067#32]
private def wTail5 : List (BitVec 32) :=
  [0x013b0c33#32, 0x003c1e13#32, 0x01c20e33#32, 0x016e3023#32, 0x000b0d13#32, 0x014d3bb3#32, 0x020b8863#32, 0x013d0c33#32, 0x003c1e13#32, 0x01c68e33#32, 0x000e3c83#32, 0x013c0db3#32, 0x003d9e13#32, 0x01c20e33#32, 0x019e3023#32, 0x013d0d33#32, 0x014d3bb3#32, 0xfd5ff06f#32, 0x013a0db3#32, 0x00391e13#32, 0x01c20e33#32, 0x01be3023#32, 0x000b0793#32, 0x00000913#32, 0x00100993#32, 0x00391e13#32, 0x01c20e33#32, 0x000e3a03#32, 0x00000a93#32, 0x00000b13#32, 0x014b3bb3#32, 0x020b8463#32, 0x013b0c33#32, 0x003c1e13#32, 0x01c20e33#32, 0x000e3c83#32, 0x01999d33#32, 0x01aaeab3#32, 0x013b0b33#32, 0x014b3bb3#32, 0xfddff06f#32, 0x00391e13#32, 0x01c20e33#32, 0x015e3023#32, 0x00000513#32, 0x00078593#32, 0x00088613#32, 0x00008067#32, 0x0c80006f#32, 0x00000b13#32, 0x00000d13#32, 0x014b3bb3#32, 0x040b8263#32, 0x013b0c33#32, 0x003c1e13#32, 0x01c68e33#32, 0x000e3c83#32, 0x407c8e33#32, 0x01c03db3#32, 0x000d8e63#32, 0x013d0c33#32, 0x003c1e13#32, 0x01c20e33#32, 0x019e3023#32, 0x013d0d33#32, 0x0040006f#32, 0x013b0b33#32, 0x014b3bb3#32, 0xfc1ff06f#32, 0x00391e13#32, 0x01c20e33#32, 0x01ae3023#32, 0x00090793#32, 0x00000913#32, 0x00100993#32, 0x00391e13#32, 0x01c20e33#32, 0x000e3a03#32, 0x00000a93#32, 0x00000b13#32, 0x014b3bb3#32, 0x020b8463#32, 0x013b0c33#32, 0x003c1e13#32, 0x01c20e33#32, 0x000e3c83#32, 0x01999d33#32, 0x01aaeab3#32, 0x013b0b33#32, 0x014b3bb3#32, 0xfddff06f#32, 0x00391e13#32, 0x01c20e33#32, 0x015e3023#32, 0x00000513#32, 0x00078593#32, 0x00088613#32, 0x00008067#32, 0x00100513#32, 0x00000593#32, 0x00088613#32, 0x00008067#32]
private def wTail6 : List (BitVec 32) :=
  [0x013a0db3#32, 0x00391e13#32, 0x01c20e33#32, 0x01be3023#32, 0x000b0793#32, 0x00000913#32, 0x00100993#32, 0x00391e13#32, 0x01c20e33#32, 0x000e3a03#32, 0x00000a93#32, 0x00000b13#32, 0x014b3bb3#32, 0x020b8463#32, 0x013b0c33#32, 0x003c1e13#32, 0x01c20e33#32, 0x000e3c83#32, 0x01999d33#32, 0x01aaeab3#32, 0x013b0b33#32, 0x014b3bb3#32, 0xfddff06f#32, 0x00391e13#32, 0x01c20e33#32, 0x015e3023#32, 0x00000513#32, 0x00078593#32, 0x00088613#32, 0x00008067#32, 0x0c80006f#32, 0x00000b13#32, 0x00000d13#32, 0x014b3bb3#32, 0x040b8263#32, 0x013b0c33#32, 0x003c1e13#32, 0x01c68e33#32, 0x000e3c83#32, 0x407c8e33#32, 0x01c03db3#32, 0x000d8e63#32, 0x013d0c33#32, 0x003c1e13#32, 0x01c20e33#32, 0x019e3023#32, 0x013d0d33#32, 0x0040006f#32, 0x013b0b33#32, 0x014b3bb3#32, 0xfc1ff06f#32, 0x00391e13#32, 0x01c20e33#32, 0x01ae3023#32, 0x00090793#32, 0x00000913#32, 0x00100993#32, 0x00391e13#32, 0x01c20e33#32, 0x000e3a03#32, 0x00000a93#32, 0x00000b13#32, 0x014b3bb3#32, 0x020b8463#32, 0x013b0c33#32, 0x003c1e13#32, 0x01c20e33#32, 0x000e3c83#32, 0x01999d33#32, 0x01aaeab3#32, 0x013b0b33#32, 0x014b3bb3#32, 0xfddff06f#32, 0x00391e13#32, 0x01c20e33#32, 0x015e3023#32, 0x00000513#32, 0x00078593#32, 0x00088613#32, 0x00008067#32, 0x00100513#32, 0x00000593#32, 0x00088613#32, 0x00008067#32]
private def wTail7 : List (BitVec 32) :=
  [0x00000b13#32, 0x00000d13#32, 0x014b3bb3#32, 0x040b8263#32, 0x013b0c33#32, 0x003c1e13#32, 0x01c68e33#32, 0x000e3c83#32, 0x407c8e33#32, 0x01c03db3#32, 0x000d8e63#32, 0x013d0c33#32, 0x003c1e13#32, 0x01c20e33#32, 0x019e3023#32, 0x013d0d33#32, 0x0040006f#32, 0x013b0b33#32, 0x014b3bb3#32, 0xfc1ff06f#32, 0x00391e13#32, 0x01c20e33#32, 0x01ae3023#32, 0x00090793#32, 0x00000913#32, 0x00100993#32, 0x00391e13#32, 0x01c20e33#32, 0x000e3a03#32, 0x00000a93#32, 0x00000b13#32, 0x014b3bb3#32, 0x020b8463#32, 0x013b0c33#32, 0x003c1e13#32, 0x01c20e33#32, 0x000e3c83#32, 0x01999d33#32, 0x01aaeab3#32, 0x013b0b33#32, 0x014b3bb3#32, 0xfddff06f#32, 0x00391e13#32, 0x01c20e33#32, 0x015e3023#32, 0x00000513#32, 0x00078593#32, 0x00088613#32, 0x00008067#32, 0x00100513#32, 0x00000593#32, 0x00088613#32, 0x00008067#32]

private theorem h_cand_s0 : candidateWords = wPro ++ wTail1 := rfl
private theorem h_cand_s1 : wTail1 = wDec ++ wTail2 := rfl
private theorem h_cand_s2 : wTail2 = wHdr ++ wTail3 := rfl
private theorem h_cand_s3 : wTail3 = wFull ++ [0x12c0006f#32] ++ wTail4 := rfl
private theorem h_cand_s4 : wTail4 = wNfA ++ wTail5 := rfl
private theorem h_cand_s5 : wTail5 = wNfB ++ wTail6 := rfl
private theorem h_cand_s6 : wTail6 = wNfC ++ [0x0c80006f#32] ++ wTail7 := rfl
private theorem h_cand_s7 : wTail7 = wRel ++ wEpi := rfl

private theorem h_cand_decomposed :
    candidateWords = wPro ++ wDec ++ wHdr ++ wFull ++ [0x12c0006f#32] ++
      wNfA ++ wNfB ++ wNfC ++ [0x0c80006f#32] ++ wRel ++ wEpi := by
  rw [h_cand_s0, h_cand_s1, h_cand_s2, h_cand_s3, h_cand_s4, h_cand_s5, h_cand_s6, h_cand_s7]
  simp only [List.append_assoc]

private theorem candidateWords_length : candidateWords.length = 236 := by
  rw [h_cand_decomposed]
  simp only [List.length_append]
  rfl

private theorem candidateWords_eq_compiled :
    candidateWords = compileIRToRv64Canon seatsSortedSetInterchangeIR := by
  have hBody : seatsSortedSetInterchangeIR.body = .seq decodeMaskToSortedStmt remBodyDef := rfl
  unfold compileIRToRv64Canon compileStmtCanon
  rw [show seatsSortedSetInterchangeIR.mode = .machine from rfl, hBody, h_remBody_split, h_resBranch_split]
  simp only [compileStmtAbi, h_pro_words, h_dec_words, h_full_words, h_notFull_words, h_rel_words, h_epi_words]
  rw [h_cand_decomposed]
  have hLenFull : wFull.length = 39 := rfl
  have hLenNf : (wNfA ++ wNfB ++ wNfC).length = 74 := by simp only [List.length_append]; rfl
  have hLenRel : wRel.length = 49 := rfl
  simp only [hLenFull, hLenNf, hLenRel, List.length_append, List.length_cons, List.length_nil]
  change wPro ++ wDec ++ wHdr ++ wFull ++ [0x12c0006f#32] ++ wNfA ++ wNfB ++ wNfC ++ [0x0c80006f#32] ++ wRel ++ wEpi =
    wPro ++ (wDec ++ (wHdr ++ (wFull ++ ([0x12c0006f#32] ++ (wNfA ++ wNfB ++ wNfC ++ ([0x0c80006f#32] ++ wRel)))) ++ wEpi))
  simp only [List.append_assoc]

private abbrev reserveHandler : CanonHandler :=
  { name := "reserve", params := [], okTy := .u64, errTy := .u64
    dom := .boolLit true
    accept := .binOp .ne (.var "taken") (.u64Lit 18446744073709551615)
    changes := ["taken"], emits := []
    ensure := .binOp .and (.binOp .lt (.var "result") (.u64Lit 64))
      (.binOp .and (.binOp .eq (.binOp .bitAnd (.binOp .shr (.old "taken") (.var "result")) (.u64Lit 1)) (.u64Lit 0))
        (.binOp .and
          (.quant .forallQ "j" (.u64Lit 0) (.var "result")
            (.binOp .eq (.binOp .bitAnd (.binOp .shr (.old "taken") (.var "j")) (.u64Lit 1)) (.u64Lit 1)))
          (.binOp .eq (.next "taken") (.binOp .bitOr (.old "taken") (.binOp .shl (.u64Lit 1) (.var "result")))))) }

private abbrev releaseHandler : CanonHandler :=
  { name := "release", params := [{ name := "seat", ty := .u64 }], okTy := .u64, errTy := .u64
    dom := .binOp .lt (.var "seat") (.u64Lit 64)
    accept := .boolLit true
    changes := ["taken"], emits := []
    ensure := .binOp .and (.binOp .eq (.var "result") (.u64Lit 0))
      (.binOp .eq (.next "taken")
        (.ifE (.binOp .eq (.binOp .bitAnd (.binOp .shr (.old "taken") (.var "seat")) (.u64Lit 1)) (.u64Lit 1))
          (.binOp .bitXor (.old "taken") (.binOp .shl (.u64Lit 1) (.var "seat")))
          (.old "taken"))) }

private def RelKeep (keep : Slot → Bool) (s1 s2 : IRState) : Prop :=
  (∀ s, keep s = true → s1.slots s = s2.slots s) ∧
  s1.inMem = s2.inMem ∧ s1.outMem = s2.outMem ∧
  s1.scratchMem = s2.scratchMem ∧ s1.effects = s2.effects

private noncomputable def readsOnly (keep : Slot → Bool) : IRStmt → Bool
  | .nop => true
  | .seq a b => readsOnly keep a && readsOnly keep b
  | .assignConst _ _ => true
  | .assignMov _ src => keep src
  | .assignBinOp _ _ l r => keep l && keep r
  | .select _ c t f => keep c && keep t && keep f
  | .loadWord _ _ idx => keep idx
  | .storeWord _ idx val => keep idx && keep val
  | .emitEffect t a0 a1 a2 => keep t && keep a0 && keep a1 && keep a2
  | .ifThenElse c t e => keep c && readsOnly keep t && readsOnly keep e
  | .whileLoop _ c b => keep c && readsOnly keep b
  | .returnOk v => keep v
  | .returnReject e => keep e

private theorem evalWhileFuel_readsOnly (keep : Slot → Bool) (body : IRStmt)
    (ih : ∀ s1 s2, RelKeep keep s1 s2 →
      (∀ s1', evalIRStmt .machine body s1 = .cont s1' →
        ∃ s2', evalIRStmt .machine body s2 = .cont s2' ∧ RelKeep keep s1' s2') ∧
      (∀ r1, evalIRStmt .machine body s1 = .halted r1 →
        ∃ r2, evalIRStmt .machine body s2 = .halted r2 ∧
          r1.status = r2.status ∧ r1.reply = r2.reply ∧ RelKeep keep r1.state r2.state)) :
    ∀ (fuel : Nat) (cond : Slot), keep cond = true → ∀ (s1 s2 : IRState), RelKeep keep s1 s2 →
      (∀ s1', evalWhileFuel (evalIRStmt .machine body) fuel cond s1 = .cont s1' →
        ∃ s2', evalWhileFuel (evalIRStmt .machine body) fuel cond s2 = .cont s2' ∧ RelKeep keep s1' s2') ∧
      (∀ r1, evalWhileFuel (evalIRStmt .machine body) fuel cond s1 = .halted r1 →
        ∃ r2, evalWhileFuel (evalIRStmt .machine body) fuel cond s2 = .halted r2 ∧
          r1.status = r2.status ∧ r1.reply = r2.reply ∧ RelKeep keep r1.state r2.state)
  | 0, cond, hc, s1, s2, hrel => by
      constructor
      · intro s1' h; unfold evalWhileFuel at h
        cases hq : (s1.slots cond != 0#64) with
        | true => simp [hq] at h
        | false =>
            simp only [hq, Bool.false_eq_true, ↓reduceIte, IRStepResult.cont.injEq] at h; subst h
            exact ⟨s2, by unfold evalWhileFuel; simp [← hrel.1 cond hc, hq], hrel⟩
      · intro _ h; unfold evalWhileFuel at h; split at h <;> cases h
  | fuel + 1, cond, hc, s1, s2, hrel => by
      constructor
      · intro s1' h; unfold evalWhileFuel at h
        cases hq : (s1.slots cond != 0#64) with
        | false =>
            simp only [hq, Bool.false_eq_true, ↓reduceIte, IRStepResult.cont.injEq] at h; subst h
            exact ⟨s2, by unfold evalWhileFuel; simp [← hrel.1 cond hc, hq], hrel⟩
        | true =>
            simp only [hq, ↓reduceIte] at h
            cases hb : evalIRStmt .machine body s1 with
            | fault => simp [hb] at h
            | halted _ => simp [hb] at h
            | cont s1a =>
                simp only [hb] at h
                obtain ⟨s2a, hb2, hrA⟩ := (ih s1 s2 hrel).1 s1a hb
                obtain ⟨s2f, hw2, hrF⟩ := (evalWhileFuel_readsOnly keep body ih fuel cond hc s1a s2a hrA).1 s1' h
                exact ⟨s2f, by unfold evalWhileFuel; simp [← hrel.1 cond hc, hq, hb2, hw2], hrF⟩
      · intro r1 h; unfold evalWhileFuel at h
        cases hq : (s1.slots cond != 0#64) with
        | false => simp [hq] at h
        | true =>
            simp only [hq, ↓reduceIte] at h
            cases hb : evalIRStmt .machine body s1 with
            | fault => simp [hb] at h
            | halted r0 =>
                simp only [hb, IRStepResult.halted.injEq] at h; subst h
                obtain ⟨r2, hb2, hst, hrep, hrR⟩ := (ih s1 s2 hrel).2 r0 hb
                exact ⟨r2, by unfold evalWhileFuel; simp [← hrel.1 cond hc, hq, hb2], hst, hrep, hrR⟩
            | cont s1a =>
                simp only [hb] at h
                obtain ⟨s2a, hb2, hrA⟩ := (ih s1 s2 hrel).1 s1a hb
                obtain ⟨r2, hw2, hst, hrep, hrR⟩ := (evalWhileFuel_readsOnly keep body ih fuel cond hc s1a s2a hrA).2 r1 h
                exact ⟨r2, by unfold evalWhileFuel; simp [← hrel.1 cond hc, hq, hb2, hw2], hst, hrep, hrR⟩

private theorem evalIRStmt_readsOnly (keep : Slot → Bool) :
    ∀ (stmt : IRStmt), readsOnly keep stmt = true →
      ∀ (s1 s2 : IRState), RelKeep keep s1 s2 →
      (∀ s1', evalIRStmt .machine stmt s1 = .cont s1' →
        ∃ s2', evalIRStmt .machine stmt s2 = .cont s2' ∧ RelKeep keep s1' s2') ∧
      (∀ r1, evalIRStmt .machine stmt s1 = .halted r1 →
        ∃ r2, evalIRStmt .machine stmt s2 = .halted r2 ∧
          r1.status = r2.status ∧ r1.reply = r2.reply ∧ RelKeep keep r1.state r2.state)
  | .nop, _, s1, s2, hrel => ⟨fun _ h => (by cases h; exact ⟨s2, rfl, hrel⟩), fun _ h => (by cases h)⟩
  | .seq a b, hro, s1, s2, hrel => by
      simp only [readsOnly, Bool.and_eq_true] at hro
      have iha := evalIRStmt_readsOnly keep a hro.1 s1 s2 hrel
      constructor
      · intro s1' h; unfold evalIRStmt at h
        cases ha : evalIRStmt .machine a s1 with
        | fault => simp [ha] at h
        | halted _ => simp [ha] at h
        | cont s1a =>
            simp only [ha] at h
            obtain ⟨s2a, ha2, hrA⟩ := iha.1 s1a ha
            obtain ⟨s2b, hb2, hrB⟩ := (evalIRStmt_readsOnly keep b hro.2 s1a s2a hrA).1 s1' h
            exact ⟨s2b, by simp [evalIRStmt_seq, ha2, hb2], hrB⟩
      · intro r1 h; unfold evalIRStmt at h
        cases ha : evalIRStmt .machine a s1 with
        | fault => simp [ha] at h
        | halted r0 =>
            simp only [ha, IRStepResult.halted.injEq] at h; subst h
            obtain ⟨r2, ha2, hst, hrep, hrR⟩ := iha.2 r0 ha
            exact ⟨r2, by simp [evalIRStmt_seq, ha2], hst, hrep, hrR⟩
        | cont s1a =>
            simp only [ha] at h
            obtain ⟨s2a, ha2, hrA⟩ := iha.1 s1a ha
            obtain ⟨r2, hb2, hst, hrep, hrR⟩ := (evalIRStmt_readsOnly keep b hro.2 s1a s2a hrA).2 r1 h
            exact ⟨r2, by simp [evalIRStmt_seq, ha2, hb2], hst, hrep, hrR⟩
  | .assignConst d v, _, s1, s2, ⟨hsl, hi, ho, hsc, he⟩ =>
      ⟨fun _ h => (by
        cases h
        exact ⟨s2.setSlot d v, rfl, fun s hs => by by_cases hsd : s = d <;> simp [IRState.setSlot, hsd, hsl s hs], hi, ho, hsc, he⟩),
       fun _ h => (by cases h)⟩
  | .assignMov d src, hro, s1, s2, ⟨hsl, hi, ho, hsc, he⟩ =>
      ⟨fun _ h => (by
        cases h
        exact ⟨s2.setSlot d (s2.slots src), rfl,
          fun s hs => by by_cases hsd : s = d <;> simp [IRState.setSlot, hsd, hsl s hs, hsl src hro], hi, ho, hsc, he⟩),
       fun _ h => (by cases h)⟩
  | .assignBinOp d op l r, hro, s1, s2, ⟨hsl, hi, ho, hsc, he⟩ => by
      simp only [readsOnly, Bool.and_eq_true] at hro
      constructor
      · intro s1' h; unfold evalIRStmt at h
        cases hv : evalIRBinOp op (s1.slots l) (s1.slots r) with
        | none => simp [hv] at h
        | some v =>
            simp only [hv, IRStepResult.cont.injEq] at h; subst h
            exact ⟨s2.setSlot d v, by unfold evalIRStmt; simp [← hsl l hro.1, ← hsl r hro.2, hv],
              fun s hs => by by_cases hsd : s = d <;> simp [IRState.setSlot, hsd, hsl s hs], hi, ho, hsc, he⟩
      · intro _ h; unfold evalIRStmt at h; split at h <;> cases h
  | .select d c t f, hro, s1, s2, ⟨hsl, hi, ho, hsc, he⟩ => by
      simp only [readsOnly, Bool.and_eq_true] at hro
      exact ⟨fun _ h => (by
        cases h
        exact ⟨s2.setSlot d (if s2.slots c != 0#64 then s2.slots t else s2.slots f), rfl,
          fun s hs => by by_cases hsd : s = d <;> simp [IRState.setSlot, hsd, hsl s hs, hsl c hro.1.1, hsl t hro.1.2, hsl f hro.2],
          hi, ho, hsc, he⟩),
       fun _ h => (by cases h)⟩
  | .loadWord d buf idx, hro, s1, s2, ⟨hsl, hi, ho, hsc, he⟩ => by
      constructor
      · intro s1' h; unfold evalIRStmt at h; dsimp only at h
        split at h
        · rename_i hk; cases h
          have hrb : s1.readBuf buf (s1.slots idx).toNat = s2.readBuf buf (s2.slots idx).toNat := by
            rw [← hsl idx hro]; cases buf <;> simp [IRState.readBuf, hi, ho, hsc]
          exact ⟨s2.setSlot d (s2.readBuf buf (s2.slots idx).toNat),
            by unfold evalIRStmt; dsimp only; rw [← hsl idx hro]; simp [hk],
            fun s hs => by by_cases hsd : s = d <;> simp [IRState.setSlot, hsd, hsl s hs, hrb], hi, ho, hsc, he⟩
        · cases h
      · intro _ h; unfold evalIRStmt at h; dsimp only at h; split at h <;> cases h
  | .storeWord buf idx val, hro, s1, s2, ⟨hsl, hi, ho, hsc, he⟩ => by
      simp only [readsOnly, Bool.and_eq_true] at hro
      constructor
      · intro s1' h; unfold evalIRStmt at h; dsimp only at h
        split at h
        · rename_i hk; cases h
          cases buf with
          | outBuf =>
              exact ⟨s2.writeBuf .outBuf (s2.slots idx).toNat (s2.slots val),
                by unfold evalIRStmt; dsimp only; rw [← hsl idx hro.1]; simp [hk],
                hsl, hi, by simp [IRState.writeBuf, ho, hsl idx hro.1, hsl val hro.2], hsc, he⟩
          | scratchBuf =>
              exact ⟨s2.writeBuf .scratchBuf (s2.slots idx).toNat (s2.slots val),
                by unfold evalIRStmt; dsimp only; rw [← hsl idx hro.1]; simp [hk],
                hsl, hi, ho, by simp [IRState.writeBuf, hsc, hsl idx hro.1, hsl val hro.2], he⟩
        · cases h
      · intro _ h; unfold evalIRStmt at h; dsimp only at h; split at h <;> cases h
  | .emitEffect t a0 a1 a2, hro, s1, s2, ⟨hsl, hi, ho, hsc, he⟩ => by
      simp only [readsOnly, Bool.and_eq_true] at hro
      constructor
      · intro s1' h; unfold evalIRStmt at h; dsimp only at h
        split at h
        · rename_i hlt; cases h
          exact ⟨s2.pushEffect { tag := s2.slots t, arg0 := s2.slots a0, arg1 := s2.slots a1, arg2 := s2.slots a2 },
            by unfold evalIRStmt; dsimp only; rw [← he]; simp [hlt],
            hsl, hi, ho, hsc, by simp [IRState.pushEffect, he, hsl t hro.1.1.1, hsl a0 hro.1.1.2, hsl a1 hro.1.2, hsl a2 hro.2]⟩
        · cases h
      · intro _ h; unfold evalIRStmt at h; dsimp only at h; split at h <;> cases h
  | .ifThenElse c t e, hro, s1, s2, hrel => by
      simp only [readsOnly, Bool.and_eq_true] at hro
      constructor
      · intro s1' h; unfold evalIRStmt at h
        cases hq : (s1.slots c != 0#64) with
        | true =>
            simp only [hq, ↓reduceIte] at h
            obtain ⟨s2', ht2, hr'⟩ := (evalIRStmt_readsOnly keep t hro.1.2 s1 s2 hrel).1 s1' h
            exact ⟨s2', by unfold evalIRStmt; simp [← hrel.1 c hro.1.1, hq, ht2], hr'⟩
        | false =>
            simp only [hq, Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨s2', he2, hr'⟩ := (evalIRStmt_readsOnly keep e hro.2 s1 s2 hrel).1 s1' h
            exact ⟨s2', by unfold evalIRStmt; simp [← hrel.1 c hro.1.1, hq, he2], hr'⟩
      · intro r1 h; unfold evalIRStmt at h
        cases hq : (s1.slots c != 0#64) with
        | true =>
            simp only [hq, ↓reduceIte] at h
            obtain ⟨r2, ht2, hst, hrep, hr'⟩ := (evalIRStmt_readsOnly keep t hro.1.2 s1 s2 hrel).2 r1 h
            exact ⟨r2, by unfold evalIRStmt; simp [← hrel.1 c hro.1.1, hq, ht2], hst, hrep, hr'⟩
        | false =>
            simp only [hq, Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨r2, he2, hst, hrep, hr'⟩ := (evalIRStmt_readsOnly keep e hro.2 s1 s2 hrel).2 r1 h
            exact ⟨r2, by unfold evalIRStmt; simp [← hrel.1 c hro.1.1, hq, he2], hst, hrep, hr'⟩
  | .whileLoop b c body, hro, s1, s2, hrel => by
      simp only [readsOnly, Bool.and_eq_true] at hro
      exact evalWhileFuel_readsOnly keep body (evalIRStmt_readsOnly keep body hro.2) b c hro.1 s1 s2 hrel
  | .returnOk v, hro, s1, s2, hrel =>
      ⟨fun _ h => (by cases h), fun _ h => (by cases h; exact ⟨_, rfl, rfl, hrel.1 v hro, hrel⟩)⟩
  | .returnReject e, hro, s1, s2, hrel =>
      ⟨fun _ h => (by cases h), fun _ h => (by cases h; exact ⟨_, rfl, rfl, hrel.1 e hro, hrel⟩)⟩

private noncomputable def nw1 : IRStmt → Bool
  | .nop => true
  | .seq a b => nw1 a && nw1 b
  | .assignConst d _ => d != 1
  | .assignMov d _ => d != 1
  | .assignBinOp d _ _ _ => d != 1
  | .select d _ _ _ => d != 1
  | .loadWord d _ _ => d != 1
  | .ifThenElse _ t e => nw1 t && nw1 e
  | .whileLoop _ _ b => nw1 b
  | _ => true

private theorem evalIRStmt_nw1 :
    ∀ (s : IRStmt), nw1 s = true → ∀ st0 st', evalIRStmt .machine s st0 = .cont st' → st'.slots 1 = st0.slots 1
  | .nop, _, _, _, h => by cases h; rfl
  | .seq a b, hn, st0, st', h => by
      simp only [nw1, Bool.and_eq_true] at hn; unfold evalIRStmt at h
      cases ha : evalIRStmt .machine a st0 with
      | fault => simp [ha] at h
      | halted _ => simp [ha] at h
      | cont sm => simp only [ha] at h; exact (evalIRStmt_nw1 b hn.2 sm st' h).trans (evalIRStmt_nw1 a hn.1 st0 sm ha)
  | .assignConst d _, hn, _, _, h => by
      cases h
      have hd : (1 : Slot) ≠ d := by intro e; subst e; simp [nw1] at hn
      simp [IRState.setSlot, hd]
  | .assignMov d _, hn, _, _, h => by
      cases h
      have hd : (1 : Slot) ≠ d := by intro e; subst e; simp [nw1] at hn
      simp [IRState.setSlot, hd]
  | .assignBinOp d _ _ _, hn, _, _, h => by
      unfold evalIRStmt at h; split at h
      · cases h
        have hd : (1 : Slot) ≠ d := by intro e; subst e; simp [nw1] at hn
        simp [IRState.setSlot, hd]
      · cases h
  | .select d _ _ _, hn, _, _, h => by
      cases h
      have hd : (1 : Slot) ≠ d := by intro e; subst e; simp [nw1] at hn
      simp [IRState.setSlot, hd]
  | .loadWord d _ _, hn, _, _, h => by
      unfold evalIRStmt at h; dsimp only at h; split at h
      · cases h
        have hd : (1 : Slot) ≠ d := by intro e; subst e; simp [nw1] at hn
        simp [IRState.setSlot, hd]
      · cases h
  | .storeWord buf _ _, _, _, _, h => by
      unfold evalIRStmt at h; dsimp only at h; split at h
      · cases h; cases buf <;> rfl
      · cases h
  | .emitEffect _ _ _ _, _, _, _, h => by
      unfold evalIRStmt at h; dsimp only at h; split at h
      · cases h; rfl
      · cases h
  | .ifThenElse _ t e, hn, st0, st', h => by
      simp only [nw1, Bool.and_eq_true] at hn; unfold evalIRStmt at h
      split at h
      · exact evalIRStmt_nw1 t hn.1 st0 st' h
      · exact evalIRStmt_nw1 e hn.2 st0 st' h
  | .whileLoop b c bd, hn, st0, st', h => by
      simp only [nw1] at hn
      have hg : ∀ f sa sb, evalWhileFuel (evalIRStmt .machine bd) f c sa = .cont sb → sb.slots 1 = sa.slots 1 := by
        intro f; induction f with
        | zero => intro sa sb hw; unfold evalWhileFuel at hw; split at hw <;> cases hw; rfl
        | succ f ihf =>
            intro sa sb hw; unfold evalWhileFuel at hw; split at hw
            · cases hb : evalIRStmt .machine bd sa with
              | fault => simp [hb] at hw
              | halted _ => simp [hb] at hw
              | cont sm => simp only [hb] at hw; exact (ihf sm sb hw).trans (evalIRStmt_nw1 bd hn sa sm hb)
            · cases hw; rfl
      exact hg b st0 st' h
  | .returnOk _, _, _, _, h => by cases h
  | .returnReject _, _, _, _, h => by cases h

private theorem evalIRStmt_noRet_ne_halted :
    ∀ (s : IRStmt), noReturns s = true → ∀ st0 r0, evalIRStmt .machine s st0 ≠ .halted r0
  | .nop, _, _, _, h => by cases h
  | .seq a b, hn, st0, r0, h => by
      simp only [noReturns, Bool.and_eq_true] at hn; unfold evalIRStmt at h
      cases ha : evalIRStmt .machine a st0 with
      | fault => simp [ha] at h
      | halted r1 => exact evalIRStmt_noRet_ne_halted a hn.1 st0 r1 ha
      | cont st1 => simp only [ha] at h; exact evalIRStmt_noRet_ne_halted b hn.2 st1 r0 h
  | .assignConst _ _, _, _, _, h => by cases h
  | .assignMov _ _, _, _, _, h => by cases h
  | .assignBinOp _ _ _ _, _, _, _, h => by unfold evalIRStmt at h; split at h <;> cases h
  | .select _ _ _ _, _, _, _, h => by cases h
  | .loadWord _ _ _, _, _, _, h => by unfold evalIRStmt at h; dsimp only at h; split at h <;> cases h
  | .storeWord _ _ _, _, _, _, h => by unfold evalIRStmt at h; dsimp only at h; split at h <;> cases h
  | .emitEffect _ _ _ _, _, _, _, h => by unfold evalIRStmt at h; dsimp only at h; split at h <;> cases h
  | .ifThenElse _ t e, hn, st0, r0, h => by
      simp only [noReturns, Bool.and_eq_true] at hn; unfold evalIRStmt at h
      split at h
      · exact evalIRStmt_noRet_ne_halted t hn.1 st0 r0 h
      · exact evalIRStmt_noRet_ne_halted e hn.2 st0 r0 h
  | .whileLoop b c bd, hn, st0, r0, h => by
      simp only [noReturns] at hn
      have hg : ∀ f st1, evalWhileFuel (evalIRStmt .machine bd) f c st1 ≠ .halted r0 := by
        intro f; induction f with
        | zero => intro _ hw; unfold evalWhileFuel at hw; split at hw <;> cases hw
        | succ f ihf =>
            intro st1 hw; unfold evalWhileFuel at hw; split at hw
            · cases hb : evalIRStmt .machine bd st1 with
              | fault => simp [hb] at hw
              | halted r1 => exact evalIRStmt_noRet_ne_halted bd hn st1 r1 hb
              | cont st2 => simp only [hb] at hw; exact ihf st2 hw
            · cases hw
      exact hg b st0 h
  | .returnOk _, hn, _, _, _ => by cases hn
  | .returnReject _, hn, _, _, _ => by cases hn

private theorem seatsSorted_unused_args_reserve (mask a0 a1 a2 : Word) {res : IRResult}
    (heval : evalIRProg seatsSortedSetInterchangeIR (IRInput.ofMachine [mask] 0#64 0#64 0#64 0#64) = some res) :
    evalIRProg seatsSortedSetInterchangeIR (IRInput.ofMachine [mask] 0#64 a0 a1 a2) = some res := by
  let keep : Slot → Bool := fun s => s != 2 && s != 3 && s != 4
  have hDecRo : readsOnly keep decodeMaskToSortedStmt = true := by decide
  have hResRo : readsOnly keep resBranchDef = true := by decide
  have hDecNoRet : noReturns decodeMaskToSortedStmt = true := by decide
  have hDecNw1 : nw1 decodeMaskToSortedStmt = true := by decide
  have hInitRel : RelKeep keep (initIRState (IRInput.ofMachine [mask] 0#64 0#64 0#64 0#64))
                               (initIRState (IRInput.ofMachine [mask] 0#64 a0 a1 a2)) :=
    ⟨fun s hs => by
       have h2 : s ≠ 2 := by intro h; subst h; simp [keep] at hs
       have h3 : s ≠ 3 := by intro h; subst h; simp [keep] at hs
       have h4 : s ≠ 4 := by intro h; subst h; simp [keep] at hs
       simp only [initIRState, IRInput.ofMachine]
       rcases s with _ | _ | _ | _ | _ | s' <;> simp_all,
     rfl, rfl, rfl, rfl⟩
  have hDec1 := evalIRStmt_readsOnly keep decodeMaskToSortedStmt hDecRo _ _ hInitRel
  unfold evalIRProg at heval ⊢; dsimp only at heval ⊢
  rw [show seatsSortedSetInterchangeIR.mode = .machine from rfl] at heval ⊢
  rw [show seatsSortedSetInterchangeIR.body = .seq decodeMaskToSortedStmt remBodyDef from rfl] at heval ⊢
  rw [evalIRStmt_seq] at heval ⊢
  cases hd1 : evalIRStmt .machine decodeMaskToSortedStmt (initIRState (IRInput.ofMachine [mask] 0#64 0#64 0#64 0#64)) with
  | fault => simp [hd1] at heval
  | halted r0 => exact absurd hd1 (evalIRStmt_noRet_ne_halted decodeMaskToSortedStmt hDecNoRet _ _)
  | cont st1 =>
      simp only [hd1] at heval
      obtain ⟨st2, hd2, hrDec⟩ := hDec1.1 st1 hd1
      rw [hd2]; dsimp only
      have hs1Zero : st1.slots 1 = 0#64 := evalIRStmt_nw1 decodeMaskToSortedStmt hDecNw1 _ _ hd1
      have hs2Zero : st2.slots 1 = 0#64 := (hrDec.1 1 rfl).symm.trans hs1Zero
      have hStepRem : ∀ (st : IRState), st.slots 1 = 0#64 →
          evalIRStmt .machine remBodyDef st =
          evalIRStmt .machine resBranchDef
            (((((st.setSlot 5 0#64).setSlot 6 1#64).setSlot 8 64#64).setSlot 7 (st.scratchMem 0)).setSlot 15 1#64) := by
        intro st h1z
        rw [h_remBody_split]
        simp only [evalIRStmt_seq, evalIRStmt_assignConst]
        rw [evalIRStmt_loadWord_ok _ _ _ _ _ (by simp; decide)]
        dsimp only
        rw [show ((((st.setSlot 5 0#64).setSlot 6 1#64).setSlot 8 64#64).readBuf .scratchBuf
            ((((st.setSlot 5 0#64).setSlot 6 1#64).setSlot 8 64#64).slots 5).toNat) = st.scratchMem 0 from rfl]
        rw [evalIRStmt_assignBinOp_some _ _ _ _ _ _ (by simp [evalIRBinOp, h1z]; rfl)]
        dsimp only
        exact evalIRStmt_ifThenElse_true _ _ _ _ _ (by simp)
      let p1 := ((((st1.setSlot 5 0#64).setSlot 6 1#64).setSlot 8 64#64).setSlot 7 (st1.scratchMem 0)).setSlot 15 1#64
      let p2 := ((((st2.setSlot 5 0#64).setSlot 6 1#64).setSlot 8 64#64).setSlot 7 (st2.scratchMem 0)).setSlot 15 1#64
      have hr1 : evalIRStmt .machine remBodyDef st1 = evalIRStmt .machine resBranchDef p1 := hStepRem st1 hs1Zero
      have hr2s : evalIRStmt .machine remBodyDef st2 = evalIRStmt .machine resBranchDef p2 := hStepRem st2 hs2Zero
      rw [hr1] at heval
      rw [hr2s]
      have hrPre : RelKeep keep p1 p2 :=
        ⟨fun s hs => by
           by_cases h15 : s = 15; · subst h15; rfl
           by_cases h7 : s = 7; · subst h7; simp [p1, p2, IRState.setSlot, hrDec.2.2.2.1]
           by_cases h8 : s = 8; · subst h8; rfl
           by_cases h6 : s = 6; · subst h6; rfl
           by_cases h5 : s = 5; · subst h5; rfl
           simp [p1, p2, IRState.setSlot, h15, h7, h8, h6, h5, hrDec.1 s hs],
         hrDec.2.1, hrDec.2.2.1, hrDec.2.2.2.1, hrDec.2.2.2.2⟩
      have hsim := evalIRStmt_readsOnly keep resBranchDef hResRo p1 p2 hrPre
      cases h : evalIRStmt .machine resBranchDef p1 with
      | fault => simp [h] at heval
      | cont sc1 =>
          simp only [h, Option.some.injEq] at heval; subst heval
          obtain ⟨sc2, h2, hr2⟩ := hsim.1 sc1 h
          rw [h2]; congr 1; simp [readIROutWords, hr2.2.2.1, hr2.2.2.2.2]
      | halted r1 =>
          simp only [h, Option.some.injEq] at heval; subst heval
          obtain ⟨r2, h2, hst, hrep, hr2⟩ := hsim.2 r1 h
          rw [h2]; congr 1; simp [hst, hrep, readIROutWords, hr2.2.2.1, hr2.2.2.2.2]

private theorem seatsSorted_unused_args_release (mask seat a1 a2 : Word) {res : IRResult}
    (heval : evalIRProg seatsSortedSetInterchangeIR (IRInput.ofMachine [mask] 1#64 seat 0#64 0#64) = some res) :
    evalIRProg seatsSortedSetInterchangeIR (IRInput.ofMachine [mask] 1#64 seat a1 a2) = some res := by
  let keep : Slot → Bool := fun s => s != 3 && s != 4
  have hro : readsOnly keep seatsSortedSetInterchangeIR.body = true := by decide
  have hrel : RelKeep keep (initIRState (IRInput.ofMachine [mask] 1#64 seat 0#64 0#64))
                           (initIRState (IRInput.ofMachine [mask] 1#64 seat a1 a2)) :=
    ⟨fun s hs => by
       have h3 : s ≠ 3 := by intro h; subst h; simp [keep] at hs
       have h4 : s ≠ 4 := by intro h; subst h; simp [keep] at hs
       simp only [initIRState, IRInput.ofMachine]
       rcases s with _ | _ | _ | _ | _ | s' <;> simp_all,
     rfl, rfl, rfl, rfl⟩
  unfold evalIRProg at heval ⊢; dsimp only at heval ⊢
  rw [show seatsSortedSetInterchangeIR.mode = .machine from rfl] at heval ⊢
  have hsim := evalIRStmt_readsOnly keep seatsSortedSetInterchangeIR.body hro _ _ hrel
  cases h : evalIRStmt .machine seatsSortedSetInterchangeIR.body (initIRState (IRInput.ofMachine [mask] 1#64 seat 0#64 0#64)) with
  | fault => simp [h] at heval
  | cont st1 =>
      simp only [h, Option.some.injEq] at heval; subst heval
      obtain ⟨st2, h2, hr2⟩ := hsim.1 st1 h
      rw [h2]; congr 1; simp [readIROutWords, hr2.2.2.1, hr2.2.2.2.2]
  | halted r1 =>
      simp only [h, Option.some.injEq] at heval; subst heval
      obtain ⟨r2, h2, hst, hrep, hr2⟩ := hsim.2 r1 h
      rw [h2]; congr 1; simp [hst, hrep, readIROutWords, hr2.2.2.1, hr2.2.2.2.2]

private theorem ofNat64_toNat_eq (w : Word) : BitVec.ofNat 64 w.toNat = w :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt w.isLt])

private theorem nat_shr_mod2 (w : Word) (k : Nat) :
    (w.toNat >>> k) % 2 = if w.getLsbD k then 1 else 0 := by
  have hget : w.getLsbD k = ((w.toNat >>> k) % 2 == 1) := by
    change Nat.testBit w.toNat k = _; simp [Nat.testBit]
  rw [hget]
  have hlt : (w.toNat >>> k) % 2 < 2 := Nat.mod_lt _ (by decide)
  cases h : (w.toNat >>> k) % 2 with
  | zero => simp
  | succ n =>
      have : n = 0 := by omega
      subst this; simp

private theorem nat_or_shl1 (mask : Word) (k : Nat) :
    mask.toNat ||| (1 <<< k) % 18446744073709551616 = (mask ||| (1#64 <<< k)).toNat := by
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft]; rfl

private theorem nat_xor_shl1 (mask : Word) (k : Nat) :
    mask.toNat ^^^ (1 <<< k) % 18446744073709551616 = (mask ^^^ (1#64 <<< k)).toNat := by
  rw [BitVec.toNat_xor, BitVec.toNat_shiftLeft]; rfl

private theorem bitsetDenotes_inj (a b : Word) (h : bitsetDenotes a = bitsetDenotes b) : a = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  exact congrFun h ⟨i, hi⟩

private theorem testBit_pow_sub_one : ∀ (k j : Nat), Nat.testBit (2 ^ k - 1) j = decide (j < k)
  | 0, j => by simp
  | k + 1, 0 => by
      have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
      simp only [Nat.testBit_zero, Nat.pow_succ, decide_eq_true (Nat.zero_lt_succ k)]
      have : (2 ^ k * 2 - 1) % 2 = 1 := by omega
      simp [this]
  | k + 1, j + 1 => by
      have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
      rw [Nat.testBit_succ]
      have hdiv : (2 ^ (k + 1) - 1) / 2 = 2 ^ k - 1 := by rw [Nat.pow_succ]; omega
      rw [hdiv, testBit_pow_sub_one k j]
      simp [Nat.succ_lt_succ_iff]

private theorem getLsbD_allOnes (k : Nat) (hk : k < 64) :
    (0xffffffffffffffff#64 : Word).getLsbD k = true := by
  change Nat.testBit (2 ^ 64 - 1) k = true
  rw [testBit_pow_sub_one 64 k, decide_eq_true hk]

private theorem bitset_hasFree_iff_ne_max (mask : Word) :
    (bitsetDenotes mask).hasFree ↔ mask.toNat ≠ 18446744073709551615 := by
  have hmax : (0xffffffffffffffff#64 : Word).toNat = 18446744073709551615 := rfl
  constructor
  · rintro ⟨k, hk⟩ heq
    have hm : mask = 0xffffffffffffffff#64 := BitVec.eq_of_toNat_eq (by rw [heq, hmax])
    subst hm; unfold bitsetDenotes at hk; rw [getLsbD_allOnes k.val k.isLt] at hk; cases hk
  · intro hne
    have hm : mask ≠ 0xffffffffffffffff#64 := fun heq => hne (by rw [heq, hmax])
    have hex : ∃ i : Fin 64, mask.getLsbD i.val ≠ true :=
      Classical.byContradiction fun hall => by
        apply hm
        apply BitVec.eq_of_getLsbD_eq
        intro j hj
        rw [getLsbD_allOnes j hj]
        exact Classical.byContradiction fun hdj => hall ⟨⟨j, hj⟩, hdj⟩
    rcases hex with ⟨i, hi⟩
    cases hmv : mask.getLsbD i.val with
    | true => exact absurd hmv hi
    | false => exact ⟨i, hmv⟩

private theorem getLsbD_one_ne_zero (j : Nat) (hj : j ≠ 0) : (1#64 : Word).getLsbD j = false := by
  cases j with
  | zero => exact absurd rfl hj
  | succ k => simp [BitVec.getLsbD_ofNat, Nat.testBit_succ]

private theorem bitset_insert_eq_or (mask : Word) (r : Seat) :
    bitsetDenotes (mask ||| (1#64 <<< r.val)) = (bitsetDenotes mask).insert r := by
  funext s; unfold bitsetDenotes SeatSet.insert
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  by_cases hsr : s = r
  · subst hsr; simp [s.isLt]
  · have hne : s.val ≠ r.val := fun h => hsr (Fin.ext h)
    by_cases hlt : s.val < r.val
    · simp [hsr, hlt]
    · have hpos : s.val - r.val ≠ 0 := by omega
      simp [hsr, hlt, getLsbD_one_ne_zero (s.val - r.val) hpos]

private theorem bitset_erase_eq (mask : Word) (s : Seat) :
    bitsetDenotes (if mask.getLsbD s.val then mask ^^^ (1#64 <<< s.val) else mask) =
    (bitsetDenotes mask).erase s := by
  funext k; unfold bitsetDenotes SeatSet.erase
  by_cases hks : k = s
  · subst hks
    cases hm : mask.getLsbD k.val with
    | true => simp [hm, k.isLt]
    | false => simp only [↓reduceIte]; exact hm
  · have hne : k.val ≠ s.val := fun h => hks (Fin.ext h)
    cases hm : mask.getLsbD s.val with
    | false => simp [hks]
    | true =>
        simp only [↓reduceIte, hks, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft]
        by_cases hlt : k.val < s.val
        · simp [hlt]
        · have hpos : k.val - s.val ≠ 0 := by omega
          simp [hlt, getLsbD_one_ne_zero (k.val - s.val) hpos]

private theorem eval_reserve_ensure (mask newMask : Word) (r : Seat)
    (hMin : (bitsetDenotes mask).isMinFree r)
    (hNew : newMask = mask ||| (1#64 <<< r.val)) :
    let oldE := [("taken", .u64 mask.toNat)]
    let nextE := [("taken", .u64 newMask.toNat)]
    let curE := envBind oldE "result" (.u64 r.val)
    evalProp oldE curE nextE reserveHandler.ensure := by
  intro oldE nextE curE
  have hrLt : r.val < 64 := r.isLt
  have hBitR : (mask.toNat >>> r.val) % 2 = 0 := by
    rw [nat_shr_mod2, show mask.getLsbD r.val = false from hMin.1]; rfl
  have hOrEq : mask.toNat ||| (1 <<< r.val) % 18446744073709551616 = newMask.toNat := by
    rw [nat_or_shl1, ← hNew]
  have hCapR : (decide (r.val > CANON_MAX_LIST_LEN)) = false := by
    unfold CANON_MAX_LIST_LEN; exact decide_eq_false (by omega)
  have h0R : u64InRange 0 = true := by decide
  have h1R : u64InRange 1 = true := by decide
  have h64R : u64InRange 64 = true := by decide
  have hForall : WrelaCore.Core.Canonical.evalExpr 253 oldE curE nextE
      (.quant .forallQ "j" (.u64Lit 0) (.var "result")
        (.binOp .eq (.binOp .bitAnd (.binOp .shr (.old "taken") (.var "j")) (.u64Lit 1)) (.u64Lit 1))) =
      some (.bool true) := by
    have hLoE : WrelaCore.Core.Canonical.evalExpr 252 oldE curE nextE (.u64Lit 0) = some (.u64 0) := rfl
    have hHiE : WrelaCore.Core.Canonical.evalExpr 252 oldE curE nextE (.var "result") = some (.u64 r.val) := rfl
    unfold WrelaCore.Core.Canonical.evalExpr; dsimp only
    rw [hLoE, hHiE]
    simp only [Nat.sub_zero, hCapR, Bool.false_eq_true, ↓reduceIte,
               Nat.not_lt_zero, decide_false, Bool.false_or]
    rw [show (List.range r.val).map (fun d => 0 + d) = List.range r.val from by simp [Nat.zero_add]]
    suffices hF : ∀ ks : List Nat, (∀ k ∈ ks, k < r.val) →
        ks.foldlM (fun acc k =>
          if !acc then some false
          else match WrelaCore.Core.Canonical.evalExpr 252 oldE (envBind curE "j" (.u64 k)) nextE
              (.binOp .eq (.binOp .bitAnd (.binOp .shr (.old "taken") (.var "j")) (.u64Lit 1)) (.u64Lit 1)) with
            | some (.bool b) => some b
            | _ => none) true = some true by
      exact congrArg (Option.map CanonVal.bool) (hF (List.range r.val) (fun k hk => List.mem_range.mp hk))
    intro ks hks
    induction ks with
    | nil => rfl
    | cons k rest ih =>
      have hk : k < r.val := hks k (List.Mem.head _)
      have hk64 : k < 64 := by omega
      have hBitK : (mask.toNat >>> k) % 2 = 1 := by
        rw [nat_shr_mod2, show mask.getLsbD k = true from hMin.2 ⟨k, hk64⟩ hk]; rfl
      have hStep : WrelaCore.Core.Canonical.evalExpr 252 oldE (envBind curE "j" (.u64 k)) nextE
          (.binOp .eq (.binOp .bitAnd (.binOp .shr (.old "taken") (.var "j")) (.u64Lit 1)) (.u64Lit 1)) =
          some (.bool true) := by
        simp [oldE, curE, envBind, envLookup, WrelaCore.Core.Canonical.evalExpr, evalBinOp,
              evalValEq, h1R, hk64, hBitK]
      simp only [List.foldlM_cons, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hStep,
                 Option.bind_eq_bind, Option.bind_some]
      exact ih (fun x hx => hks x (List.Mem.tail _ hx))
  have hStepAnd : ∀ (f : Nat) (e1 e2 : CanonExpr),
      WrelaCore.Core.Canonical.evalExpr f oldE curE nextE e1 = some (.bool true) →
      WrelaCore.Core.Canonical.evalExpr f oldE curE nextE e2 = some (.bool true) →
      WrelaCore.Core.Canonical.evalExpr (f + 1) oldE curE nextE (.binOp .and e1 e2) = some (.bool true) := by
    intro f e1 e2 h1 h2; simp only [WrelaCore.Core.Canonical.evalExpr, h1, h2, evalBinOp]; rfl
  unfold evalProp reserveHandler
  rw [show CANON_EVAL_FUEL = 256 from rfl]
  refine hStepAnd 255 _ _ ?_ (hStepAnd 254 _ _ ?_ (hStepAnd 253 _ _ hForall ?_))
  · simp [curE, envBind, envLookup, WrelaCore.Core.Canonical.evalExpr, evalBinOp, h64R, hrLt]
  · simp [oldE, curE, envBind, envLookup, WrelaCore.Core.Canonical.evalExpr, evalBinOp, evalValEq, h0R, h1R, hBitR]
  · simp [oldE, nextE, curE, envBind, envLookup, WrelaCore.Core.Canonical.evalExpr, evalBinOp, evalValEq, h1R, hOrEq]

private theorem eval_release_ensure (mask newMask : Word) (s : Seat)
    (hNew : newMask = if mask.getLsbD s.val then mask ^^^ (1#64 <<< s.val) else mask) :
    let oldE := [("taken", .u64 mask.toNat)]
    let nextE := [("taken", .u64 newMask.toNat)]
    let curE := envBind ([("seat", .u64 s.val)] ++ oldE) "result" (.u64 0)
    evalProp oldE curE nextE releaseHandler.ensure := by
  intro oldE nextE curE
  have hBitS := nat_shr_mod2 mask s.val
  have h0R : u64InRange 0 = true := by decide
  have h1R : u64InRange 1 = true := by decide
  unfold evalProp releaseHandler
  rw [show CANON_EVAL_FUEL = 256 from rfl]
  cases hm : mask.getLsbD s.val with
  | true =>
      rw [hm] at hBitS hNew
      simp only [↓reduceIte] at hBitS hNew
      have hXorEq : mask.toNat ^^^ (1 <<< s.val) % 18446744073709551616 = newMask.toNat := by
        rw [nat_xor_shl1, ← hNew]
      simp [oldE, nextE, curE, envBind, envLookup, WrelaCore.Core.Canonical.evalExpr,
            evalBinOp, evalValEq, h0R, h1R, hBitS, hXorEq]
  | false =>
      rw [hm] at hBitS hNew
      simp only [Bool.false_eq_true, ↓reduceIte] at hBitS hNew
      subst hNew
      simp [oldE, nextE, curE, envBind, envLookup, WrelaCore.Core.Canonical.evalExpr,
            evalBinOp, evalValEq, h0R, h1R, hBitS]

theorem candidate_total_correct_aux :
    WrelaCore.Core.Canonical.TotalCorrectRv64 WrelaCore.Constitution.standardFrame
      canonicalBehavior candidateWords candidateCostBound := by
  rw [candidateWords_eq_compiled]
  refine ⟨⟨by decide, by decide, by decide, by decide⟩,
    Nat.le_trans rv64CanonSeatsSortedSetWords_headroom (by decide),
    by decide, by decide, ?_, ?_⟩
  · intro h hh; simp at hh
    rcases hh with rfl | rfl
    · exact ⟨by decide, fun p hp => (by cases hp), fun ec hec => (by cases hec)⟩
    · exact ⟨by decide, fun p hp => (by simp at hp; subst hp; rfl), fun ec hec => (by cases hec)⟩
  · intro st hIdx hh a0 a1 a2 entropyTape seedOpstTape
    dsimp only
    intro hStLen _ hDom
    rcases st with _ | ⟨mask, rest⟩
    · simp at hStLen
    · cases rest with
      | cons _ _ => simp at hStLen
      | nil =>
        rcases (show hIdx = 0 ∨ hIdx = 1 by simp at hh; omega) with rfl | rfl
        · -- Handler 0: reserve()
          obtain ⟨res, heval0, hStepA, _⟩ := seatsSortedSetInterchangeIR_eval_spec mask .reserve
          have heval := seatsSorted_unused_args_reserve mask a0 a1 a2 heval0
          obtain ⟨steps, ms', _, _, _, _, hStepN, hPc, ⟨hx10, hx11, hx12⟩, hOutW, _, hEffBnd, _, hCost⟩ :=
            compileIRToRv64Canon_simulates_unobs seatsSortedSetInterchangeIR seatsSortedSetInterchangeIR_wf
              (Nat.le_trans rv64CanonSeatsSortedSetWords_headroom (by decide))
              (IRInput.ofMachine [mask] 0#64 a0 a1 a2)
              (by unfold IRInput.ofMachine MAX_ARRAY_LEN; simp) rfl
              heval entropyTape seedOpstTape 1
          have hOutLen : res.outWords.length = 1 := by
            unfold evalIRProg at heval0; dsimp only at heval0
            split at heval0
            · cases heval0; rfl
            · cases heval0; rfl
            · cases heval0
          have hOutWord : readOutWordsAt standardFrame.outBase ms'.mem 1 = [res.outWords.getD 0 0#64] := by
            change readOutWords ms'.mem seatsSortedSetInterchangeIR.outWords = _
            rw [hOutW]
            rcases hOW : res.outWords with _ | ⟨w0, restW⟩
            · rw [hOW] at hOutLen; cases hOutLen
            · cases restW with
              | nil => rfl
              | cons _ _ => rw [hOW] at hOutLen; cases hOutLen
          have hx12Nat : (ms'.getReg .x12).toNat = res.effects.length := by
            rw [hx12, bv64_toNat_ofNat_lt (by unfold MAX_EFFECTS at hEffBnd; omega)]
          rcases hStepA with ⟨r, hMin, hDenNew, hDecOk, hEffNil⟩ | ⟨hNoFree, hDenSame, hDecRej, hEffNil⟩
          · -- Reserve accepted
            have hResSt : res.status = 1#64 ∧ res.reply = BitVec.ofNat 64 r.val := by
              unfold decodeSeatsOutcome at hDecOk
              by_cases h1 : res.status = 1#64
              · simp [h1] at hDecOk; exact ⟨h1, hDecOk⟩
              · simp [h1] at hDecOk
            have hx10z : ms'.getReg .x10 = 0#64 := by rw [hx10, hResSt.1]; rfl
            have hx11r : (ms'.getReg .x11).toNat = r.val := by
              rw [hx11, hResSt.2, bv64_toNat_ofNat_lt (by have := r.isLt; omega)]
            have hNewMask : res.outWords.getD 0 0#64 = mask ||| (1#64 <<< r.val) :=
              bitsetDenotes_inj _ _ (hDenNew.trans (bitset_insert_eq_or mask r).symm)
            have hNeMax : mask.toNat ≠ 18446744073709551615 :=
              (bitset_hasFree_iff_ne_max mask).mp ⟨r, hMin.1⟩
            have hAccP : evalProp [("taken", .u64 mask.toNat)] ([] ++ [("taken", .u64 mask.toNat)])
                [("taken", .u64 mask.toNat)] reserveHandler.accept := by
              have hMaxR : u64InRange 18446744073709551615 = true := by decide
              unfold evalProp reserveHandler; rw [show CANON_EVAL_FUEL = 256 from rfl]
              simp [WrelaCore.Core.Canonical.evalExpr, envLookup, evalBinOp, evalValEq, hMaxR, hNeMax]
            refine ⟨steps, ms', [], hStepN, hPc, hCost, by rw [hx12Nat, hEffNil]; decide,
              by rw [hx12Nat, hEffNil]; rfl,
              fun invE hm => by simp at hm; subst hm; rfl, ?_⟩
            dsimp only [List.length]
            rw [hOutWord]
            simp only [hx10z, beq_self_eq_true, ↓reduceIte, wordToCanonVal, hx11r]
            refine ⟨reserveHandler, by simp [reserveHandler], rfl, [], rfl,
              fun f hf hnc => by simp at hf hnc; subst hf; simp at hnc,
              hAccP,
              rfl, eval_reserve_ensure mask (res.outWords.getD 0 0#64) r hMin hNewMask,
              fun _ hc => by cases hc⟩
          · -- Reserve rejected (full)
            have hResSt : res.status ≠ 1#64 := by
              unfold decodeSeatsOutcome at hDecRej; intro h1; simp [h1] at hDecRej
            have hx10one : ms'.getReg .x10 = 1#64 := by
              rw [hx10, beq_false_of_ne hResSt]; rfl
            have hSameMask : res.outWords.getD 0 0#64 = mask :=
              bitsetDenotes_inj _ _ hDenSame
            have hEqMax : mask.toNat = 18446744073709551615 :=
              Classical.byContradiction fun hne => hNoFree ((bitset_hasFree_iff_ne_max mask).mpr hne)
            refine ⟨steps, ms', [], hStepN, hPc, hCost, by rw [hx12Nat, hEffNil]; decide,
              by rw [hx12Nat, hEffNil]; rfl,
              fun invE hm => by simp at hm; subst hm; rfl, ?_⟩
            dsimp only [List.length]
            rw [hOutWord, hSameMask]
            simp only [hx10one, show (1#64 == 0#64) = false from rfl, Bool.false_eq_true, ↓reduceIte, wordToCanonVal]
            refine ⟨reserveHandler, by simp [reserveHandler], rfl, [], rfl, fun _ _ _ => rfl, ?_, rfl, rfl⟩
            intro hAcc
            have hMaxR : u64InRange 18446744073709551615 = true := by decide
            unfold evalProp reserveHandler at hAcc; rw [show CANON_EVAL_FUEL = 256 from rfl] at hAcc
            simp [wordsToStateEnv, wordToCanonVal, WrelaCore.Core.Canonical.evalExpr,
                  envLookup, evalBinOp, evalValEq, hMaxR, hEqMax] at hAcc
        · -- Handler 1: release(seat = a0)
          have hSeatLt : a0.toNat < 64 := by
            rcases hDom with ⟨h', hh', hNm, pEnv, hpEnv, hDomE⟩
            simp at hh' hNm
            rcases hh' with rfl | rfl
            · simp at hNm
            · have hpEq : pEnv = [("seat", .u64 a0.toNat)] := by
                simp [bindParams, wordToCanonVal] at hpEnv; exact hpEnv.symm
              subst hpEq
              have h64R : u64InRange 64 = true := by decide
              unfold evalProp at hDomE; rw [show CANON_EVAL_FUEL = 256 from rfl] at hDomE
              simp [wordsToStateEnv, wordToCanonVal, WrelaCore.Core.Canonical.evalExpr,
                    envLookup, evalBinOp, h64R] at hDomE
              exact hDomE
          let seatFin : Seat := ⟨a0.toNat, hSeatLt⟩
          have hSeatBv : BitVec.ofNat 64 seatFin.val = a0 := ofNat64_toNat_eq a0
          obtain ⟨res, heval0, hStepA, _⟩ := seatsSortedSetInterchangeIR_eval_spec mask (.release seatFin)
          rw [hSeatBv] at heval0
          have heval := seatsSorted_unused_args_release mask a0 a1 a2 heval0
          obtain ⟨steps, ms', _, _, _, _, hStepN, hPc, ⟨hx10, hx11, hx12⟩, hOutW, _, hEffBnd, _, hCost⟩ :=
            compileIRToRv64Canon_simulates_unobs seatsSortedSetInterchangeIR seatsSortedSetInterchangeIR_wf
              (Nat.le_trans rv64CanonSeatsSortedSetWords_headroom (by decide))
              (IRInput.ofMachine [mask] 1#64 a0 a1 a2)
              (by unfold IRInput.ofMachine MAX_ARRAY_LEN; simp) rfl
              heval entropyTape seedOpstTape 1
          have hOutLen : res.outWords.length = 1 := by
            unfold evalIRProg at heval0; dsimp only at heval0
            split at heval0
            · cases heval0; rfl
            · cases heval0; rfl
            · cases heval0
          have hOutWord : readOutWordsAt standardFrame.outBase ms'.mem 1 = [res.outWords.getD 0 0#64] := by
            change readOutWords ms'.mem seatsSortedSetInterchangeIR.outWords = _
            rw [hOutW]
            rcases hOW : res.outWords with _ | ⟨w0, restW⟩
            · rw [hOW] at hOutLen; cases hOutLen
            · cases restW with
              | nil => rfl
              | cons _ _ => rw [hOW] at hOutLen; cases hOutLen
          have hx12Nat : (ms'.getReg .x12).toNat = res.effects.length := by
            rw [hx12, bv64_toNat_ofNat_lt (by unfold MAX_EFFECTS at hEffBnd; omega)]
          obtain ⟨hDenNew, hDecOk, hEffNil⟩ := hStepA
          have hResSt : res.status = 1#64 ∧ res.reply = 0#64 := by
            unfold decodeSeatsOutcome at hDecOk
            by_cases h1 : res.status = 1#64
            · simp [h1] at hDecOk; exact ⟨h1, hDecOk⟩
            · simp [h1] at hDecOk
          have hx10z : ms'.getReg .x10 = 0#64 := by rw [hx10, hResSt.1]; rfl
          have hx11z : ms'.getReg .x11 = 0#64 := by rw [hx11, hResSt.2]
          have hNewMask : res.outWords.getD 0 0#64 = if mask.getLsbD seatFin.val then mask ^^^ (1#64 <<< seatFin.val) else mask :=
            bitsetDenotes_inj _ _ (hDenNew.trans (bitset_erase_eq mask seatFin).symm)
          refine ⟨steps, ms', [], hStepN, hPc, hCost, by rw [hx12Nat, hEffNil]; decide,
            by rw [hx12Nat, hEffNil]; rfl,
            fun invE hm => by simp at hm; subst hm; rfl, ?_⟩
          dsimp only [List.length]
          rw [hOutWord]
          simp only [hx10z, beq_self_eq_true, ↓reduceIte, hx11z, wordToCanonVal]
          refine ⟨releaseHandler, by simp [releaseHandler], rfl, [("seat", .u64 a0.toNat)], rfl,
            fun f hf hnc => by simp at hf hnc; subst hf; simp at hnc,
            rfl, rfl, eval_release_ensure mask (res.outWords.getD 0 0#64) seatFin hNewMask,
            fun _ hc => by cases hc⟩

theorem candidate_budget_ok_aux :
    WrelaCore.Core.Canonical.WithinBudgetRv64 canonicalBehavior canonicalDeploy
      candidateWords candidateCostBound 1 1 := by
  refine ⟨rfl, by decide, rfl, by decide, ⟨by decide, by decide, by decide, by decide⟩,
          by rw [candidateWords_length]; decide, by decide, by decide,
          by rw [candidateWords_length]; decide, by decide,
          fun h hh => by simp at hh; rcases hh with rfl | rfl <;> decide, ?_, ?_⟩
  · intro n _ _
    simp [CostBound.totalSteps, CostBound.eval, CostVec.total, AxisBound.eval,
          CanonStepBudget.toAxisBound, ceilDiv, canonicalDeploy, candidate_cost_exact]
  · intro kv hkv; cases hkv

private theorem or_pow_sub_one (k : Nat) (hk : k < 64) :
    (BitVec.ofNat 64 (2 ^ k - 1) ||| (1#64 <<< k)).toNat = 2 ^ (k + 1) - 1 := by
  have h1 : BitVec.ofNat 64 (2 ^ k - 1) ||| (1#64 <<< k) = BitVec.ofNat 64 (2 ^ (k + 1) - 1) := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
               testBit_pow_sub_one]
    by_cases hjk : j = k
    · subst hjk; simp [hj]
    · by_cases hlt : j < k
      · have hlt1 : j < k + 1 := by omega
        simp [hlt, hlt1]
      · have hgt1 : ¬ (j < k + 1) := by omega
        have h1z : Nat.testBit 1 (j - k) = false := by
          cases hjk' : j - k with
          | zero => omega
          | succ m => simp [Nat.testBit_succ]
        simp [hlt, hgt1, hj, h1z]
  rw [h1, bv64_toNat_ofNat_lt]
  have : 2 ^ (k + 1) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
  have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by decide)
  omega

private theorem reachable_full_seats :
    Reachable (toTransitionContract canonicalBehavior) [("taken", .u64 18446744073709551615)] := by
  have hInit : (toTransitionContract canonicalBehavior).init [("taken", .u64 0)] :=
    ⟨rfl, fun sf hsf => by simp at hsf; subst hsf; exact ⟨.u64 0, rfl, rfl⟩⟩
  suffices hStep : ∀ (k : Nat), k ≤ 64 →
      ReachableFrom (toTransitionContract canonicalBehavior)
        [("taken", .u64 0)] [("taken", .u64 (2 ^ k - 1))] by
    exact ⟨[("taken", .u64 0)], hInit, hStep 64 (Nat.le_refl 64)⟩
  intro k
  induction k with
  | zero => intro _; exact ReachableFrom.refl _
  | succ k ih =>
      intro hk
      have hPrev := ih (by omega)
      have hPowLt : 2 ^ k - 1 < 2 ^ 64 := by
        have : 2 ^ k ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega); omega
      let mask : Word := BitVec.ofNat 64 (2 ^ k - 1)
      have hMaskNat : mask.toNat = 2 ^ k - 1 := bv64_toNat_ofNat_lt hPowLt
      have hBitEq : ∀ j, j < 64 → mask.getLsbD j = decide (j < k) := by
        intro j hj; rw [show mask.getLsbD j = (decide (j < 64) && Nat.testBit (2 ^ k - 1) j) from BitVec.getLsbD_ofNat 64 (2 ^ k - 1) j,
                        decide_eq_true hj, Bool.true_and, testBit_pow_sub_one]
      let r : Seat := ⟨k, by omega⟩
      have hMin : (bitsetDenotes mask).isMinFree r :=
        ⟨by unfold bitsetDenotes; rw [hBitEq k (by omega)]; simp,
         fun j hj => by unfold bitsetDenotes; rw [hBitEq j.val j.isLt]; exact decide_eq_true hj⟩
      let nextM : Word := mask ||| (1#64 <<< k)
      have hNextNat : nextM.toNat = 2 ^ (k + 1) - 1 := or_pow_sub_one k (by omega)
      have hNeMax : 2 ^ k - 1 ≠ 18446744073709551615 := by
        have : 2 ^ k ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega); omega
      have hEns := eval_reserve_ensure mask nextM r hMin rfl
      rw [hMaskNat, hNextNat] at hEns
      have hMaxR : u64InRange 18446744073709551615 = true := by decide
      exact ReachableFrom.step (i := ("reserve", [])) (out := .ok (.u64 k)) (effs := []) hPrev
        ⟨reserveHandler, by simp [reserveHandler], rfl, [], rfl, rfl⟩
        ⟨reserveHandler, by simp [reserveHandler], rfl, [], rfl,
          fun f hf hnc => by simp at hf hnc; subst hf; simp at hnc,
          by unfold evalProp reserveHandler; rw [show CANON_EVAL_FUEL = 256 from rfl]
             simp [WrelaCore.Core.Canonical.evalExpr, envLookup, evalBinOp, evalValEq, hMaxR, hNeMax],
          rfl, hEns, fun _ hc => by cases hc⟩

theorem spec_non_vacuous_aux :
    WrelaCore.Core.Canonical.NonVacuous canonicalBehavior := by
  let s0 : CanonEnv := [("taken", .u64 0)]
  let s1 : CanonEnv := [("taken", .u64 1)]
  let sFull : CanonEnv := [("taken", .u64 18446744073709551615)]
  have hInit : (toTransitionContract canonicalBehavior).init s0 :=
    ⟨rfl, fun sf hsf => by simp at hsf; subst hsf; exact ⟨.u64 0, rfl, rfl⟩⟩
  have hReach0 : Reachable (toTransitionContract canonicalBehavior) s0 :=
    ⟨s0, hInit, ReachableFrom.refl s0⟩
  have hDomOk : (toTransitionContract canonicalBehavior).dom s0 ("reserve", []) :=
    ⟨reserveHandler, by simp [reserveHandler], rfl, [], rfl, rfl⟩
  have hAccOk : (toTransitionContract canonicalBehavior).accept s0 ("reserve", []) :=
    ⟨reserveHandler, by simp [reserveHandler], rfl, [], rfl, rfl⟩
  have hStepOk : (toTransitionContract canonicalBehavior).step s0 ("reserve", []) s1 (.ok (.u64 0)) [] :=
    ⟨reserveHandler, by simp [reserveHandler], rfl, [], rfl,
      fun f hf hnc => by simp at hf hnc; subst hf; simp at hnc,
      rfl, rfl, rfl, fun _ hc => by cases hc⟩
  have hDomRej : (toTransitionContract canonicalBehavior).dom sFull ("reserve", []) :=
    ⟨reserveHandler, by simp [reserveHandler], rfl, [], rfl, rfl⟩
  have hNotAccRej : ¬ (toTransitionContract canonicalBehavior).accept sFull ("reserve", []) := by
    rintro ⟨h', hh', hNm, pEnv, hp, hEv⟩
    simp at hh' hNm
    rcases hh' with rfl | rfl
    · have hpEq : pEnv = [] := by simp [bindParams] at hp; exact hp
      subst hpEq; cases hEv
    · simp at hNm
  have hStepRej : (toTransitionContract canonicalBehavior).step sFull ("reserve", []) sFull (.reject (.u64 1)) [] :=
    ⟨reserveHandler, by simp [reserveHandler], rfl, [], rfl, fun _ _ _ => rfl,
      fun hE => (by cases hE), rfl, rfl⟩
  refine ⟨⟨s0, hInit⟩,
    ⟨s0, ("reserve", []), s1, .u64 0, [], hReach0, hDomOk, hAccOk, hStepOk⟩,
    fun _ => ⟨sFull, ("reserve", []), sFull, .u64 1, [],
      reachable_full_seats, hDomRej, hNotAccRej, hStepRej⟩⟩

end IRSeatsSortedSetProof

theorem candidate_total_correct :
  WrelaCore.Core.Canonical.TotalCorrectRv64 WrelaCore.Constitution.standardFrame canonicalBehavior candidateWords candidateCostBound :=
  candidate_total_correct_aux

theorem candidate_budget_ok :
  WrelaCore.Core.Canonical.WithinBudgetRv64 canonicalBehavior canonicalDeploy candidateWords candidateCostBound 1 1 :=
  candidate_budget_ok_aux

theorem spec_non_vacuous :
  WrelaCore.Core.Canonical.NonVacuous canonicalBehavior :=
  spec_non_vacuous_aux
