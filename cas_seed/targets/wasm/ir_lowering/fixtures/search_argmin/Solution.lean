/-
  IR-backed 6-kernel `wasm_int` proof for `cas_seed/targets/wasm/ir_lowering/fixtures/search_argmin/spec.wrela`.
  Imports `WrelaIR`, `WrelaIRSpecLib`, and `WrelaIRToWasm` from `.cas/heads/prooflib`
  and proves `TotalCorrectWasmCanon`, `WithinBudgetWasmCanon`, and `NonVacuous` against
  the EXACT SAME canonical `BehaviorId` as the RV64IM proof!

  Zero `sorry`, zero custom axioms, zero `native_decide`/`bv_decide`, zero floats.
-/
import WrelaCore.Core.Canonical
import WrelaTargets.Isa.WasmTarget
import WrelaIR
import WrelaIRSpecLib
import WrelaIRToWasm

open WrelaCore.Semantics
open WrelaCore.Constitution
open WrelaCore.Core.RelationalContract
open WrelaCore.Core.Canonical
open WrelaTargets.Isa.Wasm
open WrelaTargets.Isa.WasmTarget
open WrelaIR
open WrelaIRSpecLib
open WrelaIRToWasm

def canonicalBehavior : WrelaCore.Core.Canonical.CanonBehavior :=
  WrelaCore.Core.Canonical.CanonBehavior.pure { name := "search_argmin", params := [{ name := "xs", ty := (WrelaCore.Core.Canonical.CanonType.seq WrelaCore.Core.Canonical.CanonType.u64 1 1024) }], retTy := WrelaCore.Core.Canonical.CanonType.u64, dom := (WrelaCore.Core.Canonical.CanonExpr.boolLit true), accept := (WrelaCore.Core.Canonical.CanonExpr.boolLit true), ensure := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.lt (WrelaCore.Core.Canonical.CanonExpr.var "result") (WrelaCore.Core.Canonical.CanonExpr.call "len" [(WrelaCore.Core.Canonical.CanonExpr.var "xs")])) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.quant WrelaCore.Core.Canonical.CanonQuantKind.forallQ "j" (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) (WrelaCore.Core.Canonical.CanonExpr.call "len" [(WrelaCore.Core.Canonical.CanonExpr.var "xs")]) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.index (WrelaCore.Core.Canonical.CanonExpr.var "xs") (WrelaCore.Core.Canonical.CanonExpr.var "result")) (WrelaCore.Core.Canonical.CanonExpr.index (WrelaCore.Core.Canonical.CanonExpr.var "xs") (WrelaCore.Core.Canonical.CanonExpr.var "j")))) (WrelaCore.Core.Canonical.CanonExpr.quant WrelaCore.Core.Canonical.CanonQuantKind.forallQ "j" (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) (WrelaCore.Core.Canonical.CanonExpr.var "result") (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.lt (WrelaCore.Core.Canonical.CanonExpr.index (WrelaCore.Core.Canonical.CanonExpr.var "xs") (WrelaCore.Core.Canonical.CanonExpr.var "result")) (WrelaCore.Core.Canonical.CanonExpr.index (WrelaCore.Core.Canonical.CanonExpr.var "xs") (WrelaCore.Core.Canonical.CanonExpr.var "j")))))), tie := WrelaCore.Core.Canonical.CanonTiePolicy.smallest }

def canonicalDeploy : WrelaCore.Core.Canonical.CanonDeploy :=
  { checkerVersion := 1, target := "wasm_int", stepBudget := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 131072 }, maxEffects := 0, maxMemBytes := 2359296, memoryMode := WrelaCore.Core.Canonical.CanonMemoryMode.privateMem, extraConstraints := [] }

def candidateContract : WrelaTargets.Isa.WasmTarget.WasmAppContract :=
  { profile        := .wasm_int_private
    layout         := WrelaTargets.Isa.WasmTarget.standardPrivateLayout
    entryName      := "handle_frame"
    entrySig       := .i32PairToI32
    expectedDigest := some
      [ 0x66, 0x23, 0x44, 0x1f, 0x3f, 0x52, 0x67, 0xf6, 0x28, 0xfd, 0xf1, 0x81, 0x68, 0xd7, 0x2d, 0x83
      , 0x04, 0x0e, 0xbb, 0xf2, 0x0d, 0x02, 0xfd, 0x2a, 0x9e, 0xfc, 0x0b, 0x67, 0x1e, 0x0f, 0xf7, 0xb9 ]
    fuelLimit      := 94332
    costBound      := { alu := 59466, mem := 6154, branch := 6156, mulDiv := 0, call := 1 } }

def candidateBytes : List UInt8 :=
  List.append [ 0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00, 0x01, 0x10, 0x02, 0x60, 0x05, 0x7e, 0x7e, 0x7e
  , 0x7e, 0x7e, 0x01, 0x7e, 0x60, 0x02, 0x7f, 0x7f, 0x01, 0x7f, 0x03, 0x03, 0x02, 0x00, 0x01, 0x05
  , 0x04, 0x01, 0x01, 0x24, 0x24, 0x07, 0x19, 0x02, 0x06, 0x6d, 0x65, 0x6d, 0x6f, 0x72, 0x79, 0x02
  , 0x00, 0x0c, 0x68, 0x61, 0x6e, 0x64, 0x6c, 0x65, 0x5f, 0x66, 0x72, 0x61, 0x6d, 0x65, 0x00, 0x01
  , 0x0a, 0x81, 0x03, 0x02 ]
  (List.append [ 0xb7, 0x01, 0x02, 0x0c, 0x7e, 0x01, 0x7f, 0x42, 0x00, 0x21, 0x05, 0x42, 0x01, 0x21, 0x06, 0x20
  , 0x05, 0xa7, 0x41, 0x03, 0x74, 0x29, 0x03, 0x80, 0xc0, 0x84, 0x01, 0x21, 0x07, 0x42, 0x00, 0x21
  , 0x08, 0x42, 0x01, 0x21, 0x09, 0x20, 0x09, 0x20, 0x00, 0x54, 0xad, 0x21, 0x0a ]
  (List.append [ 0x03, 0x40, 0x20, 0x0a, 0x42, 0x00, 0x52, 0x04, 0x40, 0x20, 0x09, 0xa7, 0x41, 0x03, 0x74, 0x29
  , 0x03, 0x80, 0xc0, 0x84, 0x01, 0x21, 0x0b, 0x20, 0x0b, 0x20, 0x07, 0x54, 0xad, 0x21, 0x0c, 0x20
  , 0x0b, 0x20, 0x07, 0x20, 0x0c, 0x42, 0x00, 0x52, 0x1b, 0x21, 0x07, 0x20, 0x09, 0x20, 0x08, 0x20
  , 0x0c, 0x42, 0x00, 0x52, 0x1b, 0x21, 0x08, 0x20, 0x09, 0x20, 0x06, 0x7c, 0x21, 0x09, 0x20, 0x09
  , 0x20, 0x00, 0x54, 0xad, 0x21, 0x0a, 0x0c, 0x01, 0x0b, 0x0b ]
  (List.append [ 0x41, 0x80, 0x80, 0x87, 0x01, 0x42, 0x01, 0x37, 0x03, 0x00, 0x41, 0x80, 0x80, 0x87, 0x01, 0x20
  , 0x08, 0x37, 0x03, 0x08, 0x41, 0x80, 0x80, 0x87, 0x01, 0x20, 0x10, 0x37, 0x03, 0x10, 0x20, 0x08
  , 0x0f, 0x41, 0x80, 0x80, 0x87, 0x01, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x80, 0x80, 0x87, 0x01
  , 0x42, 0x00, 0x37, 0x03, 0x08, 0x41, 0x80, 0x80, 0x87, 0x01, 0x20, 0x10, 0x37, 0x03, 0x10, 0x42
  , 0x00, 0x0b ]
  (List.append [ 0xc5, 0x01, 0x01, 0x02, 0x7f, 0x20, 0x00, 0x41, 0x00, 0x47, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b
  , 0x20, 0x01, 0x41, 0x07, 0x71, 0x41, 0x00, 0x47, 0x04, 0x40, 0x41, 0x7e, 0x0f, 0x0b, 0x20, 0x01
  , 0x41, 0x03, 0x76, 0x22, 0x03, 0x41, 0x01, 0x49, 0x04, 0x40, 0x41, 0x7e, 0x0f, 0x0b, 0x20, 0x03
  , 0x41, 0x80, 0x08, 0x4b, 0x04, 0x40, 0x41, 0x7e, 0x0f, 0x0b ]
  (List.append [ 0x41, 0x00, 0x21, 0x02, 0x03, 0x40, 0x20, 0x02, 0x41, 0x80, 0xc0, 0x00, 0x49, 0x04, 0x40, 0x20
  , 0x02, 0x42, 0x00, 0x37, 0x03, 0x80, 0xc0, 0x84, 0x01, 0x20, 0x02, 0x42, 0x00, 0x37, 0x03, 0x80
  , 0x80, 0x85, 0x01, 0x20, 0x02, 0x42, 0x00, 0x37, 0x03, 0x80, 0x80, 0x86, 0x01, 0x20, 0x02, 0x41
  , 0x08, 0x6a, 0x21, 0x02, 0x0c, 0x01, 0x0b, 0x0b ]
  (List.append [ 0x41, 0x00, 0x21, 0x02, 0x03, 0x40, 0x20, 0x02, 0x20, 0x01, 0x49, 0x04, 0x40, 0x20, 0x02, 0x20
  , 0x02, 0x29, 0x03, 0x80, 0x40, 0x37, 0x03, 0x80, 0xc0, 0x84, 0x01, 0x20, 0x02, 0x41, 0x08, 0x6a
  , 0x21, 0x02, 0x0c, 0x01, 0x0b, 0x0b ]
  ([ 0x20, 0x03, 0xad, 0x42, 0x00, 0x42, 0x00, 0x42, 0x00, 0x42, 0x00, 0x10, 0x00, 0x1a, 0x41, 0x00
  , 0x29, 0x03, 0x80, 0x80, 0x87, 0x01, 0x50, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x41, 0x00, 0x41
  , 0x00, 0x29, 0x03, 0x88, 0x80, 0x87, 0x01, 0x37, 0x03, 0x80, 0x80, 0x41, 0x41, 0x08, 0x0b ])))))))

def candidateCostBound : WrelaCore.Constitution.CostBound :=
  { alu := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 59466 }
    mem := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 6154 }
    branch := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 6157 }
    mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } }

theorem candidate_bytes_exact :
  candidateBytes =
    List.append [ 0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00, 0x01, 0x10, 0x02, 0x60, 0x05, 0x7e, 0x7e, 0x7e
    , 0x7e, 0x7e, 0x01, 0x7e, 0x60, 0x02, 0x7f, 0x7f, 0x01, 0x7f, 0x03, 0x03, 0x02, 0x00, 0x01, 0x05
    , 0x04, 0x01, 0x01, 0x24, 0x24, 0x07, 0x19, 0x02, 0x06, 0x6d, 0x65, 0x6d, 0x6f, 0x72, 0x79, 0x02
    , 0x00, 0x0c, 0x68, 0x61, 0x6e, 0x64, 0x6c, 0x65, 0x5f, 0x66, 0x72, 0x61, 0x6d, 0x65, 0x00, 0x01
    , 0x0a, 0x81, 0x03, 0x02 ]
    (List.append [ 0xb7, 0x01, 0x02, 0x0c, 0x7e, 0x01, 0x7f, 0x42, 0x00, 0x21, 0x05, 0x42, 0x01, 0x21, 0x06, 0x20
    , 0x05, 0xa7, 0x41, 0x03, 0x74, 0x29, 0x03, 0x80, 0xc0, 0x84, 0x01, 0x21, 0x07, 0x42, 0x00, 0x21
    , 0x08, 0x42, 0x01, 0x21, 0x09, 0x20, 0x09, 0x20, 0x00, 0x54, 0xad, 0x21, 0x0a ]
    (List.append [ 0x03, 0x40, 0x20, 0x0a, 0x42, 0x00, 0x52, 0x04, 0x40, 0x20, 0x09, 0xa7, 0x41, 0x03, 0x74, 0x29
    , 0x03, 0x80, 0xc0, 0x84, 0x01, 0x21, 0x0b, 0x20, 0x0b, 0x20, 0x07, 0x54, 0xad, 0x21, 0x0c, 0x20
    , 0x0b, 0x20, 0x07, 0x20, 0x0c, 0x42, 0x00, 0x52, 0x1b, 0x21, 0x07, 0x20, 0x09, 0x20, 0x08, 0x20
    , 0x0c, 0x42, 0x00, 0x52, 0x1b, 0x21, 0x08, 0x20, 0x09, 0x20, 0x06, 0x7c, 0x21, 0x09, 0x20, 0x09
    , 0x20, 0x00, 0x54, 0xad, 0x21, 0x0a, 0x0c, 0x01, 0x0b, 0x0b ]
    (List.append [ 0x41, 0x80, 0x80, 0x87, 0x01, 0x42, 0x01, 0x37, 0x03, 0x00, 0x41, 0x80, 0x80, 0x87, 0x01, 0x20
    , 0x08, 0x37, 0x03, 0x08, 0x41, 0x80, 0x80, 0x87, 0x01, 0x20, 0x10, 0x37, 0x03, 0x10, 0x20, 0x08
    , 0x0f, 0x41, 0x80, 0x80, 0x87, 0x01, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x80, 0x80, 0x87, 0x01
    , 0x42, 0x00, 0x37, 0x03, 0x08, 0x41, 0x80, 0x80, 0x87, 0x01, 0x20, 0x10, 0x37, 0x03, 0x10, 0x42
    , 0x00, 0x0b ]
    (List.append [ 0xc5, 0x01, 0x01, 0x02, 0x7f, 0x20, 0x00, 0x41, 0x00, 0x47, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b
    , 0x20, 0x01, 0x41, 0x07, 0x71, 0x41, 0x00, 0x47, 0x04, 0x40, 0x41, 0x7e, 0x0f, 0x0b, 0x20, 0x01
    , 0x41, 0x03, 0x76, 0x22, 0x03, 0x41, 0x01, 0x49, 0x04, 0x40, 0x41, 0x7e, 0x0f, 0x0b, 0x20, 0x03
    , 0x41, 0x80, 0x08, 0x4b, 0x04, 0x40, 0x41, 0x7e, 0x0f, 0x0b ]
    (List.append [ 0x41, 0x00, 0x21, 0x02, 0x03, 0x40, 0x20, 0x02, 0x41, 0x80, 0xc0, 0x00, 0x49, 0x04, 0x40, 0x20
    , 0x02, 0x42, 0x00, 0x37, 0x03, 0x80, 0xc0, 0x84, 0x01, 0x20, 0x02, 0x42, 0x00, 0x37, 0x03, 0x80
    , 0x80, 0x85, 0x01, 0x20, 0x02, 0x42, 0x00, 0x37, 0x03, 0x80, 0x80, 0x86, 0x01, 0x20, 0x02, 0x41
    , 0x08, 0x6a, 0x21, 0x02, 0x0c, 0x01, 0x0b, 0x0b ]
    (List.append [ 0x41, 0x00, 0x21, 0x02, 0x03, 0x40, 0x20, 0x02, 0x20, 0x01, 0x49, 0x04, 0x40, 0x20, 0x02, 0x20
    , 0x02, 0x29, 0x03, 0x80, 0x40, 0x37, 0x03, 0x80, 0xc0, 0x84, 0x01, 0x20, 0x02, 0x41, 0x08, 0x6a
    , 0x21, 0x02, 0x0c, 0x01, 0x0b, 0x0b ]
    ([ 0x20, 0x03, 0xad, 0x42, 0x00, 0x42, 0x00, 0x42, 0x00, 0x42, 0x00, 0x10, 0x00, 0x1a, 0x41, 0x00
    , 0x29, 0x03, 0x80, 0x80, 0x87, 0x01, 0x50, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x41, 0x00, 0x41
    , 0x00, 0x29, 0x03, 0x88, 0x80, 0x87, 0x01, 0x37, 0x03, 0x80, 0x80, 0x41, 0x41, 0x08, 0x0b ]))))))) :=
  rfl

theorem candidate_cost_exact :
  candidateCostBound = { alu := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 59466 }, mem := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 6154 }, branch := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 6157 }, mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } } :=
  rfl

section IRWasmSearchArgminProof

private def expSha256 : List UInt8 :=
  [ 0x66, 0x23, 0x44, 0x1f, 0x3f, 0x52, 0x67, 0xf6, 0x28, 0xfd, 0xf1, 0x81, 0x68, 0xd7, 0x2d, 0x83
      , 0x04, 0x0e, 0xbb, 0xf2, 0x0d, 0x02, 0xfd, 0x2a, 0x9e, 0xfc, 0x0b, 0x67, 0x1e, 0x0f, 0xf7, 0xb9 ]

private def bHdr : List UInt8 := [ 0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00, 0x01, 0x10, 0x02, 0x60, 0x05, 0x7e, 0x7e, 0x7e
  , 0x7e, 0x7e, 0x01, 0x7e, 0x60, 0x02, 0x7f, 0x7f, 0x01, 0x7f, 0x03, 0x03, 0x02, 0x00, 0x01, 0x05
  , 0x04, 0x01, 0x01, 0x24, 0x24, 0x07, 0x19, 0x02, 0x06, 0x6d, 0x65, 0x6d, 0x6f, 0x72, 0x79, 0x02
  , 0x00, 0x0c, 0x68, 0x61, 0x6e, 0x64, 0x6c, 0x65, 0x5f, 0x66, 0x72, 0x61, 0x6d, 0x65, 0x00, 0x01
  , 0x0a, 0x81, 0x03, 0x02 ]
private def bF0A : List UInt8 := [ 0xb7, 0x01, 0x02, 0x0c, 0x7e, 0x01, 0x7f, 0x42, 0x00, 0x21, 0x05, 0x42, 0x01, 0x21, 0x06, 0x20
  , 0x05, 0xa7, 0x41, 0x03, 0x74, 0x29, 0x03, 0x80, 0xc0, 0x84, 0x01, 0x21, 0x07, 0x42, 0x00, 0x21
  , 0x08, 0x42, 0x01, 0x21, 0x09, 0x20, 0x09, 0x20, 0x00, 0x54, 0xad, 0x21, 0x0a ]
private def bF0B : List UInt8 := [ 0x03, 0x40, 0x20, 0x0a, 0x42, 0x00, 0x52, 0x04, 0x40, 0x20, 0x09, 0xa7, 0x41, 0x03, 0x74, 0x29
  , 0x03, 0x80, 0xc0, 0x84, 0x01, 0x21, 0x0b, 0x20, 0x0b, 0x20, 0x07, 0x54, 0xad, 0x21, 0x0c, 0x20
  , 0x0b, 0x20, 0x07, 0x20, 0x0c, 0x42, 0x00, 0x52, 0x1b, 0x21, 0x07, 0x20, 0x09, 0x20, 0x08, 0x20
  , 0x0c, 0x42, 0x00, 0x52, 0x1b, 0x21, 0x08, 0x20, 0x09, 0x20, 0x06, 0x7c, 0x21, 0x09, 0x20, 0x09
  , 0x20, 0x00, 0x54, 0xad, 0x21, 0x0a, 0x0c, 0x01, 0x0b, 0x0b ]
private def bF0C : List UInt8 := [ 0x41, 0x80, 0x80, 0x87, 0x01, 0x42, 0x01, 0x37, 0x03, 0x00, 0x41, 0x80, 0x80, 0x87, 0x01, 0x20
  , 0x08, 0x37, 0x03, 0x08, 0x41, 0x80, 0x80, 0x87, 0x01, 0x20, 0x10, 0x37, 0x03, 0x10, 0x20, 0x08
  , 0x0f, 0x41, 0x80, 0x80, 0x87, 0x01, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x80, 0x80, 0x87, 0x01
  , 0x42, 0x00, 0x37, 0x03, 0x08, 0x41, 0x80, 0x80, 0x87, 0x01, 0x20, 0x10, 0x37, 0x03, 0x10, 0x42
  , 0x00, 0x0b ]
private def bF1A : List UInt8 := [ 0xc5, 0x01, 0x01, 0x02, 0x7f, 0x20, 0x00, 0x41, 0x00, 0x47, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b
  , 0x20, 0x01, 0x41, 0x07, 0x71, 0x41, 0x00, 0x47, 0x04, 0x40, 0x41, 0x7e, 0x0f, 0x0b, 0x20, 0x01
  , 0x41, 0x03, 0x76, 0x22, 0x03, 0x41, 0x01, 0x49, 0x04, 0x40, 0x41, 0x7e, 0x0f, 0x0b, 0x20, 0x03
  , 0x41, 0x80, 0x08, 0x4b, 0x04, 0x40, 0x41, 0x7e, 0x0f, 0x0b ]
private def bF1B : List UInt8 := [ 0x41, 0x00, 0x21, 0x02, 0x03, 0x40, 0x20, 0x02, 0x41, 0x80, 0xc0, 0x00, 0x49, 0x04, 0x40, 0x20
  , 0x02, 0x42, 0x00, 0x37, 0x03, 0x80, 0xc0, 0x84, 0x01, 0x20, 0x02, 0x42, 0x00, 0x37, 0x03, 0x80
  , 0x80, 0x85, 0x01, 0x20, 0x02, 0x42, 0x00, 0x37, 0x03, 0x80, 0x80, 0x86, 0x01, 0x20, 0x02, 0x41
  , 0x08, 0x6a, 0x21, 0x02, 0x0c, 0x01, 0x0b, 0x0b ]
private def bF1C : List UInt8 := [ 0x41, 0x00, 0x21, 0x02, 0x03, 0x40, 0x20, 0x02, 0x20, 0x01, 0x49, 0x04, 0x40, 0x20, 0x02, 0x20
  , 0x02, 0x29, 0x03, 0x80, 0x40, 0x37, 0x03, 0x80, 0xc0, 0x84, 0x01, 0x20, 0x02, 0x41, 0x08, 0x6a
  , 0x21, 0x02, 0x0c, 0x01, 0x0b, 0x0b ]
private def bF1D : List UInt8 := [ 0x20, 0x03, 0xad, 0x42, 0x00, 0x42, 0x00, 0x42, 0x00, 0x42, 0x00, 0x10, 0x00, 0x1a, 0x41, 0x00
  , 0x29, 0x03, 0x80, 0x80, 0x87, 0x01, 0x50, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x41, 0x00, 0x41
  , 0x00, 0x29, 0x03, 0x88, 0x80, 0x87, 0x01, 0x37, 0x03, 0x80, 0x80, 0x41, 0x41, 0x08, 0x0b ]

private noncomputable def argminLoopStmt : IRStmt :=
  .whileLoop MAX_ARRAY_LEN 10
    (.seq (.loadWord 11 .inBuf 9)
      (.seq (.assignBinOp 12 .ult 11 7)
        (.seq (.select 7 12 11 7)
          (.seq (.select 8 12 9 8)
            (.seq (.assignBinOp 9 .add 9 6)
              (.assignBinOp 10 .ult 9 0))))))

private noncomputable def argminPreStmt : IRStmt :=
  .seq (.assignConst 5 0#64)
    (.seq (.assignConst 6 1#64)
      (.seq (.loadWord 7 .inBuf 5)
        (.seq (.assignConst 8 0#64)
          (.seq (.assignConst 9 1#64)
            (.assignBinOp 10 .ult 9 0)))))

private theorem h_f0_pre_enc :
    encodeU32Leb 183 ++ encodeVec encodeLocalDecl (compileFuncBody searchArgminIR).locals ++
      encodeInstrs (compileStmt .pure argminPreStmt) = bF0A := by
  simp only [argminPreStmt, compileStmt, compileBinOp, encodeInstrs_append_eq]
  rfl

private theorem h_f0_loop_enc :
    encodeInstrs (compileStmt .pure argminLoopStmt) = bF0B := by
  simp only [argminLoopStmt, compileStmt, compileBinOp]
  rfl

private theorem h_f0_post_enc :
    encodeInstrs (compileStmt .pure (.returnOk 8)) ++ encodeInstrs compileEpilogue ++ [0x0b] = bF0C := rfl

private theorem h_f0_bytes :
    encodeFuncBody (compileFuncBody searchArgminIR) = bF0A ++ bF0B ++ bF0C := by
  have hstmt : compileStmt .pure searchArgminIR.body =
      compileStmt .pure argminPreStmt ++ compileStmt .pure argminLoopStmt ++
        compileStmt .pure (.returnOk 8) := by
    simp only [searchArgminIR, IRStmt.seqList, argminPreStmt, argminLoopStmt, compileStmt,
      List.append_assoc]
  have hpay : encodeFuncBodyPayload (compileFuncBody searchArgminIR) =
      encodeVec encodeLocalDecl (compileFuncBody searchArgminIR).locals ++
        encodeInstrs (compileStmt .pure argminPreStmt) ++ bF0B ++ bF0C := by
    unfold encodeFuncBodyPayload compileFuncBody compileProgBody
    rw [show searchArgminIR.mode = .pure from rfl, hstmt]
    simp only [encodeInstrs_append_eq, h_f0_loop_enc]
    simp only [List.append_assoc, ← h_f0_post_enc]
  have hlen : (encodeFuncBodyPayload (compileFuncBody searchArgminIR)).length = 183 := by
    rw [hpay]
    have hpreLen : (encodeVec encodeLocalDecl (compileFuncBody searchArgminIR).locals ++
        encodeInstrs (compileStmt .pure argminPreStmt)).length = 43 := by
      simp only [argminPreStmt, compileStmt, compileBinOp, encodeInstrs_append_eq, List.length_append]
      rfl
    simp only [List.length_append] at hpreLen ⊢
    rw [show (encodeVec encodeLocalDecl (compileFuncBody searchArgminIR).locals).length +
          (encodeInstrs (compileStmt .pure argminPreStmt)).length = 43 from hpreLen]
    rfl
  unfold encodeFuncBody; dsimp only
  rw [hlen, hpay]
  simp only [← List.append_assoc, h_f0_pre_enc]

private theorem h_f1_bytes :
    encodeFuncBody (compilePureSeqHandleFrame 1 1024) = bF1A ++ bF1B ++ bF1C ++ bF1D := by
  let p1 : List Instr :=
    [ .local_get 0, .i32_const 0#32, .i32_ne, .if_ .empty [.i32_const 0xFFFFFFFF#32, .return_] none
    , .local_get 1, .i32_const 7#32, .i32_and, .i32_const 0#32, .i32_ne
    , .if_ .empty [.i32_const 0xFFFFFFFE#32, .return_] none
    , .local_get 1, .i32_const 3#32, .i32_shr_u, .local_tee 3
    , .i32_const 1#32, .i32_lt_u, .if_ .empty [.i32_const 0xFFFFFFFE#32, .return_] none
    , .local_get 3, .i32_const 1024#32, .i32_gt_u, .if_ .empty [.i32_const 0xFFFFFFFE#32, .return_] none ]
  let p4 : List Instr :=
    [ .local_get 3, .i64_extend_i32_u
    , .i64_const 0#64, .i64_const 0#64, .i64_const 0#64, .i64_const 0#64
    , .call 0, .drop
    , .i32_const 0#32, .i64_load (i64MemArg WASM_RET_BASE), .i64_eqz
    , .if_ .empty [.i32_const 0xFFFFFFFF#32, .return_] none
    , .i32_const 0#32, .i32_const 0#32, .i64_load (i64MemArg (WASM_RET_BASE + 8))
    , .i64_store (i64MemArg CANON_OUTPUT_BASE), .i32_const 8#32 ]
  have hb1 : encodeU32Leb 197 ++ encodeVec encodeLocalDecl (compilePureSeqHandleFrame 1 1024).locals ++ encodeInstrs p1 = bF1A := rfl
  have hb2 : encodeInstrs zeroIrScratchLoop = bF1B := rfl
  have hb3 : encodeInstrs (copyWordsLoop CANON_INPUT_BASE WASM_IN_BASE 1) = bF1C := rfl
  have hb4 : encodeInstrs p4 ++ [0x0b] = bF1D := rfl
  have hbody : (compilePureSeqHandleFrame 1 1024).body =
      p1 ++ zeroIrScratchLoop ++ copyWordsLoop CANON_INPUT_BASE WASM_IN_BASE 1 ++ p4 := by
    simp [compilePureSeqHandleFrame, p1, p4, List.append_assoc]
  have hpay : encodeFuncBodyPayload (compilePureSeqHandleFrame 1 1024) =
      encodeVec encodeLocalDecl (compilePureSeqHandleFrame 1 1024).locals ++
        encodeInstrs p1 ++ bF1B ++ bF1C ++ bF1D := by
    unfold encodeFuncBodyPayload
    rw [hbody]
    simp only [encodeInstrs_append_eq, List.append_assoc, hb2, hb3, hb4]
  have hlen : (encodeFuncBodyPayload (compilePureSeqHandleFrame 1 1024)).length = 197 := by
    rw [hpay]; simp only [List.length_append]; rfl
  unfold encodeFuncBody; dsimp only
  rw [hlen, hpay]
  simp only [← List.append_assoc, hb1]

private theorem candidateBytes_eq_compiled :
    candidateBytes = wasmCanonSearchArgminBytes := by
  unfold wasmCanonSearchArgminBytes encodeModule encodeCodeSec
  rw [encodeExportSec_canon wasmCanonSearchArgminMod rfl]
  simp only [wasmCanonSearchArgminMod, compileIRToWasmCanonPureSeq, List.isEmpty_cons,
    Bool.false_eq_true, ↓reduceIte, encodeSection, encodeVec, List.length_cons, List.length_nil,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, h_f0_bytes, h_f1_bytes]
  have hLenCode : (encodeU32Leb (0 + 1 + 1) ++ (bF0A ++ bF0B ++ bF0C ++ (bF1A ++ bF1B ++ bF1C ++ bF1D))).length = 385 := by
    simp only [List.length_append]; rfl
  rw [hLenCode]
  have hHdrEq :
      WASM_MAGIC ++ WASM_VERSION ++
        encodeTypeSec { types := [wrelaEntryType, WrelaIRToWasm.handleFrameType], funcs := [0, 1],
                        memory := some { minPages := WASM_PAGES, maxPages := WASM_PAGES },
                        exports := [{ name := "memory", desc := .mem 0 }, { name := "handle_frame", desc := .func 1 }],
                        codes := [compileFuncBody searchArgminIR, compilePureSeqHandleFrame 1 1024] } ++
        encodeFuncSec { types := [wrelaEntryType, WrelaIRToWasm.handleFrameType], funcs := [0, 1],
                        memory := some { minPages := WASM_PAGES, maxPages := WASM_PAGES },
                        exports := [{ name := "memory", desc := .mem 0 }, { name := "handle_frame", desc := .func 1 }],
                        codes := [compileFuncBody searchArgminIR, compilePureSeqHandleFrame 1 1024] } ++
        encodeMemSec { types := [wrelaEntryType, WrelaIRToWasm.handleFrameType], funcs := [0, 1],
                       memory := some { minPages := WASM_PAGES, maxPages := WASM_PAGES },
                       exports := [{ name := "memory", desc := .mem 0 }, { name := "handle_frame", desc := .func 1 }],
                       codes := [compileFuncBody searchArgminIR, compilePureSeqHandleFrame 1 1024] } ++
        [0x07, 0x19, 0x02, 0x06, 0x6d, 0x65, 0x6d, 0x6f, 0x72, 0x79, 0x02, 0x00,
         0x0c, 0x68, 0x61, 0x6e, 0x64, 0x6c, 0x65, 0x5f, 0x66, 0x72, 0x61, 0x6d, 0x65, 0x00, 0x01] ++
        ([0x0a] ++ encodeU32Leb 385 ++ encodeU32Leb (0 + 1 + 1)) = bHdr := rfl
  change List.append bHdr (List.append bF0A (List.append bF0B (List.append bF0C (List.append bF1A (List.append bF1B (List.append bF1C bF1D)))))) = _
  simp only [List.append_eq, ← List.append_assoc] at hHdrEq ⊢
  rw [hHdrEq]

private theorem h_fuel_eq : candidateContract.fuelLimit = canonPureSeqFuel searchArgminIR 1024 := rfl

private theorem h_cost_eq : candidateContract.costBound = canonPureSeqCostVec searchArgminIR 1024 := rfl

private theorem eval_binOp_step (fuel : Nat) (oldE curE nextE : CanonEnv)
    (op : CanonBinOp) (a b : CanonExpr) (va vb : CanonVal)
    (ha : WrelaCore.Core.Canonical.evalExpr fuel oldE curE nextE a = some va)
    (hb : WrelaCore.Core.Canonical.evalExpr fuel oldE curE nextE b = some vb) :
    WrelaCore.Core.Canonical.evalExpr (fuel + 1) oldE curE nextE (.binOp op a b) =
      WrelaCore.Core.Canonical.evalBinOp op va vb := by
  simp only [WrelaCore.Core.Canonical.evalExpr, ha, hb]

private theorem eval_index_step (fuel : Nat) (oldE curE nextE : CanonEnv)
    (c i : CanonExpr) (vs : List CanonVal) (idx : Nat) (v : CanonVal)
    (hc : WrelaCore.Core.Canonical.evalExpr fuel oldE curE nextE c = some (.seq vs))
    (hi : WrelaCore.Core.Canonical.evalExpr fuel oldE curE nextE i = some (.u64 idx))
    (hv : vs[idx]? = some v) :
    WrelaCore.Core.Canonical.evalExpr (fuel + 1) oldE curE nextE (.index c i) = some v := by
  simp only [WrelaCore.Core.Canonical.evalExpr, hc, hi, hv]

private theorem eval_len_xs (fuel : Nat) (env : CanonEnv) (vals : List CanonVal)
    (hxs : envLookup env "xs" = some (.seq vals)) :
    WrelaCore.Core.Canonical.evalExpr (fuel + 2) [] env [] (.call "len" [.var "xs"]) =
      some (.u64 vals.length) := by
  simp [WrelaCore.Core.Canonical.evalExpr, List.mapM, List.mapM.loop, hxs, evalBuiltinCall]

private theorem eval_argmin_ensure (xs : List U64) (idx : Nat)
    (hLen : xs.length ≤ 1024) (hIdxLt : idx < xs.length)
    (hAllLe : ∀ j, j < xs.length → (xs.getD idx 0#64).toNat ≤ (xs.getD j 0#64).toNat)
    (hPrevLt : ∀ j, j < idx → (xs.getD idx 0#64).toNat < (xs.getD j 0#64).toNat) :
    let env := envBind [("xs", .seq (xs.map wordToCanonVal))] "result" (.u64 idx)
    evalProp [] env []
      (.binOp .and (.binOp .lt (.var "result") (.call "len" [.var "xs"]))
        (.binOp .and
          (.quant .forallQ "j" (.u64Lit 0) (.call "len" [.var "xs"])
            (.binOp .le (.index (.var "xs") (.var "result")) (.index (.var "xs") (.var "j"))))
          (.quant .forallQ "j" (.u64Lit 0) (.var "result")
            (.binOp .lt (.index (.var "xs") (.var "result")) (.index (.var "xs") (.var "j")))))) := by
  intro env
  let vals := xs.map wordToCanonVal
  have hValsLen : vals.length = xs.length := List.length_map _
  have hBestEq : xs[idx]? = some (xs.getD idx 0#64) := by
    rw [List.getElem?_eq_getElem hIdxLt, list_getD_eq_getElem xs 0#64 hIdxLt]
  have hValsIdx : vals[idx]? = some (.u64 (xs.getD idx 0#64).toNat) := by
    simp only [vals, List.getElem?_map, hBestEq, Option.map_some, wordToCanonVal]
  have hCapN : (decide (xs.length > CANON_MAX_LIST_LEN)) = false := by
    unfold CANON_MAX_LIST_LEN; exact decide_eq_false (by omega)
  have hCapI : (decide (idx > CANON_MAX_LIST_LEN)) = false := by
    unfold CANON_MAX_LIST_LEN; exact decide_eq_false (by omega)
  have hQ1 : WrelaCore.Core.Canonical.evalExpr 254 [] env []
      (.quant .forallQ "j" (.u64Lit 0) (.call "len" [.var "xs"])
        (.binOp .le (.index (.var "xs") (.var "result")) (.index (.var "xs") (.var "j")))) =
      some (.bool true) := by
    have hLoE : WrelaCore.Core.Canonical.evalExpr 253 [] env [] (.u64Lit 0) = some (.u64 0) := rfl
    have hHiE : WrelaCore.Core.Canonical.evalExpr 253 [] env [] (.call "len" [.var "xs"]) = some (.u64 xs.length) := by
      rw [← hValsLen]; exact eval_len_xs 251 env vals rfl
    unfold WrelaCore.Core.Canonical.evalExpr; dsimp only
    rw [hLoE, hHiE]
    simp only [Nat.sub_zero, hCapN, Bool.false_eq_true, ↓reduceIte, Nat.not_lt_zero, decide_false, Bool.false_or]
    rw [show (List.range xs.length).map (fun d => 0 + d) = List.range xs.length from by simp [Nat.zero_add]]
    suffices hF : ∀ ks : List Nat, (∀ k ∈ ks, k < xs.length) →
        ks.foldlM (fun acc k =>
          if !acc then some false
          else match WrelaCore.Core.Canonical.evalExpr 253 [] (envBind env "j" (.u64 k)) []
              (.binOp .le (.index (.var "xs") (.var "result")) (.index (.var "xs") (.var "j"))) with
            | some (.bool b) => some b
            | _ => none) true = some true by
      exact congrArg (Option.map CanonVal.bool) (hF (List.range xs.length) (fun k hk => List.mem_range.mp hk))
    intro ks hks
    induction ks with
    | nil => rfl
    | cons k rest ih =>
      have hk : k < xs.length := hks k (List.Mem.head _)
      have hGetK : xs[k]? = some (xs.getD k 0#64) := by
        rw [List.getElem?_eq_getElem hk, list_getD_eq_getElem xs 0#64 hk]
      have hVK : vals[k]? = some (.u64 (xs.getD k 0#64).toNat) := by
        simp only [vals, List.getElem?_map, hGetK, Option.map_some, wordToCanonVal]
      have hIdx1 : WrelaCore.Core.Canonical.evalExpr 252 [] (envBind env "j" (.u64 k)) []
          (.index (.var "xs") (.var "result")) = some (.u64 (xs.getD idx 0#64).toNat) :=
        eval_index_step 251 [] _ [] (.var "xs") (.var "result") vals idx (.u64 (xs.getD idx 0#64).toNat) rfl rfl hValsIdx
      have hIdx2 : WrelaCore.Core.Canonical.evalExpr 252 [] (envBind env "j" (.u64 k)) []
          (.index (.var "xs") (.var "j")) = some (.u64 (xs.getD k 0#64).toNat) :=
        eval_index_step 251 [] _ [] (.var "xs") (.var "j") vals k (.u64 (xs.getD k 0#64).toNat) rfl rfl hVK
      have hStep : WrelaCore.Core.Canonical.evalExpr 253 [] (envBind env "j" (.u64 k)) []
          (.binOp .le (.index (.var "xs") (.var "result")) (.index (.var "xs") (.var "j"))) =
          some (.bool true) := by
        rw [eval_binOp_step 252 [] _ [] .le _ _ _ _ hIdx1 hIdx2]
        simp only [evalBinOp, decide_eq_true (hAllLe k hk)]
      simp only [List.foldlM_cons, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hStep,
        Option.bind_eq_bind, Option.bind_some]
      exact ih (fun x hx => hks x (List.Mem.tail _ hx))
  have hQ2 : WrelaCore.Core.Canonical.evalExpr 254 [] env []
      (.quant .forallQ "j" (.u64Lit 0) (.var "result")
        (.binOp .lt (.index (.var "xs") (.var "result")) (.index (.var "xs") (.var "j")))) =
      some (.bool true) := by
    have hLoE : WrelaCore.Core.Canonical.evalExpr 253 [] env [] (.u64Lit 0) = some (.u64 0) := rfl
    have hHiE : WrelaCore.Core.Canonical.evalExpr 253 [] env [] (.var "result") = some (.u64 idx) := rfl
    unfold WrelaCore.Core.Canonical.evalExpr; dsimp only
    rw [hLoE, hHiE]
    simp only [Nat.sub_zero, hCapI, Bool.false_eq_true, ↓reduceIte, Nat.not_lt_zero, decide_false, Bool.false_or]
    rw [show (List.range idx).map (fun d => 0 + d) = List.range idx from by simp [Nat.zero_add]]
    suffices hF : ∀ ks : List Nat, (∀ k ∈ ks, k < idx) →
        ks.foldlM (fun acc k =>
          if !acc then some false
          else match WrelaCore.Core.Canonical.evalExpr 253 [] (envBind env "j" (.u64 k)) []
              (.binOp .lt (.index (.var "xs") (.var "result")) (.index (.var "xs") (.var "j"))) with
            | some (.bool b) => some b
            | _ => none) true = some true by
      exact congrArg (Option.map CanonVal.bool) (hF (List.range idx) (fun k hk => List.mem_range.mp hk))
    intro ks hks
    induction ks with
    | nil => rfl
    | cons k rest ih =>
      have hk : k < idx := hks k (List.Mem.head _)
      have hkLen : k < xs.length := by omega
      have hGetK : xs[k]? = some (xs.getD k 0#64) := by
        rw [List.getElem?_eq_getElem hkLen, list_getD_eq_getElem xs 0#64 hkLen]
      have hVK : vals[k]? = some (.u64 (xs.getD k 0#64).toNat) := by
        simp only [vals, List.getElem?_map, hGetK, Option.map_some, wordToCanonVal]
      have hIdx1 : WrelaCore.Core.Canonical.evalExpr 252 [] (envBind env "j" (.u64 k)) []
          (.index (.var "xs") (.var "result")) = some (.u64 (xs.getD idx 0#64).toNat) :=
        eval_index_step 251 [] _ [] (.var "xs") (.var "result") vals idx (.u64 (xs.getD idx 0#64).toNat) rfl rfl hValsIdx
      have hIdx2 : WrelaCore.Core.Canonical.evalExpr 252 [] (envBind env "j" (.u64 k)) []
          (.index (.var "xs") (.var "j")) = some (.u64 (xs.getD k 0#64).toNat) :=
        eval_index_step 251 [] _ [] (.var "xs") (.var "j") vals k (.u64 (xs.getD k 0#64).toNat) rfl rfl hVK
      have hStep : WrelaCore.Core.Canonical.evalExpr 253 [] (envBind env "j" (.u64 k)) []
          (.binOp .lt (.index (.var "xs") (.var "result")) (.index (.var "xs") (.var "j"))) =
          some (.bool true) := by
        rw [eval_binOp_step 252 [] _ [] .lt _ _ _ _ hIdx1 hIdx2]
        simp only [evalBinOp, decide_eq_true (hPrevLt k hk)]
      simp only [List.foldlM_cons, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hStep,
        Option.bind_eq_bind, Option.bind_some]
      exact ih (fun x hx => hks x (List.Mem.tail _ hx))
  have hAnd2 : WrelaCore.Core.Canonical.evalExpr 255 [] env []
      (.binOp .and
        (.quant .forallQ "j" (.u64Lit 0) (.call "len" [.var "xs"])
          (.binOp .le (.index (.var "xs") (.var "result")) (.index (.var "xs") (.var "j"))))
        (.quant .forallQ "j" (.u64Lit 0) (.var "result")
          (.binOp .lt (.index (.var "xs") (.var "result")) (.index (.var "xs") (.var "j"))))) =
      some (.bool true) := by
    rw [eval_binOp_step 254 [] env [] .and _ _ _ _ hQ1 hQ2]; rfl
  have hLtLen : WrelaCore.Core.Canonical.evalExpr 255 [] env []
      (.binOp .lt (.var "result") (.call "len" [.var "xs"])) = some (.bool true) := by
    have hLenE : WrelaCore.Core.Canonical.evalExpr 254 [] env [] (.call "len" [.var "xs"]) = some (.u64 xs.length) := by
      rw [← hValsLen]; exact eval_len_xs 252 env vals rfl
    rw [eval_binOp_step 254 [] env [] .lt (.var "result") _ (.u64 idx) (.u64 xs.length) rfl hLenE]
    simp [evalBinOp, hIdxLt]
  unfold evalProp
  rw [show CANON_EVAL_FUEL = 256 from rfl, eval_binOp_step 255 [] env [] .and _ _ _ _ hLtLen hAnd2]
  rfl

private theorem validate_ok :
    validatePrivateApp candidateContract candidateBytes (some expSha256) =
      .ok ⟨wasmCanonSearchArgminMod⟩ := by
  rw [candidateBytes_eq_compiled]
  exact wasmCanonSearchArgmin_validatePrivateApp candidateContract expSha256 rfl rfl rfl rfl rfl

theorem candidate_total_correct_aux :
    TotalCorrectWasmCanon canonicalBehavior canonicalDeploy candidateContract
      candidateBytes candidateCostBound 1 1024 (some expSha256) := by
  refine ⟨expSha256, rfl, by decide, rfl, ⟨wasmCanonSearchArgminMod⟩, validate_ok,
          rfl, rfl, ⟨by decide, by decide, by decide, by decide⟩, by decide, ?_, ?_⟩
  · intro kv hkv; cases hkv
  · change isWasmScalarType .u64 = true ∧ isWasmScalarType .u64 = true ∧
      1 ≤ 1024 ∧ 1024 * 8 ≤ standardPrivateLayout.inputRegion.len ∧
      8 ≤ standardPrivateLayout.outputRegion.len ∧ _ ∧ _
    refine ⟨rfl, rfl, by decide, by decide, by decide, ?_, ?_⟩
    · intro xs entropyBytes initMem hMin hMax hPg hSz hEnt _ _
      obtain ⟨res, heval, hst1, _, hidxLt, hAllLe, hPrevLt⟩ :=
        searchArgminIR_correct xs hMin hMax
      obtain ⟨finalMem, cost, hexec, _, hFSz, hCostLe, hOutRead, hSec⟩ :=
        compileIRToWasmCanonPureSeq_simulates searchArgminIR searchArgminIR_wf 1 1024
          (by decide) xs hMin hMax entropyBytes hEnt initMem hPg hSz heval hst1
      have hCostWithin : wasmCostWithinBound cost candidateCostBound xs.length :=
        wasmCostWithinBound_of_le (h_cost_eq ▸ hCostLe) (by
          unfold wasmCostWithinBound wasmCostToCoreCostVec
          simp [candidateContract, candidateCostBound, CostBound.eval, AxisBound.eval, ceilDiv,
                WrelaCore.Isa.Rv64.CostVec.le])
      refine ⟨8#32, finalMem, cost, .ok (wordToCanonVal res.reply), ?_,
              hFSz, h_cost_eq ▸ hCostLe, hCostWithin, by decide, by decide, ?_, ?_, hSec⟩
      · rw [h_fuel_eq]; simpa [candidateContract, wasmCanonSearchArgminMod] using hexec
      · change decodeWasmScalarOutcome 8#32 (readBytes finalMem standardPrivateLayout.outputRegion.base 8) = _
        rw [hOutRead]
        exact decodeWasmScalarOutcome_ok_8 res.reply
      · refine ⟨rfl, rfl, rfl, [("xs", .seq (xs.map wordToCanonVal))], rfl, rfl, ?_⟩
        simpa [wordToCanonVal] using eval_argmin_ensure xs res.reply.toNat hMax hidxLt
          (fun j hj => by
            rw [list_getD_eq_getElem xs 0#64 hidxLt, list_getD_eq_getElem xs 0#64 hj]
            exact hAllLe j hj)
          (fun j hj => by
            rw [list_getD_eq_getElem xs 0#64 hidxLt, list_getD_eq_getElem xs 0#64 (by omega)]
            exact hPrevLt j (by omega) hj)
    · intro xs entropyBytes mem1 mem2 hMin hMax hPg1 hSz1 hPg2 hSz2 _ hEnt _ _ inputBytes m1 m2 ret1 f1 c1 ret2 f2 c2 h1 h2
      obtain ⟨res, heval, hst1, _⟩ := searchArgminIR_correct xs hMin hMax
      dsimp only [inputBytes, m1, m2] at h1 h2
      rw [h_fuel_eq] at h1 h2
      exact compileIRToWasmCanonPureSeq_secret_ni searchArgminIR searchArgminIR_wf 1 1024
        (by decide) xs hMin hMax entropyBytes hEnt mem1 mem2 hPg1 hSz1 hPg2 hSz2
        heval hst1 ret1 f1 c1 ret2 f2 c2
        (by simpa [candidateContract, wasmCanonSearchArgminMod] using h1)
        (by simpa [candidateContract, wasmCanonSearchArgminMod] using h2)

theorem candidate_budget_ok_aux :
    WithinBudgetWasmCanon canonicalBehavior canonicalDeploy candidateContract
      candidateCostBound 1 1024 := by
  refine ⟨rfl, rfl, rfl, rfl, standardPrivateLayout_valid, by decide,
          ⟨by decide, by decide, by decide, by decide⟩, by decide, by decide, by decide,
          trivial, ?_, fun kv hkv => by cases hkv⟩
  intro n _ _
  refine ⟨?_, ?_⟩
  · unfold wasmCostWithinBound wasmCostToCoreCostVec
    simp [candidateContract, candidateCostBound, CostBound.eval, AxisBound.eval, ceilDiv,
          WrelaCore.Isa.Rv64.CostVec.le]
  · simp [CostBound.totalSteps, CostBound.eval, WrelaCore.Isa.Rv64.CostVec.total, AxisBound.eval,
          CanonStepBudget.toAxisBound, ceilDiv, canonicalDeploy, candidateCostBound]

theorem spec_non_vacuous_aux :
    WrelaCore.Core.Canonical.NonVacuous canonicalBehavior := by
  refine ⟨⟨[], rfl⟩,
          ⟨[], ("search_argmin", [.seq [.u64 42]]), [], .u64 0, [],
            ⟨[], rfl, ReachableFrom.refl []⟩,
            ⟨rfl, [("xs", .seq [.u64 42])], rfl, rfl⟩,
            ⟨rfl, [("xs", .seq [.u64 42])], rfl, rfl⟩,
            ⟨rfl, rfl, rfl, [("xs", .seq [.u64 42])], rfl, rfl,
              eval_argmin_ensure [42#64] 0 (by decide) (by decide)
                (fun j hj => by
                  have h0 : j = 0 := by simp at hj; omega
                  subst h0; exact Nat.le_refl _)
                (fun j hj => by omega)⟩⟩,
          ?_⟩
  rintro ⟨_, _, _, hdom, hna⟩
  rcases hdom with ⟨hnm, pEnv, hp, _⟩
  exact False.elim (hna ⟨hnm, pEnv, hp, rfl⟩)

end IRWasmSearchArgminProof

theorem candidate_total_correct :
  WrelaTargets.Isa.WasmTarget.TotalCorrectWasmCanon canonicalBehavior canonicalDeploy candidateContract candidateBytes candidateCostBound 1 1024 (some [ 0x66, 0x23, 0x44, 0x1f, 0x3f, 0x52, 0x67, 0xf6, 0x28, 0xfd, 0xf1, 0x81, 0x68, 0xd7, 0x2d, 0x83
    , 0x04, 0x0e, 0xbb, 0xf2, 0x0d, 0x02, 0xfd, 0x2a, 0x9e, 0xfc, 0x0b, 0x67, 0x1e, 0x0f, 0xf7, 0xb9 ]) :=
  candidate_total_correct_aux

theorem candidate_budget_ok :
  WrelaTargets.Isa.WasmTarget.WithinBudgetWasmCanon canonicalBehavior canonicalDeploy candidateContract candidateCostBound 1 1024 :=
  candidate_budget_ok_aux

theorem spec_non_vacuous :
  WrelaCore.Core.Canonical.NonVacuous canonicalBehavior :=
  spec_non_vacuous_aux
