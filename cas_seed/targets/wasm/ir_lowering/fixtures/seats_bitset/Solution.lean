/-
  IR-backed 6-kernel `wasm_int` proof for `cas_seed/targets/wasm/ir_lowering/fixtures/seats/spec.wrela`
  using Representation #1 (`seats_bitset`: `WrelaIRSpecLib.seatsBitsetIR`).
  Shares the EXACT IDENTICAL canonical `seats` `BehaviorId` with RV64 `seats_bitset`,
  RV64 `seats_sorted_set`, and Wasm `seats_sorted_set`.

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
  WrelaCore.Core.Canonical.CanonBehavior.transition { name := "seats", states := [{ durability := WrelaCore.Core.Canonical.CanonDurability.durable, name := "taken", ty := WrelaCore.Core.Canonical.CanonType.u64, initExpr := (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) }], handlers := [{ name := "reserve", params := [], okTy := WrelaCore.Core.Canonical.CanonType.u64, errTy := WrelaCore.Core.Canonical.CanonType.u64, dom := (WrelaCore.Core.Canonical.CanonExpr.boolLit true), accept := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.ne (WrelaCore.Core.Canonical.CanonExpr.var "taken") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 18446744073709551615)), changes := ["taken"], emits := [], ensure := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.lt (WrelaCore.Core.Canonical.CanonExpr.var "result") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 64)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.bitAnd (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.shr (WrelaCore.Core.Canonical.CanonExpr.old "taken") (WrelaCore.Core.Canonical.CanonExpr.var "result")) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.quant WrelaCore.Core.Canonical.CanonQuantKind.forallQ "j" (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) (WrelaCore.Core.Canonical.CanonExpr.var "result") (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.bitAnd (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.shr (WrelaCore.Core.Canonical.CanonExpr.old "taken") (WrelaCore.Core.Canonical.CanonExpr.var "j")) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "taken") (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.bitOr (WrelaCore.Core.Canonical.CanonExpr.old "taken") (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.shl (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1) (WrelaCore.Core.Canonical.CanonExpr.var "result"))))))) }, { name := "release", params := [{ name := "seat", ty := WrelaCore.Core.Canonical.CanonType.u64 }], okTy := WrelaCore.Core.Canonical.CanonType.u64, errTy := WrelaCore.Core.Canonical.CanonType.u64, dom := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.lt (WrelaCore.Core.Canonical.CanonExpr.var "seat") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 64)), accept := (WrelaCore.Core.Canonical.CanonExpr.boolLit true), changes := ["taken"], emits := [], ensure := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "result") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "taken") (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.bitAnd (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.shr (WrelaCore.Core.Canonical.CanonExpr.old "taken") (WrelaCore.Core.Canonical.CanonExpr.var "seat")) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.bitXor (WrelaCore.Core.Canonical.CanonExpr.old "taken") (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.shl (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1) (WrelaCore.Core.Canonical.CanonExpr.var "seat"))) (WrelaCore.Core.Canonical.CanonExpr.old "taken")))) }], invariants := [(WrelaCore.Core.Canonical.CanonExpr.boolLit true)], conserves := [], releases := [] }

def canonicalDeploy : WrelaCore.Core.Canonical.CanonDeploy :=
  { checkerVersion := 1, target := "wasm_int", stepBudget := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 65536 }, maxEffects := 0, maxMemBytes := 2359296, memoryMode := WrelaCore.Core.Canonical.CanonMemoryMode.privateMem, extraConstraints := [] }

private def expSha256 : List UInt8 :=
  [ 0x72, 0xe9, 0xa2, 0x8d, 0xa5, 0x9a, 0xed, 0x67, 0xd0, 0x24, 0x90, 0x8b, 0x70, 0xcc, 0xd8, 0x59
  , 0x10, 0x75, 0xd8, 0xad, 0x51, 0x8f, 0x44, 0x57, 0x59, 0x69, 0xfa, 0xdd, 0xde, 0xb6, 0xe8, 0xec ]

def candidateContract : WrelaTargets.Isa.WasmTarget.WasmAppContract :=
  { profile        := .wasm_int_private
    layout         := WrelaTargets.Isa.WasmTarget.standardPrivateLayout
    entryName      := "handle_frame"
    entrySig       := .i32PairToI32
    expectedDigest := some
      [ 0x72, 0xe9, 0xa2, 0x8d, 0xa5, 0x9a, 0xed, 0x67, 0xd0, 0x24, 0x90, 0x8b, 0x70, 0xcc, 0xd8, 0x59
      , 0x10, 0x75, 0xd8, 0xad, 0x51, 0x8f, 0x44, 0x57, 0x59, 0x69, 0xfa, 0xdd, 0xde, 0xb6, 0xe8, 0xec ]
    fuelLimit      := 25777
    costBound      := { alu := 16529, mem := 3348, branch := 2329, mulDiv := 0, call := 1 } }

def candidateBytes : List UInt8 :=
  List.append [ 0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00, 0x01, 0x10, 0x02, 0x60, 0x05, 0x7e, 0x7e, 0x7e
  , 0x7e, 0x7e, 0x01, 0x7e, 0x60, 0x02, 0x7f, 0x7f, 0x01, 0x7f, 0x03, 0x03, 0x02, 0x00, 0x01, 0x05
  , 0x04, 0x01, 0x01, 0x24, 0x24, 0x07, 0x19, 0x02, 0x06, 0x6d, 0x65, 0x6d, 0x6f, 0x72, 0x79, 0x02
  , 0x00, 0x0c, 0x68, 0x61, 0x6e, 0x64, 0x6c, 0x65, 0x5f, 0x66, 0x72, 0x61, 0x6d, 0x65, 0x00, 0x01
  , 0x0a, 0xb0, 0x05, 0x02 ]
  (List.append [ 0xcd, 0x02, 0x02, 0x0c, 0x7e, 0x01, 0x7f, 0x42, 0x00, 0x21, 0x05, 0x42, 0x01, 0x21, 0x06, 0x20
  , 0x05, 0xa7, 0x41, 0x03, 0x74, 0x29, 0x03, 0x80, 0xc0, 0x84, 0x01, 0x21, 0x07, 0x20, 0x01, 0x20
  , 0x05, 0x51, 0xad, 0x21, 0x08, 0x20, 0x08, 0x42, 0x00, 0x52, 0x04, 0x40, 0x42, 0x00, 0x21, 0x09
  , 0x42, 0xc0, 0x00, 0x21, 0x0a, 0x20, 0x09, 0x20, 0x0a, 0x54, 0xad, 0x21, 0x0b ]
  (List.append [ 0x03, 0x40, 0x20, 0x0b, 0x42, 0x00, 0x52, 0x04, 0x40, 0x20, 0x07, 0x20, 0x09, 0x88, 0x21, 0x0c
  , 0x20, 0x0c, 0x20, 0x06, 0x83, 0x21, 0x0c, 0x20, 0x0c, 0x20, 0x05, 0x51, 0xad, 0x21, 0x0d, 0x20
  , 0x0d, 0x42, 0x00, 0x52, 0x04, 0x40, 0x20, 0x06, 0x20, 0x09, 0x86, 0x21, 0x0c, 0x20, 0x07, 0x20
  , 0x0c, 0x84, 0x21, 0x07, 0x20, 0x05, 0xa7, 0x41, 0x03, 0x74, 0x20, 0x07, 0x37, 0x03, 0x80, 0x80
  , 0x85, 0x01, 0x41, 0x80, 0x80, 0x87, 0x01, 0x42, 0x01, 0x37, 0x03, 0x00, 0x41, 0x80, 0x80, 0x87
  , 0x01, 0x20, 0x09, 0x37, 0x03, 0x08, 0x41, 0x80, 0x80, 0x87, 0x01, 0x20, 0x10, 0x37, 0x03, 0x10
  , 0x20, 0x09, 0x0f, 0x05, 0x0b, 0x20, 0x09, 0x20, 0x06, 0x7c, 0x21, 0x09, 0x20, 0x09, 0x20, 0x0a
  , 0x54, 0xad, 0x21, 0x0b, 0x0c, 0x01, 0x0b, 0x0b ]
  (List.append [ 0x20, 0x05, 0xa7, 0x41, 0x03, 0x74, 0x20, 0x07, 0x37, 0x03, 0x80, 0x80, 0x85, 0x01, 0x41, 0x80
  , 0x80, 0x87, 0x01, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x80, 0x80, 0x87, 0x01, 0x20, 0x06, 0x37
  , 0x03, 0x08, 0x41, 0x80, 0x80, 0x87, 0x01, 0x20, 0x10, 0x37, 0x03, 0x10, 0x20, 0x06, 0x0f, 0x05 ]
  (List.append [ 0x42, 0x7f, 0x21, 0x0e, 0x20, 0x06, 0x20, 0x02, 0x86, 0x21, 0x0c, 0x20, 0x0c, 0x20, 0x0e, 0x85
  , 0x21, 0x0c, 0x20, 0x07, 0x20, 0x0c, 0x83, 0x21, 0x07, 0x20, 0x05, 0xa7, 0x41, 0x03, 0x74, 0x20
  , 0x07, 0x37, 0x03, 0x80, 0x80, 0x85, 0x01, 0x41, 0x80, 0x80, 0x87, 0x01, 0x42, 0x01, 0x37, 0x03
  , 0x00, 0x41, 0x80, 0x80, 0x87, 0x01, 0x20, 0x05, 0x37, 0x03, 0x08, 0x41, 0x80, 0x80, 0x87, 0x01
  , 0x20, 0x10, 0x37, 0x03, 0x10, 0x20, 0x05, 0x0f, 0x0b ]
  (List.append [ 0x41, 0x80, 0x80, 0x87, 0x01, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x80, 0x80, 0x87, 0x01, 0x42
  , 0x00, 0x37, 0x03, 0x08, 0x41, 0x80, 0x80, 0x87, 0x01, 0x20, 0x10, 0x37, 0x03, 0x10, 0x42, 0x00
  , 0x0b ]
  (List.append [ 0xde, 0x02, 0x02, 0x02, 0x7f, 0x03, 0x7e, 0x20, 0x00, 0x41, 0x01, 0x49, 0x04, 0x40, 0x41, 0x7f
  , 0x0f, 0x0b, 0x20, 0x00, 0x41, 0x02, 0x4b, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x20, 0x01, 0x41
  , 0x07, 0x71, 0x41, 0x00, 0x47, 0x04, 0x40, 0x41, 0x7e, 0x0f, 0x0b, 0x20, 0x01, 0x41, 0x18, 0x4b
  , 0x04, 0x40, 0x41, 0x7e, 0x0f, 0x0b ]
  (List.append [ 0x20, 0x01, 0x41, 0x08, 0x4f, 0x04, 0x40, 0x41, 0x00, 0x29, 0x03, 0x80, 0x40, 0x21, 0x04, 0x0b
  , 0x20, 0x01, 0x41, 0x10, 0x4f, 0x04, 0x40, 0x41, 0x08, 0x29, 0x03, 0x80, 0x40, 0x21, 0x05, 0x0b
  , 0x20, 0x01, 0x41, 0x18, 0x4f, 0x04, 0x40, 0x41, 0x10, 0x29, 0x03, 0x80, 0x40, 0x21, 0x06, 0x0b ]
  (List.append [ 0x41, 0x00, 0x21, 0x02, 0x03, 0x40, 0x20, 0x02, 0x41, 0x80, 0xc0, 0x00, 0x49, 0x04, 0x40, 0x20
  , 0x02, 0x42, 0x00, 0x37, 0x03, 0x80, 0xc0, 0x84, 0x01, 0x20, 0x02, 0x42, 0x00, 0x37, 0x03, 0x80
  , 0x80, 0x85, 0x01, 0x20, 0x02, 0x42, 0x00, 0x37, 0x03, 0x80, 0x80, 0x86, 0x01, 0x20, 0x02, 0x41
  , 0x08, 0x6a, 0x21, 0x02, 0x0c, 0x01, 0x0b, 0x0b ]
  (List.append [ 0x41, 0x08, 0x21, 0x03, 0x41, 0x00, 0x21, 0x02, 0x03, 0x40, 0x20, 0x02, 0x20, 0x03, 0x49, 0x04
  , 0x40, 0x20, 0x02, 0x20, 0x02, 0x29, 0x03, 0x80, 0x20, 0x37, 0x03, 0x80, 0xc0, 0x84, 0x01, 0x20
  , 0x02, 0x41, 0x08, 0x6a, 0x21, 0x02, 0x0c, 0x01, 0x0b, 0x0b ]
  (List.append [ 0x42, 0x01, 0x20, 0x00, 0x41, 0x01, 0x6b, 0xad, 0x20, 0x04, 0x20, 0x05, 0x20, 0x06, 0x10, 0x00
  , 0x1a, 0x41, 0x00, 0x29, 0x03, 0x80, 0x80, 0x87, 0x01, 0x50, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b ]
  (List.append [ 0x41, 0x08, 0x21, 0x03, 0x41, 0x00, 0x21, 0x02, 0x03, 0x40, 0x20, 0x02, 0x20, 0x03, 0x49, 0x04
  , 0x40, 0x20, 0x02, 0x20, 0x02, 0x29, 0x03, 0x80, 0x80, 0x85, 0x01, 0x37, 0x03, 0x80, 0x20, 0x20
  , 0x02, 0x41, 0x08, 0x6a, 0x21, 0x02, 0x0c, 0x01, 0x0b, 0x0b ]
  ([ 0x41, 0x00, 0x41, 0x00, 0x29, 0x03, 0x88, 0x80, 0x87, 0x01, 0x37, 0x03, 0x80, 0x80, 0x41, 0x41
  , 0x00, 0x29, 0x03, 0x90, 0x80, 0x87, 0x01, 0xa7, 0x41, 0x05, 0x74, 0x21, 0x03, 0x41, 0x00, 0x21
  , 0x02, 0x03, 0x40, 0x20, 0x02, 0x20, 0x03, 0x49, 0x04, 0x40, 0x20, 0x02, 0x20, 0x02, 0x29, 0x03
  , 0x80, 0xc0, 0x85, 0x01, 0x37, 0x03, 0x80, 0xc0, 0x81, 0x01, 0x20, 0x02, 0x41, 0x08, 0x6a, 0x21
  , 0x02, 0x0c, 0x01, 0x0b, 0x0b, 0x20, 0x03, 0x41, 0x18, 0x74, 0x41, 0x08, 0x72, 0x0b ]))))))))))))

def candidateCostBound : WrelaCore.Constitution.CostBound :=
  { alu := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 16529 },
    mem := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 3348 },
    branch := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 2330 },
    mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } }

theorem candidate_bytes_exact :
  candidateBytes =
    List.append [ 0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00, 0x01, 0x10, 0x02, 0x60, 0x05, 0x7e, 0x7e, 0x7e
    , 0x7e, 0x7e, 0x01, 0x7e, 0x60, 0x02, 0x7f, 0x7f, 0x01, 0x7f, 0x03, 0x03, 0x02, 0x00, 0x01, 0x05
    , 0x04, 0x01, 0x01, 0x24, 0x24, 0x07, 0x19, 0x02, 0x06, 0x6d, 0x65, 0x6d, 0x6f, 0x72, 0x79, 0x02
    , 0x00, 0x0c, 0x68, 0x61, 0x6e, 0x64, 0x6c, 0x65, 0x5f, 0x66, 0x72, 0x61, 0x6d, 0x65, 0x00, 0x01
    , 0x0a, 0xb0, 0x05, 0x02 ]
    (List.append [ 0xcd, 0x02, 0x02, 0x0c, 0x7e, 0x01, 0x7f, 0x42, 0x00, 0x21, 0x05, 0x42, 0x01, 0x21, 0x06, 0x20
    , 0x05, 0xa7, 0x41, 0x03, 0x74, 0x29, 0x03, 0x80, 0xc0, 0x84, 0x01, 0x21, 0x07, 0x20, 0x01, 0x20
    , 0x05, 0x51, 0xad, 0x21, 0x08, 0x20, 0x08, 0x42, 0x00, 0x52, 0x04, 0x40, 0x42, 0x00, 0x21, 0x09
    , 0x42, 0xc0, 0x00, 0x21, 0x0a, 0x20, 0x09, 0x20, 0x0a, 0x54, 0xad, 0x21, 0x0b ]
    (List.append [ 0x03, 0x40, 0x20, 0x0b, 0x42, 0x00, 0x52, 0x04, 0x40, 0x20, 0x07, 0x20, 0x09, 0x88, 0x21, 0x0c
    , 0x20, 0x0c, 0x20, 0x06, 0x83, 0x21, 0x0c, 0x20, 0x0c, 0x20, 0x05, 0x51, 0xad, 0x21, 0x0d, 0x20
    , 0x0d, 0x42, 0x00, 0x52, 0x04, 0x40, 0x20, 0x06, 0x20, 0x09, 0x86, 0x21, 0x0c, 0x20, 0x07, 0x20
    , 0x0c, 0x84, 0x21, 0x07, 0x20, 0x05, 0xa7, 0x41, 0x03, 0x74, 0x20, 0x07, 0x37, 0x03, 0x80, 0x80
    , 0x85, 0x01, 0x41, 0x80, 0x80, 0x87, 0x01, 0x42, 0x01, 0x37, 0x03, 0x00, 0x41, 0x80, 0x80, 0x87
    , 0x01, 0x20, 0x09, 0x37, 0x03, 0x08, 0x41, 0x80, 0x80, 0x87, 0x01, 0x20, 0x10, 0x37, 0x03, 0x10
    , 0x20, 0x09, 0x0f, 0x05, 0x0b, 0x20, 0x09, 0x20, 0x06, 0x7c, 0x21, 0x09, 0x20, 0x09, 0x20, 0x0a
    , 0x54, 0xad, 0x21, 0x0b, 0x0c, 0x01, 0x0b, 0x0b ]
    (List.append [ 0x20, 0x05, 0xa7, 0x41, 0x03, 0x74, 0x20, 0x07, 0x37, 0x03, 0x80, 0x80, 0x85, 0x01, 0x41, 0x80
    , 0x80, 0x87, 0x01, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x80, 0x80, 0x87, 0x01, 0x20, 0x06, 0x37
    , 0x03, 0x08, 0x41, 0x80, 0x80, 0x87, 0x01, 0x20, 0x10, 0x37, 0x03, 0x10, 0x20, 0x06, 0x0f, 0x05 ]
    (List.append [ 0x42, 0x7f, 0x21, 0x0e, 0x20, 0x06, 0x20, 0x02, 0x86, 0x21, 0x0c, 0x20, 0x0c, 0x20, 0x0e, 0x85
    , 0x21, 0x0c, 0x20, 0x07, 0x20, 0x0c, 0x83, 0x21, 0x07, 0x20, 0x05, 0xa7, 0x41, 0x03, 0x74, 0x20
    , 0x07, 0x37, 0x03, 0x80, 0x80, 0x85, 0x01, 0x41, 0x80, 0x80, 0x87, 0x01, 0x42, 0x01, 0x37, 0x03
    , 0x00, 0x41, 0x80, 0x80, 0x87, 0x01, 0x20, 0x05, 0x37, 0x03, 0x08, 0x41, 0x80, 0x80, 0x87, 0x01
    , 0x20, 0x10, 0x37, 0x03, 0x10, 0x20, 0x05, 0x0f, 0x0b ]
    (List.append [ 0x41, 0x80, 0x80, 0x87, 0x01, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x80, 0x80, 0x87, 0x01, 0x42
    , 0x00, 0x37, 0x03, 0x08, 0x41, 0x80, 0x80, 0x87, 0x01, 0x20, 0x10, 0x37, 0x03, 0x10, 0x42, 0x00
    , 0x0b ]
    (List.append [ 0xde, 0x02, 0x02, 0x02, 0x7f, 0x03, 0x7e, 0x20, 0x00, 0x41, 0x01, 0x49, 0x04, 0x40, 0x41, 0x7f
    , 0x0f, 0x0b, 0x20, 0x00, 0x41, 0x02, 0x4b, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x20, 0x01, 0x41
    , 0x07, 0x71, 0x41, 0x00, 0x47, 0x04, 0x40, 0x41, 0x7e, 0x0f, 0x0b, 0x20, 0x01, 0x41, 0x18, 0x4b
    , 0x04, 0x40, 0x41, 0x7e, 0x0f, 0x0b ]
    (List.append [ 0x20, 0x01, 0x41, 0x08, 0x4f, 0x04, 0x40, 0x41, 0x00, 0x29, 0x03, 0x80, 0x40, 0x21, 0x04, 0x0b
    , 0x20, 0x01, 0x41, 0x10, 0x4f, 0x04, 0x40, 0x41, 0x08, 0x29, 0x03, 0x80, 0x40, 0x21, 0x05, 0x0b
    , 0x20, 0x01, 0x41, 0x18, 0x4f, 0x04, 0x40, 0x41, 0x10, 0x29, 0x03, 0x80, 0x40, 0x21, 0x06, 0x0b ]
    (List.append [ 0x41, 0x00, 0x21, 0x02, 0x03, 0x40, 0x20, 0x02, 0x41, 0x80, 0xc0, 0x00, 0x49, 0x04, 0x40, 0x20
    , 0x02, 0x42, 0x00, 0x37, 0x03, 0x80, 0xc0, 0x84, 0x01, 0x20, 0x02, 0x42, 0x00, 0x37, 0x03, 0x80
    , 0x80, 0x85, 0x01, 0x20, 0x02, 0x42, 0x00, 0x37, 0x03, 0x80, 0x80, 0x86, 0x01, 0x20, 0x02, 0x41
    , 0x08, 0x6a, 0x21, 0x02, 0x0c, 0x01, 0x0b, 0x0b ]
    (List.append [ 0x41, 0x08, 0x21, 0x03, 0x41, 0x00, 0x21, 0x02, 0x03, 0x40, 0x20, 0x02, 0x20, 0x03, 0x49, 0x04
    , 0x40, 0x20, 0x02, 0x20, 0x02, 0x29, 0x03, 0x80, 0x20, 0x37, 0x03, 0x80, 0xc0, 0x84, 0x01, 0x20
    , 0x02, 0x41, 0x08, 0x6a, 0x21, 0x02, 0x0c, 0x01, 0x0b, 0x0b ]
    (List.append [ 0x42, 0x01, 0x20, 0x00, 0x41, 0x01, 0x6b, 0xad, 0x20, 0x04, 0x20, 0x05, 0x20, 0x06, 0x10, 0x00
    , 0x1a, 0x41, 0x00, 0x29, 0x03, 0x80, 0x80, 0x87, 0x01, 0x50, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b ]
    (List.append [ 0x41, 0x08, 0x21, 0x03, 0x41, 0x00, 0x21, 0x02, 0x03, 0x40, 0x20, 0x02, 0x20, 0x03, 0x49, 0x04
    , 0x40, 0x20, 0x02, 0x20, 0x02, 0x29, 0x03, 0x80, 0x80, 0x85, 0x01, 0x37, 0x03, 0x80, 0x20, 0x20
    , 0x02, 0x41, 0x08, 0x6a, 0x21, 0x02, 0x0c, 0x01, 0x0b, 0x0b ]
    ([ 0x41, 0x00, 0x41, 0x00, 0x29, 0x03, 0x88, 0x80, 0x87, 0x01, 0x37, 0x03, 0x80, 0x80, 0x41, 0x41
    , 0x00, 0x29, 0x03, 0x90, 0x80, 0x87, 0x01, 0xa7, 0x41, 0x05, 0x74, 0x21, 0x03, 0x41, 0x00, 0x21
    , 0x02, 0x03, 0x40, 0x20, 0x02, 0x20, 0x03, 0x49, 0x04, 0x40, 0x20, 0x02, 0x20, 0x02, 0x29, 0x03
    , 0x80, 0xc0, 0x85, 0x01, 0x37, 0x03, 0x80, 0xc0, 0x81, 0x01, 0x20, 0x02, 0x41, 0x08, 0x6a, 0x21
    , 0x02, 0x0c, 0x01, 0x0b, 0x0b, 0x20, 0x03, 0x41, 0x18, 0x74, 0x41, 0x08, 0x72, 0x0b ])))))))))))) :=
  rfl

theorem candidate_cost_exact :
  candidateCostBound = { alu := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 16529 }, mem := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 3348 }, branch := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 2330 }, mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } } :=
  rfl

section IRSeatsBitsetWasmProof

private def bHdr : List UInt8 :=
  [ 0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00, 0x01, 0x10, 0x02, 0x60, 0x05, 0x7e, 0x7e, 0x7e
  , 0x7e, 0x7e, 0x01, 0x7e, 0x60, 0x02, 0x7f, 0x7f, 0x01, 0x7f, 0x03, 0x03, 0x02, 0x00, 0x01, 0x05
  , 0x04, 0x01, 0x01, 0x24, 0x24, 0x07, 0x19, 0x02, 0x06, 0x6d, 0x65, 0x6d, 0x6f, 0x72, 0x79, 0x02
  , 0x00, 0x0c, 0x68, 0x61, 0x6e, 0x64, 0x6c, 0x65, 0x5f, 0x66, 0x72, 0x61, 0x6d, 0x65, 0x00, 0x01
  , 0x0a, 0xb0, 0x05, 0x02 ]
private def bF0_0 : List UInt8 :=
  [ 0xcd, 0x02, 0x02, 0x0c, 0x7e, 0x01, 0x7f, 0x42, 0x00, 0x21, 0x05, 0x42, 0x01, 0x21, 0x06, 0x20
  , 0x05, 0xa7, 0x41, 0x03, 0x74, 0x29, 0x03, 0x80, 0xc0, 0x84, 0x01, 0x21, 0x07, 0x20, 0x01, 0x20
  , 0x05, 0x51, 0xad, 0x21, 0x08, 0x20, 0x08, 0x42, 0x00, 0x52, 0x04, 0x40, 0x42, 0x00, 0x21, 0x09
  , 0x42, 0xc0, 0x00, 0x21, 0x0a, 0x20, 0x09, 0x20, 0x0a, 0x54, 0xad, 0x21, 0x0b ]
private def bF0_1 : List UInt8 :=
  [ 0x03, 0x40, 0x20, 0x0b, 0x42, 0x00, 0x52, 0x04, 0x40, 0x20, 0x07, 0x20, 0x09, 0x88, 0x21, 0x0c
  , 0x20, 0x0c, 0x20, 0x06, 0x83, 0x21, 0x0c, 0x20, 0x0c, 0x20, 0x05, 0x51, 0xad, 0x21, 0x0d, 0x20
  , 0x0d, 0x42, 0x00, 0x52, 0x04, 0x40, 0x20, 0x06, 0x20, 0x09, 0x86, 0x21, 0x0c, 0x20, 0x07, 0x20
  , 0x0c, 0x84, 0x21, 0x07, 0x20, 0x05, 0xa7, 0x41, 0x03, 0x74, 0x20, 0x07, 0x37, 0x03, 0x80, 0x80
  , 0x85, 0x01, 0x41, 0x80, 0x80, 0x87, 0x01, 0x42, 0x01, 0x37, 0x03, 0x00, 0x41, 0x80, 0x80, 0x87
  , 0x01, 0x20, 0x09, 0x37, 0x03, 0x08, 0x41, 0x80, 0x80, 0x87, 0x01, 0x20, 0x10, 0x37, 0x03, 0x10
  , 0x20, 0x09, 0x0f, 0x05, 0x0b, 0x20, 0x09, 0x20, 0x06, 0x7c, 0x21, 0x09, 0x20, 0x09, 0x20, 0x0a
  , 0x54, 0xad, 0x21, 0x0b, 0x0c, 0x01, 0x0b, 0x0b ]
private def bF0_2 : List UInt8 :=
  [ 0x20, 0x05, 0xa7, 0x41, 0x03, 0x74, 0x20, 0x07, 0x37, 0x03, 0x80, 0x80, 0x85, 0x01, 0x41, 0x80
  , 0x80, 0x87, 0x01, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x80, 0x80, 0x87, 0x01, 0x20, 0x06, 0x37
  , 0x03, 0x08, 0x41, 0x80, 0x80, 0x87, 0x01, 0x20, 0x10, 0x37, 0x03, 0x10, 0x20, 0x06, 0x0f, 0x05 ]
private def bF0_3 : List UInt8 :=
  [ 0x42, 0x7f, 0x21, 0x0e, 0x20, 0x06, 0x20, 0x02, 0x86, 0x21, 0x0c, 0x20, 0x0c, 0x20, 0x0e, 0x85
  , 0x21, 0x0c, 0x20, 0x07, 0x20, 0x0c, 0x83, 0x21, 0x07, 0x20, 0x05, 0xa7, 0x41, 0x03, 0x74, 0x20
  , 0x07, 0x37, 0x03, 0x80, 0x80, 0x85, 0x01, 0x41, 0x80, 0x80, 0x87, 0x01, 0x42, 0x01, 0x37, 0x03
  , 0x00, 0x41, 0x80, 0x80, 0x87, 0x01, 0x20, 0x05, 0x37, 0x03, 0x08, 0x41, 0x80, 0x80, 0x87, 0x01
  , 0x20, 0x10, 0x37, 0x03, 0x10, 0x20, 0x05, 0x0f, 0x0b ]
private def bF0_4 : List UInt8 :=
  [ 0x41, 0x80, 0x80, 0x87, 0x01, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x80, 0x80, 0x87, 0x01, 0x42
  , 0x00, 0x37, 0x03, 0x08, 0x41, 0x80, 0x80, 0x87, 0x01, 0x20, 0x10, 0x37, 0x03, 0x10, 0x42, 0x00
  , 0x0b ]
private def bF1_0 : List UInt8 :=
  [ 0xde, 0x02, 0x02, 0x02, 0x7f, 0x03, 0x7e, 0x20, 0x00, 0x41, 0x01, 0x49, 0x04, 0x40, 0x41, 0x7f
  , 0x0f, 0x0b, 0x20, 0x00, 0x41, 0x02, 0x4b, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x20, 0x01, 0x41
  , 0x07, 0x71, 0x41, 0x00, 0x47, 0x04, 0x40, 0x41, 0x7e, 0x0f, 0x0b, 0x20, 0x01, 0x41, 0x18, 0x4b
  , 0x04, 0x40, 0x41, 0x7e, 0x0f, 0x0b ]
private def bF1_1 : List UInt8 :=
  [ 0x20, 0x01, 0x41, 0x08, 0x4f, 0x04, 0x40, 0x41, 0x00, 0x29, 0x03, 0x80, 0x40, 0x21, 0x04, 0x0b
  , 0x20, 0x01, 0x41, 0x10, 0x4f, 0x04, 0x40, 0x41, 0x08, 0x29, 0x03, 0x80, 0x40, 0x21, 0x05, 0x0b
  , 0x20, 0x01, 0x41, 0x18, 0x4f, 0x04, 0x40, 0x41, 0x10, 0x29, 0x03, 0x80, 0x40, 0x21, 0x06, 0x0b ]
private def bF1_2 : List UInt8 :=
  [ 0x41, 0x00, 0x21, 0x02, 0x03, 0x40, 0x20, 0x02, 0x41, 0x80, 0xc0, 0x00, 0x49, 0x04, 0x40, 0x20
  , 0x02, 0x42, 0x00, 0x37, 0x03, 0x80, 0xc0, 0x84, 0x01, 0x20, 0x02, 0x42, 0x00, 0x37, 0x03, 0x80
  , 0x80, 0x85, 0x01, 0x20, 0x02, 0x42, 0x00, 0x37, 0x03, 0x80, 0x80, 0x86, 0x01, 0x20, 0x02, 0x41
  , 0x08, 0x6a, 0x21, 0x02, 0x0c, 0x01, 0x0b, 0x0b ]
private def bF1_3 : List UInt8 :=
  [ 0x41, 0x08, 0x21, 0x03, 0x41, 0x00, 0x21, 0x02, 0x03, 0x40, 0x20, 0x02, 0x20, 0x03, 0x49, 0x04
  , 0x40, 0x20, 0x02, 0x20, 0x02, 0x29, 0x03, 0x80, 0x20, 0x37, 0x03, 0x80, 0xc0, 0x84, 0x01, 0x20
  , 0x02, 0x41, 0x08, 0x6a, 0x21, 0x02, 0x0c, 0x01, 0x0b, 0x0b ]
private def bF1_4 : List UInt8 :=
  [ 0x42, 0x01, 0x20, 0x00, 0x41, 0x01, 0x6b, 0xad, 0x20, 0x04, 0x20, 0x05, 0x20, 0x06, 0x10, 0x00
  , 0x1a, 0x41, 0x00, 0x29, 0x03, 0x80, 0x80, 0x87, 0x01, 0x50, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b ]
private def bF1_5 : List UInt8 :=
  [ 0x41, 0x08, 0x21, 0x03, 0x41, 0x00, 0x21, 0x02, 0x03, 0x40, 0x20, 0x02, 0x20, 0x03, 0x49, 0x04
  , 0x40, 0x20, 0x02, 0x20, 0x02, 0x29, 0x03, 0x80, 0x80, 0x85, 0x01, 0x37, 0x03, 0x80, 0x20, 0x20
  , 0x02, 0x41, 0x08, 0x6a, 0x21, 0x02, 0x0c, 0x01, 0x0b, 0x0b ]
private def bF1_6 : List UInt8 :=
  [ 0x41, 0x00, 0x41, 0x00, 0x29, 0x03, 0x88, 0x80, 0x87, 0x01, 0x37, 0x03, 0x80, 0x80, 0x41, 0x41
  , 0x00, 0x29, 0x03, 0x90, 0x80, 0x87, 0x01, 0xa7, 0x41, 0x05, 0x74, 0x21, 0x03, 0x41, 0x00, 0x21
  , 0x02, 0x03, 0x40, 0x20, 0x02, 0x20, 0x03, 0x49, 0x04, 0x40, 0x20, 0x02, 0x20, 0x02, 0x29, 0x03
  , 0x80, 0xc0, 0x85, 0x01, 0x37, 0x03, 0x80, 0xc0, 0x81, 0x01, 0x20, 0x02, 0x41, 0x08, 0x6a, 0x21
  , 0x02, 0x0c, 0x01, 0x0b, 0x0b, 0x20, 0x03, 0x41, 0x18, 0x74, 0x41, 0x08, 0x72, 0x0b ]

private noncomputable def dropSeq : Nat → IRStmt → IRStmt
  | 0, s => s
  | n + 1, .seq _ t => dropSeq n t
  | _ + 1, s => s

private noncomputable def takeSeq : Nat → IRStmt → IRStmt
  | 0, _ => .nop
  | 1, .seq a _ => a
  | 1, s => s
  | n + 1, .seq a b => .seq a (takeSeq n b)
  | _ + 1, s => s

private noncomputable def ifT : IRStmt → IRStmt | .ifThenElse _ t _ => t | s => s
private noncomputable def ifE : IRStmt → IRStmt | .ifThenElse _ _ e => e | s => s

private noncomputable def sbPre : IRStmt := takeSeq 4 seatsBitsetIR.body
private noncomputable def sbIf : IRStmt := dropSeq 4 seatsBitsetIR.body
private noncomputable def sbRes : IRStmt := ifT sbIf
private noncomputable def sbRel : IRStmt := ifE sbIf
private noncomputable def sbResPre : IRStmt := takeSeq 3 sbRes
private noncomputable def sbResLoop : IRStmt := takeSeq 1 (dropSeq 3 sbRes)
private noncomputable def sbResPost : IRStmt := dropSeq 4 sbRes

private theorem h_sb0 :
    encodeU32Leb 333 ++
    encodeVec encodeLocalDecl (compileFuncBody seatsBitsetIR).locals ++
    encodeInstrs (compileStmt .machine sbPre) ++
    encodeInstrs [.local_get 8, .i64_const 0#64, .i64_ne] ++ [0x04, 0x40] ++
    encodeInstrs (compileStmt .machine sbResPre) = bF0_0 := by
  simp only [sbPre, sbResPre, sbRes, sbIf, takeSeq, dropSeq, ifT, seatsBitsetIR, IRStmt.seqList,
    compileFuncBody, compileStmt, compileBinOp, encodeInstrs_append_eq]
  rfl

private theorem h_sb1 : encodeInstrs (compileStmt .machine sbResLoop) = bF0_1 := by
  simp only [sbResLoop, sbRes, sbIf, takeSeq, dropSeq, ifT, seatsBitsetIR, IRStmt.seqList,
    compileStmt, compileBinOp]
  rfl

private theorem h_sb2 :
    encodeInstrs (compileStmt .machine sbResPost) ++ [0x05] = bF0_2 := by
  simp only [sbResPost, sbRes, sbIf, dropSeq, ifT, seatsBitsetIR, IRStmt.seqList,
    compileStmt, encodeInstrs_append_eq]
  rfl

private theorem h_sb3 :
    encodeInstrs (compileStmt .machine sbRel) ++ [0x0b] = bF0_3 := by
  simp only [sbRel, sbIf, dropSeq, ifE, seatsBitsetIR, IRStmt.seqList,
    compileStmt, compileBinOp, encodeInstrs_append_eq]
  rfl

private theorem h_sb4 : encodeInstrs compileEpilogue ++ [0x0b] = bF0_4 := rfl

private theorem h_f0_bytes :
    encodeFuncBody (compileFuncBody seatsBitsetIR) =
      bF0_0 ++ bF0_1 ++ bF0_2 ++ bF0_3 ++ bF0_4 := by
  have hstmt : compileStmt .machine seatsBitsetIR.body =
      compileStmt .machine sbPre ++
      [.local_get 8, .i64_const 0#64, .i64_ne,
       .if_ .empty
         (compileStmt .machine sbResPre ++ compileStmt .machine sbResLoop ++ compileStmt .machine sbResPost)
         (some (compileStmt .machine sbRel))] := by
    have hsp : seatsBitsetIR.body =
        .seq (.assignConst 5 0#64) (.seq (.assignConst 6 1#64)
          (.seq (.loadWord 7 .inBuf 5) (.seq (.assignBinOp 8 .eq 1 5) (.ifThenElse 8 sbRes sbRel)))) := rfl
    have hpre : sbPre =
        .seq (.assignConst 5 0#64) (.seq (.assignConst 6 1#64)
          (.seq (.loadWord 7 .inBuf 5) (.assignBinOp 8 .eq 1 5))) := rfl
    have hres : sbRes =
        .seq (.assignConst 9 0#64) (.seq (.assignConst 10 64#64)
          (.seq (.assignBinOp 11 .ult 9 10) (.seq sbResLoop sbResPost))) := rfl
    have hrp : sbResPre =
        .seq (.assignConst 9 0#64) (.seq (.assignConst 10 64#64) (.assignBinOp 11 .ult 9 10)) := rfl
    rw [hsp, hpre, hres, hrp]
    simp only [compileStmt, List.append_assoc]
  have hpay : encodeFuncBodyPayload (compileFuncBody seatsBitsetIR) =
      encodeVec encodeLocalDecl (compileFuncBody seatsBitsetIR).locals ++
        encodeInstrs (compileStmt .machine sbPre) ++
        encodeInstrs [.local_get 8, .i64_const 0#64, .i64_ne] ++ [0x04, 0x40] ++
        encodeInstrs (compileStmt .machine sbResPre) ++
        bF0_1 ++ bF0_2 ++ bF0_3 ++ bF0_4 := by
    unfold encodeFuncBodyPayload compileFuncBody compileProgBody
    rw [show seatsBitsetIR.mode = .machine from rfl, hstmt]
    have hsplit1 :
        ([.local_get 8, .i64_const 0#64, .i64_ne,
          .if_ .empty
            (compileStmt .machine sbResPre ++ compileStmt .machine sbResLoop ++ compileStmt .machine sbResPost)
            (some (compileStmt .machine sbRel))] : List Instr) =
        ([.local_get 8, .i64_const 0#64, .i64_ne] : List Instr) ++
        [.if_ .empty
            (compileStmt .machine sbResPre ++ compileStmt .machine sbResLoop ++ compileStmt .machine sbResPost)
            (some (compileStmt .machine sbRel))] := rfl
    rw [hsplit1]
    simp only [encodeInstrs_append_eq]
    have hifEnc :
        encodeInstrs [.if_ .empty
          (compileStmt .machine sbResPre ++ compileStmt .machine sbResLoop ++ compileStmt .machine sbResPost)
          (some (compileStmt .machine sbRel))] =
        [0x04, 0x40] ++ encodeInstrs (compileStmt .machine sbResPre) ++ bF0_1 ++ bF0_2 ++ bF0_3 := by
      simp only [encodeInstrs, encodeInstr, encodeBlockType, encodeInstrs_append_eq, List.append_nil]
      rw [h_sb1, ← h_sb2, ← h_sb3]
      simp only [List.cons_append, List.nil_append, List.append_assoc]
    rw [hifEnc, ← h_sb4]
    simp only [List.append_assoc]
  have hlen : (encodeFuncBodyPayload (compileFuncBody seatsBitsetIR)).length = 333 := by
    rw [hpay]
    have hl0 : (encodeVec encodeLocalDecl (compileFuncBody seatsBitsetIR).locals ++
        encodeInstrs (compileStmt .machine sbPre) ++
        encodeInstrs [.local_get 8, .i64_const 0#64, .i64_ne] ++ [0x04, 0x40] ++
        encodeInstrs (compileStmt .machine sbResPre)).length = 59 := by
      simp only [sbPre, sbResPre, sbRes, sbIf, takeSeq, dropSeq, ifT, seatsBitsetIR, IRStmt.seqList,
        compileFuncBody, compileStmt, compileBinOp, encodeInstrs_append_eq, List.length_append]
      rfl
    have hAssoc :
        (encodeVec encodeLocalDecl (compileFuncBody seatsBitsetIR).locals ++
          encodeInstrs (compileStmt .machine sbPre) ++
          encodeInstrs [.local_get 8, .i64_const 0#64, .i64_ne] ++ [0x04, 0x40] ++
          encodeInstrs (compileStmt .machine sbResPre) ++
          bF0_1 ++ bF0_2 ++ bF0_3 ++ bF0_4).length =
        (encodeVec encodeLocalDecl (compileFuncBody seatsBitsetIR).locals ++
          encodeInstrs (compileStmt .machine sbPre) ++
          encodeInstrs [.local_get 8, .i64_const 0#64, .i64_ne] ++ [0x04, 0x40] ++
          encodeInstrs (compileStmt .machine sbResPre)).length +
          bF0_1.length + bF0_2.length + bF0_3.length + bF0_4.length := by
      simp only [List.length_append]
    have hl1 : bF0_1.length = 120 := rfl
    have hl2 : bF0_2.length = 48 := rfl
    have hl3 : bF0_3.length = 73 := rfl
    have hl4 : bF0_4.length = 33 := rfl
    rw [hAssoc, hl0, hl1, hl2, hl3, hl4]
  unfold encodeFuncBody; dsimp only
  rw [hlen, hpay]
  simp only [← List.append_assoc, h_sb0]

private theorem h_f1_bytes :
    encodeFuncBody (compileMachineHandleFrame 1 2) =
      bF1_0 ++ bF1_1 ++ bF1_2 ++ bF1_3 ++ bF1_4 ++ bF1_5 ++ bF1_6 := by
  let p1 : List Instr :=
    [ .local_get 0, .i32_const 1#32, .i32_lt_u, .if_ .empty [.i32_const 0xFFFFFFFF#32, .return_] none
    , .local_get 0, .i32_const (BitVec.ofNat 32 2), .i32_gt_u, .if_ .empty [.i32_const 0xFFFFFFFF#32, .return_] none
    , .local_get 1, .i32_const 7#32, .i32_and, .i32_const 0#32, .i32_ne, .if_ .empty [.i32_const 0xFFFFFFFE#32, .return_] none
    , .local_get 1, .i32_const 24#32, .i32_gt_u, .if_ .empty [.i32_const 0xFFFFFFFE#32, .return_] none ]
  let p2 : List Instr :=
    [ .local_get 1, .i32_const 8#32, .i32_ge_u, .if_ .empty [.i32_const 0#32, .i64_load (i64MemArg CANON_INPUT_BASE), .local_set 4] none
    , .local_get 1, .i32_const 16#32, .i32_ge_u, .if_ .empty [.i32_const 8#32, .i64_load (i64MemArg CANON_INPUT_BASE), .local_set 5] none
    , .local_get 1, .i32_const 24#32, .i32_ge_u, .if_ .empty [.i32_const 16#32, .i64_load (i64MemArg CANON_INPUT_BASE), .local_set 6] none ]
  let p4 : List Instr := [ .i32_const (BitVec.ofNat 32 (1 * 8)), .local_set 3 ] ++ copyWordsLoop CANON_STATE_BASE WASM_IN_BASE 3
  let p5 : List Instr :=
    [ .i64_const (BitVec.ofNat 64 1)
    , .local_get 0, .i32_const 1#32, .i32_sub, .i64_extend_i32_u
    , .local_get 4, .local_get 5, .local_get 6
    , .call 0, .drop
    , .i32_const 0#32, .i64_load (i64MemArg WASM_RET_BASE), .i64_eqz
    , .if_ .empty [.i32_const 0xFFFFFFFF#32, .return_] none ]
  let p6 : List Instr := [ .i32_const (BitVec.ofNat 32 (1 * 8)), .local_set 3 ] ++ copyWordsLoop WASM_OUT_BASE CANON_STATE_BASE 3
  let p7 : List Instr :=
    [ .i32_const 0#32, .i32_const 0#32, .i64_load (i64MemArg (WASM_RET_BASE + 8))
    , .i64_store (i64MemArg CANON_OUTPUT_BASE)
    , .i32_const 0#32, .i64_load (i64MemArg (WASM_RET_BASE + 16))
    , .i32_wrap_i64, .i32_const 5#32, .i32_shl, .local_set 3 ]
    ++ copyWordsLoop WASM_EFFECT_BASE CANON_EFFECT_BASE 3
    ++ [ .local_get 3, .i32_const 24#32, .i32_shl, .i32_const 8#32, .i32_or ]
  have h1 : encodeU32Leb 350 ++ encodeVec encodeLocalDecl (compileMachineHandleFrame 1 2).locals ++ encodeInstrs p1 = bF1_0 := rfl
  have h2 : encodeInstrs p2 = bF1_1 := rfl
  have h3 : encodeInstrs zeroIrScratchLoop = bF1_2 := rfl
  have h4 : encodeInstrs p4 = bF1_3 := rfl
  have h5 : encodeInstrs p5 = bF1_4 := rfl
  have h6 : encodeInstrs p6 = bF1_5 := rfl
  have h7 : encodeInstrs p7 ++ [0x0b] = bF1_6 := rfl
  have hbody : (compileMachineHandleFrame 1 2).body =
      p1 ++ p2 ++ zeroIrScratchLoop ++ p4 ++ p5 ++ p6 ++ p7 := by
    simp [compileMachineHandleFrame, p1, p2, p4, p5, p6, p7, List.append_assoc]
  have hpay : encodeFuncBodyPayload (compileMachineHandleFrame 1 2) =
      encodeVec encodeLocalDecl (compileMachineHandleFrame 1 2).locals ++
        encodeInstrs p1 ++ bF1_1 ++ bF1_2 ++ bF1_3 ++ bF1_4 ++ bF1_5 ++ bF1_6 := by
    unfold encodeFuncBodyPayload
    rw [hbody]
    simp only [encodeInstrs_append_eq, List.append_assoc, h2, h3, h4, h5, h6, h7]
  have hlen : (encodeFuncBodyPayload (compileMachineHandleFrame 1 2)).length = 350 := by
    rw [hpay]
    have hl1 : (encodeVec encodeLocalDecl (compileMachineHandleFrame 1 2).locals ++ encodeInstrs p1).length = 52 := rfl
    simp only [List.length_append] at hl1 ⊢
    rw [show (encodeVec encodeLocalDecl (compileMachineHandleFrame 1 2).locals).length + (encodeInstrs p1).length = 52 from hl1]
    rfl
  unfold encodeFuncBody; dsimp only
  rw [hlen, hpay]
  simp only [← List.append_assoc, h1]

private theorem candidateBytes_eq_compiled :
    candidateBytes = wasmCanonSeatsBitsetBytes := by
  unfold wasmCanonSeatsBitsetBytes encodeModule encodeCodeSec
  rw [encodeExportSec_canon wasmCanonSeatsBitsetMod rfl]
  simp only [wasmCanonSeatsBitsetMod, compileIRToWasmCanonMachine, List.isEmpty_cons,
    Bool.false_eq_true, ↓reduceIte, encodeSection, encodeVec, List.length_cons, List.length_nil,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, h_f0_bytes, h_f1_bytes]
  have hLenCode : (encodeU32Leb (0 + 1 + 1) ++
      (bF0_0 ++ bF0_1 ++ bF0_2 ++ bF0_3 ++ bF0_4 ++
       (bF1_0 ++ bF1_1 ++ bF1_2 ++ bF1_3 ++ bF1_4 ++ bF1_5 ++ bF1_6))).length = 688 := by
    have l0 : (encodeU32Leb (0 + 1 + 1)).length = 1 := rfl
    have l1 : bF0_0.length = 61 := rfl
    have l2 : bF0_1.length = 120 := rfl
    have l3 : bF0_2.length = 48 := rfl
    have l4 : bF0_3.length = 73 := rfl
    have l5 : bF0_4.length = 33 := rfl
    have l6 : bF1_0.length = 54 := rfl
    have l7 : bF1_1.length = 48 := rfl
    have l8 : bF1_2.length = 56 := rfl
    have l9 : bF1_3.length = 42 := rfl
    have l10 : bF1_4.length = 32 := rfl
    have l11 : bF1_5.length = 42 := rfl
    have l12 : bF1_6.length = 78 := rfl
    simp only [List.length_append, l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12]
  rw [hLenCode]
  have hHdrEq :
      WASM_MAGIC ++ WASM_VERSION ++
        encodeTypeSec { types := [wrelaEntryType, WrelaIRToWasm.handleFrameType], funcs := [0, 1],
                        memory := some { minPages := WASM_PAGES, maxPages := WASM_PAGES },
                        exports := [{ name := "memory", desc := .mem 0 }, { name := "handle_frame", desc := .func 1 }],
                        codes := [compileFuncBody seatsBitsetIR, compileMachineHandleFrame 1 2] } ++
        encodeFuncSec { types := [wrelaEntryType, WrelaIRToWasm.handleFrameType], funcs := [0, 1],
                        memory := some { minPages := WASM_PAGES, maxPages := WASM_PAGES },
                        exports := [{ name := "memory", desc := .mem 0 }, { name := "handle_frame", desc := .func 1 }],
                        codes := [compileFuncBody seatsBitsetIR, compileMachineHandleFrame 1 2] } ++
        encodeMemSec { types := [wrelaEntryType, WrelaIRToWasm.handleFrameType], funcs := [0, 1],
                       memory := some { minPages := WASM_PAGES, maxPages := WASM_PAGES },
                       exports := [{ name := "memory", desc := .mem 0 }, { name := "handle_frame", desc := .func 1 }],
                       codes := [compileFuncBody seatsBitsetIR, compileMachineHandleFrame 1 2] } ++
        [0x07, 0x19, 0x02, 0x06, 0x6d, 0x65, 0x6d, 0x6f, 0x72, 0x79, 0x02, 0x00,
         0x0c, 0x68, 0x61, 0x6e, 0x64, 0x6c, 0x65, 0x5f, 0x66, 0x72, 0x61, 0x6d, 0x65, 0x00, 0x01] ++
        ([0x0a] ++ encodeU32Leb 688 ++ encodeU32Leb (0 + 1 + 1)) = bHdr := rfl
  change List.append bHdr (List.append bF0_0 (List.append bF0_1 (List.append bF0_2 (List.append bF0_3 (List.append bF0_4
    (List.append bF1_0 (List.append bF1_1 (List.append bF1_2 (List.append bF1_3 (List.append bF1_4 (List.append bF1_5 bF1_6))))))))))) = _
  simp only [List.append_eq, ← List.append_assoc] at hHdrEq ⊢
  rw [hHdrEq]

private theorem h_fuel_eq : candidateContract.fuelLimit = canonMachineFuel seatsBitsetIR 1 0 := rfl
private theorem h_cost_eq : candidateContract.costBound = canonMachineCostVec seatsBitsetIR 1 0 := rfl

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

private theorem ofNat64_toNat_eq (w : U64) : BitVec.ofNat 64 w.toNat = w :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt w.isLt])

private theorem nat_shr_mod2 (w : U64) (k : Nat) :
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

private theorem nat_or_shl1 (mask : U64) (k : Nat) :
    mask.toNat ||| (1 <<< k) % 18446744073709551616 = (mask ||| (1#64 <<< k)).toNat := by
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft]; rfl

private theorem nat_xor_shl1 (mask : U64) (k : Nat) :
    mask.toNat ^^^ (1 <<< k) % 18446744073709551616 = (mask ^^^ (1#64 <<< k)).toNat := by
  rw [BitVec.toNat_xor, BitVec.toNat_shiftLeft]; rfl

private theorem bitsetDenotes_inj (a b : U64) (h : bitsetDenotes a = bitsetDenotes b) : a = b := by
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
    (0xffffffffffffffff#64 : U64).getLsbD k = true := by
  change Nat.testBit (2 ^ 64 - 1) k = true
  rw [testBit_pow_sub_one 64 k, decide_eq_true hk]

private theorem bitset_hasFree_iff_ne_max (mask : U64) :
    (bitsetDenotes mask).hasFree ↔ mask.toNat ≠ 18446744073709551615 := by
  have hmax : (0xffffffffffffffff#64 : U64).toNat = 18446744073709551615 := rfl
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

private theorem getLsbD_one_ne_zero (j : Nat) (hj : j ≠ 0) : (1#64 : U64).getLsbD j = false := by
  cases j with
  | zero => exact absurd rfl hj
  | succ k => simp [BitVec.getLsbD_ofNat, Nat.testBit_succ]

private theorem bitset_insert_eq_or (mask : U64) (r : Seat) :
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

private theorem bitset_erase_eq (mask : U64) (s : Seat) :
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

private theorem eval_reserve_ensure (mask newMask : U64) (r : Seat)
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

private theorem eval_release_ensure (mask newMask : U64) (s : Seat)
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

private theorem validate_ok :
    validatePrivateApp candidateContract candidateBytes (some expSha256) =
      .ok ⟨wasmCanonSeatsBitsetMod⟩ := by
  rw [candidateBytes_eq_compiled]
  exact wasmCanonSeatsBitset_validatePrivateApp candidateContract expSha256 rfl rfl rfl rfl rfl

theorem candidate_total_correct_aux :
    TotalCorrectWasmCanon canonicalBehavior canonicalDeploy candidateContract
      candidateBytes candidateCostBound 1 1 (some expSha256) := by
  refine ⟨expSha256, rfl, by decide, rfl, ⟨wasmCanonSeatsBitsetMod⟩, validate_ok,
          rfl, rfl, ⟨by decide, by decide, by decide, by decide⟩, by decide, ?_, ?_⟩
  · intro kv hkv; cases hkv
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_⟩
  · intro sf hsf; simp at hsf; subst hsf; rfl
  · intro h hh; simp at hh
    rcases hh with rfl | rfl
    · exact ⟨by decide, fun p hp => (by cases hp), rfl, fun ec hec => (by cases hec)⟩
    · exact ⟨by decide, fun p hp => (by simp at hp; subst hp; rfl), rfl, fun ec hec => (by cases hec)⟩
  · intro stWords hIdx hh argWords entropyBytes initMem h hStLen hArgLen hPg hSz hEnt sEnv argVals _ hDom
    rcases stWords with _ | ⟨mask, rest⟩
    · simp at hStLen
    · cases rest with
      | cons _ _ => simp at hStLen
      | nil =>
        rcases (show hIdx = 0 ∨ hIdx = 1 by simp at hh; omega) with rfl | rfl
        · -- Handler 0: reserve()
          rcases argWords with _ | ⟨_, _⟩
          · obtain ⟨res, heval0, hStepA, hOutLen⟩ := seatsBitsetIR_eval_spec mask .reserve
            have hEffLen : res.effects.length ≤ 0 := by
              rcases hStepA with ⟨_, _, _, _, hEN⟩ | ⟨_, _, _, hEN⟩ <;> simp [hEN]
            obtain ⟨finalMem, cost, hexec, _, hFSz, hCostLe, hSec, hRejPost, hAccPost⟩ :=
              compileIRToWasmCanonMachine_simulates seatsBitsetIR seatsBitsetIR_wf 1 2
                (by decide) rfl (by decide) (by decide)
                [mask] rfl 0 (by decide) [] (by decide) entropyBytes hEnt initMem hPg hSz
                heval0 0 (by decide) hEffLen
            have hCostWithin : wasmCostWithinBound cost candidateCostBound 1 :=
              wasmCostWithinBound_of_le (h_cost_eq ▸ hCostLe) (by
                unfold wasmCostWithinBound wasmCostToCoreCostVec
                simp [candidateContract, candidateCostBound, CostBound.eval, AxisBound.eval, ceilDiv,
                      WrelaCore.Isa.Rv64.CostVec.le])
            rcases hStepA with ⟨r, hMin, hDenNew, hDecOk, hEffNil⟩ | ⟨hNoFree, hDenSame, hDecRej, hEffNil⟩
            · -- Reserve accepted
              have hResSt : res.status = 1#64 ∧ res.reply = BitVec.ofNat 64 r.val := by
                unfold decodeSeatsOutcome at hDecOk
                by_cases h1 : res.status = 1#64
                · simp [h1] at hDecOk; exact ⟨h1, hDecOk⟩
                · simp [h1] at hDecOk
              have hResStNe0 : res.status ≠ 0#64 := by rw [hResSt.1]; decide
              have hResEffLen : res.effects.length = 0 := by rw [hEffNil]; rfl
              obtain ⟨_, hStRead, hOutRead, hEffRead⟩ := hAccPost hResStNe0
              have hRetEq : (if res.status = 0#64 then 0xFFFFFFFF#32 else (BitVec.ofNat 32 (res.effects.length * 32) <<< 24) ||| 8#32) =
                  ((BitVec.ofNat 32 (0 * 32) <<< 24) ||| 8#32) := by
                simp [hResStNe0, hResEffLen]
              have hOutW : res.outWords = [res.outWords.getD 0 0#64] := by
                rcases hOW : res.outWords with _ | ⟨w0, restW⟩
                · rw [hOW] at hOutLen; cases hOutLen
                · cases restW with
                  | nil => rfl
                  | cons _ _ => rw [hOW] at hOutLen; cases hOutLen
              have hNewMask : res.outWords.getD 0 0#64 = mask ||| (1#64 <<< r.val) :=
                bitsetDenotes_inj _ _ (hDenNew.trans (bitset_insert_eq_or mask r).symm)
              have hNeMax : mask.toNat ≠ 18446744073709551615 :=
                (bitset_hasFree_iff_ne_max mask).mp ⟨r, hMin.1⟩
              have hAccP : evalProp [("taken", .u64 mask.toNat)] ([] ++ [("taken", .u64 mask.toNat)])
                  [("taken", .u64 mask.toNat)] reserveHandler.accept := by
                have hMaxR : u64InRange 18446744073709551615 = true := by decide
                unfold evalProp reserveHandler; rw [show CANON_EVAL_FUEL = 256 from rfl]
                simp [WrelaCore.Core.Canonical.evalExpr, envLookup, evalBinOp, evalValEq, hMaxR, hNeMax]
              have hRepNat : res.reply.toNat = r.val := by
                rw [hResSt.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := r.isLt; omega)]
              refine ⟨(BitVec.ofNat 32 (0 * 32) <<< 24) ||| 8#32, finalMem, cost,
                .ok (wordToCanonVal res.reply), [res.outWords.getD 0 0#64], [],
                ?_, hFSz, h_cost_eq ▸ hCostLe, hCostWithin, by decide, by decide, by decide, by decide,
                ?_, ?_, ?_, fun invE hm => by simp at hm; subst hm; rfl, ?_, hSec⟩
              · rw [h_fuel_eq]; rw [hRetEq] at hexec; simpa [candidateContract, wasmCanonSeatsBitsetMod] using hexec
              · rw [show candidateContract.layout = standardPrivateLayout from rfl, hStRead, hOutW]
                exact decodeWordsLE_encodeWordsLE [res.outWords.getD 0 0#64]
              · change decodeWasmScalarOutcome _ (readBytes finalMem standardPrivateLayout.outputRegion.base 8) = _
                rw [hOutRead]
                exact decodeWasmScalarOutcome_accept_eff 0 (by decide) res.reply
              · change decodeWasmEffects? h.emits (readBytes finalMem standardPrivateLayout.effectRegion.base 0) = _
                rw [show (0 : Nat) = res.effects.length * 32 from by rw [hResEffLen], hEffRead, hEffNil]
                exact decodeWasmEffects_empty h.emits
              · dsimp only [sEnv, argVals, h, List.getElem_cons_zero]
                simp only [wordsToStateEnv, wordToCanonVal, List.map_nil, hRepNat]
                exact ⟨reserveHandler, by simp [reserveHandler], rfl, [], rfl,
                  fun f hf hnc => by simp at hf hnc; subst hf; simp at hnc,
                  hAccP, rfl, eval_reserve_ensure mask (res.outWords.getD 0 0#64) r hMin hNewMask,
                  fun _ hc => by cases hc⟩
            · -- Reserve rejected (full)
              have hResSt0 : res.status = 0#64 := by
                have hne1 : res.status ≠ 1#64 := by
                  unfold decodeSeatsOutcome at hDecRej; intro h1; simp [h1] at hDecRej
                have hbin : res.status = 1#64 ∨ res.status = 0#64 := by
                  unfold evalIRProg at heval0
                  cases hs : evalIRStmt seatsBitsetIR.mode seatsBitsetIR.body (initIRState (IRInput.ofMachine [mask] 0#64 0#64 0#64 0#64)) with
                  | fault => simp [hs] at heval0
                  | cont _ => simp [hs] at heval0; subst heval0; exact Or.inr rfl
                  | halted r =>
                      simp [hs] at heval0; subst heval0
                      exact (by
                        have haux : ∀ (s : IRStmt) (st : IRState) rr,
                            evalIRStmt .machine s st = .halted rr → rr.status = 1#64 ∨ rr.status = 0#64 := by
                          intro s
                          induction s with
                          | nop => intro _ _ hh; cases hh
                          | assignConst _ _ => intro _ _ hh; cases hh
                          | assignMov _ _ => intro _ _ hh; cases hh
                          | assignBinOp _ _ _ _ => intro _ _ hh; unfold evalIRStmt at hh; split at hh <;> cases hh
                          | select _ _ _ _ => intro _ _ hh; cases hh
                          | loadWord _ _ _ => intro _ _ hh; unfold evalIRStmt at hh; dsimp only at hh; split at hh <;> cases hh
                          | storeWord _ _ _ => intro _ _ hh; unfold evalIRStmt at hh; dsimp only at hh; split at hh <;> cases hh
                          | emitEffect _ _ _ _ => intro _ _ hh; unfold evalIRStmt at hh; dsimp only at hh; split at hh <;> cases hh
                          | returnOk _ => intro _ _ hh; cases hh; exact Or.inl rfl
                          | returnReject _ => intro _ _ hh; cases hh; exact Or.inr rfl
                          | seq a b iha ihb =>
                              intro st rr hh; unfold evalIRStmt at hh
                              cases ha : evalIRStmt .machine a st with
                              | fault => simp [ha] at hh
                              | halted r0 => simp [ha] at hh; subst hh; exact iha st r0 ha
                              | cont st1 => simp [ha] at hh; exact ihb st1 rr hh
                          | ifThenElse _ t e iht ihe =>
                              intro st rr hh; unfold evalIRStmt at hh; split at hh
                              · exact iht st rr hh
                              · exact ihe st rr hh
                          | whileLoop b c body ihb =>
                              intro st rr hh
                              suffices hw : ∀ f st' rr', evalWhileFuel (evalIRStmt .machine body) f c st' = .halted rr' →
                                  rr'.status = 1#64 ∨ rr'.status = 0#64 from hw b st rr hh
                              intro f; induction f with
                              | zero => intro _ _ h0; unfold evalWhileFuel at h0; split at h0 <;> cases h0
                              | succ f ihf =>
                                  intro st' rr' h1; unfold evalWhileFuel at h1; split at h1
                                  · cases hb : evalIRStmt .machine body st' with
                                    | fault => simp [hb] at h1
                                    | halted r0 => simp [hb] at h1; subst h1; exact ihb st' r0 hb
                                    | cont st1 => simp [hb] at h1; exact ihf st1 rr' h1
                                  · cases h1
                        exact haux seatsBitsetIR.body _ r hs)
                rcases hbin with h1 | h0
                · exact absurd h1 hne1
                · exact h0
              have hStPres := hRejPost hResSt0
              have hRetEq : (if res.status = 0#64 then 0xFFFFFFFF#32 else (BitVec.ofNat 32 (res.effects.length * 32) <<< 24) ||| 8#32) =
                  0xFFFFFFFF#32 := by simp [hResSt0]
              have hEqMax : mask.toNat = 18446744073709551615 :=
                Classical.byContradiction fun hne => hNoFree ((bitset_hasFree_iff_ne_max mask).mpr hne)
              refine ⟨0xFFFFFFFF#32, finalMem, cost,
                .reject (wordToCanonVal (BitVec.ofNat 64 (0xFFFFFFFF#32 : BitVec 32).toNat)), [mask], [],
                ?_, hFSz, h_cost_eq ▸ hCostLe, hCostWithin, by decide, by decide, by decide, by decide,
                ?_, ?_, ?_, fun invE hm => by simp at hm; subst hm; rfl, ?_, hSec⟩
              · rw [h_fuel_eq]; rw [hRetEq] at hexec; simpa [candidateContract, wasmCanonSeatsBitsetMod] using hexec
              · rw [show candidateContract.layout = standardPrivateLayout from rfl, hStPres]
                exact decodeWordsLE_encodeWordsLE [mask]
              · exact decodeWasmScalarOutcome_reject _
              · exact decodeWasmEffects_empty h.emits
              · dsimp only [sEnv, argVals, h, List.getElem_cons_zero]
                simp only [wordsToStateEnv, wordToCanonVal, List.map_nil]
                refine ⟨reserveHandler, by simp [reserveHandler], rfl, [], rfl, fun _ _ _ => rfl, ?_, rfl, rfl⟩
                intro hAcc
                unfold evalProp reserveHandler at hAcc; rw [show CANON_EVAL_FUEL = 256 from rfl] at hAcc
                simp [WrelaCore.Core.Canonical.evalExpr,
                      envLookup, evalBinOp, evalValEq, u64InRange, hEqMax] at hAcc
          · simp [h] at hArgLen
        · -- Handler 1: release(seat = a0)
          rcases argWords with _ | ⟨a0, restA⟩
          · simp [h] at hArgLen
          · cases restA with
            | cons _ _ => simp [h] at hArgLen
            | nil =>
              have hSeatLt : a0.toNat < 64 := by
                rcases hDom with ⟨h', hh', hNm, pEnv, hpEnv, hDomE⟩
                simp [h] at hh' hNm
                rcases hh' with rfl | rfl
                · simp at hNm
                · have hpEq : pEnv = [("seat", .u64 a0.toNat)] := by
                    simp [argVals, bindParams, wordToCanonVal] at hpEnv; exact hpEnv.symm
                  subst hpEq
                  unfold evalProp at hDomE; rw [show CANON_EVAL_FUEL = 256 from rfl] at hDomE
                  simp [sEnv, wordsToStateEnv, wordToCanonVal, WrelaCore.Core.Canonical.evalExpr,
                        envLookup, evalBinOp, u64InRange] at hDomE
                  exact hDomE
              let seatFin : Seat := ⟨a0.toNat, hSeatLt⟩
              have hSeatBv : BitVec.ofNat 64 seatFin.val = a0 := ofNat64_toNat_eq a0
              obtain ⟨res, heval0, hStepA, hOutLen⟩ := seatsBitsetIR_eval_spec mask (.release seatFin)
              rw [hSeatBv] at heval0
              obtain ⟨hDenNew, hDecOk, hEffNil⟩ := hStepA
              have hResSt : res.status = 1#64 ∧ res.reply = 0#64 := by
                unfold decodeSeatsOutcome at hDecOk
                by_cases h1 : res.status = 1#64
                · simp [h1] at hDecOk; exact ⟨h1, hDecOk⟩
                · simp [h1] at hDecOk
              have hResStNe0 : res.status ≠ 0#64 := by rw [hResSt.1]; decide
              have hResEffLen : res.effects.length = 0 := by rw [hEffNil]; rfl
              obtain ⟨finalMem, cost, hexec, _, hFSz, hCostLe, hSec, _, hAccPost⟩ :=
                compileIRToWasmCanonMachine_simulates seatsBitsetIR seatsBitsetIR_wf 1 2
                  (by decide) rfl (by decide) (by decide)
                  [mask] rfl 1 (by decide) [a0] (by simp) entropyBytes hEnt initMem hPg hSz
                  heval0 0 (by decide) (by simp [hEffNil])
              have hCostWithin : wasmCostWithinBound cost candidateCostBound 1 :=
                wasmCostWithinBound_of_le (h_cost_eq ▸ hCostLe) (by
                  unfold wasmCostWithinBound wasmCostToCoreCostVec
                  simp [candidateContract, candidateCostBound, CostBound.eval, AxisBound.eval, ceilDiv,
                        WrelaCore.Isa.Rv64.CostVec.le])
              obtain ⟨_, hStRead, hOutRead, hEffRead⟩ := hAccPost hResStNe0
              have hRetEq : (if res.status = 0#64 then 0xFFFFFFFF#32 else (BitVec.ofNat 32 (res.effects.length * 32) <<< 24) ||| 8#32) =
                  ((BitVec.ofNat 32 (0 * 32) <<< 24) ||| 8#32) := by
                simp [hResStNe0, hResEffLen]
              have hOutW : res.outWords = [res.outWords.getD 0 0#64] := by
                rcases hOW : res.outWords with _ | ⟨w0, restW⟩
                · rw [hOW] at hOutLen; cases hOutLen
                · cases restW with
                  | nil => rfl
                  | cons _ _ => rw [hOW] at hOutLen; cases hOutLen
              have hNewMask : res.outWords.getD 0 0#64 = if mask.getLsbD seatFin.val then mask ^^^ (1#64 <<< seatFin.val) else mask :=
                bitsetDenotes_inj _ _ (hDenNew.trans (bitset_erase_eq mask seatFin).symm)
              refine ⟨(BitVec.ofNat 32 (0 * 32) <<< 24) ||| 8#32, finalMem, cost,
                .ok (wordToCanonVal res.reply), [res.outWords.getD 0 0#64], [],
                ?_, hFSz, h_cost_eq ▸ hCostLe, hCostWithin, by decide, by decide, by decide, by decide,
                ?_, ?_, ?_, fun invE hm => by simp at hm; subst hm; rfl, ?_, hSec⟩
              · rw [h_fuel_eq]; rw [hRetEq] at hexec; simpa [candidateContract, wasmCanonSeatsBitsetMod] using hexec
              · rw [show candidateContract.layout = standardPrivateLayout from rfl, hStRead, hOutW]
                exact decodeWordsLE_encodeWordsLE [res.outWords.getD 0 0#64]
              · change decodeWasmScalarOutcome _ (readBytes finalMem standardPrivateLayout.outputRegion.base 8) = _
                rw [hOutRead]
                exact decodeWasmScalarOutcome_accept_eff 0 (by decide) res.reply
              · change decodeWasmEffects? h.emits (readBytes finalMem standardPrivateLayout.effectRegion.base 0) = _
                rw [show (0 : Nat) = res.effects.length * 32 from by rw [hResEffLen], hEffRead, hEffNil]
                exact decodeWasmEffects_empty h.emits
              · dsimp only [sEnv, argVals, h]
                simp only [wordsToStateEnv, wordToCanonVal, List.map_cons, List.map_nil, hResSt.2]
                exact ⟨releaseHandler, by simp [releaseHandler], rfl, [("seat", .u64 a0.toNat)], rfl,
                  fun f hf hnc => by simp at hf hnc; subst hf; simp at hnc,
                  rfl, rfl, eval_release_ensure mask (res.outWords.getD 0 0#64) seatFin hNewMask,
                  fun _ hc => by cases hc⟩
  · -- Unconditional Two-Run Secret Noninterference
    intro stWords hIdx hh argWords entropyBytes mem1 mem2 h hStLen hArgLen hPg1 hSz1 hPg2 hSz2 _ hEnt sEnv argVals _ hDom stateBytes inputBytes m1 m2 ret1 f1 c1 ret2 f2 c2 h1 h2
    rcases stWords with _ | ⟨mask, rest⟩
    · simp at hStLen
    · cases rest with
      | cons _ _ => simp at hStLen
      | nil =>
        rcases (show hIdx = 0 ∨ hIdx = 1 by simp at hh; omega) with rfl | rfl
        · rcases argWords with _ | ⟨_, _⟩
          · obtain ⟨res, heval0, hStepA, _⟩ := seatsBitsetIR_eval_spec mask .reserve
            have hEffLen : res.effects.length ≤ 0 := by
              rcases hStepA with ⟨_, _, _, _, hEN⟩ | ⟨_, _, _, hEN⟩ <;> simp [hEN]
            dsimp only [stateBytes, inputBytes, m1, m2] at h1 h2
            rw [h_fuel_eq] at h1 h2
            exact compileIRToWasmCanonMachine_secret_ni seatsBitsetIR seatsBitsetIR_wf 1 2
              (by decide) rfl (by decide) (by decide)
              [mask] rfl 0 (by decide) [] (by decide) entropyBytes hEnt mem1 mem2 hPg1 hSz1 hPg2 hSz2
              heval0 0 (by decide) hEffLen ret1 f1 c1 ret2 f2 c2
              (by simpa [candidateContract, wasmCanonSeatsBitsetMod] using h1)
              (by simpa [candidateContract, wasmCanonSeatsBitsetMod] using h2)
          · simp [h] at hArgLen
        · rcases argWords with _ | ⟨a0, restA⟩
          · simp [h] at hArgLen
          · cases restA with
            | cons _ _ => simp [h] at hArgLen
            | nil =>
              have hSeatLt : a0.toNat < 64 := by
                rcases hDom with ⟨h', hh', hNm, pEnv, hpEnv, hDomE⟩
                simp [h] at hh' hNm
                rcases hh' with rfl | rfl
                · simp at hNm
                · have hpEq : pEnv = [("seat", .u64 a0.toNat)] := by
                    simp [argVals, bindParams, wordToCanonVal] at hpEnv; exact hpEnv.symm
                  subst hpEq
                  unfold evalProp at hDomE; rw [show CANON_EVAL_FUEL = 256 from rfl] at hDomE
                  simp [sEnv, wordsToStateEnv, wordToCanonVal, WrelaCore.Core.Canonical.evalExpr,
                        envLookup, evalBinOp, u64InRange] at hDomE
                  exact hDomE
              let seatFin : Seat := ⟨a0.toNat, hSeatLt⟩
              have hSeatBv : BitVec.ofNat 64 seatFin.val = a0 := ofNat64_toNat_eq a0
              obtain ⟨res, heval0, hStepA, _⟩ := seatsBitsetIR_eval_spec mask (.release seatFin)
              rw [hSeatBv] at heval0
              obtain ⟨_, _, hEffNil⟩ := hStepA
              dsimp only [stateBytes, inputBytes, m1, m2] at h1 h2
              rw [h_fuel_eq] at h1 h2
              exact compileIRToWasmCanonMachine_secret_ni seatsBitsetIR seatsBitsetIR_wf 1 2
                (by decide) rfl (by decide) (by decide)
                [mask] rfl 1 (by decide) [a0] (by simp) entropyBytes hEnt mem1 mem2 hPg1 hSz1 hPg2 hSz2
                heval0 0 (by decide) (by simp [hEffNil]) ret1 f1 c1 ret2 f2 c2
                (by simpa [candidateContract, wasmCanonSeatsBitsetMod] using h1)
                (by simpa [candidateContract, wasmCanonSeatsBitsetMod] using h2)

theorem candidate_budget_ok_aux :
    WithinBudgetWasmCanon canonicalBehavior canonicalDeploy candidateContract
      candidateCostBound 1 1 := by
  refine ⟨rfl, rfl, rfl, rfl, standardPrivateLayout_valid, by decide,
          ⟨by decide, by decide, by decide, by decide⟩, by decide, by decide, by decide,
          fun h hh => by simp at hh; rcases hh with rfl | rfl <;> decide,
          ?_, fun kv hkv => by cases hkv⟩
  intro n _ _
  refine ⟨?_, ?_⟩
  · unfold wasmCostWithinBound wasmCostToCoreCostVec
    simp [candidateContract, candidateCostBound, CostBound.eval, AxisBound.eval, ceilDiv,
          WrelaCore.Isa.Rv64.CostVec.le]
  · simp [CostBound.totalSteps, CostBound.eval, WrelaCore.Isa.Rv64.CostVec.total, AxisBound.eval,
          CanonStepBudget.toAxisBound, ceilDiv, canonicalDeploy, candidateCostBound]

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
  rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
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
      let mask : U64 := BitVec.ofNat 64 (2 ^ k - 1)
      have hMaskNat : mask.toNat = 2 ^ k - 1 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hPowLt]
      have hBitEq : ∀ j, j < 64 → mask.getLsbD j = decide (j < k) := by
        intro j hj; rw [show mask.getLsbD j = (decide (j < 64) && Nat.testBit (2 ^ k - 1) j) from BitVec.getLsbD_ofNat 64 (2 ^ k - 1) j,
                        decide_eq_true hj, Bool.true_and, testBit_pow_sub_one]
      let r : Seat := ⟨k, by omega⟩
      have hMin : (bitsetDenotes mask).isMinFree r :=
        ⟨by unfold bitsetDenotes; rw [hBitEq k (by omega)]; simp,
         fun j hj => by unfold bitsetDenotes; rw [hBitEq j.val j.isLt]; exact decide_eq_true hj⟩
      let nextM : U64 := mask ||| (1#64 <<< k)
      have hNextNat : nextM.toNat = 2 ^ (k + 1) - 1 := or_pow_sub_one k (by omega)
      have hNeMax : 2 ^ k - 1 ≠ 18446744073709551615 := by
        have : 2 ^ k ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega); omega
      have hEns := eval_reserve_ensure mask nextM r hMin rfl
      rw [hMaskNat, hNextNat] at hEns
      exact ReachableFrom.step (i := ("reserve", [])) (out := .ok (.u64 k)) (effs := []) hPrev
        ⟨reserveHandler, by simp [reserveHandler], rfl, [], rfl, rfl⟩
        ⟨reserveHandler, by simp [reserveHandler], rfl, [], rfl,
          fun f hf hnc => by simp at hf hnc; subst hf; simp at hnc,
          by unfold evalProp reserveHandler; rw [show CANON_EVAL_FUEL = 256 from rfl]
             simp [WrelaCore.Core.Canonical.evalExpr, envLookup, evalBinOp, evalValEq, u64InRange, hNeMax],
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

end IRSeatsBitsetWasmProof

theorem candidate_total_correct :
  WrelaTargets.Isa.WasmTarget.TotalCorrectWasmCanon canonicalBehavior canonicalDeploy candidateContract candidateBytes candidateCostBound 1 1 (some [ 0x72, 0xe9, 0xa2, 0x8d, 0xa5, 0x9a, 0xed, 0x67, 0xd0, 0x24, 0x90, 0x8b, 0x70, 0xcc, 0xd8, 0x59
    , 0x10, 0x75, 0xd8, 0xad, 0x51, 0x8f, 0x44, 0x57, 0x59, 0x69, 0xfa, 0xdd, 0xde, 0xb6, 0xe8, 0xec ]) :=
  candidate_total_correct_aux

theorem candidate_budget_ok :
  WrelaTargets.Isa.WasmTarget.WithinBudgetWasmCanon canonicalBehavior canonicalDeploy candidateContract candidateCostBound 1 1 :=
  candidate_budget_ok_aux

theorem spec_non_vacuous :
  WrelaCore.Core.Canonical.NonVacuous canonicalBehavior :=
  spec_non_vacuous_aux
