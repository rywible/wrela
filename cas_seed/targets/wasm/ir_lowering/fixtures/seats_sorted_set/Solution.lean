/-
  IR-backed 6-kernel `wasm_int` proof for `cas_seed/targets/wasm/ir_lowering/fixtures/seats/spec.wrela`
  using Representation #2 (`seats_sorted_set`: `WrelaIRToWasm.seatsSortedSetInterchangeIR`,
  which executes `WrelaIRSpecLib.seatsSortedSetIR` over a 65-word strictly sorted array).
  Shares the EXACT IDENTICAL canonical `seats` `BehaviorId` with RV64 `seats_bitset`,
  RV64 `seats_sorted_set`, and Wasm `seats_bitset`.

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
  [ 0x49, 0x0f, 0xa5, 0x42, 0x7e, 0xe4, 0x89, 0xcd, 0xfb, 0xaf, 0x47, 0xc7, 0x3a, 0xc0, 0x43, 0x5d
  , 0x72, 0x0b, 0x5e, 0xd5, 0xc7, 0x3d, 0xef, 0x98, 0xd7, 0xeb, 0x96, 0xe9, 0x01, 0x79, 0x35, 0x40 ]

def candidateContract : WrelaTargets.Isa.WasmTarget.WasmAppContract :=
  { profile        := .wasm_int_private
    layout         := WrelaTargets.Isa.WasmTarget.standardPrivateLayout
    entryName      := "handle_frame"
    entrySig       := .i32PairToI32
    expectedDigest := some
      [ 0x49, 0x0f, 0xa5, 0x42, 0x7e, 0xe4, 0x89, 0xcd, 0xfb, 0xaf, 0x47, 0xc7, 0x3a, 0xc0, 0x43, 0x5d
      , 0x72, 0x0b, 0x5e, 0xd5, 0xc7, 0x3d, 0xef, 0x98, 0xd7, 0xeb, 0x96, 0xe9, 0x01, 0x79, 0x35, 0x40 ]
    fuelLimit      := 38462
    costBound      := { alu := 22093, mem := 3482, branch := 2721, mulDiv := 0, call := 1 } }

def candidateBytes : List UInt8 :=
  List.append [ 0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00, 0x01, 0x10, 0x02, 0x60, 0x05, 0x7e, 0x7e, 0x7e
  , 0x7e, 0x7e, 0x01, 0x7e, 0x60, 0x02, 0x7f, 0x7f, 0x01, 0x7f, 0x03, 0x03, 0x02, 0x00, 0x01, 0x05
  , 0x04, 0x01, 0x01, 0x24, 0x24, 0x07, 0x19, 0x02, 0x06, 0x6d, 0x65, 0x6d, 0x6f, 0x72, 0x79, 0x02
  , 0x00, 0x0c, 0x68, 0x61, 0x6e, 0x64, 0x6c, 0x65, 0x5f, 0x66, 0x72, 0x61, 0x6d, 0x65, 0x00, 0x01
  , 0x0a, 0x89, 0x0c, 0x02 ]
  (List.append [ 0xa6, 0x09, 0x02, 0x0c, 0x7e, 0x01, 0x7f, 0x42, 0x00, 0x21, 0x05, 0x42, 0x01, 0x21, 0x06, 0x42
  , 0xc0, 0x00, 0x21, 0x07, 0x20, 0x05, 0xa7, 0x41, 0x03, 0x74, 0x29, 0x03, 0x80, 0xc0, 0x84, 0x01
  , 0x21, 0x08, 0x42, 0x00, 0x21, 0x09, 0x42, 0x00, 0x21, 0x0a, 0x20, 0x09, 0x20, 0x07, 0x54, 0xad
  , 0x21, 0x0b ]
  (List.append [ 0x03, 0x40, 0x20, 0x0b, 0x42, 0x00, 0x52, 0x04, 0x40, 0x20, 0x08, 0x20, 0x09, 0x88, 0x21, 0x0c
  , 0x20, 0x0c, 0x20, 0x06, 0x83, 0x21, 0x0c, 0x20, 0x0c, 0x42, 0x00, 0x52, 0x04, 0x40, 0x20, 0x0a
  , 0x20, 0x06, 0x7c, 0x21, 0x0d, 0x20, 0x0d, 0xa7, 0x41, 0x03, 0x74, 0x20, 0x09, 0x37, 0x03, 0x80
  , 0x80, 0x86, 0x01, 0x20, 0x0a, 0x20, 0x06, 0x7c, 0x21, 0x0a, 0x05, 0x0b, 0x20, 0x09, 0x20, 0x06
  , 0x7c, 0x21, 0x09, 0x20, 0x09, 0x20, 0x07, 0x54, 0xad, 0x21, 0x0b, 0x0c, 0x01, 0x0b, 0x0b ]
  (List.append [ 0x20, 0x05, 0xa7, 0x41, 0x03, 0x74, 0x20, 0x0a, 0x37, 0x03, 0x80, 0x80, 0x86, 0x01, 0x42, 0xc1
  , 0x00, 0x21, 0x00, 0x42, 0x00, 0x21, 0x05, 0x42, 0x00, 0x21, 0x06, 0x42, 0x00, 0x21, 0x07, 0x42
  , 0x00, 0x21, 0x08, 0x42, 0x00, 0x21, 0x09, 0x42, 0x00, 0x21, 0x0a, 0x42, 0x00, 0x21, 0x0b, 0x42
  , 0x00, 0x21, 0x0c, 0x42, 0x00, 0x21, 0x0d ]
  (List.append [ 0x42, 0x00, 0x21, 0x05, 0x42, 0x01, 0x21, 0x06, 0x42, 0xc0, 0x00, 0x21, 0x08, 0x20, 0x05, 0xa7
  , 0x41, 0x03, 0x74, 0x29, 0x03, 0x80, 0x80, 0x86, 0x01, 0x21, 0x07, 0x20, 0x01, 0x20, 0x05, 0x51
  , 0xad, 0x21, 0x0f, 0x20, 0x0f, 0x42, 0x00, 0x52, 0x04, 0x40, 0x20, 0x07, 0x20, 0x08, 0x51, 0xad
  , 0x21, 0x0f, 0x20, 0x0f, 0x42, 0x00, 0x52, 0x04, 0x40, 0x42, 0x00, 0x21, 0x09, 0x42, 0xc1, 0x00
  , 0x21, 0x0e, 0x20, 0x09, 0x20, 0x0e, 0x54, 0xad, 0x21, 0x0a ]
  (List.append [ 0x03, 0x40, 0x20, 0x0a, 0x42, 0x00, 0x52, 0x04, 0x40, 0x20, 0x09, 0xa7, 0x41, 0x03, 0x74, 0x29
  , 0x03, 0x80, 0x80, 0x86, 0x01, 0x21, 0x0c, 0x20, 0x09, 0xa7, 0x41, 0x03, 0x74, 0x20, 0x0c, 0x37
  , 0x03, 0x80, 0x80, 0x85, 0x01, 0x20, 0x09, 0x20, 0x06, 0x7c, 0x21, 0x09, 0x20, 0x09, 0x20, 0x0e
  , 0x54, 0xad, 0x21, 0x0a, 0x0c, 0x01, 0x0b, 0x0b ]
  (List.append [ 0x20, 0x06, 0x21, 0x0f, 0x42, 0x00, 0x21, 0x05, 0x42, 0x01, 0x21, 0x06, 0x20, 0x05, 0xa7, 0x41
  , 0x03, 0x74, 0x29, 0x03, 0x80, 0x80, 0x85, 0x01, 0x21, 0x07, 0x42, 0x00, 0x21, 0x08, 0x42, 0x00
  , 0x21, 0x09, 0x20, 0x09, 0x20, 0x07, 0x54, 0xad, 0x21, 0x0a ]
  (List.append [ 0x03, 0x40, 0x20, 0x0a, 0x42, 0x00, 0x52, 0x04, 0x40, 0x20, 0x09, 0x20, 0x06, 0x7c, 0x21, 0x0b
  , 0x20, 0x0b, 0xa7, 0x41, 0x03, 0x74, 0x29, 0x03, 0x80, 0x80, 0x85, 0x01, 0x21, 0x0c, 0x20, 0x06
  , 0x20, 0x0c, 0x86, 0x21, 0x0d, 0x20, 0x08, 0x20, 0x0d, 0x84, 0x21, 0x08, 0x20, 0x09, 0x20, 0x06
  , 0x7c, 0x21, 0x09, 0x20, 0x09, 0x20, 0x07, 0x54, 0xad, 0x21, 0x0a, 0x0c, 0x01, 0x0b, 0x0b ]
  (List.append [ 0x20, 0x05, 0xa7, 0x41, 0x03, 0x74, 0x20, 0x08, 0x37, 0x03, 0x80, 0x80, 0x85, 0x01, 0x41, 0x80
  , 0x80, 0x87, 0x01, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x80, 0x80, 0x87, 0x01, 0x20, 0x0f, 0x37
  , 0x03, 0x08, 0x41, 0x80, 0x80, 0x87, 0x01, 0x20, 0x10, 0x37, 0x03, 0x10, 0x20, 0x0f, 0x0f, 0x05 ]
  (List.append [ 0x42, 0x00, 0x21, 0x09, 0x20, 0x09, 0x20, 0x07, 0x54, 0xad, 0x21, 0x0a, 0x20, 0x0a, 0x42, 0x00
  , 0x52, 0x04, 0x40, 0x20, 0x09, 0x20, 0x06, 0x7c, 0x21, 0x0b, 0x20, 0x0b, 0xa7, 0x41, 0x03, 0x74
  , 0x29, 0x03, 0x80, 0x80, 0x86, 0x01, 0x21, 0x0c, 0x20, 0x0c, 0x20, 0x09, 0x51, 0xad, 0x21, 0x0a
  , 0x05, 0x0b ]
  (List.append [ 0x03, 0x40, 0x20, 0x0a, 0x42, 0x00, 0x52, 0x04, 0x40, 0x20, 0x09, 0x20, 0x06, 0x7c, 0x21, 0x0b
  , 0x20, 0x0b, 0xa7, 0x41, 0x03, 0x74, 0x20, 0x09, 0x37, 0x03, 0x80, 0x80, 0x85, 0x01, 0x20, 0x09
  , 0x20, 0x06, 0x7c, 0x21, 0x09, 0x20, 0x09, 0x20, 0x07, 0x54, 0xad, 0x21, 0x0a, 0x20, 0x0a, 0x42
  , 0x00, 0x52, 0x04, 0x40, 0x20, 0x09, 0x20, 0x06, 0x7c, 0x21, 0x0b, 0x20, 0x0b, 0xa7, 0x41, 0x03
  , 0x74, 0x29, 0x03, 0x80, 0x80, 0x86, 0x01, 0x21, 0x0c, 0x20, 0x0c, 0x20, 0x09, 0x51, 0xad, 0x21
  , 0x0a, 0x05, 0x0b, 0x0c, 0x01, 0x0b, 0x0b ]
  (List.append [ 0x20, 0x09, 0x20, 0x06, 0x7c, 0x21, 0x0b, 0x20, 0x0b, 0xa7, 0x41, 0x03, 0x74, 0x20, 0x09, 0x37
  , 0x03, 0x80, 0x80, 0x85, 0x01, 0x20, 0x09, 0x21, 0x0d, 0x20, 0x0d, 0x20, 0x07, 0x54, 0xad, 0x21
  , 0x0a ]
  (List.append [ 0x03, 0x40, 0x20, 0x0a, 0x42, 0x00, 0x52, 0x04, 0x40, 0x20, 0x0d, 0x20, 0x06, 0x7c, 0x21, 0x0b
  , 0x20, 0x0b, 0xa7, 0x41, 0x03, 0x74, 0x29, 0x03, 0x80, 0x80, 0x86, 0x01, 0x21, 0x0c, 0x20, 0x0b
  , 0x20, 0x06, 0x7c, 0x21, 0x0e, 0x20, 0x0e, 0xa7, 0x41, 0x03, 0x74, 0x20, 0x0c, 0x37, 0x03, 0x80
  , 0x80, 0x85, 0x01, 0x20, 0x0d, 0x20, 0x06, 0x7c, 0x21, 0x0d, 0x20, 0x0d, 0x20, 0x07, 0x54, 0xad
  , 0x21, 0x0a, 0x0c, 0x01, 0x0b, 0x0b ]
  (List.append [ 0x20, 0x07, 0x20, 0x06, 0x7c, 0x21, 0x0e, 0x20, 0x05, 0xa7, 0x41, 0x03, 0x74, 0x20, 0x0e, 0x37
  , 0x03, 0x80, 0x80, 0x85, 0x01, 0x20, 0x09, 0x21, 0x0f, 0x42, 0x00, 0x21, 0x05, 0x42, 0x01, 0x21
  , 0x06, 0x20, 0x05, 0xa7, 0x41, 0x03, 0x74, 0x29, 0x03, 0x80, 0x80, 0x85, 0x01, 0x21, 0x07, 0x42
  , 0x00, 0x21, 0x08, 0x42, 0x00, 0x21, 0x09, 0x20, 0x09, 0x20, 0x07, 0x54, 0xad, 0x21, 0x0a ]
  (List.append [ 0x03, 0x40, 0x20, 0x0a, 0x42, 0x00, 0x52, 0x04, 0x40, 0x20, 0x09, 0x20, 0x06, 0x7c, 0x21, 0x0b
  , 0x20, 0x0b, 0xa7, 0x41, 0x03, 0x74, 0x29, 0x03, 0x80, 0x80, 0x85, 0x01, 0x21, 0x0c, 0x20, 0x06
  , 0x20, 0x0c, 0x86, 0x21, 0x0d, 0x20, 0x08, 0x20, 0x0d, 0x84, 0x21, 0x08, 0x20, 0x09, 0x20, 0x06
  , 0x7c, 0x21, 0x09, 0x20, 0x09, 0x20, 0x07, 0x54, 0xad, 0x21, 0x0a, 0x0c, 0x01, 0x0b, 0x0b ]
  (List.append [ 0x20, 0x05, 0xa7, 0x41, 0x03, 0x74, 0x20, 0x08, 0x37, 0x03, 0x80, 0x80, 0x85, 0x01, 0x41, 0x80
  , 0x80, 0x87, 0x01, 0x42, 0x01, 0x37, 0x03, 0x00, 0x41, 0x80, 0x80, 0x87, 0x01, 0x20, 0x0f, 0x37
  , 0x03, 0x08, 0x41, 0x80, 0x80, 0x87, 0x01, 0x20, 0x10, 0x37, 0x03, 0x10, 0x20, 0x0f, 0x0f, 0x0b
  , 0x05, 0x42, 0x00, 0x21, 0x09, 0x42, 0x00, 0x21, 0x0d, 0x20, 0x09, 0x20, 0x07, 0x54, 0xad, 0x21
  , 0x0a ]
  (List.append [ 0x03, 0x40, 0x20, 0x0a, 0x42, 0x00, 0x52, 0x04, 0x40, 0x20, 0x09, 0x20, 0x06, 0x7c, 0x21, 0x0b
  , 0x20, 0x0b, 0xa7, 0x41, 0x03, 0x74, 0x29, 0x03, 0x80, 0x80, 0x86, 0x01, 0x21, 0x0c, 0x20, 0x0c
  , 0x20, 0x02, 0x52, 0xad, 0x21, 0x0e, 0x20, 0x0e, 0x42, 0x00, 0x52, 0x04, 0x40, 0x20, 0x0d, 0x20
  , 0x06, 0x7c, 0x21, 0x0b, 0x20, 0x0b, 0xa7, 0x41, 0x03, 0x74, 0x20, 0x0c, 0x37, 0x03, 0x80, 0x80
  , 0x85, 0x01, 0x20, 0x0d, 0x20, 0x06, 0x7c, 0x21, 0x0d, 0x05, 0x0b, 0x20, 0x09, 0x20, 0x06, 0x7c
  , 0x21, 0x09, 0x20, 0x09, 0x20, 0x07, 0x54, 0xad, 0x21, 0x0a, 0x0c, 0x01, 0x0b, 0x0b ]
  (List.append [ 0x20, 0x05, 0xa7, 0x41, 0x03, 0x74, 0x20, 0x0d, 0x37, 0x03, 0x80, 0x80, 0x85, 0x01, 0x20, 0x05
  , 0x21, 0x0f, 0x42, 0x00, 0x21, 0x05, 0x42, 0x01, 0x21, 0x06, 0x20, 0x05, 0xa7, 0x41, 0x03, 0x74
  , 0x29, 0x03, 0x80, 0x80, 0x85, 0x01, 0x21, 0x07, 0x42, 0x00, 0x21, 0x08, 0x42, 0x00, 0x21, 0x09
  , 0x20, 0x09, 0x20, 0x07, 0x54, 0xad, 0x21, 0x0a ]
  (List.append [ 0x03, 0x40, 0x20, 0x0a, 0x42, 0x00, 0x52, 0x04, 0x40, 0x20, 0x09, 0x20, 0x06, 0x7c, 0x21, 0x0b
  , 0x20, 0x0b, 0xa7, 0x41, 0x03, 0x74, 0x29, 0x03, 0x80, 0x80, 0x85, 0x01, 0x21, 0x0c, 0x20, 0x06
  , 0x20, 0x0c, 0x86, 0x21, 0x0d, 0x20, 0x08, 0x20, 0x0d, 0x84, 0x21, 0x08, 0x20, 0x09, 0x20, 0x06
  , 0x7c, 0x21, 0x09, 0x20, 0x09, 0x20, 0x07, 0x54, 0xad, 0x21, 0x0a, 0x0c, 0x01, 0x0b, 0x0b ]
  (List.append [ 0x20, 0x05, 0xa7, 0x41, 0x03, 0x74, 0x20, 0x08, 0x37, 0x03, 0x80, 0x80, 0x85, 0x01, 0x41, 0x80
  , 0x80, 0x87, 0x01, 0x42, 0x01, 0x37, 0x03, 0x00, 0x41, 0x80, 0x80, 0x87, 0x01, 0x20, 0x0f, 0x37
  , 0x03, 0x08, 0x41, 0x80, 0x80, 0x87, 0x01, 0x20, 0x10, 0x37, 0x03, 0x10, 0x20, 0x0f, 0x0f, 0x0b ]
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
  , 0x02, 0x0c, 0x01, 0x0b, 0x0b, 0x20, 0x03, 0x41, 0x18, 0x74, 0x41, 0x08, 0x72, 0x0b ])))))))))))))))))))))))))))

def candidateCostBound : WrelaCore.Constitution.CostBound :=
  { alu := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 22093 },
    mem := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 3482 },
    branch := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 2722 },
    mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } }

theorem candidate_bytes_exact :
  candidateBytes =
    List.append [ 0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00, 0x01, 0x10, 0x02, 0x60, 0x05, 0x7e, 0x7e, 0x7e
    , 0x7e, 0x7e, 0x01, 0x7e, 0x60, 0x02, 0x7f, 0x7f, 0x01, 0x7f, 0x03, 0x03, 0x02, 0x00, 0x01, 0x05
    , 0x04, 0x01, 0x01, 0x24, 0x24, 0x07, 0x19, 0x02, 0x06, 0x6d, 0x65, 0x6d, 0x6f, 0x72, 0x79, 0x02
    , 0x00, 0x0c, 0x68, 0x61, 0x6e, 0x64, 0x6c, 0x65, 0x5f, 0x66, 0x72, 0x61, 0x6d, 0x65, 0x00, 0x01
    , 0x0a, 0x89, 0x0c, 0x02 ]
    (List.append [ 0xa6, 0x09, 0x02, 0x0c, 0x7e, 0x01, 0x7f, 0x42, 0x00, 0x21, 0x05, 0x42, 0x01, 0x21, 0x06, 0x42
    , 0xc0, 0x00, 0x21, 0x07, 0x20, 0x05, 0xa7, 0x41, 0x03, 0x74, 0x29, 0x03, 0x80, 0xc0, 0x84, 0x01
    , 0x21, 0x08, 0x42, 0x00, 0x21, 0x09, 0x42, 0x00, 0x21, 0x0a, 0x20, 0x09, 0x20, 0x07, 0x54, 0xad
    , 0x21, 0x0b ]
    (List.append [ 0x03, 0x40, 0x20, 0x0b, 0x42, 0x00, 0x52, 0x04, 0x40, 0x20, 0x08, 0x20, 0x09, 0x88, 0x21, 0x0c
    , 0x20, 0x0c, 0x20, 0x06, 0x83, 0x21, 0x0c, 0x20, 0x0c, 0x42, 0x00, 0x52, 0x04, 0x40, 0x20, 0x0a
    , 0x20, 0x06, 0x7c, 0x21, 0x0d, 0x20, 0x0d, 0xa7, 0x41, 0x03, 0x74, 0x20, 0x09, 0x37, 0x03, 0x80
    , 0x80, 0x86, 0x01, 0x20, 0x0a, 0x20, 0x06, 0x7c, 0x21, 0x0a, 0x05, 0x0b, 0x20, 0x09, 0x20, 0x06
    , 0x7c, 0x21, 0x09, 0x20, 0x09, 0x20, 0x07, 0x54, 0xad, 0x21, 0x0b, 0x0c, 0x01, 0x0b, 0x0b ]
    (List.append [ 0x20, 0x05, 0xa7, 0x41, 0x03, 0x74, 0x20, 0x0a, 0x37, 0x03, 0x80, 0x80, 0x86, 0x01, 0x42, 0xc1
    , 0x00, 0x21, 0x00, 0x42, 0x00, 0x21, 0x05, 0x42, 0x00, 0x21, 0x06, 0x42, 0x00, 0x21, 0x07, 0x42
    , 0x00, 0x21, 0x08, 0x42, 0x00, 0x21, 0x09, 0x42, 0x00, 0x21, 0x0a, 0x42, 0x00, 0x21, 0x0b, 0x42
    , 0x00, 0x21, 0x0c, 0x42, 0x00, 0x21, 0x0d ]
    (List.append [ 0x42, 0x00, 0x21, 0x05, 0x42, 0x01, 0x21, 0x06, 0x42, 0xc0, 0x00, 0x21, 0x08, 0x20, 0x05, 0xa7
    , 0x41, 0x03, 0x74, 0x29, 0x03, 0x80, 0x80, 0x86, 0x01, 0x21, 0x07, 0x20, 0x01, 0x20, 0x05, 0x51
    , 0xad, 0x21, 0x0f, 0x20, 0x0f, 0x42, 0x00, 0x52, 0x04, 0x40, 0x20, 0x07, 0x20, 0x08, 0x51, 0xad
    , 0x21, 0x0f, 0x20, 0x0f, 0x42, 0x00, 0x52, 0x04, 0x40, 0x42, 0x00, 0x21, 0x09, 0x42, 0xc1, 0x00
    , 0x21, 0x0e, 0x20, 0x09, 0x20, 0x0e, 0x54, 0xad, 0x21, 0x0a ]
    (List.append [ 0x03, 0x40, 0x20, 0x0a, 0x42, 0x00, 0x52, 0x04, 0x40, 0x20, 0x09, 0xa7, 0x41, 0x03, 0x74, 0x29
    , 0x03, 0x80, 0x80, 0x86, 0x01, 0x21, 0x0c, 0x20, 0x09, 0xa7, 0x41, 0x03, 0x74, 0x20, 0x0c, 0x37
    , 0x03, 0x80, 0x80, 0x85, 0x01, 0x20, 0x09, 0x20, 0x06, 0x7c, 0x21, 0x09, 0x20, 0x09, 0x20, 0x0e
    , 0x54, 0xad, 0x21, 0x0a, 0x0c, 0x01, 0x0b, 0x0b ]
    (List.append [ 0x20, 0x06, 0x21, 0x0f, 0x42, 0x00, 0x21, 0x05, 0x42, 0x01, 0x21, 0x06, 0x20, 0x05, 0xa7, 0x41
    , 0x03, 0x74, 0x29, 0x03, 0x80, 0x80, 0x85, 0x01, 0x21, 0x07, 0x42, 0x00, 0x21, 0x08, 0x42, 0x00
    , 0x21, 0x09, 0x20, 0x09, 0x20, 0x07, 0x54, 0xad, 0x21, 0x0a ]
    (List.append [ 0x03, 0x40, 0x20, 0x0a, 0x42, 0x00, 0x52, 0x04, 0x40, 0x20, 0x09, 0x20, 0x06, 0x7c, 0x21, 0x0b
    , 0x20, 0x0b, 0xa7, 0x41, 0x03, 0x74, 0x29, 0x03, 0x80, 0x80, 0x85, 0x01, 0x21, 0x0c, 0x20, 0x06
    , 0x20, 0x0c, 0x86, 0x21, 0x0d, 0x20, 0x08, 0x20, 0x0d, 0x84, 0x21, 0x08, 0x20, 0x09, 0x20, 0x06
    , 0x7c, 0x21, 0x09, 0x20, 0x09, 0x20, 0x07, 0x54, 0xad, 0x21, 0x0a, 0x0c, 0x01, 0x0b, 0x0b ]
    (List.append [ 0x20, 0x05, 0xa7, 0x41, 0x03, 0x74, 0x20, 0x08, 0x37, 0x03, 0x80, 0x80, 0x85, 0x01, 0x41, 0x80
    , 0x80, 0x87, 0x01, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x80, 0x80, 0x87, 0x01, 0x20, 0x0f, 0x37
    , 0x03, 0x08, 0x41, 0x80, 0x80, 0x87, 0x01, 0x20, 0x10, 0x37, 0x03, 0x10, 0x20, 0x0f, 0x0f, 0x05 ]
    (List.append [ 0x42, 0x00, 0x21, 0x09, 0x20, 0x09, 0x20, 0x07, 0x54, 0xad, 0x21, 0x0a, 0x20, 0x0a, 0x42, 0x00
    , 0x52, 0x04, 0x40, 0x20, 0x09, 0x20, 0x06, 0x7c, 0x21, 0x0b, 0x20, 0x0b, 0xa7, 0x41, 0x03, 0x74
    , 0x29, 0x03, 0x80, 0x80, 0x86, 0x01, 0x21, 0x0c, 0x20, 0x0c, 0x20, 0x09, 0x51, 0xad, 0x21, 0x0a
    , 0x05, 0x0b ]
    (List.append [ 0x03, 0x40, 0x20, 0x0a, 0x42, 0x00, 0x52, 0x04, 0x40, 0x20, 0x09, 0x20, 0x06, 0x7c, 0x21, 0x0b
    , 0x20, 0x0b, 0xa7, 0x41, 0x03, 0x74, 0x20, 0x09, 0x37, 0x03, 0x80, 0x80, 0x85, 0x01, 0x20, 0x09
    , 0x20, 0x06, 0x7c, 0x21, 0x09, 0x20, 0x09, 0x20, 0x07, 0x54, 0xad, 0x21, 0x0a, 0x20, 0x0a, 0x42
    , 0x00, 0x52, 0x04, 0x40, 0x20, 0x09, 0x20, 0x06, 0x7c, 0x21, 0x0b, 0x20, 0x0b, 0xa7, 0x41, 0x03
    , 0x74, 0x29, 0x03, 0x80, 0x80, 0x86, 0x01, 0x21, 0x0c, 0x20, 0x0c, 0x20, 0x09, 0x51, 0xad, 0x21
    , 0x0a, 0x05, 0x0b, 0x0c, 0x01, 0x0b, 0x0b ]
    (List.append [ 0x20, 0x09, 0x20, 0x06, 0x7c, 0x21, 0x0b, 0x20, 0x0b, 0xa7, 0x41, 0x03, 0x74, 0x20, 0x09, 0x37
    , 0x03, 0x80, 0x80, 0x85, 0x01, 0x20, 0x09, 0x21, 0x0d, 0x20, 0x0d, 0x20, 0x07, 0x54, 0xad, 0x21
    , 0x0a ]
    (List.append [ 0x03, 0x40, 0x20, 0x0a, 0x42, 0x00, 0x52, 0x04, 0x40, 0x20, 0x0d, 0x20, 0x06, 0x7c, 0x21, 0x0b
    , 0x20, 0x0b, 0xa7, 0x41, 0x03, 0x74, 0x29, 0x03, 0x80, 0x80, 0x86, 0x01, 0x21, 0x0c, 0x20, 0x0b
    , 0x20, 0x06, 0x7c, 0x21, 0x0e, 0x20, 0x0e, 0xa7, 0x41, 0x03, 0x74, 0x20, 0x0c, 0x37, 0x03, 0x80
    , 0x80, 0x85, 0x01, 0x20, 0x0d, 0x20, 0x06, 0x7c, 0x21, 0x0d, 0x20, 0x0d, 0x20, 0x07, 0x54, 0xad
    , 0x21, 0x0a, 0x0c, 0x01, 0x0b, 0x0b ]
    (List.append [ 0x20, 0x07, 0x20, 0x06, 0x7c, 0x21, 0x0e, 0x20, 0x05, 0xa7, 0x41, 0x03, 0x74, 0x20, 0x0e, 0x37
    , 0x03, 0x80, 0x80, 0x85, 0x01, 0x20, 0x09, 0x21, 0x0f, 0x42, 0x00, 0x21, 0x05, 0x42, 0x01, 0x21
    , 0x06, 0x20, 0x05, 0xa7, 0x41, 0x03, 0x74, 0x29, 0x03, 0x80, 0x80, 0x85, 0x01, 0x21, 0x07, 0x42
    , 0x00, 0x21, 0x08, 0x42, 0x00, 0x21, 0x09, 0x20, 0x09, 0x20, 0x07, 0x54, 0xad, 0x21, 0x0a ]
    (List.append [ 0x03, 0x40, 0x20, 0x0a, 0x42, 0x00, 0x52, 0x04, 0x40, 0x20, 0x09, 0x20, 0x06, 0x7c, 0x21, 0x0b
    , 0x20, 0x0b, 0xa7, 0x41, 0x03, 0x74, 0x29, 0x03, 0x80, 0x80, 0x85, 0x01, 0x21, 0x0c, 0x20, 0x06
    , 0x20, 0x0c, 0x86, 0x21, 0x0d, 0x20, 0x08, 0x20, 0x0d, 0x84, 0x21, 0x08, 0x20, 0x09, 0x20, 0x06
    , 0x7c, 0x21, 0x09, 0x20, 0x09, 0x20, 0x07, 0x54, 0xad, 0x21, 0x0a, 0x0c, 0x01, 0x0b, 0x0b ]
    (List.append [ 0x20, 0x05, 0xa7, 0x41, 0x03, 0x74, 0x20, 0x08, 0x37, 0x03, 0x80, 0x80, 0x85, 0x01, 0x41, 0x80
    , 0x80, 0x87, 0x01, 0x42, 0x01, 0x37, 0x03, 0x00, 0x41, 0x80, 0x80, 0x87, 0x01, 0x20, 0x0f, 0x37
    , 0x03, 0x08, 0x41, 0x80, 0x80, 0x87, 0x01, 0x20, 0x10, 0x37, 0x03, 0x10, 0x20, 0x0f, 0x0f, 0x0b
    , 0x05, 0x42, 0x00, 0x21, 0x09, 0x42, 0x00, 0x21, 0x0d, 0x20, 0x09, 0x20, 0x07, 0x54, 0xad, 0x21
    , 0x0a ]
    (List.append [ 0x03, 0x40, 0x20, 0x0a, 0x42, 0x00, 0x52, 0x04, 0x40, 0x20, 0x09, 0x20, 0x06, 0x7c, 0x21, 0x0b
    , 0x20, 0x0b, 0xa7, 0x41, 0x03, 0x74, 0x29, 0x03, 0x80, 0x80, 0x86, 0x01, 0x21, 0x0c, 0x20, 0x0c
    , 0x20, 0x02, 0x52, 0xad, 0x21, 0x0e, 0x20, 0x0e, 0x42, 0x00, 0x52, 0x04, 0x40, 0x20, 0x0d, 0x20
    , 0x06, 0x7c, 0x21, 0x0b, 0x20, 0x0b, 0xa7, 0x41, 0x03, 0x74, 0x20, 0x0c, 0x37, 0x03, 0x80, 0x80
    , 0x85, 0x01, 0x20, 0x0d, 0x20, 0x06, 0x7c, 0x21, 0x0d, 0x05, 0x0b, 0x20, 0x09, 0x20, 0x06, 0x7c
    , 0x21, 0x09, 0x20, 0x09, 0x20, 0x07, 0x54, 0xad, 0x21, 0x0a, 0x0c, 0x01, 0x0b, 0x0b ]
    (List.append [ 0x20, 0x05, 0xa7, 0x41, 0x03, 0x74, 0x20, 0x0d, 0x37, 0x03, 0x80, 0x80, 0x85, 0x01, 0x20, 0x05
    , 0x21, 0x0f, 0x42, 0x00, 0x21, 0x05, 0x42, 0x01, 0x21, 0x06, 0x20, 0x05, 0xa7, 0x41, 0x03, 0x74
    , 0x29, 0x03, 0x80, 0x80, 0x85, 0x01, 0x21, 0x07, 0x42, 0x00, 0x21, 0x08, 0x42, 0x00, 0x21, 0x09
    , 0x20, 0x09, 0x20, 0x07, 0x54, 0xad, 0x21, 0x0a ]
    (List.append [ 0x03, 0x40, 0x20, 0x0a, 0x42, 0x00, 0x52, 0x04, 0x40, 0x20, 0x09, 0x20, 0x06, 0x7c, 0x21, 0x0b
    , 0x20, 0x0b, 0xa7, 0x41, 0x03, 0x74, 0x29, 0x03, 0x80, 0x80, 0x85, 0x01, 0x21, 0x0c, 0x20, 0x06
    , 0x20, 0x0c, 0x86, 0x21, 0x0d, 0x20, 0x08, 0x20, 0x0d, 0x84, 0x21, 0x08, 0x20, 0x09, 0x20, 0x06
    , 0x7c, 0x21, 0x09, 0x20, 0x09, 0x20, 0x07, 0x54, 0xad, 0x21, 0x0a, 0x0c, 0x01, 0x0b, 0x0b ]
    (List.append [ 0x20, 0x05, 0xa7, 0x41, 0x03, 0x74, 0x20, 0x08, 0x37, 0x03, 0x80, 0x80, 0x85, 0x01, 0x41, 0x80
    , 0x80, 0x87, 0x01, 0x42, 0x01, 0x37, 0x03, 0x00, 0x41, 0x80, 0x80, 0x87, 0x01, 0x20, 0x0f, 0x37
    , 0x03, 0x08, 0x41, 0x80, 0x80, 0x87, 0x01, 0x20, 0x10, 0x37, 0x03, 0x10, 0x20, 0x0f, 0x0f, 0x0b ]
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
    , 0x02, 0x0c, 0x01, 0x0b, 0x0b, 0x20, 0x03, 0x41, 0x18, 0x74, 0x41, 0x08, 0x72, 0x0b ]))))))))))))))))))))))))))) :=
  rfl

theorem candidate_cost_exact :
  candidateCostBound = { alu := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 22093 }, mem := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 3482 }, branch := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 2722 }, mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } } :=
  rfl

section IRSeatsSortedSetWasmProof

private def bHdr : List UInt8 :=
  [ 0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00, 0x01, 0x10, 0x02, 0x60, 0x05, 0x7e, 0x7e, 0x7e
  , 0x7e, 0x7e, 0x01, 0x7e, 0x60, 0x02, 0x7f, 0x7f, 0x01, 0x7f, 0x03, 0x03, 0x02, 0x00, 0x01, 0x05
  , 0x04, 0x01, 0x01, 0x24, 0x24, 0x07, 0x19, 0x02, 0x06, 0x6d, 0x65, 0x6d, 0x6f, 0x72, 0x79, 0x02
  , 0x00, 0x0c, 0x68, 0x61, 0x6e, 0x64, 0x6c, 0x65, 0x5f, 0x66, 0x72, 0x61, 0x6d, 0x65, 0x00, 0x01
  , 0x0a, 0x89, 0x0c, 0x02 ]
private def bF0_0 : List UInt8 :=
  [ 0xa6, 0x09, 0x02, 0x0c, 0x7e, 0x01, 0x7f, 0x42, 0x00, 0x21, 0x05, 0x42, 0x01, 0x21, 0x06, 0x42
  , 0xc0, 0x00, 0x21, 0x07, 0x20, 0x05, 0xa7, 0x41, 0x03, 0x74, 0x29, 0x03, 0x80, 0xc0, 0x84, 0x01
  , 0x21, 0x08, 0x42, 0x00, 0x21, 0x09, 0x42, 0x00, 0x21, 0x0a, 0x20, 0x09, 0x20, 0x07, 0x54, 0xad
  , 0x21, 0x0b ]
private def bF0_1 : List UInt8 :=
  [ 0x03, 0x40, 0x20, 0x0b, 0x42, 0x00, 0x52, 0x04, 0x40, 0x20, 0x08, 0x20, 0x09, 0x88, 0x21, 0x0c
  , 0x20, 0x0c, 0x20, 0x06, 0x83, 0x21, 0x0c, 0x20, 0x0c, 0x42, 0x00, 0x52, 0x04, 0x40, 0x20, 0x0a
  , 0x20, 0x06, 0x7c, 0x21, 0x0d, 0x20, 0x0d, 0xa7, 0x41, 0x03, 0x74, 0x20, 0x09, 0x37, 0x03, 0x80
  , 0x80, 0x86, 0x01, 0x20, 0x0a, 0x20, 0x06, 0x7c, 0x21, 0x0a, 0x05, 0x0b, 0x20, 0x09, 0x20, 0x06
  , 0x7c, 0x21, 0x09, 0x20, 0x09, 0x20, 0x07, 0x54, 0xad, 0x21, 0x0b, 0x0c, 0x01, 0x0b, 0x0b ]
private def bF0_2 : List UInt8 :=
  [ 0x20, 0x05, 0xa7, 0x41, 0x03, 0x74, 0x20, 0x0a, 0x37, 0x03, 0x80, 0x80, 0x86, 0x01, 0x42, 0xc1
  , 0x00, 0x21, 0x00, 0x42, 0x00, 0x21, 0x05, 0x42, 0x00, 0x21, 0x06, 0x42, 0x00, 0x21, 0x07, 0x42
  , 0x00, 0x21, 0x08, 0x42, 0x00, 0x21, 0x09, 0x42, 0x00, 0x21, 0x0a, 0x42, 0x00, 0x21, 0x0b, 0x42
  , 0x00, 0x21, 0x0c, 0x42, 0x00, 0x21, 0x0d ]
private def bF0_3 : List UInt8 :=
  [ 0x42, 0x00, 0x21, 0x05, 0x42, 0x01, 0x21, 0x06, 0x42, 0xc0, 0x00, 0x21, 0x08, 0x20, 0x05, 0xa7
  , 0x41, 0x03, 0x74, 0x29, 0x03, 0x80, 0x80, 0x86, 0x01, 0x21, 0x07, 0x20, 0x01, 0x20, 0x05, 0x51
  , 0xad, 0x21, 0x0f, 0x20, 0x0f, 0x42, 0x00, 0x52, 0x04, 0x40, 0x20, 0x07, 0x20, 0x08, 0x51, 0xad
  , 0x21, 0x0f, 0x20, 0x0f, 0x42, 0x00, 0x52, 0x04, 0x40, 0x42, 0x00, 0x21, 0x09, 0x42, 0xc1, 0x00
  , 0x21, 0x0e, 0x20, 0x09, 0x20, 0x0e, 0x54, 0xad, 0x21, 0x0a ]
private def bF0_4 : List UInt8 :=
  [ 0x03, 0x40, 0x20, 0x0a, 0x42, 0x00, 0x52, 0x04, 0x40, 0x20, 0x09, 0xa7, 0x41, 0x03, 0x74, 0x29
  , 0x03, 0x80, 0x80, 0x86, 0x01, 0x21, 0x0c, 0x20, 0x09, 0xa7, 0x41, 0x03, 0x74, 0x20, 0x0c, 0x37
  , 0x03, 0x80, 0x80, 0x85, 0x01, 0x20, 0x09, 0x20, 0x06, 0x7c, 0x21, 0x09, 0x20, 0x09, 0x20, 0x0e
  , 0x54, 0xad, 0x21, 0x0a, 0x0c, 0x01, 0x0b, 0x0b ]
private def bF0_5 : List UInt8 :=
  [ 0x20, 0x06, 0x21, 0x0f, 0x42, 0x00, 0x21, 0x05, 0x42, 0x01, 0x21, 0x06, 0x20, 0x05, 0xa7, 0x41
  , 0x03, 0x74, 0x29, 0x03, 0x80, 0x80, 0x85, 0x01, 0x21, 0x07, 0x42, 0x00, 0x21, 0x08, 0x42, 0x00
  , 0x21, 0x09, 0x20, 0x09, 0x20, 0x07, 0x54, 0xad, 0x21, 0x0a ]
private def bF0_6 : List UInt8 :=
  [ 0x03, 0x40, 0x20, 0x0a, 0x42, 0x00, 0x52, 0x04, 0x40, 0x20, 0x09, 0x20, 0x06, 0x7c, 0x21, 0x0b
  , 0x20, 0x0b, 0xa7, 0x41, 0x03, 0x74, 0x29, 0x03, 0x80, 0x80, 0x85, 0x01, 0x21, 0x0c, 0x20, 0x06
  , 0x20, 0x0c, 0x86, 0x21, 0x0d, 0x20, 0x08, 0x20, 0x0d, 0x84, 0x21, 0x08, 0x20, 0x09, 0x20, 0x06
  , 0x7c, 0x21, 0x09, 0x20, 0x09, 0x20, 0x07, 0x54, 0xad, 0x21, 0x0a, 0x0c, 0x01, 0x0b, 0x0b ]
private def bF0_7 : List UInt8 :=
  [ 0x20, 0x05, 0xa7, 0x41, 0x03, 0x74, 0x20, 0x08, 0x37, 0x03, 0x80, 0x80, 0x85, 0x01, 0x41, 0x80
  , 0x80, 0x87, 0x01, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x80, 0x80, 0x87, 0x01, 0x20, 0x0f, 0x37
  , 0x03, 0x08, 0x41, 0x80, 0x80, 0x87, 0x01, 0x20, 0x10, 0x37, 0x03, 0x10, 0x20, 0x0f, 0x0f, 0x05 ]
private def bF0_8 : List UInt8 :=
  [ 0x42, 0x00, 0x21, 0x09, 0x20, 0x09, 0x20, 0x07, 0x54, 0xad, 0x21, 0x0a, 0x20, 0x0a, 0x42, 0x00
  , 0x52, 0x04, 0x40, 0x20, 0x09, 0x20, 0x06, 0x7c, 0x21, 0x0b, 0x20, 0x0b, 0xa7, 0x41, 0x03, 0x74
  , 0x29, 0x03, 0x80, 0x80, 0x86, 0x01, 0x21, 0x0c, 0x20, 0x0c, 0x20, 0x09, 0x51, 0xad, 0x21, 0x0a
  , 0x05, 0x0b ]
private def bF0_9 : List UInt8 :=
  [ 0x03, 0x40, 0x20, 0x0a, 0x42, 0x00, 0x52, 0x04, 0x40, 0x20, 0x09, 0x20, 0x06, 0x7c, 0x21, 0x0b
  , 0x20, 0x0b, 0xa7, 0x41, 0x03, 0x74, 0x20, 0x09, 0x37, 0x03, 0x80, 0x80, 0x85, 0x01, 0x20, 0x09
  , 0x20, 0x06, 0x7c, 0x21, 0x09, 0x20, 0x09, 0x20, 0x07, 0x54, 0xad, 0x21, 0x0a, 0x20, 0x0a, 0x42
  , 0x00, 0x52, 0x04, 0x40, 0x20, 0x09, 0x20, 0x06, 0x7c, 0x21, 0x0b, 0x20, 0x0b, 0xa7, 0x41, 0x03
  , 0x74, 0x29, 0x03, 0x80, 0x80, 0x86, 0x01, 0x21, 0x0c, 0x20, 0x0c, 0x20, 0x09, 0x51, 0xad, 0x21
  , 0x0a, 0x05, 0x0b, 0x0c, 0x01, 0x0b, 0x0b ]
private def bF0_10 : List UInt8 :=
  [ 0x20, 0x09, 0x20, 0x06, 0x7c, 0x21, 0x0b, 0x20, 0x0b, 0xa7, 0x41, 0x03, 0x74, 0x20, 0x09, 0x37
  , 0x03, 0x80, 0x80, 0x85, 0x01, 0x20, 0x09, 0x21, 0x0d, 0x20, 0x0d, 0x20, 0x07, 0x54, 0xad, 0x21
  , 0x0a ]
private def bF0_11 : List UInt8 :=
  [ 0x03, 0x40, 0x20, 0x0a, 0x42, 0x00, 0x52, 0x04, 0x40, 0x20, 0x0d, 0x20, 0x06, 0x7c, 0x21, 0x0b
  , 0x20, 0x0b, 0xa7, 0x41, 0x03, 0x74, 0x29, 0x03, 0x80, 0x80, 0x86, 0x01, 0x21, 0x0c, 0x20, 0x0b
  , 0x20, 0x06, 0x7c, 0x21, 0x0e, 0x20, 0x0e, 0xa7, 0x41, 0x03, 0x74, 0x20, 0x0c, 0x37, 0x03, 0x80
  , 0x80, 0x85, 0x01, 0x20, 0x0d, 0x20, 0x06, 0x7c, 0x21, 0x0d, 0x20, 0x0d, 0x20, 0x07, 0x54, 0xad
  , 0x21, 0x0a, 0x0c, 0x01, 0x0b, 0x0b ]
private def bF0_12 : List UInt8 :=
  [ 0x20, 0x07, 0x20, 0x06, 0x7c, 0x21, 0x0e, 0x20, 0x05, 0xa7, 0x41, 0x03, 0x74, 0x20, 0x0e, 0x37
  , 0x03, 0x80, 0x80, 0x85, 0x01, 0x20, 0x09, 0x21, 0x0f, 0x42, 0x00, 0x21, 0x05, 0x42, 0x01, 0x21
  , 0x06, 0x20, 0x05, 0xa7, 0x41, 0x03, 0x74, 0x29, 0x03, 0x80, 0x80, 0x85, 0x01, 0x21, 0x07, 0x42
  , 0x00, 0x21, 0x08, 0x42, 0x00, 0x21, 0x09, 0x20, 0x09, 0x20, 0x07, 0x54, 0xad, 0x21, 0x0a ]
private def bF0_13 : List UInt8 :=
  [ 0x03, 0x40, 0x20, 0x0a, 0x42, 0x00, 0x52, 0x04, 0x40, 0x20, 0x09, 0x20, 0x06, 0x7c, 0x21, 0x0b
  , 0x20, 0x0b, 0xa7, 0x41, 0x03, 0x74, 0x29, 0x03, 0x80, 0x80, 0x85, 0x01, 0x21, 0x0c, 0x20, 0x06
  , 0x20, 0x0c, 0x86, 0x21, 0x0d, 0x20, 0x08, 0x20, 0x0d, 0x84, 0x21, 0x08, 0x20, 0x09, 0x20, 0x06
  , 0x7c, 0x21, 0x09, 0x20, 0x09, 0x20, 0x07, 0x54, 0xad, 0x21, 0x0a, 0x0c, 0x01, 0x0b, 0x0b ]
private def bF0_14 : List UInt8 :=
  [ 0x20, 0x05, 0xa7, 0x41, 0x03, 0x74, 0x20, 0x08, 0x37, 0x03, 0x80, 0x80, 0x85, 0x01, 0x41, 0x80
  , 0x80, 0x87, 0x01, 0x42, 0x01, 0x37, 0x03, 0x00, 0x41, 0x80, 0x80, 0x87, 0x01, 0x20, 0x0f, 0x37
  , 0x03, 0x08, 0x41, 0x80, 0x80, 0x87, 0x01, 0x20, 0x10, 0x37, 0x03, 0x10, 0x20, 0x0f, 0x0f, 0x0b
  , 0x05, 0x42, 0x00, 0x21, 0x09, 0x42, 0x00, 0x21, 0x0d, 0x20, 0x09, 0x20, 0x07, 0x54, 0xad, 0x21
  , 0x0a ]
private def bF0_15 : List UInt8 :=
  [ 0x03, 0x40, 0x20, 0x0a, 0x42, 0x00, 0x52, 0x04, 0x40, 0x20, 0x09, 0x20, 0x06, 0x7c, 0x21, 0x0b
  , 0x20, 0x0b, 0xa7, 0x41, 0x03, 0x74, 0x29, 0x03, 0x80, 0x80, 0x86, 0x01, 0x21, 0x0c, 0x20, 0x0c
  , 0x20, 0x02, 0x52, 0xad, 0x21, 0x0e, 0x20, 0x0e, 0x42, 0x00, 0x52, 0x04, 0x40, 0x20, 0x0d, 0x20
  , 0x06, 0x7c, 0x21, 0x0b, 0x20, 0x0b, 0xa7, 0x41, 0x03, 0x74, 0x20, 0x0c, 0x37, 0x03, 0x80, 0x80
  , 0x85, 0x01, 0x20, 0x0d, 0x20, 0x06, 0x7c, 0x21, 0x0d, 0x05, 0x0b, 0x20, 0x09, 0x20, 0x06, 0x7c
  , 0x21, 0x09, 0x20, 0x09, 0x20, 0x07, 0x54, 0xad, 0x21, 0x0a, 0x0c, 0x01, 0x0b, 0x0b ]
private def bF0_16 : List UInt8 :=
  [ 0x20, 0x05, 0xa7, 0x41, 0x03, 0x74, 0x20, 0x0d, 0x37, 0x03, 0x80, 0x80, 0x85, 0x01, 0x20, 0x05
  , 0x21, 0x0f, 0x42, 0x00, 0x21, 0x05, 0x42, 0x01, 0x21, 0x06, 0x20, 0x05, 0xa7, 0x41, 0x03, 0x74
  , 0x29, 0x03, 0x80, 0x80, 0x85, 0x01, 0x21, 0x07, 0x42, 0x00, 0x21, 0x08, 0x42, 0x00, 0x21, 0x09
  , 0x20, 0x09, 0x20, 0x07, 0x54, 0xad, 0x21, 0x0a ]
private def bF0_17 : List UInt8 :=
  [ 0x03, 0x40, 0x20, 0x0a, 0x42, 0x00, 0x52, 0x04, 0x40, 0x20, 0x09, 0x20, 0x06, 0x7c, 0x21, 0x0b
  , 0x20, 0x0b, 0xa7, 0x41, 0x03, 0x74, 0x29, 0x03, 0x80, 0x80, 0x85, 0x01, 0x21, 0x0c, 0x20, 0x06
  , 0x20, 0x0c, 0x86, 0x21, 0x0d, 0x20, 0x08, 0x20, 0x0d, 0x84, 0x21, 0x08, 0x20, 0x09, 0x20, 0x06
  , 0x7c, 0x21, 0x09, 0x20, 0x09, 0x20, 0x07, 0x54, 0xad, 0x21, 0x0a, 0x0c, 0x01, 0x0b, 0x0b ]
private def bF0_18 : List UInt8 :=
  [ 0x20, 0x05, 0xa7, 0x41, 0x03, 0x74, 0x20, 0x08, 0x37, 0x03, 0x80, 0x80, 0x85, 0x01, 0x41, 0x80
  , 0x80, 0x87, 0x01, 0x42, 0x01, 0x37, 0x03, 0x00, 0x41, 0x80, 0x80, 0x87, 0x01, 0x20, 0x0f, 0x37
  , 0x03, 0x08, 0x41, 0x80, 0x80, 0x87, 0x01, 0x20, 0x10, 0x37, 0x03, 0x10, 0x20, 0x0f, 0x0f, 0x0b ]
private def bF0_19 : List UInt8 :=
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

private noncomputable def remBodyDef : IRStmt :=
  remapInToScratchAndReturn (encodeSortedAndReturn true) (encodeSortedAndReturn false) seatsSortedSetIR.body

private noncomputable def dPre : IRStmt := takeSeq 7 decodeMaskToSortedStmt
private noncomputable def dLoop : IRStmt := takeSeq 1 (dropSeq 7 decodeMaskToSortedStmt)
private noncomputable def dPost : IRStmt := dropSeq 8 decodeMaskToSortedStmt

private noncomputable def rPre : IRStmt := takeSeq 5 remBodyDef
private noncomputable def rIf : IRStmt := dropSeq 5 remBodyDef
private noncomputable def resBr : IRStmt := ifT rIf
private noncomputable def relBr : IRStmt := ifE rIf
private noncomputable def resPre : IRStmt := takeSeq 1 resBr
private noncomputable def resIf : IRStmt := dropSeq 1 resBr
private noncomputable def fullBr : IRStmt := ifT resIf
private noncomputable def nfBr : IRStmt := ifE resIf

private noncomputable def fullPre : IRStmt := takeSeq 3 fullBr
private noncomputable def fullLoop : IRStmt := takeSeq 1 (dropSeq 3 fullBr)
private noncomputable def fullTail : IRStmt := dropSeq 4 fullBr
private noncomputable def fullEncPre : IRStmt := takeSeq 7 fullTail
private noncomputable def fullEncLoop : IRStmt := takeSeq 1 (dropSeq 7 fullTail)
private noncomputable def fullEncPost : IRStmt := dropSeq 8 fullTail

private noncomputable def nfPre : IRStmt := takeSeq 3 nfBr
private noncomputable def nfLoop1 : IRStmt := takeSeq 1 (dropSeq 3 nfBr)
private noncomputable def nfMid : IRStmt := takeSeq 4 (dropSeq 4 nfBr)
private noncomputable def nfLoop2 : IRStmt := takeSeq 1 (dropSeq 8 nfBr)
private noncomputable def nfTail : IRStmt := dropSeq 9 nfBr
private noncomputable def nfEncPre : IRStmt := takeSeq 9 nfTail
private noncomputable def nfEncLoop : IRStmt := takeSeq 1 (dropSeq 9 nfTail)
private noncomputable def nfEncPost : IRStmt := dropSeq 10 nfTail

private noncomputable def relPre : IRStmt := takeSeq 3 relBr
private noncomputable def relLoop : IRStmt := takeSeq 1 (dropSeq 3 relBr)
private noncomputable def relTail : IRStmt := dropSeq 4 relBr
private noncomputable def relEncPre : IRStmt := takeSeq 8 relTail
private noncomputable def relEncLoop : IRStmt := takeSeq 1 (dropSeq 8 relTail)
private noncomputable def relEncPost : IRStmt := dropSeq 9 relTail

private theorem h_ss0 :
    encodeU32Leb 1190 ++
    encodeVec encodeLocalDecl (compileFuncBody seatsSortedSetInterchangeIR).locals ++
    encodeInstrs (compileStmt .machine dPre) = bF0_0 := by
  simp only [dPre, takeSeq, decodeMaskToSortedStmt, IRStmt.seqList,
    compileFuncBody, compileStmt, compileBinOp, encodeInstrs_append_eq]
  rfl

private theorem h_ss1 : encodeInstrs (compileStmt .machine dLoop) = bF0_1 := by
  simp only [dLoop, takeSeq, dropSeq, decodeMaskToSortedStmt, IRStmt.seqList,
    compileStmt, compileBinOp]
  rfl

private theorem h_ss2 : encodeInstrs (compileStmt .machine dPost) = bF0_2 := by
  simp only [dPost, dropSeq, decodeMaskToSortedStmt, IRStmt.seqList,
    compileStmt, encodeInstrs_append_eq]
  rfl

private theorem h_ss3 :
    encodeInstrs (compileStmt .machine rPre) ++
    encodeInstrs [.local_get 15, .i64_const 0#64, .i64_ne] ++ [0x04, 0x40] ++
    encodeInstrs (compileStmt .machine resPre) ++
    encodeInstrs [.local_get 15, .i64_const 0#64, .i64_ne] ++ [0x04, 0x40] ++
    encodeInstrs (compileStmt .machine fullPre) = bF0_3 := by
  simp only [rPre, resPre, fullPre, fullBr, resIf, resBr, rIf, remBodyDef, takeSeq, dropSeq, ifT,
    seatsSortedSetIR, remapInToScratchAndReturn, IRStmt.seqList, compileStmt, compileBinOp, encodeInstrs_append_eq]
  rfl

private theorem h_ss4 : encodeInstrs (compileStmt .machine fullLoop) = bF0_4 := by
  simp only [fullLoop, fullBr, resIf, resBr, rIf, remBodyDef, takeSeq, dropSeq, ifT,
    seatsSortedSetIR, remapInToScratchAndReturn, IRStmt.seqList, compileStmt, compileBinOp]
  rfl

private theorem h_ss5 : encodeInstrs (compileStmt .machine fullEncPre) = bF0_5 := by
  simp only [fullEncPre, fullTail, fullBr, resIf, resBr, rIf, remBodyDef, takeSeq, dropSeq, ifT,
    seatsSortedSetIR, remapInToScratchAndReturn, encodeSortedAndReturn, IRStmt.seqList,
    compileStmt, compileBinOp, encodeInstrs_append_eq]
  rfl

private theorem h_ss6 : encodeInstrs (compileStmt .machine fullEncLoop) = bF0_6 := by
  simp only [fullEncLoop, fullTail, fullBr, resIf, resBr, rIf, remBodyDef, takeSeq, dropSeq, ifT,
    seatsSortedSetIR, remapInToScratchAndReturn, encodeSortedAndReturn, IRStmt.seqList,
    compileStmt, compileBinOp]
  rfl

private theorem h_ss7 : encodeInstrs (compileStmt .machine fullEncPost) ++ [0x05] = bF0_7 := by
  simp only [fullEncPost, fullTail, fullBr, resIf, resBr, rIf, remBodyDef, dropSeq, ifT,
    seatsSortedSetIR, remapInToScratchAndReturn, encodeSortedAndReturn, IRStmt.seqList,
    compileStmt, encodeInstrs_append_eq]
  rfl

private theorem h_ss8 : encodeInstrs (compileStmt .machine nfPre) = bF0_8 := by
  simp only [nfPre, nfBr, resIf, resBr, rIf, remBodyDef, takeSeq, dropSeq, ifT, ifE,
    seatsSortedSetIR, remapInToScratchAndReturn, IRStmt.seqList, compileStmt, compileBinOp, encodeInstrs_append_eq]
  rfl

private theorem h_ss9 : encodeInstrs (compileStmt .machine nfLoop1) = bF0_9 := by
  simp only [nfLoop1, nfBr, resIf, resBr, rIf, remBodyDef, takeSeq, dropSeq, ifT, ifE,
    seatsSortedSetIR, remapInToScratchAndReturn, IRStmt.seqList, compileStmt, compileBinOp]
  rfl

private theorem h_ss10 : encodeInstrs (compileStmt .machine nfMid) = bF0_10 := by
  simp only [nfMid, nfBr, resIf, resBr, rIf, remBodyDef, takeSeq, dropSeq, ifT, ifE,
    seatsSortedSetIR, remapInToScratchAndReturn, IRStmt.seqList, compileStmt, compileBinOp, encodeInstrs_append_eq]
  rfl

private theorem h_ss11 : encodeInstrs (compileStmt .machine nfLoop2) = bF0_11 := by
  simp only [nfLoop2, nfBr, resIf, resBr, rIf, remBodyDef, takeSeq, dropSeq, ifT, ifE,
    seatsSortedSetIR, remapInToScratchAndReturn, IRStmt.seqList, compileStmt, compileBinOp]
  rfl

private theorem h_ss12 : encodeInstrs (compileStmt .machine nfEncPre) = bF0_12 := by
  simp only [nfEncPre, nfTail, nfBr, resIf, resBr, rIf, remBodyDef, takeSeq, dropSeq, ifT, ifE,
    seatsSortedSetIR, remapInToScratchAndReturn, encodeSortedAndReturn, IRStmt.seqList,
    compileStmt, compileBinOp, encodeInstrs_append_eq]
  rfl

private theorem h_ss13 : encodeInstrs (compileStmt .machine nfEncLoop) = bF0_13 := by
  simp only [nfEncLoop, nfTail, nfBr, resIf, resBr, rIf, remBodyDef, takeSeq, dropSeq, ifT, ifE,
    seatsSortedSetIR, remapInToScratchAndReturn, encodeSortedAndReturn, IRStmt.seqList,
    compileStmt, compileBinOp]
  rfl

private theorem h_ss14 :
    encodeInstrs (compileStmt .machine nfEncPost) ++ [0x0b, 0x05] ++
    encodeInstrs (compileStmt .machine relPre) = bF0_14 := by
  simp only [nfEncPost, nfTail, nfBr, resIf, resBr, relPre, relBr, rIf, remBodyDef, takeSeq, dropSeq, ifT, ifE,
    seatsSortedSetIR, remapInToScratchAndReturn, encodeSortedAndReturn, IRStmt.seqList,
    compileStmt, compileBinOp, encodeInstrs_append_eq]
  rfl

private theorem h_ss15 : encodeInstrs (compileStmt .machine relLoop) = bF0_15 := by
  simp only [relLoop, relBr, rIf, remBodyDef, takeSeq, dropSeq, ifE,
    seatsSortedSetIR, remapInToScratchAndReturn, IRStmt.seqList, compileStmt, compileBinOp]
  rfl

private theorem h_ss16 : encodeInstrs (compileStmt .machine relEncPre) = bF0_16 := by
  simp only [relEncPre, relTail, relBr, rIf, remBodyDef, takeSeq, dropSeq, ifE,
    seatsSortedSetIR, remapInToScratchAndReturn, encodeSortedAndReturn, IRStmt.seqList,
    compileStmt, compileBinOp, encodeInstrs_append_eq]
  rfl

private theorem h_ss17 : encodeInstrs (compileStmt .machine relEncLoop) = bF0_17 := by
  simp only [relEncLoop, relTail, relBr, rIf, remBodyDef, takeSeq, dropSeq, ifE,
    seatsSortedSetIR, remapInToScratchAndReturn, encodeSortedAndReturn, IRStmt.seqList,
    compileStmt, compileBinOp]
  rfl

private theorem h_ss18 : encodeInstrs (compileStmt .machine relEncPost) ++ [0x0b] = bF0_18 := by
  simp only [relEncPost, relTail, relBr, rIf, remBodyDef, dropSeq, ifE,
    seatsSortedSetIR, remapInToScratchAndReturn, encodeSortedAndReturn, IRStmt.seqList,
    compileStmt, encodeInstrs_append_eq]
  rfl

private theorem h_ss19 : encodeInstrs compileEpilogue ++ [0x0b] = bF0_19 := rfl

private theorem h_dec_compile :
    compileStmt .machine decodeMaskToSortedStmt =
      compileStmt .machine dPre ++ compileStmt .machine dLoop ++ compileStmt .machine dPost := by
  have h1 : decodeMaskToSortedStmt =
      .seq (.assignConst 5 0#64) (.seq (.assignConst 6 1#64) (.seq (.assignConst 7 64#64)
        (.seq (.loadWord 8 .inBuf 5) (.seq (.assignConst 9 0#64) (.seq (.assignConst 10 0#64)
          (.seq (.assignBinOp 11 .ult 9 7) (.seq dLoop dPost))))))) := rfl
  have h2 : dPre =
      .seq (.assignConst 5 0#64) (.seq (.assignConst 6 1#64) (.seq (.assignConst 7 64#64)
        (.seq (.loadWord 8 .inBuf 5) (.seq (.assignConst 9 0#64) (.seq (.assignConst 10 0#64)
          (.assignBinOp 11 .ult 9 7)))))) := rfl
  rw [h1, h2]; simp only [compileStmt, List.append_assoc]

private theorem h_full_compile :
    compileStmt .machine fullBr =
      compileStmt .machine fullPre ++ compileStmt .machine fullLoop ++
      compileStmt .machine fullEncPre ++ compileStmt .machine fullEncLoop ++ compileStmt .machine fullEncPost := by
  have h1 : fullBr =
      .seq (.assignConst 9 0#64) (.seq (.assignConst 14 65#64) (.seq (.assignBinOp 10 .ult 9 14)
        (.seq fullLoop fullTail))) := rfl
  have h2 : fullPre = .seq (.assignConst 9 0#64) (.seq (.assignConst 14 65#64) (.assignBinOp 10 .ult 9 14)) := rfl
  have h3 : fullTail =
      .seq (.assignMov 15 6) (.seq (.assignConst 5 0#64) (.seq (.assignConst 6 1#64)
        (.seq (.loadWord 7 .outBuf 5) (.seq (.assignConst 8 0#64) (.seq (.assignConst 9 0#64)
          (.seq (.assignBinOp 10 .ult 9 7) (.seq fullEncLoop fullEncPost))))))) := rfl
  have h4 : fullEncPre =
      .seq (.assignMov 15 6) (.seq (.assignConst 5 0#64) (.seq (.assignConst 6 1#64)
        (.seq (.loadWord 7 .outBuf 5) (.seq (.assignConst 8 0#64) (.seq (.assignConst 9 0#64)
          (.assignBinOp 10 .ult 9 7)))))) := rfl
  rw [h1, h2, h3, h4]; simp only [compileStmt, List.append_assoc]

private theorem h_nf_compile :
    compileStmt .machine nfBr =
      compileStmt .machine nfPre ++ compileStmt .machine nfLoop1 ++ compileStmt .machine nfMid ++
      compileStmt .machine nfLoop2 ++ compileStmt .machine nfEncPre ++
      compileStmt .machine nfEncLoop ++ compileStmt .machine nfEncPost := by
  have h1 : nfBr =
      .seq (.assignConst 9 0#64) (.seq (.assignBinOp 10 .ult 9 7)
        (.seq (.ifThenElse 10 (.seqList [.assignBinOp 11 .add 9 6, .loadWord 12 .scratchBuf 11, .assignBinOp 10 .eq 12 9]) .nop)
          (.seq nfLoop1 (.seq (.assignBinOp 11 .add 9 6) (.seq (.storeWord .outBuf 11 9)
            (.seq (.assignMov 13 9) (.seq (.assignBinOp 10 .ult 13 7) (.seq nfLoop2 nfTail)))))))) := rfl
  have h2 : nfPre =
      .seq (.assignConst 9 0#64) (.seq (.assignBinOp 10 .ult 9 7)
        (.ifThenElse 10 (.seqList [.assignBinOp 11 .add 9 6, .loadWord 12 .scratchBuf 11, .assignBinOp 10 .eq 12 9]) .nop)) := rfl
  have h3 : nfMid =
      .seq (.assignBinOp 11 .add 9 6) (.seq (.storeWord .outBuf 11 9)
        (.seq (.assignMov 13 9) (.assignBinOp 10 .ult 13 7))) := rfl
  have h4 : nfTail =
      .seq (.assignBinOp 14 .add 7 6) (.seq (.storeWord .outBuf 5 14) (.seq (.assignMov 15 9)
        (.seq (.assignConst 5 0#64) (.seq (.assignConst 6 1#64) (.seq (.loadWord 7 .outBuf 5)
          (.seq (.assignConst 8 0#64) (.seq (.assignConst 9 0#64) (.seq (.assignBinOp 10 .ult 9 7)
            (.seq nfEncLoop nfEncPost))))))))) := rfl
  have h5 : nfEncPre =
      .seq (.assignBinOp 14 .add 7 6) (.seq (.storeWord .outBuf 5 14) (.seq (.assignMov 15 9)
        (.seq (.assignConst 5 0#64) (.seq (.assignConst 6 1#64) (.seq (.loadWord 7 .outBuf 5)
          (.seq (.assignConst 8 0#64) (.seq (.assignConst 9 0#64) (.assignBinOp 10 .ult 9 7)))))))) := rfl
  rw [h1, h2, h3, h4, h5]; simp only [compileStmt, List.append_assoc]

private theorem h_rel_compile :
    compileStmt .machine relBr =
      compileStmt .machine relPre ++ compileStmt .machine relLoop ++
      compileStmt .machine relEncPre ++ compileStmt .machine relEncLoop ++ compileStmt .machine relEncPost := by
  have h1 : relBr =
      .seq (.assignConst 9 0#64) (.seq (.assignConst 13 0#64) (.seq (.assignBinOp 10 .ult 9 7)
        (.seq relLoop relTail))) := rfl
  have h2 : relPre = .seq (.assignConst 9 0#64) (.seq (.assignConst 13 0#64) (.assignBinOp 10 .ult 9 7)) := rfl
  have h3 : relTail =
      .seq (.storeWord .outBuf 5 13) (.seq (.assignMov 15 5)
        (.seq (.assignConst 5 0#64) (.seq (.assignConst 6 1#64) (.seq (.loadWord 7 .outBuf 5)
          (.seq (.assignConst 8 0#64) (.seq (.assignConst 9 0#64) (.seq (.assignBinOp 10 .ult 9 7)
            (.seq relEncLoop relEncPost)))))))) := rfl
  have h4 : relEncPre =
      .seq (.storeWord .outBuf 5 13) (.seq (.assignMov 15 5)
        (.seq (.assignConst 5 0#64) (.seq (.assignConst 6 1#64) (.seq (.loadWord 7 .outBuf 5)
          (.seq (.assignConst 8 0#64) (.seq (.assignConst 9 0#64) (.assignBinOp 10 .ult 9 7))))))) := rfl
  rw [h1, h2, h3, h4]; simp only [compileStmt, List.append_assoc]

private theorem h_f0_bytes :
    encodeFuncBody (compileFuncBody seatsSortedSetInterchangeIR) =
      bF0_0 ++ bF0_1 ++ bF0_2 ++ bF0_3 ++ bF0_4 ++ bF0_5 ++ bF0_6 ++ bF0_7 ++ bF0_8 ++ bF0_9 ++ bF0_10 ++ bF0_11 ++ bF0_12 ++ bF0_13 ++ bF0_14 ++ bF0_15 ++ bF0_16 ++ bF0_17 ++ bF0_18 ++ bF0_19 := by
  have hbody : seatsSortedSetInterchangeIR.body = .seq decodeMaskToSortedStmt remBodyDef := rfl
  have hrem : remBodyDef =
      .seq (.assignConst 5 0#64) (.seq (.assignConst 6 1#64) (.seq (.assignConst 8 64#64)
        (.seq (.loadWord 7 .scratchBuf 5) (.seq (.assignBinOp 15 .eq 1 5) (.ifThenElse 15 resBr relBr))))) := rfl
  have hrpre : rPre =
      .seq (.assignConst 5 0#64) (.seq (.assignConst 6 1#64) (.seq (.assignConst 8 64#64)
        (.seq (.loadWord 7 .scratchBuf 5) (.assignBinOp 15 .eq 1 5)))) := rfl
  have hres : resBr = .seq (.assignBinOp 15 .eq 7 8) (.ifThenElse 15 fullBr nfBr) := rfl
  have hrespre : resPre = .assignBinOp 15 .eq 7 8 := rfl
  have hstmt : compileStmt .machine seatsSortedSetInterchangeIR.body =
      compileStmt .machine dPre ++ compileStmt .machine dLoop ++ compileStmt .machine dPost ++
      compileStmt .machine rPre ++
      ([.local_get 15, .i64_const 0#64, .i64_ne] : List Instr) ++
      [.if_ .empty
        (compileStmt .machine resPre ++
         ([.local_get 15, .i64_const 0#64, .i64_ne] : List Instr) ++
         [.if_ .empty (compileStmt .machine fullBr) (some (compileStmt .machine nfBr))])
        (some (compileStmt .machine relBr))] := by
    rw [hbody, compileStmt, h_dec_compile, hrem, hrpre, hres, hrespre]
    simp only [compileStmt, List.cons_append, List.nil_append, List.append_assoc]
  have hpay : encodeFuncBodyPayload (compileFuncBody seatsSortedSetInterchangeIR) =
      encodeVec encodeLocalDecl (compileFuncBody seatsSortedSetInterchangeIR).locals ++
        encodeInstrs (compileStmt .machine dPre) ++
        bF0_1 ++ bF0_2 ++ bF0_3 ++ bF0_4 ++ bF0_5 ++ bF0_6 ++ bF0_7 ++ bF0_8 ++ bF0_9 ++ bF0_10 ++ bF0_11 ++ bF0_12 ++ bF0_13 ++ bF0_14 ++ bF0_15 ++ bF0_16 ++ bF0_17 ++ bF0_18 ++ bF0_19 := by
    unfold encodeFuncBodyPayload compileFuncBody compileProgBody
    rw [show seatsSortedSetInterchangeIR.mode = .machine from rfl, hstmt]
    simp only [encodeInstrs_append_eq]
    rw [h_ss1, h_ss2]
    have hOuter :
        encodeInstrs (compileStmt .machine rPre) ++
        encodeInstrs [.local_get 15, .i64_const 0#64, .i64_ne] ++
        encodeInstrs [.if_ .empty
          (compileStmt .machine resPre ++
           ([.local_get 15, .i64_const 0#64, .i64_ne] : List Instr) ++
           [.if_ .empty (compileStmt .machine fullBr) (some (compileStmt .machine nfBr))])
          (some (compileStmt .machine relBr))] =
        bF0_3 ++ bF0_4 ++ bF0_5 ++ bF0_6 ++ bF0_7 ++ bF0_8 ++ bF0_9 ++ bF0_10 ++ bF0_11 ++ bF0_12 ++ bF0_13 ++ bF0_14 ++ bF0_15 ++ bF0_16 ++ bF0_17 ++ bF0_18 := by
      rw [h_full_compile, h_nf_compile, h_rel_compile]
      simp only [encodeInstrs, encodeInstr, encodeBlockType, encodeInstrs_append_eq, List.append_nil]
      rw [h_ss4, h_ss5, h_ss6, h_ss8, h_ss9, h_ss10, h_ss11, h_ss12, h_ss13, h_ss15, h_ss16, h_ss17]
      rw [← h_ss3, ← h_ss7, ← h_ss14, ← h_ss18]
      simp only [encodeInstrs, encodeInstr, List.append_nil, List.cons_append, List.nil_append, List.append_assoc]
    rw [← h_ss19]
    have hOuterE :
        encodeInstrs (compileStmt .machine rPre) ++
        (encodeInstrs [.local_get 15, .i64_const 0#64, .i64_ne] ++
        (encodeInstrs [.if_ .empty
          (compileStmt .machine resPre ++
           ([.local_get 15, .i64_const 0#64, .i64_ne] : List Instr) ++
           [.if_ .empty (compileStmt .machine fullBr) (some (compileStmt .machine nfBr))])
          (some (compileStmt .machine relBr))] ++
        (encodeInstrs compileEpilogue ++ [0x0b]))) =
        bF0_3 ++ (bF0_4 ++ (bF0_5 ++ (bF0_6 ++ (bF0_7 ++ (bF0_8 ++ (bF0_9 ++ (bF0_10 ++
        (bF0_11 ++ (bF0_12 ++ (bF0_13 ++ (bF0_14 ++ (bF0_15 ++ (bF0_16 ++ (bF0_17 ++
        (bF0_18 ++ (encodeInstrs compileEpilogue ++ [0x0b])))))))))))))))) := by
      have h1 := congrArg (· ++ (encodeInstrs compileEpilogue ++ [0x0b])) hOuter
      simpa only [List.append_assoc] using h1
    simp only [List.append_assoc] at hOuterE ⊢
    rw [hOuterE]
  have hlen : (encodeFuncBodyPayload (compileFuncBody seatsSortedSetInterchangeIR)).length = 1190 := by
    rw [hpay]
    have hl0 : (encodeVec encodeLocalDecl (compileFuncBody seatsSortedSetInterchangeIR).locals ++
        encodeInstrs (compileStmt .machine dPre)).length = 48 := by
      simp only [dPre, takeSeq, decodeMaskToSortedStmt, IRStmt.seqList,
        compileFuncBody, compileStmt, compileBinOp, encodeInstrs_append_eq, List.length_append]
      rfl
    have l_bF0_1 : bF0_1.length = 79 := rfl
    have l_bF0_2 : bF0_2.length = 55 := rfl
    have l_bF0_3 : bF0_3.length = 74 := rfl
    have l_bF0_4 : bF0_4.length = 56 := rfl
    have l_bF0_5 : bF0_5.length = 42 := rfl
    have l_bF0_6 : bF0_6.length = 63 := rfl
    have l_bF0_7 : bF0_7.length = 48 := rfl
    have l_bF0_8 : bF0_8.length = 50 := rfl
    have l_bF0_9 : bF0_9.length = 87 := rfl
    have l_bF0_10 : bF0_10.length = 33 := rfl
    have l_bF0_11 : bF0_11.length = 70 := rfl
    have l_bF0_12 : bF0_12.length = 63 := rfl
    have l_bF0_13 : bF0_13.length = 63 := rfl
    have l_bF0_14 : bF0_14.length = 65 := rfl
    have l_bF0_15 : bF0_15.length = 94 := rfl
    have l_bF0_16 : bF0_16.length = 56 := rfl
    have l_bF0_17 : bF0_17.length = 63 := rfl
    have l_bF0_18 : bF0_18.length = 48 := rfl
    have l_bF0_19 : bF0_19.length = 33 := rfl
    simp only [List.length_append] at hl0 ⊢
    rw [show (encodeVec encodeLocalDecl (compileFuncBody seatsSortedSetInterchangeIR).locals).length +
          (encodeInstrs (compileStmt .machine dPre)).length = 48 from hl0,
        l_bF0_1, l_bF0_2, l_bF0_3, l_bF0_4, l_bF0_5, l_bF0_6, l_bF0_7, l_bF0_8, l_bF0_9, l_bF0_10, l_bF0_11, l_bF0_12, l_bF0_13, l_bF0_14, l_bF0_15, l_bF0_16, l_bF0_17, l_bF0_18, l_bF0_19]
  unfold encodeFuncBody; dsimp only
  rw [hlen, hpay]
  simp only [← List.append_assoc, h_ss0]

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
    candidateBytes = wasmCanonSeatsSortedSetBytes := by
  unfold wasmCanonSeatsSortedSetBytes encodeModule encodeCodeSec
  rw [encodeExportSec_canon wasmCanonSeatsSortedSetMod rfl]
  simp only [wasmCanonSeatsSortedSetMod, compileIRToWasmCanonMachine, List.isEmpty_cons,
    Bool.false_eq_true, ↓reduceIte, encodeSection, encodeVec, List.length_cons, List.length_nil,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, h_f0_bytes, h_f1_bytes]
  have hLenCode : (encodeU32Leb (0 + 1 + 1) ++
      (bF0_0 ++ bF0_1 ++ bF0_2 ++ bF0_3 ++ bF0_4 ++ bF0_5 ++ bF0_6 ++ bF0_7 ++ bF0_8 ++ bF0_9 ++ bF0_10 ++ bF0_11 ++ bF0_12 ++ bF0_13 ++ bF0_14 ++ bF0_15 ++ bF0_16 ++ bF0_17 ++ bF0_18 ++ bF0_19 ++
       (bF1_0 ++ bF1_1 ++ bF1_2 ++ bF1_3 ++ bF1_4 ++ bF1_5 ++ bF1_6))).length = 1545 := by
    have l0 : (encodeU32Leb (0 + 1 + 1)).length = 1 := rfl
    have l_bF0_0 : bF0_0.length = 50 := rfl
    have l_bF0_1 : bF0_1.length = 79 := rfl
    have l_bF0_2 : bF0_2.length = 55 := rfl
    have l_bF0_3 : bF0_3.length = 74 := rfl
    have l_bF0_4 : bF0_4.length = 56 := rfl
    have l_bF0_5 : bF0_5.length = 42 := rfl
    have l_bF0_6 : bF0_6.length = 63 := rfl
    have l_bF0_7 : bF0_7.length = 48 := rfl
    have l_bF0_8 : bF0_8.length = 50 := rfl
    have l_bF0_9 : bF0_9.length = 87 := rfl
    have l_bF0_10 : bF0_10.length = 33 := rfl
    have l_bF0_11 : bF0_11.length = 70 := rfl
    have l_bF0_12 : bF0_12.length = 63 := rfl
    have l_bF0_13 : bF0_13.length = 63 := rfl
    have l_bF0_14 : bF0_14.length = 65 := rfl
    have l_bF0_15 : bF0_15.length = 94 := rfl
    have l_bF0_16 : bF0_16.length = 56 := rfl
    have l_bF0_17 : bF0_17.length = 63 := rfl
    have l_bF0_18 : bF0_18.length = 48 := rfl
    have l_bF0_19 : bF0_19.length = 33 := rfl
    have l_bF1_0 : bF1_0.length = 54 := rfl
    have l_bF1_1 : bF1_1.length = 48 := rfl
    have l_bF1_2 : bF1_2.length = 56 := rfl
    have l_bF1_3 : bF1_3.length = 42 := rfl
    have l_bF1_4 : bF1_4.length = 32 := rfl
    have l_bF1_5 : bF1_5.length = 42 := rfl
    have l_bF1_6 : bF1_6.length = 78 := rfl
    simp only [List.length_append, l0, l_bF0_0, l_bF0_1, l_bF0_2, l_bF0_3, l_bF0_4, l_bF0_5, l_bF0_6, l_bF0_7, l_bF0_8, l_bF0_9, l_bF0_10, l_bF0_11, l_bF0_12, l_bF0_13, l_bF0_14, l_bF0_15, l_bF0_16, l_bF0_17, l_bF0_18, l_bF0_19, l_bF1_0, l_bF1_1, l_bF1_2, l_bF1_3, l_bF1_4, l_bF1_5, l_bF1_6]
  rw [hLenCode]
  have hHdrEq :
      WASM_MAGIC ++ WASM_VERSION ++
        encodeTypeSec { types := [wrelaEntryType, WrelaIRToWasm.handleFrameType], funcs := [0, 1],
                        memory := some { minPages := WASM_PAGES, maxPages := WASM_PAGES },
                        exports := [{ name := "memory", desc := .mem 0 }, { name := "handle_frame", desc := .func 1 }],
                        codes := [compileFuncBody seatsSortedSetInterchangeIR, compileMachineHandleFrame 1 2] } ++
        encodeFuncSec { types := [wrelaEntryType, WrelaIRToWasm.handleFrameType], funcs := [0, 1],
                        memory := some { minPages := WASM_PAGES, maxPages := WASM_PAGES },
                        exports := [{ name := "memory", desc := .mem 0 }, { name := "handle_frame", desc := .func 1 }],
                        codes := [compileFuncBody seatsSortedSetInterchangeIR, compileMachineHandleFrame 1 2] } ++
        encodeMemSec { types := [wrelaEntryType, WrelaIRToWasm.handleFrameType], funcs := [0, 1],
                       memory := some { minPages := WASM_PAGES, maxPages := WASM_PAGES },
                       exports := [{ name := "memory", desc := .mem 0 }, { name := "handle_frame", desc := .func 1 }],
                       codes := [compileFuncBody seatsSortedSetInterchangeIR, compileMachineHandleFrame 1 2] } ++
        [0x07, 0x19, 0x02, 0x06, 0x6d, 0x65, 0x6d, 0x6f, 0x72, 0x79, 0x02, 0x00,
         0x0c, 0x68, 0x61, 0x6e, 0x64, 0x6c, 0x65, 0x5f, 0x66, 0x72, 0x61, 0x6d, 0x65, 0x00, 0x01] ++
        ([0x0a] ++ encodeU32Leb 1545 ++ encodeU32Leb (0 + 1 + 1)) = bHdr := rfl
  change List.append bHdr (List.append bF0_0 (List.append bF0_1 (List.append bF0_2 (List.append bF0_3 (List.append bF0_4 (List.append bF0_5 (List.append bF0_6 (List.append bF0_7 (List.append bF0_8 (List.append bF0_9 (List.append bF0_10 (List.append bF0_11 (List.append bF0_12 (List.append bF0_13 (List.append bF0_14 (List.append bF0_15 (List.append bF0_16 (List.append bF0_17 (List.append bF0_18 (List.append bF0_19 (List.append bF1_0 (List.append bF1_1 (List.append bF1_2 (List.append bF1_3 (List.append bF1_4 (List.append bF1_5 bF1_6)))))))))))))))))))))))))) = _
  simp only [List.append_eq, ← List.append_assoc] at hHdrEq ⊢
  rw [hHdrEq]

private theorem h_fuel_eq : candidateContract.fuelLimit = canonMachineFuel seatsSortedSetInterchangeIR 1 0 := rfl
private theorem h_cost_eq : candidateContract.costBound = canonMachineCostVec seatsSortedSetInterchangeIR 1 0 := rfl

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
      .ok ⟨wasmCanonSeatsSortedSetMod⟩ := by
  rw [candidateBytes_eq_compiled]
  exact wasmCanonSeatsSortedSet_validatePrivateApp candidateContract expSha256 rfl rfl rfl rfl rfl

private theorem evalIRProg_outWords_len1 {inp : IRInput} {res : IRResult}
    (h : evalIRProg seatsSortedSetInterchangeIR inp = some res) : res.outWords.length = 1 := by
  unfold evalIRProg at h
  cases hs : evalIRStmt seatsSortedSetInterchangeIR.mode seatsSortedSetInterchangeIR.body (initIRState inp) with
  | fault => simp [hs] at h
  | cont _ => simp [hs] at h; subst h; rfl
  | halted _ => simp [hs] at h; subst h; rfl

theorem candidate_total_correct_aux :
    TotalCorrectWasmCanon canonicalBehavior canonicalDeploy candidateContract
      candidateBytes candidateCostBound 1 1 (some expSha256) := by
  refine ⟨expSha256, rfl, by decide, rfl, ⟨wasmCanonSeatsSortedSetMod⟩, validate_ok,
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
          · obtain ⟨res, heval0, hStepA, hStatusBin⟩ := seatsSortedSetInterchangeIR_eval_spec mask .reserve
            have hOutLen := evalIRProg_outWords_len1 heval0
            have hEffLen : res.effects.length ≤ 0 := by
              rcases hStepA with ⟨_, _, _, _, hEN⟩ | ⟨_, _, _, hEN⟩ <;> simp [hEN]
            obtain ⟨finalMem, cost, hexec, _, hFSz, hCostLe, hSec, hRejPost, hAccPost⟩ :=
              compileIRToWasmCanonMachine_simulates seatsSortedSetInterchangeIR seatsSortedSetInterchangeIR_wf 1 2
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
              · rw [h_fuel_eq]; rw [hRetEq] at hexec; simpa [candidateContract, wasmCanonSeatsSortedSetMod] using hexec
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
                rcases hStatusBin with h1 | h0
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
              · rw [h_fuel_eq]; rw [hRetEq] at hexec; simpa [candidateContract, wasmCanonSeatsSortedSetMod] using hexec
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
              obtain ⟨res, heval0, hStepA, _⟩ := seatsSortedSetInterchangeIR_eval_spec mask (.release seatFin)
              rw [hSeatBv] at heval0
              have hOutLen := evalIRProg_outWords_len1 heval0
              obtain ⟨hDenNew, hDecOk, hEffNil⟩ := hStepA
              have hResSt : res.status = 1#64 ∧ res.reply = 0#64 := by
                unfold decodeSeatsOutcome at hDecOk
                by_cases h1 : res.status = 1#64
                · simp [h1] at hDecOk; exact ⟨h1, hDecOk⟩
                · simp [h1] at hDecOk
              have hResStNe0 : res.status ≠ 0#64 := by rw [hResSt.1]; decide
              have hResEffLen : res.effects.length = 0 := by rw [hEffNil]; rfl
              obtain ⟨finalMem, cost, hexec, _, hFSz, hCostLe, hSec, _, hAccPost⟩ :=
                compileIRToWasmCanonMachine_simulates seatsSortedSetInterchangeIR seatsSortedSetInterchangeIR_wf 1 2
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
              · rw [h_fuel_eq]; rw [hRetEq] at hexec; simpa [candidateContract, wasmCanonSeatsSortedSetMod] using hexec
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
          · obtain ⟨res, heval0, hStepA, _⟩ := seatsSortedSetInterchangeIR_eval_spec mask .reserve
            have hEffLen : res.effects.length ≤ 0 := by
              rcases hStepA with ⟨_, _, _, _, hEN⟩ | ⟨_, _, _, hEN⟩ <;> simp [hEN]
            dsimp only [stateBytes, inputBytes, m1, m2] at h1 h2
            rw [h_fuel_eq] at h1 h2
            exact compileIRToWasmCanonMachine_secret_ni seatsSortedSetInterchangeIR seatsSortedSetInterchangeIR_wf 1 2
              (by decide) rfl (by decide) (by decide)
              [mask] rfl 0 (by decide) [] (by decide) entropyBytes hEnt mem1 mem2 hPg1 hSz1 hPg2 hSz2
              heval0 0 (by decide) hEffLen ret1 f1 c1 ret2 f2 c2
              (by simpa [candidateContract, wasmCanonSeatsSortedSetMod] using h1)
              (by simpa [candidateContract, wasmCanonSeatsSortedSetMod] using h2)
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
              obtain ⟨res, heval0, hStepA, _⟩ := seatsSortedSetInterchangeIR_eval_spec mask (.release seatFin)
              rw [hSeatBv] at heval0
              obtain ⟨_, _, hEffNil⟩ := hStepA
              dsimp only [stateBytes, inputBytes, m1, m2] at h1 h2
              rw [h_fuel_eq] at h1 h2
              exact compileIRToWasmCanonMachine_secret_ni seatsSortedSetInterchangeIR seatsSortedSetInterchangeIR_wf 1 2
                (by decide) rfl (by decide) (by decide)
                [mask] rfl 1 (by decide) [a0] (by simp) entropyBytes hEnt mem1 mem2 hPg1 hSz1 hPg2 hSz2
                heval0 0 (by decide) (by simp [hEffNil]) ret1 f1 c1 ret2 f2 c2
                (by simpa [candidateContract, wasmCanonSeatsSortedSetMod] using h1)
                (by simpa [candidateContract, wasmCanonSeatsSortedSetMod] using h2)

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

end IRSeatsSortedSetWasmProof

theorem candidate_total_correct :
  WrelaTargets.Isa.WasmTarget.TotalCorrectWasmCanon canonicalBehavior canonicalDeploy candidateContract candidateBytes candidateCostBound 1 1 (some [ 0x49, 0x0f, 0xa5, 0x42, 0x7e, 0xe4, 0x89, 0xcd, 0xfb, 0xaf, 0x47, 0xc7, 0x3a, 0xc0, 0x43, 0x5d
    , 0x72, 0x0b, 0x5e, 0xd5, 0xc7, 0x3d, 0xef, 0x98, 0xd7, 0xeb, 0x96, 0xe9, 0x01, 0x79, 0x35, 0x40 ]) :=
  candidate_total_correct_aux

theorem candidate_budget_ok :
  WrelaTargets.Isa.WasmTarget.WithinBudgetWasmCanon canonicalBehavior canonicalDeploy candidateContract candidateCostBound 1 1 :=
  candidate_budget_ok_aux

theorem spec_non_vacuous :
  WrelaCore.Core.Canonical.NonVacuous canonicalBehavior :=
  spec_non_vacuous_aux
