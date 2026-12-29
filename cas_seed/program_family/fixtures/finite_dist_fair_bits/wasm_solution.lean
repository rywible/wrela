/-
  IR-backed 6-kernel `wasm_int` proof for `finite_dist_fair_bits`.
  Imports shared target-independent spec libraries (`WrelaIR`, `FamilyIRSpecLib`,
  `FamilyCanonSpecLib`) and `WrelaIRToWasm` from `.cas/heads/prooflib`, proving
  `TotalCorrectWasmCanon`, `WithinBudgetWasmCanon`, and `NonVacuous` against the
  EXACT SAME canonical `BehaviorId` as the RV64IM proof.

  Zero `sorry`, zero custom axioms, zero `native_decide`/`bv_decide`, zero floats.
-/
import WrelaCore.Core.Canonical
import WrelaTargets.Isa.WasmTarget
import WrelaIR
import FamilyIRSpecLib
import FamilyCanonSpecLib
import WrelaIRToWasm

set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

open WrelaCore.Semantics
open WrelaCore.Constitution
open WrelaCore.Core.RelationalContract
open WrelaCore.Core.Canonical
open WrelaTargets.Isa.Wasm
open WrelaTargets.Isa.WasmTarget
open WrelaIR
open FamilyIRSpecLib
open FamilyCanonSpecLib
open WrelaIRToWasm

def canonicalBehavior : WrelaCore.Core.Canonical.CanonBehavior :=
  WrelaCore.Core.Canonical.CanonBehavior.pure { name := "finite_dist_fair_bits", params := [{ name := "bits", ty := (WrelaCore.Core.Canonical.CanonType.seq WrelaCore.Core.Canonical.CanonType.u64 3 3) }], retTy := WrelaCore.Core.Canonical.CanonType.u64, dom := (WrelaCore.Core.Canonical.CanonExpr.quant WrelaCore.Core.Canonical.CanonQuantKind.forallQ "i" (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) (WrelaCore.Core.Canonical.CanonExpr.call "len" [(WrelaCore.Core.Canonical.CanonExpr.var "bits")]) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.index (WrelaCore.Core.Canonical.CanonExpr.var "bits") (WrelaCore.Core.Canonical.CanonExpr.var "i")) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1))), accept := (WrelaCore.Core.Canonical.CanonExpr.boolLit true), ensure := (WrelaCore.Core.Canonical.CanonExpr.letE "idx" (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.index (WrelaCore.Core.Canonical.CanonExpr.var "bits") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.mul (WrelaCore.Core.Canonical.CanonExpr.u64Lit 2) (WrelaCore.Core.Canonical.CanonExpr.index (WrelaCore.Core.Canonical.CanonExpr.var "bits") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.mul (WrelaCore.Core.Canonical.CanonExpr.u64Lit 4) (WrelaCore.Core.Canonical.CanonExpr.index (WrelaCore.Core.Canonical.CanonExpr.var "bits") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 2)))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "result") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 2)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "result") (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.lt (WrelaCore.Core.Canonical.CanonExpr.var "idx") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 4)) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "idx") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 7)) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 2) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)))))), tie := WrelaCore.Core.Canonical.CanonTiePolicy.unique }

def canonicalDeploy : WrelaCore.Core.Canonical.CanonDeploy :=
  { checkerVersion := 1, target := "wasm_int", stepBudget := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 32768 }, maxEffects := 0, maxMemBytes := 2359296, memoryMode := WrelaCore.Core.Canonical.CanonMemoryMode.privateMem, extraConstraints := [] }

def candidateContract : WrelaTargets.Isa.WasmTarget.WasmAppContract :=
  { profile        := .wasm_int_private
    layout         := WrelaTargets.Isa.WasmTarget.standardPrivateLayout
    entryName      := "handle_frame"
    entrySig       := .i32PairToI32
    expectedDigest := some
      [ 0x42, 0xa7, 0x07, 0x49, 0xbf, 0xad, 0xb3, 0x9b, 0x0e, 0x7f, 0x9b, 0xcc, 0x54, 0x0b, 0x40, 0x5b
      , 0x96, 0x83, 0xe7, 0xc9, 0x4f, 0xea, 0xda, 0x7e, 0x54, 0x44, 0x2c, 0x8f, 0xfe, 0x25, 0x5a, 0xbc ]
    fuelLimit      := 18710
    costBound      := { alu := 13459, mem := 3090, branch := 2064, mulDiv := 0, call := 1 } }

def candidateBytes : List UInt8 :=
  List.append [ 0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00, 0x01, 0x10, 0x02, 0x60, 0x05, 0x7e, 0x7e, 0x7e
    , 0x7e, 0x7e, 0x01, 0x7e, 0x60, 0x02, 0x7f, 0x7f, 0x01, 0x7f, 0x03, 0x03, 0x02, 0x00, 0x01, 0x05
    , 0x04, 0x01, 0x01, 0x24, 0x24, 0x07, 0x19, 0x02, 0x06, 0x6d, 0x65, 0x6d, 0x6f, 0x72, 0x79, 0x02
    , 0x00, 0x0c, 0x68, 0x61, 0x6e, 0x64, 0x6c, 0x65, 0x5f, 0x66, 0x72, 0x61, 0x6d, 0x65, 0x00, 0x01
    , 0x0a, 0x96, 0x03, 0x02 ] (List.append [ 0xcd, 0x01, 0x02, 0x0c, 0x7e, 0x01, 0x7f ] (List.append [ 0x42, 0x00, 0x21, 0x05, 0x42, 0x01, 0x21, 0x06, 0x42, 0x02, 0x21, 0x07, 0x20, 0x05, 0xa7, 0x41
    , 0x03, 0x74, 0x29, 0x03, 0x80, 0xc0, 0x84, 0x01, 0x21, 0x08, 0x20, 0x08, 0x20, 0x06, 0x83, 0x21
    , 0x08, 0x20, 0x06, 0xa7, 0x41, 0x03, 0x74, 0x29, 0x03, 0x80, 0xc0, 0x84, 0x01, 0x21, 0x09, 0x20
    , 0x09, 0x20, 0x06, 0x83, 0x21, 0x09, 0x20, 0x09, 0x20, 0x06, 0x86, 0x21, 0x09, 0x20, 0x07, 0xa7
    , 0x41, 0x03, 0x74, 0x29, 0x03, 0x80, 0xc0, 0x84, 0x01, 0x21, 0x0a, 0x20, 0x0a, 0x20, 0x06, 0x83
    , 0x21, 0x0a, 0x20, 0x0a, 0x20, 0x07, 0x86, 0x21, 0x0a ] (List.append [ 0x20, 0x08, 0x20, 0x09, 0x84, 0x21, 0x0b, 0x20, 0x0b, 0x20, 0x0a, 0x84, 0x21, 0x0b, 0x42, 0x04
    , 0x21, 0x0c, 0x20, 0x0b, 0x20, 0x0c, 0x5a, 0xad, 0x21, 0x0d, 0x42, 0x07, 0x21, 0x0e, 0x20, 0x0b
    , 0x20, 0x0e, 0x51, 0xad, 0x21, 0x0f, 0x20, 0x0d, 0x20, 0x0f, 0x7c, 0x21, 0x0d, 0x41, 0x80, 0x80
    , 0x87, 0x01, 0x42, 0x01, 0x37, 0x03, 0x00, 0x41, 0x80, 0x80, 0x87, 0x01, 0x20, 0x0d, 0x37, 0x03
    , 0x08, 0x41, 0x80, 0x80, 0x87, 0x01, 0x20, 0x10, 0x37, 0x03, 0x10, 0x20, 0x0d, 0x0f ] (List.append [ 0x41, 0x80, 0x80, 0x87, 0x01, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x80, 0x80, 0x87, 0x01, 0x42
    , 0x00, 0x37, 0x03, 0x08, 0x41, 0x80, 0x80, 0x87, 0x01, 0x20, 0x10, 0x37, 0x03, 0x10, 0x42, 0x00
    , 0x0b ] (List.append [ 0xc4, 0x01, 0x01, 0x02, 0x7f, 0x20, 0x00, 0x41, 0x00, 0x47, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b
    , 0x20, 0x01, 0x41, 0x07, 0x71, 0x41, 0x00, 0x47, 0x04, 0x40, 0x41, 0x7e, 0x0f, 0x0b, 0x20, 0x01
    , 0x41, 0x03, 0x76, 0x22, 0x03, 0x41, 0x03, 0x49, 0x04, 0x40, 0x41, 0x7e, 0x0f, 0x0b, 0x20, 0x03
    , 0x41, 0x03, 0x4b, 0x04, 0x40, 0x41, 0x7e, 0x0f, 0x0b ] (List.append [ 0x41, 0x00, 0x21, 0x02, 0x03, 0x40, 0x20, 0x02, 0x41, 0x80, 0xc0, 0x00, 0x49, 0x04, 0x40, 0x20
    , 0x02, 0x42, 0x00, 0x37, 0x03, 0x80, 0xc0, 0x84, 0x01, 0x20, 0x02, 0x42, 0x00, 0x37, 0x03, 0x80
    , 0x80, 0x85, 0x01, 0x20, 0x02, 0x42, 0x00, 0x37, 0x03, 0x80, 0x80, 0x86, 0x01, 0x20, 0x02, 0x41
    , 0x08, 0x6a, 0x21, 0x02, 0x0c, 0x01, 0x0b, 0x0b ] (List.append [ 0x41, 0x00, 0x21, 0x02, 0x03, 0x40, 0x20, 0x02, 0x20, 0x01, 0x49, 0x04, 0x40, 0x20, 0x02, 0x20
    , 0x02, 0x29, 0x03, 0x80, 0x40, 0x37, 0x03, 0x80, 0xc0, 0x84, 0x01, 0x20, 0x02, 0x41, 0x08, 0x6a
    , 0x21, 0x02, 0x0c, 0x01, 0x0b, 0x0b ] ([ 0x20, 0x03, 0xad, 0x42, 0x00, 0x42, 0x00, 0x42, 0x00, 0x42, 0x00, 0x10, 0x00, 0x1a, 0x41, 0x00
    , 0x29, 0x03, 0x80, 0x80, 0x87, 0x01, 0x50, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x41, 0x00, 0x41
    , 0x00, 0x29, 0x03, 0x88, 0x80, 0x87, 0x01, 0x37, 0x03, 0x80, 0x80, 0x41, 0x41, 0x08, 0x0b ]))))))))

def candidateCostBound : WrelaCore.Constitution.CostBound :=
  { alu := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 13459 }, mem := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 3090 }, branch := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 2065 }, mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } }

theorem candidate_bytes_exact :
  candidateBytes =
    List.append [ 0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00, 0x01, 0x10, 0x02, 0x60, 0x05, 0x7e, 0x7e, 0x7e
    , 0x7e, 0x7e, 0x01, 0x7e, 0x60, 0x02, 0x7f, 0x7f, 0x01, 0x7f, 0x03, 0x03, 0x02, 0x00, 0x01, 0x05
    , 0x04, 0x01, 0x01, 0x24, 0x24, 0x07, 0x19, 0x02, 0x06, 0x6d, 0x65, 0x6d, 0x6f, 0x72, 0x79, 0x02
    , 0x00, 0x0c, 0x68, 0x61, 0x6e, 0x64, 0x6c, 0x65, 0x5f, 0x66, 0x72, 0x61, 0x6d, 0x65, 0x00, 0x01
    , 0x0a, 0x96, 0x03, 0x02 ] (List.append [ 0xcd, 0x01, 0x02, 0x0c, 0x7e, 0x01, 0x7f ] (List.append [ 0x42, 0x00, 0x21, 0x05, 0x42, 0x01, 0x21, 0x06, 0x42, 0x02, 0x21, 0x07, 0x20, 0x05, 0xa7, 0x41
    , 0x03, 0x74, 0x29, 0x03, 0x80, 0xc0, 0x84, 0x01, 0x21, 0x08, 0x20, 0x08, 0x20, 0x06, 0x83, 0x21
    , 0x08, 0x20, 0x06, 0xa7, 0x41, 0x03, 0x74, 0x29, 0x03, 0x80, 0xc0, 0x84, 0x01, 0x21, 0x09, 0x20
    , 0x09, 0x20, 0x06, 0x83, 0x21, 0x09, 0x20, 0x09, 0x20, 0x06, 0x86, 0x21, 0x09, 0x20, 0x07, 0xa7
    , 0x41, 0x03, 0x74, 0x29, 0x03, 0x80, 0xc0, 0x84, 0x01, 0x21, 0x0a, 0x20, 0x0a, 0x20, 0x06, 0x83
    , 0x21, 0x0a, 0x20, 0x0a, 0x20, 0x07, 0x86, 0x21, 0x0a ] (List.append [ 0x20, 0x08, 0x20, 0x09, 0x84, 0x21, 0x0b, 0x20, 0x0b, 0x20, 0x0a, 0x84, 0x21, 0x0b, 0x42, 0x04
    , 0x21, 0x0c, 0x20, 0x0b, 0x20, 0x0c, 0x5a, 0xad, 0x21, 0x0d, 0x42, 0x07, 0x21, 0x0e, 0x20, 0x0b
    , 0x20, 0x0e, 0x51, 0xad, 0x21, 0x0f, 0x20, 0x0d, 0x20, 0x0f, 0x7c, 0x21, 0x0d, 0x41, 0x80, 0x80
    , 0x87, 0x01, 0x42, 0x01, 0x37, 0x03, 0x00, 0x41, 0x80, 0x80, 0x87, 0x01, 0x20, 0x0d, 0x37, 0x03
    , 0x08, 0x41, 0x80, 0x80, 0x87, 0x01, 0x20, 0x10, 0x37, 0x03, 0x10, 0x20, 0x0d, 0x0f ] (List.append [ 0x41, 0x80, 0x80, 0x87, 0x01, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x80, 0x80, 0x87, 0x01, 0x42
    , 0x00, 0x37, 0x03, 0x08, 0x41, 0x80, 0x80, 0x87, 0x01, 0x20, 0x10, 0x37, 0x03, 0x10, 0x42, 0x00
    , 0x0b ] (List.append [ 0xc4, 0x01, 0x01, 0x02, 0x7f, 0x20, 0x00, 0x41, 0x00, 0x47, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b
    , 0x20, 0x01, 0x41, 0x07, 0x71, 0x41, 0x00, 0x47, 0x04, 0x40, 0x41, 0x7e, 0x0f, 0x0b, 0x20, 0x01
    , 0x41, 0x03, 0x76, 0x22, 0x03, 0x41, 0x03, 0x49, 0x04, 0x40, 0x41, 0x7e, 0x0f, 0x0b, 0x20, 0x03
    , 0x41, 0x03, 0x4b, 0x04, 0x40, 0x41, 0x7e, 0x0f, 0x0b ] (List.append [ 0x41, 0x00, 0x21, 0x02, 0x03, 0x40, 0x20, 0x02, 0x41, 0x80, 0xc0, 0x00, 0x49, 0x04, 0x40, 0x20
    , 0x02, 0x42, 0x00, 0x37, 0x03, 0x80, 0xc0, 0x84, 0x01, 0x20, 0x02, 0x42, 0x00, 0x37, 0x03, 0x80
    , 0x80, 0x85, 0x01, 0x20, 0x02, 0x42, 0x00, 0x37, 0x03, 0x80, 0x80, 0x86, 0x01, 0x20, 0x02, 0x41
    , 0x08, 0x6a, 0x21, 0x02, 0x0c, 0x01, 0x0b, 0x0b ] (List.append [ 0x41, 0x00, 0x21, 0x02, 0x03, 0x40, 0x20, 0x02, 0x20, 0x01, 0x49, 0x04, 0x40, 0x20, 0x02, 0x20
    , 0x02, 0x29, 0x03, 0x80, 0x40, 0x37, 0x03, 0x80, 0xc0, 0x84, 0x01, 0x20, 0x02, 0x41, 0x08, 0x6a
    , 0x21, 0x02, 0x0c, 0x01, 0x0b, 0x0b ] ([ 0x20, 0x03, 0xad, 0x42, 0x00, 0x42, 0x00, 0x42, 0x00, 0x42, 0x00, 0x10, 0x00, 0x1a, 0x41, 0x00
    , 0x29, 0x03, 0x80, 0x80, 0x87, 0x01, 0x50, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x41, 0x00, 0x41
    , 0x00, 0x29, 0x03, 0x88, 0x80, 0x87, 0x01, 0x37, 0x03, 0x80, 0x80, 0x41, 0x41, 0x08, 0x0b ])))))))) :=
  rfl

theorem candidate_cost_exact :
  candidateCostBound = { alu := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 13459 }, mem := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 3090 }, branch := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 2065 }, mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } } :=
  rfl

section IRWasmProof

private def expSha256 : List UInt8 :=
  [ 0x42, 0xa7, 0x07, 0x49, 0xbf, 0xad, 0xb3, 0x9b, 0x0e, 0x7f, 0x9b, 0xcc, 0x54, 0x0b, 0x40, 0x5b
      , 0x96, 0x83, 0xe7, 0xc9, 0x4f, 0xea, 0xda, 0x7e, 0x54, 0x44, 0x2c, 0x8f, 0xfe, 0x25, 0x5a, 0xbc ]

private noncomputable def wasmMod : WasmModule := compileIRToWasmCanonPureSeq FamilyIRSpecLib.finiteDistFairBitsIR 3 3
private noncomputable def wasmModBytes : List UInt8 := encodeModule wasmMod

private def bHdr : List UInt8 := [ 0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00, 0x01, 0x10, 0x02, 0x60, 0x05, 0x7e, 0x7e, 0x7e
  , 0x7e, 0x7e, 0x01, 0x7e, 0x60, 0x02, 0x7f, 0x7f, 0x01, 0x7f, 0x03, 0x03, 0x02, 0x00, 0x01, 0x05
  , 0x04, 0x01, 0x01, 0x24, 0x24, 0x07, 0x19, 0x02, 0x06, 0x6d, 0x65, 0x6d, 0x6f, 0x72, 0x79, 0x02
  , 0x00, 0x0c, 0x68, 0x61, 0x6e, 0x64, 0x6c, 0x65, 0x5f, 0x66, 0x72, 0x61, 0x6d, 0x65, 0x00, 0x01
  , 0x0a, 0x96, 0x03, 0x02 ]
private def bF0_pre : List UInt8 := [ 0xcd, 0x01, 0x02, 0x0c, 0x7e, 0x01, 0x7f ]
private def bF0_epi : List UInt8 := [ 0x41, 0x80, 0x80, 0x87, 0x01, 0x42, 0x00, 0x37, 0x03, 0x00, 0x41, 0x80, 0x80, 0x87, 0x01, 0x42
  , 0x00, 0x37, 0x03, 0x08, 0x41, 0x80, 0x80, 0x87, 0x01, 0x20, 0x10, 0x37, 0x03, 0x10, 0x42, 0x00
  , 0x0b ]
private def sF0_0 : IRStmt := (.seq (.assignConst 5 (0#64)) (.seq (.assignConst 6 (1#64)) (.seq (.assignConst 7 (2#64)) (.seq (.loadWord 8 .inBuf 5) (.seq (.assignBinOp 8 .bitAnd 8 6) (.seq (.loadWord 9 .inBuf 6) (.seq (.assignBinOp 9 .bitAnd 9 6) (.seq (.assignBinOp 9 .shl 9 6) (.seq (.loadWord 10 .inBuf 7) (.seq (.assignBinOp 10 .bitAnd 10 6) (.assignBinOp 10 .shl 10 7)))))))))))
private def bF0_0 : List UInt8 := [ 0x42, 0x00, 0x21, 0x05, 0x42, 0x01, 0x21, 0x06, 0x42, 0x02, 0x21, 0x07, 0x20, 0x05, 0xa7, 0x41
  , 0x03, 0x74, 0x29, 0x03, 0x80, 0xc0, 0x84, 0x01, 0x21, 0x08, 0x20, 0x08, 0x20, 0x06, 0x83, 0x21
  , 0x08, 0x20, 0x06, 0xa7, 0x41, 0x03, 0x74, 0x29, 0x03, 0x80, 0xc0, 0x84, 0x01, 0x21, 0x09, 0x20
  , 0x09, 0x20, 0x06, 0x83, 0x21, 0x09, 0x20, 0x09, 0x20, 0x06, 0x86, 0x21, 0x09, 0x20, 0x07, 0xa7
  , 0x41, 0x03, 0x74, 0x29, 0x03, 0x80, 0xc0, 0x84, 0x01, 0x21, 0x0a, 0x20, 0x0a, 0x20, 0x06, 0x83
  , 0x21, 0x0a, 0x20, 0x0a, 0x20, 0x07, 0x86, 0x21, 0x0a ]
private def sF0_1 : IRStmt := (.seq (.assignBinOp 11 .bitOr 8 9) (.seq (.assignBinOp 11 .bitOr 11 10) (.seq (.assignConst 12 (4#64)) (.seq (.assignBinOp 13 .uge 11 12) (.seq (.assignConst 14 (7#64)) (.seq (.assignBinOp 15 .eq 11 14) (.seq (.assignBinOp 13 .add 13 15) (.returnOk 13))))))))
private def bF0_1 : List UInt8 := [ 0x20, 0x08, 0x20, 0x09, 0x84, 0x21, 0x0b, 0x20, 0x0b, 0x20, 0x0a, 0x84, 0x21, 0x0b, 0x42, 0x04
  , 0x21, 0x0c, 0x20, 0x0b, 0x20, 0x0c, 0x5a, 0xad, 0x21, 0x0d, 0x42, 0x07, 0x21, 0x0e, 0x20, 0x0b
  , 0x20, 0x0e, 0x51, 0xad, 0x21, 0x0f, 0x20, 0x0d, 0x20, 0x0f, 0x7c, 0x21, 0x0d, 0x41, 0x80, 0x80
  , 0x87, 0x01, 0x42, 0x01, 0x37, 0x03, 0x00, 0x41, 0x80, 0x80, 0x87, 0x01, 0x20, 0x0d, 0x37, 0x03
  , 0x08, 0x41, 0x80, 0x80, 0x87, 0x01, 0x20, 0x10, 0x37, 0x03, 0x10, 0x20, 0x0d, 0x0f ]
private def bF1_0 : List UInt8 := [ 0xc4, 0x01, 0x01, 0x02, 0x7f, 0x20, 0x00, 0x41, 0x00, 0x47, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b
  , 0x20, 0x01, 0x41, 0x07, 0x71, 0x41, 0x00, 0x47, 0x04, 0x40, 0x41, 0x7e, 0x0f, 0x0b, 0x20, 0x01
  , 0x41, 0x03, 0x76, 0x22, 0x03, 0x41, 0x03, 0x49, 0x04, 0x40, 0x41, 0x7e, 0x0f, 0x0b, 0x20, 0x03
  , 0x41, 0x03, 0x4b, 0x04, 0x40, 0x41, 0x7e, 0x0f, 0x0b ]
private def bF1_1 : List UInt8 := [ 0x41, 0x00, 0x21, 0x02, 0x03, 0x40, 0x20, 0x02, 0x41, 0x80, 0xc0, 0x00, 0x49, 0x04, 0x40, 0x20
  , 0x02, 0x42, 0x00, 0x37, 0x03, 0x80, 0xc0, 0x84, 0x01, 0x20, 0x02, 0x42, 0x00, 0x37, 0x03, 0x80
  , 0x80, 0x85, 0x01, 0x20, 0x02, 0x42, 0x00, 0x37, 0x03, 0x80, 0x80, 0x86, 0x01, 0x20, 0x02, 0x41
  , 0x08, 0x6a, 0x21, 0x02, 0x0c, 0x01, 0x0b, 0x0b ]
private def bF1_2 : List UInt8 := [ 0x41, 0x00, 0x21, 0x02, 0x03, 0x40, 0x20, 0x02, 0x20, 0x01, 0x49, 0x04, 0x40, 0x20, 0x02, 0x20
  , 0x02, 0x29, 0x03, 0x80, 0x40, 0x37, 0x03, 0x80, 0xc0, 0x84, 0x01, 0x20, 0x02, 0x41, 0x08, 0x6a
  , 0x21, 0x02, 0x0c, 0x01, 0x0b, 0x0b ]
private def bF1_3 : List UInt8 := [ 0x20, 0x03, 0xad, 0x42, 0x00, 0x42, 0x00, 0x42, 0x00, 0x42, 0x00, 0x10, 0x00, 0x1a, 0x41, 0x00
  , 0x29, 0x03, 0x80, 0x80, 0x87, 0x01, 0x50, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x41, 0x00, 0x41
  , 0x00, 0x29, 0x03, 0x88, 0x80, 0x87, 0x01, 0x37, 0x03, 0x80, 0x80, 0x41, 0x41, 0x08, 0x0b ]

private noncomputable def appendSeq : IRStmt → IRStmt → IRStmt
  | .seq a b, c => .seq a (appendSeq b c)
  | a, c => .seq a c

private noncomputable def normSeq : IRStmt → IRStmt
  | .seq a b => appendSeq (normSeq a) (normSeq b)
  | .ifThenElse c t e => .ifThenElse c (normSeq t) (normSeq e)
  | .whileLoop b c body => .whileLoop b c (normSeq body)
  | s => s

private theorem compileStmt_appendSeq (m : IRMode) (a b : IRStmt) :
    compileStmt m (appendSeq a b) = compileStmt m a ++ compileStmt m b := by
  induction a with
  | seq x y _ ihy => simp only [appendSeq, compileStmt, ihy, List.append_assoc]
  | _ => rfl

private theorem compileStmt_normSeq (m : IRMode) (s : IRStmt) :
    compileStmt m (normSeq s) = compileStmt m s := by
  induction s with
  | seq a b iha ihb => simp only [normSeq, compileStmt_appendSeq, compileStmt, iha, ihb]
  | ifThenElse c t e iht ihe => simp only [normSeq, compileStmt, iht, ihe]
  | whileLoop b c body ih => simp only [normSeq, compileStmt, ih]
  | _ => rfl

private theorem compileStmt_seq_assoc (m : IRMode) (a b c : IRStmt) :
    compileStmt m (.seq (.seq a b) c) = compileStmt m (.seq a (.seq b c)) := by
  simp only [compileStmt, List.append_assoc]

private theorem enc_seq (m : IRMode) (a b : IRStmt) :
    encodeInstrs (compileStmt m (.seq a b)) =
      encodeInstrs (compileStmt m a) ++ encodeInstrs (compileStmt m b) := by
  simp only [compileStmt, encodeInstrs_append_eq]

private theorem h_f0_0 : encodeInstrs (compileStmt .pure sF0_0) = bF0_0 := by simp only [sF0_0, compileStmt, compileBinOp, encodeInstrs_append_eq]; rfl
private theorem h_f0_1 : encodeInstrs (compileStmt .pure sF0_1) = bF0_1 := by simp only [sF0_1, compileStmt, compileBinOp, encodeInstrs_append_eq]; rfl

private def f0TreeStmt : IRStmt :=
  (.seq sF0_0 sF0_1)

private theorem h_norm_body_eq : normSeq (FamilyIRSpecLib.finiteDistFairBitsIR).body = normSeq f0TreeStmt := rfl

private theorem h_compile_body_eq :
    compileStmt .pure (FamilyIRSpecLib.finiteDistFairBitsIR).body = compileStmt .pure f0TreeStmt := by
  rw [← compileStmt_normSeq .pure (FamilyIRSpecLib.finiteDistFairBitsIR).body, h_norm_body_eq, compileStmt_normSeq]

private theorem h_f0_body_enc :
    encodeInstrs (compileStmt .pure (FamilyIRSpecLib.finiteDistFairBitsIR).body) = bF0_0 ++ bF0_1 := by
  rw [h_compile_body_eq]
  unfold f0TreeStmt
  simp only [enc_seq, h_f0_0, h_f0_1, List.append_assoc]

private theorem h_f0_epi_enc : encodeInstrs compileEpilogue ++ [0x0b] = bF0_epi := rfl

private theorem h_f0_pay :
    encodeFuncBodyPayload (compileFuncBody FamilyIRSpecLib.finiteDistFairBitsIR) =
      encodeVec encodeLocalDecl (compileFuncBody FamilyIRSpecLib.finiteDistFairBitsIR).locals ++ bF0_0 ++ bF0_1 ++ bF0_epi := by
  unfold encodeFuncBodyPayload compileFuncBody compileProgBody
  rw [show (FamilyIRSpecLib.finiteDistFairBitsIR).mode = .pure from rfl]
  simp only [encodeInstrs_append_eq, h_f0_body_enc, List.append_assoc, ← h_f0_epi_enc]

private theorem h_f0_pay_len :
    (encodeFuncBodyPayload (compileFuncBody FamilyIRSpecLib.finiteDistFairBitsIR)).length = 205 := by
  rw [h_f0_pay]; simp only [List.length_append]; rfl

private theorem h_f0_bytes :
    encodeFuncBody (compileFuncBody FamilyIRSpecLib.finiteDistFairBitsIR) = bF0_pre ++ bF0_0 ++ bF0_1 ++ bF0_epi := by
  have hpre : encodeU32Leb 205 ++ encodeVec encodeLocalDecl (compileFuncBody FamilyIRSpecLib.finiteDistFairBitsIR).locals = bF0_pre := rfl
  unfold encodeFuncBody; dsimp only; rw [h_f0_pay_len, h_f0_pay]
  simp only [← List.append_assoc, hpre]

private theorem h_f1_bytes :
    encodeFuncBody (compilePureSeqHandleFrame 3 3) = bF1_0 ++ bF1_1 ++ bF1_2 ++ bF1_3 := by
  let p1 : List Instr :=
    [ .local_get 0, .i32_const 0#32, .i32_ne, .if_ .empty [.i32_const 0xFFFFFFFF#32, .return_] none
    , .local_get 1, .i32_const 7#32, .i32_and, .i32_const 0#32, .i32_ne
    , .if_ .empty [.i32_const 0xFFFFFFFE#32, .return_] none
    , .local_get 1, .i32_const 3#32, .i32_shr_u, .local_tee 3
    , .i32_const (BitVec.ofNat 32 3), .i32_lt_u, .if_ .empty [.i32_const 0xFFFFFFFE#32, .return_] none
    , .local_get 3, .i32_const (BitVec.ofNat 32 3), .i32_gt_u, .if_ .empty [.i32_const 0xFFFFFFFE#32, .return_] none ]
  let p4 : List Instr :=
    [ .local_get 3, .i64_extend_i32_u
    , .i64_const 0#64, .i64_const 0#64, .i64_const 0#64, .i64_const 0#64
    , .call 0, .drop
    , .i32_const 0#32, .i64_load (i64MemArg WASM_RET_BASE), .i64_eqz
    , .if_ .empty [.i32_const 0xFFFFFFFF#32, .return_] none
    , .i32_const 0#32, .i32_const 0#32, .i64_load (i64MemArg (WASM_RET_BASE + 8))
    , .i64_store (i64MemArg CANON_OUTPUT_BASE), .i32_const 8#32 ]
  have hb0 : encodeU32Leb 196 ++ encodeVec encodeLocalDecl (compilePureSeqHandleFrame 3 3).locals ++ encodeInstrs p1 = bF1_0 := rfl
  have hb1 : encodeInstrs zeroIrScratchLoop = bF1_1 := rfl
  have hb2 : encodeInstrs (copyWordsLoop CANON_INPUT_BASE WASM_IN_BASE 1) = bF1_2 := rfl
  have hb3 : encodeInstrs p4 ++ [0x0b] = bF1_3 := rfl
  have hbody : (compilePureSeqHandleFrame 3 3).body =
      p1 ++ zeroIrScratchLoop ++ copyWordsLoop CANON_INPUT_BASE WASM_IN_BASE 1 ++ p4 := by
    simp [compilePureSeqHandleFrame, p1, p4, List.append_assoc]
  have hpay : encodeFuncBodyPayload (compilePureSeqHandleFrame 3 3) =
      encodeVec encodeLocalDecl (compilePureSeqHandleFrame 3 3).locals ++
        encodeInstrs p1 ++ bF1_1 ++ bF1_2 ++ bF1_3 := by
    unfold encodeFuncBodyPayload; rw [hbody]
    simp only [encodeInstrs_append_eq, List.append_assoc, hb1, hb2, hb3]
  have hlen : (encodeFuncBodyPayload (compilePureSeqHandleFrame 3 3)).length = 196 := by
    rw [hpay]; simp only [List.length_append]; rfl
  unfold encodeFuncBody; dsimp only; rw [hlen, hpay]
  simp only [← List.append_assoc, hb0]

private theorem candidateBytes_eq_compiled :
    candidateBytes = wasmModBytes := by
  unfold wasmModBytes encodeModule encodeCodeSec
  rw [encodeExportSec_canon wasmMod rfl]
  simp only [wasmMod, compileIRToWasmCanonPureSeq, List.isEmpty_cons,
    Bool.false_eq_true, ↓reduceIte, encodeSection, encodeVec, List.length_cons, List.length_nil,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, h_f0_bytes, h_f1_bytes]
  have hLenCode : (encodeU32Leb (0 + 1 + 1) ++ ((bF0_pre ++ bF0_0 ++ bF0_1 ++ bF0_epi) ++ (bF1_0 ++ bF1_1 ++ bF1_2 ++ bF1_3))).length = 406 := by
    simp only [List.length_append]; rfl
  rw [hLenCode]
  have hHdrEq :
      WASM_MAGIC ++ WASM_VERSION ++
        encodeTypeSec { types := [wrelaEntryType, WrelaIRToWasm.handleFrameType], funcs := [0, 1],
                        memory := some { minPages := WASM_PAGES, maxPages := WASM_PAGES },
                        exports := [{ name := "memory", desc := .mem 0 }, { name := "handle_frame", desc := .func 1 }],
                        codes := [compileFuncBody FamilyIRSpecLib.finiteDistFairBitsIR, compilePureSeqHandleFrame 3 3] } ++
        encodeFuncSec { types := [wrelaEntryType, WrelaIRToWasm.handleFrameType], funcs := [0, 1],
                        memory := some { minPages := WASM_PAGES, maxPages := WASM_PAGES },
                        exports := [{ name := "memory", desc := .mem 0 }, { name := "handle_frame", desc := .func 1 }],
                        codes := [compileFuncBody FamilyIRSpecLib.finiteDistFairBitsIR, compilePureSeqHandleFrame 3 3] } ++
        encodeMemSec { types := [wrelaEntryType, WrelaIRToWasm.handleFrameType], funcs := [0, 1],
                       memory := some { minPages := WASM_PAGES, maxPages := WASM_PAGES },
                       exports := [{ name := "memory", desc := .mem 0 }, { name := "handle_frame", desc := .func 1 }],
                       codes := [compileFuncBody FamilyIRSpecLib.finiteDistFairBitsIR, compilePureSeqHandleFrame 3 3] } ++
        [0x07, 0x19, 0x02, 0x06, 0x6d, 0x65, 0x6d, 0x6f, 0x72, 0x79, 0x02, 0x00,
         0x0c, 0x68, 0x61, 0x6e, 0x64, 0x6c, 0x65, 0x5f, 0x66, 0x72, 0x61, 0x6d, 0x65, 0x00, 0x01] ++
        ([0x0a] ++ encodeU32Leb 406 ++ encodeU32Leb (0 + 1 + 1)) = bHdr := rfl
  change List.append bHdr (List.append bF0_pre (List.append bF0_0 (List.append bF0_1 (List.append bF0_epi (List.append bF1_0 (List.append bF1_1 (List.append bF1_2 (bF1_3)))))))) = _
  simp only [List.append_eq, ← List.append_assoc] at hHdrEq ⊢
  rw [hHdrEq]

private theorem h_fuel_eq : candidateContract.fuelLimit = canonPureSeqFuel FamilyIRSpecLib.finiteDistFairBitsIR 3 := rfl

private theorem h_cost_eq : candidateContract.costBound = canonPureSeqCostVec FamilyIRSpecLib.finiteDistFairBitsIR 3 := rfl

private theorem validate_ok :
    validatePrivateApp candidateContract candidateBytes (some expSha256) =
      .ok ⟨wasmMod⟩ := by
  rw [candidateBytes_eq_compiled]
  exact compileIRToWasmCanonPureSeq_validatePrivateApp FamilyIRSpecLib.finiteDistFairBitsIR finiteDistFairBitsIR_wf 3 3 (by rw [h_f0_pay_len]; decide) candidateContract expSha256 rfl rfl rfl rfl rfl

theorem candidate_total_correct_aux :
    TotalCorrectWasmCanon canonicalBehavior canonicalDeploy candidateContract
      candidateBytes candidateCostBound 3 3 (some expSha256) := by
  refine ⟨expSha256, rfl, by decide, rfl, ⟨wasmMod⟩, validate_ok,
          rfl, rfl, ⟨by decide, by decide, by decide, by decide⟩, by decide, ?_, ?_⟩
  · intro kv hkv; cases hkv
  · change isWasmScalarType .u64 = true ∧ isWasmScalarType .u64 = true ∧
      3 ≤ 3 ∧ 3 * 8 ≤ standardPrivateLayout.inputRegion.len ∧
      8 ≤ standardPrivateLayout.outputRegion.len ∧ _ ∧ _
    refine ⟨rfl, rfl, by decide, by decide, by decide, ?_, ?_⟩
    · intro xs entropyBytes initMem hMin hMax hPg hSz hEnt _ hDom
      have hLen3 : xs.length = 3 := by omega
      rcases xs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨_, _⟩⟩⟩⟩ <;> try (simp at hLen3)
      · have hDomProp : evalProp [] [("bits", .seq ([b0, b1, b2].map wordToCanonVal))] []
            (match finiteDistCanonBehavior with | .pure p => p.dom | _ => .boolLit false) := by
          rcases hDom with ⟨_, pEnv, hp, hEv⟩
          have hpEq : pEnv = [("bits", .seq ([b0, b1, b2].map wordToCanonVal))] := by
            simp [bindParams] at hp; exact hp.2.symm
          subst hpEq; exact hEv
        obtain ⟨hb0, hb1, hb2⟩ := extract_finite_dist_dom b0 b1 b2 hDomProp
        obtain ⟨hBitsEq, hEvalNat⟩ := bits3_eq_bitsOfBV3 b0 b1 b2 hb0 hb1 hb2
        let bv : BitVec 3 := BitVec.ofNat 3 (b0.toNat + 2 * b1.toNat + 4 * b2.toNat)
        have heval : evalIRProg finiteDistFairBitsIR (IRInput.ofPureArray [b0, b1, b2]) =
            some { status := 1#64, reply := BitVec.ofNat 64 (finiteDistEval bv).val, outWords := [], effects := [] } := by
          rw [hBitsEq]; exact finiteDistFairBitsIR_correct bv
        obtain ⟨finalMem, cost, hexec, _, hFSz, hCostLe, hOutRead, hSec⟩ :=
          compileIRToWasmCanonPureSeq_simulates finiteDistFairBitsIR finiteDistFairBitsIR_wf 3 3
            (by decide) [b0, b1, b2] hMin hMax entropyBytes hEnt initMem hPg hSz heval rfl
        have hCostWithin : wasmCostWithinBound cost candidateCostBound [b0, b1, b2].length :=
          wasmCostWithinBound_of_le (h_cost_eq ▸ hCostLe) (by
            unfold wasmCostWithinBound wasmCostToCoreCostVec
            simp [candidateContract, candidateCostBound, CostBound.eval, AxisBound.eval, ceilDiv,
                  WrelaCore.Isa.Rv64.CostVec.le])
        have hRepNat : (BitVec.ofNat 64 (finiteDistEval bv).val).toNat =
            (let idx := b0.toNat + 2 * b1.toNat + 4 * b2.toNat
             if idx < 4 then 0 else if idx = 7 then 2 else 1) := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := (finiteDistEval bv).isLt; omega), hEvalNat]
        refine ⟨8#32, finalMem, cost, .ok (wordToCanonVal (BitVec.ofNat 64 (finiteDistEval bv).val)), ?_,
                hFSz, h_cost_eq ▸ hCostLe, hCostWithin, by decide, by decide, ?_, ?_, hSec⟩
        · rw [h_fuel_eq]; simpa [candidateContract, wasmMod] using hexec
        · change decodeWasmScalarOutcome 8#32 (readBytes finalMem standardPrivateLayout.outputRegion.base 8) = _
          rw [hOutRead]; exact decodeWasmScalarOutcome_ok_8 _
        · refine ⟨rfl, rfl, rfl, [("bits", .seq ([b0, b1, b2].map wordToCanonVal))], rfl, rfl, ?_⟩
          change evalProp [] (envBind [("bits", .seq ([b0, b1, b2].map wordToCanonVal))] "result" (.u64 (BitVec.ofNat 64 (finiteDistEval bv).val).toNat)) [] _
          rw [hRepNat]
          exact eval_finite_dist_canon_ensure b0 b1 b2 hb0 hb1 hb2
    · intro xs entropyBytes mem1 mem2 hMin hMax hPg1 hSz1 hPg2 hSz2 _ hEnt _ hDom inputBytes m1 m2 ret1 f1 c1 ret2 f2 c2 h1 h2
      have hLen3 : xs.length = 3 := by omega
      rcases xs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨_, _⟩⟩⟩⟩ <;> try (simp at hLen3)
      · have hDomProp : evalProp [] [("bits", .seq ([b0, b1, b2].map wordToCanonVal))] []
            (match finiteDistCanonBehavior with | .pure p => p.dom | _ => .boolLit false) := by
          rcases hDom with ⟨_, pEnv, hp, hEv⟩
          have hpEq : pEnv = [("bits", .seq ([b0, b1, b2].map wordToCanonVal))] := by
            simp [bindParams] at hp; exact hp.2.symm
          subst hpEq; exact hEv
        obtain ⟨hb0, hb1, hb2⟩ := extract_finite_dist_dom b0 b1 b2 hDomProp
        obtain ⟨hBitsEq, _⟩ := bits3_eq_bitsOfBV3 b0 b1 b2 hb0 hb1 hb2
        let bv : BitVec 3 := BitVec.ofNat 3 (b0.toNat + 2 * b1.toNat + 4 * b2.toNat)
        have heval : evalIRProg finiteDistFairBitsIR (IRInput.ofPureArray [b0, b1, b2]) =
            some { status := 1#64, reply := BitVec.ofNat 64 (finiteDistEval bv).val, outWords := [], effects := [] } := by
          rw [hBitsEq]; exact finiteDistFairBitsIR_correct bv
        dsimp only [inputBytes, m1, m2] at h1 h2
        rw [h_fuel_eq] at h1 h2
        exact compileIRToWasmCanonPureSeq_secret_ni finiteDistFairBitsIR finiteDistFairBitsIR_wf 3 3
          (by decide) [b0, b1, b2] hMin hMax entropyBytes hEnt mem1 mem2 hPg1 hSz1 hPg2 hSz2
          heval rfl ret1 f1 c1 ret2 f2 c2
          (by simpa [candidateContract, wasmMod] using h1)
          (by simpa [candidateContract, wasmMod] using h2)

theorem candidate_budget_ok_aux :
    WithinBudgetWasmCanon canonicalBehavior canonicalDeploy candidateContract
      candidateCostBound 3 3 := by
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

end IRWasmProof

theorem candidate_total_correct :
  WrelaTargets.Isa.WasmTarget.TotalCorrectWasmCanon canonicalBehavior canonicalDeploy candidateContract candidateBytes candidateCostBound 3 3 (some [ 0x42, 0xa7, 0x07, 0x49, 0xbf, 0xad, 0xb3, 0x9b, 0x0e, 0x7f, 0x9b, 0xcc, 0x54, 0x0b, 0x40, 0x5b
    , 0x96, 0x83, 0xe7, 0xc9, 0x4f, 0xea, 0xda, 0x7e, 0x54, 0x44, 0x2c, 0x8f, 0xfe, 0x25, 0x5a, 0xbc ]) :=
  candidate_total_correct_aux

theorem candidate_budget_ok :
  WrelaTargets.Isa.WasmTarget.WithinBudgetWasmCanon canonicalBehavior canonicalDeploy candidateContract candidateCostBound 3 3 :=
  candidate_budget_ok_aux

theorem spec_non_vacuous :
  WrelaCore.Core.Canonical.NonVacuous canonicalBehavior :=
  finiteDistCanon_nonVacuous
