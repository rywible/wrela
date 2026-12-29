import WrelaCore.Core.Canonical
import WrelaTargets.Isa.WasmSimdTarget

def canonicalBehavior : WrelaCore.Core.Canonical.CanonBehavior :=
  WrelaCore.Core.Canonical.CanonBehavior.pure
  { name := "dot_product_u16"
    params :=
      [ { name := "a", ty := WrelaCore.Core.Canonical.CanonType.seq (WrelaCore.Core.Canonical.CanonType.bitVec 16) 0 64 }
      , { name := "b", ty := WrelaCore.Core.Canonical.CanonType.seq (WrelaCore.Core.Canonical.CanonType.bitVec 16) 0 64 } ]
    retTy := WrelaCore.Core.Canonical.CanonType.u64
    dom :=
      WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and
        (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq
          (WrelaCore.Core.Canonical.CanonExpr.call "len" [WrelaCore.Core.Canonical.CanonExpr.var "a"])
          (WrelaCore.Core.Canonical.CanonExpr.call "len" [WrelaCore.Core.Canonical.CanonExpr.var "b"]))
        (WrelaCore.Core.Canonical.CanonExpr.quant WrelaCore.Core.Canonical.CanonQuantKind.forallQ "i"
          (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)
          (WrelaCore.Core.Canonical.CanonExpr.call "len" [WrelaCore.Core.Canonical.CanonExpr.var "a"])
          (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and
            (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.lt
              (WrelaCore.Core.Canonical.CanonExpr.index (WrelaCore.Core.Canonical.CanonExpr.var "a") (WrelaCore.Core.Canonical.CanonExpr.var "i"))
              (WrelaCore.Core.Canonical.CanonExpr.u64Lit 65536))
            (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.lt
              (WrelaCore.Core.Canonical.CanonExpr.index (WrelaCore.Core.Canonical.CanonExpr.var "b") (WrelaCore.Core.Canonical.CanonExpr.var "i"))
              (WrelaCore.Core.Canonical.CanonExpr.u64Lit 65536))))
    accept := WrelaCore.Core.Canonical.CanonExpr.boolLit true
    ensure :=
      WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq
        (WrelaCore.Core.Canonical.CanonExpr.var "result")
        (WrelaCore.Core.Canonical.CanonExpr.quant WrelaCore.Core.Canonical.CanonQuantKind.sumQ "i"
          (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)
          (WrelaCore.Core.Canonical.CanonExpr.call "len" [WrelaCore.Core.Canonical.CanonExpr.var "a"])
          (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.mul
            (WrelaCore.Core.Canonical.CanonExpr.index (WrelaCore.Core.Canonical.CanonExpr.var "a") (WrelaCore.Core.Canonical.CanonExpr.var "i"))
            (WrelaCore.Core.Canonical.CanonExpr.index (WrelaCore.Core.Canonical.CanonExpr.var "b") (WrelaCore.Core.Canonical.CanonExpr.var "i"))))
    tie := WrelaCore.Core.Canonical.CanonTiePolicy.unique }

def canonicalDeploy : WrelaCore.Core.Canonical.CanonDeploy :=
  { checkerVersion := 1, target := "wasm_simd128", stepBudget := { linNum := 21, linDen := 1, logMul := 0, quadMul := 0, constVal := 96 }, maxEffects := 0, maxMemBytes := 2359296, memoryMode := WrelaCore.Core.Canonical.CanonMemoryMode.privateMem, extraConstraints := [] }

def candidateContract : WrelaTargets.Isa.WasmSimdTarget.WasmSimdAppContract :=
  { profile        := .wasm_simd128_private
    layout         := WrelaTargets.Isa.WasmTarget.standardPrivateLayout
    entryName      := "handle_frame"
    entrySig       := .i32PairToI32
    expectedDigest := some [0xf2, 0x30, 0x8d, 0x75, 0xfd, 0x05, 0x2a, 0x25, 0xbc, 0x05, 0xc9, 0xca, 0x67, 0x0b, 0xc1, 0x90, 0xab, 0xaf, 0x02, 0x5e, 0x97, 0x68, 0x09, 0x8e, 0x0c, 0x4e, 0xae, 0xe3, 0x7d, 0xd4, 0x2d, 0x94]
    fuelLimit      := 2000
    costBound      := { alu := 922, mem := 130, branch := 71, mulDiv := 33, call := 0, simd := 194 } }

def candidateBytes : List UInt8 := sorry

def candidateCostBound : WrelaCore.Constitution.CostBound := sorry

theorem candidate_bytes_exact :
  candidateBytes =
    [ 0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00, 0x01, 0x07, 0x01, 0x60, 0x02, 0x7f, 0x7f, 0x01
    , 0x7f, 0x03, 0x02, 0x01, 0x00, 0x05, 0x04, 0x01, 0x01, 0x24, 0x24, 0x07, 0x19, 0x02, 0x06, 0x6d
    , 0x65, 0x6d, 0x6f, 0x72, 0x79, 0x02, 0x00, 0x0c, 0x68, 0x61, 0x6e, 0x64, 0x6c, 0x65, 0x5f, 0x66
    , 0x72, 0x61, 0x6d, 0x65, 0x00, 0x00, 0x0a, 0xd3, 0x01, 0x01, 0xd0, 0x01, 0x03, 0x03, 0x7f, 0x01
    , 0x7e, 0x01, 0x7b, 0x20, 0x00, 0x41, 0x00, 0x47, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x20, 0x01
    , 0x41, 0x08, 0x49, 0x04, 0x40, 0x41, 0x7e, 0x0f, 0x0b, 0x41, 0x80, 0xc0, 0x00, 0x28, 0x02, 0x00
    , 0x21, 0x02, 0x41, 0x84, 0xc0, 0x00, 0x21, 0x00, 0x41, 0x88, 0xc0, 0x00, 0x20, 0x02, 0x41, 0x01
    , 0x74, 0x6a, 0x21, 0x01, 0x02, 0x40, 0x03, 0x40, 0x20, 0x02, 0x20, 0x03, 0x6b, 0x41, 0x02, 0x49
    , 0x0d, 0x01, 0x20, 0x03, 0x41, 0x01, 0x74, 0x21, 0x04, 0x20, 0x06, 0x20, 0x00, 0x20, 0x04, 0x6a
    , 0x33, 0x00, 0x00, 0xfd, 0x12, 0x20, 0x00, 0x20, 0x04, 0x6a, 0x33, 0x00, 0x02, 0xfd, 0x1e, 0x01
    , 0x20, 0x01, 0x20, 0x04, 0x6a, 0x33, 0x00, 0x00, 0xfd, 0x12, 0x20, 0x01, 0x20, 0x04, 0x6a, 0x33
    , 0x00, 0x02, 0xfd, 0x1e, 0x01, 0xfd, 0xd5, 0x01, 0xfd, 0xce, 0x01, 0x21, 0x06, 0x20, 0x03, 0x41
    , 0x02, 0x6a, 0x21, 0x03, 0x0c, 0x00, 0x0b, 0x0b, 0x20, 0x03, 0x04, 0x40, 0x20, 0x06, 0xfd, 0x1d
    , 0x00, 0x20, 0x06, 0xfd, 0x1d, 0x01, 0x7c, 0x21, 0x05, 0x0b, 0x20, 0x03, 0x20, 0x02, 0x49, 0x04
    , 0x40, 0x20, 0x03, 0x41, 0x01, 0x74, 0x21, 0x04, 0x20, 0x05, 0x20, 0x00, 0x20, 0x04, 0x6a, 0x33
    , 0x00, 0x00, 0x20, 0x01, 0x20, 0x04, 0x6a, 0x33, 0x00, 0x00, 0x7e, 0x7c, 0x21, 0x05, 0x0b, 0x41
    , 0x80, 0x80, 0xc1, 0x00, 0x20, 0x05, 0x37, 0x03, 0x00, 0x41, 0x08, 0x0b ] := sorry

theorem candidate_cost_exact :
  candidateCostBound = { alu := { linNum := 17, linDen := 1, logMul := 0, quadMul := 0, constVal := 34 }, mem := { linNum := 2, linDen := 1, logMul := 0, quadMul := 0, constVal := 2 }, branch := { linNum := 1, linDen := 1, logMul := 0, quadMul := 0, constVal := 7 }, mulDiv := { linNum := 1, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } } := sorry

theorem candidate_total_correct :
  WrelaTargets.Isa.WasmSimdTarget.TotalCorrectWasmSimdCanon canonicalBehavior canonicalDeploy candidateContract candidateBytes candidateCostBound 0 64 (some [0xf2, 0x30, 0x8d, 0x75, 0xfd, 0x05, 0x2a, 0x25, 0xbc, 0x05, 0xc9, 0xca, 0x67, 0x0b, 0xc1, 0x90, 0xab, 0xaf, 0x02, 0x5e, 0x97, 0x68, 0x09, 0x8e, 0x0c, 0x4e, 0xae, 0xe3, 0x7d, 0xd4, 0x2d, 0x94]) := sorry

theorem candidate_budget_ok :
  WrelaTargets.Isa.WasmSimdTarget.WithinBudgetWasmSimdCanon canonicalBehavior canonicalDeploy candidateContract candidateCostBound 0 64 := sorry

theorem spec_non_vacuous :
  WrelaCore.Core.Canonical.NonVacuous canonicalBehavior := sorry
