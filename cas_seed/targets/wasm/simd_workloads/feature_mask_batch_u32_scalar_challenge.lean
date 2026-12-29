import WrelaCore.Core.Canonical
import WrelaTargets.Isa.WasmTarget
import WrelaTargets.Isa.WasmSeqTarget

def canonicalBehavior : WrelaCore.Core.Canonical.CanonBehavior :=
  WrelaCore.Core.Canonical.CanonBehavior.pure
  { name := "feature_mask_batch_u32"
    params :=
      [ { name := "req", ty := WrelaCore.Core.Canonical.CanonType.seq (WrelaCore.Core.Canonical.CanonType.bitVec 32) 0 64 }
      , { name := "avail", ty := WrelaCore.Core.Canonical.CanonType.bitVec 32 } ]
    retTy := WrelaCore.Core.Canonical.CanonType.seq WrelaCore.Core.Canonical.CanonType.u8 0 64
    dom :=
      WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and
        (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.lt
          (WrelaCore.Core.Canonical.CanonExpr.var "avail")
          (WrelaCore.Core.Canonical.CanonExpr.u64Lit 4294967296))
        (WrelaCore.Core.Canonical.CanonExpr.quant WrelaCore.Core.Canonical.CanonQuantKind.forallQ "j"
          (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)
          (WrelaCore.Core.Canonical.CanonExpr.call "len" [WrelaCore.Core.Canonical.CanonExpr.var "req"])
          (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.lt
            (WrelaCore.Core.Canonical.CanonExpr.index (WrelaCore.Core.Canonical.CanonExpr.var "req") (WrelaCore.Core.Canonical.CanonExpr.var "j"))
            (WrelaCore.Core.Canonical.CanonExpr.u64Lit 4294967296)))
    accept := WrelaCore.Core.Canonical.CanonExpr.boolLit true
    ensure :=
      WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and
        (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq
          (WrelaCore.Core.Canonical.CanonExpr.call "len" [WrelaCore.Core.Canonical.CanonExpr.var "result"])
          (WrelaCore.Core.Canonical.CanonExpr.call "len" [WrelaCore.Core.Canonical.CanonExpr.var "req"]))
        (WrelaCore.Core.Canonical.CanonExpr.quant WrelaCore.Core.Canonical.CanonQuantKind.forallQ "j"
          (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)
          (WrelaCore.Core.Canonical.CanonExpr.call "len" [WrelaCore.Core.Canonical.CanonExpr.var "req"])
          (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq
            (WrelaCore.Core.Canonical.CanonExpr.index (WrelaCore.Core.Canonical.CanonExpr.var "result") (WrelaCore.Core.Canonical.CanonExpr.var "j"))
            (WrelaCore.Core.Canonical.CanonExpr.ifE
              (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq
                (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.bitAnd
                  (WrelaCore.Core.Canonical.CanonExpr.index (WrelaCore.Core.Canonical.CanonExpr.var "req") (WrelaCore.Core.Canonical.CanonExpr.var "j"))
                  (WrelaCore.Core.Canonical.CanonExpr.var "avail"))
                (WrelaCore.Core.Canonical.CanonExpr.index (WrelaCore.Core.Canonical.CanonExpr.var "req") (WrelaCore.Core.Canonical.CanonExpr.var "j")))
              (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)
              (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0))))
    tie := WrelaCore.Core.Canonical.CanonTiePolicy.unique }

def canonicalDeploy : WrelaCore.Core.Canonical.CanonDeploy :=
  { checkerVersion := 1, target := "wasm_int", stepBudget := { linNum := 32, linDen := 1, logMul := 0, quadMul := 0, constVal := 96 }, maxEffects := 0, maxMemBytes := 2359296, memoryMode := WrelaCore.Core.Canonical.CanonMemoryMode.privateMem, extraConstraints := [] }

def candidateContract : WrelaTargets.Isa.WasmTarget.WasmAppContract :=
  { profile        := .wasm_int_private
    layout         := WrelaTargets.Isa.WasmTarget.standardPrivateLayout
    entryName      := "handle_frame"
    entrySig       := .i32PairToI32
    expectedDigest := some [0xc3, 0x98, 0x6f, 0x67, 0xfd, 0x93, 0x0a, 0x2f, 0xa7, 0xbe, 0x10, 0x79, 0x75, 0xff, 0x90, 0x4f, 0xe0, 0x86, 0x3b, 0x91, 0xc3, 0x0a, 0x77, 0x13, 0x0d, 0xd9, 0x7a, 0xb8, 0x1b, 0xbc, 0x75, 0x3e]
    fuelLimit      := 2200
    costBound      := { alu := 1690, mem := 131, branch := 133, mulDiv := 0, call := 0 } }

def candidateBytes : List UInt8 := sorry

def candidateCostBound : WrelaCore.Constitution.CostBound := sorry

theorem candidate_bytes_exact :
  candidateBytes =
    [ 0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00, 0x01, 0x07, 0x01, 0x60, 0x02, 0x7f, 0x7f, 0x01
    , 0x7f, 0x03, 0x02, 0x01, 0x00, 0x05, 0x04, 0x01, 0x01, 0x24, 0x24, 0x07, 0x19, 0x02, 0x06, 0x6d
    , 0x65, 0x6d, 0x6f, 0x72, 0x79, 0x02, 0x00, 0x0c, 0x68, 0x61, 0x6e, 0x64, 0x6c, 0x65, 0x5f, 0x66
    , 0x72, 0x61, 0x6d, 0x65, 0x00, 0x00, 0x0a, 0x8d, 0x01, 0x01, 0x8a, 0x01, 0x01, 0x06, 0x7f, 0x20
    , 0x00, 0x41, 0x00, 0x47, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x20, 0x01, 0x41, 0x08, 0x49, 0x04
    , 0x40, 0x41, 0x7e, 0x0f, 0x0b, 0x41, 0x80, 0xc0, 0x00, 0x28, 0x02, 0x00, 0x21, 0x02, 0x41, 0x80
    , 0x80, 0xc1, 0x00, 0x20, 0x02, 0x36, 0x02, 0x00, 0x41, 0x84, 0xc0, 0x00, 0x20, 0x02, 0x41, 0x02
    , 0x74, 0x6a, 0x28, 0x02, 0x00, 0x21, 0x03, 0x41, 0x84, 0xc0, 0x00, 0x21, 0x00, 0x41, 0x84, 0x80
    , 0xc1, 0x00, 0x21, 0x01, 0x02, 0x40, 0x03, 0x40, 0x20, 0x04, 0x20, 0x02, 0x4f, 0x0d, 0x01, 0x20
    , 0x00, 0x20, 0x04, 0x41, 0x02, 0x74, 0x6a, 0x28, 0x00, 0x00, 0x22, 0x05, 0x20, 0x03, 0x71, 0x20
    , 0x05, 0x46, 0x21, 0x06, 0x20, 0x01, 0x20, 0x04, 0x6a, 0x20, 0x06, 0x3a, 0x00, 0x00, 0x20, 0x07
    , 0x20, 0x06, 0x6a, 0x21, 0x07, 0x20, 0x04, 0x41, 0x01, 0x6a, 0x21, 0x04, 0x0c, 0x00, 0x0b, 0x0b
    , 0x20, 0x02, 0x41, 0x04, 0x6a, 0x0b ] := sorry

theorem candidate_cost_exact :
  candidateCostBound = { alu := { linNum := 26, linDen := 1, logMul := 0, quadMul := 0, constVal := 26 }, mem := { linNum := 2, linDen := 1, logMul := 0, quadMul := 0, constVal := 3 }, branch := { linNum := 2, linDen := 1, logMul := 0, quadMul := 0, constVal := 5 }, mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } } := sorry

theorem candidate_total_correct :
  WrelaTargets.Isa.WasmSeqTarget.TotalCorrectWasmSeqCanon canonicalBehavior canonicalDeploy candidateContract candidateBytes candidateCostBound 0 64 (some [0xc3, 0x98, 0x6f, 0x67, 0xfd, 0x93, 0x0a, 0x2f, 0xa7, 0xbe, 0x10, 0x79, 0x75, 0xff, 0x90, 0x4f, 0xe0, 0x86, 0x3b, 0x91, 0xc3, 0x0a, 0x77, 0x13, 0x0d, 0xd9, 0x7a, 0xb8, 0x1b, 0xbc, 0x75, 0x3e]) := sorry

theorem candidate_budget_ok :
  WrelaTargets.Isa.WasmSeqTarget.WithinBudgetWasmSeqCanon canonicalBehavior canonicalDeploy candidateContract candidateCostBound 0 64 := sorry

theorem spec_non_vacuous :
  WrelaCore.Core.Canonical.NonVacuous canonicalBehavior := sorry
