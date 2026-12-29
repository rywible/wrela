import WrelaCore.Core.Canonical
import WrelaTargets.Isa.WasmSeqTarget

def canonicalBehavior : WrelaCore.Core.Canonical.CanonBehavior :=
  WrelaCore.Core.Canonical.CanonBehavior.pure
  { name := "feature_mask_matrix_u32"
    params :=
      [ { name := "avail", ty := WrelaCore.Core.Canonical.CanonType.seq (WrelaCore.Core.Canonical.CanonType.bitVec 32) 0 8 }
      , { name := "req", ty := WrelaCore.Core.Canonical.CanonType.seq (WrelaCore.Core.Canonical.CanonType.bitVec 32) 0 8 } ]
    retTy := WrelaCore.Core.Canonical.CanonType.seq WrelaCore.Core.Canonical.CanonType.u8 0 64
    dom :=
      WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and
        (WrelaCore.Core.Canonical.CanonExpr.quant WrelaCore.Core.Canonical.CanonQuantKind.forallQ "h"
          (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)
          (WrelaCore.Core.Canonical.CanonExpr.call "len" [WrelaCore.Core.Canonical.CanonExpr.var "avail"])
          (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.lt
            (WrelaCore.Core.Canonical.CanonExpr.index (WrelaCore.Core.Canonical.CanonExpr.var "avail") (WrelaCore.Core.Canonical.CanonExpr.var "h"))
            (WrelaCore.Core.Canonical.CanonExpr.u64Lit 4294967296)))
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
          (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.mul
            (WrelaCore.Core.Canonical.CanonExpr.call "len" [WrelaCore.Core.Canonical.CanonExpr.var "avail"])
            (WrelaCore.Core.Canonical.CanonExpr.call "len" [WrelaCore.Core.Canonical.CanonExpr.var "req"])))
        (WrelaCore.Core.Canonical.CanonExpr.quant WrelaCore.Core.Canonical.CanonQuantKind.forallQ "h"
          (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)
          (WrelaCore.Core.Canonical.CanonExpr.call "len" [WrelaCore.Core.Canonical.CanonExpr.var "avail"])
          (WrelaCore.Core.Canonical.CanonExpr.quant WrelaCore.Core.Canonical.CanonQuantKind.forallQ "j"
            (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)
            (WrelaCore.Core.Canonical.CanonExpr.call "len" [WrelaCore.Core.Canonical.CanonExpr.var "req"])
            (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq
              (WrelaCore.Core.Canonical.CanonExpr.index (WrelaCore.Core.Canonical.CanonExpr.var "result")
                (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add
                  (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.mul
                    (WrelaCore.Core.Canonical.CanonExpr.var "h")
                    (WrelaCore.Core.Canonical.CanonExpr.call "len" [WrelaCore.Core.Canonical.CanonExpr.var "req"]))
                  (WrelaCore.Core.Canonical.CanonExpr.var "j")))
              (WrelaCore.Core.Canonical.CanonExpr.ifE
                (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq
                  (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.bitAnd
                    (WrelaCore.Core.Canonical.CanonExpr.index (WrelaCore.Core.Canonical.CanonExpr.var "req") (WrelaCore.Core.Canonical.CanonExpr.var "j"))
                    (WrelaCore.Core.Canonical.CanonExpr.index (WrelaCore.Core.Canonical.CanonExpr.var "avail") (WrelaCore.Core.Canonical.CanonExpr.var "h")))
                  (WrelaCore.Core.Canonical.CanonExpr.index (WrelaCore.Core.Canonical.CanonExpr.var "req") (WrelaCore.Core.Canonical.CanonExpr.var "j")))
                (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)
                (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)))))
    tie := WrelaCore.Core.Canonical.CanonTiePolicy.unique }

def canonicalDeploy : WrelaCore.Core.Canonical.CanonDeploy :=
  { checkerVersion := 1, target := "wasm_int", stepBudget := { linNum := 80, linDen := 1, logMul := 0, quadMul := 80, constVal := 400 }, maxEffects := 0, maxMemBytes := 2359296, memoryMode := WrelaCore.Core.Canonical.CanonMemoryMode.privateMem, extraConstraints := [] }

def candidateContract : WrelaTargets.Isa.WasmTarget.WasmAppContract :=
  { profile        := .wasm_int_private
    layout         := WrelaTargets.Isa.WasmTarget.standardPrivateLayout
    entryName      := "handle_frame"
    entrySig       := .i32PairToI32
    expectedDigest := some [0xe5, 0xd6, 0x4d, 0xb3, 0x2b, 0x24, 0x6e, 0xcd, 0x95, 0x6e, 0xd3, 0x65, 0x7b, 0x52, 0xba, 0x1b, 0x19, 0xd4, 0xb4, 0xab, 0x35, 0xe4, 0xe4, 0x4e, 0x52, 0xee, 0xa1, 0xc5, 0x74, 0xba, 0x9f, 0x2f]
    fuelLimit      := 2500
    costBound      := { alu := 1621, mem := 139, branch := 173, mulDiv := 1, call := 0 } }

def candidateBytes : List UInt8 := sorry

def candidateCostBound : WrelaCore.Constitution.CostBound := sorry

theorem candidate_bytes_exact :
  candidateBytes =
    [ 0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00, 0x01, 0x07, 0x01, 0x60, 0x02, 0x7f, 0x7f, 0x01
    , 0x7f, 0x03, 0x02, 0x01, 0x00, 0x05, 0x04, 0x01, 0x01, 0x24, 0x24, 0x07, 0x19, 0x02, 0x06, 0x6d
    , 0x65, 0x6d, 0x6f, 0x72, 0x79, 0x02, 0x00, 0x0c, 0x68, 0x61, 0x6e, 0x64, 0x6c, 0x65, 0x5f, 0x66
    , 0x72, 0x61, 0x6d, 0x65, 0x00, 0x00, 0x0a, 0xc9, 0x01, 0x01, 0xc6, 0x01, 0x01, 0x09, 0x7f, 0x20
    , 0x00, 0x41, 0x00, 0x47, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x20, 0x01, 0x41, 0x08, 0x49, 0x04
    , 0x40, 0x41, 0x7e, 0x0f, 0x0b, 0x41, 0x80, 0xc0, 0x00, 0x28, 0x02, 0x00, 0x21, 0x02, 0x41, 0x84
    , 0xc0, 0x00, 0x20, 0x02, 0x41, 0x02, 0x74, 0x6a, 0x22, 0x01, 0x28, 0x02, 0x00, 0x21, 0x03, 0x20
    , 0x01, 0x41, 0x04, 0x6a, 0x21, 0x01, 0x20, 0x02, 0x20, 0x03, 0x6c, 0x22, 0x0a, 0x41, 0x80, 0x80
    , 0xc1, 0x00, 0x20, 0x0a, 0x36, 0x02, 0x00, 0x1a, 0x41, 0x84, 0xc0, 0x00, 0x21, 0x00, 0x41, 0x84
    , 0x80, 0xc1, 0x00, 0x21, 0x08, 0x41, 0x00, 0x21, 0x04, 0x02, 0x40, 0x03, 0x40, 0x20, 0x04, 0x20
    , 0x02, 0x4f, 0x0d, 0x01, 0x20, 0x00, 0x20, 0x04, 0x41, 0x02, 0x74, 0x6a, 0x28, 0x02, 0x00, 0x21
    , 0x06, 0x41, 0x00, 0x21, 0x05, 0x02, 0x40, 0x03, 0x40, 0x20, 0x05, 0x20, 0x03, 0x4f, 0x0d, 0x01
    , 0x20, 0x01, 0x20, 0x05, 0x41, 0x02, 0x74, 0x6a, 0x28, 0x02, 0x00, 0x22, 0x07, 0x20, 0x06, 0x71
    , 0x20, 0x07, 0x46, 0x21, 0x09, 0x20, 0x08, 0x20, 0x05, 0x6a, 0x20, 0x09, 0x3a, 0x00, 0x00, 0x20
    , 0x05, 0x41, 0x01, 0x6a, 0x21, 0x05, 0x0c, 0x00, 0x0b, 0x0b, 0x20, 0x08, 0x20, 0x03, 0x6a, 0x21
    , 0x08, 0x20, 0x04, 0x41, 0x01, 0x6a, 0x21, 0x04, 0x0c, 0x00, 0x0b, 0x0b, 0x20, 0x0a, 0x41, 0x04
    , 0x6a, 0x0b ] := sorry

theorem candidate_cost_exact :
  candidateCostBound = { alu := { linNum := 22, linDen := 1, logMul := 0, quadMul := 22, constVal := 37 }, mem := { linNum := 1, linDen := 1, logMul := 0, quadMul := 2, constVal := 3 }, branch := { linNum := 5, linDen := 1, logMul := 0, quadMul := 2, constVal := 5 }, mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 1 } } := sorry

theorem candidate_total_correct :
  WrelaTargets.Isa.WasmSeqTarget.TotalCorrectWasmSeqCanon canonicalBehavior canonicalDeploy candidateContract candidateBytes candidateCostBound 0 8 (some [0xe5, 0xd6, 0x4d, 0xb3, 0x2b, 0x24, 0x6e, 0xcd, 0x95, 0x6e, 0xd3, 0x65, 0x7b, 0x52, 0xba, 0x1b, 0x19, 0xd4, 0xb4, 0xab, 0x35, 0xe4, 0xe4, 0x4e, 0x52, 0xee, 0xa1, 0xc5, 0x74, 0xba, 0x9f, 0x2f]) := sorry

theorem candidate_budget_ok :
  WrelaTargets.Isa.WasmSeqTarget.WithinBudgetWasmSeqCanon canonicalBehavior canonicalDeploy candidateContract candidateCostBound 0 8 := sorry

theorem spec_non_vacuous :
  WrelaCore.Core.Canonical.NonVacuous canonicalBehavior := sorry
