import WrelaCore.Core.Canonical
import WrelaTargets.Isa.WasmSharedRegions
import WrelaTargets.Isa.WasmSharedRegionsTarget
import MatrixRef
import MatrixL3WorkersProof
import MatrixCanonBridge

open WrelaCore.Core.Canonical
open WrelaTargets.Isa.WasmSharedRegions
open WrelaTargets.Isa.WasmSharedRegionsTarget
open CasSeed.Wasm.SharedRegionsMatrix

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
  { checkerVersion := 1, target := "wasm_shared_regions", stepBudget := { linNum := 1200, linDen := 1, logMul := 0, quadMul := 600, constVal := 1200 }, maxEffects := 0, maxMemBytes := 67108864, memoryMode := WrelaCore.Core.Canonical.CanonMemoryMode.sharedRegions, extraConstraints := [] }

def candidateContract : WrelaTargets.Isa.WasmSharedRegionsTarget.WasmSharedRegionsAppContract :=
  { profile        := .wasm_shared_regions_scalar
    pages          := 1024
    entryName      := "run_slice"
    minWorkers     := 1
    maxWorkers     := 4
    expectedDigest := some [0x84, 0x60, 0xd2, 0xcf, 0x3d, 0x22, 0x6a, 0x2f, 0x68, 0xa4, 0x72, 0xbb, 0x31, 0xcc, 0x98, 0x61, 0xfc, 0x76, 0x5a, 0xc2, 0x86, 0x18, 0x8c, 0x66, 0x45, 0xda, 0xfb, 0x9b, 0x64, 0xe0, 0x3c, 0xfc]
    fuelLimit      := 5896
    costBound      := { alu := 5896, mem := 5896, branch := 5896, mulDiv := 5896, call := 5896, simd := 5896 } }

def candidateBytes : List UInt8 :=
  [ 0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00, 0x01, 0x0c, 0x01, 0x60, 0x07, 0x7f, 0x7f, 0x7f
    , 0x7f, 0x7f, 0x7f, 0x7f, 0x01, 0x7e, 0x02, 0x12, 0x01, 0x03, 0x65, 0x6e, 0x76, 0x06, 0x6d, 0x65
    , 0x6d, 0x6f, 0x72, 0x79, 0x02, 0x03, 0x80, 0x08, 0x80, 0x08, 0x03, 0x02, 0x01, 0x00, 0x07, 0x0d
    , 0x01, 0x09, 0x72, 0x75, 0x6e, 0x5f, 0x73, 0x6c, 0x69, 0x63, 0x65, 0x00, 0x00, 0x0a, 0x9e, 0x01
    , 0x01, 0x9b, 0x01, 0x02, 0x07, 0x7f, 0x01, 0x7e, 0x42, 0x00, 0x21, 0x0e, 0x20, 0x04, 0x21, 0x07
    , 0x02, 0x40, 0x03, 0x40, 0x20, 0x07, 0x20, 0x05, 0x4f, 0x0d, 0x01, 0x20, 0x00, 0x20, 0x07, 0x41
    , 0x02, 0x74, 0x6a, 0x28, 0x02, 0x00, 0x21, 0x09, 0x20, 0x02, 0x20, 0x07, 0x20, 0x06, 0x6c, 0x6a
    , 0x21, 0x0c, 0x41, 0x00, 0x21, 0x0d, 0x41, 0x00, 0x21, 0x08, 0x02, 0x40, 0x03, 0x40, 0x20, 0x08
    , 0x20, 0x06, 0x4f, 0x0d, 0x01, 0x20, 0x01, 0x20, 0x08, 0x41, 0x02, 0x74, 0x6a, 0x28, 0x02, 0x00
    , 0x21, 0x0a, 0x20, 0x0a, 0x20, 0x09, 0x71, 0x20, 0x0a, 0x46, 0x21, 0x0b, 0x20, 0x0c, 0x20, 0x08
    , 0x6a, 0x20, 0x0b, 0x3a, 0x00, 0x00, 0x20, 0x0d, 0x20, 0x0b, 0x6a, 0x21, 0x0d, 0x20, 0x08, 0x41
    , 0x01, 0x6a, 0x21, 0x08, 0x0c, 0x00, 0x0b, 0x0b, 0x20, 0x03, 0x20, 0x07, 0x20, 0x04, 0x6b, 0x41
    , 0x02, 0x74, 0x6a, 0x20, 0x0d, 0x36, 0x02, 0x00, 0x20, 0x0e, 0x20, 0x0d, 0xad, 0x7c, 0x21, 0x0e
    , 0x20, 0x07, 0x41, 0x01, 0x6a, 0x21, 0x07, 0x0c, 0x00, 0x0b, 0x0b, 0x20, 0x0e, 0x0b ]

def candidateCostBound : WrelaCore.Constitution.CostBound :=
  { alu := { linNum := 288, linDen := 1, logMul := 0, quadMul := 144, constVal := 272 }, mem := { linNum := 288, linDen := 1, logMul := 0, quadMul := 144, constVal := 272 }, branch := { linNum := 288, linDen := 1, logMul := 0, quadMul := 144, constVal := 272 }, mulDiv := { linNum := 288, linDen := 1, logMul := 0, quadMul := 144, constVal := 272 } }

theorem candidate_bytes_exact :
  candidateBytes =
    [ 0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00, 0x01, 0x0c, 0x01, 0x60, 0x07, 0x7f, 0x7f, 0x7f
    , 0x7f, 0x7f, 0x7f, 0x7f, 0x01, 0x7e, 0x02, 0x12, 0x01, 0x03, 0x65, 0x6e, 0x76, 0x06, 0x6d, 0x65
    , 0x6d, 0x6f, 0x72, 0x79, 0x02, 0x03, 0x80, 0x08, 0x80, 0x08, 0x03, 0x02, 0x01, 0x00, 0x07, 0x0d
    , 0x01, 0x09, 0x72, 0x75, 0x6e, 0x5f, 0x73, 0x6c, 0x69, 0x63, 0x65, 0x00, 0x00, 0x0a, 0x9e, 0x01
    , 0x01, 0x9b, 0x01, 0x02, 0x07, 0x7f, 0x01, 0x7e, 0x42, 0x00, 0x21, 0x0e, 0x20, 0x04, 0x21, 0x07
    , 0x02, 0x40, 0x03, 0x40, 0x20, 0x07, 0x20, 0x05, 0x4f, 0x0d, 0x01, 0x20, 0x00, 0x20, 0x07, 0x41
    , 0x02, 0x74, 0x6a, 0x28, 0x02, 0x00, 0x21, 0x09, 0x20, 0x02, 0x20, 0x07, 0x20, 0x06, 0x6c, 0x6a
    , 0x21, 0x0c, 0x41, 0x00, 0x21, 0x0d, 0x41, 0x00, 0x21, 0x08, 0x02, 0x40, 0x03, 0x40, 0x20, 0x08
    , 0x20, 0x06, 0x4f, 0x0d, 0x01, 0x20, 0x01, 0x20, 0x08, 0x41, 0x02, 0x74, 0x6a, 0x28, 0x02, 0x00
    , 0x21, 0x0a, 0x20, 0x0a, 0x20, 0x09, 0x71, 0x20, 0x0a, 0x46, 0x21, 0x0b, 0x20, 0x0c, 0x20, 0x08
    , 0x6a, 0x20, 0x0b, 0x3a, 0x00, 0x00, 0x20, 0x0d, 0x20, 0x0b, 0x6a, 0x21, 0x0d, 0x20, 0x08, 0x41
    , 0x01, 0x6a, 0x21, 0x08, 0x0c, 0x00, 0x0b, 0x0b, 0x20, 0x03, 0x20, 0x07, 0x20, 0x04, 0x6b, 0x41
    , 0x02, 0x74, 0x6a, 0x20, 0x0d, 0x36, 0x02, 0x00, 0x20, 0x0e, 0x20, 0x0d, 0xad, 0x7c, 0x21, 0x0e
    , 0x20, 0x07, 0x41, 0x01, 0x6a, 0x21, 0x07, 0x0c, 0x00, 0x0b, 0x0b, 0x20, 0x0e, 0x0b ] := rfl

theorem candidate_cost_exact :
  candidateCostBound = { alu := { linNum := 288, linDen := 1, logMul := 0, quadMul := 144, constVal := 272 }, mem := { linNum := 288, linDen := 1, logMul := 0, quadMul := 144, constVal := 272 }, branch := { linNum := 288, linDen := 1, logMul := 0, quadMul := 144, constVal := 272 }, mulDiv := { linNum := 288, linDen := 1, logMul := 0, quadMul := 144, constVal := 272 } } := rfl

private theorem l3_scalar_bytes_eq :
    candidateBytes = encodeSharedRegionModule matrixL3ScalarMod := by decide +kernel

private theorem l3_scalar_val_ok :
    validateSharedRegionsApp candidateContract (encodeSharedRegionModule matrixL3ScalarMod) (some [0x84, 0x60, 0xd2, 0xcf, 0x3d, 0x22, 0x6a, 0x2f, 0x68, 0xa4, 0x72, 0xbb, 0x31, 0xcc, 0x98, 0x61, 0xfc, 0x76, 0x5a, 0xc2, 0x86, 0x18, 0x8c, 0x66, 0x45, 0xda, 0xfb, 0x9b, 0x64, 0xe0, 0x3c, 0xfc]) =
      .ok { mod := matrixL3ScalarMod } := by
  have hdv := matrixL3ScalarMod_decode_validate_and_private_reject MATRIX_DEFAULT_PAGES (by decide) (by decide)
  unfold validateSharedRegionsApp
  have hPg : ¬ (candidateContract.pages < 1 ∨ candidateContract.pages > MAX_L3_PAGES) := by decide
  have hW : ¬ (candidateContract.minWorkers < 1 ∨ candidateContract.minWorkers > candidateContract.maxWorkers) := by decide
  have hEn : ¬ (candidateContract.entryName ≠ "run_slice") := by decide
  have hDg : ¬ (candidateContract.expectedDigest ≠ some [0x84, 0x60, 0xd2, 0xcf, 0x3d, 0x22, 0x6a, 0x2f, 0x68, 0xa4, 0x72, 0xbb, 0x31, 0xcc, 0x98, 0x61, 0xfc, 0x76, 0x5a, 0xc2, 0x86, 0x18, 0x8c, 0x66, 0x45, 0xda, 0xfb, 0x9b, 0x64, 0xe0, 0x3c, 0xfc]) := by decide
  simp only [hPg, hW, hEn, ↓reduceIte]
  change validateSharedRegionsAppBody candidateContract (encodeSharedRegionModule matrixL3ScalarMod) = _
  unfold validateSharedRegionsAppBody
  dsimp only [matrixL3ScalarMod]
  rw [hdv.2.1]; dsimp only
  rw [hdv.2.2.1]; dsimp only
  rfl

theorem candidate_total_correct :
  WrelaTargets.Isa.WasmSharedRegionsTarget.TotalCorrectWasmSharedRegionsCanon canonicalBehavior canonicalDeploy candidateContract candidateBytes candidateCostBound 0 8 (some [0x84, 0x60, 0xd2, 0xcf, 0x3d, 0x22, 0x6a, 0x2f, 0x68, 0xa4, 0x72, 0xbb, 0x31, 0xcc, 0x98, 0x61, 0xfc, 0x76, 0x5a, 0xc2, 0x86, 0x18, 0x8c, 0x66, 0x45, 0xda, 0xfb, 0x9b, 0x64, 0xe0, 0x3c, 0xfc]) := by
  rw [l3_scalar_bytes_eq]
  exact matrixL3Scalar_total_correct_canon canonicalDeploy [0x84, 0x60, 0xd2, 0xcf, 0x3d, 0x22, 0x6a, 0x2f, 0x68, 0xa4, 0x72, 0xbb, 0x31, 0xcc, 0x98, 0x61, 0xfc, 0x76, 0x5a, 0xc2, 0x86, 0x18, 0x8c, 0x66, 0x45, 0xda, 0xfb, 0x9b, 0x64, 0xe0, 0x3c, 0xfc] (by decide) rfl rfl (by decide) rfl l3_scalar_val_ok

theorem candidate_budget_ok :
  WrelaTargets.Isa.WasmSharedRegionsTarget.WithinBudgetWasmSharedRegionsCanon canonicalBehavior canonicalDeploy candidateContract candidateCostBound 0 8 := by
  refine ⟨rfl, rfl, rfl, by decide, by decide, by decide, by decide, by decide, ?_, by decide, by decide,
          by decide, by decide, trivial, ?_, ?_, fun _ h => nomatch h⟩
  · simp [candidateCostBound, WrelaCore.Constitution.CostBound.valid, WrelaCore.Constitution.AxisBound.valid]
  · refine ⟨by decide, by decide, by decide, by decide⟩
  · intro n _ hn
    have hfin : ∀ k : Fin 9, candidateCostBound.totalSteps k.val ≤ canonicalDeploy.stepBudget.toAxisBound.eval k.val := by
      decide
    exact hfin ⟨n, by omega⟩

theorem spec_non_vacuous :
  WrelaCore.Core.Canonical.NonVacuous canonicalBehavior :=
  matrix_canon_non_vacuous
