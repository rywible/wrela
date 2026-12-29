import WrelaCore.Core.Canonical
import WrelaTargets.Isa.Wasm
import WrelaTargets.Isa.WasmTarget
import WrelaTargets.Isa.WasmSeqTarget
import WrelaTargets.Isa.WasmSimd
import WrelaTargets.Isa.WasmSimdTarget
import WorkloadSpecs
import FeatureMaskBatchScalarFrameProof
import FeatureMaskBatchSimdProof

open WrelaCore.Core.Canonical
open WrelaCore.Core.RelationalContract
open WrelaTargets.Isa.Wasm
open WrelaTargets.Isa.WasmTarget
open WrelaTargets.Isa.WasmSeqTarget
open WrelaTargets.Isa.WasmSimd
open WrelaTargets.Isa.WasmSimdTarget
open WrelaTargets.Wasm.SimdWorkloads
open WrelaTargets.Wasm.SimdWorkloads.FeatureMaskBatchScalarFrame
open WrelaTargets.Wasm.SimdWorkloads.FeatureMaskBatch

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
  { checkerVersion := 1, target := "wasm_simd128", stepBudget := { linNum := 24, linDen := 1, logMul := 0, quadMul := 0, constVal := 160 }, maxEffects := 0, maxMemBytes := 2359296, memoryMode := WrelaCore.Core.Canonical.CanonMemoryMode.privateMem, extraConstraints := [] }

def candidateContract : WrelaTargets.Isa.WasmSimdTarget.WasmSimdAppContract :=
  { profile        := .wasm_simd128_private
    layout         := WrelaTargets.Isa.WasmTarget.standardPrivateLayout
    entryName      := "handle_frame"
    entrySig       := .i32PairToI32
    expectedDigest := some [0xdc, 0xa2, 0xd4, 0xa8, 0x40, 0x71, 0x4e, 0x43, 0x10, 0x4a, 0xc2, 0xc4, 0xac, 0x4f, 0x4b, 0xe9, 0x4b, 0x04, 0x71, 0xa5, 0xeb, 0xbd, 0x0d, 0xe8, 0xe9, 0x3b, 0xcc, 0x4c, 0xe3, 0xd0, 0x75, 0x90]
    fuelLimit      := 2200
    costBound      := { alu := 1122, mem := 84, branch := 44, mulDiv := 0, call := 0, simd := 113 } }

def candidateBytes : List UInt8 :=
  [ 0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00, 0x01, 0x07, 0x01, 0x60, 0x02, 0x7f, 0x7f, 0x01
    , 0x7f, 0x03, 0x02, 0x01, 0x00, 0x05, 0x04, 0x01, 0x01, 0x24, 0x24, 0x07, 0x19, 0x02, 0x06, 0x6d
    , 0x65, 0x6d, 0x6f, 0x72, 0x79, 0x02, 0x00, 0x0c, 0x68, 0x61, 0x6e, 0x64, 0x6c, 0x65, 0x5f, 0x66
    , 0x72, 0x61, 0x6d, 0x65, 0x00, 0x00, 0x0a, 0xbc, 0x02, 0x01, 0xb9, 0x02, 0x02, 0x06, 0x7f, 0x03
    , 0x7b, 0x20, 0x00, 0x41, 0x00, 0x47, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x20, 0x01, 0x41, 0x08
    , 0x49, 0x04, 0x40, 0x41, 0x7e, 0x0f, 0x0b, 0x41, 0x80, 0xc0, 0x00, 0x28, 0x02, 0x00, 0x21, 0x02
    , 0x41, 0x80, 0x80, 0xc1, 0x00, 0x20, 0x02, 0x36, 0x02, 0x00, 0x41, 0x84, 0xc0, 0x00, 0x20, 0x02
    , 0x41, 0x02, 0x74, 0x6a, 0x28, 0x02, 0x00, 0x21, 0x03, 0x41, 0x84, 0xc0, 0x00, 0x21, 0x00, 0x41
    , 0x84, 0x80, 0xc1, 0x00, 0x21, 0x01, 0x20, 0x03, 0xad, 0x42, 0x20, 0x86, 0x20, 0x03, 0xad, 0x84
    , 0xfd, 0x12, 0x21, 0x08, 0x02, 0x40, 0x03, 0x40, 0x20, 0x02, 0x20, 0x04, 0x6b, 0x41, 0x04, 0x49
    , 0x0d, 0x01, 0x20, 0x00, 0x20, 0x04, 0x41, 0x02, 0x74, 0x6a, 0xfd, 0x00, 0x00, 0x00, 0x21, 0x09
    , 0x20, 0x09, 0x20, 0x08, 0xfd, 0x4e, 0x20, 0x09, 0xfd, 0x37, 0x21, 0x0a, 0x20, 0x0a, 0xfd, 0x1b
    , 0x00, 0x41, 0x01, 0x71, 0x21, 0x06, 0x20, 0x01, 0x20, 0x04, 0x6a, 0x20, 0x06, 0x3a, 0x00, 0x00
    , 0x20, 0x05, 0x20, 0x06, 0x6a, 0x21, 0x05, 0x20, 0x0a, 0xfd, 0x1b, 0x01, 0x41, 0x01, 0x71, 0x21
    , 0x06, 0x20, 0x01, 0x20, 0x04, 0x6a, 0x20, 0x06, 0x3a, 0x00, 0x01, 0x20, 0x05, 0x20, 0x06, 0x6a
    , 0x21, 0x05, 0x20, 0x0a, 0xfd, 0x1b, 0x02, 0x41, 0x01, 0x71, 0x21, 0x06, 0x20, 0x01, 0x20, 0x04
    , 0x6a, 0x20, 0x06, 0x3a, 0x00, 0x02, 0x20, 0x05, 0x20, 0x06, 0x6a, 0x21, 0x05, 0x20, 0x0a, 0xfd
    , 0x1b, 0x03, 0x41, 0x01, 0x71, 0x21, 0x06, 0x20, 0x01, 0x20, 0x04, 0x6a, 0x20, 0x06, 0x3a, 0x00
    , 0x03, 0x20, 0x05, 0x20, 0x06, 0x6a, 0x21, 0x05, 0x20, 0x04, 0x41, 0x04, 0x6a, 0x21, 0x04, 0x0c
    , 0x00, 0x0b, 0x0b, 0x02, 0x40, 0x03, 0x40, 0x20, 0x04, 0x20, 0x02, 0x4f, 0x0d, 0x01, 0x20, 0x00
    , 0x20, 0x04, 0x41, 0x02, 0x74, 0x6a, 0x28, 0x00, 0x00, 0x22, 0x07, 0x20, 0x03, 0x71, 0x20, 0x07
    , 0x46, 0x21, 0x06, 0x20, 0x01, 0x20, 0x04, 0x6a, 0x20, 0x06, 0x3a, 0x00, 0x00, 0x20, 0x05, 0x20
    , 0x06, 0x6a, 0x21, 0x05, 0x20, 0x04, 0x41, 0x01, 0x6a, 0x21, 0x04, 0x0c, 0x00, 0x0b, 0x0b, 0x20
    , 0x02, 0x41, 0x04, 0x6a, 0x0b ]

def candidateCostBound : WrelaCore.Constitution.CostBound :=
  { alu := { linNum := 19, linDen := 1, logMul := 0, quadMul := 0, constVal := 64 }, mem := { linNum := 2, linDen := 1, logMul := 0, quadMul := 0, constVal := 3 }, branch := { linNum := 1, linDen := 1, logMul := 0, quadMul := 0, constVal := 11 }, mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } }

theorem candidate_bytes_exact :
  candidateBytes =
    [ 0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00, 0x01, 0x07, 0x01, 0x60, 0x02, 0x7f, 0x7f, 0x01
    , 0x7f, 0x03, 0x02, 0x01, 0x00, 0x05, 0x04, 0x01, 0x01, 0x24, 0x24, 0x07, 0x19, 0x02, 0x06, 0x6d
    , 0x65, 0x6d, 0x6f, 0x72, 0x79, 0x02, 0x00, 0x0c, 0x68, 0x61, 0x6e, 0x64, 0x6c, 0x65, 0x5f, 0x66
    , 0x72, 0x61, 0x6d, 0x65, 0x00, 0x00, 0x0a, 0xbc, 0x02, 0x01, 0xb9, 0x02, 0x02, 0x06, 0x7f, 0x03
    , 0x7b, 0x20, 0x00, 0x41, 0x00, 0x47, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x20, 0x01, 0x41, 0x08
    , 0x49, 0x04, 0x40, 0x41, 0x7e, 0x0f, 0x0b, 0x41, 0x80, 0xc0, 0x00, 0x28, 0x02, 0x00, 0x21, 0x02
    , 0x41, 0x80, 0x80, 0xc1, 0x00, 0x20, 0x02, 0x36, 0x02, 0x00, 0x41, 0x84, 0xc0, 0x00, 0x20, 0x02
    , 0x41, 0x02, 0x74, 0x6a, 0x28, 0x02, 0x00, 0x21, 0x03, 0x41, 0x84, 0xc0, 0x00, 0x21, 0x00, 0x41
    , 0x84, 0x80, 0xc1, 0x00, 0x21, 0x01, 0x20, 0x03, 0xad, 0x42, 0x20, 0x86, 0x20, 0x03, 0xad, 0x84
    , 0xfd, 0x12, 0x21, 0x08, 0x02, 0x40, 0x03, 0x40, 0x20, 0x02, 0x20, 0x04, 0x6b, 0x41, 0x04, 0x49
    , 0x0d, 0x01, 0x20, 0x00, 0x20, 0x04, 0x41, 0x02, 0x74, 0x6a, 0xfd, 0x00, 0x00, 0x00, 0x21, 0x09
    , 0x20, 0x09, 0x20, 0x08, 0xfd, 0x4e, 0x20, 0x09, 0xfd, 0x37, 0x21, 0x0a, 0x20, 0x0a, 0xfd, 0x1b
    , 0x00, 0x41, 0x01, 0x71, 0x21, 0x06, 0x20, 0x01, 0x20, 0x04, 0x6a, 0x20, 0x06, 0x3a, 0x00, 0x00
    , 0x20, 0x05, 0x20, 0x06, 0x6a, 0x21, 0x05, 0x20, 0x0a, 0xfd, 0x1b, 0x01, 0x41, 0x01, 0x71, 0x21
    , 0x06, 0x20, 0x01, 0x20, 0x04, 0x6a, 0x20, 0x06, 0x3a, 0x00, 0x01, 0x20, 0x05, 0x20, 0x06, 0x6a
    , 0x21, 0x05, 0x20, 0x0a, 0xfd, 0x1b, 0x02, 0x41, 0x01, 0x71, 0x21, 0x06, 0x20, 0x01, 0x20, 0x04
    , 0x6a, 0x20, 0x06, 0x3a, 0x00, 0x02, 0x20, 0x05, 0x20, 0x06, 0x6a, 0x21, 0x05, 0x20, 0x0a, 0xfd
    , 0x1b, 0x03, 0x41, 0x01, 0x71, 0x21, 0x06, 0x20, 0x01, 0x20, 0x04, 0x6a, 0x20, 0x06, 0x3a, 0x00
    , 0x03, 0x20, 0x05, 0x20, 0x06, 0x6a, 0x21, 0x05, 0x20, 0x04, 0x41, 0x04, 0x6a, 0x21, 0x04, 0x0c
    , 0x00, 0x0b, 0x0b, 0x02, 0x40, 0x03, 0x40, 0x20, 0x04, 0x20, 0x02, 0x4f, 0x0d, 0x01, 0x20, 0x00
    , 0x20, 0x04, 0x41, 0x02, 0x74, 0x6a, 0x28, 0x00, 0x00, 0x22, 0x07, 0x20, 0x03, 0x71, 0x20, 0x07
    , 0x46, 0x21, 0x06, 0x20, 0x01, 0x20, 0x04, 0x6a, 0x20, 0x06, 0x3a, 0x00, 0x00, 0x20, 0x05, 0x20
    , 0x06, 0x6a, 0x21, 0x05, 0x20, 0x04, 0x41, 0x01, 0x6a, 0x21, 0x04, 0x0c, 0x00, 0x0b, 0x0b, 0x20
    , 0x02, 0x41, 0x04, 0x6a, 0x0b ] := rfl

theorem candidate_cost_exact :
  candidateCostBound = { alu := { linNum := 19, linDen := 1, logMul := 0, quadMul := 0, constVal := 64 }, mem := { linNum := 2, linDen := 1, logMul := 0, quadMul := 0, constVal := 3 }, branch := { linNum := 1, linDen := 1, logMul := 0, quadMul := 0, constVal := 11 }, mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } } := rfl

private theorem mask_simd_bytes_eq : candidateBytes = maskSimdFrameBytes := by decide +kernel

private theorem mask_simd_validate_ok :
    validatePrivateSimdApp candidateContract candidateBytes (some [0xdc, 0xa2, 0xd4, 0xa8, 0x40, 0x71, 0x4e, 0x43, 0x10, 0x4a, 0xc2, 0xc4, 0xac, 0x4f, 0x4b, 0xe9, 0x4b, 0x04, 0x71, 0xa5, 0xeb, 0xbd, 0x0d, 0xe8, 0xe9, 0x3b, 0xcc, 0x4c, 0xe3, 0xd0, 0x75, 0x90]) =
      .ok { mod := maskSimdFrameMod } := by
  unfold validatePrivateSimdApp validatePrivateSimdAppBody
  have hLay : candidateContract.layout.checkValid = true := by decide
  rw [hLay]; dsimp only
  rw [mask_simd_bytes_eq, maskSimdFrameMod_decode_encode]; dsimp only; rw [maskSimdFrameMod_valid]
  rfl

private theorem mask_simd_unpack_ret (n : Nat) (hn : n ≤ 64) :
    unpackFrameRet (BitVec.ofNat 32 (n + 4)) = (0#32, n + 4, 0) := by
  have hfin : ∀ k : Fin 65, unpackFrameRet (BitVec.ofNat 32 (k.val + 4)) = (0#32, k.val + 4, 0) := by
    decide
  exact hfin ⟨n, by omega⟩

private theorem mask_simd_decode_outcome (req : List UInt32) (avail : UInt32) (hle : req.length ≤ 64)
    (outBytes : List UInt8)
    (hOut : outBytes = encodeU32LE (BitVec.ofNat 32 req.length) ++ featureMaskBatchSpec req avail) :
    decodeWasmSeqOutcome (.seq .u8 0 64) (BitVec.ofNat 32 (req.length + 4)) outBytes =
      some (.ok (.seq ((featureMaskBatchSpec req avail).map (fun b => CanonVal.u64 b.toNat)))) := by
  have hnotNeg : ¬ ((BitVec.ofNat 32 (req.length + 4)).toInt < 0) := by
    rw [BitVec.toInt_eq_toNat_cond]; simp only [BitVec.toNat_ofNat]; omega
  rw [hOut]
  unfold decodeWasmSeqOutcome decodeWasmRetVal
  simp only [hnotNeg, ↓reduceIte]
  rw [decodeU32LE_encodeU32LE]; dsimp only
  have hNat : (BitVec.ofNat 32 req.length).toNat = req.length := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show req.length < 2 ^ 32 by omega)]
  rw [hNat]
  have hBnd : (decide (0 ≤ req.length) && decide (req.length ≤ 64)) = true := by
    simp [hle]
  simp only [hBnd, ↓reduceIte]
  have hSpecLen : (featureMaskBatchSpec req avail).length = req.length :=
    featureMaskBatchSpec_length req avail
  rw [← hSpecLen, decodeWasmElemList_u8_exact]
  rfl

private theorem mask_simd_run_from_prepared (initMem : WasmMem) (req : List UInt32) (avail : UInt32)
    (entropyBytes : List UInt8) (hle : req.length ≤ 64)
    (hSz : initMem.bytes.size = standardPrivateLayout.memBytes)
    (hEnt : entropyBytes.length ≤ standardPrivateLayout.entropyRegion.len) :
    let inputBytes :=
      encodeU32LE (BitVec.ofNat 32 req.length) ++
      req.flatMap (fun r => encodeU32LE r.toBitVec) ++
      encodeU32LE avail.toBitVec
    let m0 := preparePrivateMem standardPrivateLayout initMem [] inputBytes entropyBytes
    ∃ finalMem,
      execSimdModule maskSimdFrameMod "handle_frame"
        [.i32 0#32, .i32 (BitVec.ofNat 32 inputBytes.length)] m0 2200 =
        .ok [.i32 (BitVec.ofNat 32 (req.length + 4))] finalMem
          { alu := 39 + 67 * (req.length / 4) + 26 * (req.length % 4)
            mem := 3 + 5 * (req.length / 4) + 2 * (req.length % 4)
            branch := 8 + 2 * (req.length / 4) + 2 * (req.length % 4)
            mulDiv := 0, call := 0, simd := 1 + 7 * (req.length / 4) } ∧
      finalMem.bytes.size = standardPrivateLayout.memBytes ∧
      readBytes finalMem standardPrivateLayout.outputRegion.base (req.length + 4) =
        encodeU32LE (BitVec.ofNat 32 req.length) ++ featureMaskBatchSpec req avail ∧
      readBytes finalMem standardPrivateLayout.secretRegion.base standardPrivateLayout.secretRegion.len =
        readBytes initMem standardPrivateLayout.secretRegion.base standardPrivateLayout.secretRegion.len := by
  intro inputBytes m0
  have hmemEq : standardPrivateLayout.memBytes = 2359296 := rfl
  have hm0sz : m0.bytes.size = 2359296 := by rw [preparePrivateMem_size]; omega
  have hInLen : inputBytes.length = 8 + 4 * req.length := by
    dsimp only [inputBytes]
    simp only [List.length_append, flatMap_encodeU32LE_length,
               show (encodeU32LE (BitVec.ofNat 32 req.length)).length = 4 from rfl,
               show (encodeU32LE avail.toBitVec).length = 4 from rfl]
    omega
  have ⟨hLoadN, hLoadAvail0, hLoadReq0⟩ := prepared_mask_loads initMem req avail entropyBytes hle hSz
  obtain ⟨m1, hStoreOk, hm1sz, _, hm1LenRead, hm1Outside⟩ :=
    storeBytesNat_4_u32_readBytes m0 0x104000 (BitVec.ofNat 32 req.length) (by omega)
  have hLoadAvail1 : m1.loadBytesNat (0x002004 + 4 * req.length) 4 = .ok avail.toNat := by
    rw [loadBytesNat_congr_pointwise m1 m0 _ 4 (by omega) (by omega)]
    · exact hLoadAvail0
    · intro k hk; exact hm1Outside _ (Or.inl (by omega))
  have hLoadReq1 : ∀ (j : Nat) (hj : j < req.length),
      m1.loadBytesNat (0x002004 + 4 * j) 4 = .ok (req[j]'hj).toNat := by
    intro j hj
    rw [loadBytesNat_congr_pointwise m1 m0 _ 4 (by omega) (by omega)]
    · exact hLoadReq0 j hj
    · intro k hk; exact hm1Outside _ (Or.inl (by omega))
  obtain ⟨finalMem, hExec, hPref⟩ :=
    maskSimdFrame_exec_exact m0 m1 req avail inputBytes.length hle (by omega) (by omega)
      hm0sz (by omega) hLoadN hStoreOk hLoadAvail1 hLoadReq1
  have hFinSz : finalMem.bytes.size = standardPrivateLayout.memBytes := by
    have hbl := hPref.2.1
    unfold WasmMem.byteLen at hbl
    omega
  have hOutRead : readBytes finalMem standardPrivateLayout.outputRegion.base (req.length + 4) =
      encodeU32LE (BitVec.ofNat 32 req.length) ++ featureMaskBatchSpec req avail := by
    have hsplit := readBytes_append_split finalMem 0x104000 4 req.length
    have hadd : 4 + req.length = req.length + 4 := by omega
    change readBytes finalMem 0x104000 (req.length + 4) = _
    rw [← hadd, hsplit]
    congr 1
    · rw [readBytes_eq_of_pointwise finalMem m1 0x104000 4 (fun j hj => hPref.2.2.2 _ (Or.inl (by omega)))]
      exact hm1LenRead
    · have hSpecLen : (featureMaskBatchSpec req avail).length = req.length :=
        featureMaskBatchSpec_length req avail
      rw [← hSpecLen]
      apply readBytes_eq_of_getD_list finalMem 0x104004 (featureMaskBatchSpec req avail)
      intro j hj
      have hj' : j < req.length := by omega
      have hget := hPref.2.2.1 j hj' hj'
      have hspecAt : (featureMaskBatchSpec req avail)[j]'hj = featureMaskMatch (req[j]'hj') avail := by
        simp [featureMaskBatchSpec]
      rw [hspecAt]
      exact hget
  have hSec : readBytes finalMem standardPrivateLayout.secretRegion.base standardPrivateLayout.secretRegion.len =
      readBytes initMem standardPrivateLayout.secretRegion.base standardPrivateLayout.secretRegion.len := by
    have hSecM0 : readBytes m0 standardPrivateLayout.secretRegion.base standardPrivateLayout.secretRegion.len =
        readBytes initMem standardPrivateLayout.secretRegion.base standardPrivateLayout.secretRegion.len :=
      preparePrivateMem_preserves_secret standardPrivateLayout_valid initMem [] inputBytes entropyBytes
        (by decide) (by rw [hInLen]; simp only [standardPrivateLayout]; omega) hEnt
    rw [← hSecM0]
    apply readBytes_eq_of_pointwise finalMem m0 standardPrivateLayout.secretRegion.base standardPrivateLayout.secretRegion.len
    intro j hj
    rw [hPref.2.2.2 _ (Or.inr (by simp only [standardPrivateLayout]; omega))]
    exact hm1Outside _ (Or.inr (by simp only [standardPrivateLayout]; omega))
  exact ⟨finalMem, hExec, hFinSz, hOutRead, hSec⟩

theorem candidate_total_correct :
  WrelaTargets.Isa.WasmSimdTarget.TotalCorrectWasmSimdCanon canonicalBehavior canonicalDeploy candidateContract candidateBytes candidateCostBound 0 64 (some [0xdc, 0xa2, 0xd4, 0xa8, 0x40, 0x71, 0x4e, 0x43, 0x10, 0x4a, 0xc2, 0xc4, 0xac, 0x4f, 0x4b, 0xe9, 0x4b, 0x04, 0x71, 0xa5, 0xeb, 0xbd, 0x0d, 0xe8, 0xe9, 0x3b, 0xcc, 0x4c, 0xe3, 0xd0, 0x75, 0x90]) := by
  refine ⟨[0xdc, 0xa2, 0xd4, 0xa8, 0x40, 0x71, 0x4e, 0x43, 0x10, 0x4a, 0xc2, 0xc4, 0xac, 0x4f, 0x4b, 0xe9, 0x4b, 0x04, 0x71, 0xa5, 0xeb, 0xbd, 0x0d, 0xe8, 0xe9, 0x3b, 0xcc, 0x4c, 0xe3, 0xd0, 0x75, 0x90], rfl, rfl, rfl, { mod := maskSimdFrameMod }, mask_simd_validate_ok, rfl, rfl, ?_, by omega, by decide, ?_, ?_, ?_, ?_, by decide, rfl, by decide, ?_, ?_⟩
  · simp [candidateCostBound, WrelaCore.Constitution.CostBound.valid, WrelaCore.Constitution.AxisBound.valid]
  · intro kv hkv; cases hkv
  · intro pm hpm
    simp at hpm
    rcases hpm with rfl | rfl <;> rfl
  · rfl
  · intro pm hpm
    simp at hpm
    rcases hpm with rfl | rfl <;> rfl
  · intro argVals inputBytes entropyBytes initMem hEnc _hInLen _hPages hSz hEnt _hDom
    obtain ⟨req, avail, hArgs, hLe, hInEq⟩ := unpack_mask_pure_args argVals inputBytes hEnc
    subst hArgs hInEq
    obtain ⟨finalMem, hExec, hFinSz, hOutBytes, hSec⟩ :=
      mask_simd_run_from_prepared initMem req avail entropyBytes hLe hSz hEnt
    have hCostLe : WasmSimdCostVec.le
        { alu := 39 + 67 * (req.length / 4) + 26 * (req.length % 4)
          mem := 3 + 5 * (req.length / 4) + 2 * (req.length % 4)
          branch := 8 + 2 * (req.length / 4) + 2 * (req.length % 4)
          mulDiv := 0, call := 0, simd := 1 + 7 * (req.length / 4) }
        candidateContract.costBound := by
      simp only [WasmSimdCostVec.le, candidateContract]; omega
    have hCostWithin : wasmSimdCostWithinBound
        { alu := 39 + 67 * (req.length / 4) + 26 * (req.length % 4)
          mem := 3 + 5 * (req.length / 4) + 2 * (req.length % 4)
          branch := 8 + 2 * (req.length / 4) + 2 * (req.length % 4)
          mulDiv := 0, call := 0, simd := 1 + 7 * (req.length / 4) }
        candidateCostBound
        (wasmPureInputSize maskCanonPureSpec.params [.seq (req.map (fun r => CanonVal.u64 r.toNat)), .u64 avail.toNat]) := by
      rw [mask_canon_input_size req avail]
      simp [wasmSimdCostWithinBound, wasmSimdCostToCoreCostVec, WrelaCore.Isa.Rv64.CostVec.le,
            WrelaCore.Constitution.CostBound.eval, WrelaCore.Constitution.AxisBound.eval,
            WrelaCore.Semantics.ceilDiv, candidateCostBound]
      all_goals omega
    refine ⟨BitVec.ofNat 32 (req.length + 4), finalMem, _,
            .ok (.seq ((featureMaskBatchSpec req avail).map (fun b => CanonVal.u64 b.toNat))),
            hExec, hFinSz, hCostLe, hCostWithin, ?_⟩
    rw [mask_simd_unpack_ret req.length hLe]
    refine ⟨by dsimp only [candidateContract, standardPrivateLayout]; omega, rfl,
            mask_simd_decode_outcome req avail hLe _ hOutBytes,
            mask_canon_ensure_holds req avail hLe, hSec⟩
  · intro argVals inputBytes entropyBytes mem1 mem2 hEnc _hInLen _hp1 hSz1 _hp2 hSz2 _hAgree hEnt _hDom
    dsimp only
    intro ret1 f1 c1 ret2 f2 c2 hE1 hE2
    obtain ⟨req, avail, hArgs, hLe, hInEq⟩ := unpack_mask_pure_args argVals inputBytes hEnc
    subst hArgs hInEq
    obtain ⟨mf1, hExec1, _, hOut1, _⟩ :=
      mask_simd_run_from_prepared mem1 req avail entropyBytes hLe hSz1 hEnt
    obtain ⟨mf2, hExec2, _, hOut2, _⟩ :=
      mask_simd_run_from_prepared mem2 req avail entropyBytes hLe hSz2 hEnt
    dsimp only [candidateContract] at hE1 hE2
    rw [hExec1] at hE1; rw [hExec2] at hE2
    injection hE1 with hV1 hF1 _; injection hV1 with hR1 _; injection hR1 with hr1
    injection hE2 with hV2 hF2 _; injection hV2 with hR2 _; injection hR2 with hr2
    subst hr1 hr2 hF1 hF2
    refine ⟨rfl, ?_⟩
    rw [mask_simd_unpack_ret req.length hLe]
    dsimp only [extractPublicReplyMem, candidateContract]
    rw [hOut1, hOut2]; rfl

theorem candidate_budget_ok :
  WrelaTargets.Isa.WasmSimdTarget.WithinBudgetWasmSimdCanon canonicalBehavior canonicalDeploy candidateContract candidateCostBound 0 64 := by
  refine ⟨rfl, rfl, rfl, rfl, standardPrivateLayout_valid, by decide, ?_, by omega, by decide, by decide, by decide, trivial, ?_, ?_, ?_⟩
  · simp [candidateCostBound, WrelaCore.Constitution.CostBound.valid, WrelaCore.Constitution.AxisBound.valid]
  · simp [wasmSimdCostWithinBound, wasmSimdCostToCoreCostVec, WrelaCore.Isa.Rv64.CostVec.le,
          WrelaCore.Constitution.CostBound.eval, WrelaCore.Constitution.AxisBound.eval,
          WrelaCore.Semantics.ceilDiv, candidateContract, candidateCostBound]
  · intro n _ hn
    simp [WrelaCore.Constitution.CostBound.totalSteps, WrelaCore.Constitution.CostBound.eval,
          WrelaCore.Constitution.AxisBound.eval, WrelaCore.Isa.Rv64.CostVec.total,
          WrelaCore.Core.Canonical.CanonStepBudget.toAxisBound,
          WrelaCore.Semantics.ceilDiv, canonicalDeploy, candidateCostBound]
    omega
  · intro kv hkv; cases hkv

theorem spec_non_vacuous :
  WrelaCore.Core.Canonical.NonVacuous canonicalBehavior :=
  mask_canon_non_vacuous
