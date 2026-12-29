import WrelaCore.Core.Canonical
import WrelaTargets.Isa.Wasm
import WrelaTargets.Isa.WasmTarget
import WrelaTargets.Isa.WasmSeqTarget
import WrelaTargets.Isa.WasmSimd
import WrelaTargets.Isa.WasmSimdTarget
import WorkloadSpecs
import DotProductScalarFrameProof
import DotProductSimdProof

open WrelaCore.Core.Canonical
open WrelaCore.Core.RelationalContract
open WrelaTargets.Isa.Wasm
open WrelaTargets.Isa.WasmTarget
open WrelaTargets.Isa.WasmSeqTarget
open WrelaTargets.Isa.WasmSimd
open WrelaTargets.Isa.WasmSimdTarget
open WrelaTargets.Wasm.SimdWorkloads
open WrelaTargets.Wasm.SimdWorkloads.DotProductScalarFrame
open WrelaTargets.Wasm.SimdWorkloads.DotProduct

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

def candidateBytes : List UInt8 :=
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
    , 0x80, 0x80, 0xc1, 0x00, 0x20, 0x05, 0x37, 0x03, 0x00, 0x41, 0x08, 0x0b ]

def candidateCostBound : WrelaCore.Constitution.CostBound :=
  { alu := { linNum := 17, linDen := 1, logMul := 0, quadMul := 0, constVal := 34 }, mem := { linNum := 2, linDen := 1, logMul := 0, quadMul := 0, constVal := 2 }, branch := { linNum := 1, linDen := 1, logMul := 0, quadMul := 0, constVal := 7 }, mulDiv := { linNum := 1, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } }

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
    , 0x80, 0x80, 0xc1, 0x00, 0x20, 0x05, 0x37, 0x03, 0x00, 0x41, 0x08, 0x0b ] := rfl

theorem candidate_cost_exact :
  candidateCostBound = { alu := { linNum := 17, linDen := 1, logMul := 0, quadMul := 0, constVal := 34 }, mem := { linNum := 2, linDen := 1, logMul := 0, quadMul := 0, constVal := 2 }, branch := { linNum := 1, linDen := 1, logMul := 0, quadMul := 0, constVal := 7 }, mulDiv := { linNum := 1, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } } := rfl

private theorem dot_simd_bytes_eq : candidateBytes = dotSimdFrameBytes := by decide +kernel

private theorem dot_simd_validate_ok :
    validatePrivateSimdApp candidateContract candidateBytes (some [0xf2, 0x30, 0x8d, 0x75, 0xfd, 0x05, 0x2a, 0x25, 0xbc, 0x05, 0xc9, 0xca, 0x67, 0x0b, 0xc1, 0x90, 0xab, 0xaf, 0x02, 0x5e, 0x97, 0x68, 0x09, 0x8e, 0x0c, 0x4e, 0xae, 0xe3, 0x7d, 0xd4, 0x2d, 0x94]) =
      .ok { mod := dotSimdFrameMod } := by
  unfold validatePrivateSimdApp validatePrivateSimdAppBody
  have hLay : candidateContract.layout.checkValid = true := by decide
  rw [hLay]; dsimp only
  rw [dot_simd_bytes_eq, dotSimdFrameMod_decode_encode]; dsimp only; rw [dotSimdFrameMod_valid]
  rfl

private theorem dot_simd_run_from_prepared (initMem : WasmMem) (a b : List Nat) (entropyBytes : List UInt8)
    (hlen : a.length = b.length) (hle : a.length ≤ 64)
    (haU16 : IsU16List a) (hbU16 : IsU16List b)
    (hSz : initMem.bytes.size = standardPrivateLayout.memBytes)
    (hEnt : entropyBytes.length ≤ standardPrivateLayout.entropyRegion.len) :
    let inputBytes :=
      encodeU32LE (BitVec.ofNat 32 a.length) ++ a.flatMap encodeU16LE ++
      encodeU32LE (BitVec.ofNat 32 a.length) ++ b.flatMap encodeU16LE
    let m0 := preparePrivateMem standardPrivateLayout initMem [] inputBytes entropyBytes
    ∃ finalMem cost,
      execSimdModule dotSimdFrameMod "handle_frame"
        [.i32 0#32, .i32 (BitVec.ofNat 32 inputBytes.length)] m0 2000 =
        .ok [.i32 8#32] finalMem cost ∧
      finalMem.bytes.size = standardPrivateLayout.memBytes ∧
      cost.le candidateContract.costBound ∧
      wasmSimdCostWithinBound cost candidateCostBound a.length ∧
      readBytes finalMem standardPrivateLayout.outputRegion.base 8 =
        encodeU64LE (BitVec.ofNat 64 (dotProductU16Spec a b)) ∧
      readBytes finalMem standardPrivateLayout.secretRegion.base standardPrivateLayout.secretRegion.len =
        readBytes initMem standardPrivateLayout.secretRegion.base standardPrivateLayout.secretRegion.len := by
  intro inputBytes m0
  have hmemEq : standardPrivateLayout.memBytes = 2359296 := rfl
  have hm0sz : m0.bytes.size = 2359296 := by rw [preparePrivateMem_size]; omega
  have hInLen : inputBytes.length = 8 + 4 * a.length := by
    dsimp only [inputBytes]
    simp only [List.length_append, flatMap_encodeU16LE_length,
               show (encodeU32LE (BitVec.ofNat 32 a.length)).length = 4 from rfl]
    omega
  have ⟨hLoadN, hLoadA, hLoadB⟩ := prepared_dot_loads initMem a b entropyBytes hlen hle haU16 hbU16 hSz
  obtain ⟨finalMem, hStoreOk, hFinSz, _, hOutRead, hStoreOutside⟩ :=
    storeBytesNat_8_u64_readBytes m0 0x104000 (BitVec.ofNat 64 (dotProductU16Spec a b)) (by omega)
  obtain ⟨cost, hExec, hAlu, hMem, hBr, hMul, hCall, hSimd⟩ :=
    dotSimdFrame_exec_exact m0 finalMem a b inputBytes.length hlen hle
      (by omega) (by omega) haU16 hbU16 hm0sz hLoadN hLoadA hLoadB hStoreOk
  have hSec : readBytes finalMem standardPrivateLayout.secretRegion.base standardPrivateLayout.secretRegion.len =
      readBytes initMem standardPrivateLayout.secretRegion.base standardPrivateLayout.secretRegion.len := by
    have hSecM0 : readBytes m0 standardPrivateLayout.secretRegion.base standardPrivateLayout.secretRegion.len =
        readBytes initMem standardPrivateLayout.secretRegion.base standardPrivateLayout.secretRegion.len :=
      preparePrivateMem_preserves_secret standardPrivateLayout_valid initMem [] inputBytes entropyBytes
        (by decide) (by rw [hInLen]; simp only [standardPrivateLayout]; omega) hEnt
    rw [← hSecM0]
    exact readBytes_eq_of_pointwise finalMem m0 standardPrivateLayout.secretRegion.base standardPrivateLayout.secretRegion.len
      (fun j _ => hStoreOutside _ (Or.inr (by simp only [standardPrivateLayout]; omega)))
  have hCostLe : cost.le candidateContract.costBound := by
    simp only [WasmSimdCostVec.le, candidateContract]
    split at hAlu <;> split at hAlu <;> split at hSimd <;> omega
  have hCostWithin : wasmSimdCostWithinBound cost candidateCostBound a.length := by
    simp [wasmSimdCostWithinBound, wasmSimdCostToCoreCostVec, WrelaCore.Isa.Rv64.CostVec.le,
          WrelaCore.Constitution.CostBound.eval, WrelaCore.Constitution.AxisBound.eval,
          WrelaCore.Semantics.ceilDiv, candidateCostBound]
    split at hAlu <;> split at hAlu <;> split at hSimd <;> omega
  exact ⟨finalMem, cost, hExec, by omega, hCostLe, hCostWithin, hOutRead, hSec⟩

theorem candidate_total_correct :
  WrelaTargets.Isa.WasmSimdTarget.TotalCorrectWasmSimdCanon canonicalBehavior canonicalDeploy candidateContract candidateBytes candidateCostBound 0 64 (some [0xf2, 0x30, 0x8d, 0x75, 0xfd, 0x05, 0x2a, 0x25, 0xbc, 0x05, 0xc9, 0xca, 0x67, 0x0b, 0xc1, 0x90, 0xab, 0xaf, 0x02, 0x5e, 0x97, 0x68, 0x09, 0x8e, 0x0c, 0x4e, 0xae, 0xe3, 0x7d, 0xd4, 0x2d, 0x94]) := by
  refine ⟨[0xf2, 0x30, 0x8d, 0x75, 0xfd, 0x05, 0x2a, 0x25, 0xbc, 0x05, 0xc9, 0xca, 0x67, 0x0b, 0xc1, 0x90, 0xab, 0xaf, 0x02, 0x5e, 0x97, 0x68, 0x09, 0x8e, 0x0c, 0x4e, 0xae, 0xe3, 0x7d, 0xd4, 0x2d, 0x94], rfl, rfl, rfl, { mod := dotSimdFrameMod }, dot_simd_validate_ok, rfl, rfl, ?_, by omega, by decide, ?_, ?_, ?_, ?_, by decide, rfl, by decide, ?_, ?_⟩
  · simp [candidateCostBound, WrelaCore.Constitution.CostBound.valid, WrelaCore.Constitution.AxisBound.valid]
  · intro kv hkv; cases hkv
  · intro pm hpm
    simp at hpm
    rcases hpm with rfl | rfl <;> rfl
  · rfl
  · intro pm hpm
    simp at hpm
    rcases hpm with rfl | rfl <;> rfl
  · intro argVals inputBytes entropyBytes initMem hEnc _hInLen _hPages hSz hEnt hDom
    obtain ⟨a, b, hArgs, hLen, hLe, haU16, hbU16, hInEq⟩ :=
      unpack_dot_pure_args argVals inputBytes hEnc hDom
    subst hArgs hInEq
    obtain ⟨finalMem, cost, hExec, hFinSz, hCostLe, hCostWithin, hOutBytes, hSec⟩ :=
      dot_simd_run_from_prepared initMem a b entropyBytes hLen hLe haU16 hbU16 hSz hEnt
    have hSumBound : dotProductU16Spec a b < 2 ^ 64 := by
      have hB := dotProductU16Spec_le_bound a b haU16 hbU16
      unfold U16_MAX at hB
      have hMin : min a.length b.length = a.length := by omega
      rw [hMin] at hB
      have hSq : a.length * (65535 * 65535) ≤ 64 * (65535 * 65535) := Nat.mul_le_mul_right _ hLe
      omega
    have hBvNat : (BitVec.ofNat 64 (dotProductU16Spec a b)).toNat = dotProductU16Spec a b := by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hSumBound]
    have hDecOut : decodeWasmSeqOutcome .u64 8#32 (readBytes finalMem standardPrivateLayout.outputRegion.base 8) =
        some (.ok (.u64 (dotProductU16Spec a b))) := by
      rw [hOutBytes]
      unfold decodeWasmSeqOutcome decodeWasmRetVal
      have hNotNeg : ¬ ((8#32 : BitVec 32).toInt < 0) := by decide
      simp only [hNotNeg, ↓reduceIte]
      have hDec := decodeU64LE_encodeU64LE (BitVec.ofNat 64 (dotProductU16Spec a b)) []
      simp only [List.append_nil] at hDec
      rw [hDec]; dsimp only; rw [hBvNat]
      rfl
    have hCostW : wasmSimdCostWithinBound cost candidateCostBound
        (wasmPureInputSize dotCanonPureSpec.params [.seq (a.map CanonVal.u64), .seq (b.map CanonVal.u64)]) := by
      rw [dot_canon_input_size a b hLen]; exact hCostWithin
    refine ⟨8#32, finalMem, cost, .ok (.u64 (dotProductU16Spec a b)), hExec, hFinSz, hCostLe, hCostW,
            by decide, rfl, hDecOut, dot_canon_ensure_holds a b haU16 hbU16 hLen hLe, hSec⟩
  · intro argVals inputBytes entropyBytes mem1 mem2 hEnc _hInLen _hp1 hSz1 _hp2 hSz2 _hAgree hEnt hDom
    dsimp only
    intro ret1 f1 c1 ret2 f2 c2 hE1 hE2
    obtain ⟨a, b, hArgs, hLen, hLe, haU16, hbU16, hInEq⟩ :=
      unpack_dot_pure_args argVals inputBytes hEnc hDom
    subst hArgs hInEq
    obtain ⟨mf1, _, hExec1, _, _, _, hOut1, _⟩ :=
      dot_simd_run_from_prepared mem1 a b entropyBytes hLen hLe haU16 hbU16 hSz1 hEnt
    obtain ⟨mf2, _, hExec2, _, _, _, hOut2, _⟩ :=
      dot_simd_run_from_prepared mem2 a b entropyBytes hLen hLe haU16 hbU16 hSz2 hEnt
    dsimp only [candidateContract] at hE1 hE2
    rw [hExec1] at hE1; rw [hExec2] at hE2
    injection hE1 with hV1 hF1 _; injection hV1 with hR1 _; injection hR1 with hr1
    injection hE2 with hV2 hF2 _; injection hV2 with hR2 _; injection hR2 with hr2
    subst hr1 hr2 hF1 hF2
    refine ⟨rfl, ?_⟩
    have hup8 : unpackFrameRet 8#32 = (0#32, 8, 0) := by decide
    rw [hup8]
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
  dot_canon_non_vacuous
