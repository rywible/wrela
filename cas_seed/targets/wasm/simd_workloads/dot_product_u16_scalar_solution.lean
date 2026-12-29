import WrelaCore.Core.Canonical
import WrelaTargets.Isa.Wasm
import WrelaTargets.Isa.WasmTarget
import WrelaTargets.Isa.WasmSeqTarget
import WorkloadSpecs
import DotProductScalarFrameProof

open WrelaCore.Core.Canonical
open WrelaCore.Core.RelationalContract
open WrelaTargets.Isa.Wasm
open WrelaTargets.Isa.WasmTarget
open WrelaTargets.Isa.WasmSeqTarget
open WrelaTargets.Wasm.SimdWorkloads
open WrelaTargets.Wasm.SimdWorkloads.DotProductScalarFrame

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
  { checkerVersion := 1, target := "wasm_int", stepBudget := { linNum := 26, linDen := 1, logMul := 0, quadMul := 0, constVal := 64 }, maxEffects := 0, maxMemBytes := 2359296, memoryMode := WrelaCore.Core.Canonical.CanonMemoryMode.privateMem, extraConstraints := [] }

def candidateContract : WrelaTargets.Isa.WasmTarget.WasmAppContract :=
  { profile        := .wasm_int_private
    layout         := WrelaTargets.Isa.WasmTarget.standardPrivateLayout
    entryName      := "handle_frame"
    entrySig       := .i32PairToI32
    expectedDigest := some [0x44, 0x69, 0x83, 0xc6, 0xe4, 0xc3, 0x6f, 0x11, 0x96, 0xfa, 0xae, 0x92, 0x8a, 0x0e, 0x81, 0x86, 0x36, 0xae, 0xd2, 0x44, 0x4f, 0x1e, 0xac, 0xa0, 0x23, 0x08, 0xd6, 0xac, 0x84, 0x13, 0xd1, 0xb4]
    fuelLimit      := 2000
    costBound      := { alu := 1302, mem := 130, branch := 133, mulDiv := 64, call := 0 } }

def candidateBytes : List UInt8 :=
  [ 0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00, 0x01, 0x07, 0x01, 0x60, 0x02, 0x7f, 0x7f, 0x01
    , 0x7f, 0x03, 0x02, 0x01, 0x00, 0x05, 0x04, 0x01, 0x01, 0x24, 0x24, 0x07, 0x19, 0x02, 0x06, 0x6d
    , 0x65, 0x6d, 0x6f, 0x72, 0x79, 0x02, 0x00, 0x0c, 0x68, 0x61, 0x6e, 0x64, 0x6c, 0x65, 0x5f, 0x66
    , 0x72, 0x61, 0x6d, 0x65, 0x00, 0x00, 0x0a, 0x78, 0x01, 0x76, 0x02, 0x03, 0x7f, 0x01, 0x7e, 0x20
    , 0x00, 0x41, 0x00, 0x47, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x20, 0x01, 0x41, 0x08, 0x49, 0x04
    , 0x40, 0x41, 0x7e, 0x0f, 0x0b, 0x41, 0x80, 0xc0, 0x00, 0x28, 0x02, 0x00, 0x21, 0x02, 0x41, 0x84
    , 0xc0, 0x00, 0x21, 0x00, 0x41, 0x88, 0xc0, 0x00, 0x20, 0x02, 0x41, 0x01, 0x74, 0x6a, 0x21, 0x01
    , 0x02, 0x40, 0x03, 0x40, 0x20, 0x03, 0x20, 0x02, 0x4f, 0x0d, 0x01, 0x20, 0x03, 0x41, 0x01, 0x74
    , 0x21, 0x04, 0x20, 0x05, 0x20, 0x00, 0x20, 0x04, 0x6a, 0x33, 0x00, 0x00, 0x20, 0x01, 0x20, 0x04
    , 0x6a, 0x33, 0x00, 0x00, 0x7e, 0x7c, 0x21, 0x05, 0x20, 0x03, 0x41, 0x01, 0x6a, 0x21, 0x03, 0x0c
    , 0x00, 0x0b, 0x0b, 0x41, 0x80, 0x80, 0xc1, 0x00, 0x20, 0x05, 0x37, 0x03, 0x00, 0x41, 0x08, 0x0b ]

def candidateCostBound : WrelaCore.Constitution.CostBound :=
  { alu := { linNum := 20, linDen := 1, logMul := 0, quadMul := 0, constVal := 22 }, mem := { linNum := 2, linDen := 1, logMul := 0, quadMul := 0, constVal := 2 }, branch := { linNum := 2, linDen := 1, logMul := 0, quadMul := 0, constVal := 5 }, mulDiv := { linNum := 1, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } }

theorem candidate_bytes_exact :
  candidateBytes =
    [ 0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00, 0x01, 0x07, 0x01, 0x60, 0x02, 0x7f, 0x7f, 0x01
    , 0x7f, 0x03, 0x02, 0x01, 0x00, 0x05, 0x04, 0x01, 0x01, 0x24, 0x24, 0x07, 0x19, 0x02, 0x06, 0x6d
    , 0x65, 0x6d, 0x6f, 0x72, 0x79, 0x02, 0x00, 0x0c, 0x68, 0x61, 0x6e, 0x64, 0x6c, 0x65, 0x5f, 0x66
    , 0x72, 0x61, 0x6d, 0x65, 0x00, 0x00, 0x0a, 0x78, 0x01, 0x76, 0x02, 0x03, 0x7f, 0x01, 0x7e, 0x20
    , 0x00, 0x41, 0x00, 0x47, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b, 0x20, 0x01, 0x41, 0x08, 0x49, 0x04
    , 0x40, 0x41, 0x7e, 0x0f, 0x0b, 0x41, 0x80, 0xc0, 0x00, 0x28, 0x02, 0x00, 0x21, 0x02, 0x41, 0x84
    , 0xc0, 0x00, 0x21, 0x00, 0x41, 0x88, 0xc0, 0x00, 0x20, 0x02, 0x41, 0x01, 0x74, 0x6a, 0x21, 0x01
    , 0x02, 0x40, 0x03, 0x40, 0x20, 0x03, 0x20, 0x02, 0x4f, 0x0d, 0x01, 0x20, 0x03, 0x41, 0x01, 0x74
    , 0x21, 0x04, 0x20, 0x05, 0x20, 0x00, 0x20, 0x04, 0x6a, 0x33, 0x00, 0x00, 0x20, 0x01, 0x20, 0x04
    , 0x6a, 0x33, 0x00, 0x00, 0x7e, 0x7c, 0x21, 0x05, 0x20, 0x03, 0x41, 0x01, 0x6a, 0x21, 0x03, 0x0c
    , 0x00, 0x0b, 0x0b, 0x41, 0x80, 0x80, 0xc1, 0x00, 0x20, 0x05, 0x37, 0x03, 0x00, 0x41, 0x08, 0x0b ] := rfl

theorem candidate_cost_exact :
  candidateCostBound = { alu := { linNum := 20, linDen := 1, logMul := 0, quadMul := 0, constVal := 22 }, mem := { linNum := 2, linDen := 1, logMul := 0, quadMul := 0, constVal := 2 }, branch := { linNum := 2, linDen := 1, logMul := 0, quadMul := 0, constVal := 5 }, mulDiv := { linNum := 1, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } } := rfl

private theorem dot_scalar_bytes_eq : candidateBytes = dotScalarFrameBytes := by decide +kernel

private theorem dot_scalar_validate_ok :
    validatePrivateApp candidateContract candidateBytes (some [0x44, 0x69, 0x83, 0xc6, 0xe4, 0xc3, 0x6f, 0x11, 0x96, 0xfa, 0xae, 0x92, 0x8a, 0x0e, 0x81, 0x86, 0x36, 0xae, 0xd2, 0x44, 0x4f, 0x1e, 0xac, 0xa0, 0x23, 0x08, 0xd6, 0xac, 0x84, 0x13, 0xd1, 0xb4]) =
      .ok { mod := dotScalarFrameMod } := by
  unfold validatePrivateApp validatePrivateAppBody
  have hLay : candidateContract.layout.checkValid = true := by decide
  rw [hLay]; dsimp only
  rw [dot_scalar_bytes_eq, dotScalarFrameMod_decode_encode]; dsimp only; rw [dotScalarFrameMod_valid]
  rfl

theorem candidate_total_correct :
  WrelaTargets.Isa.WasmSeqTarget.TotalCorrectWasmSeqCanon canonicalBehavior canonicalDeploy candidateContract candidateBytes candidateCostBound 0 64 (some [0x44, 0x69, 0x83, 0xc6, 0xe4, 0xc3, 0x6f, 0x11, 0x96, 0xfa, 0xae, 0x92, 0x8a, 0x0e, 0x81, 0x86, 0x36, 0xae, 0xd2, 0x44, 0x4f, 0x1e, 0xac, 0xa0, 0x23, 0x08, 0xd6, 0xac, 0x84, 0x13, 0xd1, 0xb4]) := by
  refine ⟨[0x44, 0x69, 0x83, 0xc6, 0xe4, 0xc3, 0x6f, 0x11, 0x96, 0xfa, 0xae, 0x92, 0x8a, 0x0e, 0x81, 0x86, 0x36, 0xae, 0xd2, 0x44, 0x4f, 0x1e, 0xac, 0xa0, 0x23, 0x08, 0xd6, 0xac, 0x84, 0x13, 0xd1, 0xb4], rfl, rfl, rfl, { mod := dotScalarFrameMod }, dot_scalar_validate_ok, rfl, rfl, ?_, by omega, by decide, ?_, ?_, ?_, ?_, by decide, rfl, by decide, ?_, ?_⟩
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
    obtain ⟨finalMem, hExec, hFinSz, hOutBytes, hSec⟩ :=
      dotScalarFrame_exec_exact initMem a b entropyBytes hLen hLe haU16 hbU16 hSz hEnt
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
    have hCostLe : WasmCostVec.le
        { alu := 20 * a.length + 22, mem := 2 * a.length + 2, branch := 2 * a.length + 5, mulDiv := a.length, call := 0 }
        candidateContract.costBound := by
      simp only [WasmCostVec.le, candidateContract]; omega
    have hCostWithin : wasmCostWithinBound
        { alu := 20 * a.length + 22, mem := 2 * a.length + 2, branch := 2 * a.length + 5, mulDiv := a.length, call := 0 }
        candidateCostBound
        (wasmPureInputSize dotCanonPureSpec.params [.seq (a.map CanonVal.u64), .seq (b.map CanonVal.u64)]) := by
      rw [dot_canon_input_size a b hLen]
      simp [wasmCostWithinBound, wasmCostToCoreCostVec, WrelaCore.Isa.Rv64.CostVec.le,
            WrelaCore.Constitution.CostBound.eval, WrelaCore.Constitution.AxisBound.eval,
            WrelaCore.Semantics.ceilDiv, candidateCostBound]
      all_goals omega
    refine ⟨8#32, finalMem, _, .ok (.u64 (dotProductU16Spec a b)), hExec, hFinSz, hCostLe, hCostWithin,
            by decide, rfl, hDecOut, dot_canon_ensure_holds a b haU16 hbU16 hLen hLe, hSec⟩
  · intro argVals inputBytes entropyBytes mem1 mem2 hEnc _hInLen _hp1 hSz1 _hp2 hSz2 _hAgree hEnt hDom
    dsimp only
    intro ret1 f1 c1 ret2 f2 c2 hE1 hE2
    obtain ⟨a, b, hArgs, hLen, hLe, haU16, hbU16, hInEq⟩ :=
      unpack_dot_pure_args argVals inputBytes hEnc hDom
    subst hArgs hInEq
    obtain ⟨mf1, hExec1, _, hOut1, _⟩ :=
      dotScalarFrame_exec_exact mem1 a b entropyBytes hLen hLe haU16 hbU16 hSz1 hEnt
    obtain ⟨mf2, hExec2, _, hOut2, _⟩ :=
      dotScalarFrame_exec_exact mem2 a b entropyBytes hLen hLe haU16 hbU16 hSz2 hEnt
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
  WrelaTargets.Isa.WasmSeqTarget.WithinBudgetWasmSeqCanon canonicalBehavior canonicalDeploy candidateContract candidateCostBound 0 64 := by
  refine ⟨rfl, rfl, rfl, rfl, standardPrivateLayout_valid, by decide, ?_, by omega, by decide, by decide, by decide, trivial, ?_, ?_, ?_⟩
  · simp [candidateCostBound, WrelaCore.Constitution.CostBound.valid, WrelaCore.Constitution.AxisBound.valid]
  · simp [wasmCostWithinBound, wasmCostToCoreCostVec, WrelaCore.Isa.Rv64.CostVec.le,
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
