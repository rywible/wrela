import WrelaCore.Core.Canonical
import WrelaTargets.Isa.Wasm
import WrelaTargets.Isa.WasmTarget
import WrelaTargets.Isa.WasmSeqTarget
import WorkloadSpecs
import FeatureMaskBatchScalarFrameProof

open WrelaCore.Core.Canonical
open WrelaCore.Core.RelationalContract
open WrelaTargets.Isa.Wasm
open WrelaTargets.Isa.WasmTarget
open WrelaTargets.Isa.WasmSeqTarget
open WrelaTargets.Wasm.SimdWorkloads
open WrelaTargets.Wasm.SimdWorkloads.FeatureMaskBatchScalarFrame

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

def candidateBytes : List UInt8 :=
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
    , 0x20, 0x02, 0x41, 0x04, 0x6a, 0x0b ]

def candidateCostBound : WrelaCore.Constitution.CostBound :=
  { alu := { linNum := 26, linDen := 1, logMul := 0, quadMul := 0, constVal := 26 }, mem := { linNum := 2, linDen := 1, logMul := 0, quadMul := 0, constVal := 3 }, branch := { linNum := 2, linDen := 1, logMul := 0, quadMul := 0, constVal := 5 }, mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } }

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
    , 0x20, 0x02, 0x41, 0x04, 0x6a, 0x0b ] := rfl

theorem candidate_cost_exact :
  candidateCostBound = { alu := { linNum := 26, linDen := 1, logMul := 0, quadMul := 0, constVal := 26 }, mem := { linNum := 2, linDen := 1, logMul := 0, quadMul := 0, constVal := 3 }, branch := { linNum := 2, linDen := 1, logMul := 0, quadMul := 0, constVal := 5 }, mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } } := rfl

private theorem mask_scalar_bytes_eq : candidateBytes = maskScalarFrameBytes := by decide +kernel

private theorem mask_scalar_validate_ok :
    validatePrivateApp candidateContract candidateBytes (some [0xc3, 0x98, 0x6f, 0x67, 0xfd, 0x93, 0x0a, 0x2f, 0xa7, 0xbe, 0x10, 0x79, 0x75, 0xff, 0x90, 0x4f, 0xe0, 0x86, 0x3b, 0x91, 0xc3, 0x0a, 0x77, 0x13, 0x0d, 0xd9, 0x7a, 0xb8, 0x1b, 0xbc, 0x75, 0x3e]) =
      .ok { mod := maskScalarFrameMod } := by
  unfold validatePrivateApp validatePrivateAppBody
  have hLay : candidateContract.layout.checkValid = true := by decide
  rw [hLay]; dsimp only
  rw [mask_scalar_bytes_eq, maskScalarFrameMod_decode_encode]; dsimp only; rw [maskScalarFrameMod_valid]
  rfl

private theorem mask_unpack_ret (n : Nat) (hn : n ≤ 64) :
    unpackFrameRet (BitVec.ofNat 32 (n + 4)) = (0#32, n + 4, 0) := by
  have hfin : ∀ k : Fin 65, unpackFrameRet (BitVec.ofNat 32 (k.val + 4)) = (0#32, k.val + 4, 0) := by
    decide
  exact hfin ⟨n, by omega⟩

private theorem mask_decode_outcome (req : List UInt32) (avail : UInt32) (hle : req.length ≤ 64)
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

theorem candidate_total_correct :
  WrelaTargets.Isa.WasmSeqTarget.TotalCorrectWasmSeqCanon canonicalBehavior canonicalDeploy candidateContract candidateBytes candidateCostBound 0 64 (some [0xc3, 0x98, 0x6f, 0x67, 0xfd, 0x93, 0x0a, 0x2f, 0xa7, 0xbe, 0x10, 0x79, 0x75, 0xff, 0x90, 0x4f, 0xe0, 0x86, 0x3b, 0x91, 0xc3, 0x0a, 0x77, 0x13, 0x0d, 0xd9, 0x7a, 0xb8, 0x1b, 0xbc, 0x75, 0x3e]) := by
  refine ⟨[0xc3, 0x98, 0x6f, 0x67, 0xfd, 0x93, 0x0a, 0x2f, 0xa7, 0xbe, 0x10, 0x79, 0x75, 0xff, 0x90, 0x4f, 0xe0, 0x86, 0x3b, 0x91, 0xc3, 0x0a, 0x77, 0x13, 0x0d, 0xd9, 0x7a, 0xb8, 0x1b, 0xbc, 0x75, 0x3e], rfl, rfl, rfl, { mod := maskScalarFrameMod }, mask_scalar_validate_ok, rfl, rfl, ?_, by omega, by decide, ?_, ?_, ?_, ?_, by decide, rfl, by decide, ?_, ?_⟩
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
      maskScalarFrame_exec_exact initMem req avail entropyBytes hLe hSz hEnt
    have hCostLe : WasmCostVec.le
        { alu := 26 * req.length + 26, mem := 2 * req.length + 3, branch := 2 * req.length + 5, mulDiv := 0, call := 0 }
        candidateContract.costBound := by
      simp only [WasmCostVec.le, candidateContract]; omega
    have hCostWithin : wasmCostWithinBound
        { alu := 26 * req.length + 26, mem := 2 * req.length + 3, branch := 2 * req.length + 5, mulDiv := 0, call := 0 }
        candidateCostBound
        (wasmPureInputSize maskCanonPureSpec.params [.seq (req.map (fun r => CanonVal.u64 r.toNat)), .u64 avail.toNat]) := by
      rw [mask_canon_input_size req avail]
      simp [wasmCostWithinBound, wasmCostToCoreCostVec, WrelaCore.Isa.Rv64.CostVec.le,
            WrelaCore.Constitution.CostBound.eval, WrelaCore.Constitution.AxisBound.eval,
            WrelaCore.Semantics.ceilDiv, candidateCostBound]
      all_goals omega
    refine ⟨BitVec.ofNat 32 (req.length + 4), finalMem, _,
            .ok (.seq ((featureMaskBatchSpec req avail).map (fun b => CanonVal.u64 b.toNat))),
            hExec, hFinSz, hCostLe, hCostWithin, ?_⟩
    rw [mask_unpack_ret req.length hLe]
    refine ⟨by dsimp only [candidateContract, standardPrivateLayout]; omega, rfl,
            mask_decode_outcome req avail hLe _ hOutBytes,
            mask_canon_ensure_holds req avail hLe, hSec⟩
  · intro argVals inputBytes entropyBytes mem1 mem2 hEnc _hInLen _hp1 hSz1 _hp2 hSz2 _hAgree hEnt _hDom
    dsimp only
    intro ret1 f1 c1 ret2 f2 c2 hE1 hE2
    obtain ⟨req, avail, hArgs, hLe, hInEq⟩ := unpack_mask_pure_args argVals inputBytes hEnc
    subst hArgs hInEq
    obtain ⟨mf1, hExec1, _, hOut1, _⟩ :=
      maskScalarFrame_exec_exact mem1 req avail entropyBytes hLe hSz1 hEnt
    obtain ⟨mf2, hExec2, _, hOut2, _⟩ :=
      maskScalarFrame_exec_exact mem2 req avail entropyBytes hLe hSz2 hEnt
    dsimp only [candidateContract] at hE1 hE2
    rw [hExec1] at hE1; rw [hExec2] at hE2
    injection hE1 with hV1 hF1 _; injection hV1 with hR1 _; injection hR1 with hr1
    injection hE2 with hV2 hF2 _; injection hV2 with hR2 _; injection hR2 with hr2
    subst hr1 hr2 hF1 hF2
    refine ⟨rfl, ?_⟩
    rw [mask_unpack_ret req.length hLe]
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
  mask_canon_non_vacuous
