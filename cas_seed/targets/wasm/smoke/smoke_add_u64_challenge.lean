import WrelaCore.Core.Canonical
import WrelaTargets.Isa.WasmTarget

def canonicalBehavior : WrelaCore.Core.Canonical.CanonBehavior :=
  WrelaCore.Core.Canonical.CanonBehavior.pure { name := "add_u64", params := [{ name := "a", ty := WrelaCore.Core.Canonical.CanonType.u64 }, { name := "b", ty := WrelaCore.Core.Canonical.CanonType.u64 }], retTy := WrelaCore.Core.Canonical.CanonType.u64, dom := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "a") (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.sub (WrelaCore.Core.Canonical.CanonExpr.u64Lit 18446744073709551615) (WrelaCore.Core.Canonical.CanonExpr.var "b"))), accept := (WrelaCore.Core.Canonical.CanonExpr.boolLit true), ensure := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "result") (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.var "a") (WrelaCore.Core.Canonical.CanonExpr.var "b"))), tie := WrelaCore.Core.Canonical.CanonTiePolicy.any }

def canonicalDeploy : WrelaCore.Core.Canonical.CanonDeploy :=
  { checkerVersion := 1, target := "wasm_int", stepBudget := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 64 }, maxEffects := 0, maxMemBytes := 2359296, memoryMode := WrelaCore.Core.Canonical.CanonMemoryMode.privateMem, extraConstraints := [] }

def candidateContract : WrelaTargets.Isa.WasmTarget.WasmAppContract :=
  { profile        := .wasm_int_private
    layout         := WrelaTargets.Isa.WasmTarget.standardPrivateLayout
    entryName      := "handle_frame"
    entrySig       := .i32PairToI32
    expectedDigest := some
      [ 0xfe, 0x77, 0x6c, 0x12, 0x72, 0x5e, 0xac, 0x8e
      , 0x9b, 0x32, 0x8d, 0x09, 0xf5, 0xbb, 0x90, 0x36
      , 0x31, 0x9e, 0x84, 0x76, 0x6e, 0x74, 0x3c, 0x8c
      , 0xf0, 0xbe, 0x25, 0xd3, 0x57, 0xa8, 0x1e, 0x18 ]
    fuelLimit      := 32
    costBound      := { alu := 11, mem := 3, branch := 2, mulDiv := 0, call := 0 } }

def candidateSpec : WrelaTargets.Isa.WasmTarget.WasmPrivateBehavior :=
  { InputDomain := fun stateBytes inputBytes _ =>
      stateBytes = [] ∧
      ∃ a b : BitVec 64,
        inputBytes =
          WrelaTargets.Isa.WasmTarget.encodeU64LE a ++
          WrelaTargets.Isa.WasmTarget.encodeU64LE b
    modeArg := fun _ _ => 0#32
    inLenArg := fun _ inputBytes => BitVec.ofNat 32 inputBytes.length
    ExpectedResult := fun _ inputBytes _ retVal postState outBytes effBytes =>
      ∀ a b : BitVec 64,
        inputBytes =
          WrelaTargets.Isa.WasmTarget.encodeU64LE a ++
          WrelaTargets.Isa.WasmTarget.encodeU64LE b →
        retVal = 8#32 ∧ postState = [] ∧
        outBytes = WrelaTargets.Isa.WasmTarget.encodeU64LE (a + b) ∧ effBytes = []
    SecretIsolationRequired := true }

def candidateBytes : List UInt8 := sorry

def candidateCostBound : WrelaCore.Constitution.CostBound := sorry

theorem candidate_bytes_exact :
  candidateBytes =
    [ 0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00
    , 0x01, 0x07, 0x01, 0x60, 0x02, 0x7f, 0x7f, 0x01, 0x7f
    , 0x03, 0x02, 0x01, 0x00
    , 0x05, 0x04, 0x01, 0x01, 0x24, 0x24
    , 0x07, 0x19, 0x02
    , 0x06, 0x6d, 0x65, 0x6d, 0x6f, 0x72, 0x79, 0x02, 0x00
    , 0x0c, 0x68, 0x61, 0x6e, 0x64, 0x6c, 0x65, 0x5f, 0x66, 0x72, 0x61, 0x6d, 0x65, 0x00, 0x00
    , 0x0a, 0x33, 0x01, 0x31, 0x00
    , 0x20, 0x00, 0x41, 0x00, 0x47, 0x04, 0x40, 0x41, 0x7f, 0x0f, 0x0b
    , 0x20, 0x01, 0x41, 0x10, 0x47, 0x04, 0x40, 0x41, 0x7e, 0x0f, 0x0b
    , 0x41, 0x80, 0x80, 0xc1, 0x00
    , 0x41, 0x80, 0xc0, 0x00, 0x29, 0x03, 0x00
    , 0x41, 0x88, 0xc0, 0x00, 0x29, 0x03, 0x00
    , 0x7c
    , 0x37, 0x03, 0x00
    , 0x41, 0x08, 0x0b ] := sorry

theorem candidate_cost_exact :
  candidateCostBound = { alu := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 11 }, mem := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 3 }, branch := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 2 }, mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } } := sorry

theorem candidate_total_correct :
  WrelaTargets.Isa.WasmTarget.TotalCorrectWasmPrivate candidateContract candidateSpec candidateBytes (some [0xfe, 0x77, 0x6c, 0x12, 0x72, 0x5e, 0xac, 0x8e, 0x9b, 0x32, 0x8d, 0x09, 0xf5, 0xbb, 0x90, 0x36, 0x31, 0x9e, 0x84, 0x76, 0x6e, 0x74, 0x3c, 0x8c, 0xf0, 0xbe, 0x25, 0xd3, 0x57, 0xa8, 0x1e, 0x18]) := sorry

theorem candidate_budget_ok :
  WrelaTargets.Isa.WasmTarget.WithinBudgetWasmPrivate candidateContract candidateSpec candidateBytes (some [0xfe, 0x77, 0x6c, 0x12, 0x72, 0x5e, 0xac, 0x8e, 0x9b, 0x32, 0x8d, 0x09, 0xf5, 0xbb, 0x90, 0x36, 0x31, 0x9e, 0x84, 0x76, 0x6e, 0x74, 0x3c, 0x8c, 0xf0, 0xbe, 0x25, 0xd3, 0x57, 0xa8, 0x1e, 0x18]) := sorry

theorem spec_non_vacuous :
  WrelaTargets.Isa.WasmTarget.NonVacuousWasmPrivate candidateContract candidateSpec := sorry
