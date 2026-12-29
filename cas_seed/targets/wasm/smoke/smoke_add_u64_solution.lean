/-
  Zero-sorry 6-kernel `Solution.lean` for `cas_seed/targets/wasm/smoke/smoke_add_u64.wasm`
  directly proving `TotalCorrectWasmCanon`, `WithinBudgetWasmCanon`, and
  `WrelaCore.Core.Canonical.NonVacuous` against `canonicalBehavior` and `canonicalDeploy`.

  Soundness discipline:
    - ZERO `sorry`, ZERO custom `axiom`, ZERO `native_decide`, ZERO `bv_decide`.
-/
import WrelaCore.Core.Canonical
import WrelaTargets.Isa.WasmTarget

open WrelaCore.Core.RelationalContract
open WrelaCore.Core.Canonical
open WrelaTargets.Isa.Wasm
open WrelaTargets.Isa.WasmTarget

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

def candidateBytes : List UInt8 :=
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
  , 0x41, 0x08, 0x0b ]

def candidateCostBound : WrelaCore.Constitution.CostBound :=
  { alu := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 11 }
    mem := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 3 }
    branch := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 2 }
    mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } }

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
    , 0x41, 0x08, 0x0b ] := rfl

theorem candidate_cost_exact :
  candidateCostBound = { alu := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 11 }, mem := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 3 }, branch := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 2 }, mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } } := rfl

section SmokeAddProof

private def smokeSha256 : List UInt8 :=
  [ 0xfe, 0x77, 0x6c, 0x12, 0x72, 0x5e, 0xac, 0x8e
  , 0x9b, 0x32, 0x8d, 0x09, 0xf5, 0xbb, 0x90, 0x36
  , 0x31, 0x9e, 0x84, 0x76, 0x6e, 0x74, 0x3c, 0x8c
  , 0xf0, 0xbe, 0x25, 0xd3, 0x57, 0xa8, 0x1e, 0x18 ]

private def smokeMod : WasmModule :=
  { types := [{ params := [.i32, .i32], results := [.i32] }]
    funcs := [0]
    memory := some { minPages := 36, maxPages := 36 }
    exports :=
      [ { name := "memory", desc := .mem 0 }
      , { name := "handle_frame", desc := .func 0 } ]
    codes :=
      [ { locals := []
          body :=
            [ .local_get 0
            , .i32_const 0#32
            , .i32_ne
            , .if_ .empty [.i32_const 0xFFFFFFFF#32, .return_] none
            , .local_get 1
            , .i32_const 16#32
            , .i32_ne
            , .if_ .empty [.i32_const 0xFFFFFFFE#32, .return_] none
            , .i32_const 0x104000#32
            , .i32_const 0x002000#32
            , .i64_load { align := 3, offset := 0 }
            , .i32_const 0x002008#32
            , .i64_load { align := 3, offset := 0 }
            , .i64_add
            , .i64_store { align := 3, offset := 0 }
            , .i32_const 8#32 ] } ] }

private def smokeExactCost : WasmCostVec :=
  { alu := 11, mem := 3, branch := 2, mulDiv := 0, call := 0 }

private theorem smoke_bytes_eq_encode :
    candidateBytes = encodeModule smokeMod := by
  decide +kernel

private theorem smoke_mod_encodable : smokeMod.Encodable := by
  refine ⟨by decide, ?_, by decide, by decide, ?_, by decide, ?_, by decide, ?_,
          by decide +kernel, by decide, ?_, by decide⟩
  · intro ft hft; simp [smokeMod] at hft; subst hft; decide
  · intro f hf; simp [smokeMod] at hf; subst hf; decide
  · intro lim hlim; simp [smokeMod] at hlim; subst hlim; decide
  · intro e he
    simp [smokeMod] at he
    rcases he with rfl | rfl <;> exact ⟨by decide +kernel, by decide, by decide +kernel⟩
  · intro fb hfb
    simp [smokeMod] at hfb; subst hfb
    refine ⟨by decide, ?_, ?_, by decide⟩
    · intro d hd; simp at hd
    · simp only [InstrsEncodable, Instr.Encodable]
      exact ⟨by decide, trivial, trivial, ⟨trivial, trivial, trivial⟩,
             by decide, trivial, trivial, ⟨trivial, trivial, trivial⟩,
             trivial, trivial, ⟨by decide, by decide⟩,
             trivial, ⟨by decide, by decide⟩,
             trivial, ⟨by decide, by decide⟩,
             trivial, trivial⟩

private theorem smoke_decode_ok : decodeModule candidateBytes = .ok smokeMod := by
  rw [smoke_bytes_eq_encode]
  exact decodeModule_encodeModule smokeMod smoke_mod_encodable

private theorem smoke_validate_private_ok :
    validatePrivateApp candidateContract candidateBytes (some smokeSha256) =
      .ok { mod := smokeMod } := by
  unfold validatePrivateApp validatePrivateAppBody
  rw [smoke_decode_ok]
  rfl

private theorem dom_implies_no_overflow (wa wb : BitVec 64)
    (hdom : evalProp [] [("a", .u64 wa.toNat), ("b", .u64 wb.toNat)] []
      (.binOp .le (.var "a") (.binOp .sub (.u64Lit 18446744073709551615) (.var "b")))) :
    wa.toNat + wb.toNat < 2 ^ 64 := by
  have hb : 18446744073709551615 ≥ wb.toNat := by have := wb.isLt; omega
  have hmax : u64InRange 18446744073709551615 = true := by decide
  unfold evalProp at hdom
  simp [CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, envLookup, evalBinOp, hb, hmax, decide_eq_true_eq] at hdom
  omega

private theorem eval_add_ensure (wa wb : BitVec 64) (hno : wa.toNat + wb.toNat < 2 ^ 64) :
    evalProp [] [("result", .u64 (wa + wb).toNat), ("a", .u64 wa.toNat), ("b", .u64 wb.toNat)] []
      (.binOp .eq (.var "result") (.binOp .add (.var "a") (.var "b"))) := by
  have hsum : (wa + wb).toNat = wa.toNat + wb.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt hno]
  have hrange : u64InRange (wa.toNat + wb.toNat) = true := by
    unfold u64InRange; exact decide_eq_true hno
  unfold evalProp
  simp [CANON_EVAL_FUEL, WrelaCore.Core.Canonical.evalExpr, envLookup, evalBinOp, evalValEq, hrange, hsum]

private theorem prepared_loads (initMem : WasmMem) (a b : BitVec 64)
    (entropyBytes : List UInt8)
    (hsz : initMem.bytes.size = standardPrivateLayout.memBytes) :
    let m0 := preparePrivateMem standardPrivateLayout initMem [] (encodeU64LE a ++ encodeU64LE b) entropyBytes
    m0.loadBytesNat 0x002000 8 = .ok a.toNat ∧
    m0.loadBytesNat 0x002008 8 = .ok b.toNat := by
  intro m0
  have hmemEq : standardPrivateLayout.memBytes = 2359296 := rfl
  have hm0_w : m0 = writeBytes (writeBytes (writeBytes initMem 0x002000 (encodeU64LE a)) 0x002008 (encodeU64LE b))
      0x20A000 entropyBytes := by
    have hwb_append : ∀ (m : WasmMem) (base : Nat) (xs ys : List UInt8),
        writeBytes m base (xs ++ ys) = writeBytes (writeBytes m base xs) (base + xs.length) ys := by
      intro m base xs ys
      induction xs generalizing m base with
      | nil => simp [writeBytes]
      | cons x rest ih =>
        simp only [List.cons_append, List.length_cons, writeBytes]
        rw [ih]
        have hidx : base + 1 + rest.length = base + (rest.length + 1) := by omega
        rw [hidx]
    dsimp only [m0]
    unfold preparePrivateMem
    simp only [writeBytes, standardPrivateLayout]
    rw [hwb_append initMem 0x002000 (encodeU64LE a) (encodeU64LE b)]
    rfl
  let mA := writeBytes initMem 0x002000 (encodeU64LE a)
  let mAB := writeBytes mA 0x002008 (encodeU64LE b)
  have hmAsz : mA.bytes.size = 2359296 := by rw [writeBytes_size]; omega
  have hmABsz : mAB.bytes.size = 2359296 := by rw [writeBytes_size]; omega
  have hmEntSz : (writeBytes mAB 0x20A000 entropyBytes).bytes.size = 2359296 := by
    rw [writeBytes_size]; exact hmABsz
  have loadEq : ∀ (m1 m2 : WasmMem) (ea : Nat),
      ea + 8 ≤ m1.bytes.size → m2.bytes.size = m1.bytes.size →
      (∀ k, k < 8 → m1.bytes.getD (ea + k) 0 = m2.bytes.getD (ea + k) 0) →
      m1.loadBytesNat ea 8 = m2.loadBytesNat ea 8 := by
    intro m1 m2 ea hfit hszEq hpt
    rw [loadBytesNat_8 m1 ea hfit, loadBytesNat_8 m2 ea (by omega)]
    have p0 := hpt 0 (by decide); simp only [Nat.add_zero] at p0
    have p1 := hpt 1 (by decide)
    have p2 := hpt 2 (by decide)
    have p3 := hpt 3 (by decide)
    have p4 := hpt 4 (by decide)
    have p5 := hpt 5 (by decide)
    have p6 := hpt 6 (by decide)
    have p7 := hpt 7 (by decide)
    rw [p0, p1, p2, p3, p4, p5, p6, p7]
  constructor
  · rw [hm0_w]
    rw [loadEq (writeBytes mAB 0x20A000 entropyBytes) mA 0x002000 (by omega) (by omega)]
    · exact loadBytesNat_8_writeBytes_u64 initMem 0x002000 a (by omega)
    · intro k hk
      rw [writeBytes_getD_outside mAB 0x20A000 entropyBytes (0x002000 + k) (Or.inl (by omega))]
      exact writeBytes_getD_outside mA 0x002008 (encodeU64LE b) (0x002000 + k) (Or.inl (by omega))
  · rw [hm0_w]
    rw [loadEq (writeBytes mAB 0x20A000 entropyBytes) mAB 0x002008 (by omega) (by omega)]
    · exact loadBytesNat_8_writeBytes_u64 mA 0x002008 b (by omega)
    · intro k hk
      exact writeBytes_getD_outside mAB 0x20A000 entropyBytes (0x002008 + k) (Or.inl (by omega))

private theorem smoke_exec_exact (initMem : WasmMem) (a b : BitVec 64) (entropyBytes : List UInt8)
    (hsz : initMem.bytes.size = standardPrivateLayout.memBytes)
    (hent : entropyBytes.length ≤ standardPrivateLayout.entropyRegion.len) :
    let m0 := preparePrivateMem standardPrivateLayout initMem [] (encodeU64LE a ++ encodeU64LE b) entropyBytes
    ∃ finalMem,
      execModule smokeMod "handle_frame" [.i32 0#32, .i32 16#32] m0 32 =
        .ok [.i32 8#32] finalMem smokeExactCost ∧
      finalMem.bytes.size = standardPrivateLayout.memBytes ∧
      finalMem.pages = initMem.pages ∧
      readBytes finalMem standardPrivateLayout.outputRegion.base 8 = encodeU64LE (a + b) ∧
      readBytes finalMem standardPrivateLayout.secretRegion.base standardPrivateLayout.secretRegion.len =
        readBytes initMem standardPrivateLayout.secretRegion.base standardPrivateLayout.secretRegion.len := by
  intro m0
  have hm0sz : m0.bytes.size = standardPrivateLayout.memBytes := by
    rw [preparePrivateMem_size]; exact hsz
  have hmemEq : standardPrivateLayout.memBytes = 2359296 := rfl
  have ⟨hLoadA, hLoadB⟩ := prepared_loads initMem a b entropyBytes hsz
  have hStore := storeBytesNat_8_u64_readBytes m0 0x104000 (a + b) (by omega)
  rcases hStore with ⟨finalMem, hStoreOk, hFinalSz, hFinalPages, hOutRead, hStoreOutside⟩
  refine ⟨finalMem, ?_, by omega, ?_, hOutRead, ?_⟩
  · let tailAfterLoadA : List Instr :=
      [ .i32_const 0x002008#32
      , .i64_load { align := 3, offset := 0 }
      , .i64_add
      , .i64_store { align := 3, offset := 0 }
      , .i32_const 8#32 ]
    let tailAfterLoadB : List Instr :=
      [ .i64_add
      , .i64_store { align := 3, offset := 0 }
      , .i32_const 8#32 ]
    let tailAfterStore : List Instr := [.i32_const 8#32]
    let mkSt (mem : WasmMem) (cost : WasmCostVec) (vals : List Val) (rest : List Instr) : ExecState :=
      { mem := mem
        cost := cost
        frames := [{ locals := #[.i32 0#32, .i32 16#32]
                     resultArity := 1
                     labels := [{ kind := .func, arity := 1, resultArity := 1,
                                  vals := vals, rest := rest }] }] }
    have hPre :
        execModule smokeMod "handle_frame" [.i32 0#32, .i32 16#32] m0 32 =
          eraseObs (runWasmObsAux smokeMod 20
            (mkSt m0 { alu := 8, mem := 0, branch := 2, mulDiv := 0, call := 0 }
              [.i32 0x002000#32, .i32 0x104000#32]
              (.i64_load { align := 3, offset := 0 } :: tailAfterLoadA))
            [.branch false, .branch false]) := rfl
    rw [hPre]
    have hStepA :
        stepWasmObs smokeMod
          (mkSt m0 { alu := 8, mem := 0, branch := 2, mulDiv := 0, call := 0 }
            [.i32 0x002000#32, .i32 0x104000#32]
            (.i64_load { align := 3, offset := 0 } :: tailAfterLoadA)) =
          .cont (mkSt m0 { alu := 8, mem := 1, branch := 2, mulDiv := 0, call := 0 }
            [.i64 a, .i32 0x104000#32] tailAfterLoadA)
            [.memLoad 0x002000 8] := by
      change (match m0.loadBytesNat 0x002000 8 with
              | .ok raw =>
                StepOutcome.cont (mkSt m0 { alu := 8, mem := 1, branch := 2, mulDiv := 0, call := 0 }
                  [.i64 (BitVec.ofNat 64 raw), .i32 0x104000#32] tailAfterLoadA)
                  [.memLoad 0x002000 8]
              | .error tk =>
                StepOutcome.trap tk m0 { alu := 8, mem := 1, branch := 2, mulDiv := 0, call := 0 }
                  [.memLoad 0x002000 8, .trap tk]) = _
      rw [hLoadA]
      dsimp only
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    conv => lhs; arg 1; unfold runWasmObsAux
    rw [hStepA]
    dsimp only
    have hStepB :
        stepWasmObs smokeMod
          (mkSt m0 { alu := 9, mem := 1, branch := 2, mulDiv := 0, call := 0 }
            [.i32 0x002008#32, .i64 a, .i32 0x104000#32]
            (.i64_load { align := 3, offset := 0 } :: tailAfterLoadB)) =
          .cont (mkSt m0 { alu := 9, mem := 2, branch := 2, mulDiv := 0, call := 0 }
            [.i64 b, .i64 a, .i32 0x104000#32] tailAfterLoadB)
            [.memLoad 0x002008 8] := by
      change (match m0.loadBytesNat 0x002008 8 with
              | .ok raw =>
                StepOutcome.cont (mkSt m0 { alu := 9, mem := 2, branch := 2, mulDiv := 0, call := 0 }
                  [.i64 (BitVec.ofNat 64 raw), .i64 a, .i32 0x104000#32] tailAfterLoadB)
                  [.memLoad 0x002008 8]
              | .error tk =>
                StepOutcome.trap tk m0 { alu := 9, mem := 2, branch := 2, mulDiv := 0, call := 0 }
                  [.memLoad 0x002008 8, .trap tk]) = _
      rw [hLoadB]
      dsimp only
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have hAdvB :
        runWasmObsAux smokeMod 19
          (mkSt m0 { alu := 8, mem := 1, branch := 2, mulDiv := 0, call := 0 }
            [.i64 a, .i32 0x104000#32] tailAfterLoadA)
          ([WasmObsEvent.memLoad 0x002000 8].reverse ++ [.branch false, .branch false]) =
        runWasmObsAux smokeMod 18
          (mkSt m0 { alu := 9, mem := 1, branch := 2, mulDiv := 0, call := 0 }
            [.i32 0x002008#32, .i64 a, .i32 0x104000#32]
            (.i64_load { align := 3, offset := 0 } :: tailAfterLoadB))
          ([WasmObsEvent.memLoad 0x002000 8, .branch false, .branch false]) := rfl
    rw [hAdvB]
    conv => lhs; arg 1; unfold runWasmObsAux
    rw [hStepB]
    dsimp only
    have hAdvStore :
        runWasmObsAux smokeMod 17
          (mkSt m0 { alu := 9, mem := 2, branch := 2, mulDiv := 0, call := 0 }
            [.i64 b, .i64 a, .i32 0x104000#32] tailAfterLoadB)
          ([WasmObsEvent.memLoad 0x002008 8].reverse ++ [.memLoad 0x002000 8, .branch false, .branch false]) =
        runWasmObsAux smokeMod 16
          (mkSt m0 { alu := 10, mem := 2, branch := 2, mulDiv := 0, call := 0 }
            [.i64 (a + b), .i32 0x104000#32]
            (.i64_store { align := 3, offset := 0 } :: tailAfterStore))
          ([.memLoad 0x002008 8, .memLoad 0x002000 8, .branch false, .branch false]) := rfl
    rw [hAdvStore]
    have hStepStore :
        stepWasmObs smokeMod
          (mkSt m0 { alu := 10, mem := 2, branch := 2, mulDiv := 0, call := 0 }
            [.i64 (a + b), .i32 0x104000#32]
            (.i64_store { align := 3, offset := 0 } :: tailAfterStore)) =
          .cont (mkSt finalMem { alu := 10, mem := 3, branch := 2, mulDiv := 0, call := 0 }
            [] tailAfterStore)
            [.memStore 0x104000 8] := by
      change (match m0.storeBytesNat 0x104000 8 (a + b).toNat with
              | .ok m' =>
                StepOutcome.cont (mkSt m' { alu := 10, mem := 3, branch := 2, mulDiv := 0, call := 0 }
                  [] tailAfterStore)
                  [.memStore 0x104000 8]
              | .error tk =>
                StepOutcome.trap tk m0 { alu := 10, mem := 3, branch := 2, mulDiv := 0, call := 0 }
                  [.memStore 0x104000 8, .trap tk]) = _
      rw [hStoreOk]
    conv => lhs; arg 1; unfold runWasmObsAux
    rw [hStepStore]
    dsimp only
    rfl
  · rw [hFinalPages, preparePrivateMem_pages]
  · have hSec1 : readBytes finalMem standardPrivateLayout.secretRegion.base standardPrivateLayout.secretRegion.len =
        readBytes m0 standardPrivateLayout.secretRegion.base standardPrivateLayout.secretRegion.len := by
      apply readBytes_eq_of_pointwise
      intro k hk
      apply hStoreOutside
      right
      simp only [standardPrivateLayout] at hk ⊢
      omega
    rw [hSec1]
    have hinLen : (encodeU64LE a ++ encodeU64LE b).length ≤ standardPrivateLayout.inputRegion.len := by
      rw [List.length_append, encodeU64LE_length, encodeU64LE_length]; decide
    exact preparePrivateMem_preserves_secret standardPrivateLayout_valid initMem []
      (encodeU64LE a ++ encodeU64LE b) entropyBytes (by decide) hinLen hent

private theorem encodeWordsLE_two (a b : BitVec 64) :
    encodeWordsLE [a, b] = encodeU64LE a ++ encodeU64LE b := by
  simp [encodeWordsLE]

theorem candidate_total_correct :
  WrelaTargets.Isa.WasmTarget.TotalCorrectWasmCanon canonicalBehavior canonicalDeploy candidateContract candidateBytes candidateCostBound 1 1 (some [0xfe, 0x77, 0x6c, 0x12, 0x72, 0x5e, 0xac, 0x8e, 0x9b, 0x32, 0x8d, 0x09, 0xf5, 0xbb, 0x90, 0x36, 0x31, 0x9e, 0x84, 0x76, 0x6e, 0x74, 0x3c, 0x8c, 0xf0, 0xbe, 0x25, 0xd3, 0x57, 0xa8, 0x1e, 0x18]) := by
  refine ⟨smokeSha256, rfl, rfl, rfl, { mod := smokeMod }, smoke_validate_private_ok,
          rfl, rfl, ⟨by decide, by decide, by decide, by decide⟩, by decide, ?_, ?_, rfl, by decide, by decide, ?_, ?_⟩
  · intro kv hkv; cases hkv
  · intro param hp
    simp at hp
    rcases hp with rfl | rfl <;> rfl
  · intro argWords entropyBytes initMem hArgLen _ hSz hEnt argVals hDom
    cases argWords with
    | nil => simp at hArgLen
    | cons a rest1 =>
      cases rest1 with
      | nil => simp at hArgLen
      | cons b rest2 =>
        cases rest2 with
        | cons _ _ => simp at hArgLen
        | nil =>
          rcases hDom with ⟨_, pEnv, hpEnv, hdomProp⟩
          have hpEnvEq : pEnv = [("a", wordToCanonVal a), ("b", wordToCanonVal b)] := by
            simp [argVals, bindParams] at hpEnv
            exact hpEnv.symm
          subst hpEnvEq
          have hno : a.toNat + b.toNat < 2 ^ 64 := by
            apply dom_implies_no_overflow
            simpa [wordToCanonVal] using hdomProp
          have hlen16 : (encodeU64LE a ++ encodeU64LE b).length = 16 := rfl
          have hexec := smoke_exec_exact initMem a b entropyBytes hSz hEnt
          rcases hexec with ⟨finalMem, hRun, hFinalSz, _, hOut, hSec⟩
          refine ⟨8#32, finalMem, smokeExactCost, .ok (wordToCanonVal (a + b)), ?_, hFinalSz,
                  WasmCostVec.le_refl _, ⟨by decide, by decide, by decide, by decide⟩,
                  ⟨by decide, by decide, by decide, by decide⟩, by decide, by decide, ?_, ?_, hSec⟩
          · simpa [candidateContract, encodeWordsLE_two, hlen16] using hRun
          · change decodeWasmScalarOutcome 8#32
              (readBytes finalMem standardPrivateLayout.outputRegion.base 8) =
              some (.ok (wordToCanonVal (a + b)))
            unfold decodeWasmScalarOutcome
            simp only [show ¬ ((8#32 : BitVec 32).toInt < 0) by decide, ↓reduceIte]
            rw [hOut]
            have hd := decodeU64LE_encodeU64LE (a + b) []
            simp only [List.append_nil] at hd
            rw [hd]
          · refine ⟨rfl, rfl, rfl, [("a", wordToCanonVal a), ("b", wordToCanonVal b)], rfl, rfl, ?_⟩
            simpa [wordToCanonVal, envBind] using eval_add_ensure a b hno
  · intro argWords entropyBytes mem1 mem2 hArgLen _ hSz1 _ hSz2 _ hEnt _ _ _ _ _
    cases argWords with
    | nil => simp at hArgLen
    | cons a rest1 =>
      cases rest1 with
      | nil => simp at hArgLen
      | cons b rest2 =>
        cases rest2 with
        | cons _ _ => simp at hArgLen
        | nil =>
          intro ret1 f1 c1 ret2 f2 c2 hrun1 hrun2
          have hlen16 : (encodeU64LE a ++ encodeU64LE b).length = 16 := rfl
          have hex1 := smoke_exec_exact mem1 a b entropyBytes hSz1 hEnt
          rcases hex1 with ⟨f1', hRun1', _, _, hOut1, _⟩
          have hex2 := smoke_exec_exact mem2 a b entropyBytes hSz2 hEnt
          rcases hex2 with ⟨f2', hRun2', _, _, hOut2, _⟩
          change execModule smokeMod "handle_frame"
            [.i32 0#32, .i32 (BitVec.ofNat 32 (encodeWordsLE [a, b]).length)]
            (preparePrivateMem standardPrivateLayout mem1 [] (encodeWordsLE [a, b]) entropyBytes) 32 =
            .ok [.i32 ret1] f1 c1 at hrun1
          change execModule smokeMod "handle_frame"
            [.i32 0#32, .i32 (BitVec.ofNat 32 (encodeWordsLE [a, b]).length)]
            (preparePrivateMem standardPrivateLayout mem2 [] (encodeWordsLE [a, b]) entropyBytes) 32 =
            .ok [.i32 ret2] f2 c2 at hrun2
          rw [encodeWordsLE_two, hlen16] at hrun1 hrun2
          rw [hRun1'] at hrun1
          rw [hRun2'] at hrun2
          injection hrun1 with hr1 hf1 _
          injection hrun2 with hr2 hf2 _
          injection hr1 with hret1
          injection hr2 with hret2
          injection hret1 with hret1'
          injection hret2 with hret2'
          subst hret1'; subst hret2'; subst hf1; subst hf2
          refine ⟨rfl, ?_⟩
          unfold extractPublicReplyMem unpackFrameRet
          simp only [show ¬ ((8#32 : BitVec 32).toInt < 0) by decide, ↓reduceIte,
                     show ((8#32 : BitVec 32) &&& 0x00FFFFFF#32).toNat = 8 by decide,
                     show (BitVec.ushiftRight (8#32 : BitVec 32) 24).toNat = 0 by decide,
                     candidateContract]
          rw [hOut1, hOut2]
          rfl

theorem candidate_budget_ok :
  WrelaTargets.Isa.WasmTarget.WithinBudgetWasmCanon canonicalBehavior canonicalDeploy candidateContract candidateCostBound 1 1 := by
  refine ⟨rfl, rfl, rfl, rfl, standardPrivateLayout_valid, by decide,
          ⟨by decide, by decide, by decide, by decide⟩, by decide, by decide, by decide,
          trivial, ?_, ?_⟩
  · intro n hmin hmax
    have hn : n = 1 := by omega
    subst hn
    exact ⟨⟨by decide, by decide, by decide, by decide⟩, by decide⟩
  · intro kv hkv; cases hkv

theorem spec_non_vacuous :
  WrelaCore.Core.Canonical.NonVacuous canonicalBehavior := by
  refine ⟨⟨[], rfl⟩,
          ⟨[], ("add_u64", [.u64 7, .u64 35]), [], .u64 42, [],
            ⟨[], rfl, ReachableFrom.refl []⟩,
            ⟨rfl, [("a", .u64 7), ("b", .u64 35)], rfl, rfl⟩,
            ⟨rfl, [("a", .u64 7), ("b", .u64 35)], rfl, rfl⟩,
            ⟨rfl, rfl, rfl, [("a", .u64 7), ("b", .u64 35)], rfl, rfl, rfl⟩⟩,
          ?_⟩
  rintro ⟨s, i, _, hdom, hna⟩
  rcases hdom with ⟨hnm, pEnv, hp, _⟩
  exact False.elim (hna ⟨hnm, pEnv, hp, rfl⟩)

end SmokeAddProof
