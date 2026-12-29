/-
  SmokeProof.lean: Zero-sorry Lean proof for `cas_seed/targets/wasm/smoke/smoke_add_u64.wasm`.

  Binds the EXACT 107 raw bytes of `smoke_add_u64.wasm` (compiled by `wat2wasm 1.0.34`,
  SHA-256 `fe776c12725eac8e9b328d09f5bb9036319e84766e743c8cf0be25d357a81e18`) and proves:
    1. `Wasm.decodeModule smokeAddU64Bytes = .ok smokeAddU64Module`
    2. `Wasm.validateModule smokeAddU64Module = .ok { mod := smokeAddU64Module }`
    3. `validatePrivateApp smokeAddU64Contract smokeAddU64Bytes (some smokeAddU64Sha256)`
    4. `TotalCorrectWasmPrivate` universally over ALL `(a, b : BitVec 64)`, ALL bounded
       entropy frames, and ALL initial memories (including secret-region preservation &
       two-run secret noninterference)
    5. `WithinBudgetWasmPrivate` with exact tight cost `{ alu := 11, mem := 3, branch := 2 }`
    6. `NonVacuousWasmPrivate` with two distinct valid witness inputs.

  Soundness discipline:
    - ZERO `sorry`, ZERO custom `axiom`, ZERO `native_decide`, ZERO `bv_decide`.
-/
import WrelaTargets.Isa.WasmTarget

namespace WrelaSmoke.AddU64

open WrelaTargets.Isa.Wasm
open WrelaTargets.Isa.WasmTarget

/-- Exact 107 raw bytes of `cas_seed/targets/wasm/smoke/smoke_add_u64.wasm`. -/
def smokeAddU64Bytes : List UInt8 :=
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

/-- Exact SHA-256 digest of `smoke_add_u64.wasm`:
    `fe776c12725eac8e9b328d09f5bb9036319e84766e743c8cf0be25d357a81e18`. -/
def smokeAddU64Sha256 : List UInt8 :=
  [ 0xfe, 0x77, 0x6c, 0x12, 0x72, 0x5e, 0xac, 0x8e
  , 0x9b, 0x32, 0x8d, 0x09, 0xf5, 0xbb, 0x90, 0x36
  , 0x31, 0x9e, 0x84, 0x76, 0x6e, 0x74, 0x3c, 0x8c
  , 0xf0, 0xbe, 0x25, 0xd3, 0x57, 0xa8, 0x1e, 0x18 ]

/-- Decoded `WasmModule` AST of `smoke_add_u64.wasm`. -/
def smokeAddU64Module : WasmModule :=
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

/-- Exact tight cost vector of `smoke_add_u64.wasm` on valid `(mode=0, in_len=16)` inputs. -/
def smokeAddU64ExactCost : WasmCostVec :=
  { alu := 11, mem := 3, branch := 2, mulDiv := 0, call := 0 }

/-- Designated private-ABI application contract for `smoke_add_u64.wasm`. -/
def smokeAddU64Contract : WasmAppContract :=
  { profile        := .wasm_int_private
    layout         := standardPrivateLayout
    entryName      := "handle_frame"
    entrySig       := .i32PairToI32
    expectedDigest := some smokeAddU64Sha256
    fuelLimit      := 32
    costBound      := smokeAddU64ExactCost }

/-- Behavioral specification: pure addition of two little-endian `u64` inputs in `inputRegion`
    writing their wrapping 64-bit sum to `outputRegion`, preserving `secretRegion`. -/
def smokeAddU64Spec : WasmPrivateBehavior :=
  { InputDomain := fun stateBytes inputBytes _ =>
      stateBytes = [] ∧ ∃ a b : BitVec 64, inputBytes = encodeU64LE a ++ encodeU64LE b
    modeArg := fun _ _ => 0#32
    inLenArg := fun _ inputBytes => BitVec.ofNat 32 inputBytes.length
    ExpectedResult := fun _ inputBytes _ retVal postState outBytes effBytes =>
      ∀ a b : BitVec 64, inputBytes = encodeU64LE a ++ encodeU64LE b →
        retVal = 8#32 ∧ postState = [] ∧ outBytes = encodeU64LE (a + b) ∧ effBytes = []
    SecretIsolationRequired := true }

theorem smoke_bytes_len : smokeAddU64Bytes.length = 107 := rfl

theorem smoke_sha256_len : smokeAddU64Sha256.length = 32 := rfl

theorem smoke_bytes_eq_encode :
    smokeAddU64Bytes = encodeModule smokeAddU64Module := by
  decide +kernel

theorem smoke_module_encodable : smokeAddU64Module.Encodable := by
  refine ⟨by decide, ?_, by decide, by decide, ?_, by decide, ?_, by decide, ?_,
          by decide +kernel, by decide, ?_, by decide⟩
  · intro ft hft; simp [smokeAddU64Module] at hft; subst hft; decide
  · intro f hf; simp [smokeAddU64Module] at hf; subst hf; decide
  · intro lim hlim; simp [smokeAddU64Module] at hlim; subst hlim; decide
  · intro e he
    simp [smokeAddU64Module] at he
    rcases he with rfl | rfl <;> exact ⟨by decide +kernel, by decide, by decide +kernel⟩
  · intro fb hfb
    simp [smokeAddU64Module] at hfb; subst hfb
    refine ⟨by decide, ?_, ?_, by decide⟩
    · intro d hd; simp at hd
    · simp only [InstrsEncodable, Instr.Encodable]
      exact ⟨by decide, trivial, trivial, ⟨trivial, trivial, trivial⟩,
             by decide, trivial, trivial, ⟨trivial, trivial, trivial⟩,
             trivial, trivial, ⟨by decide, by decide⟩,
             trivial, ⟨by decide, by decide⟩,
             trivial, ⟨by decide, by decide⟩,
             trivial, trivial⟩

theorem smoke_decode_ok :
    decodeModule smokeAddU64Bytes = .ok smokeAddU64Module := by
  rw [smoke_bytes_eq_encode]
  exact decodeModule_encodeModule smokeAddU64Module smoke_module_encodable

theorem smoke_validate_ok :
    validateModule smokeAddU64Module = .ok { mod := smokeAddU64Module } := rfl

theorem smoke_validate_private_app_ok :
    validatePrivateApp smokeAddU64Contract smokeAddU64Bytes (some smokeAddU64Sha256) =
      .ok { mod := smokeAddU64Module } := by
  unfold validatePrivateApp validatePrivateAppBody
  rw [smoke_decode_ok]
  dsimp only
  rw [smoke_validate_ok]
  rfl

/-- Helper lemma: writing `encodeU64LE a ++ encodeU64LE b` into `inputRegion` followed by
    writing `entropyBytes` into `entropyRegion` makes `loadBytesNat` at `0x2000` return `a.toNat`
    and at `0x2008` return `b.toNat`. -/
private theorem prepared_smoke_loads (initMem : WasmMem) (a b : BitVec 64)
    (entropyBytes : List UInt8)
    (hsz : initMem.bytes.size = standardPrivateLayout.memBytes)
    (_hent : entropyBytes.length ≤ standardPrivateLayout.entropyRegion.len) :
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

/-- Symbolic exact execution theorem for `smoke_add_u64.wasm` over ALL `a, b : BitVec 64`,
    ALL bounded entropy frames, and ALL initial memories of size `standardPrivateLayout.memBytes`. -/
theorem smoke_exec_exact (initMem : WasmMem) (a b : BitVec 64) (entropyBytes : List UInt8)
    (hsz : initMem.bytes.size = standardPrivateLayout.memBytes)
    (hent : entropyBytes.length ≤ standardPrivateLayout.entropyRegion.len) :
    let m0 := preparePrivateMem standardPrivateLayout initMem [] (encodeU64LE a ++ encodeU64LE b) entropyBytes
    ∃ finalMem,
      execModule smokeAddU64Module "handle_frame" [.i32 0#32, .i32 16#32] m0 32 =
        .ok [.i32 8#32] finalMem smokeAddU64ExactCost ∧
      finalMem.bytes.size = standardPrivateLayout.memBytes ∧
      finalMem.pages = initMem.pages ∧
      readBytes finalMem standardPrivateLayout.outputRegion.base 8 = encodeU64LE (a + b) ∧
      readBytes finalMem standardPrivateLayout.secretRegion.base standardPrivateLayout.secretRegion.len =
        readBytes initMem standardPrivateLayout.secretRegion.base standardPrivateLayout.secretRegion.len := by
  intro m0
  have hm0sz : m0.bytes.size = standardPrivateLayout.memBytes := by
    rw [preparePrivateMem_size]; exact hsz
  have hmemEq : standardPrivateLayout.memBytes = 2359296 := rfl
  have ⟨hLoadA, hLoadB⟩ := prepared_smoke_loads initMem a b entropyBytes hsz hent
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
        execModule smokeAddU64Module "handle_frame" [.i32 0#32, .i32 16#32] m0 32 =
          eraseObs (runWasmObsAux smokeAddU64Module 20
            (mkSt m0 { alu := 8, mem := 0, branch := 2, mulDiv := 0, call := 0 }
              [.i32 0x002000#32, .i32 0x104000#32]
              (.i64_load { align := 3, offset := 0 } :: tailAfterLoadA))
            [.branch false, .branch false]) := rfl
    rw [hPre]
    have hStepA :
        stepWasmObs smokeAddU64Module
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
        stepWasmObs smokeAddU64Module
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
        runWasmObsAux smokeAddU64Module 19
          (mkSt m0 { alu := 8, mem := 1, branch := 2, mulDiv := 0, call := 0 }
            [.i64 a, .i32 0x104000#32] tailAfterLoadA)
          ([WasmObsEvent.memLoad 0x002000 8].reverse ++ [.branch false, .branch false]) =
        runWasmObsAux smokeAddU64Module 18
          (mkSt m0 { alu := 9, mem := 1, branch := 2, mulDiv := 0, call := 0 }
            [.i32 0x002008#32, .i64 a, .i32 0x104000#32]
            (.i64_load { align := 3, offset := 0 } :: tailAfterLoadB))
          ([WasmObsEvent.memLoad 0x002000 8, .branch false, .branch false]) := rfl
    rw [hAdvB]
    conv => lhs; arg 1; unfold runWasmObsAux
    rw [hStepB]
    dsimp only
    have hAdvStore :
        runWasmObsAux smokeAddU64Module 17
          (mkSt m0 { alu := 9, mem := 2, branch := 2, mulDiv := 0, call := 0 }
            [.i64 b, .i64 a, .i32 0x104000#32] tailAfterLoadB)
          ([WasmObsEvent.memLoad 0x002008 8].reverse ++ [.memLoad 0x002000 8, .branch false, .branch false]) =
        runWasmObsAux smokeAddU64Module 16
          (mkSt m0 { alu := 10, mem := 2, branch := 2, mulDiv := 0, call := 0 }
            [.i64 (a + b), .i32 0x104000#32]
            (.i64_store { align := 3, offset := 0 } :: tailAfterStore))
          ([.memLoad 0x002008 8, .memLoad 0x002000 8, .branch false, .branch false]) := rfl
    rw [hAdvStore]
    have hStepStore :
        stepWasmObs smokeAddU64Module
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

/-- Helper: injectivity of `encodeU64LE a ++ encodeU64LE b`. -/
private theorem encodeU64LE_pair_inj {a1 b1 a2 b2 : BitVec 64}
    (h : encodeU64LE a1 ++ encodeU64LE b1 = encodeU64LE a2 ++ encodeU64LE b2) :
    a1 = a2 ∧ b1 = b2 := by
  have hd1 := congrArg decodeU64LE h
  rw [decodeU64LE_encodeU64LE a1 (encodeU64LE b1), decodeU64LE_encodeU64LE a2 (encodeU64LE b2)] at hd1
  injection hd1 with hPair
  injection hPair with ha hbBytes
  have hd2 := congrArg (fun bs => decodeU64LE (bs ++ [])) hbBytes
  rw [decodeU64LE_encodeU64LE b1 [], decodeU64LE_encodeU64LE b2 []] at hd2
  injection hd2 with hPair2
  injection hPair2 with hb _
  exact ⟨ha, hb⟩

/-- **Theorem (`smoke_total_correct`)**: `smoke_add_u64.wasm` satisfies `TotalCorrectWasmPrivate`
    universally over all `2^128` pairs `(a, b : BitVec 64)`, all bounded entropy frames, and
    all initial linear memories (including secret-region isolation and two-run noninterference). -/
theorem smoke_total_correct :
    TotalCorrectWasmPrivate smokeAddU64Contract smokeAddU64Spec smokeAddU64Bytes (some smokeAddU64Sha256) := by
  refine ⟨{ mod := smokeAddU64Module }, smoke_validate_private_app_ok, ?_, ?_⟩
  · intro stateBytes inputBytes entropyBytes initMem _ hsz _ _ hent ⟨hst, a, b, hin⟩
    subst hst; subst hin
    have hlen16 : (encodeU64LE a ++ encodeU64LE b).length = 16 := rfl
    have hexec := smoke_exec_exact initMem a b entropyBytes hsz hent
    rcases hexec with ⟨finalMem, hRun, hFinalSz, _, hOut, hSec⟩
    refine ⟨8#32, finalMem, smokeAddU64ExactCost, ?_, hFinalSz, ?_, ?_, ?_, ?_⟩
    · simpa [smokeAddU64Contract, smokeAddU64Spec, hlen16] using hRun
    · decide
    · decide
    · intro a' b' heq
      rcases encodeU64LE_pair_inj heq with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl, hOut, rfl⟩
    · intro _
      exact hSec
  · intro _ stateBytes inputBytes entropyBytes mem1 mem2 _ hsz1 _ hsz2 _ _ _ hent ⟨hst, a, b, hin⟩
    subst hst; subst hin
    intro m1 m2 ret1 f1 c1 ret2 f2 c2 hrun1 hrun2
    have hlen16 : (encodeU64LE a ++ encodeU64LE b).length = 16 := rfl
    have hex1 := smoke_exec_exact mem1 a b entropyBytes hsz1 hent
    rcases hex1 with ⟨f1', hRun1', _, _, hOut1, _⟩
    have hex2 := smoke_exec_exact mem2 a b entropyBytes hsz2 hent
    rcases hex2 with ⟨f2', hRun2', _, _, hOut2, _⟩
    change execModule smokeAddU64Module "handle_frame"
      [.i32 0#32, .i32 (BitVec.ofNat 32 (encodeU64LE a ++ encodeU64LE b).length)]
      (preparePrivateMem standardPrivateLayout mem1 [] (encodeU64LE a ++ encodeU64LE b) entropyBytes) 32 =
      .ok [.i32 ret1] f1 c1 at hrun1
    change execModule smokeAddU64Module "handle_frame"
      [.i32 0#32, .i32 (BitVec.ofNat 32 (encodeU64LE a ++ encodeU64LE b).length)]
      (preparePrivateMem standardPrivateLayout mem2 [] (encodeU64LE a ++ encodeU64LE b) entropyBytes) 32 =
      .ok [.i32 ret2] f2 c2 at hrun2
    rw [hlen16] at hrun1 hrun2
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
               List.length_nil, smokeAddU64Contract]
    rw [hOut1, hOut2]
    rfl

/-- **Theorem (`smoke_within_budget`)**: `smoke_add_u64.wasm` terminates within `fuelLimit = 32`
    and exact tight cost `{ alu := 11, mem := 3, branch := 2, mulDiv := 0, call := 0 }`. -/
theorem smoke_within_budget :
    WithinBudgetWasmPrivate smokeAddU64Contract smokeAddU64Spec smokeAddU64Bytes (some smokeAddU64Sha256) := by
  refine ⟨{ mod := smokeAddU64Module }, smoke_validate_private_app_ok, ?_⟩
  intro stateBytes inputBytes entropyBytes initMem _ hsz _ _ hent ⟨hst, a, b, hin⟩
  subst hst; subst hin
  have hlen16 : (encodeU64LE a ++ encodeU64LE b).length = 16 := rfl
  have hexec := smoke_exec_exact initMem a b entropyBytes hsz hent
  rcases hexec with ⟨finalMem, hRun, _, _, _, _⟩
  refine ⟨8#32, finalMem, smokeAddU64ExactCost, ?_, WasmCostVec.le_refl _⟩
  simpa [smokeAddU64Contract, smokeAddU64Spec, hlen16] using hRun

/-- **Theorem (`smoke_non_vacuous`)**: `smokeAddU64Spec` is strictly non-vacuous with
    distinct concrete input/output witnesses (`(7, 35) -> 42` and `(0xFFFFFFFFFFFFFFFF, 1) -> 0`). -/
theorem smoke_non_vacuous :
    NonVacuousWasmPrivate smokeAddU64Contract smokeAddU64Spec := by
  refine ⟨standardPrivateLayout_valid,
          [], encodeU64LE 7#64 ++ encodeU64LE 35#64, [], 8#32, [], encodeU64LE 42#64, [],
          by decide, by decide, by decide,
          ⟨rfl, 7#64, 35#64, rfl⟩, ?_,
          [], encodeU64LE 0xFFFFFFFFFFFFFFFF#64 ++ encodeU64LE 1#64, [], 8#32, [], encodeU64LE 0#64, [],
          by decide, by decide, by decide, by decide,
          ⟨rfl, 0xFFFFFFFFFFFFFFFF#64, 1#64, rfl⟩, ?_⟩
  · intro a b heq
    rcases encodeU64LE_pair_inj heq with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl, rfl, rfl⟩
  · intro a b heq
    rcases encodeU64LE_pair_inj heq with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- Negative-input handling: non-zero `mode` cleanly returns `-1` (`0xFFFFFFFF#32`) without trapping. -/
theorem smoke_rejects_bad_mode (mem : WasmMem) (mode inLen : BitVec 32) (hne : mode ≠ 0#32) :
    execModule smokeAddU64Module "handle_frame" [.i32 mode, .i32 inLen] mem 32 =
      .ok [.i32 0xFFFFFFFF#32] mem { alu := 4, mem := 0, branch := 2, mulDiv := 0, call := 0 } := by
  have hneB : (mode != 0#32) = true := bne_iff_ne.mpr hne
  have hPre :
      execModule smokeAddU64Module "handle_frame" [.i32 mode, .i32 inLen] mem 32 =
        eraseObs (runWasmObsAux smokeAddU64Module 29
          { mem := mem
            cost := { alu := 3, mem := 0, branch := 0, mulDiv := 0, call := 0 }
            frames := [{ locals := #[.i32 mode, .i32 inLen]
                         resultArity := 1
                         labels := [{ kind := .func, arity := 1, resultArity := 1,
                                      vals := [boolToI32 (mode != 0#32)],
                                      rest := (smokeAddU64Module.codes.getD 0 { locals := [], body := [] }).body.drop 3 }] }] }
          []) := rfl
  rw [hPre, hneB]
  rfl

/-- Negative-input handling: `mode = 0` with `in_len ≠ 16` cleanly returns `-2` (`0xFFFFFFFE#32`). -/
theorem smoke_rejects_bad_inlen (mem : WasmMem) (inLen : BitVec 32) (hne : inLen ≠ 16#32) :
    execModule smokeAddU64Module "handle_frame" [.i32 0#32, .i32 inLen] mem 32 =
      .ok [.i32 0xFFFFFFFE#32] mem { alu := 7, mem := 0, branch := 3, mulDiv := 0, call := 0 } := by
  have hneB : (inLen != 16#32) = true := bne_iff_ne.mpr hne
  have hPre :
      execModule smokeAddU64Module "handle_frame" [.i32 0#32, .i32 inLen] mem 32 =
        eraseObs (runWasmObsAux smokeAddU64Module 24
          { mem := mem
            cost := { alu := 6, mem := 0, branch := 1, mulDiv := 0, call := 0 }
            frames := [{ locals := #[.i32 0#32, .i32 inLen]
                         resultArity := 1
                         labels := [{ kind := .func, arity := 1, resultArity := 1,
                                      vals := [boolToI32 (inLen != 16#32)],
                                      rest := (smokeAddU64Module.codes.getD 0 { locals := [], body := [] }).body.drop 7 }] }] }
          [.branch false]) := rfl
  rw [hPre, hneB]
  rfl

end WrelaSmoke.AddU64
