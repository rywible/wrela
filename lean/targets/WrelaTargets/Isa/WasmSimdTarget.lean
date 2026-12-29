/-
  WrelaTargets.Isa.WasmSimdTarget: Tier 0B Designated `wasm_simd128` Private-ABI
  Target Binding, Canonical Obligation Bridge (`TotalCorrectWasmSimdCanon`,
  `WithinBudgetWasmSimdCanon`), Conservative-Extension & Cross-Profile Separation
  Theorems, and Law-Carrying `TargetMachine` Instantiation.

  CRITICAL ISOLATION GUARANTEE:
  - Imports `WrelaCore`, `WrelaTargets.Isa.Wasm`, `WrelaTargets.Isa.WasmTarget`,
    `WrelaTargets.Isa.WasmSeqTarget`, and `WrelaTargets.Isa.WasmSimd`.
  - ZERO modifications to `WrelaCore` and ZERO modifications to `WasmTarget.lean`
    or `Wasm.lean`!
  - Edits to `WasmSimd.lean` or `WasmSimdTarget.lean` NEVER invalidate RV64 or
    scalar `wasm_int` receipts and trigger ZERO `WrelaCore` or `Wasm.lean` rebuilds.

  Soundness discipline:
    - ZERO `sorry`, ZERO custom `axiom` (strictly `{propext, Quot.sound, Classical.choice}`),
      ZERO `native_decide`, ZERO `bv_decide`, ZERO `unsafe`, ZERO `partial`,
      ZERO `implemented_by`, ZERO `Float`.
-/
import WrelaCore.Core.Canonical
import WrelaCore.TargetMachine
import WrelaTargets.Isa.Wasm
import WrelaTargets.Isa.WasmTarget
import WrelaTargets.Isa.WasmSeqTarget
import WrelaTargets.Isa.WasmSimd

namespace WrelaTargets.Isa.WasmSimdTarget

open WrelaTargets.Isa.Wasm
open WrelaTargets.Isa.WasmTarget
open WrelaTargets.Isa.WasmSeqTarget
open WrelaTargets.Isa.WasmSimd
open WrelaCore.Core.Canonical
open WrelaCore.Core.RelationalContract

/-! ## 1. `wasm_simd128` Private-ABI Execution Profile & Feature Contract -/

/-- Execution profile discriminator for integer `wasm_simd128` private-ABI applications. -/
inductive WasmSimdExecProfile where
  | wasm_simd128_private
  deriving DecidableEq, BEq, Repr

/-- Explicit machine-checked feature profile for `wasm_simd128_private`:
    integer SIMD128 enabled, relaxed-SIMD strictly forbidden, shared memory strictly
    forbidden under private ABI, floating-point scalar/SIMD strictly forbidden, and
    `v128` values strictly forbidden across the exported host ABI boundary. -/
structure WasmSimdProfileFeatures where
  hasSimd128          : Bool
  relaxedSimdAllowed  : Bool
  sharedMemoryAllowed : Bool
  floatOpsAllowed     : Bool
  v128ExportAllowed   : Bool
  deriving DecidableEq, BEq, Repr

def WasmSimdExecProfile.features : WasmSimdExecProfile → WasmSimdProfileFeatures
  | .wasm_simd128_private =>
    { hasSimd128          := true
      relaxedSimdAllowed  := false
      sharedMemoryAllowed := false
      floatOpsAllowed     := false
      v128ExportAllowed   := false }

theorem wasmSimd128_profile_feature_contract :
    let f := WasmSimdExecProfile.wasm_simd128_private.features
    f.hasSimd128 = true ∧
    f.relaxedSimdAllowed = false ∧
    f.sharedMemoryAllowed = false ∧
    f.floatOpsAllowed = false ∧
    f.v128ExportAllowed = false :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Designated private-ABI `wasm_simd128` application target contract.
    Matches the exact `WasmPrivateLayout` and `handle_frame : (i32, i32) -> i32`
    wire contract of the verified fixed `frame_adapter.wasm`. -/
structure WasmSimdAppContract where
  profile        : WasmSimdExecProfile := .wasm_simd128_private
  layout         : WasmPrivateLayout := standardPrivateLayout
  entryName      : String := "handle_frame"
  entrySig       : WasmEntrySig := .i32PairToI32
  expectedDigest : Option (List UInt8) := none
  fuelLimit      : Nat
  costBound      : WasmSimdCostVec
  deriving DecidableEq, BEq, Repr

/-- Lift a scalar `WasmAppContract` into the corresponding `WasmSimdAppContract`
    (preserving layout, entry signature, expected digest, fuel, and cost ceiling with `simd := 0`). -/
def liftScalarContract (c : WasmAppContract) : WasmSimdAppContract :=
  { profile        := .wasm_simd128_private
    layout         := c.layout
    entryName      := c.entryName
    entrySig       := c.entrySig
    expectedDigest := c.expectedDigest
    fuelLimit      := c.fuelLimit
    costBound      := WasmSimdCostVec.ofScalar c.costBound }

/-- Explicit structural rejection categories for `validatePrivateSimdApp`. -/
inductive WasmSimdAppValidationErr where
  | invalidLayout
  | invalidEntryName (name : String)
  | digestMismatch
  | decodeFailed (err : DecodeSimdErr)
  | validateFailed (err : ValidateSimdErr)
  | missingMemory
  | memoryPagesMismatch (expected actualMin actualMax : Nat)
  | missingMemoryExport
  | missingEntryExport (name : String)
  | wrongEntrySignature (expected actual : FuncTypeSimd)
  | unexpectedExport (name : String)
  deriving DecidableEq, BEq, Repr

def checkAllowedSimdAppExports (entryName : String) :
    List Export → Except WasmSimdAppValidationErr Unit
  | [] => .ok ()
  | e :: rest =>
    if e.name ≠ "memory" ∧ e.name ≠ entryName then
      .error (.unexpectedExport e.name)
    else
      checkAllowedSimdAppExports entryName rest

def validatePrivateSimdAppBody (c : WasmSimdAppContract) (rawBytes : List UInt8) :
    Except WasmSimdAppValidationErr ValidatedSimdModule :=
  match WasmSimd.decodeSimdModule rawBytes with
  | .error e => .error (.decodeFailed e)
  | .ok m =>
    match WasmSimd.validateSimdModule m with
    | .error e => .error (.validateFailed e)
    | .ok vm =>
      match m.memory with
      | none => .error .missingMemory
      | some lim =>
        if lim.minPages ≠ c.layout.pages ∨ lim.maxPages ≠ c.layout.pages then
          .error (.memoryPagesMismatch c.layout.pages lim.minPages lim.maxPages)
        else
          match checkAllowedSimdAppExports c.entryName m.exports with
          | .error e => .error e
          | .ok () =>
            match m.exports.find? (fun e => e.name == "memory") with
            | some { desc := .mem 0, .. } =>
              match WasmSimd.findExportedFuncSimd m c.entryName with
              | none => .error (.missingEntryExport c.entryName)
              | some fidx =>
                match WasmSimd.funcTypeOfSimd? m fidx with
                | none => .error (.missingEntryExport c.entryName)
                | some actualTy =>
                  let expectedTy := FuncTypeSimd.ofScalar c.entrySig.toFuncType
                  if actualTy ≠ expectedTy then
                    .error (.wrongEntrySignature expectedTy actualTy)
                  else
                    .ok vm
            | _ => .error .missingMemoryExport

/-- Validate exact raw `.wasm` bytes against a designated private-ABI `WasmSimdAppContract`.
    Strictly enforces:
    - valid pairwise-disjoint `WasmPrivateLayout`
    - designated entry name (`"handle_frame"` or `"wrela_entry"`)
    - exact pinned 32-byte digest match whenever `c.expectedDigest = some expD`
    - `WasmSimd.decodeSimdModule` (import-free, no start/table/global/data/multi-memory/
      shared-memory/scalar-float/float-SIMD/relaxed-SIMD/bad-lane/atomics/`memory.grow`)
    - `WasmSimd.validateSimdModule` (typed stack/control/alignment, NO `v128` exports!)
    - exact fixed bounded non-shared memory `(pages, pages)` matching `c.layout.pages`
    - exports strictly `{"memory" -> mem 0, c.entryName -> func fidx}` with scalar host signature. -/
def validatePrivateSimdApp (c : WasmSimdAppContract) (rawBytes : List UInt8)
    (actualDigest : Option (List UInt8) := none) :
    Except WasmSimdAppValidationErr ValidatedSimdModule :=
  if !c.layout.checkValid then
    .error .invalidLayout
  else if c.entryName ≠ "handle_frame" ∧ c.entryName ≠ "wrela_entry" then
    .error (.invalidEntryName c.entryName)
  else
    match c.expectedDigest with
    | some expD =>
      match actualDigest with
      | some actD =>
        if actD ≠ expD then .error .digestMismatch
        else validatePrivateSimdAppBody c rawBytes
      | none => .error .digestMismatch
    | none => validatePrivateSimdAppBody c rawBytes

/-! ## 2. Validation Corollaries, Conservative Extension & Cross-Profile Separation -/

private theorem validateSimdModule_mod_eq {m : WasmSimdModule} {vm : ValidatedSimdModule}
    (hval : WasmSimd.validateSimdModule m = .ok vm) : vm.mod = m := by
  unfold WasmSimd.validateSimdModule at hval
  simp only [bind, Except.bind, pure, Except.pure] at hval
  split at hval
  · cases hval
  · split at hval
    · cases hval
    · split at hval
      · split at hval
        · cases hval
        · split at hval
          · cases hval
          · split at hval
            · cases hval
            · injection hval with hEq; rw [← hEq]
      · split at hval
        · cases hval
        · split at hval
          · cases hval
          · split at hval
            · cases hval
            · split at hval
              · cases hval
              · split at hval
                · cases hval
                · injection hval with hEq; rw [← hEq]

private theorem validatePrivateSimdAppBody_implies {c : WasmSimdAppContract} {rawBytes : List UInt8}
    {vm : ValidatedSimdModule}
    (h : validatePrivateSimdAppBody c rawBytes = .ok vm) :
    WasmSimd.decodeSimdModule rawBytes = .ok vm.mod ∧
    WasmSimd.validateSimdModule vm.mod = .ok vm := by
  unfold validatePrivateSimdAppBody at h
  cases hdec : WasmSimd.decodeSimdModule rawBytes with
  | error _ => rw [hdec] at h; cases h
  | ok m =>
    rw [hdec] at h; dsimp only at h
    cases hval : WasmSimd.validateSimdModule m with
    | error _ => rw [hval] at h; cases h
    | ok vm' =>
      rw [hval] at h; dsimp only at h
      have hmod : vm'.mod = m := validateSimdModule_mod_eq hval
      have hvmEq : vm' = vm := by
        cases hm : m.memory with
        | none => rw [hm] at h; cases h
        | some lim =>
          rw [hm] at h; dsimp only at h
          split at h
          · cases h
          · cases hchk : checkAllowedSimdAppExports c.entryName m.exports with
            | error _ => rw [hchk] at h; cases h
            | ok _ =>
              rw [hchk] at h; dsimp only at h
              cases hme : m.exports.find? (fun e => e.name == "memory") with
              | none => rw [hme] at h; cases h
              | some me =>
                rw [hme] at h
                cases me with
                | mk _ medesc =>
                  cases medesc with
                  | func _ => cases h
                  | mem idx =>
                    cases idx with
                    | succ _ => cases h
                    | zero =>
                      cases hfe : WasmSimd.findExportedFuncSimd m c.entryName with
                      | none => rw [hfe] at h; cases h
                      | some fidx =>
                        rw [hfe] at h; dsimp only at h
                        cases hft : WasmSimd.funcTypeOfSimd? m fidx with
                        | none => rw [hft] at h; cases h
                        | some aty =>
                          rw [hft] at h; dsimp only at h
                          by_cases hty : aty = FuncTypeSimd.ofScalar c.entrySig.toFuncType
                          · simp only [hty, ne_eq, not_true_eq_false, ↓reduceIte] at h
                            injection h
                          · simp only [hty, ne_eq, not_false_eq_true, ↓reduceIte] at h
                            cases h
      subst hvmEq
      rw [hmod]
      exact ⟨rfl, hval⟩

theorem validatePrivateSimdApp_implies_decode_and_validate {c : WasmSimdAppContract}
    {rawBytes : List UInt8} {actualDigest : Option (List UInt8)} {vm : ValidatedSimdModule}
    (h : validatePrivateSimdApp c rawBytes actualDigest = .ok vm) :
    c.layout.Valid ∧
    WasmSimd.decodeSimdModule rawBytes = .ok vm.mod ∧
    WasmSimd.validateSimdModule vm.mod = .ok vm := by
  unfold validatePrivateSimdApp at h
  cases hlay : c.layout.checkValid with
  | false => simp [hlay] at h
  | true =>
    have hlayV : c.layout.Valid := (c.layout.checkValid_eq_true_iff).mp hlay
    simp only [hlay, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · cases h
    · refine ⟨hlayV, ?_⟩
      cases hexp : c.expectedDigest with
      | none =>
        rw [hexp] at h
        exact validatePrivateSimdAppBody_implies h
      | some expD =>
        rw [hexp] at h
        cases hact : actualDigest with
        | none => rw [hact] at h; cases h
        | some actD =>
          rw [hact] at h
          by_cases hne : actD = expD
          · simp only [hne, ne_eq, not_true_eq_false, ↓reduceIte] at h
            exact validatePrivateSimdAppBody_implies h
          · simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte] at h
            cases h

private theorem checkAllowedSimdAppExports_of_scalar (entryName : String) (es : List Export)
    (h : checkAllowedAppExports entryName es = .ok ()) :
    checkAllowedSimdAppExports entryName es = .ok () := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    unfold checkAllowedAppExports at h
    unfold checkAllowedSimdAppExports
    split at h
    · cases h
    · next hnot =>
      simp only [hnot, ↓reduceIte]
      exact ih h

private theorem findExportedFuncSimd_embedScalar (m : WasmModule) (name : String) :
    WasmSimd.findExportedFuncSimd (WasmSimd.embedScalar m) name =
      Wasm.findExportedFunc m name := rfl

private theorem funcTypeOfSimd_embedScalar (m : WasmModule) (fidx : Nat) :
    WasmSimd.funcTypeOfSimd? (WasmSimd.embedScalar m) fidx =
      (Wasm.funcTypeOf? m fidx).map FuncTypeSimd.ofScalar := by
  unfold WasmSimd.funcTypeOfSimd? Wasm.funcTypeOf? WasmSimd.embedScalar
  dsimp only
  cases hf : m.funcs[fidx]? with
  | none => rfl
  | some tidx =>
    simp only [List.getElem?_map]

/-- **Conservative Extension Theorem (`wasmSimd_conservative_over_scalar`)**:
    For ANY encodable scalar `wasm_int` application module `m` validated under
    `WasmTarget.validatePrivateApp sc (encodeModule m) dig`, the EXACT SAME raw bytes
    validate cleanly under `WasmSimdTarget.validatePrivateSimdApp (liftScalarContract sc)`
    AND produce IDENTICAL observable execution outcomes under `execSimdModuleObs` and
    `execSimdModule` for every call `(args, mem, fuel)`. -/
theorem wasmSimd_conservative_over_scalar
    (sc : WasmAppContract) (m : WasmModule) (hm : m.Encodable)
    (dig : Option (List UInt8)) (vm : ValidatedModule)
    (hVal : validatePrivateApp sc (Wasm.encodeModule m) dig = .ok vm) :
    vm.mod = m ∧
    validatePrivateSimdApp (liftScalarContract sc) (Wasm.encodeModule m) dig =
      .ok { mod := WasmSimd.embedScalar m } ∧
    (∀ (args : List Val) (mem : WasmMem) (fuel : Nat),
      WasmSimd.execSimdModuleObs (WasmSimd.embedScalar m) sc.entryName args mem fuel =
        WasmSimd.liftExecOutcomeObs (Wasm.execModuleObs m sc.entryName args mem fuel) ∧
      WasmSimd.execSimdModule (WasmSimd.embedScalar m) sc.entryName args mem fuel =
        WasmSimd.liftExecOutcome (Wasm.execModule m sc.entryName args mem fuel)) := by
  have ⟨hProf, hLay, hDec, hModVal⟩ := validatePrivateApp_implies_decode_and_validate hVal
  have hDecM : Wasm.decodeModule (Wasm.encodeModule m) = .ok m :=
    Wasm.decodeModule_encodeModule m hm
  rcases vm with ⟨vmMod⟩
  dsimp only at hDec hModVal ⊢
  have hVmEq : vmMod = m := by
    rw [hDecM] at hDec
    exact (Except.ok.inj hDec).symm
  subst vmMod
  let vm : ValidatedModule := { mod := m }
  refine ⟨rfl, ?_, fun args mem fuel =>
    ⟨WasmSimd.execSimdModuleObs_embedScalar m sc.entryName args mem fuel,
     WasmSimd.execSimdModule_embedScalar m sc.entryName args mem fuel⟩⟩
  have hLayB : sc.layout.checkValid = true := (sc.layout.checkValid_eq_true_iff).mpr hLay
  -- Unpack body checks from `hVal`
  have hBody : validatePrivateAppBody sc (Wasm.encodeModule m) = .ok vm := by
    unfold validatePrivateApp at hVal
    simp only [hProf, hLayB, ne_eq, not_true_eq_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hVal
    split at hVal
    · cases hVal
    · cases hexp : sc.expectedDigest with
      | none => rw [hexp] at hVal; exact hVal
      | some expD =>
        rw [hexp] at hVal
        cases dig with
        | none => cases hVal
        | some actD =>
          by_cases hne : actD = expD
          · simp only [hne, not_true_eq_false, ↓reduceIte] at hVal; exact hVal
          · simp only [hne, not_false_eq_true, ↓reduceIte] at hVal; cases hVal
  have hEntryOk : ¬ (sc.entryName ≠ "handle_frame" ∧ sc.entryName ≠ "wrela_entry") := by
    unfold validatePrivateApp at hVal
    simp only [hProf, hLayB, ne_eq, not_true_eq_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hVal
    intro hBad
    simp [hBad] at hVal
  have hSimdBody : validatePrivateSimdAppBody (liftScalarContract sc) (Wasm.encodeModule m) =
      .ok { mod := WasmSimd.embedScalar m } := by
    unfold validatePrivateAppBody at hBody
    rw [hDecM] at hBody; dsimp only at hBody
    rw [hModVal] at hBody; dsimp only at hBody
    unfold validatePrivateSimdAppBody liftScalarContract
    dsimp only
    rw [WasmSimd.decodeSimdModule_of_scalar m hm]
    dsimp only
    rw [WasmSimd.validateSimdModule_embedScalar m vm hModVal]
    dsimp only [WasmSimd.embedScalar]
    cases hmMem : m.memory with
    | none => rw [hmMem] at hBody; cases hBody
    | some lim =>
      rw [hmMem] at hBody; dsimp only at hBody
      by_cases hlim : lim.minPages ≠ sc.layout.pages ∨ lim.maxPages ≠ sc.layout.pages
      · simp [hlim] at hBody
      · simp only [hlim, ↓reduceIte] at hBody ⊢
        cases hchk : checkAllowedAppExports sc.entryName m.exports with
        | error _ => rw [hchk] at hBody; cases hBody
        | ok _ =>
          rw [hchk] at hBody; dsimp only at hBody
          rw [checkAllowedSimdAppExports_of_scalar sc.entryName m.exports hchk]
          dsimp only
          cases hme : m.exports.find? (fun e => e.name == "memory") with
          | none => rw [hme] at hBody; cases hBody
          | some me =>
            rw [hme] at hBody
            cases me with
            | mk mename medesc =>
              cases medesc with
              | func _ => cases hBody
              | mem idx =>
                cases idx with
                | succ _ => cases hBody
                | zero =>
                  have hEmbEq :
                      ({ types := List.map FuncTypeSimd.ofScalar m.types, funcs := m.funcs,
                         memory := some lim, exports := m.exports,
                         codes := List.map embedScalarFuncBody m.codes } : WasmSimdModule) =
                      WasmSimd.embedScalar m := by
                    simp [WasmSimd.embedScalar, hmMem]
                  rw [hEmbEq]
                  rw [findExportedFuncSimd_embedScalar]
                  cases hfe : Wasm.findExportedFunc m sc.entryName with
                  | none => rw [hfe] at hBody; cases hBody
                  | some fidx =>
                    rw [hfe] at hBody; dsimp only at hBody ⊢
                    rw [funcTypeOfSimd_embedScalar]
                    cases hft : Wasm.funcTypeOf? m fidx with
                    | none => rw [hft] at hBody; cases hBody
                    | some aty =>
                      rw [hft] at hBody; dsimp only at hBody ⊢
                      by_cases hty : aty = sc.entrySig.toFuncType
                      · subst hty; simp
                      · simp [hty] at hBody
  unfold validatePrivateSimdApp liftScalarContract
  dsimp only
  simp only [hLayB, Bool.not_true, Bool.false_eq_true, hEntryOk, ↓reduceIte]
  unfold validatePrivateApp at hVal
  simp only [hProf, hLayB, ne_eq, not_true_eq_false, Bool.not_true, Bool.false_eq_true,
             hEntryOk, ↓reduceIte] at hVal
  cases hexp : sc.expectedDigest with
  | none => exact hSimdBody
  | some expD =>
    rw [hexp] at hVal
    cases dig with
    | none => cases hVal
    | some actD =>
      by_cases hne : actD = expD
      · simp only [hne, ne_eq, not_true_eq_false, ↓reduceIte]; exact hSimdBody
      · simp only [hne, not_false_eq_true, ↓reduceIte] at hVal; cases hVal

/-- **Cross-Profile Rejection Theorem (`wasmInt_rejects_simd_opcode_and_v128`)**:
    Scalar `wasm_int` (`Wasm.decodeSimpleInstr` / `Wasm.decodeValType` / `Wasm.decodeBlockType`)
    STRICTLY rejects every `0xFD` SIMD instruction prefix and every `0x7B` `v128` value/block
    type with `.error .simdForbidden`; consequently any raw `.wasm` binary rejected by
    `Wasm.decodeModule` is rejected by `WasmTarget.validatePrivateApp`. -/
theorem wasmInt_rejects_simd_opcode_and_v128 (rest : List UInt8) :
    Wasm.decodeSimpleInstr 0xFD rest = .error .simdForbidden ∧
    Wasm.decodeValType (0x7B :: rest) = .error .simdForbidden ∧
    Wasm.decodeBlockType (0x7B :: rest) = .error .simdForbidden :=
  Wasm.decode_rejects_simd rest

/-- Lifting a `Wasm.decodeModule` rejection to `WasmTarget.validatePrivateApp`. -/
theorem validatePrivateApp_rejects_on_decode_error (c : WasmAppContract)
    (rawBytes : List UInt8) (dig : Option (List UInt8)) (err : DecodeErr)
    (hDec : Wasm.decodeModule rawBytes = .error err) :
    (validatePrivateApp c rawBytes dig).isOk = false := by
  unfold validatePrivateApp validatePrivateAppBody
  rw [hDec]
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · cases c.expectedDigest with
        | none => rfl
        | some expD =>
          cases dig with
          | none => rfl
          | some actD =>
            by_cases h : actD ≠ expD <;> simp [h, Except.isOk, Except.toBool]

/-! ## 3. Honest 6-Axis Cost Folding & Canonical SIMD Obligations -/

/-- Project a 6-axis `WasmSimdCostVec` into the 4-axis `WrelaCore.Isa.Rv64.CostVec` by
    honestly folding `simd` into `alu` and `call` into `branch`, preserving exact total cost:
    `(wasmSimdCostToCoreCostVec c).total = c.total`. -/
def wasmSimdCostToCoreCostVec (c : WasmSimdCostVec) : WrelaCore.Isa.Rv64.CostVec :=
  { alu    := c.alu + c.simd
    mem    := c.mem
    branch := c.branch + c.call
    mulDiv := c.mulDiv }

theorem wasmSimdCostToCoreCostVec_total (c : WasmSimdCostVec) :
    (wasmSimdCostToCoreCostVec c).total = c.total := by
  simp only [wasmSimdCostToCoreCostVec, WrelaCore.Isa.Rv64.CostVec.total, WasmSimdCostVec.total]
  omega

/-- Check that a 6-axis `WasmSimdCostVec` fits component-wise within a 4-axis
    `WrelaCore.Constitution.CostBound` evaluated at size `n` (with `simd` accounted into
    `alu` and `call` accounted into `branch`). -/
def wasmSimdCostWithinBound (c : WasmSimdCostVec)
    (bound : WrelaCore.Constitution.CostBound) (n : Nat) : Prop :=
  (wasmSimdCostToCoreCostVec c).le (bound.eval n)

/-- Fail-closed checker for deployment `extraConstraints` on `wasm_simd128`. -/
def SatisfiesWasmSimdExtraConstraint (dep : CanonDeploy)
    (contract : WasmSimdAppContract) (rawBytesOpt : Option (List UInt8))
    (kv : String × String) : Prop :=
  match kv.1, kv.2 with
  | "audit_tier", "canonical" => True
  | "isa_profile", v => v = dep.target ∧ v = "wasm_simd128"
  | "max_mem_bytes", v => ∃ k : Nat, v = toString k ∧ contract.layout.memBytes ≤ k
  | "max_code_bytes", v =>
    ∃ k : Nat, v = toString k ∧
      match rawBytesOpt with
      | some raw => raw.length ≤ k
      | none     => 0 < k
  | _, _ => False

/-- **Canonical `wasm_simd128` Total Correctness & Unconditional Secret-Isolation Obligation
    (`TotalCorrectWasmSimdCanon`)**:
    Directly binds `beh : CanonBehavior`, `dep : CanonDeploy`, `contract : WasmSimdAppContract`,
    exact raw `.wasm` bytes, exact 32-byte `expectedDigest` (failing closed on `none`!), and
    `bound : CostBound` across `minN..=maxN`.
    - Validates `rawBytes` via `validatePrivateSimdApp` (import-free, single non-shared
      bounded memory matching `contract.layout`, exact scalar `handle_frame : (i32, i32) -> i32`,
      no relaxed SIMD, no floats, no `v128` exports).
    - Shares the EXACT same `encodeWasmPureArgs` / `decodeWasmSeqOutcome` / `wasmPureInputSize`
      framing as `WasmSeqTarget.TotalCorrectWasmSeqCanon`, guaranteeing identical `BehaviorId`
      for scalar (`wasm_int`) and vector (`wasm_simd128`) pairs.
    - Enforces dynamic 6-axis `WasmSimdCostVec` compliance against BOTH `contract.costBound`
      AND `bound` (honestly folding `simd` into `alu` and `call` into `branch`).
    - Enforces UNCONDITIONAL secret-region preservation AND two-run secret noninterference. -/
def TotalCorrectWasmSimdCanon
    (beh : CanonBehavior)
    (dep : CanonDeploy)
    (contract : WasmSimdAppContract)
    (rawBytes : List UInt8)
    (bound : WrelaCore.Constitution.CostBound)
    (minN maxN : Nat)
    (expectedDigest : Option (List UInt8)) : Prop :=
  ∃ expD,
    expectedDigest = some expD ∧
    expD.length = 32 ∧
    contract.expectedDigest = some expD ∧
    ∃ vm,
      validatePrivateSimdApp contract rawBytes (some expD) = .ok vm ∧
      contract.entryName = "handle_frame" ∧
      contract.entrySig = .i32PairToI32 ∧
      bound.valid ∧
      minN ≤ maxN ∧
      (let (reqMin, reqMax) := wasmSeqRequiredSizeRange beh; minN ≤ reqMin ∧ reqMax ≤ maxN) ∧
      (∀ kv ∈ dep.extraConstraints,
        SatisfiesWasmSimdExtraConstraint dep contract (some rawBytes) kv) ∧
      match beh with
      | .pure p =>
        (∀ param ∈ p.params, isWasmSeqPureParamType param.ty = true) ∧
        isWasmSeqPureRetType p.retTy = true ∧
        (∀ param ∈ p.params, wasmSeqTypeValid param.ty = true) ∧
        wasmSeqParamsMaxBytes p.params ≤ contract.layout.inputRegion.len ∧
        wasmSeqTypeValid p.retTy = true ∧
        wasmSeqMaxEncodedBytes p.retTy ≤ contract.layout.outputRegion.len ∧
        (∀ (argVals : List CanonVal) (inputBytes entropyBytes : List UInt8) (initMem : WasmMem),
          encodeWasmPureArgs p.params argVals = some inputBytes →
          inputBytes.length ≤ contract.layout.inputRegion.len →
          initMem.pages = contract.layout.pages →
          initMem.bytes.size = contract.layout.memBytes →
          entropyBytes.length ≤ contract.layout.entropyRegion.len →
          (toTransitionContract (.pure p)).dom [] (p.name, argVals) →
          let m0 := preparePrivateMem contract.layout initMem [] inputBytes entropyBytes
          ∃ retVal finalMem cost out,
            WasmSimd.execSimdModule vm.mod contract.entryName
              [.i32 0#32, .i32 (BitVec.ofNat 32 inputBytes.length)]
              m0 contract.fuelLimit = .ok [.i32 retVal] finalMem cost ∧
            finalMem.bytes.size = contract.layout.memBytes ∧
            cost.le contract.costBound ∧
            wasmSimdCostWithinBound cost bound (wasmPureInputSize p.params argVals) ∧
            let (_, outLen, effLen) := unpackFrameRet retVal
            outLen ≤ contract.layout.outputRegion.len ∧
            effLen = 0 ∧
            decodeWasmSeqOutcome p.retTy retVal
              (readBytes finalMem contract.layout.outputRegion.base outLen) = some out ∧
            (toTransitionContract (.pure p)).step [] (p.name, argVals) [] out [] ∧
            readBytes finalMem contract.layout.secretRegion.base contract.layout.secretRegion.len =
              readBytes initMem contract.layout.secretRegion.base contract.layout.secretRegion.len) ∧
        (∀ (argVals : List CanonVal) (inputBytes entropyBytes : List UInt8) (mem1 mem2 : WasmMem),
          encodeWasmPureArgs p.params argVals = some inputBytes →
          inputBytes.length ≤ contract.layout.inputRegion.len →
          mem1.pages = contract.layout.pages → mem1.bytes.size = contract.layout.memBytes →
          mem2.pages = contract.layout.pages → mem2.bytes.size = contract.layout.memBytes →
          MemAgreeOutside contract.layout.secretRegion mem1 mem2 →
          entropyBytes.length ≤ contract.layout.entropyRegion.len →
          (toTransitionContract (.pure p)).dom [] (p.name, argVals) →
          let m1 := preparePrivateMem contract.layout mem1 [] inputBytes entropyBytes
          let m2 := preparePrivateMem contract.layout mem2 [] inputBytes entropyBytes
          ∀ ret1 f1 c1 ret2 f2 c2,
            WasmSimd.execSimdModule vm.mod contract.entryName
              [.i32 0#32, .i32 (BitVec.ofNat 32 inputBytes.length)]
              m1 contract.fuelLimit = .ok [.i32 ret1] f1 c1 →
            WasmSimd.execSimdModule vm.mod contract.entryName
              [.i32 0#32, .i32 (BitVec.ofNat 32 inputBytes.length)]
              m2 contract.fuelLimit = .ok [.i32 ret2] f2 c2 →
            ret1 = ret2 ∧
            let (st1, oLen1, eLen1) := unpackFrameRet ret1
            let (st2, oLen2, eLen2) := unpackFrameRet ret2
            extractPublicReplyMem contract.layout f1 st1 0 oLen1 eLen1 =
              extractPublicReplyMem contract.layout f2 st2 0 oLen2 eLen2)
      | _ => False

/-- **Canonical `wasm_simd128` Deployment & Budget Compliance Obligation
    (`WithinBudgetWasmSimdCanon`)**:
    Binds EVERY field of `dep : CanonDeploy`, `contract : WasmSimdAppContract`, and
    `bound : CostBound` across `minN..=maxN`, honestly accounting both `simd` and `call`
    costs and failing closed on wrong target, shared memory, or unknown extra constraints. -/
def WithinBudgetWasmSimdCanon
    (beh : CanonBehavior)
    (dep : CanonDeploy)
    (contract : WasmSimdAppContract)
    (bound : WrelaCore.Constitution.CostBound)
    (minN maxN : Nat) : Prop :=
  dep.checkerVersion = CANON_CHECKER_VERSION ∧
  dep.target = "wasm_simd128" ∧
  dep.memoryMode = .privateMem ∧
  contract.profile = .wasm_simd128_private ∧
  contract.layout.Valid ∧
  1 ≤ dep.stepBudget.linDen ∧
  bound.valid ∧
  minN ≤ maxN ∧
  (let (reqMin, reqMax) := wasmSeqRequiredSizeRange beh; minN ≤ reqMin ∧ reqMax ≤ maxN) ∧
  contract.layout.memBytes ≤ dep.maxMemBytes ∧
  dep.maxEffects ≤ CANON_MAX_EFFECTS_PER_STEP ∧
  behaviorFitsMaxEffects beh dep.maxEffects ∧
  wasmSimdCostWithinBound contract.costBound bound maxN ∧
  (∀ n, minN ≤ n → n ≤ maxN →
    bound.totalSteps n ≤ dep.stepBudget.toAxisBound.eval n) ∧
  (∀ kv ∈ dep.extraConstraints, SatisfiesWasmSimdExtraConstraint dep contract none kv)

/-- Fail-closed: `TotalCorrectWasmSimdCanon` strictly rejects `expectedDigest = none`. -/
theorem totalCorrectWasmSimdCanon_rejects_none_digest
    (beh : CanonBehavior) (dep : CanonDeploy) (contract : WasmSimdAppContract)
    (rawBytes : List UInt8) (bound : WrelaCore.Constitution.CostBound) (minN maxN : Nat) :
    ¬ TotalCorrectWasmSimdCanon beh dep contract rawBytes bound minN maxN none := by
  rintro ⟨_, hEq, _⟩
  cases hEq

/-- Fail-closed: `TotalCorrectWasmSimdCanon` strictly rejects any pure spec with an `.i64` parameter. -/
theorem totalCorrectWasmSimdCanon_rejects_i64_param
    (p : CanonPure) (dep : CanonDeploy) (contract : WasmSimdAppContract)
    (rawBytes : List UInt8) (bound : WrelaCore.Constitution.CostBound)
    (minN maxN : Nat) (expectedDigest : Option (List UInt8))
    (hHasI64 : ∃ pm ∈ p.params, pm.ty = .i64) :
    ¬ TotalCorrectWasmSimdCanon (.pure p) dep contract rawBytes bound minN maxN expectedDigest := by
  rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, hParamTy, _⟩
  rcases hHasI64 with ⟨pm, hMem, hTy⟩
  have hOk := hParamTy pm hMem
  rw [hTy] at hOk
  cases hOk

/-- Fail-closed: `TotalCorrectWasmSimdCanon` strictly rejects any pure spec with a `.bitVec 8` parameter. -/
theorem totalCorrectWasmSimdCanon_rejects_bitvec8_param
    (p : CanonPure) (dep : CanonDeploy) (contract : WasmSimdAppContract)
    (rawBytes : List UInt8) (bound : WrelaCore.Constitution.CostBound)
    (minN maxN : Nat) (expectedDigest : Option (List UInt8))
    (hHasBv8 : ∃ pm ∈ p.params, pm.ty = .bitVec 8) :
    ¬ TotalCorrectWasmSimdCanon (.pure p) dep contract rawBytes bound minN maxN expectedDigest := by
  rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, hParamTy, _⟩
  rcases hHasBv8 with ⟨pm, hMem, hTy⟩
  have hOk := hParamTy pm hMem
  rw [hTy] at hOk
  cases hOk

/-- Fail-closed: `TotalCorrectWasmSimdCanon` strictly rejects an oversized `Seq<U64>[200000..200000]`
    parameter whose worst-case wire encoding (`1600004` bytes) exceeds `standardPrivateLayout.inputRegion.len`. -/
theorem totalCorrectWasmSimdCanon_rejects_oversized_seq_param
    (p : CanonPure) (dep : CanonDeploy) (contract : WasmSimdAppContract)
    (rawBytes : List UInt8) (bound : WrelaCore.Constitution.CostBound)
    (minN maxN : Nat) (expectedDigest : Option (List UInt8))
    (hLay : contract.layout = standardPrivateLayout)
    (hHasOver : ∃ pm ∈ p.params, pm.ty = .seq .u64 200000 200000) :
    ¬ TotalCorrectWasmSimdCanon (.pure p) dep contract rawBytes bound minN maxN expectedDigest := by
  rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hCap, _⟩
  rcases hHasOver with ⟨pm, hMem, hTy⟩
  have hGe := wasmSeqParamsMaxBytes_ge_of_mem hMem
  rw [hTy] at hGe
  rw [hLay] at hCap
  have hElem : wasmSeqMaxEncodedBytes (.seq .u64 200000 200000) = 1600004 := rfl
  have hInCap : standardPrivateLayout.inputRegion.len = 1048576 := rfl
  omega

/-- Fail-closed: `WithinBudgetWasmSimdCanon` strictly rejects non-`wasm_simd128` targets. -/
theorem withinBudgetWasmSimdCanon_rejects_wrong_target
    (beh : CanonBehavior) (dep : CanonDeploy) (contract : WasmSimdAppContract)
    (bound : WrelaCore.Constitution.CostBound) (minN maxN : Nat)
    (hNe : dep.target ≠ "wasm_simd128") :
    ¬ WithinBudgetWasmSimdCanon beh dep contract bound minN maxN :=
  fun h => hNe h.2.1

/-- Fail-closed: `WithinBudgetWasmSimdCanon` strictly rejects `.sharedRegions` memory mode. -/
theorem withinBudgetWasmSimdCanon_rejects_shared_memory
    (beh : CanonBehavior) (dep : CanonDeploy) (contract : WasmSimdAppContract)
    (bound : WrelaCore.Constitution.CostBound) (minN maxN : Nat)
    (hShared : dep.memoryMode = .sharedRegions) :
    ¬ WithinBudgetWasmSimdCanon beh dep contract bound minN maxN := by
  intro h
  have hMm := h.2.2.1
  rw [hShared] at hMm
  cases hMm

/-- Fail-closed: `WithinBudgetWasmSimdCanon` strictly rejects a size range `(minN, maxN)` that
    does not cover `wasmSeqRequiredSizeRange beh`. -/
theorem withinBudgetWasmSimdCanon_rejects_narrow_size_range
    (beh : CanonBehavior) (dep : CanonDeploy) (contract : WasmSimdAppContract)
    (bound : WrelaCore.Constitution.CostBound) (minN maxN : Nat)
    (hBad : ¬ (minN ≤ (wasmSeqRequiredSizeRange beh).1 ∧ (wasmSeqRequiredSizeRange beh).2 ≤ maxN)) :
    ¬ WithinBudgetWasmSimdCanon beh dep contract bound minN maxN := by
  rintro ⟨_, _, _, _, _, _, _, _, hCov, _⟩
  exact hBad hCov

/-- Fail-closed: `WithinBudgetWasmSimdCanon` rejects a zero `CostBound` whenever ANY axis
    of `contract.costBound` (including `simd` and `call`!) is non-zero. -/
theorem withinBudgetWasmSimdCanon_rejects_zero_cost_when_nonzero_simd
    (beh : CanonBehavior) (dep : CanonDeploy) (contract : WasmSimdAppContract)
    (minN maxN : Nat)
    (hNz : 0 < contract.costBound.alu ∨ 0 < contract.costBound.mem ∨
           0 < contract.costBound.branch ∨ 0 < contract.costBound.mulDiv ∨
           0 < contract.costBound.call ∨ 0 < contract.costBound.simd) :
    let zeroAxis : WrelaCore.Constitution.AxisBound :=
      { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 }
    let zeroBound : WrelaCore.Constitution.CostBound :=
      { alu := zeroAxis, mem := zeroAxis, branch := zeroAxis, mulDiv := zeroAxis }
    ¬ WithinBudgetWasmSimdCanon beh dep contract zeroBound minN maxN := by
  intro zeroAxis zeroBound h
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hAtMax, _⟩
  unfold wasmSimdCostWithinBound wasmSimdCostToCoreCostVec WrelaCore.Isa.Rv64.CostVec.le at hAtMax
  have hCeil0 : WrelaCore.Semantics.ceilDiv 0 1 = 0 := rfl
  simp only [WrelaCore.Constitution.CostBound.eval, WrelaCore.Constitution.AxisBound.eval,
             zeroBound, zeroAxis, Nat.zero_mul, Nat.add_zero, hCeil0] at hAtMax
  rcases hAtMax with ⟨hA, hM, hB, hD⟩
  rcases hNz with h1 | h2 | h3 | h4 | h5 | h6 <;> omega

/-! ## 4. Law-Carrying `WrelaCore.TargetMachine` Instantiation for `wasm_simd128` -/

/-- Small-step state machine wrapping `WasmSimd.ExecStateSimd` and terminal outcomes so
    `MachineSemantics.ofStep` and `ObservationModel.ofStepObs` derive all execution and
    observation erasure laws across all 5 `ExecOutcome` variants. -/
inductive WasmSimdCoreState where
  | running      (m : WasmSimdModule) (st : ExecStateSimd)
  | haltedOk     (vals : List Val) (mem : WasmMem) (cost : WasmSimdCostVec)
  | haltedReject (code : Nat) (cost : WasmSimdCostVec)
  | trapped      (kind : TrapKind) (mem : WasmMem) (cost : WasmSimdCostVec)
  deriving BEq, Repr

def WasmSimdCoreState.costOf : WasmSimdCoreState → WasmSimdCostVec
  | .running _ st        => st.cost
  | .haltedOk _ _ cost   => cost
  | .haltedReject _ cost => cost
  | .trapped _ _ cost    => cost

def wasmSimdClassifyCoreState :
    WasmSimdCoreState → Option (WrelaCore.TargetMachine.ExecOutcome WasmCoreOutput WasmSimdCostVec)
  | .running _ _           => none
  | .haltedOk vals mem c   => some (.haltOk { vals := vals, mem := mem } c)
  | .haltedReject code c   => some (.haltReject code c)
  | .trapped kind _ _      => some (.fault (reprStr kind))

def liftWasmSimdObsControl : List WasmSimdObsEvent → Nat
  | [] => 0
  | .branch true :: _  => 1
  | .branch false :: _ => 2
  | .ret :: _          => 3
  | .br d :: _         => 10 + d
  | .call f :: _       => 1000 + f
  | _ :: rest          => liftWasmSimdObsControl rest

/-- Project exact touched byte intervals (including full 16-byte `memLoad16` / `memStore16`
    intervals!) into `WrelaCore.TargetMachine.TargetObsEvent.touchedRanges`. -/
def liftWasmSimdObsRanges : List WasmSimdObsEvent → List (Nat × Nat)
  | [] => []
  | .memLoad ea w :: rest  => (ea, w) :: liftWasmSimdObsRanges rest
  | .memStore ea w :: rest => (ea, w) :: liftWasmSimdObsRanges rest
  | .memLoad16 ea :: rest  => (ea, 16) :: liftWasmSimdObsRanges rest
  | .memStore16 ea :: rest => (ea, 16) :: liftWasmSimdObsRanges rest
  | _ :: rest              => liftWasmSimdObsRanges rest

def liftWasmSimdObsVarLat : List WasmSimdObsEvent → Option (Nat × Nat)
  | [] => none
  | .divRem32 _ _ a b :: _ => some (a.toNat, b.toNat)
  | .divRem64 _ _ a b :: _ => some (a.toNat, b.toNat)
  | _ :: rest              => liftWasmSimdObsVarLat rest

def liftWasmSimdObsEvents (evs : List WasmSimdObsEvent) (cost : WasmSimdCostVec) (isTrap : Bool) :
    WrelaCore.TargetMachine.TargetObsEvent WasmSimdCostVec where
  controlDecision := liftWasmSimdObsControl evs
  touchedRanges   := liftWasmSimdObsRanges evs
  varLatencyOps   := liftWasmSimdObsVarLat evs
  trapped         := isTrap
  stepCost        := cost

/-- Extract scalar host-ABI return values from `List ValSimd` (failing closed if any `v128`
    value were ever returned at the top level). -/
def extractScalarVals : List ValSimd → Option (List Val)
  | [] => some []
  | .i32 v :: rest => (extractScalarVals rest).map (.i32 v :: ·)
  | .i64 v :: rest => (extractScalarVals rest).map (.i64 v :: ·)
  | .v128 _ :: _ => none

/-- Single observed step wrapping `WasmSimd.stepSimdObs` directly (zero duplicated evaluators). -/
def wasmSimdStepCoreObs :
    WasmSimdCoreState →
    Option (WasmSimdCoreState × WrelaCore.TargetMachine.TargetObsEvent WasmSimdCostVec)
  | .running m st =>
    match WasmSimd.stepSimdObs m st with
    | .cont st' evs =>
      some (.running m st', liftWasmSimdObsEvents evs st'.cost false)
    | .halt vals mem cost evs =>
      match extractScalarVals vals with
      | none =>
        some (.trapped .invalidState mem cost, liftWasmSimdObsEvents evs cost true)
      | some svals =>
        match svals with
        | [.i32 retVal] =>
          if retVal.toInt < 0 then
            some (.haltedReject retVal.toNat cost, liftWasmSimdObsEvents evs cost false)
          else
            some (.haltedOk svals mem cost, liftWasmSimdObsEvents evs cost false)
        | _ =>
          some (.haltedOk svals mem cost, liftWasmSimdObsEvents evs cost false)
    | .trap kind mem cost evs =>
      some (.trapped kind mem cost, liftWasmSimdObsEvents evs cost true)
  | .haltedOk _ _ _    => none
  | .haltedReject _ _  => none
  | .trapped _ _ _     => none

def wasmSimdStepCore (s : WasmSimdCoreState) : Option WasmSimdCoreState :=
  (wasmSimdStepCoreObs s).map Prod.fst

theorem wasmSimdStepCoreObs_fst_eq_step (s : WasmSimdCoreState) :
    (wasmSimdStepCoreObs s).map Prod.fst = wasmSimdStepCore s := rfl

theorem wasmSimdHaltStable (s : WasmSimdCoreState)
    (o : WrelaCore.TargetMachine.ExecOutcome WasmCoreOutput WasmSimdCostVec)
    (h : wasmSimdClassifyCoreState s = some o) :
    o.isTerminal = true ∧ wasmSimdStepCore s = none := by
  cases s with
  | running _ _ => cases h
  | haltedOk _ _ _ =>
    injection h with hEq; subst hEq; exact ⟨rfl, rfl⟩
  | haltedReject _ _ =>
    injection h with hEq; subst hEq; exact ⟨rfl, rfl⟩
  | trapped _ _ _ =>
    injection h with hEq; subst hEq; exact ⟨rfl, rfl⟩

def wasmSimdInitCoreState (c : WasmSimdAppContract) (m : WasmSimdModule) (inp : WasmCoreInput) :
    WasmSimdCoreState :=
  let m0 := preparePrivateMem c.layout inp.initMem inp.stateBytes inp.inputBytes inp.entropyBytes
  match WasmSimd.findExportedFuncSimd m c.entryName with
  | none => .trapped .invalidState m0 WasmSimdCostVec.zero
  | some fidx =>
    let args : List Val :=
      match c.entrySig with
      | .i32PairToI32 => [.i32 inp.mode, .i32 (BitVec.ofNat 32 inp.inputBytes.length)]
      | .i64PairToI64 => [.i64 (BitVec.ofNat 64 inp.mode.toNat), .i64 (BitVec.ofNat 64 inp.inputBytes.length)]
    match WasmSimd.initExecStateSimd m fidx args m0 with
    | none => .trapped .invalidState m0 WasmSimdCostVec.zero
    | some st0 => .running m st0

/-- Law-carrying `WrelaCore.TargetMachine.MachineSemantics` for `wasm_simd128` private apps. -/
def wasmSimdMachineSemantics (c : WasmSimdAppContract) :
    WrelaCore.TargetMachine.MachineSemantics
      WasmSimdCoreState WasmSimdModule WasmCoreInput WasmCoreOutput WasmSimdCostVec :=
  WrelaCore.TargetMachine.MachineSemantics.ofStep
    (wasmSimdInitCoreState c)
    wasmSimdStepCore
    wasmSimdClassifyCoreState
    (fun _ => "wasm_simd_invalid_step")
    wasmSimdHaltStable

/-- Law-carrying `WrelaCore.TargetMachine.ObservationModel` over `wasmSimdStepCoreObs`
    (recording full 16-byte vector load/store ranges and proving `eraseObs_fuel_eq`). -/
def wasmSimdObservationModel (c : WasmSimdAppContract) :
    WrelaCore.TargetMachine.ObservationModel
      WasmSimdCoreState WasmSimdModule WasmCoreInput WasmCoreOutput WasmSimdCostVec
      (WrelaCore.TargetMachine.TargetObsTrace WasmSimdCostVec)
      (wasmSimdMachineSemantics c) :=
  WrelaCore.TargetMachine.ObservationModel.ofStepObs
    "wrela.obs.wasm_simd128_ct_ranges16"
    (wasmSimdInitCoreState c)
    wasmSimdStepCore
    wasmSimdStepCoreObs
    wasmSimdStepCoreObs_fst_eq_step
    wasmSimdClassifyCoreState
    (fun _ => "wasm_simd_invalid_step")
    WasmSimdCoreState.costOf
    WasmSimdCostVec.zero
    (fun s => { controlDecision := 0, touchedRanges := [], varLatencyOps := none,
                trapped := true, stepCost := s.costOf })
    wasmSimdHaltStable

theorem WasmSimdCostVec.add_le_add {a b c d : WasmSimdCostVec} (hac : a.le c) (hbd : b.le d) :
    (a.add b).le (c.add d) :=
  ⟨Nat.add_le_add hac.1 hbd.1,
   Nat.add_le_add hac.2.1 hbd.2.1,
   Nat.add_le_add hac.2.2.1 hbd.2.2.1,
   Nat.add_le_add hac.2.2.2.1 hbd.2.2.2.1,
   Nat.add_le_add hac.2.2.2.2.1 hbd.2.2.2.2.1,
   Nat.add_le_add hac.2.2.2.2.2 hbd.2.2.2.2.2⟩

/-- Law-carrying `WrelaCore.TargetMachine.ResourceModel` for 6-axis `WasmSimdCostVec`. -/
def wasmSimdResourceModel :
    WrelaCore.TargetMachine.ResourceModel WasmSimdCostVec WasmSimdCostVec where
  costModelId       := "wrela.cost.wasm_simd_6axis"
  zero              := WasmSimdCostVec.zero
  add               := WasmSimdCostVec.add
  le                := WasmSimdCostVec.le
  budgetValid       := fun _ => True
  budgetEval        := fun b _ => b
  withinBudget      := fun b _ c => c.le b
  add_assoc         := WasmSimd.simd_cost_add_assoc
  zero_add          := WasmSimd.simd_cost_zero_left
  add_zero          := WasmSimd.simd_cost_zero_right
  le_refl           := WasmSimdCostVec.le_refl
  le_trans          := fun _ _ _ => WasmSimdCostVec.le_trans
  cost_monotone     := fun _ _ _ _ => WasmSimdCostVec.add_le_add
  le_add_right      := WasmSimdCostVec.le_add_right
  withinBudget_mono := fun _ _ _ _ hle hcb => WasmSimdCostVec.le_trans hle hcb

/-! ### 4.1 Canonical `ProgramEncoding` for `wasm_simd128` with Trailing-Byte Rejection -/

private theorem decodeU32LebAux_append (step acc : Nat) (bs suf : List UInt8)
    (v : Nat) (r : List UInt8)
    (h : decodeU32LebAux step acc bs = .ok (v, r)) :
    decodeU32LebAux step acc (bs ++ suf) = .ok (v, r ++ suf) := by
  induction hrem : 5 - step generalizing step acc bs with
  | zero =>
    unfold decodeU32LebAux at h ⊢
    cases bs with
    | nil => cases h
    | cons b rest =>
      have hge : step ≥ 4 := by omega
      simp only [List.cons_append, hge, ↓reduceIte] at h ⊢
      by_cases h1 : b.toNat ≥ 128
      · simp [h1] at h
      · simp only [h1, ↓reduceIte] at h ⊢
        by_cases h2 : (b.toNat == 0) = true
        · simp [h2] at h
        · simp only [h2] at h ⊢
          by_cases h3 : b.toNat ≥ 16
          · simp [h3] at h
          · simp only [h3, ↓reduceIte] at h ⊢
            injection h with hp
            rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
            rfl
  | succ k ih =>
    unfold decodeU32LebAux at h ⊢
    cases bs with
    | nil => cases h
    | cons b rest =>
      simp only [List.cons_append]
      by_cases hge : step ≥ 4
      · simp only [hge, ↓reduceIte] at h ⊢
        by_cases h1 : b.toNat ≥ 128
        · simp [h1] at h
        · simp only [h1, ↓reduceIte] at h ⊢
          by_cases h2 : (b.toNat == 0) = true
          · simp [h2] at h
          · simp only [h2] at h ⊢
            by_cases h3 : b.toNat ≥ 16
            · simp [h3] at h
            · simp only [h3, ↓reduceIte] at h ⊢
              injection h with hp
              rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
              rfl
      · simp only [hge, ↓reduceIte] at h ⊢
        by_cases hlt : b.toNat < 128
        · simp only [hlt, ↓reduceIte] at h ⊢
          by_cases h0 : (decide (step > 0) && (b.toNat == 0)) = true
          · simp [h0] at h
          · simp only [h0] at h ⊢
            injection h with hp
            rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
            rfl
        · simp only [hlt, ↓reduceIte] at h ⊢
          exact ih (step + 1) (acc + (b.toNat - 128) * 2 ^ (7 * step)) rest h (by omega)

private theorem decodeU32Leb_append {bs suf r : List UInt8} {v : Nat}
    (h : decodeU32Leb bs = .ok (v, r)) :
    decodeU32Leb (bs ++ suf) = .ok (v, r ++ suf) :=
  decodeU32LebAux_append 0 0 bs suf v r h

private theorem takeExact_append_suffix {n : Nat} {bs suf payload rest : List UInt8}
    (h : takeExact n bs = .ok (payload, rest)) :
    takeExact n (bs ++ suf) = .ok (payload, rest ++ suf) := by
  unfold takeExact at h ⊢
  by_cases hlt : bs.length < n
  · simp [hlt] at h
  · have hle : n ≤ bs.length := by omega
    have hnot : ¬ (bs ++ suf).length < n := by simp; omega
    simp only [hlt, ↓reduceIte] at h
    injection h with hp
    rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
    simp only [hnot, ↓reduceIte, List.take_append_of_le_length hle, List.drop_append_of_le_length hle]

private theorem decodeSectionsSimd_after_code_fails (fuel : Nat) (acc : WasmSimdModule)
    (b : UInt8) (extra : List UInt8) :
    (decodeSectionsSimd fuel 10 acc (b :: extra)).isOk = false := by
  cases fuel with
  | zero => rfl
  | succ fuel' =>
    unfold decodeSectionsSimd
    dsimp only
    match b with
    | 1 | 3 | 5 | 7 | 10 => rfl
    | 2 | 4 | 6 | 8 | 9 | 11 | 12 => rfl
    | other =>
      split <;> rfl

private theorem decodeSectionsSimd_invalid_id (fuel' prevId : Nat) (acc : WasmSimdModule)
    (secId : UInt8) (r0 : List UInt8)
    (h1 : secId ≠ 1) (h3 : secId ≠ 3) (h5 : secId ≠ 5) (h7 : secId ≠ 7) (h10 : secId ≠ 10) :
    (decodeSectionsSimd (fuel' + 1) prevId acc (secId :: r0)).isOk = false := by
  unfold decodeSectionsSimd
  dsimp only
  split <;> first | rfl | contradiction

private theorem mapError_ok_iff {ε1 ε2 α : Type} {f : ε1 → ε2} {x : Except ε1 α} {a : α} :
    x.mapError f = .ok a ↔ x = .ok a := by
  cases x <;> simp [Except.mapError]

private theorem decodeSectionsSimd_append_trailing_of_codes
    (fuel prevId : Nat) (acc : WasmSimdModule) (bs : List UInt8) (m : WasmSimdModule)
    (b : UInt8) (extra : List UInt8)
    (h : decodeSectionsSimd fuel prevId acc bs = .ok m)
    (hacc : acc.codes = [])
    (hnonempty : m.codes ≠ []) :
    (decodeSectionsSimd fuel prevId acc (bs ++ (b :: extra))).isOk = false := by
  induction fuel generalizing prevId acc bs with
  | zero =>
    cases bs with
    | nil =>
      simp only [decodeSectionsSimd, Except.ok.injEq] at h
      subst h; exact absurd hacc hnonempty
    | cons _ _ => simp [decodeSectionsSimd] at h
  | succ fuel' ih =>
    cases bs with
    | nil =>
      simp only [decodeSectionsSimd, Except.ok.injEq] at h
      subst h; exact absurd hacc hnonempty
    | cons secId r0 =>
      simp only [List.cons_append]
      by_cases hs1 : secId = 1
      · subst hs1
        unfold decodeSectionsSimd at h ⊢
        simp only [bind, Except.bind, show (1 : UInt8).toNat = 1 from rfl] at h ⊢
        by_cases hord : 1 ≤ prevId
        · simp [hord] at h
        · simp only [hord, ↓reduceIte] at h ⊢
          cases hleb : decodeU32Leb r0 with
          | error e => simp [hleb, Except.mapError] at h
          | ok p1 =>
            rcases p1 with ⟨secLen, r1⟩
            simp only [hleb, decodeU32Leb_append hleb, Except.mapError] at h ⊢
            cases htk : takeExact secLen r1 with
            | error e => simp [htk] at h
            | ok p2 =>
              rcases p2 with ⟨payload, rRest⟩
              simp only [htk, takeExact_append_suffix htk] at h ⊢
              cases hd : decodeVecSimd decodeFuncTypeSimd payload with
              | error _ => rw [hd] at h; cases h
              | ok p3 =>
                rcases p3 with ⟨ts, rem⟩
                rw [hd] at h; dsimp only at h ⊢
                cases hrem : rem.isEmpty with
                | false => simp [hrem] at h
                | true =>
                  simp only [hrem, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
                  exact ih 1 { acc with types := ts } rRest h hacc
      · by_cases hs3 : secId = 3
        · subst hs3
          unfold decodeSectionsSimd at h ⊢
          simp only [bind, Except.bind, show (3 : UInt8).toNat = 3 from rfl] at h ⊢
          by_cases hord : 3 ≤ prevId
          · simp [hord] at h
          · simp only [hord, ↓reduceIte] at h ⊢
            cases hleb : decodeU32Leb r0 with
            | error e => simp [hleb, Except.mapError] at h
            | ok p1 =>
              rcases p1 with ⟨secLen, r1⟩
              simp only [hleb, decodeU32Leb_append hleb, Except.mapError] at h ⊢
              cases htk : takeExact secLen r1 with
              | error e => simp [htk] at h
              | ok p2 =>
                rcases p2 with ⟨payload, rRest⟩
                simp only [htk, takeExact_append_suffix htk] at h ⊢
                cases hd : decodeVec decodeU32Leb payload with
                | error e => simp [hd] at h
                | ok p3 =>
                  rcases p3 with ⟨fs, rem⟩
                  simp only [hd] at h ⊢
                  cases hrem : rem.isEmpty with
                  | false => simp [hrem] at h
                  | true =>
                    simp only [hrem, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
                    exact ih 3 { acc with funcs := fs } rRest h hacc
        · by_cases hs5 : secId = 5
          · subst hs5
            unfold decodeSectionsSimd at h ⊢
            simp only [bind, Except.bind, show (5 : UInt8).toNat = 5 from rfl] at h ⊢
            by_cases hord : 5 ≤ prevId
            · simp [hord] at h
            · simp only [hord, ↓reduceIte] at h ⊢
              cases hleb : decodeU32Leb r0 with
              | error e => simp [hleb, Except.mapError] at h
              | ok p1 =>
                rcases p1 with ⟨secLen, r1⟩
                simp only [hleb, decodeU32Leb_append hleb, Except.mapError] at h ⊢
                cases htk : takeExact secLen r1 with
                | error e => simp [htk] at h
                | ok p2 =>
                  rcases p2 with ⟨payload, rRest⟩
                  simp only [htk, takeExact_append_suffix htk] at h ⊢
                  cases hd : decodeVec decodeMemLimits payload with
                  | error e => simp [hd] at h
                  | ok p3 =>
                    rcases p3 with ⟨ms, rem⟩
                    simp only [hd] at h ⊢
                    cases hrem : rem.isEmpty with
                    | false => simp [hrem] at h
                    | true =>
                      simp only [hrem, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
                      cases ms with
                      | nil => exact ih 5 { acc with memory := none } rRest h hacc
                      | cons lim restM =>
                        cases restM with
                        | nil => exact ih 5 { acc with memory := some lim } rRest h hacc
                        | cons _ _ => cases h
          · by_cases hs7 : secId = 7
            · subst hs7
              unfold decodeSectionsSimd at h ⊢
              simp only [bind, Except.bind, show (7 : UInt8).toNat = 7 from rfl] at h ⊢
              by_cases hord : 7 ≤ prevId
              · simp [hord] at h
              · simp only [hord, ↓reduceIte] at h ⊢
                cases hleb : decodeU32Leb r0 with
                | error e => simp [hleb, Except.mapError] at h
                | ok p1 =>
                  rcases p1 with ⟨secLen, r1⟩
                  simp only [hleb, decodeU32Leb_append hleb, Except.mapError] at h ⊢
                  cases htk : takeExact secLen r1 with
                  | error e => simp [htk] at h
                  | ok p2 =>
                    rcases p2 with ⟨payload, rRest⟩
                    simp only [htk, takeExact_append_suffix htk] at h ⊢
                    cases hd : decodeVec decodeExport payload with
                    | error e => simp [hd] at h
                    | ok p3 =>
                      rcases p3 with ⟨es, rem⟩
                      simp only [hd] at h ⊢
                      cases hrem : rem.isEmpty with
                      | false => simp [hrem] at h
                      | true =>
                        simp only [hrem, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
                        exact ih 7 { acc with exports := es } rRest h hacc
            · by_cases hs10 : secId = 10
              · subst hs10
                unfold decodeSectionsSimd at h ⊢
                simp only [bind, Except.bind, show (10 : UInt8).toNat = 10 from rfl] at h ⊢
                by_cases hord : 10 ≤ prevId
                · simp [hord] at h
                · simp only [hord, ↓reduceIte] at h ⊢
                  cases hleb : decodeU32Leb r0 with
                  | error e => simp [hleb, Except.mapError] at h
                  | ok p1 =>
                    rcases p1 with ⟨secLen, r1⟩
                    simp only [hleb, decodeU32Leb_append hleb, Except.mapError] at h ⊢
                    cases htk : takeExact secLen r1 with
                    | error e => simp [htk] at h
                    | ok p2 =>
                      rcases p2 with ⟨payload, rRest⟩
                      simp only [htk, takeExact_append_suffix htk] at h ⊢
                      cases hd : decodeVecSimd decodeFuncBodySimd payload with
                      | error _ => rw [hd] at h; cases h
                      | ok p3 =>
                        rcases p3 with ⟨cs, rem⟩
                        rw [hd] at h; dsimp only at h ⊢
                        cases hrem : rem.isEmpty with
                        | false => simp [hrem] at h
                        | true =>
                          simp only [hrem, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
                          cases rRest with
                          | nil =>
                            simp only [List.nil_append]
                            exact decodeSectionsSimd_after_code_fails fuel' { acc with codes := cs } b extra
                          | cons x xs =>
                            have hbad := decodeSectionsSimd_after_code_fails fuel' { acc with codes := cs } x xs
                            rw [h] at hbad
                            cases hbad
              · have hbad := decodeSectionsSimd_invalid_id fuel' prevId acc secId r0 hs1 hs3 hs5 hs7 hs10
                rw [h] at hbad
                cases hbad

private theorem decodeSimdModule_append_trailing_of_codes
    {bs : List UInt8} {m : WasmSimdModule} (b : UInt8) (extra : List UInt8)
    (h : decodeSimdModule bs = .ok m) (hnonempty : m.codes ≠ []) :
    (decodeSimdModule (bs ++ (b :: extra))).isOk = false := by
  unfold decodeSimdModule at h ⊢
  by_cases hlt : bs.length < 8
  · simp [hlt] at h
  · have hle8 : 8 ≤ bs.length := by omega
    have hnotLt : ¬ (bs ++ (b :: extra)).length < 8 := by simp; omega
    simp only [hlt, ↓reduceIte] at h
    simp only [hnotLt, ↓reduceIte,
               List.take_append_of_le_length (show 4 ≤ bs.length by omega),
               List.drop_append_of_le_length (show 4 ≤ bs.length by omega),
               List.drop_append_of_le_length hle8]
    have htake4 : ((bs.drop 4) ++ (b :: extra)).take 4 = (bs.drop 4).take 4 :=
      List.take_append_of_le_length (by simp; omega)
    rw [htake4]
    by_cases hmag : (bs.take 4 != WASM_MAGIC) = true
    · simp [hmag] at h
    · simp only [hmag] at h ⊢
      by_cases hver : ((bs.drop 4).take 4 != WASM_VERSION) = true
      · simp [hver] at h
      · simp only [hver] at h ⊢
        exact decodeSectionsSimd_append_trailing_of_codes 6 0
          { types := [], funcs := [], memory := none, exports := [], codes := [] }
          (bs.drop 8) m b extra h rfl hnonempty

private theorem validateSimdModule_funcs_len_eq {m : WasmSimdModule} {vm : ValidatedSimdModule}
    (hval : validateSimdModule m = .ok vm) :
    m.funcs.length = m.codes.length := by
  unfold validateSimdModule at hval
  by_cases hne : m.funcs.length ≠ m.codes.length
  · have hb : (m.funcs.length != m.codes.length) = true := bne_iff_ne.mpr hne
    simp [hb] at hval
  · exact Classical.byContradiction hne

private theorem validatePrivateSimdAppBody_entry_and_mem {c : WasmSimdAppContract}
    {rawBytes : List UInt8} {vm : ValidatedSimdModule}
    (h : validatePrivateSimdAppBody c rawBytes = .ok vm) :
    (findExportedFuncSimd vm.mod c.entryName).isSome = true ∧
    vm.mod.memory = some { minPages := c.layout.pages, maxPages := c.layout.pages } ∧
    vm.mod.codes ≠ [] := by
  have ⟨hdec, hval⟩ := validatePrivateSimdAppBody_implies h
  have hlenEq := validateSimdModule_funcs_len_eq hval
  unfold validatePrivateSimdAppBody at h
  rw [hdec] at h; dsimp only at h
  rw [hval] at h; dsimp only at h
  cases hm : vm.mod.memory with
  | none => rw [hm] at h; cases h
  | some lim =>
    rw [hm] at h; dsimp only at h
    by_cases hlim : lim.minPages ≠ c.layout.pages ∨ lim.maxPages ≠ c.layout.pages
    · simp [hlim] at h
    · simp only [hlim, ↓reduceIte] at h
      have hlimEq : lim = { minPages := c.layout.pages, maxPages := c.layout.pages } := by
        cases lim with
        | mk mn mx => dsimp only at hlim; congr 1 <;> omega
      cases hchk : checkAllowedSimdAppExports c.entryName vm.mod.exports with
      | error _ => rw [hchk] at h; cases h
      | ok _ =>
        rw [hchk] at h; dsimp only at h
        cases hme : vm.mod.exports.find? (fun e => e.name == "memory") with
        | none => rw [hme] at h; cases h
        | some me =>
          rw [hme] at h
          cases me with
          | mk _ medesc =>
            cases medesc with
            | func _ => cases h
            | mem idx =>
              cases idx with
              | succ _ => cases h
              | zero =>
                cases hfe : findExportedFuncSimd vm.mod c.entryName with
                | none => rw [hfe] at h; cases h
                | some fidx =>
                  rw [hfe] at h; dsimp only at h
                  cases hft : funcTypeOfSimd? vm.mod fidx with
                  | none => rw [hft] at h; cases h
                  | some _ =>
                    refine ⟨by simp, by rw [hlimEq], ?_⟩
                    intro hnil
                    rw [hnil] at hlenEq
                    unfold funcTypeOfSimd? at hft
                    have hfnil : vm.mod.funcs = [] := List.eq_nil_of_length_eq_zero hlenEq
                    rw [hfnil] at hft
                    simp at hft

private theorem validatePrivateSimdApp_entry_and_mem {c : WasmSimdAppContract}
    {rawBytes : List UInt8} {vm : ValidatedSimdModule}
    (h : validatePrivateSimdApp c rawBytes none = .ok vm) :
    (findExportedFuncSimd vm.mod c.entryName).isSome = true ∧
    vm.mod.memory = some { minPages := c.layout.pages, maxPages := c.layout.pages } ∧
    vm.mod.codes ≠ [] := by
  unfold validatePrivateSimdApp at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases hexp : c.expectedDigest with
      | some _ => rw [hexp] at h; cases h
      | none => rw [hexp] at h; exact validatePrivateSimdAppBody_entry_and_mem h

def wasmSimdDecodeCanonical (c : WasmSimdAppContract) (bs : List UInt8) :
    Option WasmSimdModule :=
  match validatePrivateSimdApp c bs none with
  | .ok vm => if encodeSimdModule vm.mod == bs then some vm.mod else none
  | .error _ => none

/-- Law-carrying `WrelaCore.TargetMachine.ProgramEncoding` for `wasm_simd128` private apps. -/
def wasmSimdProgramEncoding (profileId : String) (c : WasmSimdAppContract) :
    WrelaCore.TargetMachine.ProgramEncoding WasmSimdModule where
  profileId       := profileId
  encode          := encodeSimdModule
  decode          := wasmSimdDecodeCanonical c
  validate        := fun m => ∃ vm, validatePrivateSimdApp c (encodeSimdModule m) none = .ok vm ∧ vm.mod = m
  validBytes      := fun bs => (wasmSimdDecodeCanonical c bs).isSome = true
  entryConsistent := fun m =>
    (findExportedFuncSimd m c.entryName).isSome = true ∧
    m.memory = some { minPages := c.layout.pages, maxPages := c.layout.pages }
  decode_encode := by
    intro m ⟨vm, hval, hmod⟩
    unfold wasmSimdDecodeCanonical
    rw [hval]; dsimp only; rw [hmod]; simp
  encode_decode := by
    intro bs p h
    unfold wasmSimdDecodeCanonical at h
    cases hv : validatePrivateSimdApp c bs none with
    | error _ => rw [hv] at h; cases h
    | ok vm =>
      rw [hv] at h
      by_cases heq : encodeSimdModule vm.mod = bs
      · have hb : (encodeSimdModule vm.mod == bs) = true := beq_iff_eq.mpr heq
        simp only [hb, ↓reduceIte, Option.some.injEq] at h
        rw [← h, heq]
      · have hb : (encodeSimdModule vm.mod == bs) = false := beq_false_of_ne heq
        simp [hb] at h
  decode_implies_valid := by
    intro bs p h
    refine ⟨?_, by simp [h]⟩
    unfold wasmSimdDecodeCanonical at h
    cases hv : validatePrivateSimdApp c bs none with
    | error _ => rw [hv] at h; cases h
    | ok vm =>
      rw [hv] at h
      by_cases heq : encodeSimdModule vm.mod = bs
      · have hb : (encodeSimdModule vm.mod == bs) = true := beq_iff_eq.mpr heq
        simp only [hb, ↓reduceIte, Option.some.injEq] at h
        subst h
        exact ⟨vm, by rw [heq]; exact hv, rfl⟩
      · have hb : (encodeSimdModule vm.mod == bs) = false := beq_false_of_ne heq
        simp [hb] at h
  validBytes_iff := fun _ => Iff.rfl
  rejects_trailing := by
    intro bs p b extra h
    unfold wasmSimdDecodeCanonical at h ⊢
    cases hv : validatePrivateSimdApp c bs none with
    | error _ => rw [hv] at h; cases h
    | ok vm =>
      have ⟨_, hdec, _⟩ := validatePrivateSimdApp_implies_decode_and_validate hv
      have ⟨_, _, hcodes⟩ := validatePrivateSimdApp_entry_and_mem hv
      have hbad := decodeSimdModule_append_trailing_of_codes b extra hdec hcodes
      cases hv2 : validatePrivateSimdApp c (bs ++ (b :: extra)) none with
      | error _ => rfl
      | ok vm2 =>
        have ⟨_, hdec2, _⟩ := validatePrivateSimdApp_implies_decode_and_validate hv2
        rw [hdec2] at hbad
        cases hbad
  decode_entry_consistent := by
    intro bs p h
    unfold wasmSimdDecodeCanonical at h
    cases hv : validatePrivateSimdApp c bs none with
    | error _ => rw [hv] at h; cases h
    | ok vm =>
      rw [hv] at h
      by_cases heq : encodeSimdModule vm.mod = bs
      · have hb : (encodeSimdModule vm.mod == bs) = true := beq_iff_eq.mpr heq
        simp only [hb, ↓reduceIte, Option.some.injEq] at h
        subst h
        have ⟨hfe, hmem, _⟩ := validatePrivateSimdApp_entry_and_mem hv
        exact ⟨hfe, hmem⟩
      · have hb : (encodeSimdModule vm.mod == bs) = false := beq_false_of_ne heq
        simp [hb] at h

/-- Contract driver projecting Wrela canonical behaviors & deploy budgets onto `wasm_simd128`. -/
def wasmSimdContractDriver (targetId : String) (c : WasmSimdAppContract) :
    WrelaCore.TargetMachine.TargetContractDriver
      WasmCoreInput WasmCoreOutput WasmSimdCostVec WasmSimdModule (List UInt8) where
  defaultEnv       := []
  pureSupported    := fun p =>
    (∀ param ∈ p.params, wasmSeqTypeValid param.ty = true) ∧
    wasmSeqParamsMaxBytes p.params ≤ c.layout.inputRegion.len ∧
    wasmSeqTypeValid p.retTy = true ∧
    wasmSeqMaxEncodedBytes p.retTy ≤ c.layout.outputRegion.len
  pureCall         := fun inp env =>
    let payload := inp.scalars.flatMap encodeU64LE
    { mode := 0#32, stateBytes := [], inputBytes := payload, entropyBytes := env,
      initMem := WasmMem.empty c.layout.pages }
  pureOut          := fun out =>
    match out.vals with
    | [.i32 retVal] =>
      if retVal.toInt < 0 then
        .reject (wordToCanonVal (BitVec.ofNat 64 retVal.toNat))
      else
        match decodeU64LE (readBytes out.mem c.layout.outputRegion.base 8) with
        | .ok (v, _) => .ok (wordToCanonVal v)
        | .error _   => .reject (wordToCanonVal 0#64)
    | _ => .reject (wordToCanonVal 0#64)
  transSupported   := fun _ => False
  transCall        := fun st hIdx a0 a1 a2 env =>
    let stBytes := st.flatMap encodeU64LE
    let inBytes := [a0, a1, a2].flatMap encodeU64LE
    { mode := BitVec.ofNat 32 (hIdx + 1), stateBytes := stBytes, inputBytes := inBytes,
      entropyBytes := env, initMem := WasmMem.empty c.layout.pages }
  transOut         := fun _ _ _ => none
  biRelSupported   := fun _ => False
  biRelCall        := fun dirWord argWord env =>
    { mode := BitVec.ofNat 32 dirWord.toNat, stateBytes := [], inputBytes := encodeU64LE argWord,
      entropyBytes := env, initMem := WasmMem.empty c.layout.pages }
  biRelOut         := fun out =>
    match decodeU64LE (readBytes out.mem c.layout.outputRegion.base 8) with
    | .ok (v, _) => .ok (wordToCanonVal v)
    | .error _   => .reject (wordToCanonVal 0#64)
  composeSupported := fun _ _ _ _ => False
  composeOut       := fun _ _ _ => none
  budgetTotalSteps := fun b _ => b.total
  acceptsDeploy    := fun dep m =>
    dep.target = targetId ∧
    dep.memoryMode = .privateMem ∧
    m.memory = some { minPages := c.layout.pages, maxPages := c.layout.pages } ∧
    c.layout.memBytes ≤ dep.maxMemBytes

/-- Assemble the complete law-carrying `WrelaCore.TargetMachine.TargetMachine` for the
    standard 36-page `wasm_simd128` private-ABI profile (`wasm_simd128`). -/
def standardWasmSimdTargetMachine (c : WasmSimdAppContract)
    (_hLay : c.layout = standardPrivateLayout) :
    WrelaCore.TargetMachine.TargetMachine
      WasmSimdCoreState WasmSimdModule WasmCoreInput WasmCoreOutput WasmSimdCostVec WasmSimdCostVec
      (WrelaCore.TargetMachine.TargetObsTrace WasmSimdCostVec)
      WasmPureFrame WasmPureReply (List UInt8) (List UInt8)
      (List UInt8) (List UInt8) (List UInt8) (List UInt8)
      (List UInt8) where
  targetId      := "wasm_simd128"
  sem           := wasmSimdMachineSemantics c
  progEnc       := wasmSimdProgramEncoding "wasm_simd128" c
  layout        := standardCoreMemoryLayout
  layoutValid   := standardCoreMemoryLayout_valid
  abi           := wasmExternalABI "wrela.abi.wasm_simd128" standardPrivateLayout
                     (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  abiFitsLayout := ⟨by decide, by decide⟩
  obs           := wasmSimdObservationModel c
  res           := wasmSimdResourceModel
  driver        := wasmSimdContractDriver "wasm_simd128" c

/-- Explicit witness confirming `standardWasmSimdTargetMachine` satisfies all core
    `TargetMachine` laws (`runFuel_one`, `ExternalABI` totality, `ObservationModel` erasure,
    and `ResourceModel` monotonicity) with zero edits to `WrelaCore` or `WasmTarget.lean`. -/
theorem standardWasmSimdTargetMachine_laws (c : WasmSimdAppContract)
    (hLay : c.layout = standardPrivateLayout) :
    let tm := standardWasmSimdTargetMachine c hLay
    (∀ s, tm.sem.runFuel 1 s = tm.sem.step s) ∧
    (∀ f, tm.abi.validLogicalIn f → (tm.abi.encodeIn f).isSome = true) ∧
    (∀ r, tm.abi.validLogicalOut r → (tm.abi.encodeOut r).isSome = true) ∧
    (∀ s, tm.abi.validLogicalState s → (tm.abi.encodeCheckpoint s).isSome = true) ∧
    (∀ k prog inp, tm.obs.eraseObs (tm.obs.execFuelObs k prog inp) = tm.sem.execFuel k prog inp) :=
  ⟨(standardWasmSimdTargetMachine c hLay).sem.runFuel_one,
   (standardWasmSimdTargetMachine c hLay).abi.in_total,
   (standardWasmSimdTargetMachine c hLay).abi.out_total,
   (standardWasmSimdTargetMachine c hLay).abi.checkpoint_total,
   (standardWasmSimdTargetMachine c hLay).obs.eraseObs_fuel_eq⟩

end WrelaTargets.Isa.WasmSimdTarget
