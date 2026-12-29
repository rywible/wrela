/-
  WrelaTargets.Isa.WasmSharedRegionsTarget: Tier 0B Checked Level 3 `shared_regions`
  Target Binding (`wasm_shared_regions` & `wasm_shared_regions_simd128`), Canonical
  Obligation Bridge (`TotalCorrectWasmSharedRegionsCanon`,
  `WithinBudgetWasmSharedRegionsCanon`), Cross-Profile Separation Theorems, and
  Law-Carrying `TargetMachine` Instantiation.

  CRITICAL ISOLATION GUARANTEE:
  - Imports `WrelaCore.Core.Canonical`, `WrelaCore.TargetMachine`,
    `WrelaTargets.Isa.Wasm`, `WrelaTargets.Isa.WasmTarget`,
    `WrelaTargets.Isa.WasmSeqTarget`, `WrelaTargets.Isa.WasmSimd`,
    `WrelaTargets.Isa.WasmSimdTarget`, and `WrelaTargets.Isa.WasmSharedRegions`.
  - ZERO modifications to `WrelaCore`, `Wasm.lean`, `WasmTarget.lean`,
    `WasmSeqTarget.lean`, `WasmSimd.lean`, or `WasmSimdTarget.lean`.
  - Preserves `core_kernel_id` and private `wasm_int` / `wasm_simd128` refusal
    of shared-memory imports unconditionally.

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
import WrelaTargets.Isa.WasmSimdTarget
import WrelaTargets.Isa.WasmSharedRegions

namespace WrelaTargets.Isa.WasmSharedRegionsTarget

open WrelaTargets.Isa.Wasm
open WrelaTargets.Isa.WasmTarget
open WrelaTargets.Isa.WasmSeqTarget
open WrelaTargets.Isa.WasmSimd
open WrelaTargets.Isa.WasmSimdTarget
open WrelaTargets.Isa.WasmSharedRegions
open WrelaCore.Core.Canonical
open WrelaCore.Core.RelationalContract

/-! ## 1. Level 3 `shared_regions` Profiles & Feature Contracts -/

/-- Checked Level 3 `shared_regions` execution profiles (scalar & integer SIMD128). -/
inductive WasmSharedRegionsExecProfile where
  | wasm_shared_regions_scalar
  | wasm_shared_regions_simd128
  deriving DecidableEq, BEq, Repr

/-- Canonical target name matching `tcb/wrela-admit` `TargetDescriptor::for_registered_target`. -/
def WasmSharedRegionsExecProfile.targetName : WasmSharedRegionsExecProfile → String
  | .wasm_shared_regions_scalar  => "wasm_shared_regions"
  | .wasm_shared_regions_simd128 => "wasm_shared_regions_simd128"

/-- Explicit machine-checked feature contract for Level 3 `shared_regions` profiles:
    - Strictly ONE fixed-size shared linear memory import (`"env"."memory"`),
    - Zero internal memory section, zero start/data/table/global sections,
    - Zero guest atomics (`0xFE`), zero `memory.grow`, zero floats, zero relaxed SIMD,
    - Zero `v128` across the exported host ABI boundary. -/
structure WasmSharedRegionsProfileFeatures where
  hasSimd128          : Bool
  sharedMemoryOnly    : Bool
  relaxedSimdAllowed  : Bool
  guestAtomicsAllowed : Bool
  floatOpsAllowed     : Bool
  v128ExportAllowed   : Bool
  allowedImportMod    : String
  allowedImportField  : String
  deriving DecidableEq, BEq, Repr

def WasmSharedRegionsExecProfile.features :
    WasmSharedRegionsExecProfile → WasmSharedRegionsProfileFeatures
  | .wasm_shared_regions_scalar =>
    { hasSimd128          := false
      sharedMemoryOnly    := true
      relaxedSimdAllowed  := false
      guestAtomicsAllowed := false
      floatOpsAllowed     := false
      v128ExportAllowed   := false
      allowedImportMod    := L3_IMPORT_MOD_NAME
      allowedImportField  := L3_IMPORT_FIELD_NAME }
  | .wasm_shared_regions_simd128 =>
    { hasSimd128          := true
      sharedMemoryOnly    := true
      relaxedSimdAllowed  := false
      guestAtomicsAllowed := false
      floatOpsAllowed     := false
      v128ExportAllowed   := false
      allowedImportMod    := L3_IMPORT_MOD_NAME
      allowedImportField  := L3_IMPORT_FIELD_NAME }

theorem wasmSharedRegionsScalar_profile_feature_contract :
    let f := WasmSharedRegionsExecProfile.wasm_shared_regions_scalar.features
    f.hasSimd128 = false ∧
    f.sharedMemoryOnly = true ∧
    f.relaxedSimdAllowed = false ∧
    f.guestAtomicsAllowed = false ∧
    f.floatOpsAllowed = false ∧
    f.v128ExportAllowed = false ∧
    f.allowedImportMod = "env" ∧
    f.allowedImportField = "memory" :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem wasmSharedRegionsSimd_profile_feature_contract :
    let f := WasmSharedRegionsExecProfile.wasm_shared_regions_simd128.features
    f.hasSimd128 = true ∧
    f.sharedMemoryOnly = true ∧
    f.relaxedSimdAllowed = false ∧
    f.guestAtomicsAllowed = false ∧
    f.floatOpsAllowed = false ∧
    f.v128ExportAllowed = false ∧
    f.allowedImportMod = "env" ∧
    f.allowedImportField = "memory" :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 2. Checked Level 3 Worker Contract & Static Binary Validator -/

/-- Default 64 MiB (1024 × 64 KiB) Level 3 shared linear memory page count. -/
def DEFAULT_L3_SHARED_PAGES : Nat := 1024

/-- Fixed host-supplied scalar worker entry signature for Level 3 matrix slices:
    `run_slice(availPtr, reqPtr, outBase, scratchPtr, hStart, hEnd, numRows : i32) -> i64`. -/
def l3MatrixEntryFuncType : FuncTypeSimd :=
  { params  := [.i32, .i32, .i32, .i32, .i32, .i32, .i32]
    results := [.i64] }

/-- Checked Level 3 `shared_regions` application contract bound in every `Challenge.lean`. -/
structure WasmSharedRegionsAppContract where
  profile        : WasmSharedRegionsExecProfile := .wasm_shared_regions_scalar
  pages          : Nat := DEFAULT_L3_SHARED_PAGES
  entryName      : String := "run_slice"
  minWorkers     : Nat := 1
  maxWorkers     : Nat := 4
  expectedDigest : Option (List UInt8) := none
  fuelLimit      : Nat
  costBound      : WasmSimdCostVec
  deriving DecidableEq, BEq, Repr

def WasmSharedRegionsAppContract.memBytes (c : WasmSharedRegionsAppContract) : Nat :=
  c.pages * WASM_PAGE_SIZE

/-- Explicit structural rejection categories for `validateSharedRegionsApp`. -/
inductive WasmSharedRegionsValidationErr where
  | invalidPages (pages : Nat)
  | invalidWorkerRange (minW maxW : Nat)
  | invalidEntryName (name : String)
  | digestMismatch
  | decodeFailed (err : DecodeL3Err)
  | validateFailed (err : ValidateL3Err)
  | sharedPagesMismatch (expected actualMin actualMax : Nat)
  | simdForbiddenInScalarProfile
  | missingEntryExport (name : String)
  | wrongEntrySignature (expected actual : FuncTypeSimd)
  | unexpectedExport (name : String)
  deriving DecidableEq, BEq, Repr

def checkAllowedL3Exports (entryName : String) :
    List Export → Except WasmSharedRegionsValidationErr Unit
  | [] => .ok ()
  | e :: rest =>
    if e.name ≠ entryName then
      .error (.unexpectedExport e.name)
    else
      checkAllowedL3Exports entryName rest

def validateSharedRegionsAppBody (c : WasmSharedRegionsAppContract) (rawBytes : List UInt8) :
    Except WasmSharedRegionsValidationErr ValidatedSharedRegionModule :=
  match WasmSharedRegions.decodeSharedRegionModule rawBytes with
  | .error e => .error (.decodeFailed e)
  | .ok m =>
    match WasmSharedRegions.validateSharedRegionModule m with
    | .error e => .error (.validateFailed e)
    | .ok vm =>
      let lim := m.sharedImport.limits
      if lim.minPages ≠ c.pages ∨ lim.maxPages ≠ c.pages then
        .error (.sharedPagesMismatch c.pages lim.minPages lim.maxPages)
      else if c.profile == .wasm_shared_regions_scalar && !m.isScalarOnly then
        .error .simdForbiddenInScalarProfile
      else
        match checkAllowedL3Exports c.entryName m.exports with
        | .error e => .error e
        | .ok () =>
          match WasmSimd.findExportedFuncSimd m.toExecModule c.entryName with
          | none => .error (.missingEntryExport c.entryName)
          | some fidx =>
            match WasmSimd.funcTypeOfSimd? m.toExecModule fidx with
            | none => .error (.missingEntryExport c.entryName)
            | some actualTy =>
              if actualTy ≠ l3MatrixEntryFuncType then
                .error (.wrongEntrySignature l3MatrixEntryFuncType actualTy)
              else
                .ok vm

/-- Validate raw `.wasm` bytes against a checked Level 3 `WasmSharedRegionsAppContract`.
    Strictly enforces:
    - bounded page count (`1 ≤ pages ≤ MAX_L3_PAGES`) and valid worker range (`1 ≤ minW ≤ maxW`),
    - fixed entry `"run_slice"` with exact 7-`i32` -> `i64` scalar signature,
    - exact 32-byte digest match whenever `c.expectedDigest = some expD`,
    - `WasmSharedRegions.decodeSharedRegionModule` (strictly ONE `"env"."memory"` shared import,
      no internal memory section, no guest atomics `0xFE`, no `memory.grow`, no start/data/floats/
      relaxed SIMD),
    - `WasmSharedRegions.validateSharedRegionModule` (typed stack/alignment, no `v128` exports),
    - scalar-only opcode check when `c.profile = .wasm_shared_regions_scalar`,
    - exports strictly `{c.entryName}`. -/
def validateSharedRegionsApp (c : WasmSharedRegionsAppContract) (rawBytes : List UInt8)
    (actualDigest : Option (List UInt8) := none) :
    Except WasmSharedRegionsValidationErr ValidatedSharedRegionModule :=
  if c.pages < 1 ∨ c.pages > MAX_L3_PAGES then
    .error (.invalidPages c.pages)
  else if c.minWorkers < 1 ∨ c.minWorkers > c.maxWorkers then
    .error (.invalidWorkerRange c.minWorkers c.maxWorkers)
  else if c.entryName ≠ "run_slice" then
    .error (.invalidEntryName c.entryName)
  else
    match c.expectedDigest with
    | some expD =>
      match actualDigest with
      | some actD =>
        if actD ≠ expD then .error .digestMismatch
        else validateSharedRegionsAppBody c rawBytes
      | none => .error .digestMismatch
    | none => validateSharedRegionsAppBody c rawBytes

private theorem validateSharedRegionModule_props {m : SharedRegionModule}
    {vm : ValidatedSharedRegionModule}
    (hval : WasmSharedRegions.validateSharedRegionModule m = .ok vm) :
    vm.mod = m ∧ m.funcs.length = m.codes.length := by
  unfold WasmSharedRegions.validateSharedRegionModule at hval
  simp only [bind, Except.bind, pure, Except.pure] at hval
  split at hval
  · cases hval
  · split at hval
    · cases hval
    · split at hval
      · cases hval
      · split at hval
        · cases hval
        · rename_i _ _ _ _
          by_cases hlen : m.funcs.length ≠ m.codes.length
          · have hb : (m.funcs.length != m.codes.length) = true := bne_iff_ne.mpr hlen
            simp [hb] at hval
          · have hlenEq : m.funcs.length = m.codes.length := Classical.byContradiction hlen
            have hb : (m.funcs.length != m.codes.length) = false := by
              simp [hlenEq]
            simp only [hb, Bool.false_eq_true, ↓reduceIte] at hval
            split at hval
            · cases hval
            · split at hval
              · cases hval
              · split at hval
                · cases hval
                · split at hval
                  · cases hval
                  · injection hval with hEq
                    exact ⟨by rw [← hEq], hlenEq⟩

private theorem validateSharedRegionsAppBody_implies {c : WasmSharedRegionsAppContract}
    {rawBytes : List UInt8} {vm : ValidatedSharedRegionModule}
    (h : validateSharedRegionsAppBody c rawBytes = .ok vm) :
    WasmSharedRegions.decodeSharedRegionModule rawBytes = .ok vm.mod ∧
    WasmSharedRegions.validateSharedRegionModule vm.mod = .ok vm ∧
    (c.profile = .wasm_shared_regions_scalar → vm.mod.isScalarOnly = true) ∧
    vm.mod.sharedImport.limits = { minPages := c.pages, maxPages := c.pages } ∧
    (WasmSimd.findExportedFuncSimd vm.mod.toExecModule c.entryName).isSome = true ∧
    vm.mod.codes ≠ [] := by
  unfold validateSharedRegionsAppBody at h
  cases hdec : WasmSharedRegions.decodeSharedRegionModule rawBytes with
  | error _ => rw [hdec] at h; cases h
  | ok m =>
    rw [hdec] at h; dsimp only at h
    cases hval : WasmSharedRegions.validateSharedRegionModule m with
    | error _ => rw [hval] at h; cases h
    | ok vm' =>
      rw [hval] at h; dsimp only at h
      have ⟨hmod, hlenEq⟩ := validateSharedRegionModule_props hval
      have hlimCond : ¬ (m.sharedImport.limits.minPages ≠ c.pages ∨ m.sharedImport.limits.maxPages ≠ c.pages) := by
        intro hbad; simp [hbad] at h
      simp only [hlimCond, ↓reduceIte] at h
      have hlimEq : m.sharedImport.limits = { minPages := c.pages, maxPages := c.pages } := by
        cases hlim : m.sharedImport.limits with
        | mk mn mx =>
          rw [hlim] at hlimCond
          dsimp only at hlimCond
          congr 1 <;> omega
      have hscCond : ¬ ((c.profile == .wasm_shared_regions_scalar && !m.isScalarOnly) = true) := by
        intro hbad; simp [hbad] at h
      simp only [hscCond] at h
      cases hchk : checkAllowedL3Exports c.entryName m.exports with
      | error _ => rw [hchk] at h; cases h
      | ok _ =>
        rw [hchk] at h; dsimp only at h
        cases hfe : WasmSimd.findExportedFuncSimd m.toExecModule c.entryName with
        | none => rw [hfe] at h; cases h
        | some fidx =>
          rw [hfe] at h; dsimp only at h
          cases hft : WasmSimd.funcTypeOfSimd? m.toExecModule fidx with
          | none => rw [hft] at h; cases h
          | some aty =>
            rw [hft] at h; dsimp only at h
            by_cases hty : aty = l3MatrixEntryFuncType
            · simp only [hty, ne_eq, not_true_eq_false, ↓reduceIte] at h
              injection h with hvmEq
              subst hvmEq
              rw [hmod]
              refine ⟨rfl, hval, ?_, hlimEq, by simp [hfe], ?_⟩
              · intro hprof
                rw [hprof] at hscCond
                cases hs : m.isScalarOnly with
                | true => rfl
                | false =>
                  exfalso
                  apply hscCond
                  rw [hs]; rfl
              · intro hnil
                rw [hnil] at hlenEq
                have hfnil : m.funcs = [] := List.eq_nil_of_length_eq_zero hlenEq
                unfold WasmSimd.funcTypeOfSimd? SharedRegionModule.toExecModule at hft
                rw [hfnil] at hft
                simp at hft
            · simp only [hty, ne_eq, not_false_eq_true, ↓reduceIte] at h
              cases h

theorem validateSharedRegionsApp_implies {c : WasmSharedRegionsAppContract}
    {rawBytes : List UInt8} {actualDigest : Option (List UInt8)}
    {vm : ValidatedSharedRegionModule}
    (h : validateSharedRegionsApp c rawBytes actualDigest = .ok vm) :
    1 ≤ c.pages ∧ c.pages ≤ MAX_L3_PAGES ∧
    1 ≤ c.minWorkers ∧ c.minWorkers ≤ c.maxWorkers ∧
    c.entryName = "run_slice" ∧
    WasmSharedRegions.decodeSharedRegionModule rawBytes = .ok vm.mod ∧
    WasmSharedRegions.validateSharedRegionModule vm.mod = .ok vm ∧
    (c.profile = .wasm_shared_regions_scalar → vm.mod.isScalarOnly = true) ∧
    vm.mod.sharedImport.limits = { minPages := c.pages, maxPages := c.pages } ∧
    (WasmSimd.findExportedFuncSimd vm.mod.toExecModule c.entryName).isSome = true ∧
    vm.mod.codes ≠ [] := by
  unfold validateSharedRegionsApp at h
  split at h
  · cases h
  · rename_i hp
    split at h
    · cases h
    · rename_i hw
      split at h
      · cases h
      · rename_i he
        have hBody : validateSharedRegionsAppBody c rawBytes = .ok vm := by
          cases hexp : c.expectedDigest with
          | none => rw [hexp] at h; exact h
          | some expD =>
            rw [hexp] at h
            cases hact : actualDigest with
            | none => rw [hact] at h; cases h
            | some actD =>
              rw [hact] at h
              by_cases hne : actD = expD
              · simp only [hne, ne_eq, not_true_eq_false, ↓reduceIte] at h; exact h
              · simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte] at h; cases h
        have hB := validateSharedRegionsAppBody_implies hBody
        refine ⟨by omega, by omega, by omega, by omega, Classical.byContradiction he,
          hB.1, hB.2.1, hB.2.2.1, hB.2.2.2.1, hB.2.2.2.2.1, hB.2.2.2.2.2⟩

/-- **Private-Profile Refusal Theorem (`private_profiles_refuse_shared_regions_binary`)**:
    Every raw `.wasm` binary accepted by `decodeSharedRegionModule` (and hence every binary
    accepted by `validateSharedRegionsApp`) is UNCONDITIONALLY rejected by BOTH private
    `wasm_int` (`Wasm.decodeModule`) AND private `wasm_simd128` (`WasmSimd.decodeSimdModule`),
    keeping private G2 refusal of shared-memory imports 100% intact. -/
theorem private_profiles_refuse_shared_regions_binary (bs : List UInt8) (m : SharedRegionModule)
    (hdec : decodeSharedRegionModule bs = .ok m) :
    (Wasm.decodeModule bs).isOk = false ∧
    (WasmSimd.decodeSimdModule bs).isOk = false :=
  WasmSharedRegions.private_profile_rejects_shared_import.1 bs m hdec

/-! ## 3. Checked Balanced Host Partition & Matrix Shared-Regions Layout -/

/-- Balanced contiguous host partition start for worker `i` (`0 < W`). -/
def l3SliceStart (H W i : Nat) : Nat :=
  (H / W) * i + min i (H % W)

/-- Number of host rows owned by worker `i` (`0` for surplus workers when `i ≥ H`). -/
def l3SliceHosts (H W i : Nat) : Nat :=
  H / W + if i < H % W then 1 else 0

/-- Exclusive ending host index owned by worker `i`. -/
def l3SliceEnd (H W i : Nat) : Nat :=
  l3SliceStart H W i + l3SliceHosts H W i

/-- Round up to the next 4-byte boundary for naturally aligned scratch slots. -/
def l3Align4 (n : Nat) : Nat :=
  ((n + 3) / 4) * 4

/-- Total physical byte footprint of the Level 3 matrix shared memory layout:
    `[0, 4*H + 4*J)` frozen input `I` (avail masks + ONE shared catalog),
    `[4*H + 4*J, 4*H + 4*J + H*J)` disjoint host-major worker outputs `O_i`,
    `[l3Align4(outBase + H*J), l3Align4(outBase + H*J) + 4*H)` disjoint scratch `S_i`. -/
def l3MatrixTotalBytes (H J : Nat) : Nat :=
  l3Align4 (4 * H + 4 * J + H * J) + 4 * H

/-- Checked Level 3 matrix region layout constructor (exact `Nat` arithmetic, zero 32-bit wrap). -/
def mkSharedMatrixLayout (H J W pages : Nat) : Option (L3RegionLayout W) :=
  if 1 ≤ W ∧ 1 ≤ pages ∧ pages ≤ MAX_L3_PAGES ∧
     l3MatrixTotalBytes H J ≤ pages * WASM_PAGE_SIZE ∧
     l3MatrixTotalBytes H J < 2 ^ 32 then
    let outBase     := 4 * H + 4 * J
    let scratchBase := l3Align4 (outBase + H * J)
    some
      { pages         := pages
        inputRegion   := { base := 0, len := outBase }
        outputRegion  := fun i =>
          { base := outBase + l3SliceStart H W i.val * J
            len  := l3SliceHosts H W i.val * J }
        scratchRegion := fun i =>
          { base := scratchBase + 4 * l3SliceStart H W i.val
            len  := 4 * l3SliceHosts H W i.val } }
  else
    none

/-- Fixed host-supplied 7-`i32` entry arguments for worker `i` running `run_slice`. -/
def l3MatrixWorkerArgs (H J W : Nat) (i : Fin W) : List Val :=
  let availPtr    := 0
  let reqPtr      := 4 * H
  let outBase     := 4 * H + 4 * J
  let scratchBase := l3Align4 (outBase + H * J)
  let hStart      := l3SliceStart H W i.val
  let hEnd        := l3SliceEnd H W i.val
  let scratchPtr  := scratchBase + 4 * hStart
  [ .i32 (BitVec.ofNat 32 availPtr)
  , .i32 (BitVec.ofNat 32 reqPtr)
  , .i32 (BitVec.ofNat 32 outBase)
  , .i32 (BitVec.ofNat 32 scratchPtr)
  , .i32 (BitVec.ofNat 32 hStart)
  , .i32 (BitVec.ofNat 32 hEnd)
  , .i32 (BitVec.ofNat 32 J) ]

private theorem l3SliceStart_succ (H W i : Nat) : l3SliceStart H W (i + 1) = l3SliceEnd H W i := by
  unfold l3SliceEnd l3SliceHosts l3SliceStart
  by_cases hlt : i < H % W
  · have h1 : min i (H % W) = i := Nat.min_eq_left (Nat.le_of_lt hlt)
    have h2 : min (i + 1) (H % W) = i + 1 := Nat.min_eq_left hlt
    rw [h1, h2, Nat.mul_add, Nat.mul_one]
    simp only [hlt, ↓reduceIte]; omega
  · have hge : H % W ≤ i := Nat.le_of_not_lt hlt
    have h1 : min i (H % W) = H % W := Nat.min_eq_right hge
    have h2 : min (i + 1) (H % W) = H % W := Nat.min_eq_right (Nat.le_succ_of_le hge)
    rw [h1, h2, Nat.mul_add, Nat.mul_one]
    simp only [hlt, ↓reduceIte]; omega

private theorem l3SliceStart_mono (H W : Nat) {a b : Nat} (hab : a ≤ b) :
    l3SliceStart H W a ≤ l3SliceStart H W b := by
  unfold l3SliceStart
  have h1 : (H / W) * a ≤ (H / W) * b := Nat.mul_le_mul_left (H / W) hab
  have h2 : min a (H % W) ≤ min b (H % W) := by omega
  omega

private theorem l3SliceStart_eq_H (H W : Nat) (hW : 0 < W) : l3SliceStart H W W = H := by
  unfold l3SliceStart
  have hmod : H % W < W := Nat.mod_lt H hW
  rw [Nat.min_eq_right (Nat.le_of_lt hmod), Nat.mul_comm]
  exact Nat.div_add_mod H W

private theorem l3SliceEnd_le_H (H W i : Nat) (hW : 0 < W) (hi : i < W) :
    l3SliceEnd H W i ≤ H := by
  rw [← l3SliceStart_succ]
  exact Nat.le_trans (l3SliceStart_mono H W hi) (Nat.le_of_eq (l3SliceStart_eq_H H W hW))

private theorem l3SliceEnd_le_l3SliceStart_of_lt (H W : Nat) {i j : Nat} (hij : i < j) :
    l3SliceEnd H W i ≤ l3SliceStart H W j := by
  rw [← l3SliceStart_succ]
  exact l3SliceStart_mono H W hij

/-- Universal layout validity theorem: every `L` produced by `mkSharedMatrixLayout`
    satisfies `L3LayoutValid L` (all half-open intervals in bounds, pairwise disjoint,
    zero 32-bit wraparound, no two writers to any byte). -/
theorem mkSharedMatrixLayout_valid {H J W pages : Nat} {L : L3RegionLayout W}
    (h : mkSharedMatrixLayout H J W pages = some L) :
    L3LayoutValid L := by
  unfold mkSharedMatrixLayout at h
  split at h
  · rename_i hcond
    rcases hcond with ⟨hW1, hP1, hPMax, hFits, _⟩
    injection h with hEq
    subst hEq
    have hAlign : 4 * H + 4 * J + H * J ≤ l3Align4 (4 * H + 4 * J + H * J) := by
      unfold l3Align4; omega
    have hMemDef : l3MatrixTotalBytes H J ≤ pages * WASM_PAGE_SIZE := hFits
    unfold l3MatrixTotalBytes at hMemDef
    refine
      { pagesPos := hP1
        pagesBound := hPMax
        inputInBounds := by
          unfold ByteRegion.inBounds L3RegionLayout.memBytes
          dsimp only; omega
        outputInBounds := fun i => by
          unfold ByteRegion.inBounds L3RegionLayout.memBytes
          dsimp only
          have hEnd := l3SliceEnd_le_H H W i.val (by omega) i.isLt
          unfold l3SliceEnd at hEnd
          have hmul : (l3SliceStart H W i.val + l3SliceHosts H W i.val) * J ≤ H * J :=
            Nat.mul_le_mul_right J hEnd
          rw [Nat.add_mul] at hmul
          omega
        scratchInBounds := fun i => by
          unfold ByteRegion.inBounds L3RegionLayout.memBytes
          dsimp only
          have hEnd := l3SliceEnd_le_H H W i.val (by omega) i.isLt
          unfold l3SliceEnd at hEnd
          omega
        inputDisjOutput := fun i => by
          intro addr ⟨⟨_, h1⟩, ⟨h2, _⟩⟩; dsimp only at h1 h2; omega
        inputDisjScratch := fun i => by
          intro addr ⟨⟨_, h1⟩, ⟨h2, _⟩⟩; dsimp only at h1 h2; omega
        outDisjScratch := fun i => by
          intro addr ⟨⟨_, h1⟩, ⟨h2, _⟩⟩; dsimp only at h1 h2
          have hEnd := l3SliceEnd_le_H H W i.val (by omega) i.isLt
          unfold l3SliceEnd at hEnd
          have hmul : (l3SliceStart H W i.val + l3SliceHosts H W i.val) * J ≤ H * J :=
            Nat.mul_le_mul_right J hEnd
          rw [Nat.add_mul] at hmul
          omega
        peerOutDisjOut := fun i j hne => by
          intro addr ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩; dsimp only at ha1 ha2 hb1 hb2
          have hvalNe : i.val ≠ j.val := fun heq => hne (Fin.ext heq)
          rcases Nat.lt_or_gt_of_ne hvalNe with hlt | hgt
          · have hle := l3SliceEnd_le_l3SliceStart_of_lt H W hlt
            unfold l3SliceEnd at hle
            have hmul := Nat.mul_le_mul_right J hle
            rw [Nat.add_mul] at hmul; omega
          · have hle := l3SliceEnd_le_l3SliceStart_of_lt H W hgt
            unfold l3SliceEnd at hle
            have hmul := Nat.mul_le_mul_right J hle
            rw [Nat.add_mul] at hmul; omega
        peerOutDisjScr := fun i j _ => by
          intro addr ⟨⟨_, h1⟩, ⟨h2, _⟩⟩; dsimp only at h1 h2
          have hEnd := l3SliceEnd_le_H H W i.val (by omega) i.isLt
          unfold l3SliceEnd at hEnd
          have hmul : (l3SliceStart H W i.val + l3SliceHosts H W i.val) * J ≤ H * J :=
            Nat.mul_le_mul_right J hEnd
          rw [Nat.add_mul] at hmul
          omega
        peerScrDisjScr := fun i j hne => by
          intro addr ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩; dsimp only at ha1 ha2 hb1 hb2
          have hvalNe : i.val ≠ j.val := fun heq => hne (Fin.ext heq)
          rcases Nat.lt_or_gt_of_ne hvalNe with hlt | hgt
          · have hle := l3SliceEnd_le_l3SliceStart_of_lt H W hlt
            unfold l3SliceEnd at hle; omega
          · have hle := l3SliceEnd_le_l3SliceStart_of_lt H W hgt
            unfold l3SliceEnd at hle; omega }
  · cases h

/-! ## 4. Canonical `shared_regions` Obligations (`TotalCorrectWasmSharedRegionsCanon`, `WithinBudgetWasmSharedRegionsCanon`) -/

/-- Decode a canonical `Seq<BitVec<32>>` argument into `List (BitVec 32)`. -/
def decodeCanonBitVec32Seq : CanonVal → Option (List (BitVec 32))
  | .seq xs =>
    xs.mapM (fun v =>
      match v with
      | .u64 n => if n < 2 ^ 32 then some (BitVec.ofNat 32 n) else none
      | _      => none)
  | _ => none

/-- Predicate asserting that frozen shared input `[0, 4*H + 4*J)` holds exact packed
    little-endian `avail[0..H)` followed by ONE shared catalog `req[0..J)`. -/
def SharedMatrixInputLoaded (mem : WasmMem) (avail req : List (BitVec 32)) (pages : Nat) : Prop :=
  mem.pages = pages ∧
  mem.bytes.size = pages * WASM_PAGE_SIZE ∧
  (∀ (h : Nat) (hh : h < avail.length),
    mem.loadBytesNat (4 * h) 4 = .ok (avail[h]'hh).toNat) ∧
  (∀ (j : Nat) (hj : j < req.length),
    mem.loadBytesNat (4 * avail.length + 4 * j) 4 = .ok (req[j]'hj).toNat)

/-- Fail-closed checker for deployment `extraConstraints` on Level 3 `shared_regions` targets. -/
def SatisfiesWasmSharedRegionsExtraConstraint (dep : CanonDeploy)
    (contract : WasmSharedRegionsAppContract) (rawBytesOpt : Option (List UInt8))
    (kv : String × String) : Prop :=
  match kv.1, kv.2 with
  | "audit_tier", "canonical" => True
  | "isa_profile", v => v = dep.target ∧ v = contract.profile.targetName
  | "memory_mode", "shared_regions" => dep.memoryMode = .sharedRegions
  | "max_mem_bytes", v => ∃ k : Nat, v = toString k ∧ contract.memBytes ≤ k
  | "max_code_bytes", v =>
    ∃ k : Nat, v = toString k ∧
      match rawBytesOpt with
      | some raw => raw.length ≤ k
      | none     => 0 < k
  | _, _ => False

/-- **Canonical Level 3 `shared_regions` Total Correctness, Byte-Level Region Safety,
    Noninterference, Schedule Independence & Join Equivalence Obligation
    (`TotalCorrectWasmSharedRegionsCanon`)**:
    Binds `beh : CanonBehavior`, `dep : CanonDeploy`, `contract : WasmSharedRegionsAppContract`,
    exact worker `.wasm` bytes, exact 32-byte `expectedDigest`, and `bound : CostBound` across
    `minN..=maxN`.
    - Validates raw bytes via `validateSharedRegionsApp` (strictly ONE `"env"."memory"` shared
      import, fixed page count, scalar-only check on scalar profile, no atomics/relaxed SIMD/
      floats/`v128` exports).
    - Proves for EVERY valid `(avail, req)` in `beh`'s domain, EVERY `W ∈ [minWorkers, maxWorkers]`,
      and EVERY frozen shared memory `initMem`:
      1. `mkSharedMatrixLayout H J W contract.pages = some L` with `L3LayoutValid L`,
      2. Every worker `i : Fin W` is byte-level `WorkerAccessSafe L i` (no write to frozen input,
         no peer read, no aliasing output/scratch, no cross-boundary SIMD tail, no integer wrap,
         no two writers to one packed byte!),
      3. Every worker respects `contract.costBound` and `bound`,
      4. Under ANY complete fine-grained interleaved schedule, `L.inputRegion` and all unowned
         bytes outside `⋃_i (O_i ∪ S_i)` are byte-for-byte immutable, and the ordered join
         `gatherOutputs` satisfies `(toTransitionContract (.pure p)).step` and matches private
         split/join execution bit-for-bit! -/
def TotalCorrectWasmSharedRegionsCanon
    (beh : CanonBehavior)
    (dep : CanonDeploy)
    (contract : WasmSharedRegionsAppContract)
    (rawBytes : List UInt8)
    (bound : WrelaCore.Constitution.CostBound)
    (minN maxN : Nat)
    (expectedDigest : Option (List UInt8)) : Prop :=
  ∃ expD,
    expectedDigest = some expD ∧
    expD.length = 32 ∧
    contract.expectedDigest = some expD ∧
    dep.memoryMode = .sharedRegions ∧
    dep.target = contract.profile.targetName ∧
    ∃ vm,
      validateSharedRegionsApp contract rawBytes (some expD) = .ok vm ∧
      contract.memBytes ≤ dep.maxMemBytes ∧
      bound.valid ∧
      minN ≤ maxN ∧
      (let (reqMin, reqMax) := wasmSeqRequiredSizeRange beh; minN ≤ reqMin ∧ reqMax ≤ maxN) ∧
      (∀ kv ∈ dep.extraConstraints,
        SatisfiesWasmSharedRegionsExtraConstraint dep contract (some rawBytes) kv) ∧
      match beh with
      | .pure p =>
        match p.params, p.retTy with
        | [p0, p1], .seq .u8 retMin retMax =>
          match p0.ty, p1.ty with
          | .seq (.bitVec 32) minH maxH, .seq (.bitVec 32) minJ maxJ =>
            minH ≤ maxH ∧ maxH < 2 ^ 32 ∧
            minJ ≤ maxJ ∧ maxJ < 2 ^ 32 ∧
            retMin ≤ retMax ∧ retMax < 2 ^ 32 ∧
            l3MatrixTotalBytes maxH maxJ ≤ contract.memBytes ∧
            l3MatrixTotalBytes maxH maxJ < 2 ^ 32 ∧
            (∀ (availVal reqVal : CanonVal) (avail req : List (BitVec 32)),
              decodeCanonBitVec32Seq availVal = some avail →
              decodeCanonBitVec32Seq reqVal = some req →
              (encodeWasmPureArgs p.params [availVal, reqVal]).isSome = true →
              (toTransitionContract (.pure p)).dom [] (p.name, [availVal, reqVal]) →
              ∀ (W : Nat), contract.minWorkers ≤ W → W ≤ contract.maxWorkers →
                ∃ L : L3RegionLayout W,
                  mkSharedMatrixLayout avail.length req.length W contract.pages = some L ∧
                  L3LayoutValid L ∧
                  ∀ (initMem : WasmMem),
                    SharedMatrixInputLoaded initMem avail req contract.pages →
                    let jobs : Fin W → L3WorkerJob := fun i =>
                      { mod   := vm.mod
                        entry := contract.entryName
                        args  := l3MatrixWorkerArgs avail.length req.length W i
                        fuel  := contract.fuelLimit }
                    (∀ i : Fin W,
                      ∃ retVal finalMem cost obs,
                        execL3WorkerObs vm.mod contract.entryName
                          (l3MatrixWorkerArgs avail.length req.length W i)
                          initMem contract.fuelLimit = .ok [.i64 retVal] finalMem cost obs ∧
                        WorkerAccessSafe L i obs ∧
                        cost.le contract.costBound ∧
                        wasmSimdCostWithinBound cost bound
                          (wasmPureInputSize p.params [availVal, reqVal])) ∧
                    (∀ (sched : List (Fin W)),
                      (∀ i : Fin W, schedSteps sched i = contract.fuelLimit) →
                      let finSt := runConcurrent jobs (L3ConcurrentState.init jobs initMem) sched
                      let gathered := gatherOutputs finSt.sharedMem L
                      let outVal := CanonVal.seq (gathered.map (fun b => CanonVal.u64 b.toNat))
                      MemAgreeOn L.inputRegion.contains finSt.sharedMem initMem ∧
                      (∀ addr, (∀ i : Fin W, ¬ WorkerWriteDomain L i addr) →
                        finSt.sharedMem.bytes.getD addr 0 = initMem.bytes.getD addr 0) ∧
                      gathered = (List.finRange W).flatMap (fun i =>
                        let res := execL3WorkerObs (jobs i).mod (jobs i).entry (jobs i).args initMem (jobs i).fuel
                        readBytes (outcomeMem res) (L.outputRegion i).base (L.outputRegion i).len) ∧
                      (toTransitionContract (.pure p)).step [] (p.name, [availVal, reqVal]) [] (.ok outVal) []))
          | _, _ => False
        | _, _ => False
      | _ => False

/-- **Canonical Level 3 `shared_regions` Deployment & Budget Compliance Obligation
    (`WithinBudgetWasmSharedRegionsCanon`)**:
    Binds EVERY field of `dep : CanonDeploy`, `contract : WasmSharedRegionsAppContract`,
    and `bound : CostBound` across `minN..=maxN`. -/
def WithinBudgetWasmSharedRegionsCanon
    (beh : CanonBehavior)
    (dep : CanonDeploy)
    (contract : WasmSharedRegionsAppContract)
    (bound : WrelaCore.Constitution.CostBound)
    (minN maxN : Nat) : Prop :=
  dep.checkerVersion = CANON_CHECKER_VERSION ∧
  dep.target = contract.profile.targetName ∧
  dep.memoryMode = .sharedRegions ∧
  1 ≤ contract.pages ∧
  contract.pages ≤ MAX_L3_PAGES ∧
  1 ≤ contract.minWorkers ∧
  contract.minWorkers ≤ contract.maxWorkers ∧
  1 ≤ dep.stepBudget.linDen ∧
  bound.valid ∧
  minN ≤ maxN ∧
  (let (reqMin, reqMax) := wasmSeqRequiredSizeRange beh; minN ≤ reqMin ∧ reqMax ≤ maxN) ∧
  contract.memBytes ≤ dep.maxMemBytes ∧
  dep.maxEffects ≤ CANON_MAX_EFFECTS_PER_STEP ∧
  behaviorFitsMaxEffects beh dep.maxEffects ∧
  wasmSimdCostWithinBound contract.costBound bound maxN ∧
  (∀ n, minN ≤ n → n ≤ maxN →
    bound.totalSteps n ≤ dep.stepBudget.toAxisBound.eval n) ∧
  (∀ kv ∈ dep.extraConstraints, SatisfiesWasmSharedRegionsExtraConstraint dep contract none kv)

/-- Fail-closed: `TotalCorrectWasmSharedRegionsCanon` rejects `expectedDigest = none`. -/
theorem totalCorrectWasmSharedRegionsCanon_rejects_none_digest
    (beh : CanonBehavior) (dep : CanonDeploy) (contract : WasmSharedRegionsAppContract)
    (rawBytes : List UInt8) (bound : WrelaCore.Constitution.CostBound) (minN maxN : Nat) :
    ¬ TotalCorrectWasmSharedRegionsCanon beh dep contract rawBytes bound minN maxN none := by
  rintro ⟨_, hEq, _⟩
  cases hEq

/-- Fail-closed: `TotalCorrectWasmSharedRegionsCanon` strictly rejects scalar-parameter
    specifications (`(u64, u64)`) instead of allowing vacuous satisfaction. -/
theorem totalCorrectWasmSharedRegionsCanon_rejects_scalar_params
    (p : CanonPure) (n0 n1 : String)
    (hParams : p.params = [{ name := n0, ty := .u64 }, { name := n1, ty := .u64 }])
    (dep : CanonDeploy) (contract : WasmSharedRegionsAppContract)
    (rawBytes : List UInt8) (bound : WrelaCore.Constitution.CostBound) (minN maxN : Nat)
    (expectedDigest : Option (List UInt8)) :
    ¬ TotalCorrectWasmSharedRegionsCanon (.pure p) dep contract rawBytes bound minN maxN expectedDigest := by
  rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hBody⟩
  dsimp only at hBody
  rw [hParams] at hBody
  cases hRet : p.retTy <;> simp [hRet] at hBody
  case seq elemTy rMin rMax =>
    cases elemTy <;> simp at hBody

/-- Fail-closed: `TotalCorrectWasmSharedRegionsCanon` strictly rejects inverted-bound `Seq`
    specifications (e.g. `Seq<BitVec<32>, 5..3>` or any `maxH < minH ∨ maxJ < minJ`). -/
theorem totalCorrectWasmSharedRegionsCanon_rejects_inverted_seq_bounds
    (p : CanonPure) (n0 n1 : String) (minH maxH minJ maxJ : Nat)
    (hParams : p.params =
      [ { name := n0, ty := .seq (.bitVec 32) minH maxH }
      , { name := n1, ty := .seq (.bitVec 32) minJ maxJ } ])
    (hInv : maxH < minH ∨ maxJ < minJ)
    (dep : CanonDeploy) (contract : WasmSharedRegionsAppContract)
    (rawBytes : List UInt8) (bound : WrelaCore.Constitution.CostBound) (minN maxN : Nat)
    (expectedDigest : Option (List UInt8)) :
    ¬ TotalCorrectWasmSharedRegionsCanon (.pure p) dep contract rawBytes bound minN maxN expectedDigest := by
  rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hBody⟩
  dsimp only at hBody
  rw [hParams] at hBody
  cases hRet : p.retTy <;> simp [hRet] at hBody
  case seq elemTy rMin rMax =>
    cases elemTy <;> simp at hBody
    case u8 =>
      rcases hBody with ⟨hH, _, hJ, _⟩
      rcases hInv with hBadH | hBadJ <;> omega

/-- Concrete fail-closed witness: inverted-bound `Seq<BitVec<32>, 5..3>` is rejected. -/
theorem totalCorrectWasmSharedRegionsCanon_rejects_inverted_5_3
    (p : CanonPure) (n0 n1 : String)
    (hParams : p.params =
      [ { name := n0, ty := .seq (.bitVec 32) 5 3 }
      , { name := n1, ty := .seq (.bitVec 32) 0 8 } ])
    (dep : CanonDeploy) (contract : WasmSharedRegionsAppContract)
    (rawBytes : List UInt8) (bound : WrelaCore.Constitution.CostBound) (minN maxN : Nat)
    (expectedDigest : Option (List UInt8)) :
    ¬ TotalCorrectWasmSharedRegionsCanon (.pure p) dep contract rawBytes bound minN maxN expectedDigest :=
  totalCorrectWasmSharedRegionsCanon_rejects_inverted_seq_bounds p n0 n1 5 3 0 8 hParams
    (Or.inl (by decide)) dep contract rawBytes bound minN maxN expectedDigest

/-- Fail-closed: `TotalCorrectWasmSharedRegionsCanon` strictly rejects `Seq<U64>` parameter
    specifications instead of allowing vacuous satisfaction via failed `decodeCanonBitVec32Seq`. -/
theorem totalCorrectWasmSharedRegionsCanon_rejects_seq_u64_params
    (p : CanonPure) (n0 n1 : String) (minH maxH minJ maxJ : Nat)
    (hParams : p.params =
      [ { name := n0, ty := .seq .u64 minH maxH }
      , { name := n1, ty := .seq .u64 minJ maxJ } ])
    (dep : CanonDeploy) (contract : WasmSharedRegionsAppContract)
    (rawBytes : List UInt8) (bound : WrelaCore.Constitution.CostBound) (minN maxN : Nat)
    (expectedDigest : Option (List UInt8)) :
    ¬ TotalCorrectWasmSharedRegionsCanon (.pure p) dep contract rawBytes bound minN maxN expectedDigest := by
  rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hBody⟩
  dsimp only at hBody
  rw [hParams] at hBody
  cases hRet : p.retTy <;> simp [hRet] at hBody
  case seq elemTy rMin rMax =>
    cases elemTy <;> simp at hBody

/-- Fail-closed: `TotalCorrectWasmSharedRegionsCanon` strictly rejects specifications whose
    worst-case matrix footprint `l3MatrixTotalBytes maxH maxJ` exceeds `contract.memBytes`. -/
theorem totalCorrectWasmSharedRegionsCanon_rejects_oversized_matrix
    (p : CanonPure) (n0 n1 : String) (minH maxH minJ maxJ : Nat)
    (hParams : p.params =
      [ { name := n0, ty := .seq (.bitVec 32) minH maxH }
      , { name := n1, ty := .seq (.bitVec 32) minJ maxJ } ])
    (dep : CanonDeploy) (contract : WasmSharedRegionsAppContract)
    (hOver : contract.memBytes < l3MatrixTotalBytes maxH maxJ)
    (rawBytes : List UInt8) (bound : WrelaCore.Constitution.CostBound) (minN maxN : Nat)
    (expectedDigest : Option (List UInt8)) :
    ¬ TotalCorrectWasmSharedRegionsCanon (.pure p) dep contract rawBytes bound minN maxN expectedDigest := by
  rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hBody⟩
  dsimp only at hBody
  rw [hParams] at hBody
  cases hRet : p.retTy <;> simp [hRet] at hBody
  case seq elemTy rMin rMax =>
    cases elemTy <;> simp at hBody
    case u8 =>
      rcases hBody with ⟨_, _, _, _, _, _, hFits, _⟩
      omega

/-- Fail-closed: `TotalCorrectWasmSharedRegionsCanon` strictly rejects non-`Seq<U8>` return types. -/
theorem totalCorrectWasmSharedRegionsCanon_rejects_non_seq_u8_return
    (p : CanonPure)
    (hRetBad : ∀ rMin rMax, p.retTy ≠ .seq .u8 rMin rMax)
    (dep : CanonDeploy) (contract : WasmSharedRegionsAppContract)
    (rawBytes : List UInt8) (bound : WrelaCore.Constitution.CostBound) (minN maxN : Nat)
    (expectedDigest : Option (List UInt8)) :
    ¬ TotalCorrectWasmSharedRegionsCanon (.pure p) dep contract rawBytes bound minN maxN expectedDigest := by
  rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hBody⟩
  dsimp only at hBody
  cases hP : p.params with
  | nil => simp [hP] at hBody
  | cons p0 r0 =>
    cases r0 with
    | nil => simp [hP] at hBody
    | cons p1 r1 =>
      cases r1 with
      | cons _ _ => simp [hP] at hBody
      | nil =>
        cases hRet : p.retTy with
        | seq elemTy rMin rMax =>
          cases elemTy with
          | u8 => exact hRetBad rMin rMax hRet
          | _ => simp [hP, hRet] at hBody
        | _ => simp [hP, hRet] at hBody

/-- Fail-closed: `WithinBudgetWasmSharedRegionsCanon` rejects `privateMem`. -/
theorem withinBudgetWasmSharedRegionsCanon_rejects_private_memory
    (beh : CanonBehavior) (dep : CanonDeploy) (contract : WasmSharedRegionsAppContract)
    (bound : WrelaCore.Constitution.CostBound) (minN maxN : Nat)
    (hPriv : dep.memoryMode = .privateMem) :
    ¬ WithinBudgetWasmSharedRegionsCanon beh dep contract bound minN maxN := by
  intro h
  have hMm := h.2.2.1
  rw [hPriv] at hMm
  cases hMm

/-- Fail-closed: `WithinBudgetWasmSharedRegionsCanon` rejects wrong deploy target. -/
theorem withinBudgetWasmSharedRegionsCanon_rejects_wrong_target
    (beh : CanonBehavior) (dep : CanonDeploy) (contract : WasmSharedRegionsAppContract)
    (bound : WrelaCore.Constitution.CostBound) (minN maxN : Nat)
    (hNe : dep.target ≠ contract.profile.targetName) :
    ¬ WithinBudgetWasmSharedRegionsCanon beh dep contract bound minN maxN :=
  fun h => hNe h.2.1

/-- Fail-closed: `WithinBudgetWasmSharedRegionsCanon` rejects narrow size range. -/
theorem withinBudgetWasmSharedRegionsCanon_rejects_narrow_size_range
    (beh : CanonBehavior) (dep : CanonDeploy) (contract : WasmSharedRegionsAppContract)
    (bound : WrelaCore.Constitution.CostBound) (minN maxN : Nat)
    (hBad : ¬ (minN ≤ (wasmSeqRequiredSizeRange beh).1 ∧ (wasmSeqRequiredSizeRange beh).2 ≤ maxN)) :
    ¬ WithinBudgetWasmSharedRegionsCanon beh dep contract bound minN maxN := by
  rintro ⟨_, _, _, _, _, _, _, _, _, _, hCov, _⟩
  exact hBad hCov

/-- Fail-closed: `WithinBudgetWasmSharedRegionsCanon` rejects zero `CostBound` when any cost
    axis (including `simd` and `call`) is non-zero. -/
theorem withinBudgetWasmSharedRegionsCanon_rejects_zero_cost_when_nonzero
    (beh : CanonBehavior) (dep : CanonDeploy) (contract : WasmSharedRegionsAppContract)
    (minN maxN : Nat)
    (hNz : 0 < contract.costBound.alu ∨ 0 < contract.costBound.mem ∨
           0 < contract.costBound.branch ∨ 0 < contract.costBound.mulDiv ∨
           0 < contract.costBound.call ∨ 0 < contract.costBound.simd) :
    let zeroAxis : WrelaCore.Constitution.AxisBound :=
      { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 }
    let zeroBound : WrelaCore.Constitution.CostBound :=
      { alu := zeroAxis, mem := zeroAxis, branch := zeroAxis, mulDiv := zeroAxis }
    ¬ WithinBudgetWasmSharedRegionsCanon beh dep contract zeroBound minN maxN := by
  intro zeroAxis zeroBound h
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hAtMax, _⟩
  unfold wasmSimdCostWithinBound wasmSimdCostToCoreCostVec WrelaCore.Isa.Rv64.CostVec.le at hAtMax
  have hCeil0 : WrelaCore.Semantics.ceilDiv 0 1 = 0 := rfl
  simp only [WrelaCore.Constitution.CostBound.eval, WrelaCore.Constitution.AxisBound.eval,
             zeroBound, zeroAxis, Nat.zero_mul, Nat.add_zero, hCeil0] at hAtMax
  rcases hAtMax with ⟨hA, hM, hB, hD⟩
  rcases hNz with h1 | h2 | h3 | h4 | h5 | h6 <;> omega

/-! ## 5. Unconditional Unowned-Memory & Secret Isolation Theorem -/

/-- Any region `secretRegion` disjoint from `L.inputRegion` and all worker write regions
    `O_i ∪ S_i` is unconditionally preserved byte-for-byte under ANY concurrent schedule
    of access-safe Level 3 workers, and cannot influence any worker's return value or
    gathered public output. -/
theorem wasmSharedRegions_secret_isolation {W : Nat} (L : L3RegionLayout W)
    (hv : L3LayoutValid L) (jobs : Fin W → L3WorkerJob) (mem1 mem2 : WasmMem)
    (hSafe1 : ∀ i : Fin W,
      WorkerAccessSafe L i (outcomeObs (execL3WorkerObs (jobs i).mod (jobs i).entry
        (jobs i).args mem1 (jobs i).fuel)))
    (hAgreeIn : MemAgreeOn L.inputRegion.contains mem1 mem2)
    (hAgreeOut : ∀ i : Fin W, MemAgreeOn (L.outputRegion i).contains mem1 mem2)
    (hAgreeScr : ∀ i : Fin W, MemAgreeOn (L.scratchRegion i).contains mem1 mem2)
    (sched : List (Fin W)) (hFull : ∀ i : Fin W, schedSteps sched i = (jobs i).fuel) :
    let st1 := runConcurrent jobs (L3ConcurrentState.init jobs mem1) sched
    let st2 := runConcurrent jobs (L3ConcurrentState.init jobs mem2) sched
    (∀ addr, (∀ i : Fin W, ¬ WorkerWriteDomain L i addr) →
      st1.sharedMem.bytes.getD addr 0 = mem1.bytes.getD addr 0) ∧
    gatherOutputs st1.sharedMem L = gatherOutputs st2.sharedMem L := by
  have hRD : ∀ i : Fin W, MemAgreeOn (WorkerReadDomain L i) mem1 mem2 := by
    intro i
    refine ⟨hAgreeIn.1, hAgreeIn.2.1, fun addr hdom => ?_⟩
    rcases hdom with hI | hO | hS
    · exact hAgreeIn.2.2 addr hI
    · exact (hAgreeOut i).2.2 addr hO
    · exact (hAgreeScr i).2.2 addr hS
  have hSafe2 : ∀ i : Fin W,
      WorkerAccessSafe L i (outcomeObs (execL3WorkerObs (jobs i).mod (jobs i).entry
        (jobs i).args mem2 (jobs i).fuel)) := fun i =>
    (l3_worker_noninterference L i (jobs i).mod (jobs i).entry
      (jobs i).args mem1 mem2 (jobs i).fuel (hRD i) (hSafe1 i)).2.2.1
  have hLe : ∀ i : Fin W, schedSteps sched i ≤ (jobs i).fuel := fun i => Nat.le_of_eq (hFull i)
  have hSim1 := l3_concurrent_simulates_private_copies L hv jobs mem1 hSafe1 sched hLe
  have hJoin1 := l3_join_equiv_private_copy L hv jobs mem1 hSafe1 sched hFull
  have hJoin2 := l3_join_equiv_private_copy L hv jobs mem2 hSafe2 sched hFull
  refine ⟨hSim1.2.2.2, ?_⟩
  rw [hJoin1, hJoin2]
  unfold gatherPrivateCopyOutputs
  congr 1
  funext i
  have hNI := l3_worker_noninterference L i (jobs i).mod (jobs i).entry
    (jobs i).args mem1 mem2 (jobs i).fuel (hRD i) (hSafe1 i)
  exact readRegionBytes_eq_of_memAgreeOn hNI.2.2.2 (fun _ h => h)

/-! ## 6. Law-Carrying `WrelaCore.TargetMachine` Instantiation for `shared_regions` -/

private theorem decodeU32LebAux_append (extra : List UInt8) :
    ∀ (bs : List UInt8) (step acc n : Nat) (rest : List UInt8),
      decodeU32LebAux step acc bs = .ok (n, rest) →
      decodeU32LebAux step acc (bs ++ extra) = .ok (n, rest ++ extra)
  | [], _, _, _, _, h => by simp [decodeU32LebAux] at h
  | b :: tl, step, acc, n, rest, h => by
    simp only [List.cons_append, decodeU32LebAux] at h ⊢
    by_cases hs : step ≥ 4
    · simp only [hs, ↓reduceIte] at h ⊢
      by_cases h128 : b.toNat ≥ 128
      · simp [h128] at h
      · simp only [h128, ↓reduceIte] at h ⊢
        by_cases h0 : (b.toNat == 0) = true
        · simp [h0] at h
        · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h ⊢
          by_cases h16 : b.toNat ≥ 16
          · simp [h16] at h
          · simp only [h16, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h ⊢
            exact ⟨h.1, by rw [h.2]⟩
    · simp only [hs, ↓reduceIte] at h ⊢
      by_cases h128 : b.toNat < 128
      · simp only [h128, ↓reduceIte] at h ⊢
        by_cases h0 : (decide (step > 0) && b.toNat == 0) = true
        · simp [h0] at h
        · simp only [h0, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h ⊢
          exact ⟨h.1, by rw [h.2]⟩
      · simp only [h128, ↓reduceIte] at h ⊢
        exact decodeU32LebAux_append extra tl (step + 1)
          (acc + (b.toNat - 128) * 2 ^ (7 * step)) n rest h

private theorem decodeU32Leb_append {bs rest extra : List UInt8} {n : Nat}
    (h : decodeU32Leb bs = .ok (n, rest)) :
    decodeU32Leb (bs ++ extra) = .ok (n, rest ++ extra) :=
  decodeU32LebAux_append extra bs 0 0 n rest h

private theorem takeExact_append {n : Nat} {bs payload rest extra : List UInt8}
    (h : takeExact n bs = .ok (payload, rest)) :
    takeExact n (bs ++ extra) = .ok (payload, rest ++ extra) := by
  unfold takeExact at h ⊢
  by_cases hlt : bs.length < n
  · simp [hlt] at h
  · have hle : n ≤ bs.length := by omega
    have hnotLt : ¬ (bs ++ extra).length < n := by simp; omega
    simp only [hlt, ↓reduceIte, Prod.mk.injEq, Except.ok.injEq] at h
    simp only [hnotLt, ↓reduceIte, List.take_append_of_le_length hle,
               List.drop_append_of_le_length hle]
    rcases h with ⟨hp, hr⟩
    rw [hp, hr]

private theorem decodeSectionsL3_prev10_nonempty_err (fuel : Nat) (acc : L3ModuleAcc)
    (b : UInt8) (rest : List UInt8) :
    (decodeSectionsL3 fuel 10 acc (b :: rest)).isOk = false := by
  cases fuel with
  | zero => rfl
  | succ f' =>
    unfold decodeSectionsL3
    cases hcls : classifyL3Sec b <;> simp [Except.isOk, Except.toBool]

private theorem decodeSectionsL3_append_trailing_of_codes
    (fuel prevId : Nat) (acc : L3ModuleAcc) (bs : List UInt8)
    (m : SharedRegionModule) (b : UInt8) (extra : List UInt8)
    (h : decodeSectionsL3 fuel prevId acc bs = .ok m)
    (hacc : acc.codes = []) (hnonempty : m.codes ≠ []) :
    (decodeSectionsL3 fuel prevId acc (bs ++ (b :: extra))).isOk = false := by
  induction fuel generalizing prevId acc bs with
  | zero =>
    cases bs with
    | nil =>
      unfold decodeSectionsL3 at h
      cases hsi : acc.sharedImport with
      | none => rw [hsi] at h; cases h
      | some imp =>
        rw [hsi] at h
        injection h with hm
        rw [← hm, hacc] at hnonempty
        exact absurd rfl hnonempty
    | cons _ _ => cases h
  | succ f' ih =>
    cases bs with
    | nil =>
      unfold decodeSectionsL3 at h
      cases hsi : acc.sharedImport with
      | none => rw [hsi] at h; cases h
      | some imp =>
        rw [hsi] at h
        injection h with hm
        rw [← hm, hacc] at hnonempty
        exact absurd rfl hnonempty
    | cons secId r0 =>
      simp only [List.cons_append]
      unfold decodeSectionsL3 at h ⊢
      cases hcls : classifyL3Sec secId with
      | forbidden err => rw [hcls] at h; cases h
      | typeSec =>
        simp only [hcls] at h ⊢
        by_cases hord : 1 ≤ prevId
        · simp [hord] at h
        · simp only [hord, ↓reduceIte] at h ⊢
          cases hl : decodeU32Leb r0 with
          | error _ => simp [hl, Except.mapError, bind, Except.bind] at h
          | ok p1 =>
            rcases p1 with ⟨secLen, r1⟩
            have hl' := decodeU32Leb_append (extra := b :: extra) hl
            simp only [hl, Except.mapError, bind, Except.bind] at h
            simp only [hl', Except.mapError, bind, Except.bind]
            cases ht : takeExact secLen r1 with
            | error _ => simp [ht] at h
            | ok p2 =>
              rcases p2 with ⟨payload, rRest⟩
              have ht' := takeExact_append (extra := b :: extra) ht
              simp only [ht] at h
              simp only [ht']
              cases hv : decodeVecSimd decodeFuncTypeSimd payload with
              | error _ => simp [hv] at h
              | ok p3 =>
                rcases p3 with ⟨ts, rem⟩
                simp only [hv] at h ⊢
                by_cases hrem : (!rem.isEmpty) = true
                · simp [hrem] at h
                · simp only [hrem, Bool.false_eq_true, ↓reduceIte] at h ⊢
                  exact ih 1 { acc with types := ts } rRest h hacc
      | importSec =>
        simp only [hcls] at h ⊢
        by_cases hord : 2 ≤ prevId
        · simp [hord] at h
        · simp only [hord, ↓reduceIte] at h ⊢
          cases hl : decodeU32Leb r0 with
          | error _ => simp [hl, Except.mapError, bind, Except.bind] at h
          | ok p1 =>
            rcases p1 with ⟨secLen, r1⟩
            have hl' := decodeU32Leb_append (extra := b :: extra) hl
            simp only [hl, Except.mapError, bind, Except.bind] at h
            simp only [hl', Except.mapError, bind, Except.bind]
            cases ht : takeExact secLen r1 with
            | error _ => simp [ht] at h
            | ok p2 =>
              rcases p2 with ⟨payload, rRest⟩
              have ht' := takeExact_append (extra := b :: extra) ht
              simp only [ht] at h
              simp only [ht']
              cases hi : decodeImportSecL3 payload with
              | error _ => simp [hi] at h
              | ok imp =>
                simp only [hi] at h ⊢
                exact ih 2 { acc with sharedImport := some imp } rRest h hacc
      | funcSec =>
        simp only [hcls] at h ⊢
        by_cases hord : 3 ≤ prevId
        · simp [hord] at h
        · simp only [hord, ↓reduceIte] at h ⊢
          cases hl : decodeU32Leb r0 with
          | error _ => simp [hl, Except.mapError, bind, Except.bind] at h
          | ok p1 =>
            rcases p1 with ⟨secLen, r1⟩
            have hl' := decodeU32Leb_append (extra := b :: extra) hl
            simp only [hl, Except.mapError, bind, Except.bind] at h
            simp only [hl', Except.mapError, bind, Except.bind]
            cases ht : takeExact secLen r1 with
            | error _ => simp [ht] at h
            | ok p2 =>
              rcases p2 with ⟨payload, rRest⟩
              have ht' := takeExact_append (extra := b :: extra) ht
              simp only [ht] at h
              simp only [ht']
              cases hv : decodeVec decodeU32Leb payload with
              | error _ => simp [hv] at h
              | ok p3 =>
                rcases p3 with ⟨fs, rem⟩
                simp only [hv] at h ⊢
                by_cases hrem : (!rem.isEmpty) = true
                · simp [hrem] at h
                · simp only [hrem, Bool.false_eq_true, ↓reduceIte] at h ⊢
                  exact ih 3 { acc with funcs := fs } rRest h hacc
      | exportSec =>
        simp only [hcls] at h ⊢
        by_cases hord : 7 ≤ prevId
        · simp [hord] at h
        · simp only [hord, ↓reduceIte] at h ⊢
          cases hl : decodeU32Leb r0 with
          | error _ => simp [hl, Except.mapError, bind, Except.bind] at h
          | ok p1 =>
            rcases p1 with ⟨secLen, r1⟩
            have hl' := decodeU32Leb_append (extra := b :: extra) hl
            simp only [hl, Except.mapError, bind, Except.bind] at h
            simp only [hl', Except.mapError, bind, Except.bind]
            cases ht : takeExact secLen r1 with
            | error _ => simp [ht] at h
            | ok p2 =>
              rcases p2 with ⟨payload, rRest⟩
              have ht' := takeExact_append (extra := b :: extra) ht
              simp only [ht] at h
              simp only [ht']
              cases hv : decodeVec decodeExport payload with
              | error _ => simp [hv] at h
              | ok p3 =>
                rcases p3 with ⟨es, rem⟩
                simp only [hv] at h ⊢
                by_cases hrem : (!rem.isEmpty) = true
                · simp [hrem] at h
                · simp only [hrem, Bool.false_eq_true, ↓reduceIte] at h ⊢
                  exact ih 7 { acc with exports := es } rRest h hacc
      | codeSec =>
        simp only [hcls] at h ⊢
        by_cases hord : 10 ≤ prevId
        · simp [hord] at h
        · simp only [hord, ↓reduceIte] at h ⊢
          cases hl : decodeU32Leb r0 with
          | error _ => simp [hl, Except.mapError, bind, Except.bind] at h
          | ok p1 =>
            rcases p1 with ⟨secLen, r1⟩
            have hl' := decodeU32Leb_append (extra := b :: extra) hl
            simp only [hl, Except.mapError, bind, Except.bind] at h
            simp only [hl', Except.mapError, bind, Except.bind]
            cases ht : takeExact secLen r1 with
            | error _ => simp [ht] at h
            | ok p2 =>
              rcases p2 with ⟨payload, rRest⟩
              have ht' := takeExact_append (extra := b :: extra) ht
              simp only [ht] at h
              simp only [ht']
              cases hv : decodeVecSimd decodeFuncBodySimd payload with
              | error _ => simp [hv] at h
              | ok p3 =>
                rcases p3 with ⟨cs, rem⟩
                simp only [hv] at h ⊢
                by_cases hrem : (!rem.isEmpty) = true
                · simp [hrem] at h
                · simp only [hrem, Bool.false_eq_true, ↓reduceIte] at h ⊢
                  cases rRest with
                  | nil =>
                    exact decodeSectionsL3_prev10_nonempty_err f' { acc with codes := cs } b extra
                  | cons hd tl =>
                    have hBad := decodeSectionsL3_prev10_nonempty_err f' { acc with codes := cs } hd tl
                    rw [h] at hBad; cases hBad

private theorem decodeSharedRegionModule_append_trailing_of_codes
    {bs : List UInt8} {m : SharedRegionModule} (b : UInt8) (extra : List UInt8)
    (h : decodeSharedRegionModule bs = .ok m) (hnonempty : m.codes ≠ []) :
    (decodeSharedRegionModule (bs ++ (b :: extra))).isOk = false := by
  unfold decodeSharedRegionModule at h ⊢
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
        exact decodeSectionsL3_append_trailing_of_codes 6 0 {} (bs.drop 8) m b extra h rfl hnonempty

def wasmSharedRegionsDecodeCanonical (c : WasmSharedRegionsAppContract) (bs : List UInt8) :
    Option SharedRegionModule :=
  match validateSharedRegionsApp c bs none with
  | .ok vm => if encodeSharedRegionModule vm.mod == bs then some vm.mod else none
  | .error _ => none

/-- Law-carrying `WrelaCore.TargetMachine.ProgramEncoding` for Level 3 `shared_regions` apps. -/
def wasmSharedRegionsProgramEncoding (c : WasmSharedRegionsAppContract) :
    WrelaCore.TargetMachine.ProgramEncoding SharedRegionModule where
  profileId       := c.profile.targetName
  encode          := encodeSharedRegionModule
  decode          := wasmSharedRegionsDecodeCanonical c
  validate        := fun m =>
    ∃ vm, validateSharedRegionsApp c (encodeSharedRegionModule m) none = .ok vm ∧ vm.mod = m
  validBytes      := fun bs => (wasmSharedRegionsDecodeCanonical c bs).isSome = true
  entryConsistent := fun m =>
    (WasmSimd.findExportedFuncSimd m.toExecModule c.entryName).isSome = true ∧
    m.sharedImport.limits = { minPages := c.pages, maxPages := c.pages }
  decode_encode := by
    intro m ⟨vm, hval, hmod⟩
    unfold wasmSharedRegionsDecodeCanonical
    rw [hval]; dsimp only; rw [hmod]; simp
  encode_decode := by
    intro bs p h
    unfold wasmSharedRegionsDecodeCanonical at h
    cases hv : validateSharedRegionsApp c bs none with
    | error _ => rw [hv] at h; cases h
    | ok vm =>
      rw [hv] at h
      by_cases heq : encodeSharedRegionModule vm.mod = bs
      · have hb : (encodeSharedRegionModule vm.mod == bs) = true := beq_iff_eq.mpr heq
        simp only [hb, ↓reduceIte, Option.some.injEq] at h
        rw [← h, heq]
      · have hb : (encodeSharedRegionModule vm.mod == bs) = false := beq_false_of_ne heq
        simp [hb] at h
  decode_implies_valid := by
    intro bs p h
    refine ⟨?_, by simp [h]⟩
    unfold wasmSharedRegionsDecodeCanonical at h
    cases hv : validateSharedRegionsApp c bs none with
    | error _ => rw [hv] at h; cases h
    | ok vm =>
      rw [hv] at h
      by_cases heq : encodeSharedRegionModule vm.mod = bs
      · have hb : (encodeSharedRegionModule vm.mod == bs) = true := beq_iff_eq.mpr heq
        simp only [hb, ↓reduceIte, Option.some.injEq] at h
        subst h
        exact ⟨vm, by rw [heq]; exact hv, rfl⟩
      · have hb : (encodeSharedRegionModule vm.mod == bs) = false := beq_false_of_ne heq
        simp [hb] at h
  validBytes_iff := fun _ => Iff.rfl
  rejects_trailing := by
    intro bs p b extra h
    unfold wasmSharedRegionsDecodeCanonical at h ⊢
    cases hv : validateSharedRegionsApp c bs none with
    | error _ => rw [hv] at h; cases h
    | ok vm =>
      have hImp := validateSharedRegionsApp_implies hv
      have hDec := hImp.2.2.2.2.2.1
      have hCodes := hImp.2.2.2.2.2.2.2.2.2.2
      have hBad := decodeSharedRegionModule_append_trailing_of_codes b extra hDec hCodes
      cases hv2 : validateSharedRegionsApp c (bs ++ (b :: extra)) none with
      | error _ => rfl
      | ok vm2 =>
        have hDec2 := (validateSharedRegionsApp_implies hv2).2.2.2.2.2.1
        rw [hDec2] at hBad
        cases hBad
  decode_entry_consistent := by
    intro bs p h
    unfold wasmSharedRegionsDecodeCanonical at h
    cases hv : validateSharedRegionsApp c bs none with
    | error _ => rw [hv] at h; cases h
    | ok vm =>
      rw [hv] at h
      by_cases heq : encodeSharedRegionModule vm.mod = bs
      · have hb : (encodeSharedRegionModule vm.mod == bs) = true := beq_iff_eq.mpr heq
        simp only [hb, ↓reduceIte, Option.some.injEq] at h
        subst h
        have hImp := validateSharedRegionsApp_implies hv
        exact ⟨hImp.2.2.2.2.2.2.2.2.2.1, hImp.2.2.2.2.2.2.2.2.1⟩
      · have hb : (encodeSharedRegionModule vm.mod == bs) = false := beq_false_of_ne heq
        simp [hb] at h

/-- Input bundle for executing one Level 3 `shared_regions` worker step in `TargetMachine`. -/
structure WasmSharedRegionsCoreInput where
  args    : List Val
  initMem : WasmMem
  deriving BEq, Repr

def wasmSharedRegionsInitCoreState (c : WasmSharedRegionsAppContract)
    (m : SharedRegionModule) (inp : WasmSharedRegionsCoreInput) : WasmSimdCoreState :=
  match WasmSimd.findExportedFuncSimd m.toExecModule c.entryName with
  | none => .trapped .invalidState inp.initMem WasmSimdCostVec.zero
  | some fidx =>
    match WasmSimd.initExecStateSimd m.toExecModule fidx inp.args inp.initMem with
    | none => .trapped .invalidState inp.initMem WasmSimdCostVec.zero
    | some st0 => .running m.toExecModule st0

/-- Law-carrying `WrelaCore.TargetMachine.MachineSemantics` for Level 3 `shared_regions`. -/
def wasmSharedRegionsMachineSemantics (c : WasmSharedRegionsAppContract) :
    WrelaCore.TargetMachine.MachineSemantics
      WasmSimdCoreState SharedRegionModule WasmSharedRegionsCoreInput WasmCoreOutput WasmSimdCostVec :=
  WrelaCore.TargetMachine.MachineSemantics.ofStep
    (wasmSharedRegionsInitCoreState c)
    wasmSimdStepCore
    wasmSimdClassifyCoreState
    (fun _ => "wasm_shared_regions_invalid_step")
    wasmSimdHaltStable

/-- Law-carrying `WrelaCore.TargetMachine.ObservationModel` recording exact touched byte ranges
    (including full 16-byte SIMD vector loads/stores) and proving `eraseObs_fuel_eq`. -/
def wasmSharedRegionsObservationModel (c : WasmSharedRegionsAppContract) :
    WrelaCore.TargetMachine.ObservationModel
      WasmSimdCoreState SharedRegionModule WasmSharedRegionsCoreInput WasmCoreOutput WasmSimdCostVec
      (WrelaCore.TargetMachine.TargetObsTrace WasmSimdCostVec)
      (wasmSharedRegionsMachineSemantics c) :=
  WrelaCore.TargetMachine.ObservationModel.ofStepObs
    "wrela.obs.wasm_shared_regions_ranges16"
    (wasmSharedRegionsInitCoreState c)
    wasmSimdStepCore
    wasmSimdStepCoreObs
    wasmSimdStepCoreObs_fst_eq_step
    wasmSimdClassifyCoreState
    (fun _ => "wasm_shared_regions_invalid_step")
    WasmSimdCoreState.costOf
    WasmSimdCostVec.zero
    (fun s => { controlDecision := 0, touchedRanges := [], varLatencyOps := none,
                trapped := true, stepCost := s.costOf })
    wasmSimdHaltStable

/-- Contract driver projecting canonical `shared_regions` deployments onto `TargetMachine`. -/
def wasmSharedRegionsContractDriver (c : WasmSharedRegionsAppContract) :
    WrelaCore.TargetMachine.TargetContractDriver
      WasmSharedRegionsCoreInput WasmCoreOutput WasmSimdCostVec SharedRegionModule (List UInt8) where
  defaultEnv       := []
  pureSupported    := fun p =>
    p.params.length = 2 ∧
    (∀ param ∈ p.params, isWasmSeqPureParamType param.ty = true) ∧
    isWasmSeqPureRetType p.retTy = true
  pureCall         := fun _ _ =>
    { args := l3MatrixWorkerArgs 0 0 1 ⟨0, by decide⟩, initMem := WasmMem.empty c.pages }
  pureOut          := fun out =>
    match out.vals with
    | [.i64 retVal] => .ok (wordToCanonVal retVal)
    | [.i32 retVal] =>
      if retVal.toInt < 0 then
        .reject (wordToCanonVal (BitVec.ofNat 64 retVal.toNat))
      else
        .ok (wordToCanonVal (BitVec.ofNat 64 retVal.toNat))
    | _ => .reject (wordToCanonVal 0#64)
  transSupported   := fun _ => False
  transCall        := fun _ _ _ _ _ _ =>
    { args := [], initMem := WasmMem.empty c.pages }
  transOut         := fun _ _ _ => none
  biRelSupported   := fun _ => False
  biRelCall        := fun _ _ _ =>
    { args := [], initMem := WasmMem.empty c.pages }
  biRelOut         := fun _ => .reject (wordToCanonVal 0#64)
  composeSupported := fun _ _ _ _ => False
  composeOut       := fun _ _ _ => none
  budgetTotalSteps := fun b _ => b.total
  acceptsDeploy    := fun dep m =>
    dep.target = c.profile.targetName ∧
    dep.memoryMode = .sharedRegions ∧
    m.sharedImport.limits = { minPages := c.pages, maxPages := c.pages } ∧
    c.memBytes ≤ dep.maxMemBytes

/-- Assemble the complete law-carrying `WrelaCore.TargetMachine.TargetMachine` for Level 3
    `shared_regions` (`wasm_shared_regions` or `wasm_shared_regions_simd128`). -/
def standardWasmSharedRegionsTargetMachine (c : WasmSharedRegionsAppContract) :
    WrelaCore.TargetMachine.TargetMachine
      WasmSimdCoreState SharedRegionModule WasmSharedRegionsCoreInput WasmCoreOutput
      WasmSimdCostVec WasmSimdCostVec
      (WrelaCore.TargetMachine.TargetObsTrace WasmSimdCostVec)
      WasmPureFrame WasmPureReply (List UInt8) (List UInt8)
      (List UInt8) (List UInt8) (List UInt8) (List UInt8)
      (List UInt8) where
  targetId      := c.profile.targetName
  sem           := wasmSharedRegionsMachineSemantics c
  progEnc       := wasmSharedRegionsProgramEncoding c
  layout        := standardCoreMemoryLayout
  layoutValid   := standardCoreMemoryLayout_valid
  abi           := wasmExternalABI ("wrela.abi." ++ c.profile.targetName) standardPrivateLayout
                     (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  abiFitsLayout := ⟨by change standardPrivateLayout.inputRegion.len ≤ standardCoreMemoryLayout.maxFrameBytes; decide,
                    by change standardPrivateLayout.outputRegion.len ≤ standardCoreMemoryLayout.maxFrameBytes; decide⟩
  obs           := wasmSharedRegionsObservationModel c
  res           := wasmSimdResourceModel
  driver        := wasmSharedRegionsContractDriver c

/-- Explicit witness confirming `standardWasmSharedRegionsTargetMachine` satisfies all core
    `TargetMachine` laws with zero edits to `WrelaCore` or `WasmTarget.lean`. -/
theorem standardWasmSharedRegionsTargetMachine_laws (c : WasmSharedRegionsAppContract) :
    let tm := standardWasmSharedRegionsTargetMachine c
    (∀ s, tm.sem.runFuel 1 s = tm.sem.step s) ∧
    (∀ f, tm.abi.validLogicalIn f → (tm.abi.encodeIn f).isSome = true) ∧
    (∀ r, tm.abi.validLogicalOut r → (tm.abi.encodeOut r).isSome = true) ∧
    (∀ s, tm.abi.validLogicalState s → (tm.abi.encodeCheckpoint s).isSome = true) ∧
    (∀ k prog inp, tm.obs.eraseObs (tm.obs.execFuelObs k prog inp) = tm.sem.execFuel k prog inp) :=
  ⟨(standardWasmSharedRegionsTargetMachine c).sem.runFuel_one,
   (standardWasmSharedRegionsTargetMachine c).abi.in_total,
   (standardWasmSharedRegionsTargetMachine c).abi.out_total,
   (standardWasmSharedRegionsTargetMachine c).abi.checkpoint_total,
   (standardWasmSharedRegionsTargetMachine c).obs.eraseObs_fuel_eq⟩

/-- Fuel monotonicity for `execL3WorkerObs` on successful halts. -/
theorem execL3WorkerObs_fuel_mono_ok (m : SharedRegionModule) (entry : String) (args : List Val)
    (initMem : WasmMem) {k k' : Nat} (hle : k ≤ k')
    (vals : List ValSimd) (mem : WasmMem) (cost : WasmSimdCostVec) (obs : List WasmSimdObsEvent)
    (hok : execL3WorkerObs m entry args initMem k = .ok vals mem cost obs) :
    execL3WorkerObs m entry args initMem k' = .ok vals mem cost obs := by
  unfold execL3WorkerObs WasmSimd.execSimdModuleObs at hok ⊢
  cases hf : WasmSimd.findExportedFuncSimd m.toExecModule entry with
  | none => rw [hf] at hok; cases hok
  | some fidx =>
    rw [hf] at hok; dsimp only at hok ⊢
    cases hi : WasmSimd.initExecStateSimd m.toExecModule fidx args initMem with
    | none => rw [hi] at hok; cases hok
    | some st0 =>
      rw [hi] at hok; dsimp only at hok ⊢
      exact WasmSimd.runSimdObsAux_fuel_mono_ok m.toExecModule k k' st0 [] vals mem cost obs hle hok

/-- Per-step upper bound on `WasmSimdCostVec` increments: every single Wasm/SIMD step
    increments `alu + simd` by at most 1, `mem` by at most 1, `branch + call` by at most 1,
    and `mulDiv` by at most 1. -/
def StepCostStepLe (c0 c1 : WasmSimdCostVec) : Prop :=
  c1.alu + c1.simd ≤ c0.alu + c0.simd + 1 ∧
  c1.mem ≤ c0.mem + 1 ∧
  c1.branch + c1.call ≤ c0.branch + c0.call + 1 ∧
  c1.mulDiv ≤ c0.mulDiv + 1

private theorem stepCostStepLe_refl (c : WasmSimdCostVec) : StepCostStepLe c c :=
  ⟨by omega, by omega, by omega, by omega⟩

private theorem stepCostStepLe_add {c d : WasmSimdCostVec}
    (h1 : d.alu + d.simd ≤ 1) (h2 : d.mem ≤ 1)
    (h3 : d.branch + d.call ≤ 1) (h4 : d.mulDiv ≤ 1) :
    StepCostStepLe c (c.add d) := by
  unfold StepCostStepLe WasmSimdCostVec.add
  dsimp only
  omega

private theorem finishCallFrameSimd_cost_eq (mem : WasmMem) (cost : WasmSimdCostVec)
    (carry : List ValSimd) (callers : List CallFrameSimd) (obs : List WasmSimdObsEvent) :
    (finishCallFrameSimd mem cost carry callers obs).finalCost = cost := by
  unfold finishCallFrameSimd
  cases callers with
  | nil => rfl
  | cons cf rest =>
    dsimp only
    cases cf.labels with
    | nil => rfl
    | cons _ _ => rfl

private theorem execBranchSimd_cost_eq (l : Nat) (curVals : List ValSimd)
    (restLabels : List LabelFrameSimd) (cf : CallFrameSimd) (callers : List CallFrameSimd)
    (mem : WasmMem) (cost : WasmSimdCostVec) (obs : List WasmSimdObsEvent) :
    (execBranchSimd l curVals restLabels cf callers mem cost obs).finalCost = cost := by
  unfold execBranchSimd
  cases hl : restLabels[l]? with
  | none => rfl
  | some target =>
    dsimp only
    split
    · rfl
    · cases target.kind with
      | loop _ => rfl
      | block | if_ =>
        dsimp only
        cases List.drop (l + 1) restLabels with
        | nil => exact finishCallFrameSimd_cost_eq mem cost _ callers _
        | cons _ _ => rfl
      | func => exact finishCallFrameSimd_cost_eq mem cost _ callers _

private theorem execLoadSimd_stepCost (mem : WasmMem) (cost : WasmSimdCostVec)
    (cf : CallFrameSimd) (lf : LabelFrameSimd) (restLabels : List LabelFrameSimd)
    (callers : List CallFrameSimd) (restInstrs : List InstrSimd) (ma : MemArg) (w : Nat)
    (conv : Nat → ValSimd) :
    StepCostStepLe cost (execLoadSimd mem cost cf lf restLabels callers restInstrs ma w conv).finalCost := by
  unfold execLoadSimd
  cases lf.vals with
  | nil => exact stepCostStepLe_refl cost
  | cons v _ =>
    cases v with
    | i64 _ | v128 _ => exact stepCostStepLe_refl cost
    | i32 addr =>
      dsimp only
      cases mem.loadBytesNat (addr.toNat + ma.offset) w <;>
        exact stepCostStepLe_add (by decide) (by decide) (by decide) (by decide)

private theorem execStore32Simd_stepCost (mem : WasmMem) (cost : WasmSimdCostVec)
    (cf : CallFrameSimd) (lf : LabelFrameSimd) (restLabels : List LabelFrameSimd)
    (callers : List CallFrameSimd) (restInstrs : List InstrSimd) (ma : MemArg) (w : Nat) :
    StepCostStepLe cost (execStore32Simd mem cost cf lf restLabels callers restInstrs ma w).finalCost := by
  unfold execStore32Simd
  cases lf.vals with
  | nil => exact stepCostStepLe_refl cost
  | cons v1 tl =>
    cases v1 with
    | i64 _ | v128 _ => exact stepCostStepLe_refl cost
    | i32 val =>
      cases tl with
      | nil => exact stepCostStepLe_refl cost
      | cons v2 _ =>
        cases v2 with
        | i64 _ | v128 _ => exact stepCostStepLe_refl cost
        | i32 addr =>
          dsimp only
          cases mem.storeBytesNat (addr.toNat + ma.offset) w val.toNat <;>
            exact stepCostStepLe_add (by decide) (by decide) (by decide) (by decide)

private theorem execStore64Simd_stepCost (mem : WasmMem) (cost : WasmSimdCostVec)
    (cf : CallFrameSimd) (lf : LabelFrameSimd) (restLabels : List LabelFrameSimd)
    (callers : List CallFrameSimd) (restInstrs : List InstrSimd) (ma : MemArg) (w : Nat) :
    StepCostStepLe cost (execStore64Simd mem cost cf lf restLabels callers restInstrs ma w).finalCost := by
  unfold execStore64Simd
  cases lf.vals with
  | nil => exact stepCostStepLe_refl cost
  | cons v1 tl =>
    cases v1 with
    | i32 _ | v128 _ => exact stepCostStepLe_refl cost
    | i64 val =>
      cases tl with
      | nil => exact stepCostStepLe_refl cost
      | cons v2 _ =>
        cases v2 with
        | i64 _ | v128 _ => exact stepCostStepLe_refl cost
        | i32 addr =>
          dsimp only
          cases mem.storeBytesNat (addr.toNat + ma.offset) w val.toNat <;>
            exact stepCostStepLe_add (by decide) (by decide) (by decide) (by decide)

private theorem execLoadV128_stepCost (mem : WasmMem) (cost : WasmSimdCostVec)
    (cf : CallFrameSimd) (lf : LabelFrameSimd) (restLabels : List LabelFrameSimd)
    (callers : List CallFrameSimd) (restInstrs : List InstrSimd) (ma : MemArg) :
    StepCostStepLe cost (execLoadV128 mem cost cf lf restLabels callers restInstrs ma).finalCost := by
  unfold execLoadV128
  cases lf.vals with
  | nil => exact stepCostStepLe_refl cost
  | cons v _ =>
    cases v with
    | i64 _ | v128 _ => exact stepCostStepLe_refl cost
    | i32 addr =>
      dsimp only
      cases readV128 mem (addr.toNat + ma.offset) <;>
        exact stepCostStepLe_add (by decide) (by decide) (by decide) (by decide)

private theorem execStoreV128_stepCost (mem : WasmMem) (cost : WasmSimdCostVec)
    (cf : CallFrameSimd) (lf : LabelFrameSimd) (restLabels : List LabelFrameSimd)
    (callers : List CallFrameSimd) (restInstrs : List InstrSimd) (ma : MemArg) :
    StepCostStepLe cost (execStoreV128 mem cost cf lf restLabels callers restInstrs ma).finalCost := by
  unfold execStoreV128
  cases lf.vals with
  | nil => exact stepCostStepLe_refl cost
  | cons v1 tl =>
    cases v1 with
    | i32 _ | i64 _ => exact stepCostStepLe_refl cost
    | v128 val =>
      cases tl with
      | nil => exact stepCostStepLe_refl cost
      | cons v2 _ =>
        cases v2 with
        | i64 _ | v128 _ => exact stepCostStepLe_refl cost
        | i32 addr =>
          dsimp only
          cases writeV128 mem (addr.toNat + ma.offset) val <;>
            exact stepCostStepLe_add (by decide) (by decide) (by decide) (by decide)

private theorem stepCostStepLe_add_alu (c : WasmSimdCostVec) :
    StepCostStepLe c (c.add { alu := 1 }) :=
  stepCostStepLe_add (by decide) (by decide) (by decide) (by decide)

private theorem stepCostStepLe_add_branch (c : WasmSimdCostVec) :
    StepCostStepLe c (c.add { branch := 1 }) :=
  stepCostStepLe_add (by decide) (by decide) (by decide) (by decide)

private theorem stepCostStepLe_add_mulDiv (c : WasmSimdCostVec) :
    StepCostStepLe c (c.add { mulDiv := 1 }) :=
  stepCostStepLe_add (by decide) (by decide) (by decide) (by decide)

private theorem stepCostStepLe_add_call (c : WasmSimdCostVec) :
    StepCostStepLe c (c.add { call := 1 }) :=
  stepCostStepLe_add (by decide) (by decide) (by decide) (by decide)

private theorem stepCostStepLe_add_simd (c : WasmSimdCostVec) :
    StepCostStepLe c (c.add { simd := 1 }) :=
  stepCostStepLe_add (by decide) (by decide) (by decide) (by decide)

private theorem stepCostStepLe_add_mem (c : WasmSimdCostVec) :
    StepCostStepLe c (c.add { mem := 1 }) :=
  stepCostStepLe_add (by decide) (by decide) (by decide) (by decide)

private theorem stepCostStepLe_add_mulDiv_simd (c : WasmSimdCostVec) :
    StepCostStepLe c (c.add { mulDiv := 1, simd := 1 }) :=
  stepCostStepLe_add (by decide) (by decide) (by decide) (by decide)

private theorem stepSimdObs_cost_step_le (m : WasmSimdModule) (st : ExecStateSimd) :
    StepCostStepLe st.cost (stepSimdObs m st).finalCost := by
  unfold stepSimdObs
  cases st.frames with
  | nil => exact stepCostStepLe_refl _
  | cons cf callers =>
    dsimp only
    cases cf.labels with
    | nil => exact stepCostStepLe_refl _
    | cons lf restLabels =>
      dsimp only
      cases lf.rest with
      | nil =>
        dsimp only
        split
        · exact stepCostStepLe_refl _
        · cases restLabels with
          | nil =>
            rw [finishCallFrameSimd_cost_eq]
            exact stepCostStepLe_refl _
          | cons _ _ => exact stepCostStepLe_refl _
      | cons ins restInstrs =>
        dsimp only
        cases ins with
        | unreachable | block _ _ | loop _ _ => exact stepCostStepLe_add_branch _
        | nop | i32_const _ | i64_const _ => exact stepCostStepLe_add_alu _
        | memory_size => exact stepCostStepLe_add_mem _
        | v128_const _ => exact stepCostStepLe_add_simd _
        | if_ _ _ _ =>
          cases lf.vals with
          | nil => exact stepCostStepLe_refl _
          | cons v _ =>
            dsimp only
            cases v <;> first | exact stepCostStepLe_refl _ | exact stepCostStepLe_add_branch _
        | br _ =>
          rw [execBranchSimd_cost_eq]
          exact stepCostStepLe_add_branch _
        | br_if _ =>
          cases lf.vals with
          | nil => exact stepCostStepLe_refl _
          | cons v _ =>
            dsimp only
            cases v with
            | i64 _ | v128 _ => exact stepCostStepLe_refl _
            | i32 _ =>
              dsimp only
              split
              · rw [execBranchSimd_cost_eq]; exact stepCostStepLe_add_branch _
              · exact stepCostStepLe_add_branch _
        | return_ =>
          dsimp only
          split
          · exact stepCostStepLe_refl _
          · rw [finishCallFrameSimd_cost_eq]; exact stepCostStepLe_add_branch _
        | call fidx =>
          dsimp only
          split
          · exact stepCostStepLe_add_call _
          · cases funcTypeOfSimd? m fidx <;> cases m.codes[fidx]? <;> dsimp only
            all_goals first
              | exact stepCostStepLe_refl _
              | (split <;> first | exact stepCostStepLe_refl _ | exact stepCostStepLe_add_call _)
        | drop =>
          cases lf.vals <;> first | exact stepCostStepLe_refl _ | exact stepCostStepLe_add_alu _
        | select =>
          cases lf.vals with
          | nil => exact stepCostStepLe_refl _
          | cons v1 r1 =>
            dsimp only
            cases v1 with
            | i64 _ | v128 _ => exact stepCostStepLe_refl _
            | i32 _ =>
              cases r1 with
              | nil => exact stepCostStepLe_refl _
              | cons _ r2 =>
                cases r2 <;> first | exact stepCostStepLe_refl _ | exact stepCostStepLe_add_alu _
        | local_get idx =>
          dsimp only
          cases cf.locals[idx]? <;> first | exact stepCostStepLe_refl _ | exact stepCostStepLe_add_alu _
        | local_set _ | local_tee _ =>
          cases lf.vals with
          | nil => exact stepCostStepLe_refl _
          | cons _ _ =>
            dsimp only; split <;> first | exact stepCostStepLe_refl _ | exact stepCostStepLe_add_alu _
        | i32_load _ | i64_load _ | i32_load8_s _ | i32_load8_u _ | i32_load16_s _ | i32_load16_u _
        | i64_load8_s _ | i64_load8_u _ | i64_load16_s _ | i64_load16_u _ | i64_load32_s _ | i64_load32_u _ =>
          exact execLoadSimd_stepCost _ _ _ _ _ _ _ _ _ _
        | i32_store _ | i32_store8 _ | i32_store16 _ =>
          exact execStore32Simd_stepCost _ _ _ _ _ _ _ _ _
        | i64_store _ | i64_store8 _ | i64_store16 _ | i64_store32 _ =>
          exact execStore64Simd_stepCost _ _ _ _ _ _ _ _ _
        | v128_load _ => exact execLoadV128_stepCost _ _ _ _ _ _ _ _
        | v128_store _ => exact execStoreV128_stepCost _ _ _ _ _ _ _ _
        | i32_eqz | i32_clz | i32_ctz | i32_popcnt | i64_extend_i32_s | i64_extend_i32_u
        | i32_extend8_s | i32_extend16_s | i64_eqz | i64_clz | i64_ctz | i64_popcnt
        | i32_wrap_i64 | i64_extend8_s | i64_extend16_s | i64_extend32_s =>
          cases lf.vals with
          | nil => exact stepCostStepLe_refl _
          | cons v _ =>
            dsimp only
            cases v <;> first | exact stepCostStepLe_refl _ | exact stepCostStepLe_add_alu _
        | v128_not | i64x2_splat =>
          cases lf.vals with
          | nil => exact stepCostStepLe_refl _
          | cons v _ =>
            dsimp only
            cases v <;> first | exact stepCostStepLe_refl _ | exact stepCostStepLe_add_simd _
        | i32x4_extract_lane _ | i64x2_extract_lane _ =>
          cases lf.vals with
          | nil => exact stepCostStepLe_refl _
          | cons v _ =>
            dsimp only
            cases v with
            | i32 _ | i64 _ => exact stepCostStepLe_refl _
            | v128 _ =>
              dsimp only
              split
              · exact stepCostStepLe_add_simd _
              · exact stepCostStepLe_refl _
        | i32_eq | i32_ne | i32_lt_s | i32_lt_u | i32_gt_s | i32_gt_u
        | i32_le_s | i32_le_u | i32_ge_s | i32_ge_u
        | i32_add | i32_sub | i32_and | i32_or | i32_xor
        | i32_shl | i32_shr_s | i32_shr_u | i32_rotl | i32_rotr
        | i64_eq | i64_ne | i64_lt_s | i64_lt_u | i64_gt_s | i64_gt_u
        | i64_le_s | i64_le_u | i64_ge_s | i64_ge_u
        | i64_add | i64_sub | i64_and | i64_or | i64_xor
        | i64_shl | i64_shr_s | i64_shr_u | i64_rotl | i64_rotr =>
          cases lf.vals with
          | nil => exact stepCostStepLe_refl _
          | cons v1 r1 =>
            dsimp only
            cases v1 <;> first
              | exact stepCostStepLe_refl _
              | (cases r1 with
                 | nil => exact stepCostStepLe_refl _
                 | cons v2 _ =>
                   cases v2 <;> first | exact stepCostStepLe_refl _ | exact stepCostStepLe_add_alu _)
        | i32_mul | i64_mul =>
          cases lf.vals with
          | nil => exact stepCostStepLe_refl _
          | cons v1 r1 =>
            dsimp only
            cases v1 <;> first
              | exact stepCostStepLe_refl _
              | (cases r1 with
                 | nil => exact stepCostStepLe_refl _
                 | cons v2 _ =>
                   cases v2 <;> first | exact stepCostStepLe_refl _ | exact stepCostStepLe_add_mulDiv _)
        | v128_and | v128_andnot | v128_or | v128_xor | i32x4_eq
        | i64x2_add | i64x2_sub | i64x2_shl | i64x2_shr_u =>
          cases lf.vals with
          | nil => exact stepCostStepLe_refl _
          | cons v1 r1 =>
            dsimp only
            cases v1 <;> first
              | exact stepCostStepLe_refl _
              | (cases r1 with
                 | nil => exact stepCostStepLe_refl _
                 | cons v2 _ =>
                   cases v2 <;> first | exact stepCostStepLe_refl _ | exact stepCostStepLe_add_simd _)
        | i64x2_mul =>
          cases lf.vals with
          | nil => exact stepCostStepLe_refl _
          | cons v1 r1 =>
            dsimp only
            cases v1 <;> first
              | exact stepCostStepLe_refl _
              | (cases r1 with
                 | nil => exact stepCostStepLe_refl _
                 | cons v2 _ =>
                   cases v2 <;> first | exact stepCostStepLe_refl _ | exact stepCostStepLe_add_mulDiv_simd _)
        | i64x2_replace_lane _ =>
          cases lf.vals with
          | nil => exact stepCostStepLe_refl _
          | cons v1 r1 =>
            dsimp only
            cases v1 with
            | i32 _ | v128 _ => exact stepCostStepLe_refl _
            | i64 _ =>
              cases r1 with
              | nil => exact stepCostStepLe_refl _
              | cons v2 _ =>
                cases v2 with
                | i32 _ | i64 _ => exact stepCostStepLe_refl _
                | v128 _ =>
                  dsimp only
                  split
                  · exact stepCostStepLe_add_simd _
                  · exact stepCostStepLe_refl _
        | i32_div_s | i32_div_u | i32_rem_s | i32_rem_u =>
          cases lf.vals with
          | nil => exact stepCostStepLe_refl _
          | cons v1 r1 =>
            dsimp only
            cases v1 with
            | i64 _ | v128 _ => exact stepCostStepLe_refl _
            | i32 b =>
              cases r1 with
              | nil => exact stepCostStepLe_refl _
              | cons v2 _ =>
                cases v2 with
                | i64 _ | v128 _ => exact stepCostStepLe_refl _
                | i32 a =>
                  dsimp only
                  first
                    | (cases wasmDivS32 a b <;> exact stepCostStepLe_add_mulDiv _)
                    | (cases wasmDivU32 a b <;> exact stepCostStepLe_add_mulDiv _)
                    | (cases wasmRemS32 a b <;> exact stepCostStepLe_add_mulDiv _)
                    | (cases wasmRemU32 a b <;> exact stepCostStepLe_add_mulDiv _)
        | i64_div_s | i64_div_u | i64_rem_s | i64_rem_u =>
          cases lf.vals with
          | nil => exact stepCostStepLe_refl _
          | cons v1 r1 =>
            dsimp only
            cases v1 with
            | i32 _ | v128 _ => exact stepCostStepLe_refl _
            | i64 b =>
              cases r1 with
              | nil => exact stepCostStepLe_refl _
              | cons v2 _ =>
                cases v2 with
                | i32 _ | v128 _ => exact stepCostStepLe_refl _
                | i64 a =>
                  dsimp only
                  first
                    | (cases wasmDivS64 a b <;> exact stepCostStepLe_add_mulDiv _)
                    | (cases wasmDivU64 a b <;> exact stepCostStepLe_add_mulDiv _)
                    | (cases wasmRemS64 a b <;> exact stepCostStepLe_add_mulDiv _)
                    | (cases wasmRemU64 a b <;> exact stepCostStepLe_add_mulDiv _)

/-- Universal fuel-based per-axis cost ceiling for `runSimdObsAux`. -/
theorem runSimdObsAux_cost_le_fuel (m : WasmSimdModule) (k : Nat) (st : ExecStateSimd)
    (revObs : List WasmSimdObsEvent) (vals : List ValSimd) (mem : WasmMem)
    (cost : WasmSimdCostVec) (obs : List WasmSimdObsEvent)
    (hok : runSimdObsAux m k st revObs = .ok vals mem cost obs) :
    cost.alu + cost.simd ≤ st.cost.alu + st.cost.simd + k ∧
    cost.mem ≤ st.cost.mem + k ∧
    cost.branch + cost.call ≤ st.cost.branch + st.cost.call + k ∧
    cost.mulDiv ≤ st.cost.mulDiv + k := by
  induction k generalizing st revObs with
  | zero => simp [runSimdObsAux] at hok
  | succ n ih =>
    unfold runSimdObsAux at hok
    have hstep := stepSimdObs_cost_step_le m st
    cases hs : stepSimdObs m st with
    | cont st' evs =>
      rw [hs] at hok hstep
      have ⟨h1, h2, h3, h4⟩ := ih st' (evs.reverse ++ revObs) hok
      dsimp only [StepCostStepLe, StepOutcomeSimd.finalCost] at hstep
      exact ⟨by omega, by omega, by omega, by omega⟩
    | halt vs m' c' evs =>
      rw [hs] at hok hstep
      dsimp only [StepCostStepLe, StepOutcomeSimd.finalCost] at hstep
      injection hok with _ _ hc _
      rw [← hc]
      exact ⟨by omega, by omega, by omega, by omega⟩
    | trap _ _ _ _ => rw [hs] at hok; cases hok

/-- Universal fuel-based per-axis cost ceiling for `execL3WorkerObs`. -/
theorem execL3WorkerObs_cost_le_fuel (m : SharedRegionModule) (entry : String) (args : List Val)
    (initMem : WasmMem) (k : Nat) (vals : List ValSimd) (mem : WasmMem)
    (cost : WasmSimdCostVec) (obs : List WasmSimdObsEvent)
    (hok : execL3WorkerObs m entry args initMem k = .ok vals mem cost obs) :
    cost.alu + cost.simd ≤ k ∧
    cost.mem ≤ k ∧
    cost.branch + cost.call ≤ k ∧
    cost.mulDiv ≤ k := by
  unfold execL3WorkerObs WasmSimd.execSimdModuleObs at hok
  cases hf : WasmSimd.findExportedFuncSimd m.toExecModule entry with
  | none => rw [hf] at hok; cases hok
  | some fidx =>
    rw [hf] at hok; dsimp only at hok
    cases hi : WasmSimd.initExecStateSimd m.toExecModule fidx args initMem with
    | none => rw [hi] at hok; cases hok
    | some st0 =>
      rw [hi] at hok; dsimp only at hok
      have hcost0 : st0.cost = WasmSimdCostVec.zero := by
        unfold WasmSimd.initExecStateSimd at hi
        split at hi
        · split at hi
          · injection hi with hEq; rw [← hEq]
          · cases hi
        · cases hi
      have ⟨h1, h2, h3, h4⟩ := runSimdObsAux_cost_le_fuel m.toExecModule k st0 [] vals mem cost obs hok
      rw [hcost0] at h1 h2 h3 h4
      dsimp only [WasmSimdCostVec.zero] at h1 h2 h3 h4
      exact ⟨by omega, by omega, by omega, by omega⟩

end WrelaTargets.Isa.WasmSharedRegionsTarget
