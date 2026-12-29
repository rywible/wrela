/-
  WrelaTargets.Isa.WasmSharedRegions: Tier 0B formal model of the
  Level 3 `shared_regions` WebAssembly execution profile.

  CONSERVATIVE ISOLATION GUARANTEE:
  - Imports `WrelaCore.Core.RelationsAndOwnership`, `WrelaTargets.Isa.Wasm`, and
    `WrelaTargets.Isa.WasmSimd` WITHOUT modifying `lean/core/`, `Wasm.lean`, or
    `WasmSimd.lean`.
  - Preserves `core_kernel_id` and private `wasm_int` / `wasm_simd128`
    refusal of shared-memory imports unconditionally.
  - Zero duplicate instruction decoders or evaluators: reuses `WasmSimd`'s exact
    instruction AST, binary instruction/body decoder, typed validator, small-step
    operational semantics (`stepSimdObs`), and observation trace (`WasmSimdObsEvent`).

  Contents:
  1. Strict `shared_regions` module AST, encoder, decoder, and validator:
     - Permits both `wasm_int` (scalar) and `wasm_simd128` (integer SIMD).
     - Permits STRICTLY ONE guest import: `"env"."memory"` shared linear memory
       with `minPages = maxPages` and `1 ≤ maxPages ≤ MAX_L3_PAGES` (`1200` = 75 MiB).
     - Strictly rejects extra/non-memory/non-shared/unbounded/unequal imports,
       internal memory section (section 5), guest atomics (`0xFE`), `memory.grow`
       (`0x40`), start section (section 8), active/passive data segments (sections 11/12),
       tables/indirect calls, floats, relaxed/float SIMD, and `v128` exported signatures.
     - Proves canonical round-trip (`decodeSharedRegionModule_encodeSharedRegionModule`)
       and unconditional private-profile rejection (`private_profile_rejects_shared_import`).
  2. Physical half-open byte-interval layout (`ByteRegion`, `L3RegionLayout`,
     `L3LayoutValid`) in exact `Nat` (no 32-bit wraparound) with decidable checker
     and formal bridge to `WrelaCore.Core.RelationsAndOwnership` (`disjointMap`,
     `unionMap`, `SepStar`).
  3. Byte-level access safety (`WorkerAccessSafe`) derived directly from
     `WasmSimd.WasmSimdObsEvent` (`memLoad`, `memLoad16`, `memStore`, `memStore16`),
     covering every reachable load/store including unaligned 16-byte SIMD tails.
  4. Core Level 3 Soundness Theorems (zero `sorry`, `{propext, Quot.sound, Classical.choice}`):
     - `l3_input_immutability` (single-worker & arbitrary interleaved multi-worker)
     - `l3_worker_noninterference` (outcome, `outputRegion i`, cost, obs invariant to peers)
     - `l3_interleaved_schedule_independence` (fine-grained single-step interleavings)
     - `l3_schedule_independence` (coarse-grained worker permutations)
     - `l3_join_equiv_private_copy` & `l3_join_matches_matrix_ref`
     - `l3_lifecycle_retire_and_no_partial_publish` (generation fencing, quiescence,
       `publishIfCommitted`, full backing scrub, and quarantine on uncertain teardown).
-/

import WrelaCore.Core.RelationsAndOwnership
import WrelaTargets.Isa.Wasm
import WrelaTargets.Isa.WasmSimd

namespace WrelaTargets.Isa.WasmSharedRegions

open WrelaCore.Core.RelationsAndOwnership
open WrelaTargets.Isa.Wasm
open WrelaTargets.Isa.WasmSimd

/-! ## 1. Profile Constants, Shared-Memory Import AST & Profile Classification -/

/-- Maximum permitted shared linear memory pages in `shared_regions`
    (75 MiB = 1200 × 64 KiB). -/
def MAX_L3_PAGES : Nat := 1200

/-- Version identifier for the `shared_regions` guest ABI. -/
def WASM_SHARED_REGIONS_ABI_VERSION : Nat := 1

/-- Canonical shared memory import module name. -/
def L3_IMPORT_MOD_NAME : String := "env"

/-- Canonical shared memory import field name. -/
def L3_IMPORT_FIELD_NAME : String := "memory"

/-- Shared linear memory limits (`initial == maximum`, `1 ≤ maxPages ≤ MAX_L3_PAGES`). -/
structure SharedMemLimits where
  minPages : Nat
  maxPages : Nat
  deriving DecidableEq, BEq, Repr

/-- Single designated shared-memory guest import in `shared_regions`. -/
structure SharedMemImport where
  modName   : String
  fieldName : String
  limits    : SharedMemLimits
  deriving DecidableEq, BEq, Repr

/-- Check that a shared-memory import satisfies the frozen Level 3 contract:
    `modName = "env"`, `fieldName = "memory"`, `minPages = maxPages`,
    `1 ≤ maxPages ≤ MAX_L3_PAGES`. -/
def SharedMemImport.isValidL3 (imp : SharedMemImport) : Bool :=
  imp.modName == L3_IMPORT_MOD_NAME &&
  imp.fieldName == L3_IMPORT_FIELD_NAME &&
  imp.limits.minPages == imp.limits.maxPages &&
  decide (1 ≤ imp.limits.maxPages) &&
  decide (imp.limits.maxPages ≤ MAX_L3_PAGES)

/-- Canonical constructor for a valid Level 3 `"env"."memory"` fixed-size shared import. -/
def mkL3SharedImport (pages : Nat) : SharedMemImport :=
  { modName   := L3_IMPORT_MOD_NAME
    fieldName := L3_IMPORT_FIELD_NAME
    limits    := { minPages := pages, maxPages := pages } }

/-- Level 3 `shared_regions` Wasm module AST:
    - Strictly ONE guest import (`sharedImport : SharedMemImport`)
    - ZERO internal memory section (section 5 forbidden)
    - ZERO tables, globals, start function, element segments, or data segments
    - Reuses `WasmSimd`'s `FuncTypeSimd` and `FuncBodySimd` (supporting both
      `wasm_int` scalar and `wasm_simd128` integer subsets). -/
structure SharedRegionModule where
  types        : List FuncTypeSimd
  sharedImport : SharedMemImport
  funcs        : List Nat
  exports      : List Export
  codes        : List FuncBodySimd
  deriving BEq, Repr

/-- Project a `SharedRegionModule` onto a `WasmSimdModule` so execution and
    instruction-level validation reuse `WasmSimd` directly with zero duplication. -/
def SharedRegionModule.toExecModule (m : SharedRegionModule) : WasmSimdModule :=
  { types   := m.types
    funcs   := m.funcs
    memory  := some { minPages := m.sharedImport.limits.minPages
                      maxPages := m.sharedImport.limits.maxPages }
    exports := m.exports
    codes   := m.codes }

/-- Build a `SharedRegionModule` from a scalar `wasm_int` module by replacing its
    memory declaration with the designated Level 3 fixed-size shared import. -/
def SharedRegionModule.ofScalar (m : WasmModule) (pages : Nat) : SharedRegionModule :=
  { types        := m.types.map FuncTypeSimd.ofScalar
    sharedImport := mkL3SharedImport pages
    funcs        := m.funcs
    exports      := m.exports
    codes        := m.codes.map embedScalarFuncBody }

/- Check whether an `InstrSimd` belongs strictly to the scalar `wasm_int` subset. -/
mutual
def isScalarInstrSimd : InstrSimd → Bool
  | .block bt body => bt.resultTypes.all ValTypeSimd.isScalar && isScalarInstrsSimd body
  | .loop bt body => bt.resultTypes.all ValTypeSimd.isScalar && isScalarInstrsSimd body
  | .if_ bt tb none => bt.resultTypes.all ValTypeSimd.isScalar && isScalarInstrsSimd tb
  | .if_ bt tb (some eb) =>
    bt.resultTypes.all ValTypeSimd.isScalar && isScalarInstrsSimd tb && isScalarInstrsSimd eb
  | .v128_load _ | .v128_store _ | .v128_const _ | .v128_not | .v128_and | .v128_andnot
  | .v128_or | .v128_xor | .i32x4_eq | .i32x4_extract_lane _ | .i64x2_splat
  | .i64x2_extract_lane _ | .i64x2_replace_lane _ | .i64x2_add | .i64x2_sub | .i64x2_mul
  | .i64x2_shl | .i64x2_shr_u => false
  | _ => true

def isScalarInstrsSimd : List InstrSimd → Bool
  | [] => true
  | i :: rest => isScalarInstrSimd i && isScalarInstrsSimd rest
end

/-- Check whether a `SharedRegionModule` uses strictly the `wasm_int` scalar subset. -/
def SharedRegionModule.isScalarOnly (m : SharedRegionModule) : Bool :=
  m.types.all FuncTypeSimd.isHostAbiScalar &&
  m.codes.all (fun fb => fb.locals.all (fun d => d.ty.isScalar) && isScalarInstrsSimd fb.body)

/-- Decoder errors specific to `shared_regions`, extending `DecodeSimdErr`. -/
inductive DecodeL3Err where
  | simd (e : DecodeSimdErr)
  | missingSharedImport
  | invalidImportCount (count : Nat)
  | forbiddenImportKind (kind : UInt8)
  | invalidImportName (modName fieldName : String)
  | nonSharedMemoryImport (flags : UInt8)
  | unboundedSharedMemoryImport (flags : UInt8)
  | unequalSharedMemLimits (minP maxP : Nat)
  | zeroSharedMemPages
  | sharedMemExceedsMax (pages : Nat)
  | forbiddenInternalMemorySection
  deriving DecidableEq, BEq, Repr

/-- Validator errors specific to `shared_regions`, extending `ValidateSimdErr`. -/
inductive ValidateL3Err where
  | simd (e : ValidateSimdErr)
  | invalidImportName (modName fieldName : String)
  | unequalSharedMemLimits (minP maxP : Nat)
  | zeroSharedMemPages
  | sharedMemExceedsMax (pages : Nat)
  deriving DecidableEq, BEq, Repr

/-- Witnessed validated Level 3 `shared_regions` module. -/
structure ValidatedSharedRegionModule where
  mod : SharedRegionModule
  deriving BEq, Repr

/-! ## 2. Canonical Binary Encoder, Decoder & Validator for `shared_regions` -/

/-- Encode shared memory limits using WebAssembly threads-proposal shared flags `0x03`
    (`has_maximum = 1`, `shared = 1`, `memory64 = 0`). -/
def encodeSharedMemLimits (lim : SharedMemLimits) : List UInt8 :=
  [0x03] ++ encodeU32Leb lim.minPages ++ encodeU32Leb lim.maxPages

/-- Encode the single shared-memory import entry (`kind = 0x02` memory). -/
def encodeSharedMemImport (imp : SharedMemImport) : List UInt8 :=
  encodeName imp.modName ++ encodeName imp.fieldName ++ [0x02] ++ encodeSharedMemLimits imp.limits

def encodeTypeSecL3 (m : SharedRegionModule) : List UInt8 :=
  if m.types.isEmpty then [] else encodeSection 1 (encodeVec encodeFuncTypeSimd m.types)

def encodeImportSecL3 (m : SharedRegionModule) : List UInt8 :=
  encodeSection 2 (encodeVec encodeSharedMemImport [m.sharedImport])

def encodeFuncSecL3 (m : SharedRegionModule) : List UInt8 :=
  if m.funcs.isEmpty then [] else encodeSection 3 (encodeVec encodeU32Leb m.funcs)

def encodeExportSecL3 (m : SharedRegionModule) : List UInt8 :=
  if m.exports.isEmpty then [] else encodeSection 7 (encodeVec encodeExport m.exports)

def encodeCodeSecL3 (m : SharedRegionModule) : List UInt8 :=
  if m.codes.isEmpty then [] else encodeSection 10 (encodeVec encodeFuncBodySimd m.codes)

/-- Canonical binary encoder for `shared_regions` modules. -/
def encodeSharedRegionModule (m : SharedRegionModule) : List UInt8 :=
  WASM_MAGIC ++ WASM_VERSION ++
    encodeTypeSecL3 m ++ encodeImportSecL3 m ++ encodeFuncSecL3 m ++
    encodeExportSecL3 m ++ encodeCodeSecL3 m

/-- Decode shared linear memory limits for `shared_regions`:
    strictly requires flags `0x03` (`shared = 1`, `has_max = 1`, `memory64 = 0`),
    `minPages = maxPages`, and `1 ≤ maxPages ≤ MAX_L3_PAGES`. -/
def decodeSharedMemLimits : List UInt8 → Except DecodeL3Err (SharedMemLimits × List UInt8)
  | [] => .error (.simd (.base .truncated))
  | flags :: r0 =>
    if (flags &&& 0x04) != 0 then
      .error (.simd (.base .memory64Forbidden))
    else if (flags &&& 0x02) == 0 then
      .error (.nonSharedMemoryImport flags)
    else if (flags &&& 0x01) == 0 then
      .error (.unboundedSharedMemoryImport flags)
    else if flags != 0x03 then
      .error (.simd (.base (.invalidLimitsFlags flags)))
    else do
      let (minP, r1) ← (decodeU32Leb r0).mapError (fun e => DecodeL3Err.simd (.base e))
      let (maxP, r2) ← (decodeU32Leb r1).mapError (fun e => DecodeL3Err.simd (.base e))
      if minP != maxP then
        .error (.unequalSharedMemLimits minP maxP)
      else if maxP == 0 then
        .error .zeroSharedMemPages
      else if maxP > MAX_L3_PAGES then
        .error (.sharedMemExceedsMax maxP)
      else
        .ok ({ minPages := minP, maxPages := maxP }, r2)

/-- Decode the single permitted shared-memory import entry (`"env"."memory"`). -/
def decodeSharedMemImport (bs : List UInt8) : Except DecodeL3Err (SharedMemImport × List UInt8) := do
  let (modName, r1) ← (decodeName bs).mapError (fun e => DecodeL3Err.simd (.base e))
  let (fieldName, r2) ← (decodeName r1).mapError (fun e => DecodeL3Err.simd (.base e))
  match r2 with
  | [] => .error (.simd (.base .truncated))
  | 0x02 :: r3 =>
    let (lim, r4) ← decodeSharedMemLimits r3
    if modName != L3_IMPORT_MOD_NAME || fieldName != L3_IMPORT_FIELD_NAME then
      .error (.invalidImportName modName fieldName)
    else
      .ok ({ modName := modName, fieldName := fieldName, limits := lim }, r4)
  | kind :: _ => .error (.forbiddenImportKind kind)

/-- Decode section 2 (Import) strictly for `shared_regions`:
    requires EXACTLY ONE import and zero trailing payload bytes. -/
def decodeImportSecL3 (payload : List UInt8) : Except DecodeL3Err SharedMemImport := do
  let (cnt, r1) ← (decodeU32Leb payload).mapError (fun e => DecodeL3Err.simd (.base e))
  if cnt != 1 then
    .error (.invalidImportCount cnt)
  else do
    let (imp, rem) ← decodeSharedMemImport r1
    if !rem.isEmpty then
      .error (.simd (.base .sectionSizeMismatch))
    else
      .ok imp

/-- Structured classification of WebAssembly section IDs for `shared_regions`. -/
inductive L3SecKind where
  | typeSec
  | importSec
  | funcSec
  | exportSec
  | codeSec
  | forbidden (err : DecodeL3Err)
  deriving DecidableEq, BEq, Repr

def classifyL3Sec (secId : UInt8) : L3SecKind :=
  if secId == 1 then .typeSec
  else if secId == 2 then .importSec
  else if secId == 3 then .funcSec
  else if secId == 4 then .forbidden (.simd (.base .forbiddenTableSection))
  else if secId == 5 then .forbidden .forbiddenInternalMemorySection
  else if secId == 6 then .forbidden (.simd (.base .forbiddenGlobalSection))
  else if secId == 7 then .exportSec
  else if secId == 8 then .forbidden (.simd (.base .forbiddenStartSection))
  else if secId == 9 then .forbidden (.simd (.base .forbiddenElemSection))
  else if secId == 10 then .codeSec
  else if secId == 11 then .forbidden (.simd (.base .forbiddenDataSection))
  else if secId == 12 then .forbidden (.simd (.base .forbiddenDataSection))
  else .forbidden (.simd (.base (.unsupportedSection secId)))

/-- Accumulator while decoding `shared_regions` sections. -/
structure L3ModuleAcc where
  types        : List FuncTypeSimd := []
  sharedImport : Option SharedMemImport := none
  funcs        : List Nat := []
  exports      : List Export := []
  codes        : List FuncBodySimd := []
  deriving BEq, Repr

/-- Strict section decoder for `shared_regions` with ascending section IDs:
    - Accepts ONLY sections 1 (Type), 2 (Import), 3 (Func), 7 (Export), 10 (Code).
    - Reuses `WasmSimd.decodeFuncTypeSimd` and `WasmSimd.decodeFuncBodySimd` directly
      (zero duplicate instruction decoders; rejects atomics `0xFE`, `memory.grow` `0x40`,
      `call_indirect` `0x11`, floats, float SIMD, relaxed SIMD, and bad lanes).
    - Strictly rejects section 5 (internal memory), section 4 (tables), section 6 (globals),
      section 8 (start), section 9 (elem), and sections 11/12 (data segments). -/
def decodeSectionsL3 (fuel : Nat) (prevId : Nat) (acc : L3ModuleAcc) (bs : List UInt8) :
    Except DecodeL3Err SharedRegionModule :=
  match bs with
  | [] =>
    match acc.sharedImport with
    | none => .error .missingSharedImport
    | some imp =>
      .ok { types := acc.types, sharedImport := imp, funcs := acc.funcs,
            exports := acc.exports, codes := acc.codes }
  | secId :: r0 =>
    match fuel with
    | 0 => .error (.simd (.base .trailingBytes))
    | fuel' + 1 =>
      match classifyL3Sec secId with
      | .forbidden err => .error err
      | .typeSec =>
        if 1 ≤ prevId then .error (.simd (.base (.outOfOrderSection secId)))
        else do
          let (secLen, r1) ← (decodeU32Leb r0).mapError (fun e => DecodeL3Err.simd (.base e))
          let (payload, rRest) ← (takeExact secLen r1).mapError (fun e => DecodeL3Err.simd (.base e))
          let (ts, rem) ← (decodeVecSimd decodeFuncTypeSimd payload).mapError DecodeL3Err.simd
          if !rem.isEmpty then .error (.simd (.base .sectionSizeMismatch))
          else decodeSectionsL3 fuel' 1 { acc with types := ts } rRest
      | .importSec =>
        if 2 ≤ prevId then .error (.simd (.base (.outOfOrderSection secId)))
        else do
          let (secLen, r1) ← (decodeU32Leb r0).mapError (fun e => DecodeL3Err.simd (.base e))
          let (payload, rRest) ← (takeExact secLen r1).mapError (fun e => DecodeL3Err.simd (.base e))
          let imp ← decodeImportSecL3 payload
          decodeSectionsL3 fuel' 2 { acc with sharedImport := some imp } rRest
      | .funcSec =>
        if 3 ≤ prevId then .error (.simd (.base (.outOfOrderSection secId)))
        else do
          let (secLen, r1) ← (decodeU32Leb r0).mapError (fun e => DecodeL3Err.simd (.base e))
          let (payload, rRest) ← (takeExact secLen r1).mapError (fun e => DecodeL3Err.simd (.base e))
          let (fs, rem) ← (decodeVec decodeU32Leb payload).mapError (fun e => DecodeL3Err.simd (.base e))
          if !rem.isEmpty then .error (.simd (.base .sectionSizeMismatch))
          else decodeSectionsL3 fuel' 3 { acc with funcs := fs } rRest
      | .exportSec =>
        if 7 ≤ prevId then .error (.simd (.base (.outOfOrderSection secId)))
        else do
          let (secLen, r1) ← (decodeU32Leb r0).mapError (fun e => DecodeL3Err.simd (.base e))
          let (payload, rRest) ← (takeExact secLen r1).mapError (fun e => DecodeL3Err.simd (.base e))
          let (es, rem) ← (decodeVec decodeExport payload).mapError (fun e => DecodeL3Err.simd (.base e))
          if !rem.isEmpty then .error (.simd (.base .sectionSizeMismatch))
          else decodeSectionsL3 fuel' 7 { acc with exports := es } rRest
      | .codeSec =>
        if 10 ≤ prevId then .error (.simd (.base (.outOfOrderSection secId)))
        else do
          let (secLen, r1) ← (decodeU32Leb r0).mapError (fun e => DecodeL3Err.simd (.base e))
          let (payload, rRest) ← (takeExact secLen r1).mapError (fun e => DecodeL3Err.simd (.base e))
          let (cs, rem) ← (decodeVecSimd decodeFuncBodySimd payload).mapError DecodeL3Err.simd
          if !rem.isEmpty then .error (.simd (.base .sectionSizeMismatch))
          else decodeSectionsL3 fuel' 10 { acc with codes := cs } rRest

/-- Strict canonical binary decoder for Level 3 `shared_regions` Wasm modules. -/
def decodeSharedRegionModule (bs : List UInt8) : Except DecodeL3Err SharedRegionModule :=
  if bs.length < 8 then
    .error (.simd (.base .truncated))
  else if bs.take 4 != WASM_MAGIC then
    .error (.simd (.base .badMagic))
  else if (bs.drop 4).take 4 != WASM_VERSION then
    .error (.simd (.base .badVersion))
  else
    decodeSectionsL3 6 0 {} (bs.drop 8)

/-- Strict static validator for Level 3 `shared_regions` Wasm modules.
    Checks the frozen shared-memory import constraints (`env.memory`, `min == max`,
    `1 ≤ max ≤ MAX_L3_PAGES`), and reuses `WasmSimd`'s typed stack/control/alignment/lane
    and scalar host-ABI (`exportUsesV128`) validators directly without duplication. -/
def validateSharedRegionModule (m : SharedRegionModule) :
    Except ValidateL3Err ValidatedSharedRegionModule := do
  let imp := m.sharedImport
  if imp.modName != L3_IMPORT_MOD_NAME || imp.fieldName != L3_IMPORT_FIELD_NAME then
    .error (.invalidImportName imp.modName imp.fieldName)
  else if imp.limits.minPages != imp.limits.maxPages then
    .error (.unequalSharedMemLimits imp.limits.minPages imp.limits.maxPages)
  else if imp.limits.maxPages == 0 then
    .error .zeroSharedMemPages
  else if imp.limits.maxPages > MAX_L3_PAGES then
    .error (.sharedMemExceedsMax imp.limits.maxPages)
  else if m.funcs.length != m.codes.length then
    .error (.simd .funcCodeCountMismatch)
  else do
    let em := m.toExecModule
    (validateFuncTypesInRange em.types.length em.funcs).mapError ValidateL3Err.simd
    (checkUniqueExportsSimd [] em.exports).mapError ValidateL3Err.simd
    (validateExportsSimd em em.exports).mapError ValidateL3Err.simd
    (validateFuncListSimd em em.funcs em.codes).mapError ValidateL3Err.simd
    return { mod := m }

/-- Canonical encodability predicate for `SharedRegionModule` round-trip proof. -/
def SharedRegionModule.Encodable (m : SharedRegionModule) : Prop :=
  m.sharedImport.modName = L3_IMPORT_MOD_NAME ∧
  m.sharedImport.fieldName = L3_IMPORT_FIELD_NAME ∧
  m.sharedImport.modName.toUTF8.toList.length < 2 ^ 32 ∧
  String.fromUTF8? (ByteArray.mk m.sharedImport.modName.toUTF8.toList.toArray) = some m.sharedImport.modName ∧
  m.sharedImport.fieldName.toUTF8.toList.length < 2 ^ 32 ∧
  String.fromUTF8? (ByteArray.mk m.sharedImport.fieldName.toUTF8.toList.toArray) = some m.sharedImport.fieldName ∧
  m.sharedImport.limits.minPages = m.sharedImport.limits.maxPages ∧
  1 ≤ m.sharedImport.limits.maxPages ∧
  m.sharedImport.limits.maxPages ≤ MAX_L3_PAGES ∧
  (encodeVec encodeSharedMemImport [m.sharedImport]).length < 2 ^ 32 ∧
  m.types.length < 2 ^ 32 ∧
  (∀ ft ∈ m.types, ft.params.length < 2 ^ 32 ∧ ft.results.length < 2 ^ 32) ∧
  (encodeVec encodeFuncTypeSimd m.types).length < 2 ^ 32 ∧
  m.funcs.length < 2 ^ 32 ∧
  (∀ f ∈ m.funcs, f < 2 ^ 32) ∧
  (encodeVec encodeU32Leb m.funcs).length < 2 ^ 32 ∧
  m.exports.length < 2 ^ 32 ∧
  (∀ e ∈ m.exports, e.name.toUTF8.toList.length < 2 ^ 32 ∧ e.desc.index < 2 ^ 32 ∧
    String.fromUTF8? (ByteArray.mk e.name.toUTF8.toList.toArray) = some e.name) ∧
  (encodeVec encodeExport m.exports).length < 2 ^ 32 ∧
  m.codes.length < 2 ^ 32 ∧
  (∀ fb ∈ m.codes, fb.Encodable) ∧
  (encodeVec encodeFuncBodySimd m.codes).length < 2 ^ 32

/-! ### 2.1 Private Profile Preservation & Level 3 Rejection Theorems -/

private theorem classifyL3Sec_eq_typeSec {secId : UInt8} (h : classifyL3Sec secId = .typeSec) :
    secId = 1 := by
  unfold classifyL3Sec at h
  by_cases h1 : secId == 1
  · exact beq_iff_eq.mp h1
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
    repeat (split at h <;> try cases h)

private theorem classifyL3Sec_eq_importSec {secId : UInt8} (h : classifyL3Sec secId = .importSec) :
    secId = 2 := by
  unfold classifyL3Sec at h
  by_cases h1 : secId == 1
  · simp [h1] at h
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h2 : secId == 2
    · exact beq_iff_eq.mp h2
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
      repeat (split at h <;> try cases h)

private theorem decodeSectionsL3_no_import_after_two (fuel prev : Nat) (acc : L3ModuleAcc)
    (bs : List UInt8) (hprev : 2 ≤ prev) (hnone : acc.sharedImport = none) :
    (decodeSectionsL3 fuel prev acc bs).isOk = false := by
  induction fuel generalizing prev acc bs with
  | zero =>
    cases bs with
    | nil => simp [decodeSectionsL3, hnone, Except.isOk, Except.toBool]
    | cons _ _ => simp [decodeSectionsL3, Except.isOk, Except.toBool]
  | succ fuel' ih =>
    cases bs with
    | nil => simp [decodeSectionsL3, hnone, Except.isOk, Except.toBool]
    | cons secId r0 =>
      unfold decodeSectionsL3
      cases hcl : classifyL3Sec secId with
      | forbidden _ => simp [Except.isOk, Except.toBool]
      | typeSec =>
        have hle : 1 ≤ prev := by omega
        simp [hle, Except.isOk, Except.toBool]
      | importSec =>
        simp [hprev, Except.isOk, Except.toBool]
      | funcSec =>
        by_cases hle : 3 ≤ prev
        · simp [hle, Except.isOk, Except.toBool]
        · simp only [hle, ↓reduceIte]
          cases h1 : decodeU32Leb r0 with
          | error _ => simp [Except.mapError, bind, Except.bind, Except.isOk, Except.toBool]
          | ok p1 =>
            simp only [Except.mapError, bind, Except.bind]
            cases h2 : takeExact p1.1 p1.2 with
            | error _ => simp [Except.isOk, Except.toBool]
            | ok p2 =>
              dsimp only
              cases h3 : decodeVec decodeU32Leb p2.1 with
              | error _ => simp [Except.isOk, Except.toBool]
              | ok p3 =>
                dsimp only
                split
                · simp [Except.isOk, Except.toBool]
                · exact ih 3 { acc with funcs := p3.1 } p2.2 (by omega) hnone
      | exportSec =>
        by_cases hle : 7 ≤ prev
        · simp [hle, Except.isOk, Except.toBool]
        · simp only [hle, ↓reduceIte]
          cases h1 : decodeU32Leb r0 with
          | error _ => simp [Except.mapError, bind, Except.bind, Except.isOk, Except.toBool]
          | ok p1 =>
            simp only [Except.mapError, bind, Except.bind]
            cases h2 : takeExact p1.1 p1.2 with
            | error _ => simp [Except.isOk, Except.toBool]
            | ok p2 =>
              dsimp only
              cases h3 : decodeVec decodeExport p2.1 with
              | error _ => simp [Except.isOk, Except.toBool]
              | ok p3 =>
                dsimp only
                split
                · simp [Except.isOk, Except.toBool]
                · exact ih 7 { acc with exports := p3.1 } p2.2 (by omega) hnone
      | codeSec =>
        by_cases hle : 10 ≤ prev
        · simp [hle, Except.isOk, Except.toBool]
        · simp only [hle, ↓reduceIte]
          cases h1 : decodeU32Leb r0 with
          | error _ => simp [Except.mapError, bind, Except.bind, Except.isOk, Except.toBool]
          | ok p1 =>
            simp only [Except.mapError, bind, Except.bind]
            cases h2 : takeExact p1.1 p1.2 with
            | error _ => simp [Except.isOk, Except.toBool]
            | ok p2 =>
              dsimp only
              cases h3 : decodeVecSimd decodeFuncBodySimd p2.1 with
              | error _ => simp [Except.isOk, Except.toBool]
              | ok p3 =>
                dsimp only
                split
                · simp [Except.isOk, Except.toBool]
                · exact ih 10 { acc with codes := p3.1 } p2.2 (by omega) hnone

private theorem decodeSectionsL3_ok_prev1_implies_head2 (fuel : Nat) (acc : L3ModuleAcc)
    (bs : List UInt8) (m : SharedRegionModule)
    (hnone : acc.sharedImport = none)
    (hok : decodeSectionsL3 fuel 1 acc bs = .ok m) :
    ∃ r2, bs = 2 :: r2 := by
  cases fuel with
  | zero =>
    cases bs with
    | nil => simp [decodeSectionsL3, hnone] at hok
    | cons _ _ => simp [decodeSectionsL3] at hok
  | succ fuel' =>
    cases bs with
    | nil => simp [decodeSectionsL3, hnone] at hok
    | cons secId r0 =>
      unfold decodeSectionsL3 at hok
      cases hcl : classifyL3Sec secId with
      | forbidden _ => rw [hcl] at hok; cases hok
      | typeSec => rw [hcl] at hok; simp at hok
      | importSec =>
        exact ⟨r0, congrArg (· :: r0) (classifyL3Sec_eq_importSec hcl)⟩
      | funcSec =>
        rw [hcl] at hok
        simp only [show ¬ (3 ≤ 1) by decide, ↓reduceIte] at hok
        cases h1 : decodeU32Leb r0 with
        | error _ => simp [h1, Except.mapError, bind, Except.bind] at hok
        | ok p1 =>
          rw [h1] at hok; simp only [Except.mapError, bind, Except.bind] at hok
          cases h2 : takeExact p1.1 p1.2 with
          | error _ => simp [h2] at hok
          | ok p2 =>
            rw [h2] at hok; dsimp only at hok
            cases h3 : decodeVec decodeU32Leb p2.1 with
            | error _ => simp [h3] at hok
            | ok p3 =>
              rw [h3] at hok; dsimp only at hok
              split at hok
              · cases hok
              · have hbad := decodeSectionsL3_no_import_after_two fuel' 3 { acc with funcs := p3.1 } p2.2 (by omega) hnone
                rw [hok] at hbad; cases hbad
      | exportSec =>
        rw [hcl] at hok
        simp only [show ¬ (7 ≤ 1) by decide, ↓reduceIte] at hok
        cases h1 : decodeU32Leb r0 with
        | error _ => simp [h1, Except.mapError, bind, Except.bind] at hok
        | ok p1 =>
          rw [h1] at hok; simp only [Except.mapError, bind, Except.bind] at hok
          cases h2 : takeExact p1.1 p1.2 with
          | error _ => simp [h2] at hok
          | ok p2 =>
            rw [h2] at hok; dsimp only at hok
            cases h3 : decodeVec decodeExport p2.1 with
            | error _ => simp [h3] at hok
            | ok p3 =>
              rw [h3] at hok; dsimp only at hok
              split at hok
              · cases hok
              · have hbad := decodeSectionsL3_no_import_after_two fuel' 7 { acc with exports := p3.1 } p2.2 (by omega) hnone
                rw [hok] at hbad; cases hbad
      | codeSec =>
        rw [hcl] at hok
        simp only [show ¬ (10 ≤ 1) by decide, ↓reduceIte] at hok
        cases h1 : decodeU32Leb r0 with
        | error _ => simp [h1, Except.mapError, bind, Except.bind] at hok
        | ok p1 =>
          rw [h1] at hok; simp only [Except.mapError, bind, Except.bind] at hok
          cases h2 : takeExact p1.1 p1.2 with
          | error _ => simp [h2] at hok
          | ok p2 =>
            rw [h2] at hok; dsimp only at hok
            cases h3 : decodeVecSimd decodeFuncBodySimd p2.1 with
            | error _ => simp [h3] at hok
            | ok p3 =>
              rw [h3] at hok; dsimp only at hok
              split at hok
              · cases hok
              · have hbad := decodeSectionsL3_no_import_after_two fuel' 10 { acc with codes := p3.1 } p2.2 (by omega) hnone
                rw [hok] at hbad; cases hbad

private theorem decodeSectionsL3_ok_implies_head_1_or_2 (fuel : Nat) (acc : L3ModuleAcc)
    (bs : List UInt8) (m : SharedRegionModule)
    (hnone : acc.sharedImport = none)
    (hok : decodeSectionsL3 fuel 0 acc bs = .ok m) :
    (∃ r0, bs = 2 :: r0) ∨
    (∃ r0 secLen r1 payload rRest,
      bs = 1 :: r0 ∧
      decodeU32Leb r0 = .ok (secLen, r1) ∧
      takeExact secLen r1 = .ok (payload, rRest) ∧
      ∃ r2, rRest = 2 :: r2) := by
  cases fuel with
  | zero =>
    cases bs with
    | nil => simp [decodeSectionsL3, hnone] at hok
    | cons _ _ => simp [decodeSectionsL3] at hok
  | succ fuel' =>
    cases bs with
    | nil => simp [decodeSectionsL3, hnone] at hok
    | cons secId r0 =>
      unfold decodeSectionsL3 at hok
      cases hcl : classifyL3Sec secId with
      | forbidden _ => rw [hcl] at hok; cases hok
      | importSec =>
        exact Or.inl ⟨r0, congrArg (· :: r0) (classifyL3Sec_eq_importSec hcl)⟩
      | typeSec =>
        rw [hcl] at hok
        simp only [show ¬ (1 ≤ 0) by decide, ↓reduceIte] at hok
        cases h1 : decodeU32Leb r0 with
        | error _ => simp [h1, Except.mapError, bind, Except.bind] at hok
        | ok p1 =>
          rcases p1 with ⟨secLen, r1⟩
          rw [h1] at hok; simp only [Except.mapError, bind, Except.bind] at hok
          cases h2 : takeExact secLen r1 with
          | error _ => simp [h2] at hok
          | ok p2 =>
            rcases p2 with ⟨payload, rRest⟩
            rw [h2] at hok; dsimp only at hok
            cases h3 : decodeVecSimd decodeFuncTypeSimd payload with
            | error _ => simp [h3] at hok
            | ok p3 =>
              rw [h3] at hok; dsimp only at hok
              split at hok
              · cases hok
              · have ⟨r2, hr2⟩ := decodeSectionsL3_ok_prev1_implies_head2 fuel'
                  { acc with types := p3.1 } rRest m hnone hok
                exact Or.inr ⟨r0, secLen, r1, payload, rRest,
                  congrArg (· :: r0) (classifyL3Sec_eq_typeSec hcl), h1, h2, r2, hr2⟩
      | funcSec =>
        rw [hcl] at hok
        simp only [show ¬ (3 ≤ 0) by decide, ↓reduceIte] at hok
        cases h1 : decodeU32Leb r0 with
        | error _ => simp [h1, Except.mapError, bind, Except.bind] at hok
        | ok p1 =>
          rw [h1] at hok; simp only [Except.mapError, bind, Except.bind] at hok
          cases h2 : takeExact p1.1 p1.2 with
          | error _ => simp [h2] at hok
          | ok p2 =>
            rw [h2] at hok; dsimp only at hok
            cases h3 : decodeVec decodeU32Leb p2.1 with
            | error _ => simp [h3] at hok
            | ok p3 =>
              rw [h3] at hok; dsimp only at hok
              split at hok
              · cases hok
              · have hbad := decodeSectionsL3_no_import_after_two fuel' 3 { acc with funcs := p3.1 } p2.2 (by omega) hnone
                rw [hok] at hbad; cases hbad
      | exportSec =>
        rw [hcl] at hok
        simp only [show ¬ (7 ≤ 0) by decide, ↓reduceIte] at hok
        cases h1 : decodeU32Leb r0 with
        | error _ => simp [h1, Except.mapError, bind, Except.bind] at hok
        | ok p1 =>
          rw [h1] at hok; simp only [Except.mapError, bind, Except.bind] at hok
          cases h2 : takeExact p1.1 p1.2 with
          | error _ => simp [h2] at hok
          | ok p2 =>
            rw [h2] at hok; dsimp only at hok
            cases h3 : decodeVec decodeExport p2.1 with
            | error _ => simp [h3] at hok
            | ok p3 =>
              rw [h3] at hok; dsimp only at hok
              split at hok
              · cases hok
              · have hbad := decodeSectionsL3_no_import_after_two fuel' 7 { acc with exports := p3.1 } p2.2 (by omega) hnone
                rw [hok] at hbad; cases hbad
      | codeSec =>
        rw [hcl] at hok
        simp only [show ¬ (10 ≤ 0) by decide, ↓reduceIte] at hok
        cases h1 : decodeU32Leb r0 with
        | error _ => simp [h1, Except.mapError, bind, Except.bind] at hok
        | ok p1 =>
          rw [h1] at hok; simp only [Except.mapError, bind, Except.bind] at hok
          cases h2 : takeExact p1.1 p1.2 with
          | error _ => simp [h2] at hok
          | ok p2 =>
            rw [h2] at hok; dsimp only at hok
            cases h3 : decodeVecSimd decodeFuncBodySimd p2.1 with
            | error _ => simp [h3] at hok
            | ok p3 =>
              rw [h3] at hok; dsimp only at hok
              split at hok
              · cases hok
              · have hbad := decodeSectionsL3_no_import_after_two fuel' 10 { acc with codes := p3.1 } p2.2 (by omega) hnone
                rw [hok] at hbad; cases hbad

/-- Master Private-Profile Preservation Theorem (`private_profile_rejects_shared_import`):
    1. ANY binary module accepted by `decodeSharedRegionModule` is STRICTLY REJECTED by
       BOTH private `Wasm.decodeModule` (`wasm_int`) AND private `WasmSimd.decodeSimdModule`
       (`wasm_simd128`)!
    2. Section-5 shared memory flags (`flags &&& 0x02 != 0`) remain strictly rejected by
       `Wasm.decodeMemLimits`! -/
theorem private_profile_rejects_shared_import :
    (∀ (bs : List UInt8) (m : SharedRegionModule),
      decodeSharedRegionModule bs = .ok m →
      (Wasm.decodeModule bs).isOk = false ∧
      (WasmSimd.decodeSimdModule bs).isOk = false) ∧
    (∀ (flags : UInt8) (rest : List UInt8), (flags &&& 0x02) != 0 →
      Wasm.decodeMemLimits (flags :: rest) = .error .sharedMemoryForbidden) := by
  refine ⟨?_, fun flags rest h => Wasm.decode_rejects_shared_memory flags rest h⟩
  intro bs m hok
  unfold decodeSharedRegionModule at hok
  by_cases hlen : bs.length < 8
  · simp [hlen] at hok
  · by_cases hmag : (bs.take 4 != WASM_MAGIC) = true
    · simp [hlen, hmag] at hok
    · by_cases hver : ((bs.drop 4).take 4 != WASM_VERSION) = true
      · simp [hlen, hmag, hver] at hok
      · simp only [hlen, hmag, hver, Bool.false_eq_true, ↓reduceIte] at hok
        have hhead := decodeSectionsL3_ok_implies_head_1_or_2 6 {} (bs.drop 8) m rfl hok
        constructor
        · unfold Wasm.decodeModule
          simp only [hlen, hmag, hver, Bool.false_eq_true, ↓reduceIte]
          rcases hhead with ⟨r0, hdrop⟩ | ⟨r0, secLen, r1, payload, rRest, hdrop, huleb, htake, r2, hrRest⟩
          · rw [hdrop]; rfl
          · rw [hdrop]
            unfold Wasm.decodeSections
            simp only [show ¬ ((1 : UInt8).toNat ≤ 0) by decide, ↓reduceIte, huleb, htake, bind, Except.bind]
            cases decodeVec decodeFuncType payload with
            | error _ => rfl
            | ok p3 =>
              dsimp only
              split
              · rfl
              · rw [hrRest]; rfl
        · unfold WasmSimd.decodeSimdModule
          simp only [hlen, hmag, hver, Bool.false_eq_true, ↓reduceIte]
          rcases hhead with ⟨r0, hdrop⟩ | ⟨r0, secLen, r1, payload, rRest, hdrop, huleb, htake, r2, hrRest⟩
          · rw [hdrop]; rfl
          · rw [hdrop]
            unfold WasmSimd.decodeSectionsSimd
            simp only [show ¬ ((1 : UInt8).toNat ≤ 0) by decide, ↓reduceIte, huleb, htake,
                       Except.mapError, bind, Except.bind]
            cases decodeVecSimd decodeFuncTypeSimd payload with
            | error _ => rfl
            | ok p3 =>
              dsimp only
              split
              · rfl
              · rw [hrRest]; rfl

/-- Reject non-equal `minPages ≠ maxPages` in shared memory import limits. -/
theorem decodeL3_rejects_unequal_limits (minP maxP : Nat) (rest : List UInt8)
    (hmin : minP < 2 ^ 32) (hmax : maxP < 2 ^ 32) (hne : minP ≠ maxP) :
    decodeSharedMemLimits (0x03 :: (encodeU32Leb minP ++ encodeU32Leb maxP ++ rest)) =
      .error (.unequalSharedMemLimits minP maxP) := by
  unfold decodeSharedMemLimits
  simp only [show (((0x03 : UInt8) &&& 0x04) != 0) = false by decide,
             show (((0x03 : UInt8) &&& 0x02) == 0) = false by decide,
             show (((0x03 : UInt8) &&& 0x01) == 0) = false by decide,
             show ((0x03 : UInt8) != 0x03) = false by decide,
             Bool.false_eq_true, ↓reduceIte, List.append_assoc]
  rw [decodeU32Leb_encodeU32Leb minP hmin]
  simp only [Except.mapError, bind, Except.bind]
  rw [decodeU32Leb_encodeU32Leb maxP hmax]
  simp [hne]

/-- Reject non-shared memory import (`flags &&& 0x02 == 0`, `flags &&& 0x04 == 0`). -/
theorem decodeL3_rejects_non_shared_import (flags : UInt8) (rest : List UInt8)
    (hn64 : (flags &&& 0x04) == 0) (hnsh : (flags &&& 0x02) == 0) :
    decodeSharedMemLimits (flags :: rest) = .error (.nonSharedMemoryImport flags) := by
  unfold decodeSharedMemLimits
  have h1 : ((flags &&& 0x04) != 0) = false := by
    simp [bne, hn64]
  simp [h1, hnsh]

/-- Reject extra or zero imports (`count ≠ 1`) in section 2. -/
theorem decodeL3_rejects_import_count_ne_one (cnt : Nat) (rest : List UInt8)
    (hlt : cnt < 2 ^ 32) (hne : cnt ≠ 1) :
    decodeImportSecL3 (encodeU32Leb cnt ++ rest) = .error (.invalidImportCount cnt) := by
  unfold decodeImportSecL3
  rw [decodeU32Leb_encodeU32Leb cnt hlt]
  simp [Except.mapError, bind, Except.bind, hne]

/-- Reject internal memory section (section 5), start section (section 8),
    active/passive data segments (sections 11/12), table section (section 4),
    and global section (section 6) in `decodeSharedRegionModule`. -/
theorem decodeL3_rejects_forbidden_sections (payload : List UInt8) :
    decodeSharedRegionModule (WASM_MAGIC ++ WASM_VERSION ++ (0x05 :: payload)) =
      .error .forbiddenInternalMemorySection ∧
    decodeSharedRegionModule (WASM_MAGIC ++ WASM_VERSION ++ (0x08 :: payload)) =
      .error (.simd (.base .forbiddenStartSection)) ∧
    decodeSharedRegionModule (WASM_MAGIC ++ WASM_VERSION ++ (0x0B :: payload)) =
      .error (.simd (.base .forbiddenDataSection)) ∧
    decodeSharedRegionModule (WASM_MAGIC ++ WASM_VERSION ++ (0x04 :: payload)) =
      .error (.simd (.base .forbiddenTableSection)) ∧
    decodeSharedRegionModule (WASM_MAGIC ++ WASM_VERSION ++ (0x06 :: payload)) =
      .error (.simd (.base .forbiddenGlobalSection)) := by
  have hpref : ∀ b : UInt8,
      decodeSharedRegionModule (WASM_MAGIC ++ WASM_VERSION ++ (b :: payload)) =
      decodeSectionsL3 6 0 {} (b :: payload) := by
    intro b
    unfold decodeSharedRegionModule
    have hlen : ¬ ((WASM_MAGIC ++ WASM_VERSION ++ (b :: payload)).length < 8) := by
      simp [WASM_MAGIC, WASM_VERSION]
    simp only [hlen, ↓reduceIte]
    simp [WASM_MAGIC, WASM_VERSION]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (rw [hpref]; rfl)

/-- Reject guest atomics (`0xFE`, including `memory.atomic.wait`/`notify`), `memory.grow` (`0x40`),
    `call_indirect` (`0x11`), scalar floats (`0x43`/`0x44`), relaxed SIMD (`0xFD` + `subOp ≥ 256`),
    and float SIMD directly via shared `WasmSimd.decodeSimpleInstrSimd`! -/
theorem decodeL3_rejects_forbidden_opcodes (rest : List UInt8) :
    decodeSimpleInstrSimd 0xFE rest = .error (.base .atomicsForbidden) ∧
    decodeSimpleInstrSimd 0x40 rest = .error (.base .memoryGrowForbidden) ∧
    decodeSimpleInstrSimd 0x11 rest = .error (.base .callIndirectForbidden) ∧
    decodeSimpleInstrSimd 0x43 rest = .error (.base (.floatForbidden 0x43)) ∧
    decodeSimpleInstrSimd 0x44 rest = .error (.base (.floatForbidden 0x44)) ∧
    (∀ subOp, 256 ≤ subOp → subOp < 2 ^ 32 →
      decodeSimpleInstrSimd 0xFD (encodeU32Leb subOp ++ rest) =
        .error (.relaxedSimdForbidden subOp)) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, fun subOp hge hlt =>
    decodeSimd_rejects_relaxed_simd subOp rest hge hlt⟩

/-- Reject `v128` in exported function signatures under `validateSharedRegionModule`. -/
theorem validateL3_rejects_v128_export (m : SharedRegionModule) (e : Export) (idx : Nat)
    (fty : FuncTypeSimd)
    (he : e.desc = .func idx) (hidx : idx < m.funcs.length)
    (hfty : funcTypeOfSimd? m.toExecModule idx = some fty)
    (hnot : fty.isHostAbiScalar = false) :
    validateExportSimd m.toExecModule e = .error (.exportUsesV128 e.name) :=
  validateSimd_rejects_v128_export m.toExecModule e idx fty he hidx hfty hnot

/-- Canonical round-trip helper for Level 3 shared-memory import section. -/
private theorem decodeImportSecL3_encode (imp : SharedMemImport)
    (hmod : imp.modName = L3_IMPORT_MOD_NAME)
    (hfield : imp.fieldName = L3_IMPORT_FIELD_NAME)
    (hmodLen : imp.modName.toUTF8.toList.length < 2 ^ 32)
    (hmodUtf8 : String.fromUTF8? (ByteArray.mk imp.modName.toUTF8.toList.toArray) = some imp.modName)
    (hfldLen : imp.fieldName.toUTF8.toList.length < 2 ^ 32)
    (hfldUtf8 : String.fromUTF8? (ByteArray.mk imp.fieldName.toUTF8.toList.toArray) = some imp.fieldName)
    (heq : imp.limits.minPages = imp.limits.maxPages)
    (hpos : 1 ≤ imp.limits.maxPages)
    (hmax : imp.limits.maxPages ≤ MAX_L3_PAGES) :
    decodeImportSecL3 (encodeVec encodeSharedMemImport [imp]) = .ok imp := by
  cases imp with
  | mk modName fieldName lim =>
    cases lim with
    | mk minP maxP =>
      dsimp only at hmod hfield hmodLen hmodUtf8 hfldLen hfldUtf8 heq hpos hmax
      subst heq
      unfold decodeImportSecL3 encodeVec encodeSharedMemImport encodeName encodeSharedMemLimits
      simp only [List.length_singleton, List.flatMap_cons, List.flatMap_nil, List.append_nil,
                 List.append_assoc]
      rw [decodeU32Leb_encodeU32Leb 1 (by omega)]
      simp only [Except.mapError, bind, Except.bind, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      unfold decodeSharedMemImport decodeName decodeSharedMemLimits
      have hminLt : minP < 2 ^ 32 := by unfold MAX_L3_PAGES at hmax; omega
      rw [decodeU32Leb_encodeU32Leb _ hmodLen]
      simp only [Except.mapError, bind, Except.bind]
      have htk1 : takeExact modName.toUTF8.toList.length
          (modName.toUTF8.toList ++
            (encodeU32Leb fieldName.toUTF8.toList.length ++ (fieldName.toUTF8.toList ++
              ([0x02] ++ ([0x03] ++ (encodeU32Leb minP ++ encodeU32Leb minP)))))) =
          .ok (modName.toUTF8.toList,
            encodeU32Leb fieldName.toUTF8.toList.length ++ (fieldName.toUTF8.toList ++
              ([0x02] ++ ([0x03] ++ (encodeU32Leb minP ++ encodeU32Leb minP))))) := by
        simp [takeExact]
      rw [htk1]
      simp only [hmodUtf8, pure, Except.pure]
      rw [decodeU32Leb_encodeU32Leb _ hfldLen]
      dsimp only
      have htk2 : takeExact fieldName.toUTF8.toList.length
          (fieldName.toUTF8.toList ++
            ([0x02] ++ ([0x03] ++ (encodeU32Leb minP ++ encodeU32Leb minP)))) =
          .ok (fieldName.toUTF8.toList,
            [0x02] ++ ([0x03] ++ (encodeU32Leb minP ++ encodeU32Leb minP))) := by
        simp [takeExact]
      rw [htk2]
      simp only [hfldUtf8, List.cons_append, List.nil_append]
      simp only [show (((0x03 : UInt8) &&& 0x04) != 0) = false by decide,
                 show (((0x03 : UInt8) &&& 0x02) == 0) = false by decide,
                 show (((0x03 : UInt8) &&& 0x01) == 0) = false by decide,
                 show ((0x03 : UInt8) != 0x03) = false by decide,
                 Bool.false_eq_true, ↓reduceIte]
      rw [decodeU32Leb_encodeU32Leb minP hminLt]
      dsimp only
      have hmin2 : decodeU32Leb (encodeU32Leb minP) = .ok (minP, []) := by
        simpa using decodeU32Leb_encodeU32Leb minP hminLt []
      rw [hmin2]
      have hnz : (minP == 0) = false := by simp; omega
      have hle : ¬ (minP > MAX_L3_PAGES) := by omega
      simp [hnz, hle, hmod, hfield]

/-- Canonical round-trip helper using `WasmSimd.decodeSimdModule_encodeSimdModule` for sections
    1, 3, 7, 10! -/
private theorem decodeSectionPayload_via_simd (m : SharedRegionModule)
    (htLen : m.types.length < 2 ^ 32)
    (htAll : ∀ ft ∈ m.types, ft.params.length < 2 ^ 32 ∧ ft.results.length < 2 ^ 32)
    (htSecLen : (encodeVec encodeFuncTypeSimd m.types).length < 2 ^ 32)
    (hfLen : m.funcs.length < 2 ^ 32)
    (hfAll : ∀ f ∈ m.funcs, f < 2 ^ 32)
    (hfSecLen : (encodeVec encodeU32Leb m.funcs).length < 2 ^ 32)
    (heLen : m.exports.length < 2 ^ 32)
    (heAll : ∀ e ∈ m.exports, e.name.toUTF8.toList.length < 2 ^ 32 ∧ e.desc.index < 2 ^ 32 ∧
      String.fromUTF8? (ByteArray.mk e.name.toUTF8.toList.toArray) = some e.name)
    (heSecLen : (encodeVec encodeExport m.exports).length < 2 ^ 32)
    (hcLen : m.codes.length < 2 ^ 32)
    (hcAll : ∀ fb ∈ m.codes, fb.Encodable)
    (hcSecLen : (encodeVec encodeFuncBodySimd m.codes).length < 2 ^ 32) :
    (decodeVecSimd decodeFuncTypeSimd (encodeVec encodeFuncTypeSimd m.types) = .ok (m.types, [])) ∧
    (decodeVec decodeU32Leb (encodeVec encodeU32Leb m.funcs) = .ok (m.funcs, [])) ∧
    (decodeVec decodeExport (encodeVec encodeExport m.exports) = .ok (m.exports, [])) ∧
    (decodeVecSimd decodeFuncBodySimd (encodeVec encodeFuncBodySimd m.codes) = .ok (m.codes, [])) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases hts : m.types with
    | nil =>
      unfold encodeVec decodeVecSimd
      simp only [List.length_nil, List.flatMap_nil, List.append_nil]
      have h0 : decodeU32Leb (encodeU32Leb 0) = .ok (0, []) := by
        simpa using decodeU32Leb_encodeU32Leb 0 (by omega) []
      rw [h0]; rfl
    | cons t ts =>
      let mT : WasmSimdModule := { types := t :: ts, funcs := [], memory := none, exports := [], codes := [] }
      have hEnc : mT.Encodable := by
        refine ⟨by simpa [mT, hts] using htLen,
                by intro ft hft; exact htAll ft (by simpa [mT, hts] using hft),
                by simpa [mT, hts] using htSecLen,
                by simp [mT], by intro _ h; simp [mT] at h, by simp [mT, encodeVec, encodeU32Leb, encodeU32LebGo],
                by intro _ h; simp [mT] at h,
                by simp [mT], by intro _ h; simp [mT] at h, by simp [mT, encodeVec, encodeU32Leb, encodeU32LebGo],
                by simp [mT], by intro _ h; simp [mT] at h, by simp [mT, encodeVec, encodeU32Leb, encodeU32LebGo]⟩
      have hrt := decodeSimdModule_encodeSimdModule mT hEnc
      unfold decodeSimdModule encodeSimdModule encodeTypeSecSimd encodeFuncSecSimd
        encodeMemSecSimd encodeExportSecSimd encodeCodeSecSimd encodeSection at hrt
      simp only [mT, List.isEmpty_cons, List.isEmpty_nil, Bool.false_eq_true, ↓reduceIte,
                 List.append_nil, WASM_MAGIC, WASM_VERSION, List.cons_append, List.nil_append] at hrt
      have hlen8 : ¬ ((0x00 :: 0x61 :: 0x73 :: 0x6D :: 0x01 :: 0x00 :: 0x00 :: 0x00 :: 1 ::
          (encodeU32Leb (encodeVec encodeFuncTypeSimd (t :: ts)).length ++
           encodeVec encodeFuncTypeSimd (t :: ts))).length < 8) := by simp
      simp only [hlen8, ↓reduceIte] at hrt
      change decodeSectionsSimd 6 0 { types := [], funcs := [], memory := none, exports := [], codes := [] }
        (1 :: (encodeU32Leb (encodeVec encodeFuncTypeSimd (t :: ts)).length ++
               encodeVec encodeFuncTypeSimd (t :: ts))) = .ok mT at hrt
      unfold decodeSectionsSimd at hrt
      simp only [show ¬ ((1 : UInt8).toNat ≤ 0) by decide, ↓reduceIte] at hrt
      have hsecLen : (encodeVec encodeFuncTypeSimd (t :: ts)).length < 2 ^ 32 := by simpa [hts] using htSecLen
      rw [decodeU32Leb_encodeU32Leb _ hsecLen] at hrt
      simp only [Except.mapError, bind, Except.bind] at hrt
      have htk : takeExact (encodeVec encodeFuncTypeSimd (t :: ts)).length
          (encodeVec encodeFuncTypeSimd (t :: ts)) = .ok (encodeVec encodeFuncTypeSimd (t :: ts), []) := by
        simp [takeExact]
      rw [htk] at hrt
      dsimp only at hrt
      cases hdec : decodeVecSimd decodeFuncTypeSimd (encodeVec encodeFuncTypeSimd (t :: ts)) with
      | error e => simp [hdec] at hrt
      | ok p =>
        rw [hdec] at hrt
        dsimp only at hrt
        cases hrem : p.2 with
        | cons _ _ => simp [hrem] at hrt
        | nil =>
          simp only [hrem, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                     decodeSectionsSimd, Except.ok.injEq] at hrt
          have hpeq : p.1 = t :: ts := congrArg WasmSimdModule.types hrt
          cases p; simp_all
  · cases hfs : m.funcs with
    | nil =>
      unfold encodeVec decodeVec
      simp only [List.length_nil, List.flatMap_nil, List.append_nil]
      have h0 : decodeU32Leb (encodeU32Leb 0) = .ok (0, []) := by
        simpa using decodeU32Leb_encodeU32Leb 0 (by omega) []
      rw [h0]; rfl
    | cons f fs =>
      let mF : WasmSimdModule := { types := [], funcs := f :: fs, memory := none, exports := [], codes := [] }
      have hEnc : mF.Encodable := by
        refine ⟨by simp [mF], by intro _ h; simp [mF] at h, by simp [mF, encodeVec, encodeU32Leb, encodeU32LebGo],
                by simpa [mF, hfs] using hfLen,
                by intro x hx; exact hfAll x (by simpa [mF, hfs] using hx),
                by simpa [mF, hfs] using hfSecLen,
                by intro _ h; simp [mF] at h,
                by simp [mF], by intro _ h; simp [mF] at h, by simp [mF, encodeVec, encodeU32Leb, encodeU32LebGo],
                by simp [mF], by intro _ h; simp [mF] at h, by simp [mF, encodeVec, encodeU32Leb, encodeU32LebGo]⟩
      have hrt := decodeSimdModule_encodeSimdModule mF hEnc
      unfold decodeSimdModule encodeSimdModule encodeTypeSecSimd encodeFuncSecSimd
        encodeMemSecSimd encodeExportSecSimd encodeCodeSecSimd encodeSection at hrt
      simp only [mF, List.isEmpty_cons, List.isEmpty_nil, Bool.false_eq_true, ↓reduceIte,
                 List.append_nil, List.nil_append, WASM_MAGIC, WASM_VERSION, List.cons_append] at hrt
      have hlen8 : ¬ ((0x00 :: 0x61 :: 0x73 :: 0x6D :: 0x01 :: 0x00 :: 0x00 :: 0x00 :: 3 ::
          (encodeU32Leb (encodeVec encodeU32Leb (f :: fs)).length ++
           encodeVec encodeU32Leb (f :: fs))).length < 8) := by simp
      simp only [hlen8, ↓reduceIte] at hrt
      change decodeSectionsSimd 6 0 { types := [], funcs := [], memory := none, exports := [], codes := [] }
        (3 :: (encodeU32Leb (encodeVec encodeU32Leb (f :: fs)).length ++
               encodeVec encodeU32Leb (f :: fs))) = .ok mF at hrt
      unfold decodeSectionsSimd at hrt
      simp only [show ¬ ((3 : UInt8).toNat ≤ 0) by decide, ↓reduceIte] at hrt
      have hsecLen : (encodeVec encodeU32Leb (f :: fs)).length < 2 ^ 32 := by simpa [hfs] using hfSecLen
      rw [decodeU32Leb_encodeU32Leb _ hsecLen] at hrt
      simp only [Except.mapError, bind, Except.bind] at hrt
      have htk : takeExact (encodeVec encodeU32Leb (f :: fs)).length
          (encodeVec encodeU32Leb (f :: fs)) = .ok (encodeVec encodeU32Leb (f :: fs), []) := by
        simp [takeExact]
      rw [htk] at hrt
      dsimp only at hrt
      cases hdec : decodeVec decodeU32Leb (encodeVec encodeU32Leb (f :: fs)) with
      | error e => simp [hdec] at hrt
      | ok p =>
        rw [hdec] at hrt
        dsimp only at hrt
        cases hrem : p.2 with
        | cons _ _ => simp [hrem] at hrt
        | nil =>
          simp only [hrem, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                     decodeSectionsSimd, Except.ok.injEq] at hrt
          have hpeq : p.1 = f :: fs := congrArg WasmSimdModule.funcs hrt
          cases p; simp_all
  · cases hes : m.exports with
    | nil =>
      unfold encodeVec decodeVec
      simp only [List.length_nil, List.flatMap_nil, List.append_nil]
      have h0 : decodeU32Leb (encodeU32Leb 0) = .ok (0, []) := by
        simpa using decodeU32Leb_encodeU32Leb 0 (by omega) []
      rw [h0]; rfl
    | cons e es =>
      let mE : WasmSimdModule := { types := [], funcs := [], memory := none, exports := e :: es, codes := [] }
      have hEnc : mE.Encodable := by
        refine ⟨by simp [mE], by intro _ h; simp [mE] at h, by simp [mE, encodeVec, encodeU32Leb, encodeU32LebGo],
                by simp [mE], by intro _ h; simp [mE] at h, by simp [mE, encodeVec, encodeU32Leb, encodeU32LebGo],
                by intro _ h; simp [mE] at h,
                by simpa [mE, hes] using heLen,
                by intro x hx; exact heAll x (by simpa [mE, hes] using hx),
                by simpa [mE, hes] using heSecLen,
                by simp [mE], by intro _ h; simp [mE] at h, by simp [mE, encodeVec, encodeU32Leb, encodeU32LebGo]⟩
      have hrt := decodeSimdModule_encodeSimdModule mE hEnc
      unfold decodeSimdModule encodeSimdModule encodeTypeSecSimd encodeFuncSecSimd
        encodeMemSecSimd encodeExportSecSimd encodeCodeSecSimd encodeSection at hrt
      simp only [mE, List.isEmpty_cons, List.isEmpty_nil, Bool.false_eq_true, ↓reduceIte,
                 List.append_nil, List.nil_append, WASM_MAGIC, WASM_VERSION, List.cons_append] at hrt
      have hlen8 : ¬ ((0x00 :: 0x61 :: 0x73 :: 0x6D :: 0x01 :: 0x00 :: 0x00 :: 0x00 :: 7 ::
          (encodeU32Leb (encodeVec encodeExport (e :: es)).length ++
           encodeVec encodeExport (e :: es))).length < 8) := by simp
      simp only [hlen8, ↓reduceIte] at hrt
      change decodeSectionsSimd 6 0 { types := [], funcs := [], memory := none, exports := [], codes := [] }
        (7 :: (encodeU32Leb (encodeVec encodeExport (e :: es)).length ++
               encodeVec encodeExport (e :: es))) = .ok mE at hrt
      unfold decodeSectionsSimd at hrt
      simp only [show ¬ ((7 : UInt8).toNat ≤ 0) by decide, ↓reduceIte] at hrt
      have hsecLen : (encodeVec encodeExport (e :: es)).length < 2 ^ 32 := by simpa [hes] using heSecLen
      rw [decodeU32Leb_encodeU32Leb _ hsecLen] at hrt
      simp only [Except.mapError, bind, Except.bind] at hrt
      have htk : takeExact (encodeVec encodeExport (e :: es)).length
          (encodeVec encodeExport (e :: es)) = .ok (encodeVec encodeExport (e :: es), []) := by
        simp [takeExact]
      rw [htk] at hrt
      dsimp only at hrt
      cases hdec : decodeVec decodeExport (encodeVec encodeExport (e :: es)) with
      | error er => simp [hdec] at hrt
      | ok p =>
        rw [hdec] at hrt
        dsimp only at hrt
        cases hrem : p.2 with
        | cons _ _ => simp [hrem] at hrt
        | nil =>
          simp only [hrem, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                     decodeSectionsSimd, Except.ok.injEq] at hrt
          have hpeq : p.1 = e :: es := congrArg WasmSimdModule.exports hrt
          cases p; simp_all
  · cases hcs : m.codes with
    | nil =>
      unfold encodeVec decodeVecSimd
      simp only [List.length_nil, List.flatMap_nil, List.append_nil]
      have h0 : decodeU32Leb (encodeU32Leb 0) = .ok (0, []) := by
        simpa using decodeU32Leb_encodeU32Leb 0 (by omega) []
      rw [h0]; rfl
    | cons c cs =>
      let mC : WasmSimdModule := { types := [], funcs := [], memory := none, exports := [], codes := c :: cs }
      have hEnc : mC.Encodable := by
        refine ⟨by simp [mC], by intro _ h; simp [mC] at h, by simp [mC, encodeVec, encodeU32Leb, encodeU32LebGo],
                by simp [mC], by intro _ h; simp [mC] at h, by simp [mC, encodeVec, encodeU32Leb, encodeU32LebGo],
                by intro _ h; simp [mC] at h,
                by simp [mC], by intro _ h; simp [mC] at h, by simp [mC, encodeVec, encodeU32Leb, encodeU32LebGo],
                by simpa [mC, hcs] using hcLen,
                by intro x hx; exact hcAll x (by simpa [mC, hcs] using hx),
                by simpa [mC, hcs] using hcSecLen⟩
      have hrt := decodeSimdModule_encodeSimdModule mC hEnc
      unfold decodeSimdModule encodeSimdModule encodeTypeSecSimd encodeFuncSecSimd
        encodeMemSecSimd encodeExportSecSimd encodeCodeSecSimd encodeSection at hrt
      simp only [mC, List.isEmpty_cons, List.isEmpty_nil, Bool.false_eq_true, ↓reduceIte,
                 List.append_nil, List.nil_append, WASM_MAGIC, WASM_VERSION, List.cons_append] at hrt
      have hlen8 : ¬ ((0x00 :: 0x61 :: 0x73 :: 0x6D :: 0x01 :: 0x00 :: 0x00 :: 0x00 :: 10 ::
          (encodeU32Leb (encodeVec encodeFuncBodySimd (c :: cs)).length ++
           encodeVec encodeFuncBodySimd (c :: cs))).length < 8) := by simp
      simp only [hlen8, ↓reduceIte] at hrt
      change decodeSectionsSimd 6 0 { types := [], funcs := [], memory := none, exports := [], codes := [] }
        (10 :: (encodeU32Leb (encodeVec encodeFuncBodySimd (c :: cs)).length ++
                encodeVec encodeFuncBodySimd (c :: cs))) = .ok mC at hrt
      unfold decodeSectionsSimd at hrt
      simp only [show ¬ ((10 : UInt8).toNat ≤ 0) by decide, ↓reduceIte] at hrt
      have hsecLen : (encodeVec encodeFuncBodySimd (c :: cs)).length < 2 ^ 32 := by simpa [hcs] using hcSecLen
      rw [decodeU32Leb_encodeU32Leb _ hsecLen] at hrt
      simp only [Except.mapError, bind, Except.bind] at hrt
      have htk : takeExact (encodeVec encodeFuncBodySimd (c :: cs)).length
          (encodeVec encodeFuncBodySimd (c :: cs)) = .ok (encodeVec encodeFuncBodySimd (c :: cs), []) := by
        simp [takeExact]
      rw [htk] at hrt
      dsimp only at hrt
      cases hdec : decodeVecSimd decodeFuncBodySimd (encodeVec encodeFuncBodySimd (c :: cs)) with
      | error er => simp [hdec] at hrt
      | ok p =>
        rw [hdec] at hrt
        dsimp only at hrt
        cases hrem : p.2 with
        | cons _ _ => simp [hrem] at hrt
        | nil =>
          simp only [hrem, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrt
          change Except.ok { types := [], funcs := [], memory := none, exports := [], codes := p.1 } =
            Except.ok mC at hrt
          have hpeq : p.1 = c :: cs := congrArg WasmSimdModule.codes (Except.ok.inj hrt)
          cases p; simp_all

/-- Canonical binary round-trip theorem for `shared_regions`:
    every encodable `SharedRegionModule` decodes back identically via `decodeSharedRegionModule`. -/
theorem decodeSharedRegionModule_encodeSharedRegionModule (m : SharedRegionModule)
    (h : m.Encodable) :
    decodeSharedRegionModule (encodeSharedRegionModule m) = .ok m := by
  rcases h with ⟨hmod, hfield, hmodLen, hmodUtf8, hfldLen, hfldUtf8, heq, hpos, hmax, himpSecLen,
                 htLen, htAll, htSecLen, hfLen, hfAll, hfSecLen,
                 heLen, heAll, heSecLen, hcLen, hcAll, hcSecLen⟩
  have ⟨hT, hF, hE, hC⟩ := decodeSectionPayload_via_simd m htLen htAll htSecLen
    hfLen hfAll hfSecLen heLen heAll heSecLen hcLen hcAll hcSecLen
  have hImp := decodeImportSecL3_encode m.sharedImport hmod hfield hmodLen hmodUtf8
    hfldLen hfldUtf8 heq hpos hmax
  unfold decodeSharedRegionModule encodeSharedRegionModule
  have hprefix : WASM_MAGIC ++ WASM_VERSION ++ encodeTypeSecL3 m ++ encodeImportSecL3 m ++
      encodeFuncSecL3 m ++ encodeExportSecL3 m ++ encodeCodeSecL3 m =
      0x00 :: 0x61 :: 0x73 :: 0x6D :: 0x01 :: 0x00 :: 0x00 :: 0x00 ::
      (encodeTypeSecL3 m ++ (encodeImportSecL3 m ++ (encodeFuncSecL3 m ++
        (encodeExportSecL3 m ++ encodeCodeSecL3 m)))) := by
    simp [WASM_MAGIC, WASM_VERSION, List.append_assoc]
  rw [hprefix]
  have hlen8 : ¬ ((0x00 :: 0x61 :: 0x73 :: 0x6D :: 0x01 :: 0x00 :: 0x00 :: 0x00 ::
      (encodeTypeSecL3 m ++ (encodeImportSecL3 m ++ (encodeFuncSecL3 m ++
        (encodeExportSecL3 m ++ encodeCodeSecL3 m))))).length < 8) := by simp
  simp only [hlen8, ↓reduceIte]
  change decodeSectionsL3 6 0 {}
    (encodeTypeSecL3 m ++ (encodeImportSecL3 m ++ (encodeFuncSecL3 m ++
      (encodeExportSecL3 m ++ encodeCodeSecL3 m)))) = .ok m
  have stepCode : ∀ (fuel prev : Nat) (acc : L3ModuleAcc),
      1 ≤ fuel → prev < 10 →
      acc = { types := m.types, sharedImport := some m.sharedImport,
              funcs := m.funcs, exports := m.exports, codes := [] } →
      decodeSectionsL3 fuel prev acc (encodeCodeSecL3 m) = .ok m := by
    intro fuel prev acc hfuel hprev hacc
    cases hcs : m.codes with
    | nil =>
      have h0 : encodeCodeSecL3 m = [] := by simp [encodeCodeSecL3, hcs]
      rw [h0, decodeSectionsL3, hacc]
      cases m; simp_all
    | cons c cs =>
      have h0 : encodeCodeSecL3 m = encodeSection 10 (encodeVec encodeFuncBodySimd m.codes) := by
        simp [encodeCodeSecL3, hcs]
      rw [h0]
      cases fuel with
      | zero => omega
      | succ fuel' =>
        unfold encodeSection
        simp only [List.cons_append, List.nil_append]
        conv => lhs; unfold decodeSectionsL3
        have hcl : classifyL3Sec 10 = .codeSec := rfl
        have hnotle : ¬ (10 ≤ prev) := by omega
        simp only [hcl, hnotle, ↓reduceIte]
        rw [decodeU32Leb_encodeU32Leb _ hcSecLen]
        simp only [Except.mapError, bind, Except.bind]
        have htk : takeExact (encodeVec encodeFuncBodySimd m.codes).length
            (encodeVec encodeFuncBodySimd m.codes) = .ok (encodeVec encodeFuncBodySimd m.codes, []) := by
          simp [takeExact]
        rw [htk]
        simp only [hC, List.isEmpty_nil,
                   Bool.not_true, Bool.false_eq_true, ↓reduceIte, decodeSectionsL3, hacc]
  have stepExport : ∀ (fuel prev : Nat) (acc : L3ModuleAcc),
      2 ≤ fuel → prev < 7 →
      acc = { types := m.types, sharedImport := some m.sharedImport,
              funcs := m.funcs, exports := [], codes := [] } →
      decodeSectionsL3 fuel prev acc (encodeExportSecL3 m ++ encodeCodeSecL3 m) = .ok m := by
    intro fuel prev acc hfuel hprev hacc
    cases hes : m.exports with
    | nil =>
      have h0 : encodeExportSecL3 m = [] := by simp [encodeExportSecL3, hes]
      rw [h0, List.nil_append]
      apply stepCode fuel prev acc (by omega) (by omega)
      rw [hacc]; simp [hes]
    | cons e es =>
      have h0 : encodeExportSecL3 m = encodeSection 7 (encodeVec encodeExport m.exports) := by
        simp [encodeExportSecL3, hes]
      rw [h0]
      cases fuel with
      | zero => omega
      | succ fuel' =>
        unfold encodeSection
        simp only [List.cons_append, List.nil_append, List.append_assoc]
        conv => lhs; unfold decodeSectionsL3
        have hcl : classifyL3Sec 7 = .exportSec := rfl
        have hnotle : ¬ (7 ≤ prev) := by omega
        simp only [hcl, hnotle, ↓reduceIte]
        rw [decodeU32Leb_encodeU32Leb _ heSecLen]
        simp only [Except.mapError, bind, Except.bind]
        have htk : takeExact (encodeVec encodeExport m.exports).length
            (encodeVec encodeExport m.exports ++ encodeCodeSecL3 m) =
            .ok (encodeVec encodeExport m.exports, encodeCodeSecL3 m) := by simp [takeExact]
        rw [htk]
        simp only [hE, List.isEmpty_nil,
                   Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        apply stepCode fuel' 7 { acc with exports := m.exports } (by omega) (by omega)
        rw [hacc]
  have stepFunc : ∀ (fuel prev : Nat) (acc : L3ModuleAcc),
      3 ≤ fuel → prev < 3 →
      acc = { types := m.types, sharedImport := some m.sharedImport,
              funcs := [], exports := [], codes := [] } →
      decodeSectionsL3 fuel prev acc (encodeFuncSecL3 m ++ (encodeExportSecL3 m ++ encodeCodeSecL3 m)) = .ok m := by
    intro fuel prev acc hfuel hprev hacc
    cases hfs : m.funcs with
    | nil =>
      have h0 : encodeFuncSecL3 m = [] := by simp [encodeFuncSecL3, hfs]
      rw [h0, List.nil_append]
      apply stepExport fuel prev acc (by omega) (by omega)
      rw [hacc]; simp [hfs]
    | cons f fs =>
      have h0 : encodeFuncSecL3 m = encodeSection 3 (encodeVec encodeU32Leb m.funcs) := by
        simp [encodeFuncSecL3, hfs]
      rw [h0]
      cases fuel with
      | zero => omega
      | succ fuel' =>
        unfold encodeSection
        simp only [List.cons_append, List.nil_append, List.append_assoc]
        conv => lhs; unfold decodeSectionsL3
        have hcl : classifyL3Sec 3 = .funcSec := rfl
        have hnotle : ¬ (3 ≤ prev) := by omega
        simp only [hcl, hnotle, ↓reduceIte]
        rw [decodeU32Leb_encodeU32Leb _ hfSecLen]
        simp only [Except.mapError, bind, Except.bind]
        have htk : takeExact (encodeVec encodeU32Leb m.funcs).length
            (encodeVec encodeU32Leb m.funcs ++ (encodeExportSecL3 m ++ encodeCodeSecL3 m)) =
            .ok (encodeVec encodeU32Leb m.funcs, encodeExportSecL3 m ++ encodeCodeSecL3 m) := by
          simp [takeExact]
        rw [htk]
        simp only [hF, List.isEmpty_nil,
                   Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        apply stepExport fuel' 3 { acc with funcs := m.funcs } (by omega) (by omega)
        rw [hacc]
  have stepImport : ∀ (fuel prev : Nat) (acc : L3ModuleAcc),
      4 ≤ fuel → prev < 2 →
      acc = { types := m.types, sharedImport := none, funcs := [], exports := [], codes := [] } →
      decodeSectionsL3 fuel prev acc
        (encodeImportSecL3 m ++ (encodeFuncSecL3 m ++ (encodeExportSecL3 m ++ encodeCodeSecL3 m))) = .ok m := by
    intro fuel prev acc hfuel hprev hacc
    cases fuel with
    | zero => omega
    | succ fuel' =>
      unfold encodeImportSecL3 encodeSection
      simp only [List.cons_append, List.nil_append, List.append_assoc]
      conv => lhs; unfold decodeSectionsL3
      have hcl : classifyL3Sec 2 = .importSec := rfl
      have hnotle : ¬ (2 ≤ prev) := by omega
      simp only [hcl, hnotle, ↓reduceIte]
      rw [decodeU32Leb_encodeU32Leb _ himpSecLen]
      simp only [Except.mapError, bind, Except.bind]
      have htk : takeExact (encodeVec encodeSharedMemImport [m.sharedImport]).length
          (encodeVec encodeSharedMemImport [m.sharedImport] ++
            (encodeFuncSecL3 m ++ (encodeExportSecL3 m ++ encodeCodeSecL3 m))) =
          .ok (encodeVec encodeSharedMemImport [m.sharedImport],
               encodeFuncSecL3 m ++ (encodeExportSecL3 m ++ encodeCodeSecL3 m)) := by
        simp [takeExact]
      rw [htk]
      simp only [hImp]
      apply stepFunc fuel' 2 { acc with sharedImport := some m.sharedImport } (by omega) (by omega)
      rw [hacc]
  cases hts : m.types with
  | nil =>
    have h0 : encodeTypeSecL3 m = [] := by simp [encodeTypeSecL3, hts]
    rw [h0, List.nil_append]
    apply stepImport 6 0 {} (by omega) (by omega)
    simp [hts]
  | cons t ts =>
    have h0 : encodeTypeSecL3 m = encodeSection 1 (encodeVec encodeFuncTypeSimd m.types) := by
      simp [encodeTypeSecL3, hts]
    rw [h0]
    unfold encodeSection
    simp only [List.cons_append, List.nil_append, List.append_assoc]
    conv => lhs; unfold decodeSectionsL3
    have hcl : classifyL3Sec 1 = .typeSec := rfl
    have hnotle : ¬ (1 ≤ 0) := by decide
    simp only [hcl, hnotle, ↓reduceIte]
    rw [decodeU32Leb_encodeU32Leb _ htSecLen]
    simp only [Except.mapError, bind, Except.bind]
    have htk : takeExact (encodeVec encodeFuncTypeSimd m.types).length
        (encodeVec encodeFuncTypeSimd m.types ++
          (encodeImportSecL3 m ++ (encodeFuncSecL3 m ++ (encodeExportSecL3 m ++ encodeCodeSecL3 m)))) =
        .ok (encodeVec encodeFuncTypeSimd m.types,
             encodeImportSecL3 m ++ (encodeFuncSecL3 m ++ (encodeExportSecL3 m ++ encodeCodeSecL3 m))) := by
      simp [takeExact]
    rw [htk]
    simp only [hT, List.isEmpty_nil,
               Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    apply stepImport 5 1 { types := m.types } (by omega) (by omega)
    rfl

/-! ## 3. Physical Half-Open Byte-Interval Layout, Disjointness & Separation Logic Bridge -/

/-- Physical half-open byte interval `[base, base + len)` in exact `Nat` (NO 32-bit wraparound!). -/
structure ByteRegion where
  base : Nat
  len  : Nat
  deriving DecidableEq, BEq, Repr

def ByteRegion.endAddr (r : ByteRegion) : Nat := r.base + r.len

/-- Byte address membership in `[r.base, r.base + r.len)`. -/
def ByteRegion.contains (r : ByteRegion) (addr : Nat) : Prop :=
  r.base ≤ addr ∧ addr < r.base + r.len

def ByteRegion.containsBool (r : ByteRegion) (addr : Nat) : Bool :=
  decide (r.base ≤ addr ∧ addr < r.base + r.len)

theorem ByteRegion.containsBool_iff (r : ByteRegion) (addr : Nat) :
    r.containsBool addr = true ↔ r.contains addr := by
  unfold ByteRegion.containsBool ByteRegion.contains
  exact decide_eq_true_iff

/-- Exact `Nat` half-open range containment: `[ea, ea + w) ⊆ [r.base, r.base + r.len)`. -/
def ByteRegion.containsRange (r : ByteRegion) (ea w : Nat) : Prop :=
  r.base ≤ ea ∧ ea + w ≤ r.base + r.len

def ByteRegion.containsRangeBool (r : ByteRegion) (ea w : Nat) : Bool :=
  decide (r.base ≤ ea ∧ ea + w ≤ r.base + r.len)

theorem ByteRegion.containsRangeBool_iff (r : ByteRegion) (ea w : Nat) :
    r.containsRangeBool ea w = true ↔ r.containsRange ea w := by
  unfold ByteRegion.containsRangeBool ByteRegion.containsRange
  exact decide_eq_true_iff

theorem ByteRegion.contains_of_containsRange {r : ByteRegion} {ea w addr : Nat}
    (hr : r.containsRange ea w) (ha : ea ≤ addr ∧ addr < ea + w) :
    r.contains addr := by
  exact ⟨Nat.le_trans hr.1 ha.1, Nat.lt_of_lt_of_le ha.2 hr.2⟩

theorem ByteRegion.containsRange_iff_forall_pos {r : ByteRegion} {ea w : Nat} (hw : 0 < w) :
    r.containsRange ea w ↔ ∀ addr, ea ≤ addr ∧ addr < ea + w → r.contains addr := by
  constructor
  · intro hr addr ha
    exact r.contains_of_containsRange hr ha
  · intro hall
    have hlo := hall ea ⟨Nat.le_refl ea, by omega⟩
    have hhi := hall (ea + w - 1) ⟨by omega, by omega⟩
    unfold ByteRegion.contains at hlo hhi
    exact ⟨hlo.1, by omega⟩

/-- Exact `Nat` bounds check: `[r.base, r.base + r.len) ⊆ [0, memBytes)` (no 32-bit overflow!). -/
def ByteRegion.inBounds (r : ByteRegion) (memBytes : Nat) : Prop :=
  r.base + r.len ≤ memBytes

/-- Byte-level disjointness of two half-open physical intervals: no byte belongs to both. -/
def ByteRegion.disjoint (r1 r2 : ByteRegion) : Prop :=
  ∀ addr : Nat, ¬ (r1.contains addr ∧ r2.contains addr)

def ByteRegion.disjointBool (r1 r2 : ByteRegion) : Bool :=
  decide (r1.len = 0 ∨ r2.len = 0 ∨ r1.base + r1.len ≤ r2.base ∨ r2.base + r2.len ≤ r1.base)

theorem ByteRegion.disjointBool_iff (r1 r2 : ByteRegion) :
    r1.disjointBool r2 = true ↔ r1.disjoint r2 := by
  unfold ByteRegion.disjointBool ByteRegion.disjoint ByteRegion.contains
  rw [decide_eq_true_iff]
  constructor
  · intro h addr ⟨h1, h2⟩
    omega
  · intro hall
    by_cases h1 : r1.len = 0
    · exact Or.inl h1
    · by_cases h2 : r2.len = 0
      · exact Or.inr (Or.inl h2)
      · by_cases h3 : r1.base + r1.len ≤ r2.base
        · exact Or.inr (Or.inr (Or.inl h3))
        · by_cases h4 : r2.base + r2.len ≤ r1.base
          · exact Or.inr (Or.inr (Or.inr h4))
          · exfalso
            exact hall (max r1.base r2.base) ⟨⟨Nat.le_max_left _ _, by omega⟩,
                                              ⟨Nat.le_max_right _ _, by omega⟩⟩

theorem ByteRegion.disjoint_symm {r1 r2 : ByteRegion} (h : r1.disjoint r2) : r2.disjoint r1 :=
  fun addr ⟨h2, h1⟩ => h addr ⟨h1, h2⟩

/-- Level 3 physical memory layout for `W` workers sharing one fixed-size `pages * 65536`-byte
    linear memory:
    - one frozen read-only `inputRegion`
    - per-worker exclusive `outputRegion i` and `scratchRegion i` for every `i : Fin W`. -/
structure L3RegionLayout (W : Nat) where
  pages         : Nat
  inputRegion   : ByteRegion
  outputRegion  : Fin W → ByteRegion
  scratchRegion : Fin W → ByteRegion

def L3RegionLayout.memBytes {W : Nat} (L : L3RegionLayout W) : Nat :=
  L.pages * WASM_PAGE_SIZE

/-- Checked Level 3 physical layout validity:
    1. Fixed page count `1 ≤ pages ≤ MAX_L3_PAGES`.
    2. Every region fits within `[0, memBytes)` in exact `Nat` (zero 32-bit wraparound).
    3. `inputRegion` is disjoint from every `outputRegion i` and every `scratchRegion i`.
    4. For every `i`, `outputRegion i` is disjoint from `scratchRegion i`.
    5. For every `i ≠ j`, `(outputRegion i ∪ scratchRegion i)` is pairwise disjoint from
       `(outputRegion j ∪ scratchRegion j)` (including packed boundary bytes). -/
structure L3LayoutValid {W : Nat} (L : L3RegionLayout W) : Prop where
  pagesPos         : 1 ≤ L.pages
  pagesBound       : L.pages ≤ MAX_L3_PAGES
  inputInBounds    : L.inputRegion.inBounds L.memBytes
  outputInBounds   : ∀ i : Fin W, (L.outputRegion i).inBounds L.memBytes
  scratchInBounds  : ∀ i : Fin W, (L.scratchRegion i).inBounds L.memBytes
  inputDisjOutput  : ∀ i : Fin W, L.inputRegion.disjoint (L.outputRegion i)
  inputDisjScratch : ∀ i : Fin W, L.inputRegion.disjoint (L.scratchRegion i)
  outDisjScratch   : ∀ i : Fin W, (L.outputRegion i).disjoint (L.scratchRegion i)
  peerOutDisjOut   : ∀ i j : Fin W, i ≠ j → (L.outputRegion i).disjoint (L.outputRegion j)
  peerOutDisjScr   : ∀ i j : Fin W, i ≠ j → (L.outputRegion i).disjoint (L.scratchRegion j)
  peerScrDisjScr   : ∀ i j : Fin W, i ≠ j → (L.scratchRegion i).disjoint (L.scratchRegion j)

/-- Computable boolean decision procedure for `L3LayoutValid`. -/
def checkL3LayoutValid {W : Nat} (L : L3RegionLayout W) : Bool :=
  let allFins := List.finRange W
  decide (1 ≤ L.pages) &&
  decide (L.pages ≤ MAX_L3_PAGES) &&
  decide (L.inputRegion.base + L.inputRegion.len ≤ L.memBytes) &&
  allFins.all (fun i =>
    decide ((L.outputRegion i).base + (L.outputRegion i).len ≤ L.memBytes) &&
    decide ((L.scratchRegion i).base + (L.scratchRegion i).len ≤ L.memBytes) &&
    L.inputRegion.disjointBool (L.outputRegion i) &&
    L.inputRegion.disjointBool (L.scratchRegion i) &&
    (L.outputRegion i).disjointBool (L.scratchRegion i) &&
    allFins.all (fun j =>
      if i == j then true
      else
        (L.outputRegion i).disjointBool (L.outputRegion j) &&
        (L.outputRegion i).disjointBool (L.scratchRegion j) &&
        (L.scratchRegion i).disjointBool (L.scratchRegion j)))

/-- Exact soundness and completeness of `checkL3LayoutValid` against `L3LayoutValid`. -/
theorem checkL3LayoutValid_iff {W : Nat} (L : L3RegionLayout W) :
    checkL3LayoutValid L = true ↔ L3LayoutValid L := by
  unfold checkL3LayoutValid
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange,
             true_implies, ByteRegion.disjointBool_iff]
  constructor
  · rintro ⟨⟨⟨hpos, hmax⟩, hinB⟩, hall⟩
    refine
      { pagesPos := hpos
        pagesBound := hmax
        inputInBounds := hinB
        outputInBounds := fun i => (hall i).1.1.1.1.1
        scratchInBounds := fun i => (hall i).1.1.1.1.2
        inputDisjOutput := fun i => (hall i).1.1.1.2
        inputDisjScratch := fun i => (hall i).1.1.2
        outDisjScratch := fun i => (hall i).1.2
        peerOutDisjOut := fun i j hne => by
          have hj := (hall i).2 j
          have hbeq : (i == j) = false := beq_false_of_ne hne
          simp [hbeq, ByteRegion.disjointBool_iff] at hj
          exact hj.1.1
        peerOutDisjScr := fun i j hne => by
          have hj := (hall i).2 j
          have hbeq : (i == j) = false := beq_false_of_ne hne
          simp [hbeq, ByteRegion.disjointBool_iff] at hj
          exact hj.1.2
        peerScrDisjScr := fun i j hne => by
          have hj := (hall i).2 j
          have hbeq : (i == j) = false := beq_false_of_ne hne
          simp [hbeq, ByteRegion.disjointBool_iff] at hj
          exact hj.2 }
  · intro hv
    refine ⟨⟨⟨hv.pagesPos, hv.pagesBound⟩, hv.inputInBounds⟩, fun i => ?_⟩
    refine ⟨⟨⟨⟨⟨hv.outputInBounds i, hv.scratchInBounds i⟩,
               hv.inputDisjOutput i⟩,
             hv.inputDisjScratch i⟩,
           hv.outDisjScratch i⟩, fun j => ?_⟩
    by_cases hij : i = j
    · subst hij; simp
    · have hbeq : (i == j) = false := beq_false_of_ne hij
      simp [hbeq, ByteRegion.disjointBool_iff, hv.peerOutDisjOut i j hij,
            hv.peerOutDisjScr i j hij, hv.peerScrDisjScr i j hij]

/-! ### 3.1 Connection to `WrelaCore.Core.RelationsAndOwnership` (`disjointMap`, `unionMap`, `SepStar`) -/

/-- Project the slice of `WasmMem` belonging to a physical `ByteRegion` into a
    `WrelaCore.Core.RelationsAndOwnership.Heap` (byte value zero-extended to `U64`). -/
def regionToHeap (mem : WasmMem) (r : ByteRegion) : Heap :=
  fun addr =>
    if r.containsBool addr then
      some (BitVec.zeroExtend 64 (mem.bytes.getD addr 0).toBitVec)
    else
      none

/-- Exclusive writable sub-heap owned by worker `i` (`outputRegion i ⊎ scratchRegion i`). -/
def workerWriteHeap {W : Nat} (mem : WasmMem) (L : L3RegionLayout W) (i : Fin W) : Heap :=
  unionMap (regionToHeap mem (L.outputRegion i)) (regionToHeap mem (L.scratchRegion i))

/-- Physical `ByteRegion.disjoint` directly implies `RelationsAndOwnership.disjointMap`. -/
theorem regionToHeap_disjoint (mem : WasmMem) {r1 r2 : ByteRegion} (hd : r1.disjoint r2) :
    disjointMap (regionToHeap mem r1) (regionToHeap mem r2) := by
  intro addr
  unfold regionToHeap
  by_cases h1 : r1.containsBool addr = true
  · have hc1 : r1.contains addr := (r1.containsBool_iff addr).mp h1
    have hnc2 : ¬ r2.contains addr := fun hc2 => hd addr ⟨hc1, hc2⟩
    have h2 : r2.containsBool addr = false := by
      cases hb : r2.containsBool addr with
      | false => rfl
      | true => exact absurd ((r2.containsBool_iff addr).mp hb) hnc2
    exact Or.inr (by simp [h2])
  · have h1f : r1.containsBool addr = false := by
      cases hb : r1.containsBool addr with
      | false => rfl
      | true => exact absurd hb h1
    exact Or.inl (by simp [h1f])

/-- Every valid Level 3 layout induces pairwise-disjoint `RelationsAndOwnership` heaps and
    separating-conjunction (`SepStar`) ownership decompositions across input, output,
    scratch, and peer workers. -/
theorem l3Layout_sepStar_ownership {W : Nat} (mem : WasmMem) (L : L3RegionLayout W)
    (hv : L3LayoutValid L) :
    (∀ i : Fin W,
      disjointMap (regionToHeap mem (L.outputRegion i)) (regionToHeap mem (L.scratchRegion i)) ∧
      disjointMap (regionToHeap mem L.inputRegion) (workerWriteHeap mem L i) ∧
      SepStar (fun h => h = regionToHeap mem (L.outputRegion i))
              (fun h => h = regionToHeap mem (L.scratchRegion i))
              (workerWriteHeap mem L i) ∧
      SepStar (fun h => h = regionToHeap mem L.inputRegion)
              (fun h => h = workerWriteHeap mem L i)
              (unionMap (regionToHeap mem L.inputRegion) (workerWriteHeap mem L i))) ∧
    (∀ i j : Fin W, i ≠ j →
      disjointMap (workerWriteHeap mem L i) (workerWriteHeap mem L j) ∧
      SepStar (fun h => h = workerWriteHeap mem L i)
              (fun h => h = workerWriteHeap mem L j)
              (unionMap (workerWriteHeap mem L i) (workerWriteHeap mem L j))) := by
  constructor
  · intro i
    have hOS : disjointMap (regionToHeap mem (L.outputRegion i))
                           (regionToHeap mem (L.scratchRegion i)) :=
      regionToHeap_disjoint mem (hv.outDisjScratch i)
    have hIW : disjointMap (regionToHeap mem L.inputRegion) (workerWriteHeap mem L i) :=
      disjointMap_union_right.mpr
        ⟨regionToHeap_disjoint mem (hv.inputDisjOutput i),
         regionToHeap_disjoint mem (hv.inputDisjScratch i)⟩
    refine ⟨hOS, hIW,
      ⟨regionToHeap mem (L.outputRegion i), regionToHeap mem (L.scratchRegion i), hOS, rfl, rfl, rfl⟩,
      ⟨regionToHeap mem L.inputRegion, workerWriteHeap mem L i, hIW, rfl, rfl, rfl⟩⟩
  · intro i j hij
    have hOO := regionToHeap_disjoint mem (hv.peerOutDisjOut i j hij)
    have hOS := regionToHeap_disjoint mem (hv.peerOutDisjScr i j hij)
    have hSO := regionToHeap_disjoint mem (ByteRegion.disjoint_symm (hv.peerOutDisjScr j i hij.symm))
    have hSS := regionToHeap_disjoint mem (hv.peerScrDisjScr i j hij)
    have hWW : disjointMap (workerWriteHeap mem L i) (workerWriteHeap mem L j) := by
      unfold workerWriteHeap
      exact disjointMap_union_left.mpr
        ⟨disjointMap_union_right.mpr ⟨hOO, hOS⟩,
         disjointMap_union_right.mpr ⟨hSO, hSS⟩⟩
    exact ⟨hWW, ⟨workerWriteHeap mem L i, workerWriteHeap mem L j, hWW, rfl, rfl, rfl⟩⟩

/-! ## 4. Byte-Level Access Safety (`WorkerAccessSafe`) from `WasmSimdObsEvent` -/

/-- Extract the byte interval `(ea, width)` read by a `WasmSimdObsEvent`, if any. -/
def obsEventReadRange : WasmSimdObsEvent → Option (Nat × Nat)
  | .memLoad ea w => some (ea, w)
  | .memLoad16 ea => some (ea, 16)
  | _             => none

/-- Extract the byte interval `(ea, width)` written by a `WasmSimdObsEvent`, if any. -/
def obsEventWriteRange : WasmSimdObsEvent → Option (Nat × Nat)
  | .memStore ea w => some (ea, w)
  | .memStore16 ea => some (ea, 16)
  | _              => none

/-- Worker `i`'s permitted read byte domain: `inputRegion ∪ outputRegion i ∪ scratchRegion i`.
    Strictly excludes all peer regions `outputRegion j` / `scratchRegion j` (`j ≠ i`). -/
def WorkerReadDomain {W : Nat} (L : L3RegionLayout W) (i : Fin W) (addr : Nat) : Prop :=
  L.inputRegion.contains addr ∨ (L.outputRegion i).contains addr ∨ (L.scratchRegion i).contains addr

/-- Worker `i`'s permitted write byte domain: strictly `outputRegion i ∪ scratchRegion i`.
    Strictly excludes `inputRegion` and all peer regions `outputRegion j` / `scratchRegion j`. -/
def WorkerWriteDomain {W : Nat} (L : L3RegionLayout W) (i : Fin W) (addr : Nat) : Prop :=
  (L.outputRegion i).contains addr ∨ (L.scratchRegion i).contains addr

/-- Every contiguous read `[ea, ea + w)` of worker `i` must stay entirely within
    `inputRegion`, `outputRegion i`, or `scratchRegion i`. -/
def WorkerReadAllowed {W : Nat} (L : L3RegionLayout W) (i : Fin W) (ea w : Nat) : Prop :=
  L.inputRegion.containsRange ea w ∨
  (L.outputRegion i).containsRange ea w ∨
  (L.scratchRegion i).containsRange ea w

/-- Every contiguous write `[ea, ea + w)` of worker `i` must stay strictly within
    `outputRegion i` or `scratchRegion i` (zero writes to `inputRegion` or peers). -/
def WorkerWriteAllowed {W : Nat} (L : L3RegionLayout W) (i : Fin W) (ea w : Nat) : Prop :=
  (L.outputRegion i).containsRange ea w ∨
  (L.scratchRegion i).containsRange ea w

/-- Single observation event byte-level access safety for worker `i`. -/
def ObsEventAccessSafe {W : Nat} (L : L3RegionLayout W) (i : Fin W) (ev : WasmSimdObsEvent) : Prop :=
  (∀ ea w, obsEventReadRange ev = some (ea, w) → WorkerReadAllowed L i ea w) ∧
  (∀ ea w, obsEventWriteRange ev = some (ea, w) → WorkerWriteAllowed L i ea w)

/-- Full observation-trace byte-level access safety for worker `i`. -/
def WorkerAccessSafe {W : Nat} (L : L3RegionLayout W) (i : Fin W) (obs : List WasmSimdObsEvent) : Prop :=
  ∀ ev ∈ obs, ObsEventAccessSafe L i ev

/-- Computable checker for `ObsEventAccessSafe` and `WorkerAccessSafe`. -/
def checkObsEventAccessSafe {W : Nat} (L : L3RegionLayout W) (i : Fin W)
    (ev : WasmSimdObsEvent) : Bool :=
  match ev with
  | .memLoad ea w =>
    L.inputRegion.containsRangeBool ea w ||
    (L.outputRegion i).containsRangeBool ea w ||
    (L.scratchRegion i).containsRangeBool ea w
  | .memLoad16 ea =>
    L.inputRegion.containsRangeBool ea 16 ||
    (L.outputRegion i).containsRangeBool ea 16 ||
    (L.scratchRegion i).containsRangeBool ea 16
  | .memStore ea w =>
    (L.outputRegion i).containsRangeBool ea w ||
    (L.scratchRegion i).containsRangeBool ea w
  | .memStore16 ea =>
    (L.outputRegion i).containsRangeBool ea 16 ||
    (L.scratchRegion i).containsRangeBool ea 16
  | _ => true

def checkWorkerAccessSafe {W : Nat} (L : L3RegionLayout W) (i : Fin W)
    (obs : List WasmSimdObsEvent) : Bool :=
  obs.all (checkObsEventAccessSafe L i)

theorem checkObsEventAccessSafe_iff {W : Nat} (L : L3RegionLayout W) (i : Fin W)
    (ev : WasmSimdObsEvent) :
    checkObsEventAccessSafe L i ev = true ↔ ObsEventAccessSafe L i ev := by
  cases ev <;>
    simp [checkObsEventAccessSafe, ObsEventAccessSafe, obsEventReadRange, obsEventWriteRange,
          WorkerReadAllowed, WorkerWriteAllowed, ByteRegion.containsRangeBool_iff,
          Bool.or_eq_true, or_assoc]

theorem checkWorkerAccessSafe_iff {W : Nat} (L : L3RegionLayout W) (i : Fin W)
    (obs : List WasmSimdObsEvent) :
    checkWorkerAccessSafe L i obs = true ↔ WorkerAccessSafe L i obs := by
  unfold checkWorkerAccessSafe WorkerAccessSafe
  simp only [List.all_eq_true, checkObsEventAccessSafe_iff]

/-- Extract the observation trace from a `WasmSimd.ExecOutcomeSimdObs`. -/
def outcomeObs : ExecOutcomeSimdObs → List WasmSimdObsEvent
  | .ok _ _ _ obs      => obs
  | .trap _ _ _ obs    => obs
  | .outOfFuel _ _ obs => obs

/-- Extract the final linear memory from a `WasmSimd.ExecOutcomeSimdObs`. -/
def outcomeMem : ExecOutcomeSimdObs → WasmMem
  | .ok _ mem _ _      => mem
  | .trap _ mem _ _    => mem
  | .outOfFuel mem _ _ => mem

/-- Extract the observation events from a `WasmSimd.StepOutcomeSimd`. -/
def stepObs : StepOutcomeSimd → List WasmSimdObsEvent
  | .cont _ obs     => obs
  | .halt _ _ _ obs => obs
  | .trap _ _ _ obs => obs

/-- Extract the resulting linear memory from a `WasmSimd.StepOutcomeSimd`. -/
def stepMem : StepOutcomeSimd → WasmMem
  | .cont st _        => st.mem
  | .halt _ mem _ _   => mem
  | .trap _ mem _ _   => mem

/-- Under `L3LayoutValid`, worker `i`'s writable bytes are disjoint from `inputRegion`
    and from every peer worker `j ≠ i`'s readable domain `I ∪ O_j ∪ S_j`. -/
theorem writeDomain_disjoint_input {W : Nat} {L : L3RegionLayout W} (hv : L3LayoutValid L)
    (i : Fin W) {addr : Nat} (hw : WorkerWriteDomain L i addr) :
    ¬ L.inputRegion.contains addr := by
  intro hin
  cases hw with
  | inl ho => exact hv.inputDisjOutput i addr ⟨hin, ho⟩
  | inr hs => exact hv.inputDisjScratch i addr ⟨hin, hs⟩

theorem writeDomain_disjoint_peer_readDomain {W : Nat} {L : L3RegionLayout W} (hv : L3LayoutValid L)
    {i j : Fin W} (hij : i ≠ j) {addr : Nat}
    (hw : WorkerWriteDomain L i addr) (hr : WorkerReadDomain L j addr) : False := by
  rcases hr with hin | hoj | hsj
  · exact writeDomain_disjoint_input hv i hw hin
  · cases hw with
    | inl hoi => exact hv.peerOutDisjOut i j hij addr ⟨hoi, hoj⟩
    | inr hsi => exact hv.peerOutDisjScr j i hij.symm addr ⟨hoj, hsi⟩
  · cases hw with
    | inl hoi => exact hv.peerOutDisjScr i j hij addr ⟨hoi, hsj⟩
    | inr hsi => exact hv.peerScrDisjScr i j hij addr ⟨hsi, hsj⟩

theorem writeDomain_disjoint_peer_writeDomain {W : Nat} {L : L3RegionLayout W} (hv : L3LayoutValid L)
    {i j : Fin W} (hij : i ≠ j) {addr : Nat}
    (hwi : WorkerWriteDomain L i addr) (hwj : WorkerWriteDomain L j addr) : False :=
  writeDomain_disjoint_peer_readDomain hv hij hwi (Or.inr hwj)

/-! ## 5. Memory Agreement & Byte-Level Step/Run Noninterference Theorems -/

/-- Two `WasmMem` instances have identical page counts, byte lengths, and identical bytes
    at every address satisfying predicate `P`. -/
def MemAgreeOn (P : Nat → Prop) (m1 m2 : WasmMem) : Prop :=
  m1.pages = m2.pages ∧
  m1.bytes.size = m2.bytes.size ∧
  ∀ addr, P addr → m1.bytes.getD addr 0 = m2.bytes.getD addr 0

theorem MemAgreeOn.refl (P : Nat → Prop) (m : WasmMem) : MemAgreeOn P m m :=
  ⟨rfl, rfl, fun _ _ => rfl⟩

theorem MemAgreeOn.symm {P : Nat → Prop} {m1 m2 : WasmMem} (h : MemAgreeOn P m1 m2) :
    MemAgreeOn P m2 m1 :=
  ⟨h.1.symm, h.2.1.symm, fun addr hp => (h.2.2 addr hp).symm⟩

theorem MemAgreeOn.trans {P : Nat → Prop} {m1 m2 m3 : WasmMem}
    (h12 : MemAgreeOn P m1 m2) (h23 : MemAgreeOn P m2 m3) :
    MemAgreeOn P m1 m3 :=
  ⟨h12.1.trans h23.1, h12.2.1.trans h23.2.1,
   fun addr hp => (h12.2.2 addr hp).trans (h23.2.2 addr hp)⟩

theorem MemAgreeOn.mono {P Q : Nat → Prop} {m1 m2 : WasmMem}
    (h : MemAgreeOn P m1 m2) (himp : ∀ addr, Q addr → P addr) :
    MemAgreeOn Q m1 m2 :=
  ⟨h.1, h.2.1, fun addr hq => h.2.2 addr (himp addr hq)⟩

/-- Helper: `storeBytesNat`'s inner loop preserves array size and leaves every byte
    outside `[ea + i, ea + w)` untouched. -/
private theorem storeBytesNat_go_size (ea w i remVal : Nat) (arr : Array UInt8) :
    (WasmMem.storeBytesNat.go ea w i remVal arr).size = arr.size := by
  unfold WasmMem.storeBytesNat.go
  split
  · rw [storeBytesNat_go_size]
    simp [Array.set!]
  · rfl
termination_by w - i

private theorem storeBytesNat_go_outside (ea w i remVal : Nat) (arr : Array UInt8)
    (addr : Nat) (hout : addr < ea + i ∨ ea + w ≤ addr) :
    (WasmMem.storeBytesNat.go ea w i remVal arr).getD addr 0 = arr.getD addr 0 := by
  unfold WasmMem.storeBytesNat.go
  split
  · next hlt =>
    have hne : ea + i ≠ addr := by omega
    rw [storeBytesNat_go_outside ea w (i + 1) (remVal / 256) _ addr (by omega)]
    by_cases h1 : ea + i < arr.size
    · by_cases h2 : addr < arr.size
      · simp [Array.set!, Array.setIfInBounds, h1, h2, Array.getD, Array.getElem_set_ne, hne]
      · simp [Array.set!, Array.setIfInBounds, h1, h2, Array.getD]
    · simp [Array.set!, Array.setIfInBounds, h1, Array.getD]
  · rfl
termination_by w - i

private theorem storeBytesNat_go_agree (ea w i remVal : Nat) (a1 a2 : Array UInt8)
    (hsize : a1.size = a2.size) (hbound : ea + w ≤ a1.size) (addr : Nat)
    (heq : addr < ea + i ∨ ea + w ≤ addr → a1.getD addr 0 = a2.getD addr 0) :
    (WasmMem.storeBytesNat.go ea w i remVal a1).getD addr 0 =
    (WasmMem.storeBytesNat.go ea w i remVal a2).getD addr 0 := by
  unfold WasmMem.storeBytesNat.go
  split
  · next hlt =>
    have hlt1 : ea + i < a1.size := by omega
    have hlt2 : ea + i < a2.size := by omega
    apply storeBytesNat_go_agree ea w (i + 1) (remVal / 256) _ _
      (by simp [Array.set!, hsize]) (by simp [Array.set!, hbound]) addr
    intro hout
    by_cases haddr : addr = ea + i
    · subst haddr
      simp [Array.set!, Array.setIfInBounds, hlt1, hlt2, Array.getD]
    · have hne : ea + i ≠ addr := Ne.symm haddr
      have hpre : a1.getD addr 0 = a2.getD addr 0 := heq (by omega)
      by_cases ha : addr < a1.size
      · have ha2 : addr < a2.size := by omega
        simp [Array.set!, Array.setIfInBounds, hlt1, hlt2, ha, ha2, Array.getD,
              Array.getElem_set_ne, hne]
        simpa [Array.getD, ha, ha2] using hpre
      · have ha2 : ¬ (addr < a2.size) := by omega
        simp [Array.set!, Array.setIfInBounds, hlt1, hlt2, ha, ha2, Array.getD]
  · next hge =>
    exact heq (by omega)
termination_by w - i

private theorem storeBytesNat_outside {m m' : WasmMem} {ea w v : Nat}
    (hs : m.storeBytesNat ea w v = .ok m') :
    m'.pages = m.pages ∧
    m'.bytes.size = m.bytes.size ∧
    ∀ addr, addr < ea ∨ ea + w ≤ addr → m'.bytes.getD addr 0 = m.bytes.getD addr 0 := by
  unfold WasmMem.storeBytesNat at hs
  split at hs
  · simp only [Except.ok.injEq] at hs
    subst hs
    refine ⟨rfl, storeBytesNat_go_size ea w 0 v m.bytes, fun addr hout => ?_⟩
    exact storeBytesNat_go_outside ea w 0 v m.bytes addr (by simpa using hout)
  · cases hs

private theorem storeBytesNat_agree {P : Nat → Prop} {m1 m2 m1' : WasmMem} {ea w v : Nat}
    (hag : MemAgreeOn P m1 m2) (hs1 : m1.storeBytesNat ea w v = .ok m1') :
    ∃ m2', m2.storeBytesNat ea w v = .ok m2' ∧
           MemAgreeOn P m1' m2' ∧
           MemAgreeOn (fun addr => ea ≤ addr ∧ addr < ea + w) m1' m2' := by
  unfold WasmMem.storeBytesNat at hs1
  split at hs1
  · next hle1 =>
    simp only [Except.ok.injEq] at hs1
    subst hs1
    have hle2 : ea + w ≤ m2.bytes.size := by rw [← hag.2.1]; exact hle1
    refine ⟨{ m2 with bytes := WasmMem.storeBytesNat.go ea w 0 v m2.bytes }, ?_, ?_, ?_⟩
    · unfold WasmMem.storeBytesNat; simp [hle2]
    · refine ⟨hag.1, ?_, fun addr hp => ?_⟩
      · rw [storeBytesNat_go_size, storeBytesNat_go_size, hag.2.1]
      · exact storeBytesNat_go_agree ea w 0 v m1.bytes m2.bytes hag.2.1 hle1 addr
          (fun _ => hag.2.2 addr hp)
    · refine ⟨hag.1, ?_, fun addr hr => ?_⟩
      · rw [storeBytesNat_go_size, storeBytesNat_go_size, hag.2.1]
      · exact storeBytesNat_go_agree ea w 0 v m1.bytes m2.bytes hag.2.1 hle1 addr
          (fun hout => by omega)
  · cases hs1

private theorem storeBytesNat_error_agree {P : Nat → Prop} {m1 m2 : WasmMem} {ea w v : Nat} {tk : TrapKind}
    (hag : MemAgreeOn P m1 m2) (he1 : m1.storeBytesNat ea w v = .error tk) :
    m2.storeBytesNat ea w v = .error tk := by
  unfold WasmMem.storeBytesNat at he1 ⊢
  split at he1
  · cases he1
  · next hnot =>
    have hnot2 : ¬ (ea + w ≤ m2.bytes.size) := by rw [← hag.2.1]; exact hnot
    simp [hnot2, he1]

private theorem loadBytesNat_go_agree (m1 m2 : WasmMem) (ea i acc : Nat)
    (hbytes : ∀ addr, ea ≤ addr ∧ addr < ea + i → m1.bytes.getD addr 0 = m2.bytes.getD addr 0) :
    WasmMem.loadBytesNat.go m1 ea i acc = WasmMem.loadBytesNat.go m2 ea i acc := by
  induction i generalizing acc with
  | zero => rfl
  | succ i' ih =>
    unfold WasmMem.loadBytesNat.go
    have hb : m1.bytes.getD (ea + i') 0 = m2.bytes.getD (ea + i') 0 :=
      hbytes (ea + i') ⟨by omega, by omega⟩
    rw [hb]
    exact ih _ (fun addr ha => hbytes addr ⟨ha.1, by omega⟩)

private theorem loadBytesNat_agree {P : Nat → Prop} {m1 m2 : WasmMem} {ea w : Nat}
    (hag : MemAgreeOn P m1 m2)
    (hsub : ∀ addr, ea ≤ addr ∧ addr < ea + w → P addr) :
    m1.loadBytesNat ea w = m2.loadBytesNat ea w := by
  unfold WasmMem.loadBytesNat
  rw [← hag.2.1]
  split
  · congr 1
    exact loadBytesNat_go_agree m1 m2 ea w 0 (fun addr ha => hag.2.2 addr (hsub addr ha))
  · rfl

private theorem readV128_agree {P : Nat → Prop} {m1 m2 : WasmMem} {ea : Nat}
    (hag : MemAgreeOn P m1 m2)
    (hsub : ∀ addr, ea ≤ addr ∧ addr < ea + 16 → P addr) :
    readV128 m1 ea = readV128 m2 ea := by
  unfold readV128 V128_BYTE_WIDTH
  rw [loadBytesNat_agree hag hsub]

/-- Single-step write confinement: if a `stepSimdObs` step's emitted events satisfy
    `ObsEventAccessSafe L i`, then `stepMem` preserves `pages`, `bytes.size`, and
    EVERY byte address outside `WorkerWriteDomain L i`! -/
theorem stepSimdObs_write_confinement {W : Nat} (L : L3RegionLayout W) (i : Fin W)
    (m : WasmSimdModule) (st : ExecStateSimd)
    (hsafe : ∀ ev ∈ stepObs (stepSimdObs m st), ObsEventAccessSafe L i ev) :
    (stepMem (stepSimdObs m st)).pages = st.mem.pages ∧
    (stepMem (stepSimdObs m st)).bytes.size = st.mem.bytes.size ∧
    ∀ addr, ¬ WorkerWriteDomain L i addr →
      (stepMem (stepSimdObs m st)).bytes.getD addr 0 = st.mem.bytes.getD addr 0 := by
  have htriv : st.mem.pages = st.mem.pages ∧ st.mem.bytes.size = st.mem.bytes.size ∧
      ∀ addr, ¬ WorkerWriteDomain L i addr → st.mem.bytes.getD addr 0 = st.mem.bytes.getD addr 0 :=
    ⟨rfl, rfl, fun _ _ => rfl⟩
  have hStoreConfin : ∀ {ea w v : Nat} {mem' : WasmMem},
      st.mem.storeBytesNat ea w v = .ok mem' →
      WorkerWriteAllowed L i ea w →
      mem'.pages = st.mem.pages ∧ mem'.bytes.size = st.mem.bytes.size ∧
      ∀ addr, ¬ WorkerWriteDomain L i addr → mem'.bytes.getD addr 0 = st.mem.bytes.getD addr 0 := by
    intro ea w v mem' hs hwa
    have ⟨hp, hsz, hout⟩ := storeBytesNat_outside hs
    refine ⟨hp, hsz, fun addr hnw => hout addr ?_⟩
    by_cases hlt : addr < ea ∨ ea + w ≤ addr
    · exact hlt
    · exfalso
      have hin : ea ≤ addr ∧ addr < ea + w := by omega
      apply hnw
      cases hwa with
      | inl ho => exact Or.inl (ByteRegion.contains_of_containsRange ho hin)
      | inr hsc => exact Or.inr (ByteRegion.contains_of_containsRange hsc hin)
  have hFinish : ∀ c carry callers preObs,
      stepMem (finishCallFrameSimd st.mem c carry callers preObs) = st.mem := by
    intro c carry callers preObs
    cases callers with
    | nil => rfl
    | cons caller outer =>
      unfold finishCallFrameSimd; dsimp only
      cases caller.labels <;> rfl
  have hBranch : ∀ l vals labels cf callers c preObs,
      stepMem (execBranchSimd l vals labels cf callers st.mem c preObs) = st.mem := by
    intro l vals labels cf callers c preObs
    unfold execBranchSimd
    cases labels[l]? with
    | none => rfl
    | some target =>
      dsimp only; split
      · rfl
      · cases target.kind with
        | loop _ => rfl
        | func => exact hFinish _ _ _ _
        | block | if_ =>
          dsimp only; cases labels.drop (l + 1) with
          | nil => exact hFinish _ _ _ _
          | cons _ _ => rfl
  have hLoad : ∀ cf lf rl callers ri ma w conv,
      stepMem (execLoadSimd st.mem st.cost cf lf rl callers ri ma w conv) = st.mem := by
    intro cf lf rl callers ri ma w conv
    unfold execLoadSimd
    cases lf.vals with
    | nil => rfl
    | cons v _ =>
      cases v with
      | i64 _ | v128 _ => rfl
      | i32 addr =>
        dsimp only; cases st.mem.loadBytesNat (addr.toNat + ma.offset) w <;> rfl
  have hLoadV : ∀ cf lf rl callers ri ma,
      stepMem (execLoadV128 st.mem st.cost cf lf rl callers ri ma) = st.mem := by
    intro cf lf rl callers ri ma
    unfold execLoadV128
    cases lf.vals with
    | nil => rfl
    | cons v _ =>
      cases v with
      | i64 _ | v128 _ => rfl
      | i32 addr =>
        dsimp only; cases readV128 st.mem (addr.toNat + ma.offset) <;> rfl
  have hStore32 : ∀ cf lf rl callers ri ma w,
      (∀ ev ∈ stepObs (execStore32Simd st.mem st.cost cf lf rl callers ri ma w),
        ObsEventAccessSafe L i ev) →
      (stepMem (execStore32Simd st.mem st.cost cf lf rl callers ri ma w)).pages = st.mem.pages ∧
      (stepMem (execStore32Simd st.mem st.cost cf lf rl callers ri ma w)).bytes.size = st.mem.bytes.size ∧
      ∀ addr, ¬ WorkerWriteDomain L i addr →
        (stepMem (execStore32Simd st.mem st.cost cf lf rl callers ri ma w)).bytes.getD addr 0 =
          st.mem.bytes.getD addr 0 := by
    intro cf lf rl callers ri ma w hs
    unfold execStore32Simd at hs ⊢
    cases hvs : lf.vals with
    | nil => exact htriv
    | cons v1 r1 =>
      rw [hvs] at hs; dsimp only at hs ⊢
      cases v1 with
      | i64 _ | v128 _ => exact htriv
      | i32 val =>
        cases r1 with
        | nil => exact htriv
        | cons v2 _ =>
          cases v2 with
          | i64 _ | v128 _ => exact htriv
          | i32 addr =>
            dsimp only at hs ⊢
            cases hst : st.mem.storeBytesNat (addr.toNat + ma.offset) w val.toNat with
            | error _ => exact htriv
            | ok mem' =>
              have hwa := (hs (.memStore (addr.toNat + ma.offset) w) (by simp [hst, updateTopLabelSimd, stepObs])).2
                (addr.toNat + ma.offset) w rfl
              exact hStoreConfin hst hwa
  have hStore64 : ∀ cf lf rl callers ri ma w,
      (∀ ev ∈ stepObs (execStore64Simd st.mem st.cost cf lf rl callers ri ma w),
        ObsEventAccessSafe L i ev) →
      (stepMem (execStore64Simd st.mem st.cost cf lf rl callers ri ma w)).pages = st.mem.pages ∧
      (stepMem (execStore64Simd st.mem st.cost cf lf rl callers ri ma w)).bytes.size = st.mem.bytes.size ∧
      ∀ addr, ¬ WorkerWriteDomain L i addr →
        (stepMem (execStore64Simd st.mem st.cost cf lf rl callers ri ma w)).bytes.getD addr 0 =
          st.mem.bytes.getD addr 0 := by
    intro cf lf rl callers ri ma w hs
    unfold execStore64Simd at hs ⊢
    cases hvs : lf.vals with
    | nil => exact htriv
    | cons v1 r1 =>
      rw [hvs] at hs; dsimp only at hs ⊢
      cases v1 with
      | i32 _ | v128 _ => exact htriv
      | i64 val =>
        cases r1 with
        | nil => exact htriv
        | cons v2 _ =>
          cases v2 with
          | i64 _ | v128 _ => exact htriv
          | i32 addr =>
            dsimp only at hs ⊢
            cases hst : st.mem.storeBytesNat (addr.toNat + ma.offset) w val.toNat with
            | error _ => exact htriv
            | ok mem' =>
              have hwa := (hs (.memStore (addr.toNat + ma.offset) w) (by simp [hst, updateTopLabelSimd, stepObs])).2
                (addr.toNat + ma.offset) w rfl
              exact hStoreConfin hst hwa
  have hStoreV : ∀ cf lf rl callers ri ma,
      (∀ ev ∈ stepObs (execStoreV128 st.mem st.cost cf lf rl callers ri ma),
        ObsEventAccessSafe L i ev) →
      (stepMem (execStoreV128 st.mem st.cost cf lf rl callers ri ma)).pages = st.mem.pages ∧
      (stepMem (execStoreV128 st.mem st.cost cf lf rl callers ri ma)).bytes.size = st.mem.bytes.size ∧
      ∀ addr, ¬ WorkerWriteDomain L i addr →
        (stepMem (execStoreV128 st.mem st.cost cf lf rl callers ri ma)).bytes.getD addr 0 =
          st.mem.bytes.getD addr 0 := by
    intro cf lf rl callers ri ma hs
    unfold execStoreV128 at hs ⊢
    cases hvs : lf.vals with
    | nil => exact htriv
    | cons v1 r1 =>
      rw [hvs] at hs; dsimp only at hs ⊢
      cases v1 with
      | i32 _ | i64 _ => exact htriv
      | v128 val =>
        cases r1 with
        | nil => exact htriv
        | cons v2 _ =>
          cases v2 with
          | i64 _ | v128 _ => exact htriv
          | i32 addr =>
            dsimp only at hs ⊢
            cases hst : writeV128 st.mem (addr.toNat + ma.offset) val with
            | error _ => exact htriv
            | ok mem' =>
              have hwa := (hs (.memStore16 (addr.toNat + ma.offset)) (by simp [hst, updateTopLabelSimd, stepObs])).2
                (addr.toNat + ma.offset) 16 rfl
              unfold writeV128 V128_BYTE_WIDTH at hst
              exact hStoreConfin hst hwa
  unfold stepSimdObs at hsafe ⊢
  cases hfr : st.frames with
  | nil => exact htriv
  | cons cf callers =>
    rw [hfr] at hsafe; dsimp only at hsafe ⊢
    cases hlb : cf.labels with
    | nil => exact htriv
    | cons lf restLabels =>
      rw [hlb] at hsafe; dsimp only at hsafe ⊢
      cases hrest : lf.rest with
      | nil =>
        dsimp only; split
        · exact htriv
        · cases restLabels with
          | nil => rw [hFinish]; exact htriv
          | cons _ _ => exact htriv
      | cons ins restInstrs =>
        rw [hrest] at hsafe; dsimp only at hsafe ⊢
        cases ins with
        | i32_store ma => exact hStore32 cf lf restLabels callers restInstrs ma 4 hsafe
        | i32_store8 ma => exact hStore32 cf lf restLabels callers restInstrs ma 1 hsafe
        | i32_store16 ma => exact hStore32 cf lf restLabels callers restInstrs ma 2 hsafe
        | i64_store ma => exact hStore64 cf lf restLabels callers restInstrs ma 8 hsafe
        | i64_store8 ma => exact hStore64 cf lf restLabels callers restInstrs ma 1 hsafe
        | i64_store16 ma => exact hStore64 cf lf restLabels callers restInstrs ma 2 hsafe
        | i64_store32 ma => exact hStore64 cf lf restLabels callers restInstrs ma 4 hsafe
        | v128_store ma => exact hStoreV cf lf restLabels callers restInstrs ma hsafe
        | i32_load _ | i64_load _ | i32_load8_s _ | i32_load8_u _ | i32_load16_s _ | i32_load16_u _
        | i64_load8_s _ | i64_load8_u _ | i64_load16_s _ | i64_load16_u _
        | i64_load32_s _ | i64_load32_u _ => rw [hLoad]; exact htriv
        | v128_load _ => rw [hLoadV]; exact htriv
        | br _ => rw [hBranch]; exact htriv
        | br_if _ =>
          cases lf.vals with
          | nil => exact htriv
          | cons v _ =>
            cases v with
            | i64 _ | v128 _ => exact htriv
            | i32 _ =>
              dsimp only
              split
              · rw [hBranch]; exact htriv
              · exact htriv
        | return_ =>
          dsimp only
          split
          · exact htriv
          · rw [hFinish]; exact htriv
        | call fidx =>
          dsimp only; split
          · exact htriv
          · cases funcTypeOfSimd? m fidx <;> cases m.codes[fidx]? <;> dsimp only
            all_goals first | exact htriv | (split <;> exact htriv)
        | unreachable | nop | block _ _ | loop _ _ | memory_size | i32_const _ | i64_const _ | v128_const _ =>
          exact htriv
        | if_ _ _ _ =>
          cases lf.vals with
          | nil => exact htriv
          | cons v _ => cases v <;> exact htriv
        | drop =>
          cases lf.vals <;> exact htriv
        | select =>
          cases lf.vals with
          | nil => exact htriv
          | cons v1 r1 =>
            cases v1 with
            | i64 _ | v128 _ => exact htriv
            | i32 _ =>
              cases r1 with
              | nil => exact htriv
              | cons _ r2 => cases r2 <;> exact htriv
        | local_get idx => dsimp only; cases cf.locals[idx]? <;> exact htriv
        | local_set _ | local_tee _ =>
          cases lf.vals with
          | nil => exact htriv
          | cons _ _ => dsimp only; split <;> exact htriv
        | i32_eqz | i64_eqz | i32_clz | i32_ctz | i32_popcnt | i64_clz | i64_ctz | i64_popcnt
        | i32_wrap_i64 | i64_extend_i32_s | i64_extend_i32_u
        | i32_extend8_s | i32_extend16_s | i64_extend8_s | i64_extend16_s | i64_extend32_s
        | v128_not | i64x2_splat =>
          cases lf.vals with
          | nil => exact htriv
          | cons v _ => cases v <;> exact htriv
        | i32x4_extract_lane _ | i64x2_extract_lane _ =>
          cases lf.vals with
          | nil => exact htriv
          | cons v _ =>
            cases v with
            | i32 _ | i64 _ => exact htriv
            | v128 _ => dsimp only; split <;> exact htriv
        | i64x2_replace_lane _ =>
          cases lf.vals with
          | nil => exact htriv
          | cons v1 r1 =>
            cases v1 with
            | i32 _ | v128 _ => exact htriv
            | i64 _ =>
              cases r1 with
              | nil => exact htriv
              | cons v2 _ =>
                cases v2 with
                | i32 _ | i64 _ => exact htriv
                | v128 _ => dsimp only; split <;> exact htriv
        | i32_eq | i32_ne | i32_lt_s | i32_lt_u | i32_gt_s | i32_gt_u
        | i32_le_s | i32_le_u | i32_ge_s | i32_ge_u
        | i64_eq | i64_ne | i64_lt_s | i64_lt_u | i64_gt_s | i64_gt_u
        | i64_le_s | i64_le_u | i64_ge_s | i64_ge_u
        | i32_add | i32_sub | i32_mul | i32_and | i32_or | i32_xor
        | i32_shl | i32_shr_s | i32_shr_u | i32_rotl | i32_rotr
        | i64_add | i64_sub | i64_mul | i64_and | i64_or | i64_xor
        | i64_shl | i64_shr_s | i64_shr_u | i64_rotl | i64_rotr
        | v128_and | v128_andnot | v128_or | v128_xor | i32x4_eq
        | i64x2_add | i64x2_sub | i64x2_mul | i64x2_shl | i64x2_shr_u =>
          cases lf.vals with
          | nil => exact htriv
          | cons v1 r1 =>
            cases v1 <;> (cases r1 with
              | nil => exact htriv
              | cons v2 _ => cases v2 <;> exact htriv)
        | i32_div_s | i32_div_u | i32_rem_s | i32_rem_u =>
          cases lf.vals with
          | nil => exact htriv
          | cons v1 r1 =>
            cases v1 with
            | i64 _ | v128 _ => exact htriv
            | i32 b =>
              cases r1 with
              | nil => exact htriv
              | cons v2 _ =>
                cases v2 with
                | i64 _ | v128 _ => exact htriv
                | i32 a =>
                  dsimp only
                  first
                    | cases wasmDivS32 a b <;> exact htriv
                    | cases wasmDivU32 a b <;> exact htriv
                    | cases wasmRemS32 a b <;> exact htriv
                    | cases wasmRemU32 a b <;> exact htriv
        | i64_div_s | i64_div_u | i64_rem_s | i64_rem_u =>
          cases lf.vals with
          | nil => exact htriv
          | cons v1 r1 =>
            cases v1 with
            | i32 _ | v128 _ => exact htriv
            | i64 b =>
              cases r1 with
              | nil => exact htriv
              | cons v2 _ =>
                cases v2 with
                | i32 _ | v128 _ => exact htriv
                | i64 a =>
                  dsimp only
                  first
                    | cases wasmDivS64 a b <;> exact htriv
                    | cases wasmDivU64 a b <;> exact htriv
                    | cases wasmRemS64 a b <;> exact htriv
                    | cases wasmRemU64 a b <;> exact htriv

/-- Relation matching two `StepOutcomeSimd`s up to memory agreement on `P`. -/
def StepOutcomeRel (P : Nat → Prop) : StepOutcomeSimd → StepOutcomeSimd → Prop
  | .cont st1 obs1, .cont st2 obs2 =>
    st1.cost = st2.cost ∧ st1.frames = st2.frames ∧ obs1 = obs2 ∧ MemAgreeOn P st1.mem st2.mem
  | .halt v1 m1 c1 obs1, .halt v2 m2 c2 obs2 =>
    v1 = v2 ∧ c1 = c2 ∧ obs1 = obs2 ∧ MemAgreeOn P m1 m2
  | .trap k1 m1 c1 obs1, .trap k2 m2 c2 obs2 =>
    k1 = k2 ∧ c1 = c2 ∧ obs1 = obs2 ∧ MemAgreeOn P m1 m2
  | _, _ => False

/-- Relation matching two `ExecOutcomeSimdObs`s up to memory agreement on `P`. -/
def ExecOutcomeRel (P : Nat → Prop) : ExecOutcomeSimdObs → ExecOutcomeSimdObs → Prop
  | .ok v1 m1 c1 obs1, .ok v2 m2 c2 obs2 =>
    v1 = v2 ∧ c1 = c2 ∧ obs1 = obs2 ∧ MemAgreeOn P m1 m2
  | .trap k1 m1 c1 obs1, .trap k2 m2 c2 obs2 =>
    k1 = k2 ∧ c1 = c2 ∧ obs1 = obs2 ∧ MemAgreeOn P m1 m2
  | .outOfFuel m1 c1 obs1, .outOfFuel m2 c2 obs2 =>
    c1 = c2 ∧ obs1 = obs2 ∧ MemAgreeOn P m1 m2
  | _, _ => False

/-- Single-step noninterference (`stepSimdObs_noninterference`):
    if `st1` and `st2` have identical control frames & cost and agree on worker `i`'s
    readable domain `WorkerReadDomain L i`, and `st1`'s step events are access-safe,
    then `stepSimdObs m st1` and `stepSimdObs m st2` take the EXACT same transition,
    produce identical control state, cost, and observations, and preserve `MemAgreeOn`! -/
theorem stepSimdObs_noninterference {W : Nat} (L : L3RegionLayout W) (i : Fin W)
    (m : WasmSimdModule) (st1 st2 : ExecStateSimd)
    (hcost : st1.cost = st2.cost)
    (hframes : st1.frames = st2.frames)
    (hag : MemAgreeOn (WorkerReadDomain L i) st1.mem st2.mem)
    (hsafe : ∀ ev ∈ stepObs (stepSimdObs m st1), ObsEventAccessSafe L i ev) :
    StepOutcomeRel (WorkerReadDomain L i) (stepSimdObs m st1) (stepSimdObs m st2) := by
  cases st1 with
  | mk mem1 cost1 frames1 =>
  cases st2 with
  | mk mem2 cost2 frames2 =>
  dsimp only at hcost hframes hag hsafe
  subst hcost; subst hframes
  have hFinish : ∀ c carry callers preObs,
      StepOutcomeRel (WorkerReadDomain L i)
        (finishCallFrameSimd mem1 c carry callers preObs)
        (finishCallFrameSimd mem2 c carry callers preObs) := by
    intro c carry callers preObs
    cases callers with
    | nil => exact ⟨rfl, rfl, rfl, hag⟩
    | cons caller outer =>
      unfold finishCallFrameSimd; dsimp only
      cases caller.labels <;> exact ⟨rfl, rfl, rfl, hag⟩
  have hBranch : ∀ l vals labels cf callers c preObs,
      StepOutcomeRel (WorkerReadDomain L i)
        (execBranchSimd l vals labels cf callers mem1 c preObs)
        (execBranchSimd l vals labels cf callers mem2 c preObs) := by
    intro l vals labels cf callers c preObs
    unfold execBranchSimd
    cases labels[l]? with
    | none => exact ⟨rfl, rfl, rfl, hag⟩
    | some target =>
      dsimp only; split
      · exact ⟨rfl, rfl, rfl, hag⟩
      · cases target.kind with
        | loop _ => exact ⟨rfl, rfl, rfl, hag⟩
        | func => exact hFinish _ _ _ _
        | block | if_ =>
          dsimp only; cases labels.drop (l + 1) with
          | nil => exact hFinish _ _ _ _
          | cons _ _ => exact ⟨rfl, rfl, rfl, hag⟩
  have hReadSub : ∀ {ea w : Nat}, WorkerReadAllowed L i ea w →
      ∀ addr, ea ≤ addr ∧ addr < ea + w → WorkerReadDomain L i addr := by
    intro ea w hra addr ha
    rcases hra with hin | ho | hs
    · exact Or.inl (ByteRegion.contains_of_containsRange hin ha)
    · exact Or.inr (Or.inl (ByteRegion.contains_of_containsRange ho ha))
    · exact Or.inr (Or.inr (ByteRegion.contains_of_containsRange hs ha))
  have hLoad : ∀ cf lf rl callers ri ma w conv,
      (∀ ev ∈ stepObs (execLoadSimd mem1 cost1 cf lf rl callers ri ma w conv),
        ObsEventAccessSafe L i ev) →
      StepOutcomeRel (WorkerReadDomain L i)
        (execLoadSimd mem1 cost1 cf lf rl callers ri ma w conv)
        (execLoadSimd mem2 cost1 cf lf rl callers ri ma w conv) := by
    intro cf lf rl callers ri ma w conv hs
    unfold execLoadSimd at hs ⊢
    cases hvs : lf.vals with
    | nil => exact ⟨rfl, rfl, rfl, hag⟩
    | cons v vs =>
      rw [hvs] at hs; dsimp only at hs ⊢
      cases v with
      | i64 _ | v128 _ => exact ⟨rfl, rfl, rfl, hag⟩
      | i32 addr =>
        dsimp only at hs ⊢
        have hmemEq : mem1.loadBytesNat (addr.toNat + ma.offset) w =
                      mem2.loadBytesNat (addr.toNat + ma.offset) w := by
          apply loadBytesNat_agree hag
          apply hReadSub
          cases hld : mem1.loadBytesNat (addr.toNat + ma.offset) w with
          | ok _ =>
            exact (hs (.memLoad (addr.toNat + ma.offset) w) (by simp [hld, updateTopLabelSimd, stepObs])).1
              _ _ rfl
          | error _ =>
            exact (hs (.memLoad (addr.toNat + ma.offset) w) (by simp [hld, stepWithTrapSimd, stepObs])).1
              _ _ rfl
        rw [hmemEq]
        cases mem2.loadBytesNat (addr.toNat + ma.offset) w <;> exact ⟨rfl, rfl, rfl, hag⟩
  have hLoadV : ∀ cf lf rl callers ri ma,
      (∀ ev ∈ stepObs (execLoadV128 mem1 cost1 cf lf rl callers ri ma),
        ObsEventAccessSafe L i ev) →
      StepOutcomeRel (WorkerReadDomain L i)
        (execLoadV128 mem1 cost1 cf lf rl callers ri ma)
        (execLoadV128 mem2 cost1 cf lf rl callers ri ma) := by
    intro cf lf rl callers ri ma hs
    unfold execLoadV128 at hs ⊢
    cases hvs : lf.vals with
    | nil => exact ⟨rfl, rfl, rfl, hag⟩
    | cons v vs =>
      rw [hvs] at hs; dsimp only at hs ⊢
      cases v with
      | i64 _ | v128 _ => exact ⟨rfl, rfl, rfl, hag⟩
      | i32 addr =>
        dsimp only at hs ⊢
        have hmemEq : readV128 mem1 (addr.toNat + ma.offset) =
                      readV128 mem2 (addr.toNat + ma.offset) := by
          apply readV128_agree hag
          apply hReadSub
          cases hld : readV128 mem1 (addr.toNat + ma.offset) with
          | ok _ =>
            exact (hs (.memLoad16 (addr.toNat + ma.offset)) (by simp [hld, updateTopLabelSimd, stepObs])).1
              _ _ rfl
          | error _ =>
            exact (hs (.memLoad16 (addr.toNat + ma.offset)) (by simp [hld, stepWithTrapSimd, stepObs])).1
              _ _ rfl
        rw [hmemEq]
        cases readV128 mem2 (addr.toNat + ma.offset) <;> exact ⟨rfl, rfl, rfl, hag⟩
  have hStore32 : ∀ cf lf rl callers ri ma w,
      StepOutcomeRel (WorkerReadDomain L i)
        (execStore32Simd mem1 cost1 cf lf rl callers ri ma w)
        (execStore32Simd mem2 cost1 cf lf rl callers ri ma w) := by
    intro cf lf rl callers ri ma w
    unfold execStore32Simd
    cases lf.vals with
    | nil => exact ⟨rfl, rfl, rfl, hag⟩
    | cons v1 r1 =>
      cases v1 with
      | i64 _ | v128 _ => exact ⟨rfl, rfl, rfl, hag⟩
      | i32 val =>
        cases r1 with
        | nil => exact ⟨rfl, rfl, rfl, hag⟩
        | cons v2 _ =>
          cases v2 with
          | i64 _ | v128 _ => exact ⟨rfl, rfl, rfl, hag⟩
          | i32 addr =>
            dsimp only
            cases hst : mem1.storeBytesNat (addr.toNat + ma.offset) w val.toNat with
            | ok m1' =>
              obtain ⟨m2', hm2', hag', _⟩ := storeBytesNat_agree hag hst
              rw [hm2']; exact ⟨rfl, rfl, rfl, hag'⟩
            | error tk =>
              rw [storeBytesNat_error_agree hag hst]; exact ⟨rfl, rfl, rfl, hag⟩
  have hStore64 : ∀ cf lf rl callers ri ma w,
      StepOutcomeRel (WorkerReadDomain L i)
        (execStore64Simd mem1 cost1 cf lf rl callers ri ma w)
        (execStore64Simd mem2 cost1 cf lf rl callers ri ma w) := by
    intro cf lf rl callers ri ma w
    unfold execStore64Simd
    cases lf.vals with
    | nil => exact ⟨rfl, rfl, rfl, hag⟩
    | cons v1 r1 =>
      cases v1 with
      | i32 _ | v128 _ => exact ⟨rfl, rfl, rfl, hag⟩
      | i64 val =>
        cases r1 with
        | nil => exact ⟨rfl, rfl, rfl, hag⟩
        | cons v2 _ =>
          cases v2 with
          | i64 _ | v128 _ => exact ⟨rfl, rfl, rfl, hag⟩
          | i32 addr =>
            dsimp only
            cases hst : mem1.storeBytesNat (addr.toNat + ma.offset) w val.toNat with
            | ok m1' =>
              obtain ⟨m2', hm2', hag', _⟩ := storeBytesNat_agree hag hst
              rw [hm2']; exact ⟨rfl, rfl, rfl, hag'⟩
            | error tk =>
              rw [storeBytesNat_error_agree hag hst]; exact ⟨rfl, rfl, rfl, hag⟩
  have hStoreV : ∀ cf lf rl callers ri ma,
      StepOutcomeRel (WorkerReadDomain L i)
        (execStoreV128 mem1 cost1 cf lf rl callers ri ma)
        (execStoreV128 mem2 cost1 cf lf rl callers ri ma) := by
    intro cf lf rl callers ri ma
    unfold execStoreV128 writeV128 V128_BYTE_WIDTH
    cases lf.vals with
    | nil => exact ⟨rfl, rfl, rfl, hag⟩
    | cons v1 r1 =>
      cases v1 with
      | i32 _ | i64 _ => exact ⟨rfl, rfl, rfl, hag⟩
      | v128 val =>
        cases r1 with
        | nil => exact ⟨rfl, rfl, rfl, hag⟩
        | cons v2 _ =>
          cases v2 with
          | i64 _ | v128 _ => exact ⟨rfl, rfl, rfl, hag⟩
          | i32 addr =>
            dsimp only
            cases hst : mem1.storeBytesNat (addr.toNat + ma.offset) 16 val.toNat with
            | ok m1' =>
              obtain ⟨m2', hm2', hag', _⟩ := storeBytesNat_agree hag hst
              rw [hm2']; exact ⟨rfl, rfl, rfl, hag'⟩
            | error tk =>
              rw [storeBytesNat_error_agree hag hst]; exact ⟨rfl, rfl, rfl, hag⟩
  unfold stepSimdObs at hsafe ⊢
  cases frames1 with
  | nil => exact ⟨rfl, rfl, rfl, hag⟩
  | cons cf callers =>
    dsimp only at hsafe ⊢
    cases hlb : cf.labels with
    | nil => exact ⟨rfl, rfl, rfl, hag⟩
    | cons lf restLabels =>
      rw [hlb] at hsafe; dsimp only at hsafe ⊢
      cases hrest : lf.rest with
      | nil =>
        dsimp only; split
        · exact ⟨rfl, rfl, rfl, hag⟩
        · cases restLabels with
          | nil => exact hFinish _ _ _ _
          | cons _ _ => exact ⟨rfl, rfl, rfl, hag⟩
      | cons ins restInstrs =>
        rw [hrest] at hsafe; dsimp only at hsafe ⊢
        cases ins with
        | i32_load ma => exact hLoad cf lf restLabels callers restInstrs ma 4 _ hsafe
        | i64_load ma => exact hLoad cf lf restLabels callers restInstrs ma 8 _ hsafe
        | i32_load8_s ma => exact hLoad cf lf restLabels callers restInstrs ma 1 _ hsafe
        | i32_load8_u ma => exact hLoad cf lf restLabels callers restInstrs ma 1 _ hsafe
        | i32_load16_s ma => exact hLoad cf lf restLabels callers restInstrs ma 2 _ hsafe
        | i32_load16_u ma => exact hLoad cf lf restLabels callers restInstrs ma 2 _ hsafe
        | i64_load8_s ma => exact hLoad cf lf restLabels callers restInstrs ma 1 _ hsafe
        | i64_load8_u ma => exact hLoad cf lf restLabels callers restInstrs ma 1 _ hsafe
        | i64_load16_s ma => exact hLoad cf lf restLabels callers restInstrs ma 2 _ hsafe
        | i64_load16_u ma => exact hLoad cf lf restLabels callers restInstrs ma 2 _ hsafe
        | i64_load32_s ma => exact hLoad cf lf restLabels callers restInstrs ma 4 _ hsafe
        | i64_load32_u ma => exact hLoad cf lf restLabels callers restInstrs ma 4 _ hsafe
        | v128_load ma => exact hLoadV cf lf restLabels callers restInstrs ma hsafe
        | i32_store ma => exact hStore32 cf lf restLabels callers restInstrs ma 4
        | i32_store8 ma => exact hStore32 cf lf restLabels callers restInstrs ma 1
        | i32_store16 ma => exact hStore32 cf lf restLabels callers restInstrs ma 2
        | i64_store ma => exact hStore64 cf lf restLabels callers restInstrs ma 8
        | i64_store8 ma => exact hStore64 cf lf restLabels callers restInstrs ma 1
        | i64_store16 ma => exact hStore64 cf lf restLabels callers restInstrs ma 2
        | i64_store32 ma => exact hStore64 cf lf restLabels callers restInstrs ma 4
        | v128_store ma => exact hStoreV cf lf restLabels callers restInstrs ma
        | memory_size =>
          simp only [hag.1]; exact ⟨rfl, rfl, rfl, hag⟩
        | br _ => exact hBranch _ _ _ _ _ _ _
        | br_if _ =>
          cases lf.vals with
          | nil => exact ⟨rfl, rfl, rfl, hag⟩
          | cons v _ =>
            cases v with
            | i64 _ | v128 _ => exact ⟨rfl, rfl, rfl, hag⟩
            | i32 _ =>
              dsimp only
              split
              · exact hBranch _ _ _ _ _ _ _
              · exact ⟨rfl, rfl, rfl, hag⟩
        | return_ =>
          dsimp only
          split
          · exact ⟨rfl, rfl, rfl, hag⟩
          · exact hFinish _ _ _ _
        | call fidx =>
          dsimp only; split
          · exact ⟨rfl, rfl, rfl, hag⟩
          · cases funcTypeOfSimd? m fidx <;> cases m.codes[fidx]? <;> dsimp only
            all_goals first | exact ⟨rfl, rfl, rfl, hag⟩ | (split <;> exact ⟨rfl, rfl, rfl, hag⟩)
        | unreachable | nop | block _ _ | loop _ _ | i32_const _ | i64_const _ | v128_const _ =>
          exact ⟨rfl, rfl, rfl, hag⟩
        | if_ _ _ _ =>
          cases lf.vals with
          | nil => exact ⟨rfl, rfl, rfl, hag⟩
          | cons v _ => cases v <;> exact ⟨rfl, rfl, rfl, hag⟩
        | drop =>
          cases lf.vals <;> exact ⟨rfl, rfl, rfl, hag⟩
        | select =>
          cases lf.vals with
          | nil => exact ⟨rfl, rfl, rfl, hag⟩
          | cons v1 r1 =>
            cases v1 with
            | i64 _ | v128 _ => exact ⟨rfl, rfl, rfl, hag⟩
            | i32 _ =>
              cases r1 with
              | nil => exact ⟨rfl, rfl, rfl, hag⟩
              | cons _ r2 => cases r2 <;> exact ⟨rfl, rfl, rfl, hag⟩
        | local_get idx => dsimp only; cases cf.locals[idx]? <;> exact ⟨rfl, rfl, rfl, hag⟩
        | local_set _ | local_tee _ =>
          cases lf.vals with
          | nil => exact ⟨rfl, rfl, rfl, hag⟩
          | cons _ _ => dsimp only; split <;> exact ⟨rfl, rfl, rfl, hag⟩
        | i32_eqz | i64_eqz | i32_clz | i32_ctz | i32_popcnt | i64_clz | i64_ctz | i64_popcnt
        | i32_wrap_i64 | i64_extend_i32_s | i64_extend_i32_u
        | i32_extend8_s | i32_extend16_s | i64_extend8_s | i64_extend16_s | i64_extend32_s
        | v128_not | i64x2_splat =>
          cases lf.vals with
          | nil => exact ⟨rfl, rfl, rfl, hag⟩
          | cons v _ => cases v <;> exact ⟨rfl, rfl, rfl, hag⟩
        | i32x4_extract_lane _ | i64x2_extract_lane _ =>
          cases lf.vals with
          | nil => exact ⟨rfl, rfl, rfl, hag⟩
          | cons v _ =>
            cases v with
            | i32 _ | i64 _ => exact ⟨rfl, rfl, rfl, hag⟩
            | v128 _ => dsimp only; split <;> exact ⟨rfl, rfl, rfl, hag⟩
        | i64x2_replace_lane _ =>
          cases lf.vals with
          | nil => exact ⟨rfl, rfl, rfl, hag⟩
          | cons v1 r1 =>
            cases v1 with
            | i32 _ | v128 _ => exact ⟨rfl, rfl, rfl, hag⟩
            | i64 _ =>
              cases r1 with
              | nil => exact ⟨rfl, rfl, rfl, hag⟩
              | cons v2 _ =>
                cases v2 with
                | i32 _ | i64 _ => exact ⟨rfl, rfl, rfl, hag⟩
                | v128 _ => dsimp only; split <;> exact ⟨rfl, rfl, rfl, hag⟩
        | i32_eq | i32_ne | i32_lt_s | i32_lt_u | i32_gt_s | i32_gt_u
        | i32_le_s | i32_le_u | i32_ge_s | i32_ge_u
        | i64_eq | i64_ne | i64_lt_s | i64_lt_u | i64_gt_s | i64_gt_u
        | i64_le_s | i64_le_u | i64_ge_s | i64_ge_u
        | i32_add | i32_sub | i32_mul | i32_and | i32_or | i32_xor
        | i32_shl | i32_shr_s | i32_shr_u | i32_rotl | i32_rotr
        | i64_add | i64_sub | i64_mul | i64_and | i64_or | i64_xor
        | i64_shl | i64_shr_s | i64_shr_u | i64_rotl | i64_rotr
        | v128_and | v128_andnot | v128_or | v128_xor | i32x4_eq
        | i64x2_add | i64x2_sub | i64x2_mul | i64x2_shl | i64x2_shr_u =>
          cases lf.vals with
          | nil => exact ⟨rfl, rfl, rfl, hag⟩
          | cons v1 r1 =>
            cases v1 <;> (cases r1 with
              | nil => exact ⟨rfl, rfl, rfl, hag⟩
              | cons v2 _ => cases v2 <;> exact ⟨rfl, rfl, rfl, hag⟩)
        | i32_div_s | i32_div_u | i32_rem_s | i32_rem_u =>
          cases lf.vals with
          | nil => exact ⟨rfl, rfl, rfl, hag⟩
          | cons v1 r1 =>
            cases v1 with
            | i64 _ | v128 _ => exact ⟨rfl, rfl, rfl, hag⟩
            | i32 b =>
              cases r1 with
              | nil => exact ⟨rfl, rfl, rfl, hag⟩
              | cons v2 _ =>
                cases v2 with
                | i64 _ | v128 _ => exact ⟨rfl, rfl, rfl, hag⟩
                | i32 a =>
                  dsimp only
                  first
                    | cases wasmDivS32 a b <;> exact ⟨rfl, rfl, rfl, hag⟩
                    | cases wasmDivU32 a b <;> exact ⟨rfl, rfl, rfl, hag⟩
                    | cases wasmRemS32 a b <;> exact ⟨rfl, rfl, rfl, hag⟩
                    | cases wasmRemU32 a b <;> exact ⟨rfl, rfl, rfl, hag⟩
        | i64_div_s | i64_div_u | i64_rem_s | i64_rem_u =>
          cases lf.vals with
          | nil => exact ⟨rfl, rfl, rfl, hag⟩
          | cons v1 r1 =>
            cases v1 with
            | i32 _ | v128 _ => exact ⟨rfl, rfl, rfl, hag⟩
            | i64 b =>
              cases r1 with
              | nil => exact ⟨rfl, rfl, rfl, hag⟩
              | cons v2 _ =>
                cases v2 with
                | i32 _ | v128 _ => exact ⟨rfl, rfl, rfl, hag⟩
                | i64 a =>
                  dsimp only
                  first
                    | cases wasmDivS64 a b <;> exact ⟨rfl, rfl, rfl, hag⟩
                    | cases wasmDivU64 a b <;> exact ⟨rfl, rfl, rfl, hag⟩
                    | cases wasmRemS64 a b <;> exact ⟨rfl, rfl, rfl, hag⟩
                    | cases wasmRemU64 a b <;> exact ⟨rfl, rfl, rfl, hag⟩

/-- Helper: every accumulated event in `revObs` remains present in `outcomeObs (runSimdObsAux m fuel st revObs)`. -/
private theorem mem_revObs_of_runSimdObsAux (m : WasmSimdModule) (fuel : Nat)
    (st : ExecStateSimd) (revObs : List WasmSimdObsEvent) :
    ∀ ev ∈ revObs, ev ∈ outcomeObs (runSimdObsAux m fuel st revObs) := by
  induction fuel generalizing st revObs with
  | zero =>
    intro ev hev
    simp [runSimdObsAux, outcomeObs, hev]
  | succ fuel' ih =>
    intro ev hev
    unfold runSimdObsAux
    cases stepSimdObs m st with
    | cont st' evs =>
      exact ih st' (evs.reverse ++ revObs) ev (List.mem_append_right _ hev)
    | halt vals mem cost evs =>
      simp [outcomeObs, hev]
    | trap kind mem cost evs =>
      simp [outcomeObs, hev]

/-- Multi-step write confinement for `runSimdObsAux`. -/
theorem runSimdObsAux_write_confinement {W : Nat} (L : L3RegionLayout W) (i : Fin W)
    (m : WasmSimdModule) (fuel : Nat) (st : ExecStateSimd) (revObs : List WasmSimdObsEvent)
    (hsafe : WorkerAccessSafe L i (outcomeObs (runSimdObsAux m fuel st revObs))) :
    (outcomeMem (runSimdObsAux m fuel st revObs)).pages = st.mem.pages ∧
    (outcomeMem (runSimdObsAux m fuel st revObs)).bytes.size = st.mem.bytes.size ∧
    ∀ addr, ¬ WorkerWriteDomain L i addr →
      (outcomeMem (runSimdObsAux m fuel st revObs)).bytes.getD addr 0 = st.mem.bytes.getD addr 0 := by
  induction fuel generalizing st revObs with
  | zero =>
    exact ⟨rfl, rfl, fun _ _ => rfl⟩
  | succ fuel' ih =>
    unfold runSimdObsAux at hsafe ⊢
    cases hst : stepSimdObs m st with
    | cont st' evs =>
      rw [hst] at hsafe
      have hStepSafe : ∀ ev ∈ stepObs (stepSimdObs m st), ObsEventAccessSafe L i ev := by
        intro ev hev
        rw [hst] at hev
        have hmem : ev ∈ evs.reverse ++ revObs := List.mem_append_left _ (List.mem_reverse.mpr hev)
        exact hsafe ev (mem_revObs_of_runSimdObsAux m fuel' st' (evs.reverse ++ revObs) ev hmem)
      have h1 := stepSimdObs_write_confinement L i m st hStepSafe
      rw [hst] at h1
      have h2 := ih st' (evs.reverse ++ revObs) hsafe
      exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1,
             fun addr hnw => (h2.2.2 addr hnw).trans (h1.2.2 addr hnw)⟩
    | halt vals mem cost evs =>
      rw [hst] at hsafe
      have hStepSafe : ∀ ev ∈ stepObs (stepSimdObs m st), ObsEventAccessSafe L i ev := by
        intro ev hev
        rw [hst] at hev
        simp only [stepObs] at hev
        exact hsafe ev (by simp [outcomeObs, hev])
      have h1 := stepSimdObs_write_confinement L i m st hStepSafe
      rw [hst] at h1
      exact h1
    | trap kind mem cost evs =>
      rw [hst] at hsafe
      have hStepSafe : ∀ ev ∈ stepObs (stepSimdObs m st), ObsEventAccessSafe L i ev := by
        intro ev hev
        rw [hst] at hev
        simp only [stepObs] at hev
        exact hsafe ev (by simp [outcomeObs, hev])
      have h1 := stepSimdObs_write_confinement L i m st hStepSafe
      rw [hst] at h1
      exact h1

/-- Multi-step noninterference for `runSimdObsAux`. -/
theorem runSimdObsAux_noninterference {W : Nat} (L : L3RegionLayout W) (i : Fin W)
    (m : WasmSimdModule) (fuel : Nat) (st1 st2 : ExecStateSimd) (revObs : List WasmSimdObsEvent)
    (hcost : st1.cost = st2.cost)
    (hframes : st1.frames = st2.frames)
    (hag : MemAgreeOn (WorkerReadDomain L i) st1.mem st2.mem)
    (hsafe : WorkerAccessSafe L i (outcomeObs (runSimdObsAux m fuel st1 revObs))) :
    ExecOutcomeRel (WorkerReadDomain L i)
      (runSimdObsAux m fuel st1 revObs)
      (runSimdObsAux m fuel st2 revObs) := by
  induction fuel generalizing st1 st2 revObs with
  | zero =>
    exact ⟨hcost, rfl, hag⟩
  | succ fuel' ih =>
    unfold runSimdObsAux at hsafe ⊢
    cases hst1 : stepSimdObs m st1 with
    | cont st1' evs1 =>
      rw [hst1] at hsafe
      have hStepSafe : ∀ ev ∈ stepObs (stepSimdObs m st1), ObsEventAccessSafe L i ev := by
        intro ev hev
        rw [hst1] at hev
        have hmem : ev ∈ evs1.reverse ++ revObs := List.mem_append_left _ (List.mem_reverse.mpr hev)
        exact hsafe ev (mem_revObs_of_runSimdObsAux m fuel' st1' (evs1.reverse ++ revObs) ev hmem)
      have hrel := stepSimdObs_noninterference L i m st1 st2 hcost hframes hag hStepSafe
      rw [hst1] at hrel
      cases hst2 : stepSimdObs m st2 with
      | cont st2' evs2 =>
        rw [hst2] at hrel
        rcases hrel with ⟨hc', hf', hevs, hag'⟩
        subst hevs
        exact ih st1' st2' (evs1.reverse ++ revObs) hc' hf' hag' hsafe
      | halt _ _ _ _ => rw [hst2] at hrel; exact False.elim hrel
      | trap _ _ _ _ => rw [hst2] at hrel; exact False.elim hrel
    | halt v1 m1 c1 evs1 =>
      rw [hst1] at hsafe
      have hStepSafe : ∀ ev ∈ stepObs (stepSimdObs m st1), ObsEventAccessSafe L i ev := by
        intro ev hev
        rw [hst1] at hev
        simp only [stepObs] at hev
        exact hsafe ev (by simp [outcomeObs, hev])
      have hrel := stepSimdObs_noninterference L i m st1 st2 hcost hframes hag hStepSafe
      rw [hst1] at hrel
      cases hst2 : stepSimdObs m st2 with
      | cont _ _ => rw [hst2] at hrel; exact False.elim hrel
      | halt v2 m2 c2 evs2 =>
        rw [hst2] at hrel
        rcases hrel with ⟨hv, hc, hevs, hag'⟩
        subst hv; subst hc; subst hevs
        exact ⟨rfl, rfl, rfl, hag'⟩
      | trap _ _ _ _ => rw [hst2] at hrel; exact False.elim hrel
    | trap k1 m1 c1 evs1 =>
      rw [hst1] at hsafe
      have hStepSafe : ∀ ev ∈ stepObs (stepSimdObs m st1), ObsEventAccessSafe L i ev := by
        intro ev hev
        rw [hst1] at hev
        simp only [stepObs] at hev
        exact hsafe ev (by simp [outcomeObs, hev])
      have hrel := stepSimdObs_noninterference L i m st1 st2 hcost hframes hag hStepSafe
      rw [hst1] at hrel
      cases hst2 : stepSimdObs m st2 with
      | cont _ _ => rw [hst2] at hrel; exact False.elim hrel
      | halt _ _ _ _ => rw [hst2] at hrel; exact False.elim hrel
      | trap k2 m2 c2 evs2 =>
        rw [hst2] at hrel
        rcases hrel with ⟨hk, hc, hevs, hag'⟩
        subst hk; subst hc; subst hevs
        exact ⟨rfl, rfl, rfl, hag'⟩

/-! ## 6. Core Level 3 Soundness Theorems -/

/-- Execute a `SharedRegionModule` worker entry point using `WasmSimd.execSimdModuleObs`. -/
def execL3WorkerObs (m : SharedRegionModule) (entry : String) (args : List Val)
    (mem : WasmMem) (fuel : Nat) : ExecOutcomeSimdObs :=
  execSimdModuleObs m.toExecModule entry args mem fuel

private theorem initExecStateSimd_mem (m : WasmSimdModule) (fidx : Nat) (args : List Val)
    (mem : WasmMem) (st0 : ExecStateSimd)
    (h : initExecStateSimd m fidx args mem = some st0) : st0.mem = mem := by
  unfold initExecStateSimd at h
  cases hft : funcTypeOfSimd? m fidx with
  | none => simp [hft] at h
  | some fty =>
    simp only [hft] at h
    cases hcd : m.codes[fidx]? with
    | none => simp [hcd] at h
    | some fb =>
      simp only [hcd] at h
      by_cases hok : (fty.isHostAbiScalar && (args.map (fun v => ValTypeSimd.ofScalar v.typeOf) == fty.params)) = true
      · simp only [hok, ↓reduceIte, Option.some.injEq] at h
        rw [← h]
      · simp [hok] at h

/-- Single-worker write confinement on `execL3WorkerObs`. -/
theorem execL3WorkerObs_write_confinement {W : Nat} (L : L3RegionLayout W) (i : Fin W)
    (m : SharedRegionModule) (entry : String) (args : List Val)
    (mem : WasmMem) (fuel : Nat)
    (hsafe : WorkerAccessSafe L i (outcomeObs (execL3WorkerObs m entry args mem fuel))) :
    (outcomeMem (execL3WorkerObs m entry args mem fuel)).pages = mem.pages ∧
    (outcomeMem (execL3WorkerObs m entry args mem fuel)).bytes.size = mem.bytes.size ∧
    ∀ addr, ¬ WorkerWriteDomain L i addr →
      (outcomeMem (execL3WorkerObs m entry args mem fuel)).bytes.getD addr 0 = mem.bytes.getD addr 0 := by
  unfold execL3WorkerObs execSimdModuleObs at hsafe ⊢
  cases hf : findExportedFuncSimd m.toExecModule entry with
  | none => simp [outcomeMem]
  | some fidx =>
    simp only [hf] at hsafe ⊢
    cases hinit : initExecStateSimd m.toExecModule fidx args mem with
    | none => simp [outcomeMem]
    | some st0 =>
      simp only [hinit] at hsafe ⊢
      have hmem0 := initExecStateSimd_mem m.toExecModule fidx args mem st0 hinit
      have hc := runSimdObsAux_write_confinement L i m.toExecModule fuel st0 [] hsafe
      rw [hmem0] at hc
      exact hc

/-- **Theorem 1 (`l3_input_immutability_single`)**:
    Under `L3LayoutValid L` and `WorkerAccessSafe L i`, every byte in `L.inputRegion`
    is strictly unchanged after worker `i` executes! -/
theorem l3_input_immutability_single {W : Nat} (L : L3RegionLayout W) (hv : L3LayoutValid L)
    (i : Fin W) (m : SharedRegionModule) (entry : String) (args : List Val)
    (mem : WasmMem) (fuel : Nat)
    (hsafe : WorkerAccessSafe L i (outcomeObs (execL3WorkerObs m entry args mem fuel))) :
    MemAgreeOn (fun addr => L.inputRegion.contains addr)
      (outcomeMem (execL3WorkerObs m entry args mem fuel)) mem := by
  have ⟨hp, hsz, hout⟩ := execL3WorkerObs_write_confinement L i m entry args mem fuel hsafe
  exact ⟨hp, hsz, fun addr hin => hout addr (fun hw => writeDomain_disjoint_input hv i hw hin)⟩

/-- **Theorem 2 (`l3_worker_noninterference`)**:
    Worker `i`'s execution outcome, output slice `outputRegion i`, cost, and observation
    trace depend ONLY on `inputRegion ∪ outputRegion i ∪ scratchRegion i` — completely
    invariant to arbitrary mutations in peer regions `outputRegion j` / `scratchRegion j`
    (`j ≠ i`) or padding bytes! -/
theorem l3_worker_noninterference {W : Nat} (L : L3RegionLayout W) (i : Fin W)
    (m : SharedRegionModule) (entry : String) (args : List Val)
    (mem1 mem2 : WasmMem) (fuel : Nat)
    (hag : MemAgreeOn (WorkerReadDomain L i) mem1 mem2)
    (hsafe : WorkerAccessSafe L i (outcomeObs (execL3WorkerObs m entry args mem1 fuel))) :
    ExecOutcomeRel (WorkerReadDomain L i)
      (execL3WorkerObs m entry args mem1 fuel)
      (execL3WorkerObs m entry args mem2 fuel) ∧
    outcomeObs (execL3WorkerObs m entry args mem1 fuel) =
      outcomeObs (execL3WorkerObs m entry args mem2 fuel) ∧
    WorkerAccessSafe L i (outcomeObs (execL3WorkerObs m entry args mem2 fuel)) ∧
    MemAgreeOn (fun addr => (L.outputRegion i).contains addr)
      (outcomeMem (execL3WorkerObs m entry args mem1 fuel))
      (outcomeMem (execL3WorkerObs m entry args mem2 fuel)) := by
  have hrel : ExecOutcomeRel (WorkerReadDomain L i)
      (execL3WorkerObs m entry args mem1 fuel)
      (execL3WorkerObs m entry args mem2 fuel) := by
    unfold execL3WorkerObs execSimdModuleObs at hsafe ⊢
    cases hf : findExportedFuncSimd m.toExecModule entry with
    | none => exact ⟨rfl, rfl, rfl, hag⟩
    | some fidx =>
      simp only [hf] at hsafe ⊢
      unfold initExecStateSimd at hsafe ⊢
      cases hft : funcTypeOfSimd? m.toExecModule fidx with
      | none => exact ⟨rfl, rfl, rfl, hag⟩
      | some fty =>
        simp only [hft] at hsafe ⊢
        cases hcd : m.toExecModule.codes[fidx]? with
        | none => exact ⟨rfl, rfl, rfl, hag⟩
        | some fb =>
          simp only [hcd] at hsafe ⊢
          by_cases hok : (fty.isHostAbiScalar && (args.map (fun v => ValTypeSimd.ofScalar v.typeOf) == fty.params)) = true
          · simp only [hok, ↓reduceIte] at hsafe ⊢
            exact runSimdObsAux_noninterference L i m.toExecModule fuel _ _ [] rfl rfl hag hsafe
          · simp only [hok]
            exact ⟨rfl, rfl, rfl, hag⟩
  have hobsEq : outcomeObs (execL3WorkerObs m entry args mem1 fuel) =
      outcomeObs (execL3WorkerObs m entry args mem2 fuel) := by
    cases h1 : execL3WorkerObs m entry args mem1 fuel <;>
      cases h2 : execL3WorkerObs m entry args mem2 fuel <;>
      simp [h1, h2, ExecOutcomeRel, outcomeObs] at hrel ⊢
    · exact hrel.2.2.1
    · exact hrel.2.2.1
    · exact hrel.2.1
  have hmemAg : MemAgreeOn (WorkerReadDomain L i)
      (outcomeMem (execL3WorkerObs m entry args mem1 fuel))
      (outcomeMem (execL3WorkerObs m entry args mem2 fuel)) := by
    cases h1 : execL3WorkerObs m entry args mem1 fuel <;>
      cases h2 : execL3WorkerObs m entry args mem2 fuel <;>
      simp [h1, h2, ExecOutcomeRel, outcomeMem] at hrel ⊢
    · exact hrel.2.2.2
    · exact hrel.2.2.2
    · exact hrel.2.2
  refine ⟨hrel, hobsEq, ?_, hmemAg.mono (fun _ ho => Or.inr (Or.inl ho))⟩
  rw [← hobsEq]
  exact hsafe

/-! ### 6.1 Fine-Grained Concurrent Interleaving & Coarse-Grained Schedule Independence -/

/-- Specification of worker `i`'s invocation inside an `L3RegionLayout W`. -/
structure L3WorkerJob where
  mod   : SharedRegionModule
  entry : String
  args  : List Val
  fuel  : Nat
  deriving BEq, Repr

/-- Per-worker local control/status state (independent of shared linear memory). -/
inductive L3WorkerCtrl where
  | running (cost : WasmSimdCostVec) (frames : List CallFrameSimd) (revObs : List WasmSimdObsEvent)
  | halted (vals : List ValSimd) (cost : WasmSimdCostVec) (revObs : List WasmSimdObsEvent)
  | trapped (kind : TrapKind) (cost : WasmSimdCostVec) (revObs : List WasmSimdObsEvent)
  deriving BEq, Repr

def L3WorkerCtrl.init (job : L3WorkerJob) (mem0 : WasmMem) : L3WorkerCtrl :=
  match findExportedFuncSimd job.mod.toExecModule job.entry with
  | none => .trapped .invalidState WasmSimdCostVec.zero [.trap .invalidState]
  | some fidx =>
    match initExecStateSimd job.mod.toExecModule fidx job.args mem0 with
    | none => .trapped .invalidState WasmSimdCostVec.zero [.trap .invalidState]
    | some st0 => .running st0.cost st0.frames []

def L3WorkerCtrl.toOutcome (c : L3WorkerCtrl) (mem : WasmMem) : ExecOutcomeSimdObs :=
  match c with
  | .running cost _ revObs      => .outOfFuel mem cost revObs.reverse
  | .halted vals cost revObs    => .ok vals mem cost revObs.reverse
  | .trapped kind cost revObs   => .trap kind mem cost revObs.reverse

/-- Single small-step advance of a worker's control state on `mem`. -/
def stepWorkerCtrl (m : WasmSimdModule) (c : L3WorkerCtrl) (mem : WasmMem) :
    L3WorkerCtrl × WasmMem :=
  match c with
  | .running cost frames revObs =>
    match stepSimdObs m { mem := mem, cost := cost, frames := frames } with
    | .cont st' evs           => (.running st'.cost st'.frames (evs.reverse ++ revObs), st'.mem)
    | .halt vals mem' c' evs  => (.halted vals c' (evs.reverse ++ revObs), mem')
    | .trap kind mem' c' evs  => (.trapped kind c' (evs.reverse ++ revObs), mem')
  | .halted vals cost revObs  => (.halted vals cost revObs, mem)
  | .trapped kind cost revObs => (.trapped kind cost revObs, mem)

/-- Run a single worker in isolation for `k` steps on private memory `mem`. -/
def runWorkerCtrlIsolated (m : WasmSimdModule) :
    Nat → L3WorkerCtrl → WasmMem → L3WorkerCtrl × WasmMem
  | 0, c, mem     => (c, mem)
  | k + 1, c, mem =>
    let (c', mem') := stepWorkerCtrl m c mem
    runWorkerCtrlIsolated m k c' mem'

/-- Equivalence between `runWorkerCtrlIsolated` and `execL3WorkerObs`. -/
private theorem runWorkerCtrlIsolated_eq_runSimdObsAux (m : WasmSimdModule) (fuel : Nat)
    (cost : WasmSimdCostVec) (frames : List CallFrameSimd) (revObs : List WasmSimdObsEvent)
    (mem : WasmMem) :
    let (c', mem') := runWorkerCtrlIsolated m fuel (.running cost frames revObs) mem
    c'.toOutcome mem' = runSimdObsAux m fuel { mem := mem, cost := cost, frames := frames } revObs := by
  induction fuel generalizing cost frames revObs mem with
  | zero => rfl
  | succ fuel' ih =>
    unfold runWorkerCtrlIsolated stepWorkerCtrl runSimdObsAux
    cases hst : stepSimdObs m { mem := mem, cost := cost, frames := frames } with
    | cont st' evs =>
      simp only [hst]
      exact ih st'.cost st'.frames (evs.reverse ++ revObs) st'.mem
    | halt vals mem' c' evs =>
      have hhalt : ∀ n, runWorkerCtrlIsolated m n (.halted vals c' (evs.reverse ++ revObs)) mem' =
          (.halted vals c' (evs.reverse ++ revObs), mem') := by
        intro n; induction n with | zero => rfl | succ n' ihn => simp [runWorkerCtrlIsolated, stepWorkerCtrl, ihn]
      simp [hst, hhalt, L3WorkerCtrl.toOutcome]
    | trap kind mem' c' evs =>
      have htrap : ∀ n, runWorkerCtrlIsolated m n (.trapped kind c' (evs.reverse ++ revObs)) mem' =
          (.trapped kind c' (evs.reverse ++ revObs), mem') := by
        intro n; induction n with | zero => rfl | succ n' ihn => simp [runWorkerCtrlIsolated, stepWorkerCtrl, ihn]
      simp [hst, htrap, L3WorkerCtrl.toOutcome]

theorem runWorkerCtrlIsolated_init_eq_execL3WorkerObs (job : L3WorkerJob) (mem0 : WasmMem) :
    let (c', mem') := runWorkerCtrlIsolated job.mod.toExecModule job.fuel (L3WorkerCtrl.init job mem0) mem0
    c'.toOutcome mem' = execL3WorkerObs job.mod job.entry job.args mem0 job.fuel := by
  unfold L3WorkerCtrl.init execL3WorkerObs execSimdModuleObs
  cases hf : findExportedFuncSimd job.mod.toExecModule job.entry with
  | none =>
    have htrap : ∀ n, runWorkerCtrlIsolated job.mod.toExecModule n
        (.trapped .invalidState WasmSimdCostVec.zero [.trap .invalidState]) mem0 =
        (.trapped .invalidState WasmSimdCostVec.zero [.trap .invalidState], mem0) := by
      intro n; induction n with | zero => rfl | succ n' ihn => simp [runWorkerCtrlIsolated, stepWorkerCtrl, ihn]
    simp [htrap, L3WorkerCtrl.toOutcome]
  | some fidx =>
    dsimp only
    cases hinit : initExecStateSimd job.mod.toExecModule fidx job.args mem0 with
    | none =>
      have htrap : ∀ n, runWorkerCtrlIsolated job.mod.toExecModule n
          (.trapped .invalidState WasmSimdCostVec.zero [.trap .invalidState]) mem0 =
          (.trapped .invalidState WasmSimdCostVec.zero [.trap .invalidState], mem0) := by
        intro n; induction n with | zero => rfl | succ n' ihn => simp [runWorkerCtrlIsolated, stepWorkerCtrl, ihn]
      simp [htrap, L3WorkerCtrl.toOutcome]
    | some st0 =>
      dsimp only
      have hmem0 := initExecStateSimd_mem job.mod.toExecModule fidx job.args mem0 st0 hinit
      have h := runWorkerCtrlIsolated_eq_runSimdObsAux job.mod.toExecModule job.fuel
        st0.cost st0.frames [] mem0
      have hstEq : ({ mem := mem0, cost := st0.cost, frames := st0.frames } : ExecStateSimd) = st0 := by
        cases st0; simp_all
      simpa [runSimdObs, hstEq] using h

/-- Multi-worker concurrent state sharing ONE `sharedMem : WasmMem`. -/
structure L3ConcurrentState (W : Nat) where
  sharedMem : WasmMem
  ctrls     : Fin W → L3WorkerCtrl

def L3ConcurrentState.init {W : Nat} (jobs : Fin W → L3WorkerJob) (mem0 : WasmMem) :
    L3ConcurrentState W :=
  { sharedMem := mem0
    ctrls     := fun i => L3WorkerCtrl.init (jobs i) mem0 }

/-- Execute one fine-grained interleaved scheduler step: worker `i` takes 1 Wasm step on `sharedMem`. -/
def stepConcurrent {W : Nat} (jobs : Fin W → L3WorkerJob) (st : L3ConcurrentState W) (i : Fin W) :
    L3ConcurrentState W :=
  let (c', mem') := stepWorkerCtrl (jobs i).mod.toExecModule (st.ctrls i) st.sharedMem
  { sharedMem := mem'
    ctrls     := fun k => if k = i then c' else st.ctrls k }

/-- Execute an arbitrary fine-grained interleaved schedule `sched : List (Fin W)` of single steps! -/
def runConcurrent {W : Nat} (jobs : Fin W → L3WorkerJob) (st : L3ConcurrentState W)
    (sched : List (Fin W)) : L3ConcurrentState W :=
  sched.foldl (stepConcurrent jobs) st

/-- Helper: every observation event emitted at step `k < fuel` appears in the full `fuel`-step trace! -/
private theorem step_obs_mem_full_trace (m : WasmSimdModule) (k fuel : Nat) (hk : k < fuel)
    (c0 : L3WorkerCtrl) (mem0 : WasmMem) :
    let (ck, memk) := runWorkerCtrlIsolated m k c0 mem0
    let (cf, memf) := runWorkerCtrlIsolated m fuel c0 mem0
    match ck with
    | .running cost frames _ =>
      ∀ ev ∈ stepObs (stepSimdObs m { mem := memk, cost := cost, frames := frames }),
        ev ∈ outcomeObs (cf.toOutcome memf)
    | _ => True := by
  induction k generalizing fuel c0 mem0 with
  | zero =>
    cases fuel with
    | zero => omega
    | succ fuel' =>
      cases c0 with
      | halted _ _ _ | trapped _ _ _ => trivial
      | running cost frames revObs =>
        dsimp only [runWorkerCtrlIsolated]
        intro ev hev
        have heq := runWorkerCtrlIsolated_eq_runSimdObsAux m (fuel' + 1) cost frames revObs mem0
        dsimp only [runWorkerCtrlIsolated] at heq
        rw [heq]
        unfold runSimdObsAux
        cases hst : stepSimdObs m { mem := mem0, cost := cost, frames := frames } with
        | cont st' evs =>
          rw [hst] at hev
          simp only [stepObs] at hev
          have hmem : ev ∈ evs.reverse ++ revObs := List.mem_append_left _ (List.mem_reverse.mpr hev)
          exact mem_revObs_of_runSimdObsAux m fuel' st' (evs.reverse ++ revObs) ev hmem
        | halt vals mem' c' evs =>
          rw [hst] at hev
          simp only [stepObs] at hev
          simp [outcomeObs, hev]
        | trap kind mem' c' evs =>
          rw [hst] at hev
          simp only [stepObs] at hev
          simp [outcomeObs, hev]
  | succ k' ih =>
    cases fuel with
    | zero => omega
    | succ fuel' =>
      unfold runWorkerCtrlIsolated
      exact ih fuel' (by omega) (stepWorkerCtrl m c0 mem0).1 (stepWorkerCtrl m c0 mem0).2

/-- Step count of worker `i` in an interleaved schedule `sched`. -/
def schedSteps {W : Nat} (sched : List (Fin W)) (i : Fin W) : Nat :=
  sched.count i

/-- Snoc induction principle on lists (`[]` and `pref ++ [w]`). -/
private theorem list_snoc_ind {α : Type} {P : List α → Prop}
    (hnil : P []) (hsnoc : ∀ pref w, P pref → P (pref ++ [w])) : ∀ l, P l := by
  intro l
  have hrev : ∀ (r : List α), P r.reverse := by
    intro r
    induction r with
    | nil => exact hnil
    | cons x xs ih =>
      rw [List.reverse_cons]
      exact hsnoc xs.reverse x ih
  simpa [List.reverse_reverse] using hrev l.reverse

/-- Core Concurrent-to-Private Simulation Theorem (`l3_concurrent_simulates_private_copies`):
    For ANY fine-grained interleaved schedule `sched : List (Fin W)` where every worker `i`
    takes `schedSteps sched i ≤ (jobs i).fuel` steps, under `L3LayoutValid L` and
    `WorkerAccessSafe L i` for every worker `i`'s isolated run on `mem0`:
    1. Every worker `i`'s concurrent control state `ctrls i` is IDENTICAL to its private-copy
       isolated state after `schedSteps sched i` steps;
    2. `sharedMem` agrees with `mem0` on `inputRegion` and on every unowned byte;
    3. `sharedMem` agrees with worker `i`'s private-copy memory on `WorkerReadDomain L i`
       (in particular on `outputRegion i` and `scratchRegion i`)! -/
theorem l3_concurrent_simulates_private_copies {W : Nat} (L : L3RegionLayout W)
    (hv : L3LayoutValid L) (jobs : Fin W → L3WorkerJob) (mem0 : WasmMem)
    (hsafe : ∀ i : Fin W,
      WorkerAccessSafe L i (outcomeObs (execL3WorkerObs (jobs i).mod (jobs i).entry (jobs i).args mem0 (jobs i).fuel)))
    (sched : List (Fin W))
    (hsteps : ∀ i : Fin W, schedSteps sched i ≤ (jobs i).fuel) :
    let st := runConcurrent jobs (L3ConcurrentState.init jobs mem0) sched
    st.sharedMem.pages = mem0.pages ∧
    st.sharedMem.bytes.size = mem0.bytes.size ∧
    (∀ i : Fin W,
      let iso := runWorkerCtrlIsolated (jobs i).mod.toExecModule (schedSteps sched i)
        (L3WorkerCtrl.init (jobs i) mem0) mem0
      st.ctrls i = iso.1 ∧
      MemAgreeOn (WorkerReadDomain L i) iso.2 st.sharedMem) ∧
    (∀ addr, (∀ i : Fin W, ¬ WorkerWriteDomain L i addr) →
      st.sharedMem.bytes.getD addr 0 = mem0.bytes.getD addr 0) := by
  induction sched using list_snoc_ind with
  | hnil =>
    refine ⟨rfl, rfl, fun i => ⟨rfl, MemAgreeOn.refl _ _⟩, fun _ _ => rfl⟩
  | hsnoc pref w ih =>
    have hprefSteps : ∀ i : Fin W, schedSteps pref i ≤ (jobs i).fuel := by
      intro i
      have hi := hsteps i
      unfold schedSteps at hi ⊢
      simp [List.count_append] at hi
      omega
    have hwLt : schedSteps pref w < (jobs w).fuel := by
      have hw := hsteps w
      unfold schedSteps at hw ⊢
      simp [List.count_append] at hw
      omega
    obtain ⟨hpg, hsz, hworkers, hunowned⟩ := ih hprefSteps
    have hrunEq : runConcurrent jobs (L3ConcurrentState.init jobs mem0) (pref ++ [w]) =
        stepConcurrent jobs (runConcurrent jobs (L3ConcurrentState.init jobs mem0) pref) w := by
      simp [runConcurrent, List.foldl_append]
    rw [hrunEq]
    let stPrev := runConcurrent jobs (L3ConcurrentState.init jobs mem0) pref
    have ⟨hctrlW, hagW⟩ := hworkers w
    let isoW := runWorkerCtrlIsolated (jobs w).mod.toExecModule (schedSteps pref w)
      (L3WorkerCtrl.init (jobs w) mem0) mem0
    have hcountEq : ∀ i : Fin W,
        schedSteps (pref ++ [w]) i = if i = w then schedSteps pref w + 1 else schedSteps pref i := by
      intro i
      unfold schedSteps
      by_cases hiw : i = w
      · subst hiw; simp [List.count_append]
      · simp [hiw, List.count_append, Ne.symm hiw]
    have hisoSucc : ∀ m n c mem,
        runWorkerCtrlIsolated m (n + 1) c mem =
        stepWorkerCtrl m (runWorkerCtrlIsolated m n c mem).1 (runWorkerCtrlIsolated m n c mem).2 := by
      intro m n c mem
      induction n generalizing c mem with
      | zero => rfl
      | succ n' ihn =>
        unfold runWorkerCtrlIsolated
        exact ihn _ _
    unfold stepConcurrent
    rw [hctrlW]
    cases hcW : isoW.1 with
    | halted vals cost revObs =>
      simp only [stepWorkerCtrl]
      refine ⟨hpg, hsz, fun i => ?_, hunowned⟩
      rw [hcountEq i]
      by_cases hiw : i = w
      · subst hiw
        simp only [↓reduceIte]
        rw [hisoSucc]
        change (L3WorkerCtrl.halted vals cost revObs) = (stepWorkerCtrl _ isoW.1 isoW.2).1 ∧
          MemAgreeOn (WorkerReadDomain L i) (stepWorkerCtrl _ isoW.1 isoW.2).2 stPrev.sharedMem
        rw [hcW]
        exact ⟨rfl, hagW⟩
      · simp only [hiw, ↓reduceIte]
        exact hworkers i
    | trapped kind cost revObs =>
      simp only [stepWorkerCtrl]
      refine ⟨hpg, hsz, fun i => ?_, hunowned⟩
      rw [hcountEq i]
      by_cases hiw : i = w
      · subst hiw
        simp only [↓reduceIte]
        rw [hisoSucc]
        change (L3WorkerCtrl.trapped kind cost revObs) = (stepWorkerCtrl _ isoW.1 isoW.2).1 ∧
          MemAgreeOn (WorkerReadDomain L i) (stepWorkerCtrl _ isoW.1 isoW.2).2 stPrev.sharedMem
        rw [hcW]
        exact ⟨rfl, hagW⟩
      · simp only [hiw, ↓reduceIte]
        exact hworkers i
    | running cost frames revObs =>
      have hStepSafeIso : ∀ ev ∈ stepObs (stepSimdObs (jobs w).mod.toExecModule
          { mem := isoW.2, cost := cost, frames := frames }),
          ObsEventAccessSafe L w ev := by
        intro ev hev
        have hmemFull := step_obs_mem_full_trace (jobs w).mod.toExecModule (schedSteps pref w)
          (jobs w).fuel hwLt (L3WorkerCtrl.init (jobs w) mem0) mem0
        dsimp only at hmemFull
        change (match isoW.1 with | .running c f _ => _ | _ => True) at hmemFull
        rw [hcW] at hmemFull
        have hfullEq := runWorkerCtrlIsolated_init_eq_execL3WorkerObs (jobs w) mem0
        dsimp only at hfullEq
        have hevIn : ev ∈ outcomeObs (execL3WorkerObs (jobs w).mod (jobs w).entry (jobs w).args mem0 (jobs w).fuel) := by
          rw [← hfullEq]
          exact hmemFull ev hev
        exact hsafe w ev hevIn
      have hni := stepSimdObs_noninterference L w (jobs w).mod.toExecModule
        { mem := isoW.2, cost := cost, frames := frames }
        { mem := stPrev.sharedMem, cost := cost, frames := frames }
        rfl rfl hagW hStepSafeIso
      have hObsEq : stepObs (stepSimdObs (jobs w).mod.toExecModule
            { mem := isoW.2, cost := cost, frames := frames }) =
          stepObs (stepSimdObs (jobs w).mod.toExecModule
            { mem := stPrev.sharedMem, cost := cost, frames := frames }) := by
        cases h1 : stepSimdObs (jobs w).mod.toExecModule { mem := isoW.2, cost := cost, frames := frames } <;>
          cases h2 : stepSimdObs (jobs w).mod.toExecModule { mem := stPrev.sharedMem, cost := cost, frames := frames } <;>
          simp [h1, h2, StepOutcomeRel, stepObs] at hni ⊢
        · exact hni.2.2.1
        · exact hni.2.2.1
        · exact hni.2.2.1
      have hStepSafeShared : ∀ ev ∈ stepObs (stepSimdObs (jobs w).mod.toExecModule
          { mem := stPrev.sharedMem, cost := cost, frames := frames }),
          ObsEventAccessSafe L w ev := by
        rw [← hObsEq]; exact hStepSafeIso
      have hconf := stepSimdObs_write_confinement L w (jobs w).mod.toExecModule
        { mem := stPrev.sharedMem, cost := cost, frames := frames } hStepSafeShared
      unfold stepWorkerCtrl
      cases h1 : stepSimdObs (jobs w).mod.toExecModule { mem := isoW.2, cost := cost, frames := frames } <;>
        cases h2 : stepSimdObs (jobs w).mod.toExecModule { mem := stPrev.sharedMem, cost := cost, frames := frames }
      all_goals (
        rw [h1, h2] at hni
        first
        | exact False.elim hni
        | (rw [h2] at hconf
           simp only [stepMem] at hconf
           rcases hconf with ⟨hpg', hsz', hout'⟩
           change _ ∧ _ ∧ _ ∧ _
           dsimp only [stPrev] at h2 ⊢
           rw [h2]))
      · -- cont / cont
        rcases hni with ⟨hc', hf', hevs', hag'⟩
        refine ⟨hpg'.trans hpg, hsz'.trans hsz, fun i => ?_, fun addr hnw => (hout' addr (hnw w)).trans (hunowned addr hnw)⟩
        rw [hcountEq i]
        by_cases hiw : i = w
        · subst hiw
          simp only [↓reduceIte]
          rw [hisoSucc]
          change _ = (stepWorkerCtrl _ isoW.1 isoW.2).1 ∧
                 MemAgreeOn (WorkerReadDomain L i) (stepWorkerCtrl _ isoW.1 isoW.2).2 _
          rw [hcW]; unfold stepWorkerCtrl; dsimp only [isoW] at h1 ⊢; rw [h1]
          simp [hc', hf', hevs', hag']
        · simp only [hiw, ↓reduceIte]
          obtain ⟨hct, hagI⟩ := hworkers i
          refine ⟨hct, hagI.1.trans hpg'.symm, hagI.2.1.trans hsz'.symm, fun addr hri => ?_⟩
          rw [hout' addr (fun hww => writeDomain_disjoint_peer_readDomain hv (Ne.symm hiw) hww hri)]
          exact hagI.2.2 addr hri
      · -- halt / halt
        rcases hni with ⟨hv', hc', hevs', hag'⟩
        refine ⟨hpg'.trans hpg, hsz'.trans hsz, fun i => ?_, fun addr hnw => (hout' addr (hnw w)).trans (hunowned addr hnw)⟩
        rw [hcountEq i]
        by_cases hiw : i = w
        · subst hiw
          simp only [↓reduceIte]
          rw [hisoSucc]
          change _ = (stepWorkerCtrl _ isoW.1 isoW.2).1 ∧
                 MemAgreeOn (WorkerReadDomain L i) (stepWorkerCtrl _ isoW.1 isoW.2).2 _
          rw [hcW]; unfold stepWorkerCtrl; dsimp only [isoW] at h1 ⊢; rw [h1]
          simp [hv', hc', hevs', hag']
        · simp only [hiw, ↓reduceIte]
          obtain ⟨hct, hagI⟩ := hworkers i
          refine ⟨hct, hagI.1.trans hpg'.symm, hagI.2.1.trans hsz'.symm, fun addr hri => ?_⟩
          rw [hout' addr (fun hww => writeDomain_disjoint_peer_readDomain hv (Ne.symm hiw) hww hri)]
          exact hagI.2.2 addr hri
      · -- trap / trap
        rcases hni with ⟨hk', hc', hevs', hag'⟩
        refine ⟨hpg'.trans hpg, hsz'.trans hsz, fun i => ?_, fun addr hnw => (hout' addr (hnw w)).trans (hunowned addr hnw)⟩
        rw [hcountEq i]
        by_cases hiw : i = w
        · subst hiw
          simp only [↓reduceIte]
          rw [hisoSucc]
          change _ = (stepWorkerCtrl _ isoW.1 isoW.2).1 ∧
                 MemAgreeOn (WorkerReadDomain L i) (stepWorkerCtrl _ isoW.1 isoW.2).2 _
          rw [hcW]; unfold stepWorkerCtrl; dsimp only [isoW] at h1 ⊢; rw [h1]
          simp [hk', hc', hevs', hag']
        · simp only [hiw, ↓reduceIte]
          obtain ⟨hct, hagI⟩ := hworkers i
          refine ⟨hct, hagI.1.trans hpg'.symm, hagI.2.1.trans hsz'.symm, fun addr hri => ?_⟩
          rw [hout' addr (fun hww => writeDomain_disjoint_peer_readDomain hv (Ne.symm hiw) hww hri)]
          exact hagI.2.2 addr hri

/-- **Theorem 3 (`l3_input_immutability`)**:
    Under `L3LayoutValid L` and `WorkerAccessSafe` for all workers, EVERY byte in
    `L.inputRegion` is strictly unchanged after ANY arbitrary interleaved multi-worker
    schedule executes! -/
theorem l3_input_immutability {W : Nat} (L : L3RegionLayout W) (hv : L3LayoutValid L)
    (jobs : Fin W → L3WorkerJob) (mem0 : WasmMem)
    (hsafe : ∀ i : Fin W,
      WorkerAccessSafe L i (outcomeObs (execL3WorkerObs (jobs i).mod (jobs i).entry (jobs i).args mem0 (jobs i).fuel)))
    (sched : List (Fin W))
    (hsteps : ∀ i : Fin W, schedSteps sched i ≤ (jobs i).fuel) :
    let st := runConcurrent jobs (L3ConcurrentState.init jobs mem0) sched
    MemAgreeOn (fun addr => L.inputRegion.contains addr) st.sharedMem mem0 := by
  obtain ⟨hpg, hsz, _, hunowned⟩ := l3_concurrent_simulates_private_copies L hv jobs mem0 hsafe sched hsteps
  exact ⟨hpg, hsz, fun addr hin =>
    hunowned addr (fun i hwi => writeDomain_disjoint_input hv i hwi hin)⟩

/-- Helper: two `WasmMem`s with identical `pages`, `bytes.size`, and identical `getD addr 0`
    for every `addr` are literally EQUAL (`m1 = m2`)! -/
theorem wasmMem_eq_of_bytes_eq {m1 m2 : WasmMem}
    (hpg : m1.pages = m2.pages) (hsz : m1.bytes.size = m2.bytes.size)
    (hbytes : ∀ addr, m1.bytes.getD addr 0 = m2.bytes.getD addr 0) :
    m1 = m2 := by
  cases m1 with
  | mk p1 b1 =>
  cases m2 with
  | mk p2 b2 =>
  dsimp only at hpg hsz hbytes
  subst hpg
  congr 1
  apply Array.ext
  · exact hsz
  · intro idx h1 h2
    have h := hbytes idx
    simpa [Array.getD, h1, h2] using h

/-- **Theorem 4A (`l3_interleaved_schedule_independence`)**:
    For ANY two fine-grained interleaved multi-worker schedules `sched1, sched2 : List (Fin W)`
    where every worker `i` executes its allotted `fuel` steps (or any matching step count
    `schedSteps sched1 i = schedSteps sched2 i ≤ (jobs i).fuel`), the final shared linear memory
    is **BIT-FOR-BIT IDENTICAL** (`st1.sharedMem = st2.sharedMem`) AND every worker `i` reaches
    the exact same control/return/observation state! -/
theorem l3_interleaved_schedule_independence {W : Nat} (L : L3RegionLayout W)
    (hv : L3LayoutValid L) (jobs : Fin W → L3WorkerJob) (mem0 : WasmMem)
    (hsafe : ∀ i : Fin W,
      WorkerAccessSafe L i (outcomeObs (execL3WorkerObs (jobs i).mod (jobs i).entry (jobs i).args mem0 (jobs i).fuel)))
    (sched1 sched2 : List (Fin W))
    (hsteps1 : ∀ i : Fin W, schedSteps sched1 i ≤ (jobs i).fuel)
    (heqSteps : ∀ i : Fin W, schedSteps sched1 i = schedSteps sched2 i) :
    let st1 := runConcurrent jobs (L3ConcurrentState.init jobs mem0) sched1
    let st2 := runConcurrent jobs (L3ConcurrentState.init jobs mem0) sched2
    st1.sharedMem = st2.sharedMem ∧
    (∀ i : Fin W, st1.ctrls i = st2.ctrls i) := by
  have hsteps2 : ∀ i : Fin W, schedSteps sched2 i ≤ (jobs i).fuel := fun i => by
    rw [← heqSteps i]; exact hsteps1 i
  obtain ⟨hpg1, hsz1, hw1, hu1⟩ := l3_concurrent_simulates_private_copies L hv jobs mem0 hsafe sched1 hsteps1
  obtain ⟨hpg2, hsz2, hw2, hu2⟩ := l3_concurrent_simulates_private_copies L hv jobs mem0 hsafe sched2 hsteps2
  constructor
  · apply wasmMem_eq_of_bytes_eq (hpg1.trans hpg2.symm) (hsz1.trans hsz2.symm)
    intro addr
    by_cases hown : ∃ i : Fin W, WorkerWriteDomain L i addr
    · obtain ⟨i, hwi⟩ := hown
      have hri : WorkerReadDomain L i addr := Or.inr hwi
      have ⟨_, hag1⟩ := hw1 i
      have ⟨_, hag2⟩ := hw2 i
      rw [← heqSteps i] at hag2
      exact (hag1.2.2 addr hri).symm.trans (hag2.2.2 addr hri)
    · have hnw : ∀ i : Fin W, ¬ WorkerWriteDomain L i addr := fun i hwi => hown ⟨i, hwi⟩
      exact (hu1 addr hnw).trans (hu2 addr hnw).symm
  · intro i
    have ⟨hc1, _⟩ := hw1 i
    have ⟨hc2, _⟩ := hw2 i
    rw [← heqSteps i] at hc2
    exact hc1.trans hc2.symm

/-- Coarse-grained sequential worker execution along a worker order `order : List (Fin W)`. -/
def runWorkersSequential {W : Nat} (jobs : Fin W → L3WorkerJob) (mem0 : WasmMem)
    (order : List (Fin W)) : WasmMem :=
  order.foldl (fun mem i =>
    outcomeMem (execL3WorkerObs (jobs i).mod (jobs i).entry (jobs i).args mem (jobs i).fuel)) mem0

/-- Expand a coarse-grained worker order `order` into a fine-grained interleaved schedule
    running each worker `i` for `(jobs i).fuel` contiguous steps. -/
def expandOrderToSched {W : Nat} (jobs : Fin W → L3WorkerJob) (order : List (Fin W)) :
    List (Fin W) :=
  order.flatMap (fun i => List.replicate (jobs i).fuel i)

private theorem runConcurrent_replicate_eq_isolated {W : Nat} (jobs : Fin W → L3WorkerJob)
    (st : L3ConcurrentState W) (i : Fin W) (k : Nat) :
    (runConcurrent jobs st (List.replicate k i)).sharedMem =
      (runWorkerCtrlIsolated (jobs i).mod.toExecModule k (st.ctrls i) st.sharedMem).2 ∧
    (∀ j : Fin W, (runConcurrent jobs st (List.replicate k i)).ctrls j =
      if j = i then (runWorkerCtrlIsolated (jobs i).mod.toExecModule k (st.ctrls i) st.sharedMem).1
      else st.ctrls j) := by
  induction k generalizing st with
  | zero =>
    refine ⟨rfl, fun j => ?_⟩
    simp only [List.replicate_zero, runConcurrent, List.foldl_nil, runWorkerCtrlIsolated]
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  | succ k' ih =>
    simp only [List.replicate_succ, runConcurrent, List.foldl_cons]
    have hstep := ih (stepConcurrent jobs st i)
    unfold runWorkerCtrlIsolated
    dsimp only [stepConcurrent] at hstep ⊢
    constructor
    · simpa only [↓reduceIte, runConcurrent] using hstep.1
    · intro j
      have hj := hstep.2 j
      by_cases hji : j = i
      · subst hji; simpa only [↓reduceIte, runConcurrent] using hj
      · simpa only [hji, ↓reduceIte, runConcurrent] using hj

private theorem nodup_count_le_one {α : Type} [BEq α] [LawfulBEq α] {l : List α}
    (hnd : l.Nodup) (x : α) : l.count x ≤ 1 := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    rw [List.nodup_cons] at hnd
    rw [List.count_cons]
    by_cases h : hd = x
    · subst h
      rw [List.count_eq_zero.mpr hnd.1]
      simp
    · have hbeq : (hd == x) = false := beq_false_of_ne h
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact ih hnd.2

private theorem schedSteps_expandOrder {W : Nat} (jobs : Fin W → L3WorkerJob)
    (order : List (Fin W)) (i : Fin W) :
    schedSteps (expandOrderToSched jobs order) i = order.count i * (jobs i).fuel := by
  induction order with
  | nil => simp [schedSteps, expandOrderToSched]
  | cons x xs ih =>
    unfold schedSteps expandOrderToSched at ih ⊢
    simp only [List.flatMap_cons, List.count_append, List.count_replicate, List.count_cons, ih]
    by_cases hxi : x = i
    · subst hxi; simp [Nat.add_mul, Nat.add_comm]
    · have hbeq : (x == i) = false := beq_false_of_ne hxi
      simp [hbeq]

private theorem runWorkersSequential_eq_runConcurrent {W : Nat} (L : L3RegionLayout W)
    (hv : L3LayoutValid L) (jobs : Fin W → L3WorkerJob) (mem0 : WasmMem)
    (hsafe : ∀ i : Fin W,
      WorkerAccessSafe L i (outcomeObs (execL3WorkerObs (jobs i).mod (jobs i).entry (jobs i).args mem0 (jobs i).fuel)))
    (order : List (Fin W)) (hnodup : order.Nodup) :
    runWorkersSequential jobs mem0 order =
      (runConcurrent jobs (L3ConcurrentState.init jobs mem0) (expandOrderToSched jobs order)).sharedMem := by
  induction order using list_snoc_ind with
  | hnil => rfl
  | hsnoc pref w ih =>
    have hndPref : pref.Nodup := (List.nodup_append.mp hnodup).1
    have hwNotIn : w ∉ pref := by
      have hdisj := (List.nodup_append.mp hnodup).2.2
      intro hmem
      exact hdisj w hmem w (List.mem_singleton_self w) rfl
    have hih := ih hndPref
    have hseq : runWorkersSequential jobs mem0 (pref ++ [w]) =
        outcomeMem (execL3WorkerObs (jobs w).mod (jobs w).entry (jobs w).args
          (runWorkersSequential jobs mem0 pref) (jobs w).fuel) := by
      simp [runWorkersSequential, List.foldl_append]
    have hexp : expandOrderToSched jobs (pref ++ [w]) =
        expandOrderToSched jobs pref ++ List.replicate (jobs w).fuel w := by
      simp [expandOrderToSched, List.flatMap_append]
    rw [hseq, hih, hexp]
    have hconc : runConcurrent jobs (L3ConcurrentState.init jobs mem0)
        (expandOrderToSched jobs pref ++ List.replicate (jobs w).fuel w) =
        runConcurrent jobs
          (runConcurrent jobs (L3ConcurrentState.init jobs mem0) (expandOrderToSched jobs pref))
          (List.replicate (jobs w).fuel w) := by
      simp [runConcurrent, List.foldl_append]
    rw [hconc, (runConcurrent_replicate_eq_isolated jobs _ w (jobs w).fuel).1]
    let stPref := runConcurrent jobs (L3ConcurrentState.init jobs mem0) (expandOrderToSched jobs pref)
    have hstepsPref : ∀ i : Fin W, schedSteps (expandOrderToSched jobs pref) i ≤ (jobs i).fuel := by
      intro i
      rw [schedSteps_expandOrder]
      have hcnt : pref.count i ≤ 1 := nodup_count_le_one hndPref i
      have : pref.count i * (jobs i).fuel ≤ 1 * (jobs i).fuel := Nat.mul_le_mul_right _ hcnt
      omega
    have hcntW : schedSteps (expandOrderToSched jobs pref) w = 0 := by
      rw [schedSteps_expandOrder, List.count_eq_zero.mpr hwNotIn]
      simp
    obtain ⟨_, _, hwPref, _⟩ := l3_concurrent_simulates_private_copies L hv jobs mem0 hsafe
      (expandOrderToSched jobs pref) hstepsPref
    have ⟨hctrlW, _⟩ := hwPref w
    rw [hcntW] at hctrlW
    have hinitSame : L3WorkerCtrl.init (jobs w) mem0 = L3WorkerCtrl.init (jobs w) stPref.sharedMem := by
      unfold L3WorkerCtrl.init
      cases hf : findExportedFuncSimd (jobs w).mod.toExecModule (jobs w).entry with
      | none => rfl
      | some fidx =>
        dsimp only
        unfold initExecStateSimd
        cases hft : funcTypeOfSimd? (jobs w).mod.toExecModule fidx with
        | none => rfl
        | some fty =>
          cases hcd : (jobs w).mod.toExecModule.codes[fidx]? with
          | none => rfl
          | some fb =>
            dsimp only
            by_cases hok : (fty.isHostAbiScalar &&
              ((jobs w).args.map (fun v => ValTypeSimd.ofScalar v.typeOf) == fty.params)) = true
            · simp [hok]
            · simp [hok]
    have hiso := runWorkerCtrlIsolated_init_eq_execL3WorkerObs (jobs w) stPref.sharedMem
    dsimp only at hiso
    rw [hctrlW, hinitSame]
    have hfinEq : ∀ (c : L3WorkerCtrl) (m : WasmMem), outcomeMem (c.toOutcome m) = m := by
      intro c m; cases c <;> rfl
    have hmemEq := congrArg outcomeMem hiso
    rw [hfinEq] at hmemEq
    exact hmemEq.symm

/-- **Theorem 4B (`l3_schedule_independence`)**:
    For ANY two complete worker orderings `order1, order2 : List (Fin W)` (every worker
    `i : Fin W` scheduled once, e.g. any two permutations of `List.finRange W`), executing
    the workers on shared memory yields **BIT-FOR-BIT IDENTICAL** final shared memory
    (and identical `inputRegion` and every `outputRegion i`)! -/
theorem l3_schedule_independence {W : Nat} (L : L3RegionLayout W) (hv : L3LayoutValid L)
    (jobs : Fin W → L3WorkerJob) (mem0 : WasmMem)
    (hsafe : ∀ i : Fin W,
      WorkerAccessSafe L i (outcomeObs (execL3WorkerObs (jobs i).mod (jobs i).entry (jobs i).args mem0 (jobs i).fuel)))
    (order1 order2 : List (Fin W))
    (hnd1 : order1.Nodup) (hnd2 : order2.Nodup)
    (hcov1 : ∀ i : Fin W, i ∈ order1) (hcov2 : ∀ i : Fin W, i ∈ order2) :
    runWorkersSequential jobs mem0 order1 = runWorkersSequential jobs mem0 order2 := by
  rw [runWorkersSequential_eq_runConcurrent L hv jobs mem0 hsafe order1 hnd1,
      runWorkersSequential_eq_runConcurrent L hv jobs mem0 hsafe order2 hnd2]
  have hcnt1 : ∀ i : Fin W, order1.count i = 1 := fun i =>
    Nat.le_antisymm (nodup_count_le_one hnd1 i) (List.count_pos_iff.mpr (hcov1 i))
  have hcnt2 : ∀ i : Fin W, order2.count i = 1 := fun i =>
    Nat.le_antisymm (nodup_count_le_one hnd2 i) (List.count_pos_iff.mpr (hcov2 i))
  exact (l3_interleaved_schedule_independence L hv jobs mem0 hsafe
    (expandOrderToSched jobs order1) (expandOrderToSched jobs order2)
    (fun i => by rw [schedSteps_expandOrder, hcnt1 i]; omega)
    (fun i => by rw [schedSteps_expandOrder, schedSteps_expandOrder, hcnt1 i, hcnt2 i])).1

/-! ### 6.2 Join Equivalence to Private-Copy Reference & Serial Matrix Reference -/

/-- Read the exact byte slice `[r.base, r.base + r.len)` from `mem` (excluding padding & scratch). -/
def readRegionBytes (mem : WasmMem) (r : ByteRegion) : List UInt8 :=
  (List.range r.len).map (fun k => mem.bytes.getD (r.base + k) 0)

/-- Gather `[outputRegion 0, ..., outputRegion (W - 1)]` in deterministic worker order
    from a shared memory (strictly excluding padding and scratch regions). -/
def gatherOutputs {W : Nat} (mem : WasmMem) (L : L3RegionLayout W) : List UInt8 :=
  (List.finRange W).flatMap (fun i => readRegionBytes mem (L.outputRegion i))

/-- Gather `[outputRegion 0, ..., outputRegion (W - 1)]` from `W` isolated private-copy
    workers, each running independently on its own private copy of `mem0`. -/
def gatherPrivateCopyOutputs {W : Nat} (L : L3RegionLayout W) (jobs : Fin W → L3WorkerJob)
    (mem0 : WasmMem) : List UInt8 :=
  (List.finRange W).flatMap (fun i =>
    let privMem := outcomeMem (execL3WorkerObs (jobs i).mod (jobs i).entry (jobs i).args mem0 (jobs i).fuel)
    readRegionBytes privMem (L.outputRegion i))

theorem readRegionBytes_eq_of_memAgreeOn {P : Nat → Prop} {m1 m2 : WasmMem} {r : ByteRegion}
    (hag : MemAgreeOn P m1 m2) (hsub : ∀ addr, r.contains addr → P addr) :
    readRegionBytes m1 r = readRegionBytes m2 r := by
  unfold readRegionBytes
  apply List.map_congr_left
  intro k hk
  simp only [List.mem_range] at hk
  exact hag.2.2 (r.base + k) (hsub (r.base + k) ⟨Nat.le_add_right _ _, by omega⟩)

/-- **Theorem 5A (`l3_join_equiv_private_copy`)**:
    Gathering `[outputRegion 0, ..., outputRegion (W - 1)]` from the shared memory after
    ANY complete interleaved multi-worker schedule (or any sequential permutation) produces
    the **EXACT SAME** byte sequence as running `W` isolated private-copy workers and
    gathering each worker's `outputRegion i`! -/
theorem l3_join_equiv_private_copy {W : Nat} (L : L3RegionLayout W) (hv : L3LayoutValid L)
    (jobs : Fin W → L3WorkerJob) (mem0 : WasmMem)
    (hsafe : ∀ i : Fin W,
      WorkerAccessSafe L i (outcomeObs (execL3WorkerObs (jobs i).mod (jobs i).entry (jobs i).args mem0 (jobs i).fuel)))
    (sched : List (Fin W))
    (hdone : ∀ i : Fin W, schedSteps sched i = (jobs i).fuel) :
    let st := runConcurrent jobs (L3ConcurrentState.init jobs mem0) sched
    gatherOutputs st.sharedMem L = gatherPrivateCopyOutputs L jobs mem0 := by
  obtain ⟨_, _, hworkers, _⟩ := l3_concurrent_simulates_private_copies L hv jobs mem0 hsafe sched
    (fun i => by rw [hdone i]; exact Nat.le_refl _)
  unfold gatherOutputs gatherPrivateCopyOutputs
  congr 1
  funext i
  have ⟨_, hagI⟩ := hworkers i
  rw [hdone i] at hagI
  have hiso := runWorkerCtrlIsolated_init_eq_execL3WorkerObs (jobs i) mem0
  dsimp only at hiso
  have hfinEq : ∀ (c : L3WorkerCtrl) (m : WasmMem), outcomeMem (c.toOutcome m) = m := by
    intro c m; cases c <;> rfl
  have hmemEq := congrArg outcomeMem hiso
  rw [hfinEq] at hmemEq
  rw [hmemEq] at hagI
  exact (readRegionBytes_eq_of_memAgreeOn hagI (fun _ ho => Or.inr (Or.inl ho))).symm

/-- Pure serial reference specification for the feature-mask matrix:
    for each host mask `avail[h]` and catalog row `req[j]` in host-major × catalog order,
    outputs `1` iff `(req[j] & avail[h]) == req[j]`, else `0`. -/
def featureMaskByte (avail req : BitVec 32) : UInt8 :=
  if (req &&& avail) == req then 1 else 0

def featureMaskRowRef (avail : BitVec 32) (catalog : List (BitVec 32)) : List UInt8 :=
  catalog.map (featureMaskByte avail)

def featureMaskMatrixRef (hosts catalog : List (BitVec 32)) : List UInt8 :=
  hosts.flatMap (fun h => featureMaskRowRef h catalog)

/-- Contiguous host-row partition across `W` workers (`0 = bounds 0 ≤ bounds 1 ≤ ... ≤ bounds W = H`),
    explicitly permitting uneven splits AND empty surplus workers (`rowStart i = rowEnd i`). -/
def ValidHostPartition (W H : Nat) (rowStart rowEnd : Fin W → Nat) : Prop :=
  (List.finRange W).flatMap (fun i =>
    (List.range (rowEnd i - rowStart i)).map (fun k => rowStart i + k)) = List.range H

/-- **Theorem 5B (`l3_join_matches_matrix_ref`)**:
    When each isolated worker `i` computes its host-row slice `[rowStart i, rowEnd i)` of the
    feature-mask matrix into `outputRegion i`, and `(rowStart, rowEnd)` forms a valid contiguous
    host partition of `0..hosts.length` (including odd dimensions and empty surplus partitions),
    the Level 3 gathered output after ANY complete interleaved schedule equals the EXACT serial
    matrix reference `featureMaskMatrixRef hosts catalog`! -/
theorem l3_join_matches_matrix_ref {W : Nat} (L : L3RegionLayout W) (hv : L3LayoutValid L)
    (jobs : Fin W → L3WorkerJob) (mem0 : WasmMem)
    (hosts catalog : List (BitVec 32))
    (rowStart rowEnd : Fin W → Nat)
    (hpart : ValidHostPartition W hosts.length rowStart rowEnd)
    (hsafe : ∀ i : Fin W,
      WorkerAccessSafe L i (outcomeObs (execL3WorkerObs (jobs i).mod (jobs i).entry (jobs i).args mem0 (jobs i).fuel)))
    (hslice : ∀ i : Fin W,
      readRegionBytes
        (outcomeMem (execL3WorkerObs (jobs i).mod (jobs i).entry (jobs i).args mem0 (jobs i).fuel))
        (L.outputRegion i) =
      ((List.range (rowEnd i - rowStart i)).map (fun k => rowStart i + k)).flatMap
        (fun h => match hosts[h]? with | some av => featureMaskRowRef av catalog | none => []))
    (sched : List (Fin W))
    (hdone : ∀ i : Fin W, schedSteps sched i = (jobs i).fuel) :
    let st := runConcurrent jobs (L3ConcurrentState.init jobs mem0) sched
    gatherOutputs st.sharedMem L = featureMaskMatrixRef hosts catalog := by
  dsimp only
  rw [l3_join_equiv_private_copy L hv jobs mem0 hsafe sched hdone]
  unfold gatherPrivateCopyOutputs
  have h1 : (List.finRange W).flatMap (fun i =>
      readRegionBytes
        (outcomeMem (execL3WorkerObs (jobs i).mod (jobs i).entry (jobs i).args mem0 (jobs i).fuel))
        (L.outputRegion i)) =
      ((List.finRange W).flatMap (fun i =>
        (List.range (rowEnd i - rowStart i)).map (fun k => rowStart i + k))).flatMap
        (fun h => match hosts[h]? with | some av => featureMaskRowRef av catalog | none => []) := by
    rw [List.flatMap_assoc]
    congr 1; funext i; exact hslice i
  rw [h1, hpart]
  unfold featureMaskMatrixRef
  have haux : ∀ (xs : List (BitVec 32)),
      (List.range xs.length).flatMap
        (fun h => match xs[h]? with | some av => featureMaskRowRef av catalog | none => []) =
      xs.flatMap (fun av => featureMaskRowRef av catalog) := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x rest ih =>
      simp only [List.length_cons, List.range_succ_eq_map, List.flatMap_cons,
                 List.getElem?_cons_zero, List.flatMap_map]
      rw [← ih]
      rfl
  exact haux hosts

/-! ## 7. Lifecycle, Generation Fencing, Quiescence, `publishIfCommitted` & Scrub -/

/-- Runtime lifecycle status of each Level 3 worker slot. -/
inductive WorkerExecStatus where
  | pending
  | active
  | completed (gen : Nat)
  | trapped (kind : TrapKind)
  | cancelled
  | timedOut
  | validationFailed
  deriving DecidableEq, BEq, Repr

/-- Host driver lifecycle state for a Level 3 `shared_regions` invocation. -/
structure L3HostState (W : Nat) where
  generation      : Nat
  layout          : L3RegionLayout W
  layoutVerified  : Bool
  inputFrozen     : Bool
  mem             : WasmMem
  workerStatus    : Fin W → WorkerExecStatus
  retired         : Bool
  quarantined     : Bool

/-- True iff every worker slot `i : Fin W` has completed for the current `generation`. -/
def allWorkersCompletedForGen {W : Nat} (st : L3HostState W) : Bool :=
  (List.finRange W).all (fun i => decide (st.workerStatus i = .completed st.generation))

/-- True iff NO worker slot is currently `.active` (confirmed writer quiescence). -/
def allWorkersQuiescent {W : Nat} (st : L3HostState W) : Bool :=
  (List.finRange W).all (fun i => decide (st.workerStatus i ≠ .active))

/-- Record a worker completion only if the invocation is live, input is frozen, the worker is
    currently `.active`, and `reportedGen == st.generation` (rejects stale completions!). -/
def recordCompletion {W : Nat} (st : L3HostState W) (i : Fin W) (reportedGen : Nat) :
    L3HostState W :=
  if st.inputFrozen && !st.retired && !st.quarantined &&
     reportedGen == st.generation && decide (st.workerStatus i = .active) then
    { st with workerStatus := fun k => if k = i then .completed reportedGen else st.workerStatus k }
  else
    st

/-- Publication gate (`publishIfCommitted`): gathers and publishes output ONLY when:
    1. Layout was verified,
    2. Input snapshot was frozen before launch,
    3. Backing is neither retired nor quarantined,
    4. Writer quiescence is confirmed (`allWorkersQuiescent`), AND
    5. Every worker `i : Fin W` completed at the exact current `generation`!
    Returns `none` (ZERO partial publication) on ANY failure, trap, timeout, cancel, or mismatch. -/
def publishIfCommitted {W : Nat} (st : L3HostState W) : Option (List UInt8) :=
  if st.layoutVerified && st.inputFrozen && !st.retired && !st.quarantined &&
     allWorkersQuiescent st && allWorkersCompletedForGen st then
    some (gatherOutputs st.mem st.layout)
  else
    none

/-- Retire the current invocation:
    - Increments `generation` (fencing all stale completions),
    - Marks `retired := true`,
    - If writer quiescence is confirmed (`allWorkersQuiescent`), zeroes the ENTIRE backing
      (`WasmMem.empty st.mem.pages`) and clears `quarantined`;
    - If any writer is still `.active` (termination uncertain), quarantines the backing
      (`quarantined := true`) so it can NEVER be recycled while a writer may still run! -/
def retireAndScrub {W : Nat} (st : L3HostState W) : L3HostState W :=
  if allWorkersQuiescent st then
    { st with
      generation  := st.generation + 1
      mem         := WasmMem.empty st.mem.pages
      retired     := true
      quarantined := false }
  else
    { st with
      generation  := st.generation + 1
      retired     := true
      quarantined := true }

/-- Reinitialize a fresh generation only after confirmed quiescent retirement (never if quarantined!). -/
def reinitFreshGeneration {W : Nat} (st : L3HostState W) (newLayout : L3RegionLayout W)
    (layoutOk : Bool) (freshMem : WasmMem) : Option (L3HostState W) :=
  if st.retired && !st.quarantined && allWorkersQuiescent st then
    some
      { generation     := st.generation + 1
        layout         := newLayout
        layoutVerified := layoutOk
        inputFrozen    := false
        mem            := freshMem
        workerStatus   := fun _ => .pending
        retired        := false
        quarantined    := false }
  else
    none

/-- **Theorem 6 (`l3_lifecycle_retire_and_no_partial_publish`)**:
    Complete lifecycle soundness for Level 3 shared regions:
    1. **Zero partial output on ANY incomplete/failed worker**: if ANY worker `i` is not
       `.completed st.generation` (including `.pending`, `.active`, `.trapped _`, `.cancelled`,
       `.timedOut`, `.validationFailed`, or `.completed g` with `g ≠ st.generation`),
       `publishIfCommitted st = none`!
    2. **Zero publication if layout unverified, input unfrozen, retired, or quarantined**.
    3. **Stale generation rejection**: any completion with `reportedGen ≠ st.generation` is
       a strict no-op (`recordCompletion st i reportedGen = st`).
    4. **Quiescent retire & full backing scrub**: when `allWorkersQuiescent st = true`,
       `retireAndScrub st` strictly increments `generation`, blocks `publishIfCommitted`,
       and zeroes EVERY byte in the entire shared backing!
    5. **Quarantine on uncertain termination**: if ANY worker is still `.active`,
       `retireAndScrub st` quarantines the backing (`quarantined = true`) and forbids
       `reinitFreshGeneration`!
    6. **Exact publication when all guards hold**: when all workers complete at `st.generation`
       under verified frozen live state, `publishIfCommitted st = some (gatherOutputs st.mem st.layout)`! -/
theorem l3_lifecycle_retire_and_no_partial_publish {W : Nat} :
    -- 1. Any non-completed or stale-gen worker blocks publication completely
    (∀ (st : L3HostState W) (i : Fin W),
      st.workerStatus i ≠ .completed st.generation →
      publishIfCommitted st = none) ∧
    -- 2. Missing layout verification, unfrozen input, retired, or quarantined blocks publication
    (∀ (st : L3HostState W),
      (st.layoutVerified = false ∨ st.inputFrozen = false ∨ st.retired = true ∨ st.quarantined = true) →
      publishIfCommitted st = none) ∧
    -- 3. Stale generation completion is unconditionally rejected
    (∀ (st : L3HostState W) (i : Fin W) (g : Nat),
      g ≠ st.generation →
      recordCompletion st i g = st) ∧
    -- 4. Quiescent retire invalidates generation, blocks publish, and scrubs EVERY byte to 0
    (∀ (st : L3HostState W),
      allWorkersQuiescent st = true →
      let st' := retireAndScrub st
      st'.generation = st.generation + 1 ∧
      st'.retired = true ∧
      publishIfCommitted st' = none ∧
      ∀ addr, st'.mem.bytes.getD addr 0 = 0) ∧
    -- 5. Active writer during retire quarantines backing and blocks reuse
    (∀ (st : L3HostState W) (i : Fin W) (newL : L3RegionLayout W) (ok : Bool) (m : WasmMem),
      st.workerStatus i = .active →
      (retireAndScrub st).quarantined = true ∧
      publishIfCommitted (retireAndScrub st) = none ∧
      reinitFreshGeneration (retireAndScrub st) newL ok m = none) ∧
    -- 6. Valid quiescent full completion publishes exact gathered output
    (∀ (st : L3HostState W),
      st.layoutVerified = true → st.inputFrozen = true →
      st.retired = false → st.quarantined = false →
      (∀ i : Fin W, st.workerStatus i = .completed st.generation) →
      publishIfCommitted st = some (gatherOutputs st.mem st.layout)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro st i hne
    unfold publishIfCommitted
    have hfalse : allWorkersCompletedForGen st = false := by
      unfold allWorkersCompletedForGen
      cases hall : (List.finRange W).all (fun k => decide (st.workerStatus k = .completed st.generation)) with
      | false => rfl
      | true =>
        have hi := List.all_eq_true.mp hall i (List.mem_finRange i)
        exact absurd (decide_eq_true_eq.mp hi) hne
    simp [hfalse]
  · intro st hbad
    unfold publishIfCommitted
    rcases hbad with h | h | h | h <;> simp [h]
  · intro st i g hne
    unfold recordCompletion
    have hbeq : (g == st.generation) = false := beq_false_of_ne hne
    simp [hbeq]
  · intro st hq
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [retireAndScrub, hq]
    · simp [retireAndScrub, hq]
    · simp [retireAndScrub, hq, publishIfCommitted]
    · intro addr
      simp only [retireAndScrub, hq, ↓reduceIte]
      unfold WasmMem.empty
      by_cases hlt : addr < st.mem.pages * WASM_PAGE_SIZE
      · simp [Array.getD, hlt]
      · simp [Array.getD, hlt]
  · intro st i newL ok m hact
    have hnq : allWorkersQuiescent st = false := by
      unfold allWorkersQuiescent
      cases hall : (List.finRange W).all (fun k => decide (st.workerStatus k ≠ .active)) with
      | false => rfl
      | true =>
        have hi := List.all_eq_true.mp hall i (List.mem_finRange i)
        exact absurd hact (decide_eq_true_eq.mp hi)
    simp [retireAndScrub, hnq, publishIfCommitted, reinitFreshGeneration]
  · intro st hlv hfr hret hq hall
    have hqui : allWorkersQuiescent st = true := by
      unfold allWorkersQuiescent
      rw [List.all_eq_true]
      intro i _; rw [hall i]; simp
    have hcomp : allWorkersCompletedForGen st = true := by
      unfold allWorkersCompletedForGen
      rw [List.all_eq_true]
      intro i _; rw [hall i]; simp
    simp [publishIfCommitted, hlv, hfr, hret, hq, hqui, hcomp]

end WrelaTargets.Isa.WasmSharedRegions
