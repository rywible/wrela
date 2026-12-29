/-
  MatrixL3WorkersProof: Universal Zero-Sorry Level 3 `shared_regions` Matrix
  Worker Proofs (Scalar AND SIMD), Private Split/Join Equivalence, Hot-Path SIMD
  Witness, and Adversarial Negative Refutations.

  Tier 3 proof artifact (`cas_seed/targets/wasm/shared_regions_matrix/`).
  ZERO `sorry`, ZERO custom `axiom` (strictly `{propext, Quot.sound, Classical.choice}`),
  ZERO `native_decide`, ZERO `bv_decide`, ZERO `unsafe`, ZERO `partial`,
  ZERO `implemented_by`, ZERO `Float`.

  Modules constructed & proved:
  1. `mkMatrixL3ScalarMod pages` / `matrixL3ScalarMod` (`wasm_int` Level 3 shared import)
  2. `mkMatrixL3SimdMod pages` / `matrixL3SimdMod` (`wasm_simd128` Level 3 shared import)
  3. `mkMatrixPrivateScalarMod pages` / `matrixPrivateScalarMod` (`wasm_int` private ABI)
  4. `mkMatrixPrivateSimdMod pages` / `matrixPrivateSimdMod` (`wasm_simd128` private ABI)

  Universal theorems (over ALL valid `(H, J, W, pages)`, arbitrary `hosts`/`catalog`,
  uneven partitions, odd `J % 4 ≠ 0` SIMD tails, and empty surplus workers `sliceStart = sliceEnd`):
  - Decode/validate & strict private-profile rejection of Level 3 modules
  - `matrixL3Scalar_access_safe` & `matrixL3Simd_access_safe`
  - `matrixL3Scalar_matches_ref` & `matrixL3Simd_matches_ref` (proving
    `l3_input_immutability`, `l3_interleaved_schedule_independence`,
    `l3_join_equiv_private_copy`, private split/join equivalence, and exact
    byte-for-byte equality with `matrixRef`)
  - `matrixL3Simd_executes_simd_hotpath` (`cost.simd > 0` and `memLoad16` on catalog)
  - Negative checked theorems (`¬ ...`) refuting input writes, peer reads,
    cross-boundary 16-byte SIMD tail writes, and guest atomic opcodes (`0xFE`).
-/

import WrelaTargets.Isa.WasmSharedRegions
import MatrixRef

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

namespace CasSeed.Wasm.SharedRegionsMatrix

open WrelaTargets.Isa.Wasm
open WrelaTargets.Isa.WasmSimd
open WrelaTargets.Isa.WasmSharedRegions

/-! ## 1. The Four Real Binary-Encodable Matrix Worker Modules -/

/-- Default page count shared by all four extracted binaries (`1024` pages = 64 MiB),
    simultaneously within `Wasm.MAX_WASM_PAGES` (`1024`) and `WasmSharedRegions.MAX_L3_PAGES` (`1200`). -/
def MATRIX_DEFAULT_PAGES : Nat := 1024

/-- Scalar host-ABI function signature for `run_slice`:
    `(avail_ptr, req_ptr, out_base, scratch_ptr, h_start, h_end, num_rows : i32) -> i64`. -/
def runSliceFuncTypeScalar : FuncType :=
  { params  := [.i32, .i32, .i32, .i32, .i32, .i32, .i32]
    results := [.i64] }

def runSliceFuncType : FuncTypeSimd :=
  { params  := [.i32, .i32, .i32, .i32, .i32, .i32, .i32]
    results := [.i64] }

/-- Scalar (`wasm_int`) inner `j`-loop body:
    Params: 0=avail_ptr, 1=req_ptr, 2=out_base, 3=scratch_ptr, 4=h_start, 5=h_end, 6=num_rows
    Locals: 7=h, 8=j, 9=avail, 10=req, 11=m, 12=row_out, 13=row_cnt, 14=total (i64). -/
def scalarInnerBody : List Instr :=
  [ .local_get 8, .local_get 6, .i32_ge_u, .br_if 1
  , .local_get 1, .local_get 8, .i32_const 2#32, .i32_shl, .i32_add
  , .i32_load { align := 2, offset := 0 }, .local_set 10
  , .local_get 10, .local_get 9, .i32_and, .local_get 10, .i32_eq, .local_set 11
  , .local_get 12, .local_get 8, .i32_add, .local_get 11
  , .i32_store8 { align := 0, offset := 0 }
  , .local_get 13, .local_get 11, .i32_add, .local_set 13
  , .local_get 8, .i32_const 1#32, .i32_add, .local_set 8
  , .br 0 ]

/-- Scalar (`wasm_int`) outer `h`-loop body. -/
def scalarOuterBody : List Instr :=
  [ .local_get 7, .local_get 5, .i32_ge_u, .br_if 1
  , .local_get 0, .local_get 7, .i32_const 2#32, .i32_shl, .i32_add
  , .i32_load { align := 2, offset := 0 }, .local_set 9
  , .local_get 2, .local_get 7, .local_get 6, .i32_mul, .i32_add, .local_set 12
  , .i32_const 0#32, .local_set 13
  , .i32_const 0#32, .local_set 8
  , .block .empty [ .loop .empty scalarInnerBody ]
  , .local_get 3, .local_get 7, .local_get 4, .i32_sub
  , .i32_const 2#32, .i32_shl, .i32_add
  , .local_get 13, .i32_store { align := 2, offset := 0 }
  , .local_get 14, .local_get 13, .i64_extend_i32_u, .i64_add, .local_set 14
  , .local_get 7, .i32_const 1#32, .i32_add, .local_set 7
  , .br 0 ]

/-- Scalar (`wasm_int`) function body for `run_slice`. -/
def matrixScalarBody : FuncBody :=
  { locals := [{ count := 7, ty := .i32 }, { count := 1, ty := .i64 }]
    body   :=
      [ .i64_const 0#64, .local_set 14
      , .local_get 4, .local_set 7
      , .block .empty [ .loop .empty scalarOuterBody ]
      , .local_get 14 ] }

def matrixScalarBodySimd : FuncBodySimd :=
  embedScalarFuncBody matrixScalarBody

/-- SIMD (`wasm_simd128`) 4-wide vectorized `j`-loop body:
    Params: 0=avail_ptr, 1=req_ptr, 2=out_base, 3=scratch_ptr, 4=h_start, 5=h_end, 6=num_rows
    Locals: 7=h, 8=j, 9=avail, 10=req, 11=m0, 12=m1, 13=m2, 14=m3, 15=row_out, 16=row_cnt,
            17=avail64 (i64), 18=total (i64), 19=vavail (v128), 20=vreq (v128), 21=veq (v128). -/
def simdVecLoopBody : List InstrSimd :=
  [ .local_get 8, .i32_const 4#32, .i32_add, .local_get 6, .i32_gt_u, .br_if 1
  , .local_get 1, .local_get 8, .i32_const 2#32, .i32_shl, .i32_add
  , .v128_load { align := 0, offset := 0 }, .local_set 20
  , .local_get 20, .local_get 19, .v128_and, .local_get 20, .i32x4_eq, .local_set 21
  , .local_get 21, .i32x4_extract_lane 0, .i32_const 1#32, .i32_and, .local_set 11
  , .local_get 21, .i32x4_extract_lane 1, .i32_const 1#32, .i32_and, .local_set 12
  , .local_get 21, .i32x4_extract_lane 2, .i32_const 1#32, .i32_and, .local_set 13
  , .local_get 21, .i32x4_extract_lane 3, .i32_const 1#32, .i32_and, .local_set 14
  , .local_get 15, .local_get 8, .i32_add, .local_get 11, .i32_store8 { align := 0, offset := 0 }
  , .local_get 15, .local_get 8, .i32_add, .local_get 12, .i32_store8 { align := 0, offset := 1 }
  , .local_get 15, .local_get 8, .i32_add, .local_get 13, .i32_store8 { align := 0, offset := 2 }
  , .local_get 15, .local_get 8, .i32_add, .local_get 14, .i32_store8 { align := 0, offset := 3 }
  , .local_get 16
  , .local_get 11, .local_get 12, .i32_add
  , .local_get 13, .local_get 14, .i32_add
  , .i32_add, .i32_add, .local_set 16
  , .local_get 8, .i32_const 4#32, .i32_add, .local_set 8
  , .br 0 ]

/-- SIMD (`wasm_simd128`) scalar remainder tail loop (`0..3` rows, strictly in-bounds). -/
def simdTailLoopBody : List InstrSimd :=
  [ .local_get 8, .local_get 6, .i32_ge_u, .br_if 1
  , .local_get 1, .local_get 8, .i32_const 2#32, .i32_shl, .i32_add
  , .i32_load { align := 2, offset := 0 }, .local_set 10
  , .local_get 10, .local_get 9, .i32_and, .local_get 10, .i32_eq, .local_set 11
  , .local_get 15, .local_get 8, .i32_add, .local_get 11, .i32_store8 { align := 0, offset := 0 }
  , .local_get 16, .local_get 11, .i32_add, .local_set 16
  , .local_get 8, .i32_const 1#32, .i32_add, .local_set 8
  , .br 0 ]

/-- SIMD (`wasm_simd128`) outer `h`-loop body. -/
def simdOuterBody : List InstrSimd :=
  [ .local_get 7, .local_get 5, .i32_ge_u, .br_if 1
  , .local_get 0, .local_get 7, .i32_const 2#32, .i32_shl, .i32_add
  , .i32_load { align := 2, offset := 0 }, .local_set 9
  , .local_get 9, .i64_extend_i32_u, .i64_const 32#64, .i64_shl
  , .local_get 9, .i64_extend_i32_u, .i64_or, .local_set 17
  , .local_get 17, .i64x2_splat, .local_set 19
  , .local_get 2, .local_get 7, .local_get 6, .i32_mul, .i32_add, .local_set 15
  , .i32_const 0#32, .local_set 16
  , .i32_const 0#32, .local_set 8
  , .block .empty [ .loop .empty simdVecLoopBody ]
  , .block .empty [ .loop .empty simdTailLoopBody ]
  , .local_get 3, .local_get 7, .local_get 4, .i32_sub
  , .i32_const 2#32, .i32_shl, .i32_add
  , .local_get 16, .i32_store { align := 2, offset := 0 }
  , .local_get 18, .local_get 16, .i64_extend_i32_u, .i64_add, .local_set 18
  , .local_get 7, .i32_const 1#32, .i32_add, .local_set 7
  , .br 0 ]

/-- SIMD (`wasm_simd128`) function body for `run_slice`. -/
def matrixSimdBody : FuncBodySimd :=
  { locals := [{ count := 10, ty := .i32 }, { count := 2, ty := .i64 }, { count := 3, ty := .v128 }]
    body   :=
      [ .i64_const 0#64, .local_set 18
      , .local_get 4, .local_set 7
      , .block .empty [ .loop .empty simdOuterBody ]
      , .local_get 18 ] }

/-- 1. Level 3 `shared_regions` scalar (`wasm_int`) worker module. -/
def mkMatrixL3ScalarMod (pages : Nat) : SharedRegionModule :=
  { types        := [runSliceFuncType]
    sharedImport := mkL3SharedImport pages
    funcs        := [0]
    exports      := [{ name := "run_slice", desc := .func 0 }]
    codes        := [matrixScalarBodySimd] }

/-- 2. Level 3 `shared_regions` SIMD (`wasm_simd128`) worker module. -/
def mkMatrixL3SimdMod (pages : Nat) : SharedRegionModule :=
  { types        := [runSliceFuncType]
    sharedImport := mkL3SharedImport pages
    funcs        := [0]
    exports      := [{ name := "run_slice", desc := .func 0 }]
    codes        := [matrixSimdBody] }

/-- 3. Private-ABI `wasm_int` scalar worker module (import-free, exports `"memory"` & `"run_slice"`). -/
def mkMatrixPrivateScalarMod (pages : Nat) : WasmModule :=
  { types   := [runSliceFuncTypeScalar]
    funcs   := [0]
    memory  := some { minPages := pages, maxPages := pages }
    exports := [{ name := "memory", desc := .mem 0 }, { name := "run_slice", desc := .func 0 }]
    codes   := [matrixScalarBody] }

/-- 4. Private-ABI `wasm_simd128` SIMD worker module (import-free, exports `"memory"` & `"run_slice"`). -/
def mkMatrixPrivateSimdMod (pages : Nat) : WasmSimdModule :=
  { types   := [runSliceFuncType]
    funcs   := [0]
    memory  := some { minPages := pages, maxPages := pages }
    exports := [{ name := "memory", desc := .mem 0 }, { name := "run_slice", desc := .func 0 }]
    codes   := [matrixSimdBody] }

/-- Default 1024-page (64 MiB) instances extracted as live `.wasm` binaries. -/
def matrixL3ScalarMod : SharedRegionModule := mkMatrixL3ScalarMod MATRIX_DEFAULT_PAGES
def matrixL3SimdMod : SharedRegionModule := mkMatrixL3SimdMod MATRIX_DEFAULT_PAGES
def matrixPrivateScalarMod : WasmModule := mkMatrixPrivateScalarMod MATRIX_DEFAULT_PAGES
def matrixPrivateSimdMod : WasmSimdModule := mkMatrixPrivateSimdMod MATRIX_DEFAULT_PAGES

/-! ## 2. Universal Decode, Validate & Private-Profile Rejection Proofs -/

private theorem fromUTF8?_toByteArray (s : String) :
    String.fromUTF8? s.toByteArray = some s := by
  simp only [String.fromUTF8?, s.isValidUTF8, dite_true, String.fromUTF8]

private theorem fromUTF8?_bytes (bs : List UInt8) (s : String)
    (h : ByteArray.mk bs.toArray = s.toByteArray) :
    String.fromUTF8? (ByteArray.mk bs.toArray) = some s := by
  rw [h]; exact fromUTF8?_toByteArray s

private theorem toUTF8_list_env : "env".toUTF8.toList = [101, 110, 118] := by decide +kernel
private theorem toUTF8_list_memory : "memory".toUTF8.toList = [109, 101, 109, 111, 114, 121] := by
  decide +kernel
private theorem toUTF8_list_run_slice :
    "run_slice".toUTF8.toList = [114, 117, 110, 95, 115, 108, 105, 99, 101] := by decide +kernel

private theorem fromUTF8?_env :
    String.fromUTF8? (ByteArray.mk "env".toUTF8.toList.toArray) = some "env" := by
  rw [toUTF8_list_env]; exact fromUTF8?_bytes [101, 110, 118] "env" rfl

private theorem fromUTF8?_memory :
    String.fromUTF8? (ByteArray.mk "memory".toUTF8.toList.toArray) = some "memory" := by
  rw [toUTF8_list_memory]; exact fromUTF8?_bytes [109, 101, 109, 111, 114, 121] "memory" rfl

private theorem fromUTF8?_run_slice :
    String.fromUTF8? (ByteArray.mk "run_slice".toUTF8.toList.toArray) = some "run_slice" := by
  rw [toUTF8_list_run_slice]
  exact fromUTF8?_bytes [114, 117, 110, 95, 115, 108, 105, 99, 101] "run_slice" rfl

private theorem encodeU32LebGo_len_le (fuel n : Nat) :
    (encodeU32LebGo fuel n).length ≤ fuel + 1 := by
  induction fuel generalizing n with
  | zero => simp [encodeU32LebGo]
  | succ fuel' ih =>
    unfold encodeU32LebGo
    split
    · simp
    · simp only [List.length_cons]
      have := ih (n / 128)
      omega

private theorem encodeU32Leb_len_le (n : Nat) : (encodeU32Leb n).length ≤ 5 :=
  encodeU32LebGo_len_le 4 n

private theorem encodeSharedMemImport_len_lt (pages : Nat) :
    (encodeVec encodeSharedMemImport [mkL3SharedImport pages]).length < 2 ^ 32 := by
  unfold encodeVec encodeSharedMemImport encodeSharedMemLimits encodeName
    mkL3SharedImport L3_IMPORT_MOD_NAME L3_IMPORT_FIELD_NAME
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
             List.length_append, List.length_singleton, toUTF8_list_env, toUTF8_list_memory]
  have h1 : (encodeU32Leb 1).length ≤ 5 := encodeU32Leb_len_le 1
  have h2 : (encodeU32Leb ([101, 110, 118] : List UInt8).length).length ≤ 5 := encodeU32Leb_len_le _
  have h3 : (encodeU32Leb ([109, 101, 109, 111, 114, 121] : List UInt8).length).length ≤ 5 :=
    encodeU32Leb_len_le _
  have h4 := encodeU32Leb_len_le pages
  have hL1 : ([101, 110, 118] : List UInt8).length = 3 := rfl
  have hL2 : ([109, 101, 109, 111, 114, 121] : List UInt8).length = 6 := rfl
  omega

private theorem encodeMemLimits_vec_len_lt (pages : Nat) :
    (encodeVec encodeMemLimits [{ minPages := pages, maxPages := pages }]).length < 2 ^ 32 := by
  unfold encodeVec encodeMemLimits
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
             List.length_append, List.length_singleton]
  have h1 : (encodeU32Leb 1).length ≤ 5 := encodeU32Leb_len_le 1
  have h2 := encodeU32Leb_len_le pages
  omega

private theorem matrixScalarBody_encodable : matrixScalarBody.Encodable := by
  refine ⟨by decide, ?_, ?_, by decide⟩
  · intro d hd
    simp only [matrixScalarBody, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> decide
  · unfold matrixScalarBody scalarOuterBody scalarInnerBody
    simp [InstrsEncodable, Instr.Encodable]

private theorem matrixScalarBodySimd_encodable : matrixScalarBodySimd.Encodable := by
  refine ⟨by decide, ?_, ?_, by decide⟩
  · intro d hd
    simp only [matrixScalarBodySimd, embedScalarFuncBody, matrixScalarBody,
               List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> decide
  · unfold matrixScalarBodySimd embedScalarFuncBody matrixScalarBody scalarOuterBody scalarInnerBody
    simp [embedScalarInstrs, embedScalarInstr, InstrsSimdEncodable, InstrSimd.Encodable]

private theorem matrixSimdBody_encodable : matrixSimdBody.Encodable := by
  refine ⟨by decide, ?_, ?_, by decide⟩
  · intro d hd
    simp only [matrixSimdBody, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> decide
  · unfold matrixSimdBody simdOuterBody simdVecLoopBody simdTailLoopBody
    simp [InstrsSimdEncodable, InstrSimd.Encodable]

/-- Universal decode, validate, and private-profile rejection theorem for `mkMatrixL3ScalarMod`. -/
theorem matrixL3ScalarMod_decode_validate_and_private_reject (pages : Nat)
    (h1 : 1 ≤ pages) (hmax : pages ≤ MAX_L3_PAGES) :
    (mkMatrixL3ScalarMod pages).isScalarOnly = true ∧
    decodeSharedRegionModule (encodeSharedRegionModule (mkMatrixL3ScalarMod pages)) =
      .ok (mkMatrixL3ScalarMod pages) ∧
    validateSharedRegionModule (mkMatrixL3ScalarMod pages) =
      .ok { mod := mkMatrixL3ScalarMod pages } ∧
    (decodeModule (encodeSharedRegionModule (mkMatrixL3ScalarMod pages))).isOk = false ∧
    (decodeSimdModule (encodeSharedRegionModule (mkMatrixL3ScalarMod pages))).isOk = false := by
  have hEnc : (mkMatrixL3ScalarMod pages).Encodable := by
    dsimp only [SharedRegionModule.Encodable, mkMatrixL3ScalarMod, mkL3SharedImport,
                L3_IMPORT_MOD_NAME, L3_IMPORT_FIELD_NAME]
    refine ⟨rfl, rfl, by rw [toUTF8_list_env]; decide, fromUTF8?_env,
            by rw [toUTF8_list_memory]; decide, fromUTF8?_memory,
            rfl, h1, hmax, encodeSharedMemImport_len_lt pages,
            by decide, ?_, by decide,
            by decide, ?_, by decide,
            by decide, ?_, by decide +kernel,
            by decide, ?_, by decide⟩
    · intro ft hft; simp only [List.mem_cons, List.not_mem_nil, or_false] at hft; subst hft; decide
    · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; subst hf; decide
    · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; subst he
      exact ⟨by rw [toUTF8_list_run_slice]; decide, by decide, fromUTF8?_run_slice⟩
    · intro fb hfb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hfb; subst hfb
      exact matrixScalarBodySimd_encodable
  have hdec := decodeSharedRegionModule_encodeSharedRegionModule (mkMatrixL3ScalarMod pages) hEnc
  have hpriv := private_profile_rejects_shared_import.1 _ _ hdec
  have hval : validateSharedRegionModule (mkMatrixL3ScalarMod pages) =
      .ok { mod := mkMatrixL3ScalarMod pages } := by
    have hnz : (pages == 0) = false := by simp; omega
    have hle : ¬ (pages > MAX_L3_PAGES) := by omega
    unfold validateSharedRegionModule
    dsimp only [mkMatrixL3ScalarMod, mkL3SharedImport, L3_IMPORT_MOD_NAME, L3_IMPORT_FIELD_NAME]
    simp only [bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hnz, hle,
               List.length_singleton]
    rfl
  exact ⟨rfl, hdec, hval, hpriv.1, hpriv.2⟩

/-- Universal decode, validate, and private-profile rejection theorem for `mkMatrixL3SimdMod`. -/
theorem matrixL3SimdMod_decode_validate_and_private_reject (pages : Nat)
    (h1 : 1 ≤ pages) (hmax : pages ≤ MAX_L3_PAGES) :
    (mkMatrixL3SimdMod pages).isScalarOnly = false ∧
    decodeSharedRegionModule (encodeSharedRegionModule (mkMatrixL3SimdMod pages)) =
      .ok (mkMatrixL3SimdMod pages) ∧
    validateSharedRegionModule (mkMatrixL3SimdMod pages) =
      .ok { mod := mkMatrixL3SimdMod pages } ∧
    (decodeModule (encodeSharedRegionModule (mkMatrixL3SimdMod pages))).isOk = false ∧
    (decodeSimdModule (encodeSharedRegionModule (mkMatrixL3SimdMod pages))).isOk = false := by
  have hEnc : (mkMatrixL3SimdMod pages).Encodable := by
    dsimp only [SharedRegionModule.Encodable, mkMatrixL3SimdMod, mkL3SharedImport,
                L3_IMPORT_MOD_NAME, L3_IMPORT_FIELD_NAME]
    refine ⟨rfl, rfl, by rw [toUTF8_list_env]; decide, fromUTF8?_env,
            by rw [toUTF8_list_memory]; decide, fromUTF8?_memory,
            rfl, h1, hmax, encodeSharedMemImport_len_lt pages,
            by decide, ?_, by decide,
            by decide, ?_, by decide,
            by decide, ?_, by decide +kernel,
            by decide, ?_, by decide⟩
    · intro ft hft; simp only [List.mem_cons, List.not_mem_nil, or_false] at hft; subst hft; decide
    · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; subst hf; decide
    · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; subst he
      exact ⟨by rw [toUTF8_list_run_slice]; decide, by decide, fromUTF8?_run_slice⟩
    · intro fb hfb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hfb; subst hfb
      exact matrixSimdBody_encodable
  have hdec := decodeSharedRegionModule_encodeSharedRegionModule (mkMatrixL3SimdMod pages) hEnc
  have hpriv := private_profile_rejects_shared_import.1 _ _ hdec
  have hval : validateSharedRegionModule (mkMatrixL3SimdMod pages) =
      .ok { mod := mkMatrixL3SimdMod pages } := by
    have hnz : (pages == 0) = false := by simp; omega
    have hle : ¬ (pages > MAX_L3_PAGES) := by omega
    unfold validateSharedRegionModule
    dsimp only [mkMatrixL3SimdMod, mkL3SharedImport, L3_IMPORT_MOD_NAME, L3_IMPORT_FIELD_NAME]
    simp only [bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hnz, hle,
               List.length_singleton]
    rfl
  exact ⟨rfl, hdec, hval, hpriv.1, hpriv.2⟩

/-- Universal decode and validate theorem for private-ABI scalar and SIMD matrix modules. -/
theorem matrixPrivate_decode_validate (pages : Nat)
    (_h1 : 1 ≤ pages) (hmax : pages ≤ MAX_WASM_PAGES) :
    decodeModule (encodeModule (mkMatrixPrivateScalarMod pages)) =
      .ok (mkMatrixPrivateScalarMod pages) ∧
    validateModule (mkMatrixPrivateScalarMod pages) =
      .ok { mod := mkMatrixPrivateScalarMod pages } ∧
    decodeSimdModule (encodeSimdModule (mkMatrixPrivateSimdMod pages)) =
      .ok (mkMatrixPrivateSimdMod pages) ∧
    validateSimdModule (mkMatrixPrivateSimdMod pages) =
      .ok { mod := mkMatrixPrivateSimdMod pages } := by
  have hplt : pages < 2 ^ 32 := by unfold MAX_WASM_PAGES at hmax; omega
  have hEncSc : (mkMatrixPrivateScalarMod pages).Encodable := by
    dsimp only [WasmModule.Encodable, mkMatrixPrivateScalarMod]
    refine ⟨by decide, ?_, by decide,
            by decide, ?_, by decide,
            ?_,
            by decide, ?_, by decide +kernel,
            by decide, ?_, by decide⟩
    · intro ft hft; simp only [List.mem_cons, List.not_mem_nil, or_false] at hft; subst hft; decide
    · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; subst hf; decide
    · intro lim hlim; simp only [Option.some.injEq] at hlim; subst hlim
      exact ⟨hplt, hplt, encodeMemLimits_vec_len_lt pages⟩
    · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact ⟨by rw [toUTF8_list_memory]; decide, by decide, fromUTF8?_memory⟩
      · exact ⟨by rw [toUTF8_list_run_slice]; decide, by decide, fromUTF8?_run_slice⟩
    · intro fb hfb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hfb; subst hfb
      exact matrixScalarBody_encodable
  have hEncSi : (mkMatrixPrivateSimdMod pages).Encodable := by
    dsimp only [WasmSimdModule.Encodable, mkMatrixPrivateSimdMod]
    refine ⟨by decide, ?_, by decide,
            by decide, ?_, by decide,
            ?_,
            by decide, ?_, by decide +kernel,
            by decide, ?_, by decide⟩
    · intro ft hft; simp only [List.mem_cons, List.not_mem_nil, or_false] at hft; subst hft; decide
    · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; subst hf; decide
    · intro lim hlim; simp only [Option.some.injEq] at hlim; subst hlim
      exact ⟨hplt, hplt, encodeMemLimits_vec_len_lt pages⟩
    · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact ⟨by rw [toUTF8_list_memory]; decide, by decide, fromUTF8?_memory⟩
      · exact ⟨by rw [toUTF8_list_run_slice]; decide, by decide, fromUTF8?_run_slice⟩
    · intro fb hfb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hfb; subst hfb
      exact matrixSimdBody_encodable
  have hdecSc := decodeModule_encodeModule (mkMatrixPrivateScalarMod pages) hEncSc
  have hdecSi := decodeSimdModule_encodeSimdModule (mkMatrixPrivateSimdMod pages) hEncSi
  have hgt1 : ¬ (pages > pages) := by omega
  have hgt2 : ¬ (pages > MAX_WASM_PAGES) := by omega
  have hvalSc : validateModule (mkMatrixPrivateScalarMod pages) =
      .ok { mod := mkMatrixPrivateScalarMod pages } := by
    unfold validateModule
    dsimp only [mkMatrixPrivateScalarMod]
    simp only [List.length_singleton, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
               hgt1, hgt2]
    rfl
  have hvalSi : validateSimdModule (mkMatrixPrivateSimdMod pages) =
      .ok { mod := mkMatrixPrivateSimdMod pages } := by
    unfold validateSimdModule
    dsimp only [mkMatrixPrivateSimdMod]
    simp only [List.length_singleton, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
               hgt1, hgt2]
    rfl
  exact ⟨hdecSc, hvalSc, hdecSi, hvalSi⟩

/-! ## 3. Memory Representation, Worker Jobs, and `SafeSteps` Multi-Step Engine -/

/-- Little-endian 32-bit word array stored in linear memory starting at `base`. -/
def MemHasU32s (mem : WasmMem) (base : Nat) (xs : List (BitVec 32)) : Prop :=
  ∀ (k : Nat) (hk : k < xs.length), mem.loadBytesNat (base + 4 * k) 4 = .ok (xs[k]).toNat

/-- Precondition that frozen input `I` (`available[0..H)` at `0`, `required[0..J)` at `4 * H`)
    is populated inside a `pages`-page linear memory `mem`. -/
structure MatrixInputLoaded (mem : WasmMem) (hosts catalog : List (BitVec 32)) (pages : Nat) : Prop where
  pagesEq   : mem.pages = pages
  sizeEq    : mem.bytes.size = pages * WASM_PAGE_SIZE
  hostsOk   : MemHasU32s mem 0 hosts
  catalogOk : MemHasU32s mem (matrixReqPtr hosts.length) catalog

/-- Fixed entry arguments passed by the host driver to worker `i : Fin W`
    (strictly matching `buildMatrixL3Layout H J W pages`). -/
def matrixWorkerArgs (H J W : Nat) (i : Fin W) : List Val :=
  [ .i32 (BitVec.ofNat 32 0)
  , .i32 (BitVec.ofNat 32 (matrixReqPtr H))
  , .i32 (BitVec.ofNat 32 (matrixOutBase H J))
  , .i32 (BitVec.ofNat 32 (matrixScratchBase H J + 4 * sliceStart H W i.val))
  , .i32 (BitVec.ofNat 32 (sliceStart H W i.val))
  , .i32 (BitVec.ofNat 32 (sliceEnd H W i.val))
  , .i32 (BitVec.ofNat 32 J) ]

/-- Generous closed-form fuel bound for both scalar and SIMD matrix workers. -/
def matrixWorkerFuel (H J : Nat) : Nat :=
  72 * (H + 1) * (J + 1) + 64

def scalarWorkerJob (H J W pages : Nat) (i : Fin W) : L3WorkerJob :=
  { mod   := mkMatrixL3ScalarMod pages
    entry := "run_slice"
    args  := matrixWorkerArgs H J W i
    fuel  := matrixWorkerFuel H J }

def simdWorkerJob (H J W pages : Nat) (i : Fin W) : L3WorkerJob :=
  { mod   := mkMatrixL3SimdMod pages
    entry := "run_slice"
    args  := matrixWorkerArgs H J W i
    fuel  := matrixWorkerFuel H J }

/-- Multi-step small-step relation `StepsTo m n st st' evs` recording exact forward
    observation trace `evs` emitted over `n` transitions of `stepSimdObs m`. -/
inductive StepsTo (m : WasmSimdModule) :
    Nat → ExecStateSimd → ExecStateSimd → List WasmSimdObsEvent → Prop where
  | refl (st : ExecStateSimd) : StepsTo m 0 st st []
  | step {n : Nat} {st1 st2 st3 : ExecStateSimd} {evs1 evs2 : List WasmSimdObsEvent} :
      stepSimdObs m st1 = .cont st2 evs1 →
      StepsTo m n st2 st3 evs2 →
      StepsTo m (n + 1) st1 st3 (evs1 ++ evs2)

theorem StepsTo.single {m : WasmSimdModule} {st1 st2 : ExecStateSimd} {evs : List WasmSimdObsEvent}
    (h : stepSimdObs m st1 = .cont st2 evs) : StepsTo m 1 st1 st2 evs := by
  simpa using StepsTo.step h (StepsTo.refl st2)

theorem StepsTo.trans {m : WasmSimdModule} {n1 n2 : Nat} {st1 st2 st3 : ExecStateSimd}
    {evs1 evs2 : List WasmSimdObsEvent}
    (h1 : StepsTo m n1 st1 st2 evs1) (h2 : StepsTo m n2 st2 st3 evs2) :
    StepsTo m (n1 + n2) st1 st3 (evs1 ++ evs2) := by
  induction h1 with
  | refl _ => simpa using h2
  | step hs _ ih =>
    rw [Nat.succ_add, List.append_assoc]
    exact StepsTo.step hs (ih h2)

theorem runSimdObsAux_of_stepsTo_halt {m : WasmSimdModule} {n fuel : Nat}
    {st0 st1 : ExecStateSimd} {evs1 evs2 revObs : List WasmSimdObsEvent}
    {vals : List ValSimd} {mem : WasmMem} {cost : WasmSimdCostVec}
    (hsteps : StepsTo m n st0 st1 evs1)
    (hhalt : stepSimdObs m st1 = .halt vals mem cost evs2)
    (hfuel : n + 1 ≤ fuel) :
    runSimdObsAux m fuel st0 revObs = .ok vals mem cost (revObs.reverse ++ evs1 ++ evs2) := by
  induction hsteps generalizing fuel revObs with
  | refl st =>
    cases fuel with
    | zero => omega
    | succ fuel' =>
      unfold runSimdObsAux
      rw [hhalt]
      simp [List.reverse_append, List.reverse_reverse]
  | @step _ _ _ _ e1 _ hs _ ih =>
    cases fuel with
    | zero => omega
    | succ fuel' =>
      unfold runSimdObsAux
      rw [hs]
      have hrec := ih hhalt (fuel := fuel') (revObs := e1.reverse ++ revObs) (by omega)
      simpa [List.reverse_append, List.reverse_reverse, List.append_assoc] using hrec

theorem runSimdObsAux_of_stepsTo_trap {m : WasmSimdModule} {n fuel : Nat}
    {st0 st1 : ExecStateSimd} {evs1 evs2 revObs : List WasmSimdObsEvent}
    {tk : TrapKind} {mem : WasmMem} {cost : WasmSimdCostVec}
    (hsteps : StepsTo m n st0 st1 evs1)
    (htrap : stepSimdObs m st1 = .trap tk mem cost evs2)
    (hfuel : n + 1 ≤ fuel) :
    runSimdObsAux m fuel st0 revObs = .trap tk mem cost (revObs.reverse ++ evs1 ++ evs2) := by
  induction hsteps generalizing fuel revObs with
  | refl st =>
    cases fuel with
    | zero => omega
    | succ fuel' =>
      unfold runSimdObsAux
      rw [htrap]
      simp [List.reverse_append, List.reverse_reverse]
  | @step _ _ _ _ e1 _ hs _ ih =>
    cases fuel with
    | zero => omega
    | succ fuel' =>
      unfold runSimdObsAux
      rw [hs]
      have hrec := ih htrap (fuel := fuel') (revObs := e1.reverse ++ revObs) (by omega)
      simpa [List.reverse_append, List.reverse_reverse, List.append_assoc] using hrec

/-- Bundled multi-step execution + byte-level `WorkerAccessSafe` safety. -/
structure SafeSteps {W : Nat} (m : WasmSimdModule) (L : L3RegionLayout W) (i : Fin W)
    (n : Nat) (st st' : ExecStateSimd) (evs : List WasmSimdObsEvent) : Prop where
  steps : StepsTo m n st st' evs
  safe  : WorkerAccessSafe L i evs

theorem SafeSteps.refl {W : Nat} (m : WasmSimdModule) (L : L3RegionLayout W) (i : Fin W)
    (st : ExecStateSimd) : SafeSteps m L i 0 st st [] :=
  ⟨StepsTo.refl st, fun _ h => by cases h⟩

theorem SafeSteps.single {W : Nat} {m : WasmSimdModule} {L : L3RegionLayout W} {i : Fin W}
    {st1 st2 : ExecStateSimd} {evs : List WasmSimdObsEvent}
    (h : stepSimdObs m st1 = .cont st2 evs) (hs : WorkerAccessSafe L i evs) :
    SafeSteps m L i 1 st1 st2 evs :=
  ⟨StepsTo.single h, hs⟩

theorem SafeSteps.trans {W : Nat} {m : WasmSimdModule} {L : L3RegionLayout W} {i : Fin W}
    {n1 n2 : Nat} {st1 st2 st3 : ExecStateSimd} {evs1 evs2 : List WasmSimdObsEvent}
    (h1 : SafeSteps m L i n1 st1 st2 evs1) (h2 : SafeSteps m L i n2 st2 st3 evs2) :
    SafeSteps m L i (n1 + n2) st1 st3 (evs1 ++ evs2) :=
  ⟨h1.steps.trans h2.steps, fun ev hev => by
    rcases List.mem_append.mp hev with h | h
    · exact h1.safe ev h
    · exact h2.safe ev h⟩

theorem workerAccessSafe_nil {W : Nat} (L : L3RegionLayout W) (i : Fin W) :
    WorkerAccessSafe L i [] :=
  fun _ h => by cases h

theorem workerAccessSafe_branch {W : Nat} (L : L3RegionLayout W) (i : Fin W) (b : Bool) :
    WorkerAccessSafe L i [.branch b] := by
  intro ev hev
  simp only [List.mem_singleton] at hev; subst hev
  constructor <;> (intro _ _ h; cases h)

theorem workerAccessSafe_branch_br {W : Nat} (L : L3RegionLayout W) (i : Fin W) (b : Bool) (d : Nat) :
    WorkerAccessSafe L i [.branch b, .br d] := by
  intro ev hev
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
  rcases hev with rfl | rfl <;> constructor <;> (intro _ _ h; cases h)

theorem workerAccessSafe_br {W : Nat} (L : L3RegionLayout W) (i : Fin W) (d : Nat) :
    WorkerAccessSafe L i [.br d] := by
  intro ev hev
  simp only [List.mem_singleton] at hev; subst hev
  constructor <;> (intro _ _ h; cases h)

theorem workerAccessSafe_ret_halt {W : Nat} (L : L3RegionLayout W) (i : Fin W) (c : WasmSimdCostVec) :
    WorkerAccessSafe L i [.ret, .halt c] := by
  intro ev hev
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
  rcases hev with rfl | rfl <;> constructor <;> (intro _ _ h; cases h)

theorem workerAccessSafe_memLoad_input {W : Nat} {L : L3RegionLayout W} {i : Fin W} {ea w : Nat}
    (hin : L.inputRegion.containsRange ea w) :
    WorkerAccessSafe L i [.memLoad ea w] := by
  intro ev hev
  simp only [List.mem_singleton] at hev; subst hev
  constructor
  · intro ea' w' h
    simp only [obsEventReadRange, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; exact Or.inl hin
  · intro _ _ h; cases h

theorem workerAccessSafe_memLoad16_input {W : Nat} {L : L3RegionLayout W} {i : Fin W} {ea : Nat}
    (hin : L.inputRegion.containsRange ea 16) :
    WorkerAccessSafe L i [.memLoad16 ea] := by
  intro ev hev
  simp only [List.mem_singleton] at hev; subst hev
  constructor
  · intro ea' w' h
    simp only [obsEventReadRange, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; exact Or.inl hin
  · intro _ _ h; cases h

theorem workerAccessSafe_memStore_output {W : Nat} {L : L3RegionLayout W} {i : Fin W} {ea w : Nat}
    (ho : (L.outputRegion i).containsRange ea w) :
    WorkerAccessSafe L i [.memStore ea w] := by
  intro ev hev
  simp only [List.mem_singleton] at hev; subst hev
  constructor
  · intro _ _ h; cases h
  · intro ea' w' h
    simp only [obsEventWriteRange, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; exact Or.inl ho

theorem workerAccessSafe_memStore_scratch {W : Nat} {L : L3RegionLayout W} {i : Fin W} {ea w : Nat}
    (hs : (L.scratchRegion i).containsRange ea w) :
    WorkerAccessSafe L i [.memStore ea w] := by
  intro ev hev
  simp only [List.mem_singleton] at hev; subst hev
  constructor
  · intro _ _ h; cases h
  · intro ea' w' h
    simp only [obsEventWriteRange, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; exact Or.inr hs

/-- Backwards pure-step combinator: advances `st1 → st2` with zero metavariable ambiguity. -/
private theorem SafeSteps.stepPure {W : Nat} {m : WasmSimdModule} {L : L3RegionLayout W} {i : Fin W}
    {n : Nat} {st1 st2 st3 : ExecStateSimd} {evs : List WasmSimdObsEvent}
    (hstep : stepSimdObs m st1 = .cont st2 [])
    (hrest : SafeSteps m L i n st2 st3 evs) :
    SafeSteps m L i (n + 1) st1 st3 evs :=
  ⟨by simpa using StepsTo.step hstep hrest.steps, hrest.safe⟩

/-- Backwards observed-step combinator: advances `st1 → st2` emitting `evs1` verified by `hsafe`. -/
private theorem SafeSteps.stepObs {W : Nat} {m : WasmSimdModule} {L : L3RegionLayout W} {i : Fin W}
    {n : Nat} {st1 st2 st3 : ExecStateSimd} {evs1 evs2 : List WasmSimdObsEvent}
    (hstep : stepSimdObs m st1 = .cont st2 evs1)
    (hsafe : WorkerAccessSafe L i evs1)
    (hrest : SafeSteps m L i n st2 st3 evs2) :
    SafeSteps m L i (n + 1) st1 st3 (evs1 ++ evs2) :=
  ⟨StepsTo.step hstep hrest.steps, fun ev hev => by
    rcases List.mem_append.mp hev with h | h
    · exact hsafe ev h
    · exact hrest.safe ev h⟩

/-- Canonical single-frame execution state constructor (kept flat across all small steps). -/
private def mkExecState (mem : WasmMem) (cost : WasmSimdCostVec) (locs : Array ValSimd)
    (labels : List LabelFrameSimd) : ExecStateSimd :=
  { mem := mem, cost := cost, frames := [{ locals := locs, resultArity := 1, labels := labels }] }

private theorem ss_local_get {W : Nat} {m : WasmSimdModule} {L : L3RegionLayout W} {i : Fin W}
    {n : Nat} {mem : WasmMem} {cost : WasmSimdCostVec} {locs : Array ValSimd}
    {k : Nat} {v : ValSimd} (hk : locs[k]? = some v)
    {kind : LabelKindSimd} {ar ra : Nat} {vals : List ValSimd} {rest : List InstrSimd}
    {lbls : List LabelFrameSimd} {st3 : ExecStateSimd} {evs : List WasmSimdObsEvent}
    (hrest : SafeSteps m L i n
      (mkExecState mem (cost.add { alu := 1 }) locs
        ({ kind := kind, arity := ar, resultArity := ra, vals := v :: vals, rest := rest } :: lbls))
      st3 evs) :
    SafeSteps m L i (n + 1)
      (mkExecState mem cost locs
        ({ kind := kind, arity := ar, resultArity := ra, vals := vals,
           rest := .local_get k :: rest } :: lbls))
      st3 evs :=
  SafeSteps.stepPure (by simp only [stepSimdObs, mkExecState, updateTopLabelSimd, hk]) hrest

private theorem ss_local_set {W : Nat} {m : WasmSimdModule} {L : L3RegionLayout W} {i : Fin W}
    {n : Nat} {mem : WasmMem} {cost : WasmSimdCostVec} {locs : Array ValSimd}
    {k : Nat} {v : ValSimd} (hk : Nat.ble (k + 1) locs.size = true)
    {kind : LabelKindSimd} {ar ra : Nat} {vals : List ValSimd} {rest : List InstrSimd}
    {lbls : List LabelFrameSimd} {st3 : ExecStateSimd} {evs : List WasmSimdObsEvent}
    (hrest : SafeSteps m L i n
      (mkExecState mem (cost.add { alu := 1 }) (locs.set! k v)
        ({ kind := kind, arity := ar, resultArity := ra, vals := vals, rest := rest } :: lbls))
      st3 evs) :
    SafeSteps m L i (n + 1)
      (mkExecState mem cost locs
        ({ kind := kind, arity := ar, resultArity := ra, vals := v :: vals,
           rest := .local_set k :: rest } :: lbls))
      st3 evs :=
  SafeSteps.stepPure
    (by
      have hlt : k < locs.size := Nat.le_of_ble_eq_true hk
      simp only [stepSimdObs, mkExecState, hlt, ↓reduceIte])
    hrest

private theorem ss_i32_const {W : Nat} {m : WasmSimdModule} {L : L3RegionLayout W} {i : Fin W}
    {n : Nat} {mem : WasmMem} {cost : WasmSimdCostVec} {locs : Array ValSimd}
    {c : BitVec 32} {kind : LabelKindSimd} {ar ra : Nat} {vals : List ValSimd}
    {rest : List InstrSimd} {lbls : List LabelFrameSimd} {st3 : ExecStateSimd}
    {evs : List WasmSimdObsEvent}
    (hrest : SafeSteps m L i n
      (mkExecState mem (cost.add { alu := 1 }) locs
        ({ kind := kind, arity := ar, resultArity := ra, vals := .i32 c :: vals, rest := rest } :: lbls))
      st3 evs) :
    SafeSteps m L i (n + 1)
      (mkExecState mem cost locs
        ({ kind := kind, arity := ar, resultArity := ra, vals := vals,
           rest := .i32_const c :: rest } :: lbls))
      st3 evs :=
  SafeSteps.stepPure rfl hrest

private theorem ss_i64_const {W : Nat} {m : WasmSimdModule} {L : L3RegionLayout W} {i : Fin W}
    {n : Nat} {mem : WasmMem} {cost : WasmSimdCostVec} {locs : Array ValSimd}
    {c : BitVec 64} {kind : LabelKindSimd} {ar ra : Nat} {vals : List ValSimd}
    {rest : List InstrSimd} {lbls : List LabelFrameSimd} {st3 : ExecStateSimd}
    {evs : List WasmSimdObsEvent}
    (hrest : SafeSteps m L i n
      (mkExecState mem (cost.add { alu := 1 }) locs
        ({ kind := kind, arity := ar, resultArity := ra, vals := .i64 c :: vals, rest := rest } :: lbls))
      st3 evs) :
    SafeSteps m L i (n + 1)
      (mkExecState mem cost locs
        ({ kind := kind, arity := ar, resultArity := ra, vals := vals,
           rest := .i64_const c :: rest } :: lbls))
      st3 evs :=
  SafeSteps.stepPure rfl hrest

private theorem ss_i32_add {W : Nat} {m : WasmSimdModule} {L : L3RegionLayout W} {i : Fin W}
    {n : Nat} {mem : WasmMem} {cost : WasmSimdCostVec} {locs : Array ValSimd}
    {a b : BitVec 32} {kind : LabelKindSimd} {ar ra : Nat} {vals : List ValSimd}
    {rest : List InstrSimd} {lbls : List LabelFrameSimd} {st3 : ExecStateSimd}
    {evs : List WasmSimdObsEvent}
    (hrest : SafeSteps m L i n
      (mkExecState mem (cost.add { alu := 1 }) locs
        ({ kind := kind, arity := ar, resultArity := ra, vals := .i32 (a + b) :: vals, rest := rest } :: lbls))
      st3 evs) :
    SafeSteps m L i (n + 1)
      (mkExecState mem cost locs
        ({ kind := kind, arity := ar, resultArity := ra, vals := .i32 b :: .i32 a :: vals,
           rest := .i32_add :: rest } :: lbls))
      st3 evs :=
  SafeSteps.stepPure rfl hrest

private theorem ss_i32_sub {W : Nat} {m : WasmSimdModule} {L : L3RegionLayout W} {i : Fin W}
    {n : Nat} {mem : WasmMem} {cost : WasmSimdCostVec} {locs : Array ValSimd}
    {a b : BitVec 32} {kind : LabelKindSimd} {ar ra : Nat} {vals : List ValSimd}
    {rest : List InstrSimd} {lbls : List LabelFrameSimd} {st3 : ExecStateSimd}
    {evs : List WasmSimdObsEvent}
    (hrest : SafeSteps m L i n
      (mkExecState mem (cost.add { alu := 1 }) locs
        ({ kind := kind, arity := ar, resultArity := ra, vals := .i32 (a - b) :: vals, rest := rest } :: lbls))
      st3 evs) :
    SafeSteps m L i (n + 1)
      (mkExecState mem cost locs
        ({ kind := kind, arity := ar, resultArity := ra, vals := .i32 b :: .i32 a :: vals,
           rest := .i32_sub :: rest } :: lbls))
      st3 evs :=
  SafeSteps.stepPure rfl hrest

private theorem ss_i32_mul {W : Nat} {m : WasmSimdModule} {L : L3RegionLayout W} {i : Fin W}
    {n : Nat} {mem : WasmMem} {cost : WasmSimdCostVec} {locs : Array ValSimd}
    {a b : BitVec 32} {kind : LabelKindSimd} {ar ra : Nat} {vals : List ValSimd}
    {rest : List InstrSimd} {lbls : List LabelFrameSimd} {st3 : ExecStateSimd}
    {evs : List WasmSimdObsEvent}
    (hrest : SafeSteps m L i n
      (mkExecState mem (cost.add { mulDiv := 1 }) locs
        ({ kind := kind, arity := ar, resultArity := ra, vals := .i32 (a * b) :: vals, rest := rest } :: lbls))
      st3 evs) :
    SafeSteps m L i (n + 1)
      (mkExecState mem cost locs
        ({ kind := kind, arity := ar, resultArity := ra, vals := .i32 b :: .i32 a :: vals,
           rest := .i32_mul :: rest } :: lbls))
      st3 evs :=
  SafeSteps.stepPure rfl hrest

private theorem ss_i32_shl {W : Nat} {m : WasmSimdModule} {L : L3RegionLayout W} {i : Fin W}
    {n : Nat} {mem : WasmMem} {cost : WasmSimdCostVec} {locs : Array ValSimd}
    {a b : BitVec 32} {kind : LabelKindSimd} {ar ra : Nat} {vals : List ValSimd}
    {rest : List InstrSimd} {lbls : List LabelFrameSimd} {st3 : ExecStateSimd}
    {evs : List WasmSimdObsEvent}
    (hrest : SafeSteps m L i n
      (mkExecState mem (cost.add { alu := 1 }) locs
        ({ kind := kind, arity := ar, resultArity := ra,
           vals := .i32 (BitVec.shiftLeft a (b.toNat % 32)) :: vals, rest := rest } :: lbls))
      st3 evs) :
    SafeSteps m L i (n + 1)
      (mkExecState mem cost locs
        ({ kind := kind, arity := ar, resultArity := ra, vals := .i32 b :: .i32 a :: vals,
           rest := .i32_shl :: rest } :: lbls))
      st3 evs :=
  SafeSteps.stepPure rfl hrest

private theorem ss_i32_and {W : Nat} {m : WasmSimdModule} {L : L3RegionLayout W} {i : Fin W}
    {n : Nat} {mem : WasmMem} {cost : WasmSimdCostVec} {locs : Array ValSimd}
    {a b : BitVec 32} {kind : LabelKindSimd} {ar ra : Nat} {vals : List ValSimd}
    {rest : List InstrSimd} {lbls : List LabelFrameSimd} {st3 : ExecStateSimd}
    {evs : List WasmSimdObsEvent}
    (hrest : SafeSteps m L i n
      (mkExecState mem (cost.add { alu := 1 }) locs
        ({ kind := kind, arity := ar, resultArity := ra, vals := .i32 (a &&& b) :: vals, rest := rest } :: lbls))
      st3 evs) :
    SafeSteps m L i (n + 1)
      (mkExecState mem cost locs
        ({ kind := kind, arity := ar, resultArity := ra, vals := .i32 b :: .i32 a :: vals,
           rest := .i32_and :: rest } :: lbls))
      st3 evs :=
  SafeSteps.stepPure rfl hrest

private theorem ss_i32_eq {W : Nat} {m : WasmSimdModule} {L : L3RegionLayout W} {i : Fin W}
    {n : Nat} {mem : WasmMem} {cost : WasmSimdCostVec} {locs : Array ValSimd}
    {a b : BitVec 32} {kind : LabelKindSimd} {ar ra : Nat} {vals : List ValSimd}
    {rest : List InstrSimd} {lbls : List LabelFrameSimd} {st3 : ExecStateSimd}
    {evs : List WasmSimdObsEvent}
    (hrest : SafeSteps m L i n
      (mkExecState mem (cost.add { alu := 1 }) locs
        ({ kind := kind, arity := ar, resultArity := ra,
           vals := .i32 (if (a == b) then 1#32 else 0#32) :: vals, rest := rest } :: lbls))
      st3 evs) :
    SafeSteps m L i (n + 1)
      (mkExecState mem cost locs
        ({ kind := kind, arity := ar, resultArity := ra, vals := .i32 b :: .i32 a :: vals,
           rest := .i32_eq :: rest } :: lbls))
      st3 evs :=
  SafeSteps.stepPure (by simp only [stepSimdObs, mkExecState, updateTopLabelSimd, boolToI32Simd]) hrest

private theorem ss_i32_ge_u {W : Nat} {m : WasmSimdModule} {L : L3RegionLayout W} {i : Fin W}
    {n : Nat} {mem : WasmMem} {cost : WasmSimdCostVec} {locs : Array ValSimd}
    {a b : BitVec 32} {kind : LabelKindSimd} {ar ra : Nat} {vals : List ValSimd}
    {rest : List InstrSimd} {lbls : List LabelFrameSimd} {st3 : ExecStateSimd}
    {evs : List WasmSimdObsEvent}
    (hrest : SafeSteps m L i n
      (mkExecState mem (cost.add { alu := 1 }) locs
        ({ kind := kind, arity := ar, resultArity := ra,
           vals := .i32 (if decide (a.toNat ≥ b.toNat) then 1#32 else 0#32) :: vals, rest := rest } :: lbls))
      st3 evs) :
    SafeSteps m L i (n + 1)
      (mkExecState mem cost locs
        ({ kind := kind, arity := ar, resultArity := ra, vals := .i32 b :: .i32 a :: vals,
           rest := .i32_ge_u :: rest } :: lbls))
      st3 evs :=
  SafeSteps.stepPure (by simp only [stepSimdObs, mkExecState, updateTopLabelSimd, boolToI32Simd]) hrest

private theorem ss_i32_gt_u {W : Nat} {m : WasmSimdModule} {L : L3RegionLayout W} {i : Fin W}
    {n : Nat} {mem : WasmMem} {cost : WasmSimdCostVec} {locs : Array ValSimd}
    {a b : BitVec 32} {kind : LabelKindSimd} {ar ra : Nat} {vals : List ValSimd}
    {rest : List InstrSimd} {lbls : List LabelFrameSimd} {st3 : ExecStateSimd}
    {evs : List WasmSimdObsEvent}
    (hrest : SafeSteps m L i n
      (mkExecState mem (cost.add { alu := 1 }) locs
        ({ kind := kind, arity := ar, resultArity := ra,
           vals := .i32 (if decide (a.toNat > b.toNat) then 1#32 else 0#32) :: vals, rest := rest } :: lbls))
      st3 evs) :
    SafeSteps m L i (n + 1)
      (mkExecState mem cost locs
        ({ kind := kind, arity := ar, resultArity := ra, vals := .i32 b :: .i32 a :: vals,
           rest := .i32_gt_u :: rest } :: lbls))
      st3 evs :=
  SafeSteps.stepPure (by simp only [stepSimdObs, mkExecState, updateTopLabelSimd, boolToI32Simd]) hrest

private theorem ss_i64_extend_i32_u {W : Nat} {m : WasmSimdModule} {L : L3RegionLayout W} {i : Fin W}
    {n : Nat} {mem : WasmMem} {cost : WasmSimdCostVec} {locs : Array ValSimd}
    {a : BitVec 32} {kind : LabelKindSimd} {ar ra : Nat} {vals : List ValSimd}
    {rest : List InstrSimd} {lbls : List LabelFrameSimd} {st3 : ExecStateSimd}
    {evs : List WasmSimdObsEvent}
    (hrest : SafeSteps m L i n
      (mkExecState mem (cost.add { alu := 1 }) locs
        ({ kind := kind, arity := ar, resultArity := ra,
           vals := .i64 (BitVec.zeroExtend 64 a) :: vals, rest := rest } :: lbls))
      st3 evs) :
    SafeSteps m L i (n + 1)
      (mkExecState mem cost locs
        ({ kind := kind, arity := ar, resultArity := ra, vals := .i32 a :: vals,
           rest := .i64_extend_i32_u :: rest } :: lbls))
      st3 evs :=
  SafeSteps.stepPure rfl hrest

private theorem ss_i64_shl {W : Nat} {m : WasmSimdModule} {L : L3RegionLayout W} {i : Fin W}
    {n : Nat} {mem : WasmMem} {cost : WasmSimdCostVec} {locs : Array ValSimd}
    {a b : BitVec 64} {kind : LabelKindSimd} {ar ra : Nat} {vals : List ValSimd}
    {rest : List InstrSimd} {lbls : List LabelFrameSimd} {st3 : ExecStateSimd}
    {evs : List WasmSimdObsEvent}
    (hrest : SafeSteps m L i n
      (mkExecState mem (cost.add { alu := 1 }) locs
        ({ kind := kind, arity := ar, resultArity := ra,
           vals := .i64 (BitVec.shiftLeft a (b.toNat % 64)) :: vals, rest := rest } :: lbls))
      st3 evs) :
    SafeSteps m L i (n + 1)
      (mkExecState mem cost locs
        ({ kind := kind, arity := ar, resultArity := ra, vals := .i64 b :: .i64 a :: vals,
           rest := .i64_shl :: rest } :: lbls))
      st3 evs :=
  SafeSteps.stepPure rfl hrest

private theorem ss_i64_or {W : Nat} {m : WasmSimdModule} {L : L3RegionLayout W} {i : Fin W}
    {n : Nat} {mem : WasmMem} {cost : WasmSimdCostVec} {locs : Array ValSimd}
    {a b : BitVec 64} {kind : LabelKindSimd} {ar ra : Nat} {vals : List ValSimd}
    {rest : List InstrSimd} {lbls : List LabelFrameSimd} {st3 : ExecStateSimd}
    {evs : List WasmSimdObsEvent}
    (hrest : SafeSteps m L i n
      (mkExecState mem (cost.add { alu := 1 }) locs
        ({ kind := kind, arity := ar, resultArity := ra, vals := .i64 (a ||| b) :: vals, rest := rest } :: lbls))
      st3 evs) :
    SafeSteps m L i (n + 1)
      (mkExecState mem cost locs
        ({ kind := kind, arity := ar, resultArity := ra, vals := .i64 b :: .i64 a :: vals,
           rest := .i64_or :: rest } :: lbls))
      st3 evs :=
  SafeSteps.stepPure rfl hrest

private theorem ss_i64_add {W : Nat} {m : WasmSimdModule} {L : L3RegionLayout W} {i : Fin W}
    {n : Nat} {mem : WasmMem} {cost : WasmSimdCostVec} {locs : Array ValSimd}
    {a b : BitVec 64} {kind : LabelKindSimd} {ar ra : Nat} {vals : List ValSimd}
    {rest : List InstrSimd} {lbls : List LabelFrameSimd} {st3 : ExecStateSimd}
    {evs : List WasmSimdObsEvent}
    (hrest : SafeSteps m L i n
      (mkExecState mem (cost.add { alu := 1 }) locs
        ({ kind := kind, arity := ar, resultArity := ra, vals := .i64 (a + b) :: vals, rest := rest } :: lbls))
      st3 evs) :
    SafeSteps m L i (n + 1)
      (mkExecState mem cost locs
        ({ kind := kind, arity := ar, resultArity := ra, vals := .i64 b :: .i64 a :: vals,
           rest := .i64_add :: rest } :: lbls))
      st3 evs :=
  SafeSteps.stepPure rfl hrest

private theorem ss_i64x2_splat {W : Nat} {m : WasmSimdModule} {L : L3RegionLayout W} {i : Fin W}
    {n : Nat} {mem : WasmMem} {cost : WasmSimdCostVec} {locs : Array ValSimd}
    {x : BitVec 64} {kind : LabelKindSimd} {ar ra : Nat} {vals : List ValSimd}
    {rest : List InstrSimd} {lbls : List LabelFrameSimd} {st3 : ExecStateSimd}
    {evs : List WasmSimdObsEvent}
    (hrest : SafeSteps m L i n
      (mkExecState mem (cost.add { simd := 1 }) locs
        ({ kind := kind, arity := ar, resultArity := ra, vals := .v128 (i64x2Splat x) :: vals, rest := rest } :: lbls))
      st3 evs) :
    SafeSteps m L i (n + 1)
      (mkExecState mem cost locs
        ({ kind := kind, arity := ar, resultArity := ra, vals := .i64 x :: vals,
           rest := .i64x2_splat :: rest } :: lbls))
      st3 evs :=
  SafeSteps.stepPure rfl hrest

private theorem ss_v128_and {W : Nat} {m : WasmSimdModule} {L : L3RegionLayout W} {i : Fin W}
    {n : Nat} {mem : WasmMem} {cost : WasmSimdCostVec} {locs : Array ValSimd}
    {a b : BitVec 128} {kind : LabelKindSimd} {ar ra : Nat} {vals : List ValSimd}
    {rest : List InstrSimd} {lbls : List LabelFrameSimd} {st3 : ExecStateSimd}
    {evs : List WasmSimdObsEvent}
    (hrest : SafeSteps m L i n
      (mkExecState mem (cost.add { simd := 1 }) locs
        ({ kind := kind, arity := ar, resultArity := ra, vals := .v128 (v128And a b) :: vals, rest := rest } :: lbls))
      st3 evs) :
    SafeSteps m L i (n + 1)
      (mkExecState mem cost locs
        ({ kind := kind, arity := ar, resultArity := ra, vals := .v128 b :: .v128 a :: vals,
           rest := .v128_and :: rest } :: lbls))
      st3 evs :=
  SafeSteps.stepPure rfl hrest

private theorem ss_i32x4_eq {W : Nat} {m : WasmSimdModule} {L : L3RegionLayout W} {i : Fin W}
    {n : Nat} {mem : WasmMem} {cost : WasmSimdCostVec} {locs : Array ValSimd}
    {a b : BitVec 128} {kind : LabelKindSimd} {ar ra : Nat} {vals : List ValSimd}
    {rest : List InstrSimd} {lbls : List LabelFrameSimd} {st3 : ExecStateSimd}
    {evs : List WasmSimdObsEvent}
    (hrest : SafeSteps m L i n
      (mkExecState mem (cost.add { simd := 1 }) locs
        ({ kind := kind, arity := ar, resultArity := ra, vals := .v128 (i32x4Eq a b) :: vals, rest := rest } :: lbls))
      st3 evs) :
    SafeSteps m L i (n + 1)
      (mkExecState mem cost locs
        ({ kind := kind, arity := ar, resultArity := ra, vals := .v128 b :: .v128 a :: vals,
           rest := .i32x4_eq :: rest } :: lbls))
      st3 evs :=
  SafeSteps.stepPure rfl hrest

private theorem ss_i32x4_extract_lane {W : Nat} {m : WasmSimdModule} {L : L3RegionLayout W} {i : Fin W}
    {n : Nat} {mem : WasmMem} {cost : WasmSimdCostVec} {locs : Array ValSimd}
    {a : BitVec 128} {l : Nat} (hl : Nat.ble (l + 1) 4 = true)
    {kind : LabelKindSimd} {ar ra : Nat} {vals : List ValSimd}
    {rest : List InstrSimd} {lbls : List LabelFrameSimd} {st3 : ExecStateSimd}
    {evs : List WasmSimdObsEvent}
    (hrest : SafeSteps m L i n
      (mkExecState mem (cost.add { simd := 1 }) locs
        ({ kind := kind, arity := ar, resultArity := ra,
           vals := .i32 (extractLaneI32x4 a l) :: vals, rest := rest } :: lbls))
      st3 evs) :
    SafeSteps m L i (n + 1)
      (mkExecState mem cost locs
        ({ kind := kind, arity := ar, resultArity := ra, vals := .v128 a :: vals,
           rest := .i32x4_extract_lane l :: rest } :: lbls))
      st3 evs :=
  SafeSteps.stepPure
    (by have hlt : l < 4 := Nat.le_of_ble_eq_true hl; simp only [stepSimdObs, mkExecState, updateTopLabelSimd, hlt, ↓reduceIte])
    hrest

private theorem ss_block_empty {W : Nat} {m : WasmSimdModule} {L : L3RegionLayout W} {i : Fin W}
    {n : Nat} {mem : WasmMem} {cost : WasmSimdCostVec} {locs : Array ValSimd}
    {body : List InstrSimd} {kind : LabelKindSimd} {ar ra : Nat} {vals : List ValSimd}
    {rest : List InstrSimd} {lbls : List LabelFrameSimd} {st3 : ExecStateSimd}
    {evs : List WasmSimdObsEvent}
    (hrest : SafeSteps m L i n
      (mkExecState mem (cost.add { branch := 1 }) locs
        ({ kind := .block, arity := 0, resultArity := 0, vals := [], rest := body } ::
         { kind := kind, arity := ar, resultArity := ra, vals := vals, rest := rest } :: lbls))
      st3 evs) :
    SafeSteps m L i (n + 1)
      (mkExecState mem cost locs
        ({ kind := kind, arity := ar, resultArity := ra, vals := vals,
           rest := .block .empty body :: rest } :: lbls))
      st3 evs :=
  SafeSteps.stepPure rfl hrest

private theorem ss_loop_empty {W : Nat} {m : WasmSimdModule} {L : L3RegionLayout W} {i : Fin W}
    {n : Nat} {mem : WasmMem} {cost : WasmSimdCostVec} {locs : Array ValSimd}
    {body : List InstrSimd} {kind : LabelKindSimd} {ar ra : Nat} {vals : List ValSimd}
    {rest : List InstrSimd} {lbls : List LabelFrameSimd} {st3 : ExecStateSimd}
    {evs : List WasmSimdObsEvent}
    (hrest : SafeSteps m L i n
      (mkExecState mem (cost.add { branch := 1 }) locs
        ({ kind := .loop body, arity := 0, resultArity := 0, vals := [], rest := body } ::
         { kind := kind, arity := ar, resultArity := ra, vals := vals, rest := rest } :: lbls))
      st3 evs) :
    SafeSteps m L i (n + 1)
      (mkExecState mem cost locs
        ({ kind := kind, arity := ar, resultArity := ra, vals := vals,
           rest := .loop .empty body :: rest } :: lbls))
      st3 evs :=
  SafeSteps.stepPure rfl hrest

private theorem ss_br_if_false {W : Nat} {m : WasmSimdModule} {L : L3RegionLayout W} {i : Fin W}
    {n : Nat} {mem : WasmMem} {cost : WasmSimdCostVec} {locs : Array ValSimd}
    {l : Nat} {c : BitVec 32} (hc : (c != 0#32) = false)
    {kind : LabelKindSimd} {ar ra : Nat} {vals : List ValSimd}
    {rest : List InstrSimd} {lbls : List LabelFrameSimd} {st3 : ExecStateSimd}
    {evs : List WasmSimdObsEvent}
    (hrest : SafeSteps m L i n
      (mkExecState mem (cost.add { branch := 1 }) locs
        ({ kind := kind, arity := ar, resultArity := ra, vals := vals, rest := rest } :: lbls))
      st3 evs) :
    SafeSteps m L i (n + 1)
      (mkExecState mem cost locs
        ({ kind := kind, arity := ar, resultArity := ra, vals := .i32 c :: vals,
           rest := .br_if l :: rest } :: lbls))
      st3 ([.branch false] ++ evs) :=
  SafeSteps.stepObs
    (by simp only [stepSimdObs, mkExecState, updateTopLabelSimd, hc, Bool.false_eq_true, ↓reduceIte])
    (workerAccessSafe_branch L i false)
    hrest

private theorem ss_br_if_true_exit1 {W : Nat} {m : WasmSimdModule} {L : L3RegionLayout W} {i : Fin W}
    {n : Nat} {mem : WasmMem} {cost : WasmSimdCostVec} {locs : Array ValSimd}
    {c : BitVec 32} (hc : (c != 0#32) = true)
    {body rest : List InstrSimd} {par : LabelFrameSimd} {outer : List LabelFrameSimd}
    {st3 : ExecStateSimd} {evs : List WasmSimdObsEvent}
    (hrest : SafeSteps m L i n
      (mkExecState mem (cost.add { branch := 1 }) locs (par :: outer))
      st3 evs) :
    SafeSteps m L i (n + 1)
      (mkExecState mem cost locs
        ({ kind := .loop body, arity := 0, resultArity := 0, vals := [.i32 c],
           rest := .br_if 1 :: rest } ::
         { kind := .block, arity := 0, resultArity := 0, vals := [], rest := [] } ::
         par :: outer))
      st3 ([.branch true, .br 1] ++ evs) :=
  SafeSteps.stepObs
    (by simp only [stepSimdObs, mkExecState, hc, ↓reduceIte, execBranchSimd,
                   List.getElem?_cons_succ, List.getElem?_cons_zero,
                   List.drop_succ_cons, List.drop_zero, List.length_nil, Nat.not_lt_zero,
                   List.take_zero, List.nil_append]; rfl)
    (workerAccessSafe_branch_br L i true 1)
    hrest

private theorem ss_br_0_loop {W : Nat} {m : WasmSimdModule} {L : L3RegionLayout W} {i : Fin W}
    {n : Nat} {mem : WasmMem} {cost : WasmSimdCostVec} {locs : Array ValSimd}
    {body rest : List InstrSimd} {lbls : List LabelFrameSimd}
    {st3 : ExecStateSimd} {evs : List WasmSimdObsEvent}
    (hrest : SafeSteps m L i n
      (mkExecState mem (cost.add { branch := 1 }) locs
        ({ kind := .loop body, arity := 0, resultArity := 0, vals := [], rest := body } :: lbls))
      st3 evs) :
    SafeSteps m L i (n + 1)
      (mkExecState mem cost locs
        ({ kind := .loop body, arity := 0, resultArity := 0, vals := [],
           rest := .br 0 :: rest } :: lbls))
      st3 ([.br 0] ++ evs) :=
  SafeSteps.stepObs rfl (workerAccessSafe_br L i 0) hrest

private theorem ss_i32_load {W : Nat} {m : WasmSimdModule} {L : L3RegionLayout W} {i : Fin W}
    {n : Nat} {mem : WasmMem} {cost : WasmSimdCostVec} {locs : Array ValSimd}
    {addr : BitVec 32} {ma : MemArg} {ea raw : Nat}
    (hea : addr.toNat + ma.offset = ea)
    (hload : mem.loadBytesNat ea 4 = .ok raw)
    (hsafe : WorkerAccessSafe L i [.memLoad ea 4])
    {kind : LabelKindSimd} {ar ra : Nat} {vals : List ValSimd}
    {rest : List InstrSimd} {lbls : List LabelFrameSimd} {st3 : ExecStateSimd}
    {evs : List WasmSimdObsEvent}
    (hrest : SafeSteps m L i n
      (mkExecState mem (cost.add { mem := 1 }) locs
        ({ kind := kind, arity := ar, resultArity := ra,
           vals := .i32 (BitVec.ofNat 32 raw) :: vals, rest := rest } :: lbls))
      st3 evs) :
    SafeSteps m L i (n + 1)
      (mkExecState mem cost locs
        ({ kind := kind, arity := ar, resultArity := ra, vals := .i32 addr :: vals,
           rest := .i32_load ma :: rest } :: lbls))
      st3 ([.memLoad ea 4] ++ evs) :=
  SafeSteps.stepObs
    (by simp only [stepSimdObs, mkExecState, execLoadSimd, hea, hload, updateTopLabelSimd])
    hsafe hrest

private theorem ss_v128_load {W : Nat} {m : WasmSimdModule} {L : L3RegionLayout W} {i : Fin W}
    {n : Nat} {mem : WasmMem} {cost : WasmSimdCostVec} {locs : Array ValSimd}
    {addr : BitVec 32} {ma : MemArg} {ea : Nat} {v : BitVec 128}
    (hea : addr.toNat + ma.offset = ea)
    (hload : readV128 mem ea = .ok v)
    (hsafe : WorkerAccessSafe L i [.memLoad16 ea])
    {kind : LabelKindSimd} {ar ra : Nat} {vals : List ValSimd}
    {rest : List InstrSimd} {lbls : List LabelFrameSimd} {st3 : ExecStateSimd}
    {evs : List WasmSimdObsEvent}
    (hrest : SafeSteps m L i n
      (mkExecState mem (cost.add { mem := 1, simd := 1 }) locs
        ({ kind := kind, arity := ar, resultArity := ra,
           vals := .v128 v :: vals, rest := rest } :: lbls))
      st3 evs) :
    SafeSteps m L i (n + 1)
      (mkExecState mem cost locs
        ({ kind := kind, arity := ar, resultArity := ra, vals := .i32 addr :: vals,
           rest := .v128_load ma :: rest } :: lbls))
      st3 ([.memLoad16 ea] ++ evs) :=
  SafeSteps.stepObs
    (by simp only [stepSimdObs, mkExecState, execLoadV128, hea, hload, updateTopLabelSimd])
    hsafe hrest

private theorem ss_i32_store8 {W : Nat} {m : WasmSimdModule} {L : L3RegionLayout W} {i : Fin W}
    {n : Nat} {mem mem' : WasmMem} {cost : WasmSimdCostVec} {locs : Array ValSimd}
    {addr val : BitVec 32} {ma : MemArg} {ea : Nat}
    (hea : addr.toNat + ma.offset = ea)
    (hstore : mem.storeBytesNat ea 1 val.toNat = .ok mem')
    (hsafe : WorkerAccessSafe L i [.memStore ea 1])
    {kind : LabelKindSimd} {ar ra : Nat} {vals : List ValSimd}
    {rest : List InstrSimd} {lbls : List LabelFrameSimd} {st3 : ExecStateSimd}
    {evs : List WasmSimdObsEvent}
    (hrest : SafeSteps m L i n
      (mkExecState mem' (cost.add { mem := 1 }) locs
        ({ kind := kind, arity := ar, resultArity := ra, vals := vals, rest := rest } :: lbls))
      st3 evs) :
    SafeSteps m L i (n + 1)
      (mkExecState mem cost locs
        ({ kind := kind, arity := ar, resultArity := ra, vals := .i32 val :: .i32 addr :: vals,
           rest := .i32_store8 ma :: rest } :: lbls))
      st3 ([.memStore ea 1] ++ evs) :=
  SafeSteps.stepObs
    (by simp only [stepSimdObs, mkExecState, execStore32Simd, hea, hstore, updateTopLabelSimd])
    hsafe hrest

private theorem ss_i32_store {W : Nat} {m : WasmSimdModule} {L : L3RegionLayout W} {i : Fin W}
    {n : Nat} {mem mem' : WasmMem} {cost : WasmSimdCostVec} {locs : Array ValSimd}
    {addr val : BitVec 32} {ma : MemArg} {ea : Nat}
    (hea : addr.toNat + ma.offset = ea)
    (hstore : mem.storeBytesNat ea 4 val.toNat = .ok mem')
    (hsafe : WorkerAccessSafe L i [.memStore ea 4])
    {kind : LabelKindSimd} {ar ra : Nat} {vals : List ValSimd}
    {rest : List InstrSimd} {lbls : List LabelFrameSimd} {st3 : ExecStateSimd}
    {evs : List WasmSimdObsEvent}
    (hrest : SafeSteps m L i n
      (mkExecState mem' (cost.add { mem := 1 }) locs
        ({ kind := kind, arity := ar, resultArity := ra, vals := vals, rest := rest } :: lbls))
      st3 evs) :
    SafeSteps m L i (n + 1)
      (mkExecState mem cost locs
        ({ kind := kind, arity := ar, resultArity := ra, vals := .i32 val :: .i32 addr :: vals,
           rest := .i32_store ma :: rest } :: lbls))
      st3 ([.memStore ea 4] ++ evs) :=
  SafeSteps.stepObs
    (by simp only [stepSimdObs, mkExecState, execStore32Simd, hea, hstore, updateTopLabelSimd])
    hsafe hrest

-- (pure step tactic inlined at call sites)

/-! ## 4. BitVec, Linear-Memory, and SIMD Lane Algebra Lemmas -/

private theorem bv32_toNat_ofNat_lt {n : Nat} (h : n < 2 ^ 32) :
    (BitVec.ofNat 32 n).toNat = n := by
  simp [Nat.mod_eq_of_lt h]

private theorem bv32_add_ofNat_lt {a b : Nat} (h : a + b < 2 ^ 32) :
    BitVec.ofNat 32 a + BitVec.ofNat 32 b = BitVec.ofNat 32 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp [Nat.mod_eq_of_lt (by omega : a < 2 ^ 32), Nat.mod_eq_of_lt (by omega : b < 2 ^ 32),
        Nat.mod_eq_of_lt h]

private theorem bv32_sub_ofNat_lt {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 32) :
    BitVec.ofNat 32 a - BitVec.ofNat 32 b = BitVec.ofNat 32 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, bv32_toNat_ofNat_lt ha, bv32_toNat_ofNat_lt (by omega : b < 2 ^ 32),
             bv32_toNat_ofNat_lt (by omega : a - b < 2 ^ 32)]
  omega

private theorem bv32_mul_ofNat_lt {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32)
    (hm : a * b < 2 ^ 32) :
    BitVec.ofNat 32 a * BitVec.ofNat 32 b = BitVec.ofNat 32 (a * b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, bv32_toNat_ofNat_lt ha, bv32_toNat_ofNat_lt hb,
             bv32_toNat_ofNat_lt hm, Nat.mod_eq_of_lt hm]

private theorem bv32_shl2_ofNat_lt {n : Nat} (h : 4 * n < 2 ^ 32) :
    BitVec.shiftLeft (BitVec.ofNat 32 n) ((2#32).toNat % 32) = BitVec.ofNat 32 (4 * n) := by
  apply BitVec.eq_of_toNat_eq
  have hsh : ((2#32).toNat % 32) = 2 := by decide
  rw [hsh]
  change (BitVec.ofNat 32 n <<< 2).toNat = (BitVec.ofNat 32 (4 * n)).toNat
  rw [BitVec.toNat_shiftLeft, bv32_toNat_ofNat_lt (by omega : n < 2 ^ 32),
      bv32_toNat_ofNat_lt h, Nat.shiftLeft_eq]
  have : n * 2 ^ 2 = 4 * n := by omega
  rw [this, Nat.mod_eq_of_lt h]

private theorem storeByte1_spec (mem : WasmMem) (ea v : Nat) (hb : ea + 1 ≤ mem.bytes.size) :
    ∃ mem', mem.storeBytesNat ea 1 v = .ok mem' ∧
      mem'.pages = mem.pages ∧
      mem'.bytes.size = mem.bytes.size ∧
      mem'.bytes.getD ea 0 = UInt8.ofNat (v % 256) ∧
      (∀ addr, addr ≠ ea → mem'.bytes.getD addr 0 = mem.bytes.getD addr 0) := by
  unfold WasmMem.storeBytesNat
  simp only [hb, ↓reduceIte]
  let arr1 := mem.bytes.set! ea (UInt8.ofNat (v % 256))
  have hgo : WasmMem.storeBytesNat.go ea 1 0 v mem.bytes = arr1 := by
    rw [WasmMem.storeBytesNat.go.eq_def]
    simp only [show (0 : Nat) < 1 by decide, ↓reduceIte, Nat.add_zero]
    rw [WasmMem.storeBytesNat.go.eq_def]
    simp [arr1]
  refine ⟨{ mem with bytes := WasmMem.storeBytesNat.go ea 1 0 v mem.bytes }, rfl, rfl, ?_, ?_, ?_⟩
  · rw [hgo]; simp [arr1]
  · rw [hgo]
    have hlt : ea < mem.bytes.size := by omega
    simp [arr1, Array.setIfInBounds, hlt, Array.getD]
  · intro addr hne
    rw [hgo]
    have hlt : ea < mem.bytes.size := by omega
    by_cases ha : addr < mem.bytes.size
    · simp [arr1, Array.setIfInBounds, hlt, ha, Array.getD, Array.getElem_set_ne, Ne.symm hne]
    · simp [arr1, Array.setIfInBounds, hlt, ha, Array.getD]

private theorem storeBytes_outside_spec (mem : WasmMem) (ea w v : Nat)
    (hb : ea + w ≤ mem.bytes.size) :
    ∃ mem', mem.storeBytesNat ea w v = .ok mem' ∧
      mem'.pages = mem.pages ∧
      mem'.bytes.size = mem.bytes.size ∧
      (∀ addr, addr < ea ∨ ea + w ≤ addr → mem'.bytes.getD addr 0 = mem.bytes.getD addr 0) := by
  have hgo_size : ∀ (i rem : Nat) (arr : Array UInt8),
      (WasmMem.storeBytesNat.go ea w i rem arr).size = arr.size := by
    intro i rem arr
    obtain ⟨k, hk⟩ : ∃ k, w - i = k := ⟨w - i, rfl⟩
    induction k generalizing i rem arr with
    | zero =>
      rw [WasmMem.storeBytesNat.go.eq_def]
      have hnot : ¬ (i < w) := by omega
      simp [hnot]
    | succ k' ih =>
      rw [WasmMem.storeBytesNat.go.eq_def]
      have hlt : i < w := by omega
      simp only [hlt, ↓reduceIte]
      rw [ih (i + 1) (rem / 256) _ (by omega)]
      simp
  have hgo_out : ∀ (i rem : Nat) (arr : Array UInt8) (addr : Nat),
      addr < ea + i ∨ ea + w ≤ addr →
      (WasmMem.storeBytesNat.go ea w i rem arr).getD addr 0 = arr.getD addr 0 := by
    intro i rem arr addr hout
    obtain ⟨k, hk⟩ : ∃ k, w - i = k := ⟨w - i, rfl⟩
    induction k generalizing i rem arr with
    | zero =>
      rw [WasmMem.storeBytesNat.go.eq_def]
      have hnot : ¬ (i < w) := by omega
      simp [hnot]
    | succ k' ih =>
      rw [WasmMem.storeBytesNat.go.eq_def]
      have hlt : i < w := by omega
      simp only [hlt, ↓reduceIte]
      rw [ih (i + 1) (rem / 256) _ (by omega) (by omega)]
      have hne : ea + i ≠ addr := by omega
      by_cases h1 : ea + i < arr.size
      · by_cases h2 : addr < arr.size
        · simp [Array.setIfInBounds, h1, h2, Array.getD, Array.getElem_set_ne, hne]
        · simp [Array.setIfInBounds, h1, h2, Array.getD]
      · simp [Array.setIfInBounds, h1, Array.getD]
  unfold WasmMem.storeBytesNat
  simp only [hb, ↓reduceIte]
  refine ⟨{ mem with bytes := WasmMem.storeBytesNat.go ea w 0 v mem.bytes }, rfl, rfl,
          hgo_size 0 v mem.bytes, fun addr hout => hgo_out 0 v mem.bytes addr (by simpa using hout)⟩

private theorem loadBytesNat_eq_of_agree {m1 m2 : WasmMem} {ea w : Nat}
    (hsz : m1.bytes.size = m2.bytes.size)
    (hag : ∀ addr, ea ≤ addr ∧ addr < ea + w → m1.bytes.getD addr 0 = m2.bytes.getD addr 0) :
    m1.loadBytesNat ea w = m2.loadBytesNat ea w := by
  have hgo : ∀ (k acc : Nat),
      (∀ addr, ea ≤ addr ∧ addr < ea + k → m1.bytes.getD addr 0 = m2.bytes.getD addr 0) →
      WasmMem.loadBytesNat.go m1 ea k acc = WasmMem.loadBytesNat.go m2 ea k acc := by
    intro k
    induction k with
    | zero => intro _ _; rfl
    | succ k' ih =>
      intro acc hk
      unfold WasmMem.loadBytesNat.go
      rw [hk (ea + k') ⟨by omega, by omega⟩]
      exact ih _ (fun addr ha => hk addr ⟨ha.1, by omega⟩)
  unfold WasmMem.loadBytesNat
  rw [hsz]
  split
  · congr 1; exact hgo w 0 hag
  · rfl

private theorem memHasU32s_preserve {m1 m2 : WasmMem} {base : Nat} {xs : List (BitVec 32)}
    (hsz : m1.bytes.size = m2.bytes.size)
    (hag : ∀ addr, base ≤ addr ∧ addr < base + 4 * xs.length → m2.bytes.getD addr 0 = m1.bytes.getD addr 0)
    (hxs : MemHasU32s m1 base xs) :
    MemHasU32s m2 base xs := by
  intro k hk
  rw [← hxs k hk]
  exact (loadBytesNat_eq_of_agree hsz (fun addr ha =>
    (hag addr ⟨by omega, by omega⟩).symm)).symm

private theorem loadBytesNat_go_shift (mem : WasmMem) (ea k acc : Nat) :
    WasmMem.loadBytesNat.go mem ea k acc =
      acc * 256 ^ k + WasmMem.loadBytesNat.go mem ea k 0 := by
  induction k generalizing acc with
  | zero => simp [WasmMem.loadBytesNat.go]
  | succ k' ih =>
    unfold WasmMem.loadBytesNat.go
    rw [ih (acc * 256 + (mem.bytes.getD (ea + k') 0).toNat),
        ih (0 * 256 + (mem.bytes.getD (ea + k') 0).toNat)]
    have hpow : 256 ^ (k' + 1) = 256 * 256 ^ k' := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow, Nat.add_mul, Nat.mul_assoc, Nat.zero_mul, Nat.zero_add, Nat.add_assoc]

private theorem loadBytesNat_go_split (mem : WasmMem) (ea a b acc : Nat) :
    WasmMem.loadBytesNat.go mem ea (a + b) acc =
      WasmMem.loadBytesNat.go mem ea a (WasmMem.loadBytesNat.go mem (ea + a) b acc) := by
  induction b generalizing acc with
  | zero => simp [WasmMem.loadBytesNat.go]
  | succ b' ih =>
    rw [← Nat.add_assoc]
    conv => lhs; unfold WasmMem.loadBytesNat.go
    conv => rhs; arg 4; unfold WasmMem.loadBytesNat.go
    have haddr : ea + (a + b') = ea + a + b' := by omega
    rw [haddr]
    exact ih _

private theorem readV128_four_u32s (mem : WasmMem) (ea : Nat) (r0 r1 r2 r3 : BitVec 32)
    (hb : ea + 16 ≤ mem.bytes.size)
    (h0 : mem.loadBytesNat ea 4 = .ok r0.toNat)
    (h1 : mem.loadBytesNat (ea + 4) 4 = .ok r1.toNat)
    (h2 : mem.loadBytesNat (ea + 8) 4 = .ok r2.toNat)
    (h3 : mem.loadBytesNat (ea + 12) 4 = .ok r3.toNat) :
    readV128 mem ea = .ok (mkI32x4 r0 r1 r2 r3) := by
  have extract4 : ∀ p v, p + 4 ≤ mem.bytes.size → mem.loadBytesNat p 4 = .ok v →
      WasmMem.loadBytesNat.go mem p 4 0 = v := by
    intro p v hp hload
    unfold WasmMem.loadBytesNat at hload
    simp only [hp, ↓reduceIte, Except.ok.injEq] at hload
    exact hload
  have g0 := extract4 ea r0.toNat (by omega) h0
  have g1 := extract4 (ea + 4) r1.toNat (by omega) h1
  have g2 := extract4 (ea + 8) r2.toNat (by omega) h2
  have g3 := extract4 (ea + 12) r3.toNat (by omega) h3
  unfold readV128 V128_BYTE_WIDTH WasmMem.loadBytesNat
  simp only [hb, ↓reduceIte, bind, Except.bind, pure, Except.pure, Except.ok.injEq]
  have h16 : WasmMem.loadBytesNat.go mem ea 16 0 =
      r0.toNat + r1.toNat * 2 ^ 32 + r2.toNat * 2 ^ 64 + r3.toNat * 2 ^ 96 := by
    have s1 := loadBytesNat_go_split mem ea 4 12 0
    have s2 := loadBytesNat_go_split mem (ea + 4) 4 8 0
    have s3 := loadBytesNat_go_split mem (ea + 8) 4 4 0
    have h44 : ea + 4 + 4 = ea + 8 := by omega
    have h84 : ea + 8 + 4 = ea + 12 := by omega
    rw [h44] at s2; rw [h84] at s3
    change WasmMem.loadBytesNat.go mem ea (4 + 12) 0 = _
    rw [s1, s2, s3,
        loadBytesNat_go_shift mem ea 4 _,
        loadBytesNat_go_shift mem (ea + 4) 4 _,
        loadBytesNat_go_shift mem (ea + 8) 4 _,
        g0, g1, g2, g3]
    have hp4 : (256 ^ 4 : Nat) = 2 ^ 32 := by decide
    rw [hp4]
    omega
  rw [h16]
  rfl

private theorem i64x2Splat_dup32 (avail : BitVec 32) :
    i64x2Splat (BitVec.shiftLeft (BitVec.zeroExtend 64 avail) ((32#64).toNat % 64) |||
                BitVec.zeroExtend 64 avail) =
      mkI32x4 avail avail avail avail := by
  have hsh : ((32#64).toNat % 64) = 32 := by decide
  rw [hsh]
  have hav : avail.toNat < 2 ^ 32 := avail.isLt
  have h64 : (BitVec.shiftLeft (BitVec.zeroExtend 64 avail) 32 |||
              BitVec.zeroExtend 64 avail).toNat = avail.toNat + avail.toNat * 2 ^ 32 := by
    have hlor : (BitVec.zeroExtend 64 avail <<< 32) ||| BitVec.zeroExtend 64 avail =
        BitVec.ofNat 64 (avail.toNat + avail.toNat * 2 ^ 32) := by
      apply BitVec.eq_of_getLsbD_eq
      intro idx hidx
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.zeroExtend,
                 BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat, hidx, decide_true, Bool.true_and]
      by_cases hlt : idx < 32
      · simp only [hlt, decide_true, Bool.not_true, Bool.false_and, Bool.false_or]
        have hdiv : (avail.toNat + avail.toNat * 2 ^ 32) / 2 ^ idx =
            avail.toNat / 2 ^ idx + avail.toNat * 2 ^ (32 - idx) := by
          have hp : (2 ^ 32 : Nat) = 2 ^ idx * 2 ^ (32 - idx) := by
            rw [← Nat.pow_add]; congr 1; omega
          rw [hp, ← Nat.mul_assoc, Nat.mul_comm avail.toNat (2 ^ idx), Nat.mul_assoc,
              Nat.add_mul_div_left _ _ (Nat.two_pow_pos idx)]
        have heven : avail.toNat * 2 ^ (32 - idx) % 2 = 0 := by
          have h2 : 2 ^ (32 - idx) = 2 * 2 ^ (32 - idx - 1) := by
            rw [← Nat.pow_succ']; congr 1; omega
          rw [h2, Nat.mul_left_comm, Nat.mul_mod_right]
        have hmod : (avail.toNat / 2 ^ idx + avail.toNat * 2 ^ (32 - idx)) % 2 =
            (avail.toNat / 2 ^ idx) % 2 := by omega
        rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.testBit,
            Nat.shiftRight_eq_div_pow, hdiv, Nat.and_comm 1 _, Nat.and_comm 1 _,
            Nat.and_one_is_mod, Nat.and_one_is_mod, hmod]
      · have hge : 32 ≤ idx := by omega
        have hltSub : idx - 32 < 64 := by omega
        have hmsb : avail.getLsbD idx = false := by
          rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow]
          have hpow : 2 ^ 32 ≤ 2 ^ idx := Nat.pow_le_pow_right (by omega) hge
          rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hav hpow)]
          decide
        have hdiv : (avail.toNat + avail.toNat * 2 ^ 32) / 2 ^ idx =
            avail.toNat / 2 ^ (idx - 32) := by
          have hp : (2 ^ idx : Nat) = 2 ^ 32 * 2 ^ (idx - 32) := by
            rw [← Nat.pow_add]; congr 1; omega
          rw [hp, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (by decide : 0 < 2 ^ 32),
              Nat.div_eq_of_lt hav, Nat.zero_add]
        simp only [hlt, decide_false, Bool.not_false, Bool.true_and, hltSub, hmsb, Bool.or_false]
        rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.testBit,
            Nat.shiftRight_eq_div_pow, hdiv]
        simp only [decide_true, Bool.true_and]
    change ((BitVec.zeroExtend 64 avail <<< 32) ||| BitVec.zeroExtend 64 avail).toNat = _
    rw [hlor, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold i64x2Splat mkI64x2 mkI32x4
  rw [h64]
  congr 1
  omega

private theorem extractLaneI32x4_v128And (a b : BitVec 128) (l : Nat) :
    extractLaneI32x4 (v128And a b) l = extractLaneI32x4 a l &&& extractLaneI32x4 b l := by
  unfold extractLaneI32x4 v128And
  apply BitVec.eq_of_getLsbD_eq
  intro idx hidx
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, hidx, decide_true, Bool.true_and]
  have htb : ∀ (x : BitVec 128), (x.toNat / 2 ^ (32 * l)).testBit idx = x.getLsbD (32 * l + idx) := by
    intro x
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← Nat.pow_add]
    simp [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow]
  rw [htb (a &&& b), htb a, htb b, BitVec.getLsbD_and]

private theorem simd_lane_match_eq (r0 r1 r2 r3 avail : BitVec 32) :
    let vreq := mkI32x4 r0 r1 r2 r3
    let vavail := mkI32x4 avail avail avail avail
    let veq := i32x4Eq (v128And vreq vavail) vreq
    (extractLaneI32x4 veq 0 &&& 1#32 = if (r0 &&& avail) == r0 then 1#32 else 0#32) ∧
    (extractLaneI32x4 veq 1 &&& 1#32 = if (r1 &&& avail) == r1 then 1#32 else 0#32) ∧
    (extractLaneI32x4 veq 2 &&& 1#32 = if (r2 &&& avail) == r2 then 1#32 else 0#32) ∧
    (extractLaneI32x4 veq 3 &&& 1#32 = if (r3 &&& avail) == r3 then 1#32 else 0#32) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [i32x4_eq_lanes _ _ 0 (by decide), extractLaneI32x4_v128And _ _ 0,
        extractLaneI32x4_mkI32x4 r0 r1 r2 r3 0 (by decide),
        extractLaneI32x4_mkI32x4 avail avail avail avail 0 (by decide)]
    cases ((r0 &&& avail) == r0) <;> decide
  · rw [i32x4_eq_lanes _ _ 1 (by decide), extractLaneI32x4_v128And _ _ 1,
        extractLaneI32x4_mkI32x4 r0 r1 r2 r3 1 (by decide),
        extractLaneI32x4_mkI32x4 avail avail avail avail 1 (by decide)]
    cases ((r1 &&& avail) == r1) <;> decide
  · rw [i32x4_eq_lanes _ _ 2 (by decide), extractLaneI32x4_v128And _ _ 2,
        extractLaneI32x4_mkI32x4 r0 r1 r2 r3 2 (by decide),
        extractLaneI32x4_mkI32x4 avail avail avail avail 2 (by decide)]
    cases ((r2 &&& avail) == r2) <;> decide
  · rw [i32x4_eq_lanes _ _ 3 (by decide), extractLaneI32x4_v128And _ _ 3,
        extractLaneI32x4_mkI32x4 r0 r1 r2 r3 3 (by decide),
        extractLaneI32x4_mkI32x4 avail avail avail avail 3 (by decide)]
    cases ((r3 &&& avail) == r3) <;> decide

private theorem boolToI32Simd_and_eq (req avail : BitVec 32) :
    boolToI32Simd ((req &&& avail) == req) =
      .i32 (if (req &&& avail) == req then 1#32 else 0#32) := by
  unfold boolToI32Simd
  split <;> rfl

private theorem matchBit_toByte (req avail : BitVec 32) :
    UInt8.ofNat ((if (req &&& avail) == req then (1#32 : BitVec 32) else 0#32).toNat % 256) =
      featureMaskByte avail req := by
  unfold featureMaskByte
  cases ((req &&& avail) == req) <;> decide

private theorem matchBit_toNat (req avail : BitVec 32) :
    (if (req &&& avail) == req then (1#32 : BitVec 32) else 0#32).toNat =
      (featureMaskByte avail req).toNat := by
  unfold featureMaskByte
  cases ((req &&& avail) == req) <;> decide

/-! ## 5. Universal Symbolic Execution Proofs for Scalar Level 3 Worker -/

/-- Partial row-write postcondition: bytes `[rowOut, rowOut + k)` hold `featureMaskByte avail catalog[j]`
    for every `j < k`. -/
def RowBytesWritten (mem : WasmMem) (rowOut : Nat) (avail : BitVec 32)
    (catalog : List (BitVec 32)) (k : Nat) : Prop :=
  ∀ (j : Nat) (hj : j < k) (hjc : j < catalog.length),
    mem.bytes.getD (rowOut + j) 0 = featureMaskByte avail catalog[j]

/-- Partial host-slice postcondition: for every host `h ∈ [hStart, hCur)` and every `j < J`,
    output byte `outBase + h * J + j` equals `featureMaskByte hosts[h] catalog[j]`. -/
def SliceBytesWritten (mem : WasmMem) (outBase : Nat) (hosts catalog : List (BitVec 32))
    (hStart hCur : Nat) : Prop :=
  ∀ (h : Nat) (_ : hStart ≤ h) (_ : h < hCur) (hh : h < hosts.length)
    (j : Nat) (hj : j < catalog.length),
    mem.bytes.getD (outBase + h * catalog.length + j) 0 =
      featureMaskByte hosts[h] catalog[j]

/-- Construct the scalar worker's 15-element local array cleanly. -/
def mkScalarLocals (availPtr reqPtr outBase scratchPtr hStart hEnd numRows
    h j avail req m rowOut rowCnt : Nat) (total : BitVec 64) : Array ValSimd :=
  #[ .i32 (BitVec.ofNat 32 availPtr)
   , .i32 (BitVec.ofNat 32 reqPtr)
   , .i32 (BitVec.ofNat 32 outBase)
   , .i32 (BitVec.ofNat 32 scratchPtr)
   , .i32 (BitVec.ofNat 32 hStart)
   , .i32 (BitVec.ofNat 32 hEnd)
   , .i32 (BitVec.ofNat 32 numRows)
   , .i32 (BitVec.ofNat 32 h)
   , .i32 (BitVec.ofNat 32 j)
   , .i32 (BitVec.ofNat 32 avail)
   , .i32 (BitVec.ofNat 32 req)
   , .i32 (BitVec.ofNat 32 m)
   , .i32 (BitVec.ofNat 32 rowOut)
   , .i32 (BitVec.ofNat 32 rowCnt)
   , .i64 total ]

private def scalarInnerBodySimd : List InstrSimd :=
  embedScalarInstrs scalarInnerBody

private def scalarOuterBodySimd : List InstrSimd :=
  embedScalarInstrs scalarOuterBody

private theorem list_range_add_aux (a b : Nat) :
    List.range (a + b) = List.range a ++ (List.range b).map (fun j => a + j) := by
  induction b with
  | zero => simp
  | succ b' ih =>
    rw [← Nat.add_assoc, List.range_succ, List.range_succ, List.map_append,
        List.map_singleton, ih, List.append_assoc]

/-- Convert `SliceBytesWritten` on `[sliceStart, sliceEnd)` into exact `readRegionBytes` equality! -/
private theorem readRegionBytes_eq_of_sliceBytesWritten {W : Nat} (H J pages : Nat) (i : Fin W)
    (layout : L3RegionLayout W) (hlay : mkMatrixL3Layout H J W pages = some layout)
    (hosts catalog : List (BitVec 32)) (hH : hosts.length = H) (hJ : catalog.length = J)
    (mem : WasmMem)
    (hslice : SliceBytesWritten mem (matrixOutBase H J) hosts catalog
      (sliceStart H W i.val) (sliceEnd H W i.val)) :
    readRegionBytes mem (layout.outputRegion i) =
      ((List.range (sliceEnd H W i.val - sliceStart H W i.val)).map
        (fun k => sliceStart H W i.val + k)).flatMap
        (fun h => match hosts[h]? with | some av => featureMaskRowRef av catalog | none => []) := by
  obtain ⟨hW, _, _, _, hlayEq⟩ := mkMatrixL3Layout_some_iff.mp hlay
  have hEndLeH : sliceEnd H W i.val ≤ H := sliceEnd_le_H H W i.val hW i.isLt
  have hdiff : sliceEnd H W i.val - sliceStart H W i.val = sliceHosts H W i.val := by
    unfold sliceEnd; omega
  rw [hlayEq, hdiff]
  dsimp only [buildMatrixL3Layout, readRegionBytes]
  have hrhs : ∀ (n base : Nat), base + n ≤ H →
      ((List.range n).map (fun k => base + k)).flatMap
        (fun h => match hosts[h]? with | some av => featureMaskRowRef av catalog | none => []) =
      (List.range (n * J)).map (fun t =>
        let h := base + t / J
        let j := t % J
        match hosts[h]?, catalog[j]? with
        | some av, some req => featureMaskByte av req
        | _, _ => 0) := by
    intro n
    induction n with
    | zero => intro base _; simp
    | succ n' ih =>
      intro base hbn
      rw [List.range_succ, List.map_append, List.map_singleton, List.flatMap_append,
          List.flatMap_singleton, ih base (by omega)]
      have hmul : (n' + 1) * J = n' * J + J := by rw [Nat.add_mul, Nat.one_mul]
      rw [hmul, list_range_add_aux (n' * J) J, List.map_append, List.map_map]
      congr 1
      have hlt : base + n' < hosts.length := by omega
      rw [List.getElem?_eq_getElem hlt]
      cases hJ0 : J with
      | zero =>
        have hcatNil : catalog = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hcatNil; rfl
      | succ j' =>
        have hJpos : 0 < j' + 1 := Nat.succ_pos j'
        apply List.ext_getElem
        · simp [featureMaskRowRef, hJ, hJ0]
        · intro j hj1 hj2
          simp only [List.length_map, List.length_range] at hj2
          have hjc : j < catalog.length := by omega
          simp only [featureMaskRowRef, List.getElem_map, List.getElem_range, Function.comp_apply]
          have hdiv : (n' * (j' + 1) + j) / (j' + 1) = n' := by
            rw [Nat.mul_comm, Nat.mul_add_div hJpos, Nat.div_eq_of_lt hj2, Nat.add_zero]
          have hmod : (n' * (j' + 1) + j) % (j' + 1) = j := by
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj2]
          rw [hdiv, hmod, List.getElem?_eq_getElem hlt, List.getElem?_eq_getElem hjc]
  rw [hrhs (sliceHosts H W i.val) (sliceStart H W i.val) (by unfold sliceEnd at hEndLeH; exact hEndLeH)]
  apply List.map_congr_left
  intro t ht
  simp only [List.mem_range] at ht
  have hJpos : 0 < J := Nat.pos_of_ne_zero (fun h0 => by subst h0; simp at ht)
  have hq : t / J < sliceHosts H W i.val := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact ht)
  have hr : t % J < J := Nat.mod_lt t hJpos
  have hhLo : sliceStart H W i.val ≤ sliceStart H W i.val + t / J := Nat.le_add_right _ _
  have hhHi : sliceStart H W i.val + t / J < sliceEnd H W i.val := by unfold sliceEnd; omega
  have hhLt : sliceStart H W i.val + t / J < hosts.length := by omega
  have hjLt : t % J < catalog.length := by omega
  dsimp only
  rw [List.getElem?_eq_getElem hhLt, List.getElem?_eq_getElem hjLt]
  have haddr : matrixOutBase H J + sliceStart H W i.val * J + t =
      matrixOutBase H J + (sliceStart H W i.val + t / J) * catalog.length + t % J := by
    rw [hJ, Nat.add_mul]
    have hdm := Nat.div_add_mod t J
    rw [Nat.mul_comm] at hdm
    omega
  rw [haddr]
  exact hslice (sliceStart H W i.val + t / J) hhLo hhHi hhLt (t % J) hjLt

private theorem scalarInner_locs_update (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : Nat)
    (a14 : BitVec 64) (v10 v11 v13 v8 : BitVec 32) :
    ((((mkScalarLocals a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14).set!
      10 (.i32 v10)).set! 11 (.i32 v11)).set! 13 (.i32 v13)).set! 8 (.i32 v8) =
    mkScalarLocals a0 a1 a2 a3 a4 a5 a6 a7 v8.toNat a9 v10.toNat v11.toNat a12 v13.toNat a14 := by
  simp only [mkScalarLocals, BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl

/-- One iteration of the scalar inner `j`-loop (`j < J`). -/
private theorem scalar_inner_iter {W : Nat} (H J pages : Nat) (i : Fin W)
    (layout : L3RegionLayout W) (hlay : mkMatrixL3Layout H J W pages = some layout)
    (hosts catalog : List (BitVec 32)) (hH : hosts.length = H) (hJ : catalog.length = J)
    (h : Nat) (hhLo : sliceStart H W i.val ≤ h) (hhHi : h < sliceEnd H W i.val)
    (j : Nat) (hj : j < J)
    (mem : WasmMem) (cost : WasmSimdCostVec)
    (hload : MatrixInputLoaded mem hosts catalog pages)
    (avail : BitVec 32) (reqPrev mPrev rowCnt : Nat) (total : BitVec 64)
    (hrc : rowCnt ≤ j)
    (hrow : RowBytesWritten mem (matrixOutBase H J + h * J) avail catalog j)
    (hslice : SliceBytesWritten mem (matrixOutBase H J) hosts catalog (sliceStart H W i.val) h)
    (outerLabels : List LabelFrameSimd) :
    let mMod := (mkMatrixL3ScalarMod pages).toExecModule
    let scrPtr := matrixScratchBase H J + 4 * sliceStart H W i.val
    let rowOut := matrixOutBase H J + h * J
    let locs := mkScalarLocals 0 (matrixReqPtr H) (matrixOutBase H J) scrPtr
      (sliceStart H W i.val) (sliceEnd H W i.val) J h j avail.toNat reqPrev mPrev rowOut rowCnt total
    let lbl := { kind := .loop scalarInnerBodySimd, arity := 0, resultArity := 0,
                 vals := [], rest := scalarInnerBodySimd }
    ∃ mem' cost' evs req' m',
      SafeSteps mMod layout i 31
        (mkExecState mem cost locs (lbl :: outerLabels))
        (mkExecState mem' cost'
          (mkScalarLocals 0 (matrixReqPtr H) (matrixOutBase H J) scrPtr
            (sliceStart H W i.val) (sliceEnd H W i.val) J h (j + 1) avail.toNat req' m' rowOut
            (rowCnt + (featureMaskByte avail (catalog[j]'(by omega))).toNat) total)
          (lbl :: outerLabels))
        evs ∧
      MatrixInputLoaded mem' hosts catalog pages ∧
      RowBytesWritten mem' rowOut avail catalog (j + 1) ∧
      SliceBytesWritten mem' (matrixOutBase H J) hosts catalog (sliceStart H W i.val) h := by
  dsimp only
  obtain ⟨hW, _, _, _, _, hfit, _, hmemLt32, halign, hscrFit, hinFit, _⟩ :=
    mkMatrixL3Layout_bounds hlay
  obtain ⟨_, _, _, _, hlayEq⟩ := mkMatrixL3Layout_some_iff.mp hlay
  have hhLtH : h < H := Nat.lt_of_lt_of_le hhHi (sliceEnd_le_H H W i.val hW i.isLt)
  have h4j : 4 * j < 2 ^ 32 := by omega
  have hjLt32 : j < 2 ^ 32 := by omega
  have hJLt32 : J < 2 ^ 32 := by omega
  have hreqAddrLt32 : matrixReqPtr H + 4 * j < 2 ^ 32 := by unfold matrixReqPtr; omega
  have hrowOutLt32 : matrixOutBase H J + h * J + j < 2 ^ 32 := by
    have hmul : (h + 1) * J ≤ H * J := Nat.mul_le_mul_right J hhLtH
    rw [Nat.add_mul, Nat.one_mul] at hmul; omega
  have hreqVal : mem.loadBytesNat (matrixReqPtr H + 4 * j) 4 =
      .ok (catalog[j]'(by omega)).toNat := by
    simpa [hH] using hload.catalogOk j (by omega)
  let reqBv : BitVec 32 := catalog[j]'(by omega)
  let mBv : BitVec 32 := if (reqBv &&& avail) == reqBv then 1#32 else 0#32
  have hmNat : mBv.toNat = (featureMaskByte avail reqBv).toNat := matchBit_toNat reqBv avail
  have hstBound : matrixOutBase H J + h * J + j + 1 ≤ mem.bytes.size := by
    rw [hload.sizeEq]
    have hmul : (h + 1) * J ≤ H * J := Nat.mul_le_mul_right J hhLtH
    rw [Nat.add_mul, Nat.one_mul] at hmul
    unfold matrixL3TotalBytes at hfit; omega
  obtain ⟨mem', hstoreEq, hpg', hsz', hgetSelf, hgetNe⟩ :=
    storeByte1_spec mem (matrixOutBase H J + h * J + j) mBv.toNat hstBound
  have hReqInI : layout.inputRegion.containsRange (matrixReqPtr H + 4 * j) 4 := by
    rw [hlayEq]; dsimp [ByteRegion.containsRange, buildMatrixL3Layout, matrixReqPtr, matrixInputBytes]; omega
  have hOutInO : (layout.outputRegion i).containsRange (matrixOutBase H J + h * J + j) 1 := by
    rw [hlayEq]; dsimp [ByteRegion.containsRange, buildMatrixL3Layout]
    have h1 : sliceStart H W i.val * J ≤ h * J := Nat.mul_le_mul_right J hhLo
    have h2 : (h + 1) * J ≤ sliceEnd H W i.val * J := Nat.mul_le_mul_right J hhHi
    have h3 : sliceStart H W i.val * J + sliceHosts H W i.val * J = sliceEnd H W i.val * J := by
      unfold sliceEnd; rw [Nat.add_mul]
    rw [Nat.add_mul, Nat.one_mul] at h2; omega
  have hgeFalse : decide ((BitVec.ofNat 32 j).toNat ≥ (BitVec.ofNat 32 J).toNat) = false := by
    rw [bv32_toNat_ofNat_lt hjLt32, bv32_toNat_ofNat_lt hJLt32]; simp; omega
  have hbrFalse : ((if decide ((BitVec.ofNat 32 j).toNat ≥ (BitVec.ofNat 32 J).toNat) then 1#32 else 0#32) != 0#32) = false := by
    rw [hgeFalse]; decide
  have hreqAddrEq : (BitVec.ofNat 32 (matrixReqPtr H) +
      BitVec.shiftLeft (BitVec.ofNat 32 j) ((2#32).toNat % 32)).toNat + 0 =
      matrixReqPtr H + 4 * j := by
    rw [bv32_shl2_ofNat_lt h4j, bv32_add_ofNat_lt hreqAddrLt32,
        bv32_toNat_ofNat_lt hreqAddrLt32, Nat.add_zero]
  have havEq : BitVec.ofNat 32 avail.toNat = avail := by simp
  have hreqEq : BitVec.ofNat 32 (catalog[j]'(by omega)).toNat = reqBv := by simp [reqBv]
  have houtAddrEq : (BitVec.ofNat 32 (matrixOutBase H J + h * J) + BitVec.ofNat 32 j).toNat + 0 =
      matrixOutBase H J + h * J + j := by
    rw [bv32_add_ofNat_lt hrowOutLt32, bv32_toNat_ofNat_lt hrowOutLt32, Nat.add_zero]
  have hrcAdd : BitVec.ofNat 32 rowCnt + mBv = BitVec.ofNat 32 (rowCnt + mBv.toNat) := by
    have hmle : mBv.toNat ≤ 1 := by dsimp only [mBv]; cases ((reqBv &&& avail) == reqBv) <;> decide
    calc BitVec.ofNat 32 rowCnt + mBv
        = BitVec.ofNat 32 rowCnt + BitVec.ofNat 32 mBv.toNat := by simp
      _ = BitVec.ofNat 32 (rowCnt + mBv.toNat) := bv32_add_ofNat_lt (by omega)
  have hjAdd : BitVec.ofNat 32 j + 1#32 = BitVec.ofNat 32 (j + 1) := bv32_add_ofNat_lt (by omega)
  have hload' : MatrixInputLoaded mem' hosts catalog pages :=
    { pagesEq := hpg'.trans hload.pagesEq
      sizeEq  := hsz'.trans hload.sizeEq
      hostsOk := memHasU32s_preserve hsz'.symm
        (fun addr ha => hgetNe addr (by unfold matrixOutBase matrixInputBytes; omega)) hload.hostsOk
      catalogOk := memHasU32s_preserve hsz'.symm
        (fun addr ha => hgetNe addr (by unfold matrixReqPtr matrixOutBase matrixInputBytes at *; omega))
        hload.catalogOk }
  have hrow' : RowBytesWritten mem' (matrixOutBase H J + h * J) avail catalog (j + 1) := by
    intro j' hj' hjc
    by_cases heq : j' = j
    · subst heq; rw [hgetSelf]; exact matchBit_toByte reqBv avail
    · rw [hgetNe (matrixOutBase H J + h * J + j') (by omega)]; exact hrow j' (by omega) hjc
  have hslice' : SliceBytesWritten mem' (matrixOutBase H J) hosts catalog (sliceStart H W i.val) h := by
    intro h' hlo hhi hh' j' hj'
    have hlt : h' * J + j' < h * J + j := by
      have h1 : (h' + 1) * J ≤ h * J := Nat.mul_le_mul_right J hhi
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    rw [hgetNe (matrixOutBase H J + h' * catalog.length + j') (by rw [hJ]; omega)]
    exact hslice h' hlo hhi hh' j' hj'
  have hsteps : ∃ cost',
      SafeSteps (mkMatrixL3ScalarMod pages).toExecModule layout i 31
        (mkExecState mem cost
          (mkScalarLocals 0 (matrixReqPtr H) (matrixOutBase H J)
            (matrixScratchBase H J + 4 * sliceStart H W i.val)
            (sliceStart H W i.val) (sliceEnd H W i.val) J h j avail.toNat reqPrev mPrev
            (matrixOutBase H J + h * J) rowCnt total)
          ({ kind := .loop scalarInnerBodySimd, arity := 0, resultArity := 0,
             vals := [], rest := scalarInnerBodySimd } :: outerLabels))
        (mkExecState mem' cost'
          (mkScalarLocals 0 (matrixReqPtr H) (matrixOutBase H J)
            (matrixScratchBase H J + 4 * sliceStart H W i.val)
            (sliceStart H W i.val) (sliceEnd H W i.val) J h (j + 1) avail.toNat reqBv.toNat mBv.toNat
            (matrixOutBase H J + h * J)
            (rowCnt + (featureMaskByte avail (catalog[j]'(by omega))).toNat) total)
          ({ kind := .loop scalarInnerBodySimd, arity := 0, resultArity := 0,
             vals := [], rest := scalarInnerBodySimd } :: outerLabels))
        [.branch false, .memLoad (matrixReqPtr H + 4 * j) 4,
         .memStore (matrixOutBase H J + h * J + j) 1, .br 0] := by
    constructor
    dsimp only [scalarInnerBodySimd, scalarInnerBody, embedScalarInstrs, embedScalarInstr]
    repeat (first | apply ss_local_get rfl | apply ss_local_set rfl | apply ss_i32_const | apply ss_i64_const | apply ss_i32_add | apply ss_i32_sub | apply ss_i32_mul | apply ss_i32_shl | apply ss_i32_and | apply ss_i32_eq | apply ss_i32_ge_u | apply ss_i32_gt_u | apply ss_i64_extend_i32_u | apply ss_i64_shl | apply ss_i64_or | apply ss_i64_add | apply ss_i64x2_splat | apply ss_v128_and | apply ss_i32x4_eq | apply ss_i32x4_extract_lane rfl | apply ss_block_empty | apply ss_loop_empty)
    apply ss_br_if_false hbrFalse
    repeat (first | apply ss_local_get rfl | apply ss_local_set rfl | apply ss_i32_const | apply ss_i64_const | apply ss_i32_add | apply ss_i32_sub | apply ss_i32_mul | apply ss_i32_shl | apply ss_i32_and | apply ss_i32_eq | apply ss_i32_ge_u | apply ss_i32_gt_u | apply ss_i64_extend_i32_u | apply ss_i64_shl | apply ss_i64_or | apply ss_i64_add | apply ss_i64x2_splat | apply ss_v128_and | apply ss_i32x4_eq | apply ss_i32x4_extract_lane rfl | apply ss_block_empty | apply ss_loop_empty)
    apply ss_i32_load hreqAddrEq hreqVal (workerAccessSafe_memLoad_input hReqInI)
    repeat (first | apply ss_local_get rfl | apply ss_local_set rfl | apply ss_i32_const | apply ss_i64_const | apply ss_i32_add | apply ss_i32_sub | apply ss_i32_mul | apply ss_i32_shl | apply ss_i32_and | apply ss_i32_eq | apply ss_i32_ge_u | apply ss_i32_gt_u | apply ss_i64_extend_i32_u | apply ss_i64_shl | apply ss_i64_or | apply ss_i64_add | apply ss_i64x2_splat | apply ss_v128_and | apply ss_i32x4_eq | apply ss_i32x4_extract_lane rfl | apply ss_block_empty | apply ss_loop_empty)
    apply ss_i32_store8 houtAddrEq
      (by simpa only [hreqEq, havEq] using hstoreEq)
      (workerAccessSafe_memStore_output hOutInO)
    repeat (first | apply ss_local_get rfl | apply ss_local_set rfl | apply ss_i32_const | apply ss_i64_const | apply ss_i32_add | apply ss_i32_sub | apply ss_i32_mul | apply ss_i32_shl | apply ss_i32_and | apply ss_i32_eq | apply ss_i32_ge_u | apply ss_i32_gt_u | apply ss_i64_extend_i32_u | apply ss_i64_shl | apply ss_i64_or | apply ss_i64_add | apply ss_i64x2_splat | apply ss_v128_and | apply ss_i32x4_eq | apply ss_i32x4_extract_lane rfl | apply ss_block_empty | apply ss_loop_empty)
    apply ss_br_0_loop
    rw [scalarInner_locs_update]
    simp only [hreqEq, havEq, hjAdd, bv32_toNat_ofNat_lt (by omega : j + 1 < 2 ^ 32)]
    have hrcEq' : (BitVec.ofNat 32 rowCnt +
        (if (reqBv &&& avail) == reqBv then 1#32 else 0#32)).toNat =
        rowCnt + (featureMaskByte avail (catalog[j]'(by omega))).toNat := by
      change (BitVec.ofNat 32 rowCnt + mBv).toNat = rowCnt + (featureMaskByte avail reqBv).toNat
      have hmle : mBv.toNat ≤ 1 := by dsimp only [mBv]; cases ((reqBv &&& avail) == reqBv) <;> decide
      rw [hrcAdd, bv32_toNat_ofNat_lt (by omega), hmNat]
    rw [hrcEq']
    exact SafeSteps.refl _ _ _ _
  obtain ⟨cost', hst⟩ := hsteps
  exact ⟨mem', cost', _, reqBv.toNat, mBv.toNat, hst, hload', hrow', hslice'⟩

private theorem bv64_zeroExtend_ofNat_lt32 {n : Nat} (h : n < 2 ^ 32) :
    BitVec.zeroExtend 64 (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h,
        Nat.mod_eq_of_lt (Nat.lt_trans h (by decide : 2 ^ 32 < 2 ^ 64))]

private theorem bv64_ofNat_add (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.mod_add_mod]

/-- Complete scalar inner `j`-loop induction from `j` to `J` (exiting the inner `block`). -/
private theorem scalar_inner_loop {W : Nat} (H J pages : Nat) (i : Fin W)
    (layout : L3RegionLayout W) (hlay : mkMatrixL3Layout H J W pages = some layout)
    (hosts catalog : List (BitVec 32)) (hH : hosts.length = H) (hJ : catalog.length = J)
    (h : Nat) (hhLo : sliceStart H W i.val ≤ h) (hhHi : h < sliceEnd H W i.val)
    (avail : BitVec 32) (outerRest : List InstrSimd) (outerLabels : List LabelFrameSimd) :
    ∀ (rem j reqPrev mPrev rowCnt : Nat) (total : BitVec 64) (mem : WasmMem) (cost : WasmSimdCostVec),
      j + rem = J →
      rowCnt ≤ j →
      rowCnt = hostRowMatchCount avail (catalog.take j) →
      MatrixInputLoaded mem hosts catalog pages →
      RowBytesWritten mem (matrixOutBase H J + h * J) avail catalog j →
      SliceBytesWritten mem (matrixOutBase H J) hosts catalog (sliceStart H W i.val) h →
      let mMod := (mkMatrixL3ScalarMod pages).toExecModule
      let scrPtr := matrixScratchBase H J + 4 * sliceStart H W i.val
      let rowOut := matrixOutBase H J + h * J
      let locs := mkScalarLocals 0 (matrixReqPtr H) (matrixOutBase H J) scrPtr
        (sliceStart H W i.val) (sliceEnd H W i.val) J h j avail.toNat reqPrev mPrev rowOut rowCnt total
      let innerLbl := { kind := .loop scalarInnerBodySimd, arity := 0, resultArity := 0,
                        vals := [], rest := scalarInnerBodySimd }
      let blkLbl := { kind := .block, arity := 0, resultArity := 0, vals := [], rest := [] }
      let parLbl := { kind := .loop scalarOuterBodySimd, arity := 0, resultArity := 0,
                      vals := [], rest := outerRest }
      ∃ mem' cost' evs req' m' rowCnt',
        SafeSteps mMod layout i (31 * rem + 4)
          (mkExecState mem cost locs (innerLbl :: blkLbl :: parLbl :: outerLabels))
          (mkExecState mem' cost'
            (mkScalarLocals 0 (matrixReqPtr H) (matrixOutBase H J) scrPtr
              (sliceStart H W i.val) (sliceEnd H W i.val) J h J avail.toNat req' m' rowOut rowCnt' total)
            (parLbl :: outerLabels))
          evs ∧
        rowCnt' ≤ J ∧
        rowCnt' = hostRowMatchCount avail catalog ∧
        MatrixInputLoaded mem' hosts catalog pages ∧
        RowBytesWritten mem' rowOut avail catalog J ∧
        SliceBytesWritten mem' (matrixOutBase H J) hosts catalog (sliceStart H W i.val) h := by
  intro rem
  induction rem with
  | zero =>
    intro j reqPrev mPrev rowCnt total mem cost hsum hrc hrcEq hload hrow hslice
    dsimp only
    have hjEq : j = J := by omega
    subst j
    have hbrTrue : ((if decide ((BitVec.ofNat 32 J).toNat ≥ (BitVec.ofNat 32 J).toNat) then 1#32 else 0#32) != 0#32) = true := by
      simp
    have hsteps : ∃ cost',
        SafeSteps (mkMatrixL3ScalarMod pages).toExecModule layout i 4
          (mkExecState mem cost
            (mkScalarLocals 0 (matrixReqPtr H) (matrixOutBase H J)
              (matrixScratchBase H J + 4 * sliceStart H W i.val)
              (sliceStart H W i.val) (sliceEnd H W i.val) J h J avail.toNat reqPrev mPrev
              (matrixOutBase H J + h * J) rowCnt total)
            ({ kind := .loop scalarInnerBodySimd, arity := 0, resultArity := 0,
               vals := [], rest := scalarInnerBodySimd } ::
             { kind := .block, arity := 0, resultArity := 0, vals := [], rest := [] } ::
             { kind := .loop scalarOuterBodySimd, arity := 0, resultArity := 0,
               vals := [], rest := outerRest } :: outerLabels))
          (mkExecState mem cost'
            (mkScalarLocals 0 (matrixReqPtr H) (matrixOutBase H J)
              (matrixScratchBase H J + 4 * sliceStart H W i.val)
              (sliceStart H W i.val) (sliceEnd H W i.val) J h J avail.toNat reqPrev mPrev
              (matrixOutBase H J + h * J) rowCnt total)
            ({ kind := .loop scalarOuterBodySimd, arity := 0, resultArity := 0,
               vals := [], rest := outerRest } :: outerLabels))
          [.branch true, .br 1] := by
      constructor
      dsimp only [scalarInnerBodySimd, scalarInnerBody, embedScalarInstrs, embedScalarInstr]
      repeat (first | apply ss_local_get rfl | apply ss_local_set rfl | apply ss_i32_const | apply ss_i64_const | apply ss_i32_add | apply ss_i32_sub | apply ss_i32_mul | apply ss_i32_shl | apply ss_i32_and | apply ss_i32_eq | apply ss_i32_ge_u | apply ss_i32_gt_u | apply ss_i64_extend_i32_u | apply ss_i64_shl | apply ss_i64_or | apply ss_i64_add | apply ss_i64x2_splat | apply ss_v128_and | apply ss_i32x4_eq | apply ss_i32x4_extract_lane rfl | apply ss_block_empty | apply ss_loop_empty)
      apply ss_br_if_true_exit1 hbrTrue
      exact SafeSteps.refl _ _ _ _
    obtain ⟨cost', hst⟩ := hsteps
    have htake : catalog.take J = catalog := by rw [← hJ, List.take_length]
    exact ⟨mem, cost', _, reqPrev, mPrev, rowCnt, hst, hrc, by rwa [htake] at hrcEq, hload, hrow, hslice⟩
  | succ rem' ih =>
    intro j reqPrev mPrev rowCnt total mem cost hsum hrc hrcEq hload hrow hslice
    obtain ⟨mem1, cost1, evs1, req1, m1, hs1, hload1, hrow1, hslice1⟩ :=
      scalar_inner_iter H J pages i layout hlay hosts catalog hH hJ h hhLo hhHi j (by omega)
        mem cost hload avail reqPrev mPrev rowCnt total hrc hrow hslice _
    have hmle : (featureMaskByte avail (catalog[j]'(by omega))).toNat ≤ 1 := by
      unfold featureMaskByte; split <;> decide
    have hrcEq1 : rowCnt + (featureMaskByte avail (catalog[j]'(by omega))).toNat =
        hostRowMatchCount avail (catalog.take (j + 1)) := by
      rw [hrcEq, ← hostRowMatchCount_take_succ avail catalog j (by omega)]
    obtain ⟨mem2, cost2, evs2, req2, m2, rowCnt2, hs2, hrc2, hrc2Eq, hload2, hrow2, hslice2⟩ :=
      ih (j + 1) req1 m1 (rowCnt + (featureMaskByte avail (catalog[j]'(by omega))).toNat) total
        mem1 cost1 (by omega) (by omega) hrcEq1 hload1 hrow1 hslice1
    have hcnt : 31 + (31 * rem' + 4) = 31 * (rem' + 1) + 4 := by omega
    refine ⟨mem2, cost2, evs1 ++ evs2, req2, m2, rowCnt2, ?_, hrc2, hrc2Eq, hload2, hrow2, hslice2⟩
    rw [← hcnt]
    exact hs1.trans hs2

/-- Complete scalar outer `h`-loop induction from `h` to `sliceEnd H W i.val`. -/
private theorem scalar_outer_loop {W : Nat} (H J pages : Nat) (i : Fin W)
    (layout : L3RegionLayout W) (hlay : mkMatrixL3Layout H J W pages = some layout)
    (hosts catalog : List (BitVec 32)) (hH : hosts.length = H) (hJ : catalog.length = J)
    (funcRest : List InstrSimd) :
    ∀ (rem h jPrev avPrev reqPrev mPrev rowOutPrev rowCntPrev : Nat) (total : BitVec 64)
      (mem : WasmMem) (cost : WasmSimdCostVec),
      sliceStart H W i.val ≤ h →
      h + rem = sliceEnd H W i.val →
      total = BitVec.ofNat 64 (sliceMatchCount hosts catalog (sliceStart H W i.val) h) →
      MatrixInputLoaded mem hosts catalog pages →
      SliceBytesWritten mem (matrixOutBase H J) hosts catalog (sliceStart H W i.val) h →
      let mMod := (mkMatrixL3ScalarMod pages).toExecModule
      let scrPtr := matrixScratchBase H J + 4 * sliceStart H W i.val
      let locs := mkScalarLocals 0 (matrixReqPtr H) (matrixOutBase H J) scrPtr
        (sliceStart H W i.val) (sliceEnd H W i.val) J h jPrev avPrev reqPrev mPrev rowOutPrev rowCntPrev total
      let outerLbl := { kind := .loop scalarOuterBodySimd, arity := 0, resultArity := 0,
                        vals := [], rest := scalarOuterBodySimd }
      let blkLbl := { kind := .block, arity := 0, resultArity := 0, vals := [], rest := [] }
      let fnLbl := { kind := .func, arity := 1, resultArity := 1, vals := [], rest := funcRest }
      ∃ n mem' cost' evs locs' total',
        n ≤ rem * (31 * J + 50) + 4 ∧
        SafeSteps mMod layout i n
          (mkExecState mem cost locs [outerLbl, blkLbl, fnLbl])
          (mkExecState mem' cost' locs' [fnLbl])
          evs ∧
        locs'[14]? = some (.i64 total') ∧
        total' = BitVec.ofNat 64 (sliceMatchCount hosts catalog (sliceStart H W i.val) (sliceEnd H W i.val)) ∧
        MatrixInputLoaded mem' hosts catalog pages ∧
        SliceBytesWritten mem' (matrixOutBase H J) hosts catalog (sliceStart H W i.val) (sliceEnd H W i.val) := by
  intro rem
  induction rem with
  | zero =>
    intro h jPrev avPrev reqPrev mPrev rowOutPrev rowCntPrev total mem cost hlo hsum htot hload hslice
    dsimp only
    have hhEq : h = sliceEnd H W i.val := by omega
    subst h
    have hbrTrue : ((if decide ((BitVec.ofNat 32 (sliceEnd H W i.val)).toNat ≥
        (BitVec.ofNat 32 (sliceEnd H W i.val)).toNat) then 1#32 else 0#32) != 0#32) = true := by
      simp
    let locs := mkScalarLocals 0 (matrixReqPtr H) (matrixOutBase H J)
      (matrixScratchBase H J + 4 * sliceStart H W i.val)
      (sliceStart H W i.val) (sliceEnd H W i.val) J (sliceEnd H W i.val)
      jPrev avPrev reqPrev mPrev rowOutPrev rowCntPrev total
    have hsteps : ∃ cost',
        SafeSteps (mkMatrixL3ScalarMod pages).toExecModule layout i 4
          (mkExecState mem cost locs
            [{ kind := .loop scalarOuterBodySimd, arity := 0, resultArity := 0,
               vals := [], rest := scalarOuterBodySimd },
             { kind := .block, arity := 0, resultArity := 0, vals := [], rest := [] },
             { kind := .func, arity := 1, resultArity := 1, vals := [], rest := funcRest }])
          (mkExecState mem cost' locs
            [{ kind := .func, arity := 1, resultArity := 1, vals := [], rest := funcRest }])
          [.branch true, .br 1] := by
      constructor
      dsimp only [scalarOuterBodySimd, scalarOuterBody, embedScalarInstrs, embedScalarInstr]
      repeat (first | apply ss_local_get rfl | apply ss_local_set rfl | apply ss_i32_const | apply ss_i64_const | apply ss_i32_add | apply ss_i32_sub | apply ss_i32_mul | apply ss_i32_shl | apply ss_i32_and | apply ss_i32_eq | apply ss_i32_ge_u | apply ss_i32_gt_u | apply ss_i64_extend_i32_u | apply ss_i64_shl | apply ss_i64_or | apply ss_i64_add | apply ss_i64x2_splat | apply ss_v128_and | apply ss_i32x4_eq | apply ss_i32x4_extract_lane rfl | apply ss_block_empty | apply ss_loop_empty)
      apply ss_br_if_true_exit1 hbrTrue
      exact SafeSteps.refl _ _ _ _
    obtain ⟨cost', hst⟩ := hsteps
    exact ⟨4, mem, cost', _, locs, total, by omega, hst, rfl, htot, hload, hslice⟩
  | succ rem' ih =>
    intro h jPrev avPrev reqPrev mPrev rowOutPrev rowCntPrev total mem cost hlo hsum htot hload hslice
    obtain ⟨hW, _, _, _, _, hfit, _, hmemLt32, halign, hscrFit, hinFit, _⟩ :=
      mkMatrixL3Layout_bounds hlay
    obtain ⟨_, _, _, _, hlayEq⟩ := mkMatrixL3Layout_some_iff.mp hlay
    have hhHi : h < sliceEnd H W i.val := by omega
    have hhLtH : h < H := Nat.lt_of_lt_of_le hhHi (sliceEnd_le_H H W i.val hW i.isLt)
    have hEndLeH : sliceEnd H W i.val ≤ H := sliceEnd_le_H H W i.val hW i.isLt
    have h4h : 4 * h < 2 ^ 32 := by omega
    have hgeFalse : decide ((BitVec.ofNat 32 h).toNat ≥
        (BitVec.ofNat 32 (sliceEnd H W i.val)).toNat) = false := by
      rw [bv32_toNat_ofNat_lt (by omega), bv32_toNat_ofNat_lt (by omega)]; simp; omega
    let availBv : BitVec 32 := hosts[h]'(by omega)
    have havLoad : mem.loadBytesNat (4 * h) 4 = .ok availBv.toNat := by
      have := hload.hostsOk h (by omega); simpa using this
    have havAddrEq : (BitVec.ofNat 32 0 +
        BitVec.shiftLeft (BitVec.ofNat 32 h) ((2#32).toNat % 32)).toNat + 0 = 4 * h := by
      rw [bv32_shl2_ofNat_lt h4h, bv32_add_ofNat_lt (by omega),
          bv32_toNat_ofNat_lt (by omega), Nat.zero_add, Nat.add_zero]
    have havInI : layout.inputRegion.containsRange (4 * h) 4 := by
      rw [hlayEq]; dsimp [ByteRegion.containsRange, buildMatrixL3Layout, matrixInputBytes]; omega
    have hrowOutEq : BitVec.ofNat 32 (matrixOutBase H J) +
        BitVec.ofNat 32 h * BitVec.ofNat 32 J = BitVec.ofNat 32 (matrixOutBase H J + h * J) := by
      have hmul : h * J ≤ H * J := Nat.mul_le_mul_right J (Nat.le_of_lt hhLtH)
      rw [bv32_mul_ofNat_lt (by omega) (by omega) (by omega)]
      exact bv32_add_ofNat_lt (by omega)
    let scrPtr := matrixScratchBase H J + 4 * sliceStart H W i.val
    let outerLbl : LabelFrameSimd :=
      { kind := .loop scalarOuterBodySimd, arity := 0, resultArity := 0, vals := [], rest := scalarOuterBodySimd }
    let blkLbl : LabelFrameSimd := { kind := .block, arity := 0, resultArity := 0, vals := [], rest := [] }
    let fnLbl : LabelFrameSimd := { kind := .func, arity := 1, resultArity := 1, vals := [], rest := funcRest }
    let afterInnerRest : List InstrSimd :=
      [ .local_get 3, .local_get 7, .local_get 4, .i32_sub
      , .i32_const 2#32, .i32_shl, .i32_add
      , .local_get 13, .i32_store { align := 2, offset := 0 }
      , .local_get 14, .local_get 13, .i64_extend_i32_u, .i64_add, .local_set 14
      , .local_get 7, .i32_const 1#32, .i32_add, .local_set 7
      , .br 0 ]
    let innerLbl : LabelFrameSimd :=
      { kind := .loop scalarInnerBodySimd, arity := 0, resultArity := 0, vals := [], rest := scalarInnerBodySimd }
    let parLbl : LabelFrameSimd :=
      { kind := .loop scalarOuterBodySimd, arity := 0, resultArity := 0, vals := [], rest := afterInnerRest }
    -- Prologue (23 steps): enter inner loop
    have hPrologue : ∃ cost0,
        SafeSteps (mkMatrixL3ScalarMod pages).toExecModule layout i 23
          (mkExecState mem cost
            (mkScalarLocals 0 (matrixReqPtr H) (matrixOutBase H J) scrPtr
              (sliceStart H W i.val) (sliceEnd H W i.val) J h jPrev avPrev reqPrev mPrev rowOutPrev rowCntPrev total)
            [outerLbl, blkLbl, fnLbl])
          (mkExecState mem cost0
            (mkScalarLocals 0 (matrixReqPtr H) (matrixOutBase H J) scrPtr
              (sliceStart H W i.val) (sliceEnd H W i.val) J h 0 availBv.toNat reqPrev mPrev
              (matrixOutBase H J + h * J) 0 total)
            [innerLbl, blkLbl, parLbl, blkLbl, fnLbl])
          [.branch false, .memLoad (4 * h) 4] := by
      constructor
      have hbrFalse : ((if decide ((BitVec.ofNat 32 h).toNat ≥
          (BitVec.ofNat 32 (sliceEnd H W i.val)).toNat) then 1#32 else 0#32) != 0#32) = false := by
        rw [hgeFalse]; decide
      dsimp only [outerLbl, scalarOuterBodySimd, scalarOuterBody, embedScalarInstrs, embedScalarInstr]
      repeat (first | apply ss_local_get rfl | apply ss_local_set rfl | apply ss_i32_const | apply ss_i64_const | apply ss_i32_add | apply ss_i32_sub | apply ss_i32_mul | apply ss_i32_shl | apply ss_i32_and | apply ss_i32_eq | apply ss_i32_ge_u | apply ss_i32_gt_u | apply ss_i64_extend_i32_u | apply ss_i64_shl | apply ss_i64_or | apply ss_i64_add | apply ss_i64x2_splat | apply ss_v128_and | apply ss_i32x4_eq | apply ss_i32x4_extract_lane rfl | apply ss_block_empty | apply ss_loop_empty)
      apply ss_br_if_false hbrFalse
      repeat (first | apply ss_local_get rfl | apply ss_local_set rfl | apply ss_i32_const | apply ss_i64_const | apply ss_i32_add | apply ss_i32_sub | apply ss_i32_mul | apply ss_i32_shl | apply ss_i32_and | apply ss_i32_eq | apply ss_i32_ge_u | apply ss_i32_gt_u | apply ss_i64_extend_i32_u | apply ss_i64_shl | apply ss_i64_or | apply ss_i64_add | apply ss_i64x2_splat | apply ss_v128_and | apply ss_i32x4_eq | apply ss_i32x4_extract_lane rfl | apply ss_block_empty | apply ss_loop_empty)
      apply ss_i32_load havAddrEq havLoad (workerAccessSafe_memLoad_input havInI)
      repeat (first | apply ss_local_get rfl | apply ss_local_set rfl | apply ss_i32_const | apply ss_i64_const | apply ss_i32_add | apply ss_i32_sub | apply ss_i32_mul | apply ss_i32_shl | apply ss_i32_and | apply ss_i32_eq | apply ss_i32_ge_u | apply ss_i32_gt_u | apply ss_i64_extend_i32_u | apply ss_i64_shl | apply ss_i64_or | apply ss_i64_add | apply ss_i64x2_splat | apply ss_v128_and | apply ss_i32x4_eq | apply ss_i32x4_extract_lane rfl | apply ss_block_empty | apply ss_loop_empty)
      simp only [hrowOutEq]
      exact SafeSteps.refl _ _ _ _
    obtain ⟨cost0, sPrologue⟩ := hPrologue
    have hrow0 : RowBytesWritten mem (matrixOutBase H J + h * J) availBv catalog 0 :=
      fun _ hj0 _ => by omega
    obtain ⟨mem1, cost1, evsIn, req1, m1, rowCnt1, sInner, hrc1Le, hrc1Eq, hload1, hrow1, hslice1⟩ :=
      scalar_inner_loop H J pages i layout hlay hosts catalog hH hJ h hlo hhHi availBv
        afterInnerRest [blkLbl, fnLbl]
        J 0 reqPrev mPrev 0 total mem cost0 (by omega) (by omega) rfl hload hrow0 hslice
    have hscrAddr : scrPtr + 4 * (h - sliceStart H W i.val) = matrixScratchBase H J + 4 * h := by
      dsimp only [scrPtr]; omega
    have hscrAddrEq : (BitVec.ofNat 32 scrPtr +
        BitVec.shiftLeft (BitVec.ofNat 32 h - BitVec.ofNat 32 (sliceStart H W i.val))
          ((2#32).toNat % 32)).toNat + 0 = matrixScratchBase H J + 4 * h := by
      rw [bv32_sub_ofNat_lt hlo (by omega), bv32_shl2_ofNat_lt (by omega),
          bv32_add_ofNat_lt (by omega), bv32_toNat_ofNat_lt (by omega), Nat.add_zero]
      exact hscrAddr
    have hscrBound : matrixScratchBase H J + 4 * h + 4 ≤ mem1.bytes.size := by
      rw [hload1.sizeEq]; omega
    obtain ⟨mem2, hscrStore, hpg2, hsz2, hscrOut⟩ :=
      storeBytes_outside_spec mem1 (matrixScratchBase H J + 4 * h) 4
        (BitVec.ofNat 32 rowCnt1).toNat hscrBound
    have hscrInS : (layout.scratchRegion i).containsRange (matrixScratchBase H J + 4 * h) 4 := by
      rw [hlayEq]; dsimp [ByteRegion.containsRange, buildMatrixL3Layout]
      have h3 : 4 * sliceStart H W i.val + 4 * sliceHosts H W i.val = 4 * sliceEnd H W i.val := by
        unfold sliceEnd; rw [Nat.mul_add]
      omega
    let total' := total + BitVec.zeroExtend 64 (BitVec.ofNat 32 rowCnt1)
    have hhAdd : BitVec.ofNat 32 h + 1#32 = BitVec.ofNat 32 (h + 1) := bv32_add_ofNat_lt (by omega)
    have hEpilogue : ∃ cost2,
        SafeSteps (mkMatrixL3ScalarMod pages).toExecModule layout i 19
          (mkExecState mem1 cost1
            (mkScalarLocals 0 (matrixReqPtr H) (matrixOutBase H J) scrPtr
              (sliceStart H W i.val) (sliceEnd H W i.val) J h J availBv.toNat req1 m1
              (matrixOutBase H J + h * J) rowCnt1 total)
            [parLbl, blkLbl, fnLbl])
          (mkExecState mem2 cost2
            (mkScalarLocals 0 (matrixReqPtr H) (matrixOutBase H J) scrPtr
              (sliceStart H W i.val) (sliceEnd H W i.val) J (h + 1) J availBv.toNat req1 m1
              (matrixOutBase H J + h * J) rowCnt1 total')
            [outerLbl, blkLbl, fnLbl])
          [.memStore (matrixScratchBase H J + 4 * h) 4, .br 0] := by
      constructor
      dsimp only [parLbl, afterInnerRest]
      repeat (first | apply ss_local_get rfl | apply ss_local_set rfl | apply ss_i32_const | apply ss_i64_const | apply ss_i32_add | apply ss_i32_sub | apply ss_i32_mul | apply ss_i32_shl | apply ss_i32_and | apply ss_i32_eq | apply ss_i32_ge_u | apply ss_i32_gt_u | apply ss_i64_extend_i32_u | apply ss_i64_shl | apply ss_i64_or | apply ss_i64_add | apply ss_i64x2_splat | apply ss_v128_and | apply ss_i32x4_eq | apply ss_i32x4_extract_lane rfl | apply ss_block_empty | apply ss_loop_empty)
      apply ss_i32_store hscrAddrEq hscrStore (workerAccessSafe_memStore_scratch hscrInS)
      repeat (first | apply ss_local_get rfl | apply ss_local_set rfl | apply ss_i32_const | apply ss_i64_const | apply ss_i32_add | apply ss_i32_sub | apply ss_i32_mul | apply ss_i32_shl | apply ss_i32_and | apply ss_i32_eq | apply ss_i32_ge_u | apply ss_i32_gt_u | apply ss_i64_extend_i32_u | apply ss_i64_shl | apply ss_i64_or | apply ss_i64_add | apply ss_i64x2_splat | apply ss_v128_and | apply ss_i32x4_eq | apply ss_i32x4_extract_lane rfl | apply ss_block_empty | apply ss_loop_empty)
      apply ss_br_0_loop
      simp only [hhAdd, total']
      exact SafeSteps.refl _ _ _ _
    obtain ⟨cost2, sEpilogue⟩ := hEpilogue
    have hload2 : MatrixInputLoaded mem2 hosts catalog pages :=
      { pagesEq := hpg2.trans hload1.pagesEq
        sizeEq  := hsz2.trans hload1.sizeEq
        hostsOk := memHasU32s_preserve hsz2.symm
          (fun addr ha => hscrOut addr (Or.inl (by unfold matrixOutBase matrixInputBytes at halign; omega)))
          hload1.hostsOk
        catalogOk := memHasU32s_preserve hsz2.symm
          (fun addr ha => hscrOut addr (Or.inl (by unfold matrixReqPtr matrixOutBase matrixInputBytes at *; omega)))
          hload1.catalogOk }
    have hslice2 : SliceBytesWritten mem2 (matrixOutBase H J) hosts catalog (sliceStart H W i.val) (h + 1) := by
      intro h' hlo' hhi' hh' j' hj'
      have houtLtScr : matrixOutBase H J + h' * catalog.length + j' < matrixScratchBase H J + 4 * h := by
        rw [hJ]
        have hmul : (h' + 1) * J ≤ H * J := Nat.mul_le_mul_right J (by omega)
        rw [Nat.add_mul, Nat.one_mul] at hmul; omega
      rw [hscrOut _ (Or.inl houtLtScr)]
      by_cases heq : h' = h
      · subst heq; simpa [hJ] using hrow1 j' (by omega) hj'
      · exact hslice1 h' hlo' (by omega) hh' j' hj'
    have htot' : total' =
        BitVec.ofNat 64 (sliceMatchCount hosts catalog (sliceStart H W i.val) (h + 1)) := by
      dsimp only [total']
      rw [htot, bv64_zeroExtend_ofNat_lt32 (by omega), bv64_ofNat_add, hrc1Eq,
          ← sliceMatchCount_succ hosts catalog (sliceStart H W i.val) h hlo (by omega)]
    obtain ⟨nRest, memF, costF, evsRest, locsF, totalF, hnRest, sRest, hloc14, htotF, hloadF, hsliceF⟩ :=
      ih (h + 1) J availBv.toNat req1 m1 (matrixOutBase H J + h * J) rowCnt1 total' mem2 cost2
        (by omega) (by omega) htot' hload2 hslice2
    refine ⟨(23 + (31 * J + 4)) + (19 + nRest), memF, costF, _, locsF, totalF, ?_,
            (sPrologue.trans sInner).trans (sEpilogue.trans sRest), hloc14, htotF, hloadF, hsliceF⟩
    have hmul : (rem' + 1) * (31 * J + 50) = rem' * (31 * J + 50) + (31 * J + 50) := by
      rw [Nat.add_mul, Nat.one_mul]
    omega

/-- Top-level single-worker execution theorem for `mkMatrixL3ScalarMod`. -/
theorem matrixL3Scalar_worker_spec {W : Nat} (H J pages : Nat) (i : Fin W)
    (layout : L3RegionLayout W) (hlay : mkMatrixL3Layout H J W pages = some layout)
    (hosts catalog : List (BitVec 32)) (hH : hosts.length = H) (hJ : catalog.length = J)
    (mem0 : WasmMem) (hload : MatrixInputLoaded mem0 hosts catalog pages) :
    ∃ totalVal memF costF obsF,
      execL3WorkerObs (mkMatrixL3ScalarMod pages) "run_slice" (matrixWorkerArgs H J W i) mem0
        (matrixWorkerFuel H J) = .ok [.i64 totalVal] memF costF obsF ∧
      totalVal = BitVec.ofNat 64 (sliceMatchCount hosts catalog (sliceStart H W i.val) (sliceEnd H W i.val)) ∧
      WorkerAccessSafe layout i obsF ∧
      readRegionBytes memF (layout.outputRegion i) =
        ((List.range (sliceEnd H W i.val - sliceStart H W i.val)).map
          (fun k => sliceStart H W i.val + k)).flatMap
          (fun h => match hosts[h]? with | some av => featureMaskRowRef av catalog | none => []) := by
  obtain ⟨hW, _, _, _, _, _, _, _, _, _, _, _⟩ := mkMatrixL3Layout_bounds hlay
  have hEndLeH : sliceEnd H W i.val ≤ H := sliceEnd_le_H H W i.val hW i.isLt
  have hStartLeEnd : sliceStart H W i.val ≤ sliceEnd H W i.val := sliceStart_le_sliceEnd H W i.val
  have hslice0 : SliceBytesWritten mem0 (matrixOutBase H J) hosts catalog
      (sliceStart H W i.val) (sliceStart H W i.val) := fun _ hlo hhi _ _ _ => by omega
  have hInit : ∃ cost0,
      SafeSteps (mkMatrixL3ScalarMod pages).toExecModule layout i 6
        (mkExecState mem0 WasmSimdCostVec.zero
          (mkScalarLocals 0 (matrixReqPtr H) (matrixOutBase H J)
            (matrixScratchBase H J + 4 * sliceStart H W i.val)
            (sliceStart H W i.val) (sliceEnd H W i.val) J 0 0 0 0 0 0 0 0#64)
          [{ kind := .func, arity := 1, resultArity := 1, vals := [], rest := matrixScalarBodySimd.body }])
        (mkExecState mem0 cost0
          (mkScalarLocals 0 (matrixReqPtr H) (matrixOutBase H J)
            (matrixScratchBase H J + 4 * sliceStart H W i.val)
            (sliceStart H W i.val) (sliceEnd H W i.val) J (sliceStart H W i.val) 0 0 0 0 0 0 0#64)
          [{ kind := .loop scalarOuterBodySimd, arity := 0, resultArity := 0, vals := [], rest := scalarOuterBodySimd },
           { kind := .block, arity := 0, resultArity := 0, vals := [], rest := [] },
           { kind := .func, arity := 1, resultArity := 1, vals := [], rest := [.local_get 14] }])
        [] := by
    constructor
    dsimp only [matrixScalarBodySimd, embedScalarFuncBody, matrixScalarBody, embedScalarInstrs, embedScalarInstr]
    repeat (first | apply ss_local_get rfl | apply ss_local_set rfl | apply ss_i32_const | apply ss_i64_const | apply ss_i32_add | apply ss_i32_sub | apply ss_i32_mul | apply ss_i32_shl | apply ss_i32_and | apply ss_i32_eq | apply ss_i32_ge_u | apply ss_i32_gt_u | apply ss_i64_extend_i32_u | apply ss_i64_shl | apply ss_i64_or | apply ss_i64_add | apply ss_i64x2_splat | apply ss_v128_and | apply ss_i32x4_eq | apply ss_i32x4_extract_lane rfl | apply ss_block_empty | apply ss_loop_empty)
    exact SafeSteps.refl _ _ _ _
  obtain ⟨cost0, sInit⟩ := hInit
  obtain ⟨nLoop, memF, costF, evsLoop, locsF, totalF, hnLoop, sLoop, hloc14, htotF, _, hsliceF⟩ :=
    scalar_outer_loop H J pages i layout hlay hosts catalog hH hJ [.local_get 14]
      (sliceEnd H W i.val - sliceStart H W i.val) (sliceStart H W i.val)
      0 0 0 0 0 0 0#64 mem0 cost0 (Nat.le_refl _) (by omega)
      (by simp [sliceMatchCount_self]) hload hslice0
  have sGet : SafeSteps (mkMatrixL3ScalarMod pages).toExecModule layout i 1
      (mkExecState memF costF locsF [{ kind := .func, arity := 1, resultArity := 1, vals := [], rest := [.local_get 14] }])
      (mkExecState memF (costF.add { alu := 1 }) locsF
        [{ kind := .func, arity := 1, resultArity := 1, vals := [.i64 totalF], rest := [] }])
      [] := by
    apply SafeSteps.stepPure
      (by unfold stepSimdObs mkExecState; dsimp only; rw [hloc14]; rfl)
    exact SafeSteps.refl _ _ _ _
  have sAll := (sInit.trans sLoop).trans sGet
  have hHalt : stepSimdObs (mkMatrixL3ScalarMod pages).toExecModule
      (mkExecState memF (costF.add { alu := 1 }) locsF
        [{ kind := .func, arity := 1, resultArity := 1, vals := [.i64 totalF], rest := [] }]) =
      .halt [.i64 totalF] memF (costF.add { alu := 1 }) [.ret, .halt (costF.add { alu := 1 })] := rfl
  have hfuel : (6 + nLoop + 1) + 1 ≤ matrixWorkerFuel H J := by
    unfold matrixWorkerFuel
    have hremLe : sliceEnd H W i.val - sliceStart H W i.val ≤ H := by omega
    have hmul : (sliceEnd H W i.val - sliceStart H W i.val) * (31 * J + 50) ≤ H * (31 * J + 50) :=
      Nat.mul_le_mul_right _ hremLe
    have hmul2 : H * (31 * J + 50) ≤ 72 * (H + 1) * (J + 1) := by
      have : H * (31 * J + 50) ≤ (H + 1) * (72 * (J + 1)) :=
        Nat.mul_le_mul (by omega) (by omega)
      have hcomm : (H + 1) * (72 * (J + 1)) = 72 * (H + 1) * (J + 1) := by
        rw [Nat.mul_left_comm, Nat.mul_assoc]
      omega
    omega
  have hrun := runSimdObsAux_of_stepsTo_halt sAll.steps hHalt hfuel (revObs := [])
  have hexec : execL3WorkerObs (mkMatrixL3ScalarMod pages) "run_slice" (matrixWorkerArgs H J W i) mem0
      (matrixWorkerFuel H J) =
      runSimdObsAux (mkMatrixL3ScalarMod pages).toExecModule (matrixWorkerFuel H J)
        (mkExecState mem0 WasmSimdCostVec.zero
          (mkScalarLocals 0 (matrixReqPtr H) (matrixOutBase H J)
            (matrixScratchBase H J + 4 * sliceStart H W i.val)
            (sliceStart H W i.val) (sliceEnd H W i.val) J 0 0 0 0 0 0 0 0#64)
          [{ kind := .func, arity := 1, resultArity := 1, vals := [], rest := matrixScalarBodySimd.body }]) [] := rfl
  have hok := hexec.trans hrun
  refine ⟨totalF, memF, costF.add { alu := 1 }, _, hok, htotF, ?_,
          readRegionBytes_eq_of_sliceBytesWritten H J pages i layout hlay hosts catalog hH hJ memF hsliceF⟩
  intro ev hev
  rw [List.reverse_nil, List.nil_append] at hev
  rcases List.mem_append.mp hev with h1 | h2
  · exact sAll.safe ev h1
  · exact workerAccessSafe_ret_halt layout i _ ev h2

/-! ## 6. Universal Symbolic Execution Proofs for SIMD Level 3 Worker -/

/-- Construct the SIMD worker's 22-element local array cleanly. -/
def mkSimdLocals (availPtr reqPtr outBase scratchPtr hStart hEnd numRows
    h j avail req m0 m1 m2 m3 rowOut rowCnt : Nat)
    (avail64 total : BitVec 64) (vavail vreq veq : BitVec 128) : Array ValSimd :=
  #[ .i32 (BitVec.ofNat 32 availPtr)
   , .i32 (BitVec.ofNat 32 reqPtr)
   , .i32 (BitVec.ofNat 32 outBase)
   , .i32 (BitVec.ofNat 32 scratchPtr)
   , .i32 (BitVec.ofNat 32 hStart)
   , .i32 (BitVec.ofNat 32 hEnd)
   , .i32 (BitVec.ofNat 32 numRows)
   , .i32 (BitVec.ofNat 32 h)
   , .i32 (BitVec.ofNat 32 j)
   , .i32 (BitVec.ofNat 32 avail)
   , .i32 (BitVec.ofNat 32 req)
   , .i32 (BitVec.ofNat 32 m0)
   , .i32 (BitVec.ofNat 32 m1)
   , .i32 (BitVec.ofNat 32 m2)
   , .i32 (BitVec.ofNat 32 m3)
   , .i32 (BitVec.ofNat 32 rowOut)
   , .i32 (BitVec.ofNat 32 rowCnt)
   , .i64 avail64
   , .i64 total
   , .v128 vavail
   , .v128 vreq
   , .v128 veq ]

private theorem simdPrologue_locs_update (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : Nat)
    (a17 a18 : BitVec 64) (a19 a20 a21 : BitVec 128)
    (v9 : BitVec 32) (v17 : BitVec 64) (v19 : BitVec 128) (v15 : BitVec 32) :
    ((((((mkSimdLocals a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21).set!
      9 (.i32 v9)).set! 17 (.i64 v17)).set! 19 (.v128 v19)).set!
      15 (.i32 v15)).set! 16 (.i32 0#32)).set! 8 (.i32 0#32) =
    mkSimdLocals a0 a1 a2 a3 a4 a5 a6 a7 0 v9.toNat a10 a11 a12 a13 a14 v15.toNat 0
      v17 a18 v19 a20 a21 := by
  have h1 : (((mkSimdLocals a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21).set!
      9 (.i32 v9)).set! 17 (.i64 v17)).set! 19 (.v128 v19) =
    mkSimdLocals a0 a1 a2 a3 a4 a5 a6 a7 a8 v9.toNat a10 a11 a12 a13 a14 a15 a16 v17 a18 v19 a20 a21 := by
    simp only [mkSimdLocals, BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl
  rw [h1]
  simp only [mkSimdLocals, BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl

private theorem simdTail_locs_update (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : Nat)
    (a17 a18 : BitVec 64) (a19 a20 a21 : BitVec 128) (v10 v11 v16 v8 : BitVec 32) :
    ((((mkSimdLocals a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21).set!
      10 (.i32 v10)).set! 11 (.i32 v11)).set! 16 (.i32 v16)).set! 8 (.i32 v8) =
    mkSimdLocals a0 a1 a2 a3 a4 a5 a6 a7 v8.toNat a9 v10.toNat v11.toNat a12 a13 a14 a15 v16.toNat
      a17 a18 a19 a20 a21 := by
  simp only [mkSimdLocals, BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl

private theorem mkSimdLocals_set_20_21 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : Nat)
    (a17 a18 : BitVec 64) (a19 a20 a21 v20 v21 : BitVec 128) :
    ((mkSimdLocals a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21).set!
      20 (.v128 v20)).set! 21 (.v128 v21) =
    mkSimdLocals a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 v20 v21 := rfl

private theorem mkSimdLocals_set_11_14 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : Nat)
    (a17 a18 : BitVec 64) (a19 a20 a21 : BitVec 128) (v11 v12 v13 v14 : BitVec 32) :
    ((((mkSimdLocals a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21).set!
      11 (.i32 v11)).set! 12 (.i32 v12)).set! 13 (.i32 v13)).set! 14 (.i32 v14) =
    mkSimdLocals a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 v11.toNat v12.toNat v13.toNat v14.toNat a15 a16
      a17 a18 a19 a20 a21 := by
  simp only [mkSimdLocals, BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl

private theorem mkSimdLocals_set_16_8 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : Nat)
    (a17 a18 : BitVec 64) (a19 a20 a21 : BitVec 128) (v16 v8 : BitVec 32) :
    ((mkSimdLocals a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21).set!
      16 (.i32 v16)).set! 8 (.i32 v8) =
    mkSimdLocals a0 a1 a2 a3 a4 a5 a6 a7 v8.toNat a9 a10 a11 a12 a13 a14 a15 v16.toNat
      a17 a18 a19 a20 a21 := by
  simp only [mkSimdLocals, BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl

private theorem simd_vec_iter_core {W : Nat} {mMod : WasmSimdModule} {layout : L3RegionLayout W} {i : Fin W}
    {reqPtr outBase scrPtr hStart hEnd J h j availNat reqPrev m0p m1p m2p m3p rowOut rowCnt : Nat}
    {avail64 total : BitVec 64} {vavG vreqP veqP vreqG veqG : BitVec 128}
    {b0 b1 b2 b3 : BitVec 32} {mem mem1 mem2 mem3 mem4 : WasmMem} {cost : WasmSimdCostVec}
    {outerLabels : List LabelFrameSimd}
    (hbrFalse : ((if decide ((BitVec.ofNat 32 j + 4#32).toNat > (BitVec.ofNat 32 J).toNat)
      then 1#32 else 0#32) != 0#32) = false)
    (hreqAddrEq : (BitVec.ofNat 32 reqPtr + BitVec.shiftLeft (BitVec.ofNat 32 j) ((2#32).toNat % 32)).toNat + 0 =
      reqPtr + 4 * j)
    (hvLoad : readV128 mem (reqPtr + 4 * j) = .ok vreqG)
    (hReq16InI : layout.inputRegion.containsRange (reqPtr + 4 * j) 16)
    (hveqDef : i32x4Eq (v128And vreqG vavG) vreqG = veqG)
    (hl0 : extractLaneI32x4 veqG 0 &&& 1#32 = b0)
    (hl1 : extractLaneI32x4 veqG 1 &&& 1#32 = b1)
    (hl2 : extractLaneI32x4 veqG 2 &&& 1#32 = b2)
    (hl3 : extractLaneI32x4 veqG 3 &&& 1#32 = b3)
    (hout0 : (BitVec.ofNat 32 rowOut + BitVec.ofNat 32 j).toNat + 0 = rowOut + j)
    (hout1 : (BitVec.ofNat 32 rowOut + BitVec.ofNat 32 j).toNat + 1 = rowOut + j + 1)
    (hout2 : (BitVec.ofNat 32 rowOut + BitVec.ofNat 32 j).toNat + 2 = rowOut + j + 2)
    (hout3 : (BitVec.ofNat 32 rowOut + BitVec.ofNat 32 j).toNat + 3 = rowOut + j + 3)
    (hst0 : mem.storeBytesNat (rowOut + j) 1 b0.toNat = .ok mem1)
    (hst1 : mem1.storeBytesNat (rowOut + j + 1) 1 b1.toNat = .ok mem2)
    (hst2 : mem2.storeBytesNat (rowOut + j + 2) 1 b2.toNat = .ok mem3)
    (hst3 : mem3.storeBytesNat (rowOut + j + 3) 1 b3.toNat = .ok mem4)
    (hO0 : (layout.outputRegion i).containsRange (rowOut + j) 1)
    (hO1 : (layout.outputRegion i).containsRange (rowOut + j + 1) 1)
    (hO2 : (layout.outputRegion i).containsRange (rowOut + j + 2) 1)
    (hO3 : (layout.outputRegion i).containsRange (rowOut + j + 3) 1)
    (hrcEq : BitVec.ofNat 32 rowCnt + ((b0 + b1) + (b2 + b3)) =
      BitVec.ofNat 32 (rowCnt + (b0.toNat + b1.toNat + b2.toNat + b3.toNat)))
    (hj4Eq : BitVec.ofNat 32 j + 4#32 = BitVec.ofNat 32 (j + 4))
    (hj4Lt : j + 4 < 2 ^ 32)
    (hrcLt : rowCnt + (b0.toNat + b1.toNat + b2.toNat + b3.toNat) < 2 ^ 32) :
    ∃ cost',
      SafeSteps mMod layout i 74
        (mkExecState mem cost
          (mkSimdLocals 0 reqPtr outBase scrPtr hStart hEnd J h j availNat reqPrev m0p m1p m2p m3p
            rowOut rowCnt avail64 total vavG vreqP veqP)
          ({ kind := .loop simdVecLoopBody, arity := 0, resultArity := 0,
             vals := [], rest := simdVecLoopBody } :: outerLabels))
        (mkExecState mem4 cost'
          (mkSimdLocals 0 reqPtr outBase scrPtr hStart hEnd J h (j + 4) availNat reqPrev
            b0.toNat b1.toNat b2.toNat b3.toNat rowOut
            (rowCnt + (b0.toNat + b1.toNat + b2.toNat + b3.toNat)) avail64 total vavG vreqG veqG)
          ({ kind := .loop simdVecLoopBody, arity := 0, resultArity := 0,
             vals := [], rest := simdVecLoopBody } :: outerLabels))
        [ .branch false, .memLoad16 (reqPtr + 4 * j)
        , .memStore (rowOut + j) 1, .memStore (rowOut + j + 1) 1
        , .memStore (rowOut + j + 2) 1, .memStore (rowOut + j + 3) 1, .br 0 ] ∧
      cost.simd + 7 = cost'.simd := by
  have hb0Eq : BitVec.ofNat 32 b0.toNat = b0 := by simp
  have hb1Eq : BitVec.ofNat 32 b1.toNat = b1 := by simp
  have hb2Eq : BitVec.ofNat 32 b2.toNat = b2 := by simp
  have hb3Eq : BitVec.ofNat 32 b3.toNat = b3 := by simp
  constructor
  constructor
  · dsimp only [simdVecLoopBody]
    repeat (first | apply ss_local_get rfl | apply ss_local_set rfl | apply ss_i32_const | apply ss_i64_const | apply ss_i32_add | apply ss_i32_sub | apply ss_i32_mul | apply ss_i32_shl | apply ss_i32_and | apply ss_i32_eq | apply ss_i32_ge_u | apply ss_i32_gt_u | apply ss_i64_extend_i32_u | apply ss_i64_shl | apply ss_i64_or | apply ss_i64_add | apply ss_i64x2_splat | apply ss_v128_and | apply ss_i32x4_eq | apply ss_i32x4_extract_lane rfl | apply ss_block_empty | apply ss_loop_empty)
    apply ss_br_if_false hbrFalse
    repeat (first | apply ss_local_get rfl | apply ss_local_set rfl | apply ss_i32_const | apply ss_i64_const | apply ss_i32_add | apply ss_i32_sub | apply ss_i32_mul | apply ss_i32_shl | apply ss_i32_and | apply ss_i32_eq | apply ss_i32_ge_u | apply ss_i32_gt_u | apply ss_i64_extend_i32_u | apply ss_i64_shl | apply ss_i64_or | apply ss_i64_add | apply ss_i64x2_splat | apply ss_v128_and | apply ss_i32x4_eq | apply ss_i32x4_extract_lane rfl | apply ss_block_empty | apply ss_loop_empty)
    apply ss_v128_load hreqAddrEq hvLoad (workerAccessSafe_memLoad16_input hReq16InI)
    -- Step 13..19: local_set 20, v128.and, i32x4.eq, local_set 21
    (first | apply ss_local_get rfl | apply ss_local_set rfl | apply ss_i32_const | apply ss_i64_const | apply ss_i32_add | apply ss_i32_sub | apply ss_i32_mul | apply ss_i32_shl | apply ss_i32_and | apply ss_i32_eq | apply ss_i32_ge_u | apply ss_i32_gt_u | apply ss_i64_extend_i32_u | apply ss_i64_shl | apply ss_i64_or | apply ss_i64_add | apply ss_i64x2_splat | apply ss_v128_and | apply ss_i32x4_eq | apply ss_i32x4_extract_lane rfl | apply ss_block_empty | apply ss_loop_empty); (first | apply ss_local_get rfl | apply ss_local_set rfl | apply ss_i32_const | apply ss_i64_const | apply ss_i32_add | apply ss_i32_sub | apply ss_i32_mul | apply ss_i32_shl | apply ss_i32_and | apply ss_i32_eq | apply ss_i32_ge_u | apply ss_i32_gt_u | apply ss_i64_extend_i32_u | apply ss_i64_shl | apply ss_i64_or | apply ss_i64_add | apply ss_i64x2_splat | apply ss_v128_and | apply ss_i32x4_eq | apply ss_i32x4_extract_lane rfl | apply ss_block_empty | apply ss_loop_empty); (first | apply ss_local_get rfl | apply ss_local_set rfl | apply ss_i32_const | apply ss_i64_const | apply ss_i32_add | apply ss_i32_sub | apply ss_i32_mul | apply ss_i32_shl | apply ss_i32_and | apply ss_i32_eq | apply ss_i32_ge_u | apply ss_i32_gt_u | apply ss_i64_extend_i32_u | apply ss_i64_shl | apply ss_i64_or | apply ss_i64_add | apply ss_i64x2_splat | apply ss_v128_and | apply ss_i32x4_eq | apply ss_i32x4_extract_lane rfl | apply ss_block_empty | apply ss_loop_empty); (first | apply ss_local_get rfl | apply ss_local_set rfl | apply ss_i32_const | apply ss_i64_const | apply ss_i32_add | apply ss_i32_sub | apply ss_i32_mul | apply ss_i32_shl | apply ss_i32_and | apply ss_i32_eq | apply ss_i32_ge_u | apply ss_i32_gt_u | apply ss_i64_extend_i32_u | apply ss_i64_shl | apply ss_i64_or | apply ss_i64_add | apply ss_i64x2_splat | apply ss_v128_and | apply ss_i32x4_eq | apply ss_i32x4_extract_lane rfl | apply ss_block_empty | apply ss_loop_empty); (first | apply ss_local_get rfl | apply ss_local_set rfl | apply ss_i32_const | apply ss_i64_const | apply ss_i32_add | apply ss_i32_sub | apply ss_i32_mul | apply ss_i32_shl | apply ss_i32_and | apply ss_i32_eq | apply ss_i32_ge_u | apply ss_i32_gt_u | apply ss_i64_extend_i32_u | apply ss_i64_shl | apply ss_i64_or | apply ss_i64_add | apply ss_i64x2_splat | apply ss_v128_and | apply ss_i32x4_eq | apply ss_i32x4_extract_lane rfl | apply ss_block_empty | apply ss_loop_empty); (first | apply ss_local_get rfl | apply ss_local_set rfl | apply ss_i32_const | apply ss_i64_const | apply ss_i32_add | apply ss_i32_sub | apply ss_i32_mul | apply ss_i32_shl | apply ss_i32_and | apply ss_i32_eq | apply ss_i32_ge_u | apply ss_i32_gt_u | apply ss_i64_extend_i32_u | apply ss_i64_shl | apply ss_i64_or | apply ss_i64_add | apply ss_i64x2_splat | apply ss_v128_and | apply ss_i32x4_eq | apply ss_i32x4_extract_lane rfl | apply ss_block_empty | apply ss_loop_empty); (first | apply ss_local_get rfl | apply ss_local_set rfl | apply ss_i32_const | apply ss_i64_const | apply ss_i32_add | apply ss_i32_sub | apply ss_i32_mul | apply ss_i32_shl | apply ss_i32_and | apply ss_i32_eq | apply ss_i32_ge_u | apply ss_i32_gt_u | apply ss_i64_extend_i32_u | apply ss_i64_shl | apply ss_i64_or | apply ss_i64_add | apply ss_i64x2_splat | apply ss_v128_and | apply ss_i32x4_eq | apply ss_i32x4_extract_lane rfl | apply ss_block_empty | apply ss_loop_empty)
    rw [hveqDef, mkSimdLocals_set_20_21]
    -- Step 20..39: 4x (local_get 21, i32x4.extract_lane k, i32.const 1, i32.and, local_set 11+k)
    (first | apply ss_local_get rfl | apply ss_local_set rfl | apply ss_i32_const | apply ss_i64_const | apply ss_i32_add | apply ss_i32_sub | apply ss_i32_mul | apply ss_i32_shl | apply ss_i32_and | apply ss_i32_eq | apply ss_i32_ge_u | apply ss_i32_gt_u | apply ss_i64_extend_i32_u | apply ss_i64_shl | apply ss_i64_or | apply ss_i64_add | apply ss_i64x2_splat | apply ss_v128_and | apply ss_i32x4_eq | apply ss_i32x4_extract_lane rfl | apply ss_block_empty | apply ss_loop_empty); (first | apply ss_local_get rfl | apply ss_local_set rfl | apply ss_i32_const | apply ss_i64_const | apply ss_i32_add | apply ss_i32_sub | apply ss_i32_mul | apply ss_i32_shl | apply ss_i32_and | apply ss_i32_eq | apply ss_i32_ge_u | apply ss_i32_gt_u | apply ss_i64_extend_i32_u | apply ss_i64_shl | apply ss_i64_or | apply ss_i64_add | apply ss_i64x2_splat | apply ss_v128_and | apply ss_i32x4_eq | apply ss_i32x4_extract_lane rfl | apply ss_block_empty | apply ss_loop_empty); (first | apply ss_local_get rfl | apply ss_local_set rfl | apply ss_i32_const | apply ss_i64_const | apply ss_i32_add | apply ss_i32_sub | apply ss_i32_mul | apply ss_i32_shl | apply ss_i32_and | apply ss_i32_eq | apply ss_i32_ge_u | apply ss_i32_gt_u | apply ss_i64_extend_i32_u | apply ss_i64_shl | apply ss_i64_or | apply ss_i64_add | apply ss_i64x2_splat | apply ss_v128_and | apply ss_i32x4_eq | apply ss_i32x4_extract_lane rfl | apply ss_block_empty | apply ss_loop_empty); (first | apply ss_local_get rfl | apply ss_local_set rfl | apply ss_i32_const | apply ss_i64_const | apply ss_i32_add | apply ss_i32_sub | apply ss_i32_mul | apply ss_i32_shl | apply ss_i32_and | apply ss_i32_eq | apply ss_i32_ge_u | apply ss_i32_gt_u | apply ss_i64_extend_i32_u | apply ss_i64_shl | apply ss_i64_or | apply ss_i64_add | apply ss_i64x2_splat | apply ss_v128_and | apply ss_i32x4_eq | apply ss_i32x4_extract_lane rfl | apply ss_block_empty | apply ss_loop_empty); (first | apply ss_local_get rfl | apply ss_local_set rfl | apply ss_i32_const | apply ss_i64_const | apply ss_i32_add | apply ss_i32_sub | apply ss_i32_mul | apply ss_i32_shl | apply ss_i32_and | apply ss_i32_eq | apply ss_i32_ge_u | apply ss_i32_gt_u | apply ss_i64_extend_i32_u | apply ss_i64_shl | apply ss_i64_or | apply ss_i64_add | apply ss_i64x2_splat | apply ss_v128_and | apply ss_i32x4_eq | apply ss_i32x4_extract_lane rfl | apply ss_block_empty | apply ss_loop_empty)
    (first | apply ss_local_get rfl | apply ss_local_set rfl | apply ss_i32_const | apply ss_i64_const | apply ss_i32_add | apply ss_i32_sub | apply ss_i32_mul | apply ss_i32_shl | apply ss_i32_and | apply ss_i32_eq | apply ss_i32_ge_u | apply ss_i32_gt_u | apply ss_i64_extend_i32_u | apply ss_i64_shl | apply ss_i64_or | apply ss_i64_add | apply ss_i64x2_splat | apply ss_v128_and | apply ss_i32x4_eq | apply ss_i32x4_extract_lane rfl | apply ss_block_empty | apply ss_loop_empty); (first | apply ss_local_get rfl | apply ss_local_set rfl | apply ss_i32_const | apply ss_i64_const | apply ss_i32_add | apply ss_i32_sub | apply ss_i32_mul | apply ss_i32_shl | apply ss_i32_and | apply ss_i32_eq | apply ss_i32_ge_u | apply ss_i32_gt_u | apply ss_i64_extend_i32_u | apply ss_i64_shl | apply ss_i64_or | apply ss_i64_add | apply ss_i64x2_splat | apply ss_v128_and | apply ss_i32x4_eq | apply ss_i32x4_extract_lane rfl | apply ss_block_empty | apply ss_loop_empty); (first | apply ss_local_get rfl | apply ss_local_set rfl | apply ss_i32_const | apply ss_i64_const | apply ss_i32_add | apply ss_i32_sub | apply ss_i32_mul | apply ss_i32_shl | apply ss_i32_and | apply ss_i32_eq | apply ss_i32_ge_u | apply ss_i32_gt_u | apply ss_i64_extend_i32_u | apply ss_i64_shl | apply ss_i64_or | apply ss_i64_add | apply ss_i64x2_splat | apply ss_v128_and | apply ss_i32x4_eq | apply ss_i32x4_extract_lane rfl | apply ss_block_empty | apply ss_loop_empty); (first | apply ss_local_get rfl | apply ss_local_set rfl | apply ss_i32_const | apply ss_i64_const | apply ss_i32_add | apply ss_i32_sub | apply ss_i32_mul | apply ss_i32_shl | apply ss_i32_and | apply ss_i32_eq | apply ss_i32_ge_u | apply ss_i32_gt_u | apply ss_i64_extend_i32_u | apply ss_i64_shl | apply ss_i64_or | apply ss_i64_add | apply ss_i64x2_splat | apply ss_v128_and | apply ss_i32x4_eq | apply ss_i32x4_extract_lane rfl | apply ss_block_empty | apply ss_loop_empty); (first | apply ss_local_get rfl | apply ss_local_set rfl | apply ss_i32_const | apply ss_i64_const | apply ss_i32_add | apply ss_i32_sub | apply ss_i32_mul | apply ss_i32_shl | apply ss_i32_and | apply ss_i32_eq | apply ss_i32_ge_u | apply ss_i32_gt_u | apply ss_i64_extend_i32_u | apply ss_i64_shl | apply ss_i64_or | apply ss_i64_add | apply ss_i64x2_splat | apply ss_v128_and | apply ss_i32x4_eq | apply ss_i32x4_extract_lane rfl | apply ss_block_empty | apply ss_loop_empty)
    (first | apply ss_local_get rfl | apply ss_local_set rfl | apply ss_i32_const | apply ss_i64_const | apply ss_i32_add | apply ss_i32_sub | apply ss_i32_mul | apply ss_i32_shl | apply ss_i32_and | apply ss_i32_eq | apply ss_i32_ge_u | apply ss_i32_gt_u | apply ss_i64_extend_i32_u | apply ss_i64_shl | apply ss_i64_or | apply ss_i64_add | apply ss_i64x2_splat | apply ss_v128_and | apply ss_i32x4_eq | apply ss_i32x4_extract_lane rfl | apply ss_block_empty | apply ss_loop_empty); (first | apply ss_local_get rfl | apply ss_local_set rfl | apply ss_i32_const | apply ss_i64_const | apply ss_i32_add | apply ss_i32_sub | apply ss_i32_mul | apply ss_i32_shl | apply ss_i32_and | apply ss_i32_eq | apply ss_i32_ge_u | apply ss_i32_gt_u | apply ss_i64_extend_i32_u | apply ss_i64_shl | apply ss_i64_or | apply ss_i64_add | apply ss_i64x2_splat | apply ss_v128_and | apply ss_i32x4_eq | apply ss_i32x4_extract_lane rfl | apply ss_block_empty | apply ss_loop_empty); (first | apply ss_local_get rfl | apply ss_local_set rfl | apply ss_i32_const | apply ss_i64_const | apply ss_i32_add | apply ss_i32_sub | apply ss_i32_mul | apply ss_i32_shl | apply ss_i32_and | apply ss_i32_eq | apply ss_i32_ge_u | apply ss_i32_gt_u | apply ss_i64_extend_i32_u | apply ss_i64_shl | apply ss_i64_or | apply ss_i64_add | apply ss_i64x2_splat | apply ss_v128_and | apply ss_i32x4_eq | apply ss_i32x4_extract_lane rfl | apply ss_block_empty | apply ss_loop_empty); (first | apply ss_local_get rfl | apply ss_local_set rfl | apply ss_i32_const | apply ss_i64_const | apply ss_i32_add | apply ss_i32_sub | apply ss_i32_mul | apply ss_i32_shl | apply ss_i32_and | apply ss_i32_eq | apply ss_i32_ge_u | apply ss_i32_gt_u | apply ss_i64_extend_i32_u | apply ss_i64_shl | apply ss_i64_or | apply ss_i64_add | apply ss_i64x2_splat | apply ss_v128_and | apply ss_i32x4_eq | apply ss_i32x4_extract_lane rfl | apply ss_block_empty | apply ss_loop_empty); (first | apply ss_local_get rfl | apply ss_local_set rfl | apply ss_i32_const | apply ss_i64_const | apply ss_i32_add | apply ss_i32_sub | apply ss_i32_mul | apply ss_i32_shl | apply ss_i32_and | apply ss_i32_eq | apply ss_i32_ge_u | apply ss_i32_gt_u | apply ss_i64_extend_i32_u | apply ss_i64_shl | apply ss_i64_or | apply ss_i64_add | apply ss_i64x2_splat | apply ss_v128_and | apply ss_i32x4_eq | apply ss_i32x4_extract_lane rfl | apply ss_block_empty | apply ss_loop_empty)
    (first | apply ss_local_get rfl | apply ss_local_set rfl | apply ss_i32_const | apply ss_i64_const | apply ss_i32_add | apply ss_i32_sub | apply ss_i32_mul | apply ss_i32_shl | apply ss_i32_and | apply ss_i32_eq | apply ss_i32_ge_u | apply ss_i32_gt_u | apply ss_i64_extend_i32_u | apply ss_i64_shl | apply ss_i64_or | apply ss_i64_add | apply ss_i64x2_splat | apply ss_v128_and | apply ss_i32x4_eq | apply ss_i32x4_extract_lane rfl | apply ss_block_empty | apply ss_loop_empty); (first | apply ss_local_get rfl | apply ss_local_set rfl | apply ss_i32_const | apply ss_i64_const | apply ss_i32_add | apply ss_i32_sub | apply ss_i32_mul | apply ss_i32_shl | apply ss_i32_and | apply ss_i32_eq | apply ss_i32_ge_u | apply ss_i32_gt_u | apply ss_i64_extend_i32_u | apply ss_i64_shl | apply ss_i64_or | apply ss_i64_add | apply ss_i64x2_splat | apply ss_v128_and | apply ss_i32x4_eq | apply ss_i32x4_extract_lane rfl | apply ss_block_empty | apply ss_loop_empty); (first | apply ss_local_get rfl | apply ss_local_set rfl | apply ss_i32_const | apply ss_i64_const | apply ss_i32_add | apply ss_i32_sub | apply ss_i32_mul | apply ss_i32_shl | apply ss_i32_and | apply ss_i32_eq | apply ss_i32_ge_u | apply ss_i32_gt_u | apply ss_i64_extend_i32_u | apply ss_i64_shl | apply ss_i64_or | apply ss_i64_add | apply ss_i64x2_splat | apply ss_v128_and | apply ss_i32x4_eq | apply ss_i32x4_extract_lane rfl | apply ss_block_empty | apply ss_loop_empty); (first | apply ss_local_get rfl | apply ss_local_set rfl | apply ss_i32_const | apply ss_i64_const | apply ss_i32_add | apply ss_i32_sub | apply ss_i32_mul | apply ss_i32_shl | apply ss_i32_and | apply ss_i32_eq | apply ss_i32_ge_u | apply ss_i32_gt_u | apply ss_i64_extend_i32_u | apply ss_i64_shl | apply ss_i64_or | apply ss_i64_add | apply ss_i64x2_splat | apply ss_v128_and | apply ss_i32x4_eq | apply ss_i32x4_extract_lane rfl | apply ss_block_empty | apply ss_loop_empty); (first | apply ss_local_get rfl | apply ss_local_set rfl | apply ss_i32_const | apply ss_i64_const | apply ss_i32_add | apply ss_i32_sub | apply ss_i32_mul | apply ss_i32_shl | apply ss_i32_and | apply ss_i32_eq | apply ss_i32_ge_u | apply ss_i32_gt_u | apply ss_i64_extend_i32_u | apply ss_i64_shl | apply ss_i64_or | apply ss_i64_add | apply ss_i64x2_splat | apply ss_v128_and | apply ss_i32x4_eq | apply ss_i32x4_extract_lane rfl | apply ss_block_empty | apply ss_loop_empty)
    rw [hl0, hl1, hl2, hl3, mkSimdLocals_set_11_14]
    -- Steps 40..59: 4x i32.store8 on flat mkSimdLocals
    repeat (first | apply ss_local_get rfl | apply ss_local_set rfl | apply ss_i32_const | apply ss_i64_const | apply ss_i32_add | apply ss_i32_sub | apply ss_i32_mul | apply ss_i32_shl | apply ss_i32_and | apply ss_i32_eq | apply ss_i32_ge_u | apply ss_i32_gt_u | apply ss_i64_extend_i32_u | apply ss_i64_shl | apply ss_i64_or | apply ss_i64_add | apply ss_i64x2_splat | apply ss_v128_and | apply ss_i32x4_eq | apply ss_i32x4_extract_lane rfl | apply ss_block_empty | apply ss_loop_empty)
    apply ss_i32_store8 hout0 (by simpa only [hb0Eq] using hst0) (workerAccessSafe_memStore_output hO0)
    repeat (first | apply ss_local_get rfl | apply ss_local_set rfl | apply ss_i32_const | apply ss_i64_const | apply ss_i32_add | apply ss_i32_sub | apply ss_i32_mul | apply ss_i32_shl | apply ss_i32_and | apply ss_i32_eq | apply ss_i32_ge_u | apply ss_i32_gt_u | apply ss_i64_extend_i32_u | apply ss_i64_shl | apply ss_i64_or | apply ss_i64_add | apply ss_i64x2_splat | apply ss_v128_and | apply ss_i32x4_eq | apply ss_i32x4_extract_lane rfl | apply ss_block_empty | apply ss_loop_empty)
    apply ss_i32_store8 hout1 (by simpa only [hb1Eq] using hst1) (workerAccessSafe_memStore_output hO1)
    repeat (first | apply ss_local_get rfl | apply ss_local_set rfl | apply ss_i32_const | apply ss_i64_const | apply ss_i32_add | apply ss_i32_sub | apply ss_i32_mul | apply ss_i32_shl | apply ss_i32_and | apply ss_i32_eq | apply ss_i32_ge_u | apply ss_i32_gt_u | apply ss_i64_extend_i32_u | apply ss_i64_shl | apply ss_i64_or | apply ss_i64_add | apply ss_i64x2_splat | apply ss_v128_and | apply ss_i32x4_eq | apply ss_i32x4_extract_lane rfl | apply ss_block_empty | apply ss_loop_empty)
    apply ss_i32_store8 hout2 (by simpa only [hb2Eq] using hst2) (workerAccessSafe_memStore_output hO2)
    repeat (first | apply ss_local_get rfl | apply ss_local_set rfl | apply ss_i32_const | apply ss_i64_const | apply ss_i32_add | apply ss_i32_sub | apply ss_i32_mul | apply ss_i32_shl | apply ss_i32_and | apply ss_i32_eq | apply ss_i32_ge_u | apply ss_i32_gt_u | apply ss_i64_extend_i32_u | apply ss_i64_shl | apply ss_i64_or | apply ss_i64_add | apply ss_i64x2_splat | apply ss_v128_and | apply ss_i32x4_eq | apply ss_i32x4_extract_lane rfl | apply ss_block_empty | apply ss_loop_empty)
    apply ss_i32_store8 hout3 (by simpa only [hb3Eq] using hst3) (workerAccessSafe_memStore_output hO3)
    -- Steps 60..72: row_cnt += (m0+m1)+(m2+m3), j += 4
    repeat (first | apply ss_local_get rfl | apply ss_local_set rfl | apply ss_i32_const | apply ss_i64_const | apply ss_i32_add | apply ss_i32_sub | apply ss_i32_mul | apply ss_i32_shl | apply ss_i32_and | apply ss_i32_eq | apply ss_i32_ge_u | apply ss_i32_gt_u | apply ss_i64_extend_i32_u | apply ss_i64_shl | apply ss_i64_or | apply ss_i64_add | apply ss_i64x2_splat | apply ss_v128_and | apply ss_i32x4_eq | apply ss_i32x4_extract_lane rfl | apply ss_block_empty | apply ss_loop_empty)
    apply ss_br_0_loop
    rw [mkSimdLocals_set_16_8]
    simp only [hb0Eq, hb1Eq, hb2Eq, hb3Eq, hrcEq, hj4Eq,
               bv32_toNat_ofNat_lt hj4Lt, bv32_toNat_ofNat_lt hrcLt]
    exact SafeSteps.refl _ _ _ _
  · simp [WasmSimdCostVec.add]

/-- One 4-wide vectorized iteration of `simdVecLoopBody` (`j + 4 ≤ J`):
    executes `v128.load` on frozen catalog `I`, evaluates 4 lanes via `v128.and` + `i32x4.eq` +
    `i32x4.extract_lane 0..3`, and writes 4 bytes strictly inside `O_i`! -/
private theorem simd_vec_iter {W : Nat} (H J pages : Nat) (i : Fin W)
    (layout : L3RegionLayout W) (hlay : mkMatrixL3Layout H J W pages = some layout)
    (hosts catalog : List (BitVec 32)) (hH : hosts.length = H) (hJ : catalog.length = J)
    (h : Nat) (hhLo : sliceStart H W i.val ≤ h) (hhHi : h < sliceEnd H W i.val)
    (j : Nat) (hj4 : j + 4 ≤ J)
    (mem : WasmMem) (cost : WasmSimdCostVec)
    (hload : MatrixInputLoaded mem hosts catalog pages)
    (avail : BitVec 32) (reqPrev m0p m1p m2p m3p rowCnt : Nat)
    (avail64 total : BitVec 64) (vreqP veqP : BitVec 128)
    (hrc : rowCnt ≤ j)
    (hrcCount : rowCnt = hostRowMatchCount avail (catalog.take j))
    (hrow : RowBytesWritten mem (matrixOutBase H J + h * J) avail catalog j)
    (hslice : SliceBytesWritten mem (matrixOutBase H J) hosts catalog (sliceStart H W i.val) h)
    (outerLabels : List LabelFrameSimd) :
    let mMod := (mkMatrixL3SimdMod pages).toExecModule
    let scrPtr := matrixScratchBase H J + 4 * sliceStart H W i.val
    let rowOut := matrixOutBase H J + h * J
    let vavail := mkI32x4 avail avail avail avail
    let locs := mkSimdLocals 0 (matrixReqPtr H) (matrixOutBase H J) scrPtr
      (sliceStart H W i.val) (sliceEnd H W i.val) J h j avail.toNat reqPrev m0p m1p m2p m3p
      rowOut rowCnt avail64 total vavail vreqP veqP
    let lbl := { kind := .loop simdVecLoopBody, arity := 0, resultArity := 0,
                 vals := [], rest := simdVecLoopBody }
    ∃ mem' cost' evs m0' m1' m2' m3' rowCnt' vreq' veq',
      SafeSteps mMod layout i 74
        (mkExecState mem cost locs (lbl :: outerLabels))
        (mkExecState mem' cost'
          (mkSimdLocals 0 (matrixReqPtr H) (matrixOutBase H J) scrPtr
            (sliceStart H W i.val) (sliceEnd H W i.val) J h (j + 4) avail.toNat reqPrev
            m0' m1' m2' m3' rowOut rowCnt' avail64 total vavail vreq' veq')
          (lbl :: outerLabels))
        evs ∧
      cost.simd + 7 = cost'.simd ∧
      WasmSimdObsEvent.memLoad16 (matrixReqPtr H + 4 * j) ∈ evs ∧
      rowCnt' ≤ j + 4 ∧
      rowCnt' = hostRowMatchCount avail (catalog.take (j + 4)) ∧
      MatrixInputLoaded mem' hosts catalog pages ∧
      RowBytesWritten mem' rowOut avail catalog (j + 4) ∧
      SliceBytesWritten mem' (matrixOutBase H J) hosts catalog (sliceStart H W i.val) h := by
  dsimp only
  obtain ⟨hW, _, _, _, _, hfit, _, hmemLt32, halign, hscrFit, hinFit, hJ4Lt32⟩ :=
    mkMatrixL3Layout_bounds hlay
  obtain ⟨_, _, _, _, hlayEq⟩ := mkMatrixL3Layout_some_iff.mp hlay
  have hhLtH : h < H := Nat.lt_of_lt_of_le hhHi (sliceEnd_le_H H W i.val hW i.isLt)
  have h4j : 4 * j < 2 ^ 32 := by omega
  have hreqAddrLt32 : matrixReqPtr H + 4 * j < 2 ^ 32 := by unfold matrixReqPtr; omega
  have hrowOutLt32 : matrixOutBase H J + h * J + j < 2 ^ 32 := by
    have hmul : (h + 1) * J ≤ H * J := Nat.mul_le_mul_right J hhLtH
    rw [Nat.add_mul, Nat.one_mul] at hmul; omega
  let r0 : BitVec 32 := catalog[j]'(by omega)
  let r1 : BitVec 32 := catalog[j + 1]'(by omega)
  let r2 : BitVec 32 := catalog[j + 2]'(by omega)
  let r3 : BitVec 32 := catalog[j + 3]'(by omega)
  have hr0 : mem.loadBytesNat (matrixReqPtr H + 4 * j) 4 = .ok r0.toNat := by
    simpa [hH] using hload.catalogOk j (by omega)
  have hr1 : mem.loadBytesNat (matrixReqPtr H + 4 * j + 4) 4 = .ok r1.toNat := by
    have := hload.catalogOk (j + 1) (by omega)
    have ha : matrixReqPtr hosts.length + 4 * (j + 1) = matrixReqPtr H + 4 * j + 4 := by rw [hH]; omega
    rwa [ha] at this
  have hr2 : mem.loadBytesNat (matrixReqPtr H + 4 * j + 8) 4 = .ok r2.toNat := by
    have := hload.catalogOk (j + 2) (by omega)
    have ha : matrixReqPtr hosts.length + 4 * (j + 2) = matrixReqPtr H + 4 * j + 8 := by rw [hH]; omega
    rwa [ha] at this
  have hr3 : mem.loadBytesNat (matrixReqPtr H + 4 * j + 12) 4 = .ok r3.toNat := by
    have := hload.catalogOk (j + 3) (by omega)
    have ha : matrixReqPtr hosts.length + 4 * (j + 3) = matrixReqPtr H + 4 * j + 12 := by rw [hH]; omega
    rwa [ha] at this
  have hv128Bound : matrixReqPtr H + 4 * j + 16 ≤ mem.bytes.size := by
    rw [hload.sizeEq]; unfold matrixReqPtr; omega
  have hvLoad : readV128 mem (matrixReqPtr H + 4 * j) = .ok (mkI32x4 r0 r1 r2 r3) :=
    readV128_four_u32s mem (matrixReqPtr H + 4 * j) r0 r1 r2 r3 hv128Bound hr0 hr1 hr2 hr3
  have hReq16InI : layout.inputRegion.containsRange (matrixReqPtr H + 4 * j) 16 := by
    rw [hlayEq]; dsimp [ByteRegion.containsRange, buildMatrixL3Layout, matrixReqPtr, matrixInputBytes]; omega
  let b0 : BitVec 32 := if (r0 &&& avail) == r0 then 1#32 else 0#32
  let b1 : BitVec 32 := if (r1 &&& avail) == r1 then 1#32 else 0#32
  let b2 : BitVec 32 := if (r2 &&& avail) == r2 then 1#32 else 0#32
  let b3 : BitVec 32 := if (r3 &&& avail) == r3 then 1#32 else 0#32
  obtain ⟨hl0, hl1, hl2, hl3⟩ := simd_lane_match_eq r0 r1 r2 r3 avail
  have houtBaseBound : matrixOutBase H J + h * J + j + 4 ≤ mem.bytes.size := by
    rw [hload.sizeEq]
    have hmul : (h + 1) * J ≤ H * J := Nat.mul_le_mul_right J hhLtH
    rw [Nat.add_mul, Nat.one_mul] at hmul
    unfold matrixL3TotalBytes at hfit; omega
  obtain ⟨mem1, hst0, hpg1, hsz1, hget0, hne0⟩ :=
    storeByte1_spec mem (matrixOutBase H J + h * J + j) b0.toNat (by omega)
  obtain ⟨mem2, hst1, hpg2, hsz2, hget1, hne1⟩ :=
    storeByte1_spec mem1 (matrixOutBase H J + h * J + j + 1) b1.toNat (by rw [hsz1]; omega)
  obtain ⟨mem3, hst2, hpg3, hsz3, hget2, hne2⟩ :=
    storeByte1_spec mem2 (matrixOutBase H J + h * J + j + 2) b2.toNat (by rw [hsz2, hsz1]; omega)
  obtain ⟨mem4, hst3, hpg4, hsz4, hget3, hne3⟩ :=
    storeByte1_spec mem3 (matrixOutBase H J + h * J + j + 3) b3.toNat (by rw [hsz3, hsz2, hsz1]; omega)
  have hOutInO : ∀ k, k < 4 →
      (layout.outputRegion i).containsRange (matrixOutBase H J + h * J + j + k) 1 := by
    intro k hk
    rw [hlayEq]; dsimp [ByteRegion.containsRange, buildMatrixL3Layout]
    have h1 : sliceStart H W i.val * J ≤ h * J := Nat.mul_le_mul_right J hhLo
    have h2 : (h + 1) * J ≤ sliceEnd H W i.val * J := Nat.mul_le_mul_right J hhHi
    have h3 : sliceStart H W i.val * J + sliceHosts H W i.val * J = sliceEnd H W i.val * J := by
      unfold sliceEnd; rw [Nat.add_mul]
    rw [Nat.add_mul, Nat.one_mul] at h2; omega
  have hgtFalse : decide ((BitVec.ofNat 32 j + 4#32).toNat > (BitVec.ofNat 32 J).toNat) = false := by
    rw [bv32_add_ofNat_lt (by omega), bv32_toNat_ofNat_lt (by omega), bv32_toNat_ofNat_lt (by omega)]
    simp; omega
  have hreqAddrEq : (BitVec.ofNat 32 (matrixReqPtr H) +
      BitVec.shiftLeft (BitVec.ofNat 32 j) ((2#32).toNat % 32)).toNat + 0 =
      matrixReqPtr H + 4 * j := by
    rw [bv32_shl2_ofNat_lt h4j, bv32_add_ofNat_lt hreqAddrLt32,
        bv32_toNat_ofNat_lt hreqAddrLt32, Nat.add_zero]
  have houtAddrEq : ∀ k, (BitVec.ofNat 32 (matrixOutBase H J + h * J) + BitVec.ofNat 32 j).toNat + k =
      matrixOutBase H J + h * J + j + k := by
    intro k; rw [bv32_add_ofNat_lt hrowOutLt32, bv32_toNat_ofNat_lt hrowOutLt32]
  have hbLe : b0.toNat ≤ 1 ∧ b1.toNat ≤ 1 ∧ b2.toNat ≤ 1 ∧ b3.toNat ≤ 1 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only [b0]; cases ((r0 &&& avail) == r0) <;> decide
    · dsimp only [b1]; cases ((r1 &&& avail) == r1) <;> decide
    · dsimp only [b2]; cases ((r2 &&& avail) == r2) <;> decide
    · dsimp only [b3]; cases ((r3 &&& avail) == r3) <;> decide
  have hrcEq : BitVec.ofNat 32 rowCnt + ((b0 + b1) + (b2 + b3)) =
      BitVec.ofNat 32 (rowCnt + (b0.toNat + b1.toNat + b2.toNat + b3.toNat)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, bv32_toNat_ofNat_lt (by omega : rowCnt < 2 ^ 32),
               bv32_toNat_ofNat_lt (by omega : rowCnt + (b0.toNat + b1.toNat + b2.toNat + b3.toNat) < 2 ^ 32)]
    omega
  have hj4Eq : BitVec.ofNat 32 j + 4#32 = BitVec.ofNat 32 (j + 4) := bv32_add_ofNat_lt (by omega)
  have hgetOutside : ∀ addr,
      addr ≠ matrixOutBase H J + h * J + j →
      addr ≠ matrixOutBase H J + h * J + j + 1 →
      addr ≠ matrixOutBase H J + h * J + j + 2 →
      addr ≠ matrixOutBase H J + h * J + j + 3 →
      mem4.bytes.getD addr 0 = mem.bytes.getD addr 0 := fun addr h0 h1 h2 h3 =>
    (hne3 addr h3).trans ((hne2 addr h2).trans ((hne1 addr h1).trans (hne0 addr h0)))
  have hszEq : mem4.bytes.size = mem.bytes.size := hsz4.trans (hsz3.trans (hsz2.trans hsz1))
  have hload' : MatrixInputLoaded mem4 hosts catalog pages :=
    { pagesEq := (hpg4.trans (hpg3.trans (hpg2.trans hpg1))).trans hload.pagesEq
      sizeEq  := hszEq.trans hload.sizeEq
      hostsOk := memHasU32s_preserve hszEq.symm
        (fun addr ha => hgetOutside addr
          (by unfold matrixOutBase matrixInputBytes; omega)
          (by unfold matrixOutBase matrixInputBytes; omega)
          (by unfold matrixOutBase matrixInputBytes; omega)
          (by unfold matrixOutBase matrixInputBytes; omega))
        hload.hostsOk
      catalogOk := memHasU32s_preserve hszEq.symm
        (fun addr ha => hgetOutside addr
          (by unfold matrixReqPtr matrixOutBase matrixInputBytes at *; omega)
          (by unfold matrixReqPtr matrixOutBase matrixInputBytes at *; omega)
          (by unfold matrixReqPtr matrixOutBase matrixInputBytes at *; omega)
          (by unfold matrixReqPtr matrixOutBase matrixInputBytes at *; omega))
        hload.catalogOk }
  have hrow' : RowBytesWritten mem4 (matrixOutBase H J + h * J) avail catalog (j + 4) := by
    intro j' hj' hjc
    by_cases h0 : j' = j
    · subst h0
      rw [hne3 _ (by omega), hne2 _ (by omega), hne1 _ (by omega), hget0]
      exact matchBit_toByte r0 avail
    · by_cases h1 : j' = j + 1
      · subst h1
        have ha : matrixOutBase H J + h * J + (j + 1) = matrixOutBase H J + h * J + j + 1 := by omega
        rw [ha, hne3 _ (by omega), hne2 _ (by omega), hget1]
        exact matchBit_toByte r1 avail
      · by_cases h2 : j' = j + 2
        · subst h2
          have ha : matrixOutBase H J + h * J + (j + 2) = matrixOutBase H J + h * J + j + 2 := by omega
          rw [ha, hne3 _ (by omega), hget2]
          exact matchBit_toByte r2 avail
        · by_cases h3 : j' = j + 3
          · subst h3
            have ha : matrixOutBase H J + h * J + (j + 3) = matrixOutBase H J + h * J + j + 3 := by omega
            rw [ha, hget3]
            exact matchBit_toByte r3 avail
          · rw [hgetOutside _ (by omega) (by omega) (by omega) (by omega)]
            exact hrow j' (by omega) hjc
  have hslice' : SliceBytesWritten mem4 (matrixOutBase H J) hosts catalog (sliceStart H W i.val) h := by
    intro h' hlo hhi hh' j' hj'
    have hlt : h' * J + j' < h * J + j := by
      have h1 : (h' + 1) * J ≤ h * J := Nat.mul_le_mul_right J hhi
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    rw [hgetOutside _ (by rw [hJ]; omega) (by rw [hJ]; omega) (by rw [hJ]; omega) (by rw [hJ]; omega)]
    exact hslice h' hlo hhi hh' j' hj'
  have hbrFalse : ((if decide ((BitVec.ofNat 32 j + 4#32).toNat > (BitVec.ofNat 32 J).toNat)
      then 1#32 else 0#32) != 0#32) = false := by rw [hgtFalse]; decide
  obtain ⟨cost', hst, hcs⟩ := simd_vec_iter_core
    (mMod := (mkMatrixL3SimdMod pages).toExecModule) (layout := layout) (i := i)
    (reqPtr := matrixReqPtr H) (outBase := matrixOutBase H J)
    (scrPtr := matrixScratchBase H J + 4 * sliceStart H W i.val)
    (hStart := sliceStart H W i.val) (hEnd := sliceEnd H W i.val) (J := J) (h := h) (j := j)
    (availNat := avail.toNat) (reqPrev := reqPrev) (m0p := m0p) (m1p := m1p) (m2p := m2p) (m3p := m3p)
    (rowOut := matrixOutBase H J + h * J) (rowCnt := rowCnt)
    (avail64 := avail64) (total := total)
    (vavG := mkI32x4 avail avail avail avail) (vreqP := vreqP) (veqP := veqP)
    (vreqG := mkI32x4 r0 r1 r2 r3)
    (veqG := i32x4Eq (v128And (mkI32x4 r0 r1 r2 r3) (mkI32x4 avail avail avail avail)) (mkI32x4 r0 r1 r2 r3))
    (b0 := b0) (b1 := b1) (b2 := b2) (b3 := b3)
    (mem := mem) (mem1 := mem1) (mem2 := mem2) (mem3 := mem3) (mem4 := mem4) (cost := cost)
    (outerLabels := outerLabels)
    hbrFalse hreqAddrEq hvLoad hReq16InI rfl hl0 hl1 hl2 hl3
    (by simpa using houtAddrEq 0) (houtAddrEq 1) (houtAddrEq 2) (houtAddrEq 3)
    hst0 hst1 hst2 hst3
    (by simpa using hOutInO 0 (by decide)) (hOutInO 1 (by decide))
    (hOutInO 2 (by decide)) (hOutInO 3 (by decide))
    hrcEq hj4Eq (by omega) (by omega)
  have hrcTake4 : rowCnt + (b0.toNat + b1.toNat + b2.toNat + b3.toNat) =
      hostRowMatchCount avail (catalog.take (j + 4)) := by
    have hb0n : b0.toNat = (featureMaskByte avail r0).toNat := matchBit_toNat r0 avail
    have hb1n : b1.toNat = (featureMaskByte avail r1).toNat := matchBit_toNat r1 avail
    have hb2n : b2.toNat = (featureMaskByte avail r2).toNat := matchBit_toNat r2 avail
    have hb3n : b3.toNat = (featureMaskByte avail r3).toNat := matchBit_toNat r3 avail
    have ht1 := hostRowMatchCount_take_succ avail catalog j (by omega)
    have ht2 := hostRowMatchCount_take_succ avail catalog (j + 1) (by omega)
    have ht3 := hostRowMatchCount_take_succ avail catalog (j + 2) (by omega)
    have ht4 := hostRowMatchCount_take_succ avail catalog (j + 3) (by omega)
    rw [show j + 1 + 1 = j + 2 by omega] at ht2
    rw [show j + 2 + 1 = j + 3 by omega] at ht3
    rw [show j + 3 + 1 = j + 4 by omega] at ht4
    dsimp only [r0, r1, r2, r3] at hb0n hb1n hb2n hb3n
    rw [hrcCount, hb0n, hb1n, hb2n, hb3n]
    omega
  exact ⟨mem4, cost', _, b0.toNat, b1.toNat, b2.toNat, b3.toNat,
         rowCnt + (b0.toNat + b1.toNat + b2.toNat + b3.toNat),
         mkI32x4 r0 r1 r2 r3,
         i32x4Eq (v128And (mkI32x4 r0 r1 r2 r3) (mkI32x4 avail avail avail avail)) (mkI32x4 r0 r1 r2 r3),
         hst, hcs, by simp, by omega, hrcTake4, hload', hrow', hslice'⟩

/-- Complete SIMD 4-wide vector loop induction over `q` blocks of 4 elements. -/
private theorem simd_vec_loop {W : Nat} (H J pages : Nat) (i : Fin W)
    (layout : L3RegionLayout W) (hlay : mkMatrixL3Layout H J W pages = some layout)
    (hosts catalog : List (BitVec 32)) (hH : hosts.length = H) (hJ : catalog.length = J)
    (h : Nat) (hhLo : sliceStart H W i.val ≤ h) (hhHi : h < sliceEnd H W i.val)
    (avail : BitVec 32) (avail64 total : BitVec 64)
    (outerRest : List InstrSimd) (outerLabels : List LabelFrameSimd) :
    ∀ (q j reqPrev m0p m1p m2p m3p rowCnt : Nat) (vreqP veqP : BitVec 128)
      (mem : WasmMem) (cost : WasmSimdCostVec),
      j + 4 * q ≤ J →
      J < j + 4 * q + 4 →
      rowCnt ≤ j →
      rowCnt = hostRowMatchCount avail (catalog.take j) →
      MatrixInputLoaded mem hosts catalog pages →
      RowBytesWritten mem (matrixOutBase H J + h * J) avail catalog j →
      SliceBytesWritten mem (matrixOutBase H J) hosts catalog (sliceStart H W i.val) h →
      let mMod := (mkMatrixL3SimdMod pages).toExecModule
      let scrPtr := matrixScratchBase H J + 4 * sliceStart H W i.val
      let rowOut := matrixOutBase H J + h * J
      let vavail := mkI32x4 avail avail avail avail
      let locs := mkSimdLocals 0 (matrixReqPtr H) (matrixOutBase H J) scrPtr
        (sliceStart H W i.val) (sliceEnd H W i.val) J h j avail.toNat reqPrev m0p m1p m2p m3p
        rowOut rowCnt avail64 total vavail vreqP veqP
      let innerLbl := { kind := .loop simdVecLoopBody, arity := 0, resultArity := 0,
                        vals := [], rest := simdVecLoopBody }
      let blkLbl := { kind := .block, arity := 0, resultArity := 0, vals := [], rest := [] }
      let parLbl := { kind := .loop simdOuterBody, arity := 0, resultArity := 0,
                      vals := [], rest := outerRest }
      ∃ mem' cost' evs m0' m1' m2' m3' rowCnt' vreq' veq',
        SafeSteps mMod layout i (74 * q + 6)
          (mkExecState mem cost locs (innerLbl :: blkLbl :: parLbl :: outerLabels))
          (mkExecState mem' cost'
            (mkSimdLocals 0 (matrixReqPtr H) (matrixOutBase H J) scrPtr
              (sliceStart H W i.val) (sliceEnd H W i.val) J h (j + 4 * q) avail.toNat reqPrev
              m0' m1' m2' m3' rowOut rowCnt' avail64 total vavail vreq' veq')
            (parLbl :: outerLabels))
          evs ∧
        cost.simd + 7 * q = cost'.simd ∧
        (0 < q → WasmSimdObsEvent.memLoad16 (matrixReqPtr H + 4 * j) ∈ evs) ∧
        rowCnt' ≤ j + 4 * q ∧
        rowCnt' = hostRowMatchCount avail (catalog.take (j + 4 * q)) ∧
        MatrixInputLoaded mem' hosts catalog pages ∧
        RowBytesWritten mem' rowOut avail catalog (j + 4 * q) ∧
        SliceBytesWritten mem' (matrixOutBase H J) hosts catalog (sliceStart H W i.val) h := by
  intro q
  induction q with
  | zero =>
    intro j reqPrev m0p m1p m2p m3p rowCnt vreqP veqP mem cost hle hlt hrc hrcEq hload hrow hslice
    dsimp only
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hJ4Lt32⟩ := mkMatrixL3Layout_bounds hlay
    have hgtTrue : decide ((BitVec.ofNat 32 j + 4#32).toNat > (BitVec.ofNat 32 J).toNat) = true := by
      rw [bv32_add_ofNat_lt (by omega), bv32_toNat_ofNat_lt (by omega), bv32_toNat_ofNat_lt (by omega)]
      simp; omega
    have hbrTrue : ((if decide ((BitVec.ofNat 32 j + 4#32).toNat > (BitVec.ofNat 32 J).toNat)
        then 1#32 else 0#32) != 0#32) = true := by rw [hgtTrue]; decide
    have hsteps : ∃ cost',
        SafeSteps (mkMatrixL3SimdMod pages).toExecModule layout i 6
          (mkExecState mem cost
            (mkSimdLocals 0 (matrixReqPtr H) (matrixOutBase H J)
              (matrixScratchBase H J + 4 * sliceStart H W i.val)
              (sliceStart H W i.val) (sliceEnd H W i.val) J h j avail.toNat reqPrev m0p m1p m2p m3p
              (matrixOutBase H J + h * J) rowCnt avail64 total (mkI32x4 avail avail avail avail) vreqP veqP)
            ({ kind := .loop simdVecLoopBody, arity := 0, resultArity := 0,
               vals := [], rest := simdVecLoopBody } ::
             { kind := .block, arity := 0, resultArity := 0, vals := [], rest := [] } ::
             { kind := .loop simdOuterBody, arity := 0, resultArity := 0,
               vals := [], rest := outerRest } :: outerLabels))
          (mkExecState mem cost'
            (mkSimdLocals 0 (matrixReqPtr H) (matrixOutBase H J)
              (matrixScratchBase H J + 4 * sliceStart H W i.val)
              (sliceStart H W i.val) (sliceEnd H W i.val) J h (j + 4 * 0) avail.toNat reqPrev
              m0p m1p m2p m3p (matrixOutBase H J + h * J) rowCnt avail64 total
              (mkI32x4 avail avail avail avail) vreqP veqP)
            ({ kind := .loop simdOuterBody, arity := 0, resultArity := 0,
               vals := [], rest := outerRest } :: outerLabels))
          [.branch true, .br 1] ∧
        cost.simd + 7 * 0 = cost'.simd := by
      constructor
      constructor
      · dsimp only [simdVecLoopBody]
        repeat (first | apply ss_local_get rfl | apply ss_local_set rfl | apply ss_i32_const | apply ss_i64_const | apply ss_i32_add | apply ss_i32_sub | apply ss_i32_mul | apply ss_i32_shl | apply ss_i32_and | apply ss_i32_eq | apply ss_i32_ge_u | apply ss_i32_gt_u | apply ss_i64_extend_i32_u | apply ss_i64_shl | apply ss_i64_or | apply ss_i64_add | apply ss_i64x2_splat | apply ss_v128_and | apply ss_i32x4_eq | apply ss_i32x4_extract_lane rfl | apply ss_block_empty | apply ss_loop_empty)
        apply ss_br_if_true_exit1 hbrTrue
        simp only [Nat.mul_zero, Nat.add_zero]
        exact SafeSteps.refl _ _ _ _
      · simp [WasmSimdCostVec.add]
    obtain ⟨cost', hst, hcs⟩ := hsteps
    exact ⟨mem, cost', _, m0p, m1p, m2p, m3p, rowCnt, vreqP, veqP, hst, hcs, fun h0 => by omega,
           by simpa using hrc, by simpa using hrcEq, hload, by simpa using hrow, hslice⟩
  | succ q' ih =>
    intro j reqPrev m0p m1p m2p m3p rowCnt vreqP veqP mem cost hle hlt hrc hrcEq hload hrow hslice
    obtain ⟨mem1, cost1, evs1, m0_1, m1_1, m2_1, m3_1, rc1, vreq1, veq1,
            hs1, hsimd1, hload16_1, hrc1, hrc1Eq, hload1, hrow1, hslice1⟩ :=
      simd_vec_iter H J pages i layout hlay hosts catalog hH hJ h hhLo hhHi j (by omega)
        mem cost hload avail reqPrev m0p m1p m2p m3p rowCnt avail64 total vreqP veqP hrc hrcEq hrow hslice _
    obtain ⟨mem2, cost2, evs2, m0_2, m1_2, m2_2, m3_2, rc2, vreq2, veq2,
            hs2, hsimd2, _, hrc2, hrc2Eq, hload2, hrow2, hslice2⟩ :=
      ih (j + 4) reqPrev m0_1 m1_1 m2_1 m3_1 rc1 vreq1 veq1 mem1 cost1
        (by omega) (by omega) hrc1 hrc1Eq hload1 hrow1 hslice1
    have hcnt : 74 + (74 * q' + 6) = 74 * (q' + 1) + 6 := by omega
    have hjEq : j + 4 + 4 * q' = j + 4 * (q' + 1) := by omega
    refine ⟨mem2, cost2, evs1 ++ evs2, m0_2, m1_2, m2_2, m3_2, rc2, vreq2, veq2, ?_,
            by omega, fun _ => List.mem_append_left _ hload16_1,
            by omega, by rwa [← hjEq], hload2, by rwa [← hjEq], hslice2⟩
    rw [← hcnt, ← hjEq]
    exact hs1.trans hs2

/-- One iteration of the SIMD scalar remainder tail loop (`j < J`). -/
private theorem simd_tail_iter {W : Nat} (H J pages : Nat) (i : Fin W)
    (layout : L3RegionLayout W) (hlay : mkMatrixL3Layout H J W pages = some layout)
    (hosts catalog : List (BitVec 32)) (hH : hosts.length = H) (hJ : catalog.length = J)
    (h : Nat) (hhLo : sliceStart H W i.val ≤ h) (hhHi : h < sliceEnd H W i.val)
    (j : Nat) (hj : j < J)
    (mem : WasmMem) (cost : WasmSimdCostVec)
    (hload : MatrixInputLoaded mem hosts catalog pages)
    (avail : BitVec 32) (reqPrev m0p m1p m2p m3p rowCnt : Nat)
    (avail64 total : BitVec 64) (vavail vreqP veqP : BitVec 128)
    (hrc : rowCnt ≤ j)
    (hrcEq : rowCnt = hostRowMatchCount avail (catalog.take j))
    (hrow : RowBytesWritten mem (matrixOutBase H J + h * J) avail catalog j)
    (hslice : SliceBytesWritten mem (matrixOutBase H J) hosts catalog (sliceStart H W i.val) h)
    (outerLabels : List LabelFrameSimd) :
    let mMod := (mkMatrixL3SimdMod pages).toExecModule
    let scrPtr := matrixScratchBase H J + 4 * sliceStart H W i.val
    let rowOut := matrixOutBase H J + h * J
    let locs := mkSimdLocals 0 (matrixReqPtr H) (matrixOutBase H J) scrPtr
      (sliceStart H W i.val) (sliceEnd H W i.val) J h j avail.toNat reqPrev m0p m1p m2p m3p
      rowOut rowCnt avail64 total vavail vreqP veqP
    let lbl := { kind := .loop simdTailLoopBody, arity := 0, resultArity := 0,
                 vals := [], rest := simdTailLoopBody }
    ∃ mem' cost' evs req' m0' rowCnt',
      SafeSteps mMod layout i 31
        (mkExecState mem cost locs (lbl :: outerLabels))
        (mkExecState mem' cost'
          (mkSimdLocals 0 (matrixReqPtr H) (matrixOutBase H J) scrPtr
            (sliceStart H W i.val) (sliceEnd H W i.val) J h (j + 1) avail.toNat req' m0' m1p m2p m3p
            rowOut rowCnt' avail64 total vavail vreqP veqP)
          (lbl :: outerLabels))
        evs ∧
      cost.simd = cost'.simd ∧
      rowCnt' ≤ j + 1 ∧
      rowCnt' = hostRowMatchCount avail (catalog.take (j + 1)) ∧
      MatrixInputLoaded mem' hosts catalog pages ∧
      RowBytesWritten mem' rowOut avail catalog (j + 1) ∧
      SliceBytesWritten mem' (matrixOutBase H J) hosts catalog (sliceStart H W i.val) h := by
  dsimp only
  obtain ⟨hW, _, _, _, _, hfit, _, hmemLt32, halign, hscrFit, hinFit, _⟩ :=
    mkMatrixL3Layout_bounds hlay
  obtain ⟨_, _, _, _, hlayEq⟩ := mkMatrixL3Layout_some_iff.mp hlay
  have hhLtH : h < H := Nat.lt_of_lt_of_le hhHi (sliceEnd_le_H H W i.val hW i.isLt)
  have h4j : 4 * j < 2 ^ 32 := by omega
  have hreqAddrLt32 : matrixReqPtr H + 4 * j < 2 ^ 32 := by unfold matrixReqPtr; omega
  have hrowOutLt32 : matrixOutBase H J + h * J + j < 2 ^ 32 := by
    have hmul : (h + 1) * J ≤ H * J := Nat.mul_le_mul_right J hhLtH
    rw [Nat.add_mul, Nat.one_mul] at hmul; omega
  have hreqVal : mem.loadBytesNat (matrixReqPtr H + 4 * j) 4 =
      .ok (catalog[j]'(by omega)).toNat := by simpa [hH] using hload.catalogOk j (by omega)
  let reqBv : BitVec 32 := catalog[j]'(by omega)
  let mBv : BitVec 32 := if (reqBv &&& avail) == reqBv then 1#32 else 0#32
  have hstBound : matrixOutBase H J + h * J + j + 1 ≤ mem.bytes.size := by
    rw [hload.sizeEq]
    have hmul : (h + 1) * J ≤ H * J := Nat.mul_le_mul_right J hhLtH
    rw [Nat.add_mul, Nat.one_mul] at hmul
    unfold matrixL3TotalBytes at hfit; omega
  obtain ⟨mem', hstoreEq, hpg', hsz', hgetSelf, hgetNe⟩ :=
    storeByte1_spec mem (matrixOutBase H J + h * J + j) mBv.toNat hstBound
  have hReqInI : layout.inputRegion.containsRange (matrixReqPtr H + 4 * j) 4 := by
    rw [hlayEq]; dsimp [ByteRegion.containsRange, buildMatrixL3Layout, matrixReqPtr, matrixInputBytes]; omega
  have hOutInO : (layout.outputRegion i).containsRange (matrixOutBase H J + h * J + j) 1 := by
    rw [hlayEq]; dsimp [ByteRegion.containsRange, buildMatrixL3Layout]
    have h1 : sliceStart H W i.val * J ≤ h * J := Nat.mul_le_mul_right J hhLo
    have h2 : (h + 1) * J ≤ sliceEnd H W i.val * J := Nat.mul_le_mul_right J hhHi
    have h3 : sliceStart H W i.val * J + sliceHosts H W i.val * J = sliceEnd H W i.val * J := by
      unfold sliceEnd; rw [Nat.add_mul]
    rw [Nat.add_mul, Nat.one_mul] at h2; omega
  have hgeFalse : decide ((BitVec.ofNat 32 j).toNat ≥ (BitVec.ofNat 32 J).toNat) = false := by
    rw [bv32_toNat_ofNat_lt (by omega), bv32_toNat_ofNat_lt (by omega)]; simp; omega
  have hbrFalse : ((if decide ((BitVec.ofNat 32 j).toNat ≥ (BitVec.ofNat 32 J).toNat)
      then 1#32 else 0#32) != 0#32) = false := by rw [hgeFalse]; decide
  have hreqAddrEq : (BitVec.ofNat 32 (matrixReqPtr H) +
      BitVec.shiftLeft (BitVec.ofNat 32 j) ((2#32).toNat % 32)).toNat + 0 =
      matrixReqPtr H + 4 * j := by
    rw [bv32_shl2_ofNat_lt h4j, bv32_add_ofNat_lt hreqAddrLt32,
        bv32_toNat_ofNat_lt hreqAddrLt32, Nat.add_zero]
  have havEq : BitVec.ofNat 32 avail.toNat = avail := by simp
  have hreqEq : BitVec.ofNat 32 (catalog[j]'(by omega)).toNat = reqBv := by simp [reqBv]
  have houtAddrEq : (BitVec.ofNat 32 (matrixOutBase H J + h * J) + BitVec.ofNat 32 j).toNat + 0 =
      matrixOutBase H J + h * J + j := by
    rw [bv32_add_ofNat_lt hrowOutLt32, bv32_toNat_ofNat_lt hrowOutLt32, Nat.add_zero]
  have hmle : mBv.toNat ≤ 1 := by dsimp only [mBv]; cases ((reqBv &&& avail) == reqBv) <;> decide
  have hrcAdd : BitVec.ofNat 32 rowCnt + mBv = BitVec.ofNat 32 (rowCnt + mBv.toNat) := by
    calc BitVec.ofNat 32 rowCnt + mBv
        = BitVec.ofNat 32 rowCnt + BitVec.ofNat 32 mBv.toNat := by simp
      _ = BitVec.ofNat 32 (rowCnt + mBv.toNat) := bv32_add_ofNat_lt (by omega)
  have hjAdd : BitVec.ofNat 32 j + 1#32 = BitVec.ofNat 32 (j + 1) := bv32_add_ofNat_lt (by omega)
  have hload' : MatrixInputLoaded mem' hosts catalog pages :=
    { pagesEq := hpg'.trans hload.pagesEq
      sizeEq  := hsz'.trans hload.sizeEq
      hostsOk := memHasU32s_preserve hsz'.symm
        (fun addr ha => hgetNe addr (by unfold matrixOutBase matrixInputBytes; omega)) hload.hostsOk
      catalogOk := memHasU32s_preserve hsz'.symm
        (fun addr ha => hgetNe addr (by unfold matrixReqPtr matrixOutBase matrixInputBytes at *; omega))
        hload.catalogOk }
  have hrow' : RowBytesWritten mem' (matrixOutBase H J + h * J) avail catalog (j + 1) := by
    intro j' hj' hjc
    by_cases heq : j' = j
    · subst heq; rw [hgetSelf]; exact matchBit_toByte reqBv avail
    · rw [hgetNe (matrixOutBase H J + h * J + j') (by omega)]; exact hrow j' (by omega) hjc
  have hslice' : SliceBytesWritten mem' (matrixOutBase H J) hosts catalog (sliceStart H W i.val) h := by
    intro h' hlo hhi hh' j' hj'
    have hlt : h' * J + j' < h * J + j := by
      have h1 : (h' + 1) * J ≤ h * J := Nat.mul_le_mul_right J hhi
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    rw [hgetNe (matrixOutBase H J + h' * catalog.length + j') (by rw [hJ]; omega)]
    exact hslice h' hlo hhi hh' j' hj'
  have hsteps : ∃ cost',
      SafeSteps (mkMatrixL3SimdMod pages).toExecModule layout i 31
        (mkExecState mem cost
          (mkSimdLocals 0 (matrixReqPtr H) (matrixOutBase H J)
            (matrixScratchBase H J + 4 * sliceStart H W i.val)
            (sliceStart H W i.val) (sliceEnd H W i.val) J h j avail.toNat reqPrev m0p m1p m2p m3p
            (matrixOutBase H J + h * J) rowCnt avail64 total vavail vreqP veqP)
          ({ kind := .loop simdTailLoopBody, arity := 0, resultArity := 0,
             vals := [], rest := simdTailLoopBody } :: outerLabels))
        (mkExecState mem' cost'
          (mkSimdLocals 0 (matrixReqPtr H) (matrixOutBase H J)
            (matrixScratchBase H J + 4 * sliceStart H W i.val)
            (sliceStart H W i.val) (sliceEnd H W i.val) J h (j + 1) avail.toNat reqBv.toNat
            mBv.toNat m1p m2p m3p (matrixOutBase H J + h * J) (rowCnt + mBv.toNat) avail64 total
            vavail vreqP veqP)
          ({ kind := .loop simdTailLoopBody, arity := 0, resultArity := 0,
             vals := [], rest := simdTailLoopBody } :: outerLabels))
        [.branch false, .memLoad (matrixReqPtr H + 4 * j) 4,
         .memStore (matrixOutBase H J + h * J + j) 1, .br 0] ∧
      cost.simd = cost'.simd := by
    constructor
    constructor
    · dsimp only [simdTailLoopBody]
      repeat (first | apply ss_local_get rfl | apply ss_local_set rfl | apply ss_i32_const | apply ss_i64_const | apply ss_i32_add | apply ss_i32_sub | apply ss_i32_mul | apply ss_i32_shl | apply ss_i32_and | apply ss_i32_eq | apply ss_i32_ge_u | apply ss_i32_gt_u | apply ss_i64_extend_i32_u | apply ss_i64_shl | apply ss_i64_or | apply ss_i64_add | apply ss_i64x2_splat | apply ss_v128_and | apply ss_i32x4_eq | apply ss_i32x4_extract_lane rfl | apply ss_block_empty | apply ss_loop_empty)
      apply ss_br_if_false hbrFalse
      repeat (first | apply ss_local_get rfl | apply ss_local_set rfl | apply ss_i32_const | apply ss_i64_const | apply ss_i32_add | apply ss_i32_sub | apply ss_i32_mul | apply ss_i32_shl | apply ss_i32_and | apply ss_i32_eq | apply ss_i32_ge_u | apply ss_i32_gt_u | apply ss_i64_extend_i32_u | apply ss_i64_shl | apply ss_i64_or | apply ss_i64_add | apply ss_i64x2_splat | apply ss_v128_and | apply ss_i32x4_eq | apply ss_i32x4_extract_lane rfl | apply ss_block_empty | apply ss_loop_empty)
      apply ss_i32_load hreqAddrEq hreqVal (workerAccessSafe_memLoad_input hReqInI)
      repeat (first | apply ss_local_get rfl | apply ss_local_set rfl | apply ss_i32_const | apply ss_i64_const | apply ss_i32_add | apply ss_i32_sub | apply ss_i32_mul | apply ss_i32_shl | apply ss_i32_and | apply ss_i32_eq | apply ss_i32_ge_u | apply ss_i32_gt_u | apply ss_i64_extend_i32_u | apply ss_i64_shl | apply ss_i64_or | apply ss_i64_add | apply ss_i64x2_splat | apply ss_v128_and | apply ss_i32x4_eq | apply ss_i32x4_extract_lane rfl | apply ss_block_empty | apply ss_loop_empty)
      apply ss_i32_store8 houtAddrEq
        (by simpa only [hreqEq, havEq] using hstoreEq)
        (workerAccessSafe_memStore_output hOutInO)
      repeat (first | apply ss_local_get rfl | apply ss_local_set rfl | apply ss_i32_const | apply ss_i64_const | apply ss_i32_add | apply ss_i32_sub | apply ss_i32_mul | apply ss_i32_shl | apply ss_i32_and | apply ss_i32_eq | apply ss_i32_ge_u | apply ss_i32_gt_u | apply ss_i64_extend_i32_u | apply ss_i64_shl | apply ss_i64_or | apply ss_i64_add | apply ss_i64x2_splat | apply ss_v128_and | apply ss_i32x4_eq | apply ss_i32x4_extract_lane rfl | apply ss_block_empty | apply ss_loop_empty)
      apply ss_br_0_loop
      rw [simdTail_locs_update]
      simp only [hreqEq, havEq, hjAdd, bv32_toNat_ofNat_lt (by omega : j + 1 < 2 ^ 32)]
      have hrcEq' : (BitVec.ofNat 32 rowCnt +
          (if (reqBv &&& avail) == reqBv then 1#32 else 0#32)).toNat =
          rowCnt + mBv.toNat := by
        change (BitVec.ofNat 32 rowCnt + mBv).toNat = rowCnt + mBv.toNat
        rw [hrcAdd, bv32_toNat_ofNat_lt (by omega)]
      rw [hrcEq']
      exact SafeSteps.refl _ _ _ _
    · simp [WasmSimdCostVec.add]
  obtain ⟨cost', hst, hcs⟩ := hsteps
  have hrcTake1 : rowCnt + mBv.toNat = hostRowMatchCount avail (catalog.take (j + 1)) := by
    have hmn : mBv.toNat = (featureMaskByte avail reqBv).toNat := matchBit_toNat reqBv avail
    rw [hrcEq, hmn, ← hostRowMatchCount_take_succ avail catalog j (by omega)]
  exact ⟨mem', cost', _, reqBv.toNat, mBv.toNat, rowCnt + mBv.toNat, hst, hcs,
         by omega, hrcTake1, hload', hrow', hslice'⟩

/-- Complete SIMD scalar remainder tail loop induction from `j` to `J`. -/
private theorem simd_tail_loop {W : Nat} (H J pages : Nat) (i : Fin W)
    (layout : L3RegionLayout W) (hlay : mkMatrixL3Layout H J W pages = some layout)
    (hosts catalog : List (BitVec 32)) (hH : hosts.length = H) (hJ : catalog.length = J)
    (h : Nat) (hhLo : sliceStart H W i.val ≤ h) (hhHi : h < sliceEnd H W i.val)
    (avail : BitVec 32) (avail64 total : BitVec 64) (vavail : BitVec 128)
    (outerRest : List InstrSimd) (outerLabels : List LabelFrameSimd) :
    ∀ (rem j reqPrev m0p m1p m2p m3p rowCnt : Nat) (vreqP veqP : BitVec 128)
      (mem : WasmMem) (cost : WasmSimdCostVec),
      j + rem = J →
      rowCnt ≤ j →
      rowCnt = hostRowMatchCount avail (catalog.take j) →
      MatrixInputLoaded mem hosts catalog pages →
      RowBytesWritten mem (matrixOutBase H J + h * J) avail catalog j →
      SliceBytesWritten mem (matrixOutBase H J) hosts catalog (sliceStart H W i.val) h →
      let mMod := (mkMatrixL3SimdMod pages).toExecModule
      let scrPtr := matrixScratchBase H J + 4 * sliceStart H W i.val
      let rowOut := matrixOutBase H J + h * J
      let locs := mkSimdLocals 0 (matrixReqPtr H) (matrixOutBase H J) scrPtr
        (sliceStart H W i.val) (sliceEnd H W i.val) J h j avail.toNat reqPrev m0p m1p m2p m3p
        rowOut rowCnt avail64 total vavail vreqP veqP
      let innerLbl := { kind := .loop simdTailLoopBody, arity := 0, resultArity := 0,
                        vals := [], rest := simdTailLoopBody }
      let blkLbl := { kind := .block, arity := 0, resultArity := 0, vals := [], rest := [] }
      let parLbl := { kind := .loop simdOuterBody, arity := 0, resultArity := 0,
                      vals := [], rest := outerRest }
      ∃ mem' cost' evs req' m0' rowCnt',
        SafeSteps mMod layout i (31 * rem + 4)
          (mkExecState mem cost locs (innerLbl :: blkLbl :: parLbl :: outerLabels))
          (mkExecState mem' cost'
            (mkSimdLocals 0 (matrixReqPtr H) (matrixOutBase H J) scrPtr
              (sliceStart H W i.val) (sliceEnd H W i.val) J h J avail.toNat req' m0' m1p m2p m3p
              rowOut rowCnt' avail64 total vavail vreqP veqP)
            (parLbl :: outerLabels))
          evs ∧
        cost.simd = cost'.simd ∧
        rowCnt' ≤ J ∧
        rowCnt' = hostRowMatchCount avail catalog ∧
        MatrixInputLoaded mem' hosts catalog pages ∧
        RowBytesWritten mem' rowOut avail catalog J ∧
        SliceBytesWritten mem' (matrixOutBase H J) hosts catalog (sliceStart H W i.val) h := by
  intro rem
  induction rem with
  | zero =>
    intro j reqPrev m0p m1p m2p m3p rowCnt vreqP veqP mem cost hsum hrc hrcEq hload hrow hslice
    dsimp only
    have hjEq : j = J := by omega
    subst j
    have hbrTrue : ((if decide ((BitVec.ofNat 32 J).toNat ≥ (BitVec.ofNat 32 J).toNat)
        then 1#32 else 0#32) != 0#32) = true := by simp
    have hsteps : ∃ cost',
        SafeSteps (mkMatrixL3SimdMod pages).toExecModule layout i 4
          (mkExecState mem cost
            (mkSimdLocals 0 (matrixReqPtr H) (matrixOutBase H J)
              (matrixScratchBase H J + 4 * sliceStart H W i.val)
              (sliceStart H W i.val) (sliceEnd H W i.val) J h J avail.toNat reqPrev m0p m1p m2p m3p
              (matrixOutBase H J + h * J) rowCnt avail64 total vavail vreqP veqP)
            ({ kind := .loop simdTailLoopBody, arity := 0, resultArity := 0,
               vals := [], rest := simdTailLoopBody } ::
             { kind := .block, arity := 0, resultArity := 0, vals := [], rest := [] } ::
             { kind := .loop simdOuterBody, arity := 0, resultArity := 0,
               vals := [], rest := outerRest } :: outerLabels))
          (mkExecState mem cost'
            (mkSimdLocals 0 (matrixReqPtr H) (matrixOutBase H J)
              (matrixScratchBase H J + 4 * sliceStart H W i.val)
              (sliceStart H W i.val) (sliceEnd H W i.val) J h J avail.toNat reqPrev m0p m1p m2p m3p
              (matrixOutBase H J + h * J) rowCnt avail64 total vavail vreqP veqP)
            ({ kind := .loop simdOuterBody, arity := 0, resultArity := 0,
               vals := [], rest := outerRest } :: outerLabels))
          [.branch true, .br 1] ∧
        cost.simd = cost'.simd := by
      constructor
      constructor
      · dsimp only [simdTailLoopBody]
        repeat (first | apply ss_local_get rfl | apply ss_local_set rfl | apply ss_i32_const | apply ss_i64_const | apply ss_i32_add | apply ss_i32_sub | apply ss_i32_mul | apply ss_i32_shl | apply ss_i32_and | apply ss_i32_eq | apply ss_i32_ge_u | apply ss_i32_gt_u | apply ss_i64_extend_i32_u | apply ss_i64_shl | apply ss_i64_or | apply ss_i64_add | apply ss_i64x2_splat | apply ss_v128_and | apply ss_i32x4_eq | apply ss_i32x4_extract_lane rfl | apply ss_block_empty | apply ss_loop_empty)
        apply ss_br_if_true_exit1 hbrTrue
        exact SafeSteps.refl _ _ _ _
      · simp [WasmSimdCostVec.add]
    obtain ⟨cost', hst, hcs⟩ := hsteps
    have htake : catalog.take J = catalog := by rw [← hJ, List.take_length]
    exact ⟨mem, cost', _, reqPrev, m0p, rowCnt, hst, hcs, hrc, by rwa [htake] at hrcEq, hload, hrow, hslice⟩
  | succ rem' ih =>
    intro j reqPrev m0p m1p m2p m3p rowCnt vreqP veqP mem cost hsum hrc hrcEq hload hrow hslice
    obtain ⟨mem1, cost1, evs1, req1, m0_1, rc1, hs1, hsimd1, hrc1, hrc1Eq, hload1, hrow1, hslice1⟩ :=
      simd_tail_iter H J pages i layout hlay hosts catalog hH hJ h hhLo hhHi j (by omega)
        mem cost hload avail reqPrev m0p m1p m2p m3p rowCnt avail64 total vavail vreqP veqP hrc hrcEq hrow hslice _
    obtain ⟨mem2, cost2, evs2, req2, m0_2, rc2, hs2, hsimd2, hrc2, hrc2Eq, hload2, hrow2, hslice2⟩ :=
      ih (j + 1) req1 m0_1 m1p m2p m3p rc1 vreqP veqP mem1 cost1 (by omega) hrc1 hrc1Eq hload1 hrow1 hslice1
    have hcnt : 31 + (31 * rem' + 4) = 31 * (rem' + 1) + 4 := by omega
    refine ⟨mem2, cost2, evs1 ++ evs2, req2, m0_2, rc2, ?_, hsimd1.trans hsimd2,
            hrc2, hrc2Eq, hload2, hrow2, hslice2⟩
    rw [← hcnt]
    exact hs1.trans hs2

/-- Complete SIMD outer `h`-loop induction from `h` to `sliceEnd H W i.val`, tracking
    both exact matrix output AND live SIMD hot-path execution (`cost.simd` and `memLoad16`). -/
private theorem simd_outer_loop {W : Nat} (H J pages : Nat) (i : Fin W)
    (layout : L3RegionLayout W) (hlay : mkMatrixL3Layout H J W pages = some layout)
    (hosts catalog : List (BitVec 32)) (hH : hosts.length = H) (hJ : catalog.length = J)
    (funcRest : List InstrSimd) :
    ∀ (rem h jPrev avPrev reqPrev m0p m1p m2p m3p rowOutPrev rowCntPrev : Nat)
      (av64Prev total : BitVec 64) (vavP vreqP veqP : BitVec 128)
      (mem : WasmMem) (cost : WasmSimdCostVec),
      sliceStart H W i.val ≤ h →
      h + rem = sliceEnd H W i.val →
      total = BitVec.ofNat 64 (sliceMatchCount hosts catalog (sliceStart H W i.val) h) →
      MatrixInputLoaded mem hosts catalog pages →
      SliceBytesWritten mem (matrixOutBase H J) hosts catalog (sliceStart H W i.val) h →
      let mMod := (mkMatrixL3SimdMod pages).toExecModule
      let scrPtr := matrixScratchBase H J + 4 * sliceStart H W i.val
      let locs := mkSimdLocals 0 (matrixReqPtr H) (matrixOutBase H J) scrPtr
        (sliceStart H W i.val) (sliceEnd H W i.val) J h jPrev avPrev reqPrev m0p m1p m2p m3p
        rowOutPrev rowCntPrev av64Prev total vavP vreqP veqP
      let outerLbl := { kind := .loop simdOuterBody, arity := 0, resultArity := 0,
                        vals := [], rest := simdOuterBody }
      let blkLbl := { kind := .block, arity := 0, resultArity := 0, vals := [], rest := [] }
      let fnLbl := { kind := .func, arity := 1, resultArity := 1, vals := [], rest := funcRest }
      ∃ n mem' cost' evs locs' total',
        n ≤ rem * (31 * J + 66) + 4 ∧
        SafeSteps mMod layout i n
          (mkExecState mem cost locs [outerLbl, blkLbl, fnLbl])
          (mkExecState mem' cost' locs' [fnLbl])
          evs ∧
        cost.simd + rem * (1 + 7 * (J / 4)) = cost'.simd ∧
        (0 < rem → 4 ≤ J → WasmSimdObsEvent.memLoad16 (matrixReqPtr H) ∈ evs) ∧
        locs'[18]? = some (.i64 total') ∧
        total' = BitVec.ofNat 64 (sliceMatchCount hosts catalog (sliceStart H W i.val) (sliceEnd H W i.val)) ∧
        MatrixInputLoaded mem' hosts catalog pages ∧
        SliceBytesWritten mem' (matrixOutBase H J) hosts catalog (sliceStart H W i.val) (sliceEnd H W i.val) := by
  intro rem
  induction rem with
  | zero =>
    intro h jPrev avPrev reqPrev m0p m1p m2p m3p rowOutPrev rowCntPrev av64Prev total vavP vreqP veqP
      mem cost hlo hsum htot hload hslice
    dsimp only
    have hhEq : h = sliceEnd H W i.val := by omega
    subst h
    have hbrTrue : ((if decide ((BitVec.ofNat 32 (sliceEnd H W i.val)).toNat ≥
        (BitVec.ofNat 32 (sliceEnd H W i.val)).toNat) then 1#32 else 0#32) != 0#32) = true := by
      simp
    let locs := mkSimdLocals 0 (matrixReqPtr H) (matrixOutBase H J)
      (matrixScratchBase H J + 4 * sliceStart H W i.val)
      (sliceStart H W i.val) (sliceEnd H W i.val) J (sliceEnd H W i.val)
      jPrev avPrev reqPrev m0p m1p m2p m3p rowOutPrev rowCntPrev av64Prev total vavP vreqP veqP
    have hsteps : ∃ cost',
        SafeSteps (mkMatrixL3SimdMod pages).toExecModule layout i 4
          (mkExecState mem cost locs
            [{ kind := .loop simdOuterBody, arity := 0, resultArity := 0,
               vals := [], rest := simdOuterBody },
             { kind := .block, arity := 0, resultArity := 0, vals := [], rest := [] },
             { kind := .func, arity := 1, resultArity := 1, vals := [], rest := funcRest }])
          (mkExecState mem cost' locs
            [{ kind := .func, arity := 1, resultArity := 1, vals := [], rest := funcRest }])
          [.branch true, .br 1] ∧
        cost.simd + 0 * (1 + 7 * (J / 4)) = cost'.simd := by
      constructor
      constructor
      · dsimp only [simdOuterBody]
        repeat (first | apply ss_local_get rfl | apply ss_local_set rfl | apply ss_i32_const | apply ss_i64_const | apply ss_i32_add | apply ss_i32_sub | apply ss_i32_mul | apply ss_i32_shl | apply ss_i32_and | apply ss_i32_eq | apply ss_i32_ge_u | apply ss_i32_gt_u | apply ss_i64_extend_i32_u | apply ss_i64_shl | apply ss_i64_or | apply ss_i64_add | apply ss_i64x2_splat | apply ss_v128_and | apply ss_i32x4_eq | apply ss_i32x4_extract_lane rfl | apply ss_block_empty | apply ss_loop_empty)
        apply ss_br_if_true_exit1 hbrTrue
        exact SafeSteps.refl _ _ _ _
      · simp [WasmSimdCostVec.add]
    obtain ⟨cost', hst, hcs⟩ := hsteps
    exact ⟨4, mem, cost', _, locs, total, by omega, hst, hcs, fun h0 _ => by omega, rfl, htot, hload, hslice⟩
  | succ rem' ih =>
    intro h jPrev avPrev reqPrev m0p m1p m2p m3p rowOutPrev rowCntPrev av64Prev total vavP vreqP veqP
      mem cost hlo hsum htot hload hslice
    obtain ⟨hW, _, _, _, _, hfit, _, hmemLt32, halign, hscrFit, hinFit, _⟩ :=
      mkMatrixL3Layout_bounds hlay
    obtain ⟨_, _, _, _, hlayEq⟩ := mkMatrixL3Layout_some_iff.mp hlay
    have hhHi : h < sliceEnd H W i.val := by omega
    have hhLtH : h < H := Nat.lt_of_lt_of_le hhHi (sliceEnd_le_H H W i.val hW i.isLt)
    have hEndLeH : sliceEnd H W i.val ≤ H := sliceEnd_le_H H W i.val hW i.isLt
    have h4h : 4 * h < 2 ^ 32 := by omega
    have hgeFalse : decide ((BitVec.ofNat 32 h).toNat ≥
        (BitVec.ofNat 32 (sliceEnd H W i.val)).toNat) = false := by
      rw [bv32_toNat_ofNat_lt (by omega), bv32_toNat_ofNat_lt (by omega)]; simp; omega
    let availBv : BitVec 32 := hosts[h]'(by omega)
    let avail64Bv : BitVec 64 :=
      BitVec.shiftLeft (BitVec.zeroExtend 64 availBv) ((32#64).toNat % 64) |||
      BitVec.zeroExtend 64 availBv
    have hsplat : i64x2Splat avail64Bv = mkI32x4 availBv availBv availBv availBv :=
      i64x2Splat_dup32 availBv
    have havLoad : mem.loadBytesNat (4 * h) 4 = .ok availBv.toNat := by
      have := hload.hostsOk h (by omega); simpa using this
    have havAddrEq : (BitVec.ofNat 32 0 +
        BitVec.shiftLeft (BitVec.ofNat 32 h) ((2#32).toNat % 32)).toNat + 0 = 4 * h := by
      rw [bv32_shl2_ofNat_lt h4h, bv32_add_ofNat_lt (by omega),
          bv32_toNat_ofNat_lt (by omega), Nat.zero_add, Nat.add_zero]
    have havInI : layout.inputRegion.containsRange (4 * h) 4 := by
      rw [hlayEq]; dsimp [ByteRegion.containsRange, buildMatrixL3Layout, matrixInputBytes]; omega
    have hrowOutEq : BitVec.ofNat 32 (matrixOutBase H J) +
        BitVec.ofNat 32 h * BitVec.ofNat 32 J = BitVec.ofNat 32 (matrixOutBase H J + h * J) := by
      have hmul : h * J ≤ H * J := Nat.mul_le_mul_right J (Nat.le_of_lt hhLtH)
      rw [bv32_mul_ofNat_lt (by omega) (by omega) (by omega)]
      exact bv32_add_ofNat_lt (by omega)
    let scrPtr := matrixScratchBase H J + 4 * sliceStart H W i.val
    let outerLbl : LabelFrameSimd :=
      { kind := .loop simdOuterBody, arity := 0, resultArity := 0, vals := [], rest := simdOuterBody }
    let blkLbl : LabelFrameSimd := { kind := .block, arity := 0, resultArity := 0, vals := [], rest := [] }
    let fnLbl : LabelFrameSimd := { kind := .func, arity := 1, resultArity := 1, vals := [], rest := funcRest }
    let afterTailRest : List InstrSimd :=
      [ .local_get 3, .local_get 7, .local_get 4, .i32_sub
      , .i32_const 2#32, .i32_shl, .i32_add
      , .local_get 16, .i32_store { align := 2, offset := 0 }
      , .local_get 18, .local_get 16, .i64_extend_i32_u, .i64_add, .local_set 18
      , .local_get 7, .i32_const 1#32, .i32_add, .local_set 7
      , .br 0 ]
    let afterVecRest : List InstrSimd :=
      .block .empty [ .loop .empty simdTailLoopBody ] :: afterTailRest
    let vecLbl : LabelFrameSimd :=
      { kind := .loop simdVecLoopBody, arity := 0, resultArity := 0, vals := [], rest := simdVecLoopBody }
    let tailLbl : LabelFrameSimd :=
      { kind := .loop simdTailLoopBody, arity := 0, resultArity := 0, vals := [], rest := simdTailLoopBody }
    let parAfterVec : LabelFrameSimd :=
      { kind := .loop simdOuterBody, arity := 0, resultArity := 0, vals := [], rest := afterVecRest }
    let parAfterTail : LabelFrameSimd :=
      { kind := .loop simdOuterBody, arity := 0, resultArity := 0, vals := [], rest := afterTailRest }
    -- Prologue (34 steps): load avail, splat vavail (+1 simd), enter vec loop
    have hPrologue : ∃ cost0,
        SafeSteps (mkMatrixL3SimdMod pages).toExecModule layout i 34
          (mkExecState mem cost
            (mkSimdLocals 0 (matrixReqPtr H) (matrixOutBase H J) scrPtr
              (sliceStart H W i.val) (sliceEnd H W i.val) J h jPrev avPrev reqPrev m0p m1p m2p m3p
              rowOutPrev rowCntPrev av64Prev total vavP vreqP veqP)
            [outerLbl, blkLbl, fnLbl])
          (mkExecState mem cost0
            (mkSimdLocals 0 (matrixReqPtr H) (matrixOutBase H J) scrPtr
              (sliceStart H W i.val) (sliceEnd H W i.val) J h 0 availBv.toNat reqPrev m0p m1p m2p m3p
              (matrixOutBase H J + h * J) 0 avail64Bv total (mkI32x4 availBv availBv availBv availBv) vreqP veqP)
            [vecLbl, blkLbl, parAfterVec, blkLbl, fnLbl])
          [.branch false, .memLoad (4 * h) 4] ∧
        cost.simd + 1 = cost0.simd := by
      constructor
      constructor
      · have hbrFalse : ((if decide ((BitVec.ofNat 32 h).toNat ≥
            (BitVec.ofNat 32 (sliceEnd H W i.val)).toNat) then 1#32 else 0#32) != 0#32) = false := by
          rw [hgeFalse]; decide
        have havEq : BitVec.ofNat 32 availBv.toNat = availBv := by simp
        dsimp only [outerLbl, simdOuterBody]
        repeat (first | apply ss_local_get rfl | apply ss_local_set rfl | apply ss_i32_const | apply ss_i64_const | apply ss_i32_add | apply ss_i32_sub | apply ss_i32_mul | apply ss_i32_shl | apply ss_i32_and | apply ss_i32_eq | apply ss_i32_ge_u | apply ss_i32_gt_u | apply ss_i64_extend_i32_u | apply ss_i64_shl | apply ss_i64_or | apply ss_i64_add | apply ss_i64x2_splat | apply ss_v128_and | apply ss_i32x4_eq | apply ss_i32x4_extract_lane rfl | apply ss_block_empty | apply ss_loop_empty)
        apply ss_br_if_false hbrFalse
        repeat (first | apply ss_local_get rfl | apply ss_local_set rfl | apply ss_i32_const | apply ss_i64_const | apply ss_i32_add | apply ss_i32_sub | apply ss_i32_mul | apply ss_i32_shl | apply ss_i32_and | apply ss_i32_eq | apply ss_i32_ge_u | apply ss_i32_gt_u | apply ss_i64_extend_i32_u | apply ss_i64_shl | apply ss_i64_or | apply ss_i64_add | apply ss_i64x2_splat | apply ss_v128_and | apply ss_i32x4_eq | apply ss_i32x4_extract_lane rfl | apply ss_block_empty | apply ss_loop_empty)
        apply ss_i32_load havAddrEq havLoad (workerAccessSafe_memLoad_input havInI)
        repeat (first | apply ss_local_get rfl | apply ss_local_set rfl | apply ss_i32_const | apply ss_i64_const | apply ss_i32_add | apply ss_i32_sub | apply ss_i32_mul | apply ss_i32_shl | apply ss_i32_and | apply ss_i32_eq | apply ss_i32_ge_u | apply ss_i32_gt_u | apply ss_i64_extend_i32_u | apply ss_i64_shl | apply ss_i64_or | apply ss_i64_add | apply ss_i64x2_splat | apply ss_v128_and | apply ss_i32x4_eq | apply ss_i32x4_extract_lane rfl | apply ss_block_empty | apply ss_loop_empty)
        simp only [hrowOutEq, havEq]
        rw [show i64x2Splat (BitVec.shiftLeft (BitVec.zeroExtend 64 availBv) ((32#64).toNat % 64) |||
            BitVec.zeroExtend 64 availBv) = mkI32x4 availBv availBv availBv availBv from hsplat]
        rw [simdPrologue_locs_update]
        have hroLt : matrixOutBase H J + h * J < 2 ^ 32 := by
          have hmul : h * J ≤ H * J := Nat.mul_le_mul_right J (Nat.le_of_lt hhLtH)
          omega
        rw [bv32_toNat_ofNat_lt hroLt]
        exact SafeSteps.refl _ _ _ _
      · simp [WasmSimdCostVec.add]
    obtain ⟨cost0, sPrologue, hsimd0⟩ := hPrologue
    have hrow0 : RowBytesWritten mem (matrixOutBase H J + h * J) availBv catalog 0 :=
      fun _ hj0 _ => by omega
    obtain ⟨mem1, cost1, evsVec, m0_1, m1_1, m2_1, m3_1, rc1, vreq1, veq1,
            sVec, hsimdVec, hload16Vec, hrc1, hrc1Eq, hload1, hrow1, hslice1⟩ :=
      simd_vec_loop H J pages i layout hlay hosts catalog hH hJ h hlo hhHi availBv avail64Bv total
        afterVecRest [blkLbl, fnLbl]
        (J / 4) 0 reqPrev m0p m1p m2p m3p 0 vreqP veqP mem cost0
        (by omega) (by omega) (by omega) rfl hload hrow0 hslice
    have hEnterTail : ∃ cost1b,
        SafeSteps (mkMatrixL3SimdMod pages).toExecModule layout i 2
          (mkExecState mem1 cost1
            (mkSimdLocals 0 (matrixReqPtr H) (matrixOutBase H J) scrPtr
              (sliceStart H W i.val) (sliceEnd H W i.val) J h (0 + 4 * (J / 4)) availBv.toNat reqPrev
              m0_1 m1_1 m2_1 m3_1 (matrixOutBase H J + h * J) rc1 avail64Bv total
              (mkI32x4 availBv availBv availBv availBv) vreq1 veq1)
            [parAfterVec, blkLbl, fnLbl])
          (mkExecState mem1 cost1b
            (mkSimdLocals 0 (matrixReqPtr H) (matrixOutBase H J) scrPtr
              (sliceStart H W i.val) (sliceEnd H W i.val) J h (0 + 4 * (J / 4)) availBv.toNat reqPrev
              m0_1 m1_1 m2_1 m3_1 (matrixOutBase H J + h * J) rc1 avail64Bv total
              (mkI32x4 availBv availBv availBv availBv) vreq1 veq1)
            [tailLbl, blkLbl, parAfterTail, blkLbl, fnLbl])
          [] ∧
        cost1.simd = cost1b.simd := by
      constructor
      constructor
      · dsimp only [parAfterVec, afterVecRest]
        repeat (first | apply ss_local_get rfl | apply ss_local_set rfl | apply ss_i32_const | apply ss_i64_const | apply ss_i32_add | apply ss_i32_sub | apply ss_i32_mul | apply ss_i32_shl | apply ss_i32_and | apply ss_i32_eq | apply ss_i32_ge_u | apply ss_i32_gt_u | apply ss_i64_extend_i32_u | apply ss_i64_shl | apply ss_i64_or | apply ss_i64_add | apply ss_i64x2_splat | apply ss_v128_and | apply ss_i32x4_eq | apply ss_i32x4_extract_lane rfl | apply ss_block_empty | apply ss_loop_empty)
        exact SafeSteps.refl _ _ _ _
      · simp [WasmSimdCostVec.add]
    obtain ⟨cost1b, sEnterTail, hsimd1b⟩ := hEnterTail
    obtain ⟨mem2, cost2, evsTail, req2, m0_2, rc2, sTail, hsimdTail, hrc2Le, hrc2Eq, hload2, hrow2, hslice2⟩ :=
      simd_tail_loop H J pages i layout hlay hosts catalog hH hJ h hlo hhHi
        availBv avail64Bv total (mkI32x4 availBv availBv availBv availBv) afterTailRest [blkLbl, fnLbl]
        (J % 4) (0 + 4 * (J / 4)) reqPrev m0_1 m1_1 m2_1 m3_1 rc1 vreq1 veq1 mem1 cost1b
        (by omega) hrc1 hrc1Eq hload1 hrow1 hslice1
    have hscrAddr : scrPtr + 4 * (h - sliceStart H W i.val) = matrixScratchBase H J + 4 * h := by
      dsimp only [scrPtr]; omega
    have hscrAddrEq : (BitVec.ofNat 32 scrPtr +
        BitVec.shiftLeft (BitVec.ofNat 32 h - BitVec.ofNat 32 (sliceStart H W i.val))
          ((2#32).toNat % 32)).toNat + 0 = matrixScratchBase H J + 4 * h := by
      rw [bv32_sub_ofNat_lt hlo (by omega), bv32_shl2_ofNat_lt (by omega),
          bv32_add_ofNat_lt (by omega), bv32_toNat_ofNat_lt (by omega), Nat.add_zero]
      exact hscrAddr
    have hscrBound : matrixScratchBase H J + 4 * h + 4 ≤ mem2.bytes.size := by
      rw [hload2.sizeEq]; omega
    obtain ⟨mem3, hscrStore, hpg3, hsz3, hscrOut⟩ :=
      storeBytes_outside_spec mem2 (matrixScratchBase H J + 4 * h) 4
        (BitVec.ofNat 32 rc2).toNat hscrBound
    have hscrInS : (layout.scratchRegion i).containsRange (matrixScratchBase H J + 4 * h) 4 := by
      rw [hlayEq]; dsimp [ByteRegion.containsRange, buildMatrixL3Layout]
      have h3 : 4 * sliceStart H W i.val + 4 * sliceHosts H W i.val = 4 * sliceEnd H W i.val := by
        unfold sliceEnd; rw [Nat.mul_add]
      omega
    let total' := total + BitVec.zeroExtend 64 (BitVec.ofNat 32 rc2)
    have hhAdd : BitVec.ofNat 32 h + 1#32 = BitVec.ofNat 32 (h + 1) := bv32_add_ofNat_lt (by omega)
    have hEpilogue : ∃ cost3,
        SafeSteps (mkMatrixL3SimdMod pages).toExecModule layout i 19
          (mkExecState mem2 cost2
            (mkSimdLocals 0 (matrixReqPtr H) (matrixOutBase H J) scrPtr
              (sliceStart H W i.val) (sliceEnd H W i.val) J h J availBv.toNat req2
              m0_2 m1_1 m2_1 m3_1 (matrixOutBase H J + h * J) rc2 avail64Bv total
              (mkI32x4 availBv availBv availBv availBv) vreq1 veq1)
            [parAfterTail, blkLbl, fnLbl])
          (mkExecState mem3 cost3
            (mkSimdLocals 0 (matrixReqPtr H) (matrixOutBase H J) scrPtr
              (sliceStart H W i.val) (sliceEnd H W i.val) J (h + 1) J availBv.toNat req2
              m0_2 m1_1 m2_1 m3_1 (matrixOutBase H J + h * J) rc2 avail64Bv total'
              (mkI32x4 availBv availBv availBv availBv) vreq1 veq1)
            [outerLbl, blkLbl, fnLbl])
          [.memStore (matrixScratchBase H J + 4 * h) 4, .br 0] ∧
        cost2.simd = cost3.simd := by
      constructor
      constructor
      · dsimp only [parAfterTail, afterTailRest]
        repeat (first | apply ss_local_get rfl | apply ss_local_set rfl | apply ss_i32_const | apply ss_i64_const | apply ss_i32_add | apply ss_i32_sub | apply ss_i32_mul | apply ss_i32_shl | apply ss_i32_and | apply ss_i32_eq | apply ss_i32_ge_u | apply ss_i32_gt_u | apply ss_i64_extend_i32_u | apply ss_i64_shl | apply ss_i64_or | apply ss_i64_add | apply ss_i64x2_splat | apply ss_v128_and | apply ss_i32x4_eq | apply ss_i32x4_extract_lane rfl | apply ss_block_empty | apply ss_loop_empty)
        apply ss_i32_store hscrAddrEq hscrStore (workerAccessSafe_memStore_scratch hscrInS)
        repeat (first | apply ss_local_get rfl | apply ss_local_set rfl | apply ss_i32_const | apply ss_i64_const | apply ss_i32_add | apply ss_i32_sub | apply ss_i32_mul | apply ss_i32_shl | apply ss_i32_and | apply ss_i32_eq | apply ss_i32_ge_u | apply ss_i32_gt_u | apply ss_i64_extend_i32_u | apply ss_i64_shl | apply ss_i64_or | apply ss_i64_add | apply ss_i64x2_splat | apply ss_v128_and | apply ss_i32x4_eq | apply ss_i32x4_extract_lane rfl | apply ss_block_empty | apply ss_loop_empty)
        apply ss_br_0_loop
        simp only [hhAdd, total']
        exact SafeSteps.refl _ _ _ _
      · simp [WasmSimdCostVec.add]
    obtain ⟨cost3, sEpilogue, hsimd3⟩ := hEpilogue
    have hload3 : MatrixInputLoaded mem3 hosts catalog pages :=
      { pagesEq := hpg3.trans hload2.pagesEq
        sizeEq  := hsz3.trans hload2.sizeEq
        hostsOk := memHasU32s_preserve hsz3.symm
          (fun addr ha => hscrOut addr (Or.inl (by unfold matrixOutBase matrixInputBytes at halign; omega)))
          hload2.hostsOk
        catalogOk := memHasU32s_preserve hsz3.symm
          (fun addr ha => hscrOut addr (Or.inl (by unfold matrixReqPtr matrixOutBase matrixInputBytes at *; omega)))
          hload2.catalogOk }
    have hslice3 : SliceBytesWritten mem3 (matrixOutBase H J) hosts catalog (sliceStart H W i.val) (h + 1) := by
      intro h' hlo' hhi' hh' j' hj'
      have houtLtScr : matrixOutBase H J + h' * catalog.length + j' < matrixScratchBase H J + 4 * h := by
        rw [hJ]
        have hmul : (h' + 1) * J ≤ H * J := Nat.mul_le_mul_right J (by omega)
        rw [Nat.add_mul, Nat.one_mul] at hmul; omega
      rw [hscrOut _ (Or.inl houtLtScr)]
      by_cases heq : h' = h
      · subst heq; simpa [hJ] using hrow2 j' (by omega) hj'
      · exact hslice2 h' hlo' (by omega) hh' j' hj'
    have htot' : total' =
        BitVec.ofNat 64 (sliceMatchCount hosts catalog (sliceStart H W i.val) (h + 1)) := by
      dsimp only [total']
      rw [htot, bv64_zeroExtend_ofNat_lt32 (by omega), bv64_ofNat_add, hrc2Eq,
          ← sliceMatchCount_succ hosts catalog (sliceStart H W i.val) h hlo (by omega)]
    obtain ⟨nRest, memF, costF, evsRest, locsF, totalF, hnRest, sRest, hsimdRest, _, hloc18, htotF, hloadF, hsliceF⟩ :=
      ih (h + 1) J availBv.toNat req2 m0_2 m1_1 m2_1 m3_1 (matrixOutBase H J + h * J) rc2
        avail64Bv total' (mkI32x4 availBv availBv availBv availBv) vreq1 veq1 mem3 cost3
        (by omega) (by omega) htot' hload3 hslice3
    refine ⟨((34 + (74 * (J / 4) + 6)) + (2 + (31 * (J % 4) + 4))) + (19 + nRest),
            memF, costF, _, locsF, totalF, ?_,
            ((sPrologue.trans sVec).trans (sEnterTail.trans sTail)).trans (sEpilogue.trans sRest),
            ?_, ?_, hloc18, htotF, hloadF, hsliceF⟩
    · have hmul : (rem' + 1) * (31 * J + 66) = rem' * (31 * J + 66) + (31 * J + 66) := by
        rw [Nat.add_mul, Nat.one_mul]
      omega
    · have hmul : (rem' + 1) * (1 + 7 * (J / 4)) = rem' * (1 + 7 * (J / 4)) + (1 + 7 * (J / 4)) := by
        rw [Nat.add_mul, Nat.one_mul]
      omega
    · intro _ hJ4
      have hqPos : 0 < J / 4 := by omega
      have hmem := hload16Vec hqPos
      simp only [Nat.mul_zero, Nat.add_zero] at hmem
      simp [hmem]

/-- Top-level single-worker execution theorem for `mkMatrixL3SimdMod`. -/
theorem matrixL3Simd_worker_spec {W : Nat} (H J pages : Nat) (i : Fin W)
    (layout : L3RegionLayout W) (hlay : mkMatrixL3Layout H J W pages = some layout)
    (hosts catalog : List (BitVec 32)) (hH : hosts.length = H) (hJ : catalog.length = J)
    (mem0 : WasmMem) (hload : MatrixInputLoaded mem0 hosts catalog pages) :
    ∃ totalVal memF costF obsF,
      execL3WorkerObs (mkMatrixL3SimdMod pages) "run_slice" (matrixWorkerArgs H J W i) mem0
        (matrixWorkerFuel H J) = .ok [.i64 totalVal] memF costF obsF ∧
      totalVal = BitVec.ofNat 64 (sliceMatchCount hosts catalog (sliceStart H W i.val) (sliceEnd H W i.val)) ∧
      WorkerAccessSafe layout i obsF ∧
      costF.simd = (sliceEnd H W i.val - sliceStart H W i.val) * (1 + 7 * (J / 4)) ∧
      (sliceStart H W i.val < sliceEnd H W i.val → 4 ≤ J →
        WasmSimdObsEvent.memLoad16 (matrixReqPtr H) ∈ obsF) ∧
      readRegionBytes memF (layout.outputRegion i) =
        ((List.range (sliceEnd H W i.val - sliceStart H W i.val)).map
          (fun k => sliceStart H W i.val + k)).flatMap
          (fun h => match hosts[h]? with | some av => featureMaskRowRef av catalog | none => []) := by
  obtain ⟨hW, _, _, _, _, _, _, _, _, _, _, _⟩ := mkMatrixL3Layout_bounds hlay
  have hEndLeH : sliceEnd H W i.val ≤ H := sliceEnd_le_H H W i.val hW i.isLt
  have hStartLeEnd : sliceStart H W i.val ≤ sliceEnd H W i.val := sliceStart_le_sliceEnd H W i.val
  have hslice0 : SliceBytesWritten mem0 (matrixOutBase H J) hosts catalog
      (sliceStart H W i.val) (sliceStart H W i.val) := fun _ hlo hhi _ _ _ => by omega
  have hInit : ∃ cost0,
      SafeSteps (mkMatrixL3SimdMod pages).toExecModule layout i 6
        (mkExecState mem0 WasmSimdCostVec.zero
          (mkSimdLocals 0 (matrixReqPtr H) (matrixOutBase H J)
            (matrixScratchBase H J + 4 * sliceStart H W i.val)
            (sliceStart H W i.val) (sliceEnd H W i.val) J 0 0 0 0 0 0 0 0 0 0 0#64 0#64 0#128 0#128 0#128)
          [{ kind := .func, arity := 1, resultArity := 1, vals := [], rest := matrixSimdBody.body }])
        (mkExecState mem0 cost0
          (mkSimdLocals 0 (matrixReqPtr H) (matrixOutBase H J)
            (matrixScratchBase H J + 4 * sliceStart H W i.val)
            (sliceStart H W i.val) (sliceEnd H W i.val) J (sliceStart H W i.val) 0 0 0 0 0 0 0 0 0
            0#64 0#64 0#128 0#128 0#128)
          [{ kind := .loop simdOuterBody, arity := 0, resultArity := 0, vals := [], rest := simdOuterBody },
           { kind := .block, arity := 0, resultArity := 0, vals := [], rest := [] },
           { kind := .func, arity := 1, resultArity := 1, vals := [], rest := [.local_get 18] }])
        [] ∧
      cost0.simd = 0 := by
    constructor
    constructor
    · dsimp only [matrixSimdBody]
      repeat (first | apply ss_local_get rfl | apply ss_local_set rfl | apply ss_i32_const | apply ss_i64_const | apply ss_i32_add | apply ss_i32_sub | apply ss_i32_mul | apply ss_i32_shl | apply ss_i32_and | apply ss_i32_eq | apply ss_i32_ge_u | apply ss_i32_gt_u | apply ss_i64_extend_i32_u | apply ss_i64_shl | apply ss_i64_or | apply ss_i64_add | apply ss_i64x2_splat | apply ss_v128_and | apply ss_i32x4_eq | apply ss_i32x4_extract_lane rfl | apply ss_block_empty | apply ss_loop_empty)
      exact SafeSteps.refl _ _ _ _
    · simp [WasmSimdCostVec.add, WasmSimdCostVec.zero]
  obtain ⟨cost0, sInit, hsimd0⟩ := hInit
  obtain ⟨nLoop, memF, costF, evsLoop, locsF, totalF, hnLoop, sLoop, hsimdLoop, hhotLoop, hloc18, htotF, _, hsliceF⟩ :=
    simd_outer_loop H J pages i layout hlay hosts catalog hH hJ [.local_get 18]
      (sliceEnd H W i.val - sliceStart H W i.val) (sliceStart H W i.val)
      0 0 0 0 0 0 0 0 0 0#64 0#64 0#128 0#128 0#128 mem0 cost0 (Nat.le_refl _) (by omega)
      (by simp [sliceMatchCount_self]) hload hslice0
  have sGet : SafeSteps (mkMatrixL3SimdMod pages).toExecModule layout i 1
      (mkExecState memF costF locsF [{ kind := .func, arity := 1, resultArity := 1, vals := [], rest := [.local_get 18] }])
      (mkExecState memF (costF.add { alu := 1 }) locsF
        [{ kind := .func, arity := 1, resultArity := 1, vals := [.i64 totalF], rest := [] }])
      [] := by
    apply SafeSteps.stepPure
      (by unfold stepSimdObs mkExecState; dsimp only; rw [hloc18]; rfl)
    exact SafeSteps.refl _ _ _ _
  have sAll := (sInit.trans sLoop).trans sGet
  have hHalt : stepSimdObs (mkMatrixL3SimdMod pages).toExecModule
      (mkExecState memF (costF.add { alu := 1 }) locsF
        [{ kind := .func, arity := 1, resultArity := 1, vals := [.i64 totalF], rest := [] }]) =
      .halt [.i64 totalF] memF (costF.add { alu := 1 }) [.ret, .halt (costF.add { alu := 1 })] := rfl
  have hfuel : (6 + nLoop + 1) + 1 ≤ matrixWorkerFuel H J := by
    unfold matrixWorkerFuel
    have hremLe : sliceEnd H W i.val - sliceStart H W i.val ≤ H := by omega
    have hmul : (sliceEnd H W i.val - sliceStart H W i.val) * (31 * J + 66) ≤ H * (31 * J + 66) :=
      Nat.mul_le_mul_right _ hremLe
    have hmul2 : H * (31 * J + 66) ≤ 72 * (H + 1) * (J + 1) := by
      have : H * (31 * J + 66) ≤ (H + 1) * (72 * (J + 1)) :=
        Nat.mul_le_mul (by omega) (by omega)
      have hcomm : (H + 1) * (72 * (J + 1)) = 72 * (H + 1) * (J + 1) := by
        rw [Nat.mul_left_comm, Nat.mul_assoc]
      omega
    omega
  have hrun := runSimdObsAux_of_stepsTo_halt sAll.steps hHalt hfuel (revObs := [])
  have hexec : execL3WorkerObs (mkMatrixL3SimdMod pages) "run_slice" (matrixWorkerArgs H J W i) mem0
      (matrixWorkerFuel H J) =
      runSimdObsAux (mkMatrixL3SimdMod pages).toExecModule (matrixWorkerFuel H J)
        (mkExecState mem0 WasmSimdCostVec.zero
          (mkSimdLocals 0 (matrixReqPtr H) (matrixOutBase H J)
            (matrixScratchBase H J + 4 * sliceStart H W i.val)
            (sliceStart H W i.val) (sliceEnd H W i.val) J 0 0 0 0 0 0 0 0 0 0 0#64 0#64 0#128 0#128 0#128)
          [{ kind := .func, arity := 1, resultArity := 1, vals := [], rest := matrixSimdBody.body }]) [] := rfl
  have hok := hexec.trans hrun
  refine ⟨totalF, memF, costF.add { alu := 1 }, _, hok, htotF, ?_, ?_, ?_,
          readRegionBytes_eq_of_sliceBytesWritten H J pages i layout hlay hosts catalog hH hJ memF hsliceF⟩
  · intro ev hev
    rw [List.reverse_nil, List.nil_append] at hev
    rcases List.mem_append.mp hev with h1 | h2
    · exact sAll.safe ev h1
    · exact workerAccessSafe_ret_halt layout i _ ev h2
  · simp only [WasmSimdCostVec.add] at hsimdLoop ⊢
    omega
  · intro hlt hJ4
    have hmem := hhotLoop (by omega) hJ4
    simp [hmem]

/-! ## 7. Master Universal Theorems (Access Safety, Ref Equivalence, Private Split/Join, Hot-Path) -/

/-- **Universal Scalar Access Safety (`matrixL3Scalar_access_safe`)**:
    For ALL valid `(H, J, W, pages)`, arbitrary inputs, and EVERY worker `i : Fin W`
    (including uneven splits and empty surplus workers), EVERY reachable memory access of
    `mkMatrixL3ScalarMod pages` satisfies `WorkerAccessSafe layout i`! -/
theorem matrixL3Scalar_access_safe {W : Nat} (H J pages : Nat)
    (layout : L3RegionLayout W) (hlay : mkMatrixL3Layout H J W pages = some layout)
    (hosts catalog : List (BitVec 32)) (hH : hosts.length = H) (hJ : catalog.length = J)
    (mem0 : WasmMem) (hload : MatrixInputLoaded mem0 hosts catalog pages) (i : Fin W) :
    WorkerAccessSafe layout i
      (outcomeObs (execL3WorkerObs (mkMatrixL3ScalarMod pages) "run_slice"
        (matrixWorkerArgs H J W i) mem0 (matrixWorkerFuel H J))) := by
  obtain ⟨_, _, _, _, hexec, _, hsafe, _⟩ :=
    matrixL3Scalar_worker_spec H J pages i layout hlay hosts catalog hH hJ mem0 hload
  rw [hexec]; exact hsafe

/-- **Universal SIMD Access Safety (`matrixL3Simd_access_safe`)**:
    For ALL valid `(H, J, W, pages)`, arbitrary inputs, and EVERY worker `i : Fin W`
    (including 16-byte unaligned SIMD tails for odd `J % 4 ≠ 0` and empty surplus workers),
    EVERY reachable memory access of `mkMatrixL3SimdMod pages` satisfies `WorkerAccessSafe layout i`! -/
theorem matrixL3Simd_access_safe {W : Nat} (H J pages : Nat)
    (layout : L3RegionLayout W) (hlay : mkMatrixL3Layout H J W pages = some layout)
    (hosts catalog : List (BitVec 32)) (hH : hosts.length = H) (hJ : catalog.length = J)
    (mem0 : WasmMem) (hload : MatrixInputLoaded mem0 hosts catalog pages) (i : Fin W) :
    WorkerAccessSafe layout i
      (outcomeObs (execL3WorkerObs (mkMatrixL3SimdMod pages) "run_slice"
        (matrixWorkerArgs H J W i) mem0 (matrixWorkerFuel H J))) := by
  obtain ⟨_, _, _, _, hexec, _, hsafe, _, _, _⟩ :=
    matrixL3Simd_worker_spec H J pages i layout hlay hosts catalog hH hJ mem0 hload
  rw [hexec]; exact hsafe

/-- Helper: `stepSimdObs` and `runSimdObsAux` do not inspect `m.exports`. -/
private theorem stepSimdObs_exports_indep (m1 m2 : WasmSimdModule)
    (ht : m1.types = m2.types) (hf : m1.funcs = m2.funcs) (hc : m1.codes = m2.codes)
    (st : ExecStateSimd) :
    stepSimdObs m1 st = stepSimdObs m2 st := by
  unfold stepSimdObs
  cases st.frames with
  | nil => rfl
  | cons cf callers =>
    dsimp only
    cases cf.labels with
    | nil => rfl
    | cons lf restLabels =>
      dsimp only
      cases lf.rest with
      | nil => rfl
      | cons ins _ =>
        dsimp only
        cases ins with
        | call fidx =>
          simp only [funcTypeOfSimd?, ht, hf, hc]
        | _ => rfl

private theorem runSimdObsAux_exports_indep (m1 m2 : WasmSimdModule)
    (ht : m1.types = m2.types) (hf : m1.funcs = m2.funcs) (hc : m1.codes = m2.codes)
    (fuel : Nat) (st : ExecStateSimd) (revObs : List WasmSimdObsEvent) :
    runSimdObsAux m1 fuel st revObs = runSimdObsAux m2 fuel st revObs := by
  induction fuel generalizing st revObs with
  | zero => rfl
  | succ fuel' ih =>
    unfold runSimdObsAux
    rw [stepSimdObs_exports_indep m1 m2 ht hf hc st]
    cases stepSimdObs m2 st with
    | cont st' evs => exact ih st' (evs.reverse ++ revObs)
    | halt _ _ _ _ => rfl
    | trap _ _ _ _ => rfl

/-- Exact behavioral equivalence between Level 3 scalar worker and private-ABI `WasmModule` scalar worker. -/
theorem matrixL3Scalar_eq_private_scalar (pages : Nat) (args : List Val) (mem0 : WasmMem) (fuel : Nat) :
    execL3WorkerObs (mkMatrixL3ScalarMod pages) "run_slice" args mem0 fuel =
      liftExecOutcomeObs (execModuleObs (mkMatrixPrivateScalarMod pages) "run_slice" args mem0 fuel) := by
  rw [← execSimdModuleObs_embedScalar (mkMatrixPrivateScalarMod pages) "run_slice" args mem0 fuel]
  unfold execL3WorkerObs execSimdModuleObs
  have hf1 : findExportedFuncSimd (mkMatrixL3ScalarMod pages).toExecModule "run_slice" = some 0 := rfl
  have hf2 : findExportedFuncSimd (embedScalar (mkMatrixPrivateScalarMod pages)) "run_slice" = some 0 := rfl
  rw [hf1, hf2]
  dsimp only
  have ht : (mkMatrixL3ScalarMod pages).toExecModule.types =
      (embedScalar (mkMatrixPrivateScalarMod pages)).types := rfl
  have hf : (mkMatrixL3ScalarMod pages).toExecModule.funcs =
      (embedScalar (mkMatrixPrivateScalarMod pages)).funcs := rfl
  have hc : (mkMatrixL3ScalarMod pages).toExecModule.codes =
      (embedScalar (mkMatrixPrivateScalarMod pages)).codes := rfl
  have hinit : initExecStateSimd (mkMatrixL3ScalarMod pages).toExecModule 0 args mem0 =
      initExecStateSimd (embedScalar (mkMatrixPrivateScalarMod pages)) 0 args mem0 := by
    unfold initExecStateSimd funcTypeOfSimd?
    rw [ht, hf, hc]
  rw [hinit]
  cases initExecStateSimd (embedScalar (mkMatrixPrivateScalarMod pages)) 0 args mem0 with
  | none => rfl
  | some st0 => exact runSimdObsAux_exports_indep _ _ ht hf hc fuel st0 []

/-- Exact behavioral equivalence between Level 3 SIMD worker and private-ABI `WasmSimdModule` SIMD worker. -/
theorem matrixL3Simd_eq_private_simd (pages : Nat) (args : List Val) (mem0 : WasmMem) (fuel : Nat) :
    execL3WorkerObs (mkMatrixL3SimdMod pages) "run_slice" args mem0 fuel =
      execSimdModuleObs (mkMatrixPrivateSimdMod pages) "run_slice" args mem0 fuel := by
  unfold execL3WorkerObs execSimdModuleObs
  have hf1 : findExportedFuncSimd (mkMatrixL3SimdMod pages).toExecModule "run_slice" = some 0 := rfl
  have hf2 : findExportedFuncSimd (mkMatrixPrivateSimdMod pages) "run_slice" = some 0 := rfl
  rw [hf1, hf2]
  dsimp only
  have ht : (mkMatrixL3SimdMod pages).toExecModule.types = (mkMatrixPrivateSimdMod pages).types := rfl
  have hf : (mkMatrixL3SimdMod pages).toExecModule.funcs = (mkMatrixPrivateSimdMod pages).funcs := rfl
  have hc : (mkMatrixL3SimdMod pages).toExecModule.codes = (mkMatrixPrivateSimdMod pages).codes := rfl
  have hinit : initExecStateSimd (mkMatrixL3SimdMod pages).toExecModule 0 args mem0 =
      initExecStateSimd (mkMatrixPrivateSimdMod pages) 0 args mem0 := by
    unfold initExecStateSimd funcTypeOfSimd?
    rw [ht, hf, hc]
  rw [hinit]
  cases initExecStateSimd (mkMatrixPrivateSimdMod pages) 0 args mem0 with
  | none => rfl
  | some st0 => exact runSimdObsAux_exports_indep _ _ ht hf hc fuel st0 []

/-- Private-ABI scalar split/join reference output (each worker runs `mkMatrixPrivateScalarMod pages`
    on its own private copy of `mem0`). -/
def gatherPrivateScalarSplitJoin {W : Nat} (H J pages : Nat) (layout : L3RegionLayout W)
    (mem0 : WasmMem) : List UInt8 :=
  (List.finRange W).flatMap (fun i =>
    let privMem := match execModuleObs (mkMatrixPrivateScalarMod pages) "run_slice"
        (matrixWorkerArgs H J W i) mem0 (matrixWorkerFuel H J) with
      | .ok _ m _ _      => m
      | .trap _ m _ _    => m
      | .outOfFuel m _ _ => m
    readRegionBytes privMem (layout.outputRegion i))

/-- Private-ABI SIMD split/join reference output (each worker runs `mkMatrixPrivateSimdMod pages`
    on its own private copy of `mem0`). -/
def gatherPrivateSimdSplitJoin {W : Nat} (H J pages : Nat) (layout : L3RegionLayout W)
    (mem0 : WasmMem) : List UInt8 :=
  (List.finRange W).flatMap (fun i =>
    let privMem := outcomeMem (execSimdModuleObs (mkMatrixPrivateSimdMod pages) "run_slice"
      (matrixWorkerArgs H J W i) mem0 (matrixWorkerFuel H J))
    readRegionBytes privMem (layout.outputRegion i))

/-- **Master Scalar Reference Equivalence Theorem (`matrixL3Scalar_matches_ref`)**:
    For ALL valid `(H, J, W, pages)`, arbitrary `hosts`/`catalog`, and ANY complete
    interleaved multi-worker schedules `sched1, sched2`:
    1. `l3_input_immutability`: frozen input `I` is untouched bit-for-bit;
    2. `l3_interleaved_schedule_independence`: final shared memory and all worker control
       states are identical across arbitrary fine-grained interleavings;
    3. `l3_join_equiv_private_copy`: Level 3 gather equals private-copy gather AND private
       `WasmModule` split/join (`gatherPrivateScalarSplitJoin`);
    4. Exact byte-for-byte equality with `matrixRef hosts catalog`! -/
theorem matrixL3Scalar_matches_ref {W : Nat} (H J pages : Nat)
    (layout : L3RegionLayout W) (hlay : mkMatrixL3Layout H J W pages = some layout)
    (hosts catalog : List (BitVec 32)) (hH : hosts.length = H) (hJ : catalog.length = J)
    (mem0 : WasmMem) (hload : MatrixInputLoaded mem0 hosts catalog pages)
    (sched1 sched2 : List (Fin W))
    (hdone1 : ∀ i : Fin W, schedSteps sched1 i = matrixWorkerFuel H J)
    (hdone2 : ∀ i : Fin W, schedSteps sched2 i = matrixWorkerFuel H J) :
    let jobs := scalarWorkerJob H J W pages
    let st1 := runConcurrent jobs (L3ConcurrentState.init jobs mem0) sched1
    let st2 := runConcurrent jobs (L3ConcurrentState.init jobs mem0) sched2
    MemAgreeOn (fun addr => layout.inputRegion.contains addr) st1.sharedMem mem0 ∧
    (st1.sharedMem = st2.sharedMem ∧ ∀ i : Fin W, st1.ctrls i = st2.ctrls i) ∧
    gatherOutputs st1.sharedMem layout = gatherPrivateCopyOutputs layout jobs mem0 ∧
    gatherOutputs st1.sharedMem layout = gatherPrivateScalarSplitJoin H J pages layout mem0 ∧
    gatherOutputs st1.sharedMem layout = matrixRef hosts catalog := by
  obtain ⟨hW, _, _, _, _, _, _, _, _, _, _, _⟩ := mkMatrixL3Layout_bounds hlay
  have hv : L3LayoutValid layout := mkMatrixL3Layout_valid H J W pages layout hlay
  let jobs := scalarWorkerJob H J W pages
  have hsafe : ∀ i : Fin W, WorkerAccessSafe layout i
      (outcomeObs (execL3WorkerObs (jobs i).mod (jobs i).entry (jobs i).args mem0 (jobs i).fuel)) :=
    fun i => matrixL3Scalar_access_safe H J pages layout hlay hosts catalog hH hJ mem0 hload i
  have hpart : ValidHostPartition W hosts.length
      (fun i => sliceStart H W i.val) (fun i => sliceEnd H W i.val) := by
    rw [hH]; exact balancedPartition_valid W H hW
  have hslice : ∀ i : Fin W,
      readRegionBytes
        (outcomeMem (execL3WorkerObs (jobs i).mod (jobs i).entry (jobs i).args mem0 (jobs i).fuel))
        (layout.outputRegion i) =
      ((List.range (sliceEnd H W i.val - sliceStart H W i.val)).map
        (fun k => sliceStart H W i.val + k)).flatMap
        (fun h => match hosts[h]? with | some av => featureMaskRowRef av catalog | none => []) := by
    intro i
    obtain ⟨_, memF, _, _, hexec, _, _, hread⟩ :=
      matrixL3Scalar_worker_spec H J pages i layout hlay hosts catalog hH hJ mem0 hload
    change readRegionBytes (outcomeMem (execL3WorkerObs (mkMatrixL3ScalarMod pages) "run_slice"
      (matrixWorkerArgs H J W i) mem0 (matrixWorkerFuel H J))) (layout.outputRegion i) = _
    rw [hexec]; exact hread
  have himm := l3_input_immutability layout hv jobs mem0 hsafe sched1
    (fun i => by dsimp only [jobs, scalarWorkerJob]; rw [hdone1 i]; exact Nat.le_refl _)
  have hind := l3_interleaved_schedule_independence layout hv jobs mem0 hsafe sched1 sched2
    (fun i => by dsimp only [jobs, scalarWorkerJob]; rw [hdone1 i]; exact Nat.le_refl _)
    (fun i => by rw [hdone1 i, hdone2 i])
  have hprivCopy := l3_join_equiv_private_copy layout hv jobs mem0 hsafe sched1
    (fun i => by dsimp only [jobs, scalarWorkerJob]; exact hdone1 i)
  have href := l3_join_matches_matrix_ref layout hv jobs mem0 hosts catalog
    (fun i => sliceStart H W i.val) (fun i => sliceEnd H W i.val) hpart hsafe hslice sched1
    (fun i => by dsimp only [jobs, scalarWorkerJob]; exact hdone1 i)
  have hprivEq : gatherPrivateCopyOutputs layout jobs mem0 =
      gatherPrivateScalarSplitJoin H J pages layout mem0 := by
    unfold gatherPrivateCopyOutputs gatherPrivateScalarSplitJoin
    refine congrArg (fun f => (List.finRange W).flatMap f) (funext fun i => ?_)
    dsimp only [jobs, scalarWorkerJob]
    rw [matrixL3Scalar_eq_private_scalar]
    cases execModuleObs (mkMatrixPrivateScalarMod pages) "run_slice"
      (matrixWorkerArgs H J W i) mem0 (matrixWorkerFuel H J) <;> rfl
  exact ⟨himm, hind, hprivCopy, hprivCopy.trans hprivEq, href⟩

/-- **Master SIMD Reference Equivalence Theorem (`matrixL3Simd_matches_ref`)**:
    For ALL valid `(H, J, W, pages)`, arbitrary `hosts`/`catalog` (including odd `J % 4 ≠ 0`
    and empty surplus workers), and ANY complete interleaved multi-worker schedules `sched1, sched2`:
    1. `l3_input_immutability`;
    2. `l3_interleaved_schedule_independence`;
    3. `l3_join_equiv_private_copy` AND private `WasmSimdModule` split/join equivalence
       (`gatherPrivateSimdSplitJoin`);
    4. Exact byte-for-byte equality with `matrixRef hosts catalog`! -/
theorem matrixL3Simd_matches_ref {W : Nat} (H J pages : Nat)
    (layout : L3RegionLayout W) (hlay : mkMatrixL3Layout H J W pages = some layout)
    (hosts catalog : List (BitVec 32)) (hH : hosts.length = H) (hJ : catalog.length = J)
    (mem0 : WasmMem) (hload : MatrixInputLoaded mem0 hosts catalog pages)
    (sched1 sched2 : List (Fin W))
    (hdone1 : ∀ i : Fin W, schedSteps sched1 i = matrixWorkerFuel H J)
    (hdone2 : ∀ i : Fin W, schedSteps sched2 i = matrixWorkerFuel H J) :
    let jobs := simdWorkerJob H J W pages
    let st1 := runConcurrent jobs (L3ConcurrentState.init jobs mem0) sched1
    let st2 := runConcurrent jobs (L3ConcurrentState.init jobs mem0) sched2
    MemAgreeOn (fun addr => layout.inputRegion.contains addr) st1.sharedMem mem0 ∧
    (st1.sharedMem = st2.sharedMem ∧ ∀ i : Fin W, st1.ctrls i = st2.ctrls i) ∧
    gatherOutputs st1.sharedMem layout = gatherPrivateCopyOutputs layout jobs mem0 ∧
    gatherOutputs st1.sharedMem layout = gatherPrivateSimdSplitJoin H J pages layout mem0 ∧
    gatherOutputs st1.sharedMem layout = matrixRef hosts catalog := by
  obtain ⟨hW, _, _, _, _, _, _, _, _, _, _, _⟩ := mkMatrixL3Layout_bounds hlay
  have hv : L3LayoutValid layout := mkMatrixL3Layout_valid H J W pages layout hlay
  let jobs := simdWorkerJob H J W pages
  have hsafe : ∀ i : Fin W, WorkerAccessSafe layout i
      (outcomeObs (execL3WorkerObs (jobs i).mod (jobs i).entry (jobs i).args mem0 (jobs i).fuel)) :=
    fun i => matrixL3Simd_access_safe H J pages layout hlay hosts catalog hH hJ mem0 hload i
  have hpart : ValidHostPartition W hosts.length
      (fun i => sliceStart H W i.val) (fun i => sliceEnd H W i.val) := by
    rw [hH]; exact balancedPartition_valid W H hW
  have hslice : ∀ i : Fin W,
      readRegionBytes
        (outcomeMem (execL3WorkerObs (jobs i).mod (jobs i).entry (jobs i).args mem0 (jobs i).fuel))
        (layout.outputRegion i) =
      ((List.range (sliceEnd H W i.val - sliceStart H W i.val)).map
        (fun k => sliceStart H W i.val + k)).flatMap
        (fun h => match hosts[h]? with | some av => featureMaskRowRef av catalog | none => []) := by
    intro i
    obtain ⟨_, memF, _, _, hexec, _, _, _, _, hread⟩ :=
      matrixL3Simd_worker_spec H J pages i layout hlay hosts catalog hH hJ mem0 hload
    change readRegionBytes (outcomeMem (execL3WorkerObs (mkMatrixL3SimdMod pages) "run_slice"
      (matrixWorkerArgs H J W i) mem0 (matrixWorkerFuel H J))) (layout.outputRegion i) = _
    rw [hexec]; exact hread
  have himm := l3_input_immutability layout hv jobs mem0 hsafe sched1
    (fun i => by dsimp only [jobs, simdWorkerJob]; rw [hdone1 i]; exact Nat.le_refl _)
  have hind := l3_interleaved_schedule_independence layout hv jobs mem0 hsafe sched1 sched2
    (fun i => by dsimp only [jobs, simdWorkerJob]; rw [hdone1 i]; exact Nat.le_refl _)
    (fun i => by rw [hdone1 i, hdone2 i])
  have hprivCopy := l3_join_equiv_private_copy layout hv jobs mem0 hsafe sched1
    (fun i => by dsimp only [jobs, simdWorkerJob]; exact hdone1 i)
  have href := l3_join_matches_matrix_ref layout hv jobs mem0 hosts catalog
    (fun i => sliceStart H W i.val) (fun i => sliceEnd H W i.val) hpart hsafe hslice sched1
    (fun i => by dsimp only [jobs, simdWorkerJob]; exact hdone1 i)
  have hprivEq : gatherPrivateCopyOutputs layout jobs mem0 =
      gatherPrivateSimdSplitJoin H J pages layout mem0 := by
    unfold gatherPrivateCopyOutputs gatherPrivateSimdSplitJoin
    refine congrArg (fun f => (List.finRange W).flatMap f) (funext fun i => ?_)
    dsimp only [jobs, simdWorkerJob]
    rw [matrixL3Simd_eq_private_simd]
  exact ⟨himm, hind, hprivCopy, hprivCopy.trans hprivEq, href⟩

/-- **Universal SIMD Hot-Path Execution Theorem (`matrixL3Simd_executes_simd_hotpath`)**:
    Whenever worker `i` has a non-empty host slice (`sliceStart H W i.val < sliceEnd H W i.val`)
    and `J ≥ 4`, `mkMatrixL3SimdMod pages` genuinely executes the `wasm_simd128` vector hot path:
    `cost.simd > 0` AND `.memLoad16 (matrixReqPtr H)` executes on the shared catalog! -/
theorem matrixL3Simd_executes_simd_hotpath {W : Nat} (H J pages : Nat) (i : Fin W)
    (layout : L3RegionLayout W) (hlay : mkMatrixL3Layout H J W pages = some layout)
    (hosts catalog : List (BitVec 32)) (hH : hosts.length = H) (hJ : catalog.length = J)
    (mem0 : WasmMem) (hload : MatrixInputLoaded mem0 hosts catalog pages)
    (hnonEmpty : sliceStart H W i.val < sliceEnd H W i.val) (hJ4 : 4 ≤ J) :
    ∃ totalVal memF costF obsF,
      execL3WorkerObs (mkMatrixL3SimdMod pages) "run_slice" (matrixWorkerArgs H J W i) mem0
        (matrixWorkerFuel H J) = .ok [.i64 totalVal] memF costF obsF ∧
      0 < costF.simd ∧
      WasmSimdObsEvent.memLoad16 (matrixReqPtr H) ∈ obsF := by
  obtain ⟨totalVal, memF, costF, obsF, hexec, _, _, hsimd, hload16, _⟩ :=
    matrixL3Simd_worker_spec H J pages i layout hlay hosts catalog hH hJ mem0 hload
  refine ⟨totalVal, memF, costF, obsF, hexec, ?_, hload16 hnonEmpty hJ4⟩
  have hpos1 : 1 ≤ sliceEnd H W i.val - sliceStart H W i.val := by omega
  have hpos2 : 1 ≤ 1 + 7 * (J / 4) := by omega
  have hmul : 1 * 1 ≤ (sliceEnd H W i.val - sliceStart H W i.val) * (1 + 7 * (J / 4)) :=
    Nat.mul_le_mul hpos1 hpos2
  omega

/-! ## 8. Negative Checked Theorems (`¬ ...`) — Adversarial Rogue Mutations -/

/-- Rogue worker 1: mutates frozen input `I` (`i32.store8` at `avail_ptr = 0`). -/
def rogueWriteInputMod (pages : Nat) : SharedRegionModule :=
  { types        := [runSliceFuncType]
    sharedImport := mkL3SharedImport pages
    funcs        := [0]
    exports      := [{ name := "run_slice", desc := .func 0 }]
    codes        := [{ locals := []
                       body   := [ .local_get 0, .i32_const 0xFF#32
                                 , .i32_store8 { align := 0, offset := 0 }
                                 , .i64_const 0#64 ] }] }

/-- **Negative 1 (`neg_rogue_write_input_unsafe`)**:
    Writing even 1 byte into frozen `inputRegion` (`avail_ptr = 0`) violates `WorkerAccessSafe`! -/
theorem neg_rogue_write_input_unsafe {W : Nat} (H J pages : Nat) (i : Fin W)
    (layout : L3RegionLayout W) (hlay : mkMatrixL3Layout H J W pages = some layout)
    (hHpos : 0 < H) (mem0 : WasmMem) (hsize : mem0.bytes.size = pages * WASM_PAGE_SIZE) :
    ¬ WorkerAccessSafe layout i
        (outcomeObs (execL3WorkerObs (rogueWriteInputMod pages) "run_slice"
          (matrixWorkerArgs H J W i) mem0 16)) := by
  have hv : L3LayoutValid layout := mkMatrixL3Layout_valid H J W pages layout hlay
  obtain ⟨_, _, _, _, hlayEq⟩ := mkMatrixL3Layout_some_iff.mp hlay
  obtain ⟨_, hp1, _, _, _, _, _, _, _, _, _, _⟩ := mkMatrixL3Layout_bounds hlay
  have hstBound : 0 + 1 ≤ mem0.bytes.size := by rw [hsize]; unfold WASM_PAGE_SIZE; omega
  obtain ⟨mem', hst, _, _, _, _⟩ := storeByte1_spec mem0 0 0xFF hstBound
  intro hsafe
  let mMod := (rogueWriteInputMod pages).toExecModule
  let locs : Array ValSimd := (matrixWorkerArgs H J W i).map ValSimd.ofScalar |>.toArray
  let s0 := mkExecState mem0 WasmSimdCostVec.zero locs
    [{ kind := .func, arity := 1, resultArity := 1, vals := [],
       rest := [.local_get 0, .i32_const 0xFF#32, .i32_store8 { align := 0, offset := 0 }, .i64_const 0#64] }]
  have hst' : mem0.storeBytesNat ((BitVec.ofNat 32 0).toNat + 0) 1 (0xFF#32 : BitVec 32).toNat = .ok mem' := by
    simpa using hst
  let c1 := WasmSimdCostVec.zero.add { alu := 1 }
  let c2 := c1.add { alu := 1 }
  let c3 := c2.add { mem := 1 }
  let c4 := c3.add { alu := 1 }
  have hst4 : StepsTo mMod 4 s0
      (mkExecState mem' c4 locs
        [{ kind := .func, arity := 1, resultArity := 1, vals := [.i64 0#64], rest := [] }])
      [.memStore 0 1] := by
    apply StepsTo.step (rfl : stepSimdObs mMod s0 = .cont
      (mkExecState mem0 c1 locs
        [{ kind := .func, arity := 1, resultArity := 1, vals := [.i32 (BitVec.ofNat 32 0)],
           rest := [.i32_const 0xFF#32, .i32_store8 { align := 0, offset := 0 }, .i64_const 0#64] }]) [])
    apply StepsTo.step (rfl : stepSimdObs mMod _ = .cont
      (mkExecState mem0 c2 locs
        [{ kind := .func, arity := 1, resultArity := 1,
           vals := [.i32 0xFF#32, .i32 (BitVec.ofNat 32 0)],
           rest := [.i32_store8 { align := 0, offset := 0 }, .i64_const 0#64] }]) [])
    have hstep3 : stepSimdObs mMod
        (mkExecState mem0 c2 locs
          [{ kind := .func, arity := 1, resultArity := 1,
             vals := [.i32 0xFF#32, .i32 (BitVec.ofNat 32 0)],
             rest := [.i32_store8 { align := 0, offset := 0 }, .i64_const 0#64] }]) =
        .cont (mkExecState mem' c3 locs
          [{ kind := .func, arity := 1, resultArity := 1, vals := [], rest := [.i64_const 0#64] }])
          [.memStore 0 1] := by
      simp only [stepSimdObs, mkExecState, execStore32Simd, updateTopLabelSimd, hst']; rfl
    apply StepsTo.step hstep3
    apply StepsTo.step (rfl : stepSimdObs mMod _ = .cont
      (mkExecState mem' c4 locs
        [{ kind := .func, arity := 1, resultArity := 1, vals := [.i64 0#64], rest := [] }]) [])
    exact StepsTo.refl _
  have hHalt : stepSimdObs mMod
      (mkExecState mem' c4 locs
        [{ kind := .func, arity := 1, resultArity := 1, vals := [.i64 0#64], rest := [] }]) =
      .halt [.i64 0#64] mem' c4 [.ret, .halt c4] := rfl
  have hexec : execL3WorkerObs (rogueWriteInputMod pages) "run_slice" (matrixWorkerArgs H J W i) mem0 16 =
      runSimdObsAux mMod 16 s0 [] := rfl
  have hrun := runSimdObsAux_of_stepsTo_halt hst4 hHalt (by decide : 4 + 1 ≤ 16) (revObs := [])
  have hev : WasmSimdObsEvent.memStore 0 1 ∈
      outcomeObs (execL3WorkerObs (rogueWriteInputMod pages) "run_slice"
        (matrixWorkerArgs H J W i) mem0 16) := by
    rw [hexec, hrun]; simp [outcomeObs]
  have hwa := (hsafe _ hev).2 0 1 rfl
  have hin0 : layout.inputRegion.contains 0 := by
    rw [hlayEq]; dsimp [ByteRegion.contains, buildMatrixL3Layout, matrixInputBytes]; omega
  cases hwa with
  | inl ho => exact hv.inputDisjOutput i 0 ⟨hin0, ByteRegion.contains_of_containsRange ho ⟨Nat.le_refl 0, by decide⟩⟩
  | inr hs => exact hv.inputDisjScratch i 0 ⟨hin0, ByteRegion.contains_of_containsRange hs ⟨Nat.le_refl 0, by decide⟩⟩

/-- Rogue worker 2: worker `0` reads 1 byte from peer worker `1`'s `outputRegion 1`
    (at `out_base + h_end * num_rows`). -/
def roguePeerReadMod (pages : Nat) : SharedRegionModule :=
  { types        := [runSliceFuncType]
    sharedImport := mkL3SharedImport pages
    funcs        := [0]
    exports      := [{ name := "run_slice", desc := .func 0 }]
    codes        := [{ locals := []
                       body   := [ .local_get 2, .local_get 5, .local_get 6, .i32_mul, .i32_add
                                 , .i32_load8_u { align := 0, offset := 0 }
                                 , .i64_extend_i32_u ] }] }

/-- **Negative 2 (`neg_rogue_peer_read_unsafe`)**:
    Worker `0` reading 1 byte from peer worker `1`'s `outputRegion 1` violates `WorkerAccessSafe`! -/
theorem neg_rogue_peer_read_unsafe {W : Nat} (H J pages : Nat)
    (hW2 : 2 ≤ W) (hH2 : 2 ≤ H) (hJ1 : 1 ≤ J)
    (layout : L3RegionLayout W) (hlay : mkMatrixL3Layout H J W pages = some layout)
    (mem0 : WasmMem) (hsize : mem0.bytes.size = pages * WASM_PAGE_SIZE) :
    ¬ WorkerAccessSafe layout ⟨0, by omega⟩
        (outcomeObs (execL3WorkerObs (roguePeerReadMod pages) "run_slice"
          (matrixWorkerArgs H J W ⟨0, by omega⟩) mem0 16)) := by
  have hv : L3LayoutValid layout := mkMatrixL3Layout_valid H J W pages layout hlay
  obtain ⟨_, _, _, _, hlayEq⟩ := mkMatrixL3Layout_some_iff.mp hlay
  obtain ⟨_, _, _, _, _, hfit, _, hmemLt32, halign, _, _, _⟩ := mkMatrixL3Layout_bounds hlay
  let w0 : Fin W := ⟨0, by omega⟩
  let w1 : Fin W := ⟨1, by omega⟩
  have hne01 : w0 ≠ w1 := fun h => by have := congrArg Fin.val h; simp [w0, w1] at this
  have h1Start : sliceStart H W 1 = sliceEnd H W 0 := sliceStart_succ H W 0
  have h1Hosts : 1 ≤ sliceHosts H W 1 := by
    unfold sliceHosts
    by_cases hlt : H < W
    · have hmod : H % W = H := Nat.mod_eq_of_lt hlt
      have h1lt : 1 < H % W := by omega
      simp [h1lt]
    · have hdiv : 1 ≤ H / W := Nat.div_pos (Nat.le_of_not_lt hlt) (by omega)
      omega
  have hEnd0LtH : sliceEnd H W 0 < H := by
    have h1End : sliceEnd H W 1 ≤ H := sliceEnd_le_H H W 1 (by omega) (by omega)
    unfold sliceEnd at h1End; omega
  let peerAddr := matrixOutBase H J + sliceEnd H W 0 * J
  have hpeerLt32 : peerAddr < 2 ^ 32 := by
    have hmul : (sliceEnd H W 0 + 1) * J ≤ H * J := Nat.mul_le_mul_right J hEnd0LtH
    rw [Nat.add_mul, Nat.one_mul] at hmul; omega
  have hpeerBound : peerAddr + 1 ≤ mem0.bytes.size := by
    rw [hsize]
    have hmul : (sliceEnd H W 0 + 1) * J ≤ H * J := Nat.mul_le_mul_right J hEnd0LtH
    rw [Nat.add_mul, Nat.one_mul] at hmul
    unfold matrixL3TotalBytes at hfit; omega
  have hpeerAddrEq : (BitVec.ofNat 32 (matrixOutBase H J) +
      BitVec.ofNat 32 (sliceEnd H W 0) * BitVec.ofNat 32 J).toNat + 0 = peerAddr := by
    have hmul : sliceEnd H W 0 * J < 2 ^ 32 := by omega
    rw [bv32_mul_ofNat_lt (by omega) (by omega) hmul, bv32_add_ofNat_lt hpeerLt32,
        bv32_toNat_ofNat_lt hpeerLt32, Nat.add_zero]
  have hloadOk : ∃ v, mem0.loadBytesNat peerAddr 1 = .ok v := by
    unfold WasmMem.loadBytesNat; simp [hpeerBound]
  obtain ⟨v, hld⟩ := hloadOk
  intro hsafe
  let mMod := (roguePeerReadMod pages).toExecModule
  let locs : Array ValSimd := (matrixWorkerArgs H J W w0).map ValSimd.ofScalar |>.toArray
  let s0 := mkExecState mem0 WasmSimdCostVec.zero locs
    [{ kind := .func, arity := 1, resultArity := 1, vals := [],
       rest := [ .local_get 2, .local_get 5, .local_get 6, .i32_mul, .i32_add
               , .i32_load8_u { align := 0, offset := 0 }, .i64_extend_i32_u ] }]
  let c1 := WasmSimdCostVec.zero.add { alu := 1 }
  let c2 := c1.add { alu := 1 }
  let c3 := c2.add { alu := 1 }
  let c4 := c3.add { mulDiv := 1 }
  let c5 := c4.add { alu := 1 }
  let c6 := c5.add { mem := 1 }
  let c7 := c6.add { alu := 1 }
  have hst7 : StepsTo mMod 7 s0
      (mkExecState mem0 c7 locs
        [{ kind := .func, arity := 1, resultArity := 1,
           vals := [.i64 (BitVec.zeroExtend 64 (BitVec.ofNat 32 v))], rest := [] }])
      [.memLoad peerAddr 1] := by
    apply StepsTo.step (rfl : stepSimdObs mMod s0 = .cont
      (mkExecState mem0 c1 locs
        [{ kind := .func, arity := 1, resultArity := 1, vals := [.i32 (BitVec.ofNat 32 (matrixOutBase H J))],
           rest := [ .local_get 5, .local_get 6, .i32_mul, .i32_add
                   , .i32_load8_u { align := 0, offset := 0 }, .i64_extend_i32_u ] }]) [])
    apply StepsTo.step (rfl : stepSimdObs mMod _ = .cont
      (mkExecState mem0 c2 locs
        [{ kind := .func, arity := 1, resultArity := 1,
           vals := [.i32 (BitVec.ofNat 32 (sliceEnd H W 0)), .i32 (BitVec.ofNat 32 (matrixOutBase H J))],
           rest := [ .local_get 6, .i32_mul, .i32_add
                   , .i32_load8_u { align := 0, offset := 0 }, .i64_extend_i32_u ] }]) [])
    apply StepsTo.step (rfl : stepSimdObs mMod _ = .cont
      (mkExecState mem0 c3 locs
        [{ kind := .func, arity := 1, resultArity := 1,
           vals := [.i32 (BitVec.ofNat 32 J), .i32 (BitVec.ofNat 32 (sliceEnd H W 0)),
                    .i32 (BitVec.ofNat 32 (matrixOutBase H J))],
           rest := [ .i32_mul, .i32_add, .i32_load8_u { align := 0, offset := 0 }, .i64_extend_i32_u ] }]) [])
    apply StepsTo.step (rfl : stepSimdObs mMod _ = .cont
      (mkExecState mem0 c4 locs
        [{ kind := .func, arity := 1, resultArity := 1,
           vals := [.i32 (BitVec.ofNat 32 (sliceEnd H W 0) * BitVec.ofNat 32 J),
                    .i32 (BitVec.ofNat 32 (matrixOutBase H J))],
           rest := [ .i32_add, .i32_load8_u { align := 0, offset := 0 }, .i64_extend_i32_u ] }]) [])
    apply StepsTo.step (rfl : stepSimdObs mMod _ = .cont
      (mkExecState mem0 c5 locs
        [{ kind := .func, arity := 1, resultArity := 1,
           vals := [.i32 (BitVec.ofNat 32 (matrixOutBase H J) +
                          BitVec.ofNat 32 (sliceEnd H W 0) * BitVec.ofNat 32 J)],
           rest := [ .i32_load8_u { align := 0, offset := 0 }, .i64_extend_i32_u ] }]) [])
    have hstep6 : stepSimdObs mMod
        (mkExecState mem0 c5 locs
          [{ kind := .func, arity := 1, resultArity := 1,
             vals := [.i32 (BitVec.ofNat 32 (matrixOutBase H J) +
                            BitVec.ofNat 32 (sliceEnd H W 0) * BitVec.ofNat 32 J)],
             rest := [ .i32_load8_u { align := 0, offset := 0 }, .i64_extend_i32_u ] }]) =
        .cont (mkExecState mem0 c6 locs
          [{ kind := .func, arity := 1, resultArity := 1,
             vals := [.i32 (BitVec.ofNat 32 v)], rest := [.i64_extend_i32_u] }])
          [.memLoad peerAddr 1] := by
      simp only [stepSimdObs, mkExecState, execLoadSimd, updateTopLabelSimd, hpeerAddrEq, hld]; rfl
    apply StepsTo.step hstep6
    apply StepsTo.step (rfl : stepSimdObs mMod _ = .cont
      (mkExecState mem0 c7 locs
        [{ kind := .func, arity := 1, resultArity := 1,
           vals := [.i64 (BitVec.zeroExtend 64 (BitVec.ofNat 32 v))], rest := [] }]) [])
    exact StepsTo.refl _
  have hHalt : stepSimdObs mMod
      (mkExecState mem0 c7 locs
        [{ kind := .func, arity := 1, resultArity := 1,
           vals := [.i64 (BitVec.zeroExtend 64 (BitVec.ofNat 32 v))], rest := [] }]) =
      .halt [.i64 (BitVec.zeroExtend 64 (BitVec.ofNat 32 v))] mem0 c7 [.ret, .halt c7] := rfl
  have hexec : execL3WorkerObs (roguePeerReadMod pages) "run_slice" (matrixWorkerArgs H J W w0) mem0 16 =
      runSimdObsAux mMod 16 s0 [] := rfl
  have hrun := runSimdObsAux_of_stepsTo_halt hst7 hHalt (by decide : 7 + 1 ≤ 16) (revObs := [])
  have hev : WasmSimdObsEvent.memLoad peerAddr 1 ∈
      outcomeObs (execL3WorkerObs (roguePeerReadMod pages) "run_slice"
        (matrixWorkerArgs H J W w0) mem0 16) := by
    rw [hexec, hrun]; simp [outcomeObs]
  have hra := (hsafe _ hev).1 peerAddr 1 rfl
  have hinO1 : (layout.outputRegion w1).contains peerAddr := by
    rw [hlayEq]; dsimp [ByteRegion.contains, buildMatrixL3Layout, peerAddr, w1]
    rw [h1Start]
    have hpos : 0 < sliceHosts H W 1 * J := Nat.mul_pos (by omega) (by omega)
    omega
  rcases hra with hin | ho0 | hs0
  · exact hv.inputDisjOutput w1 peerAddr ⟨ByteRegion.contains_of_containsRange hin ⟨Nat.le_refl _, by omega⟩, hinO1⟩
  · exact hv.peerOutDisjOut w0 w1 hne01 peerAddr ⟨ByteRegion.contains_of_containsRange ho0 ⟨Nat.le_refl _, by omega⟩, hinO1⟩
  · exact hv.peerOutDisjScr w1 w0 hne01.symm peerAddr ⟨hinO1, ByteRegion.contains_of_containsRange hs0 ⟨Nat.le_refl _, by omega⟩⟩

/-- Rogue worker 3: performs a 16-byte `v128.store` starting at `outEnd - 8`, spilling 8 bytes
    past the end of `outputRegion i`! -/
def rogueCrossBoundarySimdTailMod (pages : Nat) : SharedRegionModule :=
  { types        := [runSliceFuncType]
    sharedImport := mkL3SharedImport pages
    funcs        := [0]
    exports      := [{ name := "run_slice", desc := .func 0 }]
    codes        := [{ locals := []
                       body   := [ .local_get 2, .local_get 5, .local_get 6, .i32_mul, .i32_add
                                 , .i32_const 8#32, .i32_sub
                                 , .v128_const 0#128
                                 , .v128_store { align := 0, offset := 0 }
                                 , .i64_const 0#64 ] }] }

/-- **Negative 3 (`neg_rogue_cross_boundary_simd_tail_unsafe`)**:
    A 16-byte `v128.store` starting 8 bytes before the end of `outputRegion i` spills 8 bytes
    outside `outputRegion i` and strictly fails `WorkerAccessSafe`! -/
theorem neg_rogue_cross_boundary_simd_tail_unsafe {W : Nat} (H J pages : Nat) (i : Fin W)
    (layout : L3RegionLayout W) (hlay : mkMatrixL3Layout H J W pages = some layout)
    (hnonEmpty : 8 ≤ sliceHosts H W i.val * J)
    (mem0 : WasmMem) :
    ¬ WorkerAccessSafe layout i
        (outcomeObs (execL3WorkerObs (rogueCrossBoundarySimdTailMod pages) "run_slice"
          (matrixWorkerArgs H J W i) mem0 16)) := by
  have hv : L3LayoutValid layout := mkMatrixL3Layout_valid H J W pages layout hlay
  obtain ⟨_, _, _, _, hlayEq⟩ := mkMatrixL3Layout_some_iff.mp hlay
  obtain ⟨hW, _, _, _, _, hfit, _, hmemLt32, halign, _, _, _⟩ := mkMatrixL3Layout_bounds hlay
  have hEndLeH : sliceEnd H W i.val ≤ H := sliceEnd_le_H H W i.val hW i.isLt
  have hmulLe : sliceEnd H W i.val * J ≤ H * J := Nat.mul_le_mul_right J hEndLeH
  have hsum : sliceStart H W i.val * J + sliceHosts H W i.val * J = sliceEnd H W i.val * J := by
    unfold sliceEnd; rw [Nat.add_mul]
  let outEnd := matrixOutBase H J + sliceEnd H W i.val * J
  have houtEndLt32 : outEnd < 2 ^ 32 := by omega
  let spillAddr := outEnd - 8
  have haddrEq : (BitVec.ofNat 32 (matrixOutBase H J) +
      BitVec.ofNat 32 (sliceEnd H W i.val) * BitVec.ofNat 32 J - 8#32).toNat + 0 = spillAddr := by
    rw [bv32_mul_ofNat_lt (by omega) (by omega) (by omega),
        bv32_add_ofNat_lt houtEndLt32,
        bv32_sub_ofNat_lt (by omega) houtEndLt32,
        bv32_toNat_ofNat_lt (by omega), Nat.add_zero]
  intro hsafe
  let mMod := (rogueCrossBoundarySimdTailMod pages).toExecModule
  let locs : Array ValSimd := (matrixWorkerArgs H J W i).map ValSimd.ofScalar |>.toArray
  let s0 := mkExecState mem0 WasmSimdCostVec.zero locs
    [{ kind := .func, arity := 1, resultArity := 1, vals := [],
       rest := [ .local_get 2, .local_get 5, .local_get 6, .i32_mul, .i32_add
               , .i32_const 8#32, .i32_sub, .v128_const 0#128
               , .v128_store { align := 0, offset := 0 }, .i64_const 0#64 ] }]
  let addrBv := BitVec.ofNat 32 (matrixOutBase H J) +
      BitVec.ofNat 32 (sliceEnd H W i.val) * BitVec.ofNat 32 J - 8#32
  let c1 := WasmSimdCostVec.zero.add { alu := 1 }
  let c2 := c1.add { alu := 1 }
  let c3 := c2.add { alu := 1 }
  let c4 := c3.add { mulDiv := 1 }
  let c5 := c4.add { alu := 1 }
  let c6 := c5.add { alu := 1 }
  let c7 := c6.add { alu := 1 }
  let cost8 := c7.add { simd := 1 }
  have hst8 : StepsTo mMod 8 s0
      (mkExecState mem0 cost8 locs
        [{ kind := .func, arity := 1, resultArity := 1, vals := [.v128 0#128, .i32 addrBv],
           rest := [.v128_store { align := 0, offset := 0 }, .i64_const 0#64] }])
      [] := by
    apply StepsTo.step (rfl : stepSimdObs mMod s0 = .cont
      (mkExecState mem0 c1 locs
        [{ kind := .func, arity := 1, resultArity := 1, vals := [.i32 (BitVec.ofNat 32 (matrixOutBase H J))],
           rest := [ .local_get 5, .local_get 6, .i32_mul, .i32_add, .i32_const 8#32, .i32_sub
                   , .v128_const 0#128, .v128_store { align := 0, offset := 0 }, .i64_const 0#64 ] }]) [])
    apply StepsTo.step (rfl : stepSimdObs mMod _ = .cont
      (mkExecState mem0 c2 locs
        [{ kind := .func, arity := 1, resultArity := 1,
           vals := [.i32 (BitVec.ofNat 32 (sliceEnd H W i.val)), .i32 (BitVec.ofNat 32 (matrixOutBase H J))],
           rest := [ .local_get 6, .i32_mul, .i32_add, .i32_const 8#32, .i32_sub
                   , .v128_const 0#128, .v128_store { align := 0, offset := 0 }, .i64_const 0#64 ] }]) [])
    apply StepsTo.step (rfl : stepSimdObs mMod _ = .cont
      (mkExecState mem0 c3 locs
        [{ kind := .func, arity := 1, resultArity := 1,
           vals := [.i32 (BitVec.ofNat 32 J), .i32 (BitVec.ofNat 32 (sliceEnd H W i.val)),
                    .i32 (BitVec.ofNat 32 (matrixOutBase H J))],
           rest := [ .i32_mul, .i32_add, .i32_const 8#32, .i32_sub
                   , .v128_const 0#128, .v128_store { align := 0, offset := 0 }, .i64_const 0#64 ] }]) [])
    apply StepsTo.step (rfl : stepSimdObs mMod _ = .cont
      (mkExecState mem0 c4 locs
        [{ kind := .func, arity := 1, resultArity := 1,
           vals := [.i32 (BitVec.ofNat 32 (sliceEnd H W i.val) * BitVec.ofNat 32 J),
                    .i32 (BitVec.ofNat 32 (matrixOutBase H J))],
           rest := [ .i32_add, .i32_const 8#32, .i32_sub
                   , .v128_const 0#128, .v128_store { align := 0, offset := 0 }, .i64_const 0#64 ] }]) [])
    apply StepsTo.step (rfl : stepSimdObs mMod _ = .cont
      (mkExecState mem0 c5 locs
        [{ kind := .func, arity := 1, resultArity := 1,
           vals := [.i32 (BitVec.ofNat 32 (matrixOutBase H J) +
                          BitVec.ofNat 32 (sliceEnd H W i.val) * BitVec.ofNat 32 J)],
           rest := [ .i32_const 8#32, .i32_sub
                   , .v128_const 0#128, .v128_store { align := 0, offset := 0 }, .i64_const 0#64 ] }]) [])
    apply StepsTo.step (rfl : stepSimdObs mMod _ = .cont
      (mkExecState mem0 c6 locs
        [{ kind := .func, arity := 1, resultArity := 1,
           vals := [.i32 8#32, .i32 (BitVec.ofNat 32 (matrixOutBase H J) +
                          BitVec.ofNat 32 (sliceEnd H W i.val) * BitVec.ofNat 32 J)],
           rest := [ .i32_sub, .v128_const 0#128
                   , .v128_store { align := 0, offset := 0 }, .i64_const 0#64 ] }]) [])
    apply StepsTo.step (rfl : stepSimdObs mMod _ = .cont
      (mkExecState mem0 c7 locs
        [{ kind := .func, arity := 1, resultArity := 1, vals := [.i32 addrBv],
           rest := [ .v128_const 0#128, .v128_store { align := 0, offset := 0 }, .i64_const 0#64 ] }]) [])
    apply StepsTo.step (rfl : stepSimdObs mMod _ = .cont
      (mkExecState mem0 cost8 locs
        [{ kind := .func, arity := 1, resultArity := 1, vals := [.v128 0#128, .i32 addrBv],
           rest := [ .v128_store { align := 0, offset := 0 }, .i64_const 0#64 ] }]) [])
    exact StepsTo.refl _
  have hexec : execL3WorkerObs (rogueCrossBoundarySimdTailMod pages) "run_slice"
      (matrixWorkerArgs H J W i) mem0 16 = runSimdObsAux mMod 16 s0 [] := rfl
  have hev : WasmSimdObsEvent.memStore16 spillAddr ∈
      outcomeObs (execL3WorkerObs (rogueCrossBoundarySimdTailMod pages) "run_slice"
        (matrixWorkerArgs H J W i) mem0 16) := by
    rw [hexec]
    cases hw : writeV128 mem0 spillAddr 0#128 with
    | ok mem' =>
      have hst9 : stepSimdObs mMod
          (mkExecState mem0 cost8 locs
            [{ kind := .func, arity := 1, resultArity := 1, vals := [.v128 0#128, .i32 addrBv],
               rest := [.v128_store { align := 0, offset := 0 }, .i64_const 0#64] }]) =
          .cont (mkExecState mem' (cost8.add { mem := 1, simd := 1 }) locs
            [{ kind := .func, arity := 1, resultArity := 1, vals := [], rest := [.i64_const 0#64] }])
            [.memStore16 spillAddr] := by
        simp only [stepSimdObs, mkExecState, execStoreV128, updateTopLabelSimd, addrBv, haddrEq, hw]
      have hst10 : stepSimdObs mMod
          (mkExecState mem' (cost8.add { mem := 1, simd := 1 }) locs
            [{ kind := .func, arity := 1, resultArity := 1, vals := [], rest := [.i64_const 0#64] }]) =
          .cont (mkExecState mem' ((cost8.add { mem := 1, simd := 1 }).add { alu := 1 }) locs
            [{ kind := .func, arity := 1, resultArity := 1, vals := [.i64 0#64], rest := [] }]) [] := rfl
      have hAll := hst8.trans (StepsTo.step hst9 (StepsTo.single hst10))
      have hHalt : stepSimdObs mMod
          (mkExecState mem' ((cost8.add { mem := 1, simd := 1 }).add { alu := 1 }) locs
            [{ kind := .func, arity := 1, resultArity := 1, vals := [.i64 0#64], rest := [] }]) =
          .halt [.i64 0#64] mem' ((cost8.add { mem := 1, simd := 1 }).add { alu := 1 })
            [.ret, .halt ((cost8.add { mem := 1, simd := 1 }).add { alu := 1 })] := rfl
      rw [runSimdObsAux_of_stepsTo_halt hAll hHalt (by decide : (8 + 2) + 1 ≤ 16) (revObs := [])]
      simp [outcomeObs]
    | error tk =>
      have htrap : stepSimdObs mMod
          (mkExecState mem0 cost8 locs
            [{ kind := .func, arity := 1, resultArity := 1, vals := [.v128 0#128, .i32 addrBv],
               rest := [.v128_store { align := 0, offset := 0 }, .i64_const 0#64] }]) =
          .trap tk mem0 (cost8.add { mem := 1, simd := 1 }) [.memStore16 spillAddr, .trap tk] := by
        simp only [stepSimdObs, mkExecState, execStoreV128, stepWithTrapSimd, addrBv, haddrEq, hw]; rfl
      rw [runSimdObsAux_of_stepsTo_trap hst8 htrap (by decide : 8 + 1 ≤ 16) (revObs := [])]
      simp [outcomeObs]
  have hwa := (hsafe _ hev).2 spillAddr 16 rfl
  rcases hwa with ho | hs
  · rw [hlayEq] at ho
    dsimp [ByteRegion.containsRange, buildMatrixL3Layout] at ho
    omega
  · have hinO : (layout.outputRegion i).contains spillAddr := by
      rw [hlayEq]; dsimp [ByteRegion.contains, buildMatrixL3Layout]; omega
    exact hv.outDisjScratch i spillAddr
      ⟨hinO, ByteRegion.contains_of_containsRange hs ⟨Nat.le_refl _, by omega⟩⟩

/-- Raw Wasm binary containing a forbidden guest atomic opcode (`0xFE 0x10 0x02 0x00` = `i32.atomic.load`)
    in section 10 of an otherwise valid `shared_regions` module. -/
def rogueAtomicBinaryBytes : List UInt8 :=
  let typeSec := encodeSection 1 (encodeVec encodeFuncTypeSimd [runSliceFuncType])
  let impSec  := encodeSection 2 (encodeVec encodeSharedMemImport [mkL3SharedImport 1])
  let funcSec := encodeSection 3 (encodeVec encodeU32Leb [0])
  let expSec  := encodeSection 7 (encodeVec encodeExport [{ name := "run_slice", desc := .func 0 }])
  let bodyPayload : List UInt8 := [0x00, 0x41, 0x00, 0xFE, 0x10, 0x02, 0x00, 0xAD, 0x0B]
  let codeBody : List UInt8 := encodeU32Leb bodyPayload.length ++ bodyPayload
  let codeSec := encodeSection 10 (encodeU32Leb 1 ++ codeBody)
  WASM_MAGIC ++ WASM_VERSION ++ typeSec ++ impSec ++ funcSec ++ expSec ++ codeSec

private local instance instDecidableEqExcept {ε α : Type} [DecidableEq ε] [DecidableEq α] :
    DecidableEq (Except ε α)
  | .ok a, .ok b =>
    if h : a = b then isTrue (congrArg Except.ok h) else isFalse (fun he => by cases he; exact h rfl)
  | .error a, .error b =>
    if h : a = b then isTrue (congrArg Except.error h) else isFalse (fun he => by cases he; exact h rfl)
  | .ok _, .error _ => isFalse (fun h => by cases h)
  | .error _, .ok _ => isFalse (fun h => by cases h)

private def isDecodeSimdErr {α : Type} (r : Except DecodeSimdErr α) (e : DecodeSimdErr) : Bool :=
  match r with
  | .error e' => decide (e' = e)
  | .ok _     => false

private theorem isDecodeSimdErr_eq {α : Type} {r : Except DecodeSimdErr α} {e : DecodeSimdErr}
    (h : isDecodeSimdErr r e = true) : r = .error e := by
  cases r with
  | ok _ => cases h
  | error e' => simpa [isDecodeSimdErr] using h

/-- **Negative 4 (`neg_rogue_atomic_opcode_rejected`)**:
    Any Level 3 module containing a guest atomic opcode (`0xFE`) is strictly REJECTED by
    `decodeSharedRegionModule` with `.error (.simd (.base .atomicsForbidden))`! -/
theorem neg_rogue_atomic_opcode_rejected :
    decodeSharedRegionModule rogueAtomicBinaryBytes = .error (.simd (.base .atomicsForbidden)) ∧
    ¬ (decodeSharedRegionModule rogueAtomicBinaryBytes).isOk = true := by
  have hdec : decodeSharedRegionModule rogueAtomicBinaryBytes =
      .error (.simd (.base .atomicsForbidden)) := by
    have hEnvRaw : String.fromUTF8? (ByteArray.mk #[101, 110, 118]) = some "env" :=
      fromUTF8?_bytes [101, 110, 118] "env" rfl
    have hMemRaw : String.fromUTF8? (ByteArray.mk #[109, 101, 109, 111, 114, 121]) = some "memory" :=
      fromUTF8?_bytes [109, 101, 109, 111, 114, 121] "memory" rfl
    have hRunRaw : String.fromUTF8? (ByteArray.mk #[114, 117, 110, 95, 115, 108, 105, 99, 101]) = some "run_slice" :=
      fromUTF8?_bytes [114, 117, 110, 95, 115, 108, 105, 99, 101] "run_slice" rfl
    have hBytes : rogueAtomicBinaryBytes =
        [ 0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00
        , 0x01, 0x0C, 0x01, 0x60, 0x07, 0x7F, 0x7F, 0x7F, 0x7F, 0x7F, 0x7F, 0x7F, 0x01, 0x7E
        , 0x02, 0x10, 0x01, 0x03, 0x65, 0x6E, 0x76, 0x06, 0x6D, 0x65, 0x6D, 0x6F, 0x72, 0x79
        , 0x02, 0x03, 0x01, 0x01
        , 0x03, 0x02, 0x01, 0x00
        , 0x07, 0x0D, 0x01, 0x09, 0x72, 0x75, 0x6E, 0x5F, 0x73, 0x6C, 0x69, 0x63, 0x65, 0x00, 0x00
        , 0x0A, 0x0B, 0x01, 0x09, 0x00, 0x41, 0x00, 0xFE, 0x10, 0x02, 0x00, 0xAD, 0x0B ] := by
      unfold rogueAtomicBinaryBytes mkL3SharedImport L3_IMPORT_MOD_NAME L3_IMPORT_FIELD_NAME
        encodeSharedMemImport encodeExport encodeName encodeVec
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
                 toUTF8_list_env, toUTF8_list_memory, toUTF8_list_run_slice]
      rfl
    rw [hBytes]
    let sec10 : List UInt8 :=
      [0x0A, 0x0B, 0x01, 0x09, 0x00, 0x41, 0x00, 0xFE, 0x10, 0x02, 0x00, 0xAD, 0x0B]
    let sec7 : List UInt8 :=
      0x07 :: 0x0D :: 0x01 :: 0x09 :: 0x72 :: 0x75 :: 0x6E :: 0x5F :: 0x73 :: 0x6C :: 0x69 :: 0x63 :: 0x65 :: 0x00 :: 0x00 :: sec10
    let sec3 : List UInt8 := 0x03 :: 0x02 :: 0x01 :: 0x00 :: sec7
    let sec2 : List UInt8 :=
      0x02 :: 0x10 :: 0x01 :: 0x03 :: 0x65 :: 0x6E :: 0x76 :: 0x06 :: 0x6D :: 0x65 :: 0x6D :: 0x6F :: 0x72 :: 0x79 ::
      0x02 :: 0x03 :: 0x01 :: 0x01 :: sec3
    let sec1 : List UInt8 :=
      0x01 :: 0x0C :: 0x01 :: 0x60 :: 0x07 :: 0x7F :: 0x7F :: 0x7F :: 0x7F :: 0x7F :: 0x7F :: 0x7F :: 0x01 :: 0x7E :: sec2
    change decodeSharedRegionModule ([0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00] ++ sec1) = _
    unfold decodeSharedRegionModule
    simp only [List.cons_append, List.nil_append]
    change decodeSectionsL3 6 0 {} sec1 = _
    -- Step 1: Type section
    dsimp only [sec1]
    conv => lhs; unfold decodeSectionsL3
    have hcls1 : classifyL3Sec 0x01 = .typeSec := by decide
    have hu1 : decodeU32Leb (0x0C :: 0x01 :: 0x60 :: 0x07 :: 0x7F :: 0x7F :: 0x7F :: 0x7F :: 0x7F :: 0x7F :: 0x7F :: 0x01 :: 0x7E :: sec2) =
        .ok (12, 0x01 :: 0x60 :: 0x07 :: 0x7F :: 0x7F :: 0x7F :: 0x7F :: 0x7F :: 0x7F :: 0x7F :: 0x01 :: 0x7E :: sec2) :=
      decodeU32Leb_encodeU32Leb 12 (by decide) _
    have htk1 : takeExact 12 (0x01 :: 0x60 :: 0x07 :: 0x7F :: 0x7F :: 0x7F :: 0x7F :: 0x7F :: 0x7F :: 0x7F :: 0x01 :: 0x7E :: sec2) =
        .ok ([0x01, 0x60, 0x07, 0x7F, 0x7F, 0x7F, 0x7F, 0x7F, 0x7F, 0x7F, 0x01, 0x7E], sec2) := by
      simp [takeExact]
    have ht1 : decodeVecSimd decodeFuncTypeSimd [0x01, 0x60, 0x07, 0x7F, 0x7F, 0x7F, 0x7F, 0x7F, 0x7F, 0x7F, 0x01, 0x7E] =
        .ok ([runSliceFuncType], []) := by decide +kernel
    simp only [hcls1, show ¬ (1 ≤ 0) by decide, ↓reduceIte, hu1, htk1, ht1,
               Except.mapError, bind, Except.bind, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true]
    -- Step 2: Import section
    dsimp only [sec2]
    conv => lhs; unfold decodeSectionsL3
    have hcls2 : classifyL3Sec 0x02 = .importSec := by decide
    have hu2 : decodeU32Leb (0x10 :: 0x01 :: 0x03 :: 0x65 :: 0x6E :: 0x76 :: 0x06 :: 0x6D :: 0x65 :: 0x6D :: 0x6F :: 0x72 :: 0x79 :: 0x02 :: 0x03 :: 0x01 :: 0x01 :: sec3) =
        .ok (16, 0x01 :: 0x03 :: 0x65 :: 0x6E :: 0x76 :: 0x06 :: 0x6D :: 0x65 :: 0x6D :: 0x6F :: 0x72 :: 0x79 :: 0x02 :: 0x03 :: 0x01 :: 0x01 :: sec3) :=
      decodeU32Leb_encodeU32Leb 16 (by decide) _
    have htk2 : takeExact 16 (0x01 :: 0x03 :: 0x65 :: 0x6E :: 0x76 :: 0x06 :: 0x6D :: 0x65 :: 0x6D :: 0x6F :: 0x72 :: 0x79 :: 0x02 :: 0x03 :: 0x01 :: 0x01 :: sec3) =
        .ok ([0x01, 0x03, 0x65, 0x6E, 0x76, 0x06, 0x6D, 0x65, 0x6D, 0x6F, 0x72, 0x79, 0x02, 0x03, 0x01, 0x01], sec3) := by
      simp [takeExact]
    have hNameEnv : decodeName [0x03, 0x65, 0x6E, 0x76, 0x06, 0x6D, 0x65, 0x6D, 0x6F, 0x72, 0x79, 0x02, 0x03, 0x01, 0x01] =
        .ok ("env", [0x06, 0x6D, 0x65, 0x6D, 0x6F, 0x72, 0x79, 0x02, 0x03, 0x01, 0x01]) := by
      unfold decodeName
      rw [show decodeU32Leb [0x03, 0x65, 0x6E, 0x76, 0x06, 0x6D, 0x65, 0x6D, 0x6F, 0x72, 0x79, 0x02, 0x03, 0x01, 0x01] =
            .ok (3, [0x65, 0x6E, 0x76, 0x06, 0x6D, 0x65, 0x6D, 0x6F, 0x72, 0x79, 0x02, 0x03, 0x01, 0x01]) from
            decodeU32Leb_encodeU32Leb 3 (by decide) _]
      simp only [takeExact, List.length_cons, List.length_nil, show ¬ (14 < 3) by decide, ↓reduceIte,
                 List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
                 hEnvRaw, bind, Except.bind, pure, Except.pure]
    have hNameMem : decodeName [0x06, 0x6D, 0x65, 0x6D, 0x6F, 0x72, 0x79, 0x02, 0x03, 0x01, 0x01] =
        .ok ("memory", [0x02, 0x03, 0x01, 0x01]) := by
      unfold decodeName
      rw [show decodeU32Leb [0x06, 0x6D, 0x65, 0x6D, 0x6F, 0x72, 0x79, 0x02, 0x03, 0x01, 0x01] =
            .ok (6, [0x6D, 0x65, 0x6D, 0x6F, 0x72, 0x79, 0x02, 0x03, 0x01, 0x01]) from
            decodeU32Leb_encodeU32Leb 6 (by decide) _]
      simp only [takeExact, List.length_cons, List.length_nil, show ¬ (10 < 6) by decide, ↓reduceIte,
                 List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
                 hMemRaw, bind, Except.bind, pure, Except.pure]
    have hLim : decodeSharedMemLimits [0x03, 0x01, 0x01] =
        .ok ({ minPages := 1, maxPages := 1 }, []) := by decide +kernel
    have hImp : decodeImportSecL3
        [0x01, 0x03, 0x65, 0x6E, 0x76, 0x06, 0x6D, 0x65, 0x6D, 0x6F, 0x72, 0x79, 0x02, 0x03, 0x01, 0x01] =
        .ok (mkL3SharedImport 1) := by
      unfold decodeImportSecL3 decodeSharedMemImport mkL3SharedImport
      rw [show decodeU32Leb [0x01, 0x03, 0x65, 0x6E, 0x76, 0x06, 0x6D, 0x65, 0x6D, 0x6F, 0x72, 0x79, 0x02, 0x03, 0x01, 0x01] =
            .ok (1, [0x03, 0x65, 0x6E, 0x76, 0x06, 0x6D, 0x65, 0x6D, 0x6F, 0x72, 0x79, 0x02, 0x03, 0x01, 0x01]) from
            decodeU32Leb_encodeU32Leb 1 (by decide) _]
      simp only [Except.mapError, bind, Except.bind, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
                 hNameEnv, hNameMem, hLim]
      rfl
    simp only [hcls2, show ¬ (2 ≤ 1) by decide, ↓reduceIte, hu2, htk2, hImp,
               Except.mapError, bind, Except.bind]
    -- Step 3: Func section
    dsimp only [sec3]
    conv => lhs; unfold decodeSectionsL3
    have hcls3 : classifyL3Sec 0x03 = .funcSec := by decide
    have hu3 : decodeU32Leb (0x02 :: 0x01 :: 0x00 :: sec7) = .ok (2, 0x01 :: 0x00 :: sec7) :=
      decodeU32Leb_encodeU32Leb 2 (by decide) _
    have htk3 : takeExact 2 (0x01 :: 0x00 :: sec7) = .ok ([0x01, 0x00], sec7) := by simp [takeExact]
    have hf3 : decodeVec decodeU32Leb [0x01, 0x00] = .ok ([0], []) := by decide +kernel
    simp only [hcls3, show ¬ (3 ≤ 2) by decide, ↓reduceIte, hu3, htk3, hf3,
               Except.mapError, bind, Except.bind, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true]
    -- Step 4: Export section
    dsimp only [sec7]
    conv => lhs; unfold decodeSectionsL3
    have hcls7 : classifyL3Sec 0x07 = .exportSec := by decide
    have hu7 : decodeU32Leb (0x0D :: 0x01 :: 0x09 :: 0x72 :: 0x75 :: 0x6E :: 0x5F :: 0x73 :: 0x6C :: 0x69 :: 0x63 :: 0x65 :: 0x00 :: 0x00 :: sec10) =
        .ok (13, 0x01 :: 0x09 :: 0x72 :: 0x75 :: 0x6E :: 0x5F :: 0x73 :: 0x6C :: 0x69 :: 0x63 :: 0x65 :: 0x00 :: 0x00 :: sec10) :=
      decodeU32Leb_encodeU32Leb 13 (by decide) _
    have htk7 : takeExact 13 (0x01 :: 0x09 :: 0x72 :: 0x75 :: 0x6E :: 0x5F :: 0x73 :: 0x6C :: 0x69 :: 0x63 :: 0x65 :: 0x00 :: 0x00 :: sec10) =
        .ok ([0x01, 0x09, 0x72, 0x75, 0x6E, 0x5F, 0x73, 0x6C, 0x69, 0x63, 0x65, 0x00, 0x00], sec10) := by
      simp [takeExact]
    have hNameRun : decodeName [0x09, 0x72, 0x75, 0x6E, 0x5F, 0x73, 0x6C, 0x69, 0x63, 0x65, 0x00, 0x00] =
        .ok ("run_slice", [0x00, 0x00]) := by
      unfold decodeName
      rw [show decodeU32Leb [0x09, 0x72, 0x75, 0x6E, 0x5F, 0x73, 0x6C, 0x69, 0x63, 0x65, 0x00, 0x00] =
            .ok (9, [0x72, 0x75, 0x6E, 0x5F, 0x73, 0x6C, 0x69, 0x63, 0x65, 0x00, 0x00]) from
            decodeU32Leb_encodeU32Leb 9 (by decide) _]
      simp only [takeExact, List.length_cons, List.length_nil, show ¬ (11 < 9) by decide, ↓reduceIte,
                 List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
                 hRunRaw, bind, Except.bind, pure, Except.pure]
    have hExp1 : decodeExport [0x09, 0x72, 0x75, 0x6E, 0x5F, 0x73, 0x6C, 0x69, 0x63, 0x65, 0x00, 0x00] =
        .ok ({ name := "run_slice", desc := .func 0 }, []) := by
      unfold decodeExport
      rw [hNameRun]
      simp only [bind, Except.bind]
      rw [show decodeU32Leb [0x00] = .ok (0, []) from decodeU32Leb_encodeU32Leb 0 (by decide) _]
      rfl
    have he7 : decodeVec decodeExport [0x01, 0x09, 0x72, 0x75, 0x6E, 0x5F, 0x73, 0x6C, 0x69, 0x63, 0x65, 0x00, 0x00] =
        .ok ([{ name := "run_slice", desc := .func 0 }], []) := by
      unfold decodeVec
      rw [show decodeU32Leb [0x01, 0x09, 0x72, 0x75, 0x6E, 0x5F, 0x73, 0x6C, 0x69, 0x63, 0x65, 0x00, 0x00] =
            .ok (1, [0x09, 0x72, 0x75, 0x6E, 0x5F, 0x73, 0x6C, 0x69, 0x63, 0x65, 0x00, 0x00]) from
            decodeU32Leb_encodeU32Leb 1 (by decide) _]
      simp only [bind, Except.bind, decodeVecN, hExp1, pure, Except.pure]
    simp only [hcls7, show ¬ (7 ≤ 3) by decide, ↓reduceIte, hu7, htk7, he7,
               Except.mapError, bind, Except.bind, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true]
    -- Step 5: Code section hits forbidden atomic opcode `0xFE` -> `.error (.simd (.base .atomicsForbidden))`!
    dsimp only [sec10]
    conv => lhs; unfold decodeSectionsL3
    have hcls10 : classifyL3Sec 0x0A = .codeSec := by decide
    have hu10 : decodeU32Leb [0x0B, 0x01, 0x09, 0x00, 0x41, 0x00, 0xFE, 0x10, 0x02, 0x00, 0xAD, 0x0B] =
        .ok (11, [0x01, 0x09, 0x00, 0x41, 0x00, 0xFE, 0x10, 0x02, 0x00, 0xAD, 0x0B]) :=
      decodeU32Leb_encodeU32Leb 11 (by decide) _
    have htk10 : takeExact 11 [0x01, 0x09, 0x00, 0x41, 0x00, 0xFE, 0x10, 0x02, 0x00, 0xAD, 0x0B] =
        .ok ([0x01, 0x09, 0x00, 0x41, 0x00, 0xFE, 0x10, 0x02, 0x00, 0xAD, 0x0B], []) := by
      simp [takeExact]
    have hbody10 : decodeVecSimd decodeFuncBodySimd
        [0x01, 0x09, 0x00, 0x41, 0x00, 0xFE, 0x10, 0x02, 0x00, 0xAD, 0x0B] =
        .error (.base .atomicsForbidden) :=
      isDecodeSimdErr_eq (by decide +kernel)
    simp only [hcls10, show ¬ (10 ≤ 7) by decide, ↓reduceIte, hu10, htk10, hbody10,
               Except.mapError, bind, Except.bind]
  exact ⟨hdec, by rw [hdec]; decide⟩

/-- **Negative 5 (`neg_l3_modules_rejected_by_private_profiles`)**:
    BOTH `matrixL3ScalarMod` and `matrixL3SimdMod` (and any `mkMatrixL3*Mod pages` for
    `1 ≤ pages ≤ MAX_L3_PAGES`) are strictly rejected by private `Wasm.decodeModule` and
    `WasmSimd.decodeSimdModule`! -/
theorem neg_l3_modules_rejected_by_private_profiles (pages : Nat)
    (h1 : 1 ≤ pages) (hmax : pages ≤ MAX_L3_PAGES) :
    ¬ (decodeModule (encodeSharedRegionModule (mkMatrixL3ScalarMod pages))).isOk = true ∧
    ¬ (decodeSimdModule (encodeSharedRegionModule (mkMatrixL3ScalarMod pages))).isOk = true ∧
    ¬ (decodeModule (encodeSharedRegionModule (mkMatrixL3SimdMod pages))).isOk = true ∧
    ¬ (decodeSimdModule (encodeSharedRegionModule (mkMatrixL3SimdMod pages))).isOk = true := by
  have hSc := matrixL3ScalarMod_decode_validate_and_private_reject pages h1 hmax
  have hSi := matrixL3SimdMod_decode_validate_and_private_reject pages h1 hmax
  exact ⟨by simp [hSc.2.2.2.1], by simp [hSc.2.2.2.2], by simp [hSi.2.2.2.1], by simp [hSi.2.2.2.2]⟩

end CasSeed.Wasm.SharedRegionsMatrix
