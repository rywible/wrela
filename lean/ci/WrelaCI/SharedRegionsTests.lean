/-
  WrelaCI.SharedRegionsTests: Machine-checked positive & negative verification suite
  for Tier 0B Level 3 `shared_regions` Wasm semantics
  (`WrelaTargets.Isa.WasmSharedRegions`).

  Covers every positive and negative acceptance criterion:
  Positive:
  1. Valid Level 3 shared-memory `wasm_int` scalar AND `wasm_simd128` vector
     feature-mask matrix worker modules (`run_slice`) decoded & validated via
     `decodeSharedRegionModule` + `validateSharedRegionModule` (including the
     frozen 75 MiB = 1200-page limit!), while STRICTLY REJECTED by private
     `Wasm.decodeModule` and `WasmSimd.decodeSimdModule`!
  2. Concrete valid `L3RegionLayout` for `W = 2` and `W = 4` workers over an odd
     `3 × 5` matrix (triggering both 4-wide SIMD vector path + 1-row scalar tail
     AND an empty surplus worker partition `worker 3` for `W = 4`!), proved:
     - `L3LayoutValid`
     - `WorkerAccessSafe` on LIVE observed execution traces (scalar AND SIMD!)
     - `l3_input_immutability`
     - `l3_worker_noninterference`
     - `l3_schedule_independence` (permuted worker orders)
     - `l3_interleaved_schedule_independence` (fine-grained round-robin interleaving)
     - `l3_join_equiv_private_copy` AND exact equality with `featureMaskMatrixRef`!
  3. Separation-logic ownership bridge (`l3Layout_sepStar_ownership`) and valid
     quiescent `publishIfCommitted` + `retireAndScrub` lifecycle transitions.

  Negative (`¬ ...` refutations — all 9 required checks):
  1. `neg_store_to_input`: writing 1 byte into `inputRegion` violates `WorkerAccessSafe`.
  2. `neg_aliasing_output_scratch`: overlapping `outputRegion i` and `scratchRegion i`
     violates `L3LayoutValid`.
  3. `neg_peer_read`: worker `0` reading 1 byte of worker `1`'s `outputRegion 1`
     violates `WorkerAccessSafe`.
  4. `neg_cross_boundary_simd_tail`: 16-byte `v128.store` starting at `outEnd - 8`
     (spilling 8 bytes past `outputRegion i`) violates `WorkerAccessSafe`.
  5. `neg_integer_wrap_region`: 32-bit wrapping `base + len` fails exact `Nat` `L3LayoutValid`.
  6. `neg_two_writers_packed_byte`: two workers sharing 1 packed boundary byte violates `L3LayoutValid`.
  7. `neg_incomplete_output_no_publish`: missing/failed worker completion fails `publishIfCommitted`.
  8. `neg_stale_generation_rejected`: stale-generation completion rejected by `recordCompletion`
     and fails `publishIfCommitted`.
  9. `neg_guest_atomic_and_relaxed_rejected`: guest `0xFE` atomics (`memory.atomic.wait32`/
     `notify`/`i32.atomic.load`), relaxed SIMD (`0xFD 0x100`), `memory.grow` (`0x40`),
     `minPages ≠ maxPages`, non-shared memory import, extra/non-memory/wrong-name imports,
     internal memory section (section 5), start section (section 8), active data segment
     (section 11), table section (section 4) / `call_indirect`, floats / float SIMD, and
     `v128` in exported function signatures are ALL strictly rejected!

  Soundness discipline:
  - ZERO `sorry`, ZERO custom axioms (strictly `{propext, Quot.sound, Classical.choice}`),
    ZERO `native_decide` / `bv_decide`.
-/

import WrelaTargets.Isa.WasmSharedRegions

set_option maxRecDepth 16384
set_option maxHeartbeats 1600000

namespace WrelaCI.SharedRegionsTests

open WrelaCore.Core.RelationsAndOwnership
open WrelaTargets.Isa.Wasm
open WrelaTargets.Isa.WasmSimd
open WrelaTargets.Isa.WasmSharedRegions

/-! ============================================================================
    1. Valid Level 3 Scalar (`wasm_int`) & SIMD (`wasm_simd128`) Worker Modules
    ============================================================================ -/

/-- Shared host-ABI signature of `run_slice`:
    `(avail_ptr, req_ptr, out_base, scratch_ptr, h_start, h_end, num_rows : i32) -> i64`.
    Strictly scalar on the host ABI (`isHostAbiScalar = true`). -/
def runSliceFuncType : FuncTypeSimd :=
  { params  := [.i32, .i32, .i32, .i32, .i32, .i32, .i32]
    results := [.i64] }

/-- Scalar (`wasm_int`) Level 3 feature-mask matrix worker body:
    Params:
      0 = avail_ptr, 1 = req_ptr, 2 = out_base, 3 = scratch_ptr,
      4 = h_start, 5 = h_end, 6 = num_rows
    Locals:
      7 = h (i32), 8 = j (i32), 9 = avail (i32), 10 = req (i32),
      11 = m (i32), 12 = row_out (i32), 13 = row_cnt (i32), 14 = total (i64) -/
def l3ScalarWorkerBody : FuncBodySimd :=
  { locals := [{ count := 7, ty := .i32 }, { count := 1, ty := .i64 }]
    body :=
      [ .i64_const 0#64, .local_set 14
      , .local_get 4, .local_set 7
      , .block .empty
          [ .loop .empty
              [ .local_get 7, .local_get 5, .i32_ge_u, .br_if 1
              -- avail = i32.load(avail_ptr + (h << 2))
              , .local_get 0, .local_get 7, .i32_const 2#32, .i32_shl, .i32_add
              , .i32_load { align := 2, offset := 0 }, .local_set 9
              -- row_out = out_base + h * num_rows
              , .local_get 2, .local_get 7, .local_get 6, .i32_mul, .i32_add, .local_set 12
              , .i32_const 0#32, .local_set 13
              , .i32_const 0#32, .local_set 8
              , .block .empty
                  [ .loop .empty
                      [ .local_get 8, .local_get 6, .i32_ge_u, .br_if 1
                      -- req = i32.load(req_ptr + (j << 2))
                      , .local_get 1, .local_get 8, .i32_const 2#32, .i32_shl, .i32_add
                      , .i32_load { align := 2, offset := 0 }, .local_set 10
                      -- m = ((req & avail) == req)
                      , .local_get 10, .local_get 9, .i32_and, .local_get 10, .i32_eq, .local_set 11
                      -- i32.store8(row_out + j, m)
                      , .local_get 12, .local_get 8, .i32_add, .local_get 11
                      , .i32_store8 { align := 0, offset := 0 }
                      -- row_cnt += m; j += 1
                      , .local_get 13, .local_get 11, .i32_add, .local_set 13
                      , .local_get 8, .i32_const 1#32, .i32_add, .local_set 8
                      , .br 0 ] ]
              -- i32.store(scratch_ptr + ((h - h_start) << 2), row_cnt)
              , .local_get 3, .local_get 7, .local_get 4, .i32_sub
              , .i32_const 2#32, .i32_shl, .i32_add
              , .local_get 13, .i32_store { align := 2, offset := 0 }
              -- total += extend_u(row_cnt); h += 1
              , .local_get 14, .local_get 13, .i64_extend_i32_u, .i64_add, .local_set 14
              , .local_get 7, .i32_const 1#32, .i32_add, .local_set 7
              , .br 0 ] ]
      , .local_get 14 ] }

/-- Valid Level 3 scalar (`wasm_int`) matrix worker module for `pages` shared pages. -/
def mkL3ScalarMatrixWorkerMod (pages : Nat) : SharedRegionModule :=
  { types        := [runSliceFuncType]
    sharedImport := mkL3SharedImport pages
    funcs        := [0]
    exports      := [{ name := "run_slice", desc := .func 0 }]
    codes        := [l3ScalarWorkerBody] }

def l3ScalarMatrixWorkerMod : SharedRegionModule := mkL3ScalarMatrixWorkerMod 1
def l3ScalarMatrixWorkerMod1200 : SharedRegionModule := mkL3ScalarMatrixWorkerMod 1200

/-- SIMD (`wasm_simd128`) Level 3 feature-mask matrix worker body:
    Uses integer SIMD (`i64x2.splat`, `v128.load`, `v128.and`, `i32x4.eq`,
    `i32x4.extract_lane 0..3`) for 4-wide main loop + scalar remainder tail!
    Params:
      0 = avail_ptr, 1 = req_ptr, 2 = out_base, 3 = scratch_ptr,
      4 = h_start, 5 = h_end, 6 = num_rows
    Locals:
      7 = h (i32), 8 = j (i32), 9 = avail (i32), 10 = req (i32),
      11 = m0 (i32), 12 = m1 (i32), 13 = m2 (i32), 14 = m3 (i32),
      15 = row_out (i32), 16 = row_cnt (i32),
      17 = avail64 (i64), 18 = total (i64),
      19 = vavail (v128), 20 = vreq (v128), 21 = veq (v128) -/
def l3SimdWorkerBody : FuncBodySimd :=
  { locals := [{ count := 10, ty := .i32 }, { count := 2, ty := .i64 }, { count := 3, ty := .v128 }]
    body :=
      [ .i64_const 0#64, .local_set 18
      , .local_get 4, .local_set 7
      , .block .empty
          [ .loop .empty
              [ .local_get 7, .local_get 5, .i32_ge_u, .br_if 1
              -- avail = i32.load(avail_ptr + (h << 2))
              , .local_get 0, .local_get 7, .i32_const 2#32, .i32_shl, .i32_add
              , .i32_load { align := 2, offset := 0 }, .local_set 9
              -- avail64 = (u64(avail) << 32) | u64(avail); vavail = i64x2.splat(avail64)
              , .local_get 9, .i64_extend_i32_u, .i64_const 32#64, .i64_shl
              , .local_get 9, .i64_extend_i32_u, .i64_or, .local_set 17
              , .local_get 17, .i64x2_splat, .local_set 19
              -- row_out = out_base + h * num_rows
              , .local_get 2, .local_get 7, .local_get 6, .i32_mul, .i32_add, .local_set 15
              , .i32_const 0#32, .local_set 16
              , .i32_const 0#32, .local_set 8
              -- Vectorized main loop: 4 u32 masks per 16-byte v128.load
              , .block .empty
                  [ .loop .empty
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
                      , .br 0 ] ]
              -- Scalar remainder tail (0..3 rows, strictly in-bounds)
              , .block .empty
                  [ .loop .empty
                      [ .local_get 8, .local_get 6, .i32_ge_u, .br_if 1
                      , .local_get 1, .local_get 8, .i32_const 2#32, .i32_shl, .i32_add
                      , .i32_load { align := 2, offset := 0 }, .local_set 10
                      , .local_get 10, .local_get 9, .i32_and, .local_get 10, .i32_eq, .local_set 11
                      , .local_get 15, .local_get 8, .i32_add, .local_get 11, .i32_store8 { align := 0, offset := 0 }
                      , .local_get 16, .local_get 11, .i32_add, .local_set 16
                      , .local_get 8, .i32_const 1#32, .i32_add, .local_set 8
                      , .br 0 ] ]
              -- i32.store(scratch_ptr + ((h - h_start) << 2), row_cnt)
              , .local_get 3, .local_get 7, .local_get 4, .i32_sub
              , .i32_const 2#32, .i32_shl, .i32_add
              , .local_get 16, .i32_store { align := 2, offset := 0 }
              -- total += extend_u(row_cnt); h += 1
              , .local_get 18, .local_get 16, .i64_extend_i32_u, .i64_add, .local_set 18
              , .local_get 7, .i32_const 1#32, .i32_add, .local_set 7
              , .br 0 ] ]
      , .local_get 18 ] }

/-- Valid Level 3 SIMD (`wasm_simd128`) matrix worker module for `pages` shared pages. -/
def mkL3SimdMatrixWorkerMod (pages : Nat) : SharedRegionModule :=
  { types        := [runSliceFuncType]
    sharedImport := mkL3SharedImport pages
    funcs        := [0]
    exports      := [{ name := "run_slice", desc := .func 0 }]
    codes        := [l3SimdWorkerBody] }

def l3SimdMatrixWorkerMod : SharedRegionModule := mkL3SimdMatrixWorkerMod 1
def l3SimdMatrixWorkerMod1200 : SharedRegionModule := mkL3SimdMatrixWorkerMod 1200

private theorem fromUTF8?_toByteArray (s : String) :
    String.fromUTF8? s.toByteArray = some s := by
  simp only [String.fromUTF8?, s.isValidUTF8, dite_true, String.fromUTF8]

private theorem fromUTF8?_bytes (bs : List UInt8) (s : String)
    (h : ByteArray.mk bs.toArray = s.toByteArray) :
    String.fromUTF8? (ByteArray.mk bs.toArray) = some s := by
  rw [h]; exact fromUTF8?_toByteArray s

private theorem fromUTF8?_env :
    String.fromUTF8? { data := #[101, 110, 118] } = some "env" :=
  fromUTF8?_bytes [101, 110, 118] "env" rfl

private theorem fromUTF8?_memory :
    String.fromUTF8? { data := #[109, 101, 109, 111, 114, 121] } = some "memory" :=
  fromUTF8?_bytes [109, 101, 109, 111, 114, 121] "memory" rfl

private theorem fromUTF8?_run_slice :
    String.fromUTF8? { data := #[114, 117, 110, 95, 115, 108, 105, 99, 101] } = some "run_slice" :=
  fromUTF8?_bytes [114, 117, 110, 95, 115, 108, 105, 99, 101] "run_slice" rfl

private theorem fromUTF8?_wasi :
    String.fromUTF8? { data := #[119, 97, 115, 105, 95, 115, 110, 97, 112, 115, 104, 111, 116,
                                  95, 112, 114, 101, 118, 105, 101, 119, 49] } =
      some "wasi_snapshot_preview1" :=
  fromUTF8?_bytes
    [119, 97, 115, 105, 95, 115, 110, 97, 112, 115, 104, 111, 116,
     95, 112, 114, 101, 118, 105, 101, 119, 49] "wasi_snapshot_preview1" rfl

private theorem toUTF8_list_env : "env".toUTF8.toList = [101, 110, 118] := by decide +kernel
private theorem toUTF8_list_memory : "memory".toUTF8.toList = [109, 101, 109, 111, 114, 121] := by decide +kernel
private theorem toUTF8_list_run_slice :
    "run_slice".toUTF8.toList = [114, 117, 110, 95, 115, 108, 105, 99, 101] := by decide +kernel

/-- Pure ASCII name encoder for constructing malformed negative binary payloads. -/
def encodeAsciiName (s : String) : List UInt8 :=
  let bs := s.toList.map (fun c => UInt8.ofNat c.toNat)
  encodeU32Leb bs.length ++ bs

def encodeSharedMemImportAscii (imp : SharedMemImport) : List UInt8 :=
  encodeAsciiName imp.modName ++ encodeAsciiName imp.fieldName ++ [0x02] ++
    encodeSharedMemLimits imp.limits

private theorem mkL3WorkerMod_encodable (body : FuncBodySimd) (hbody : body.Encodable)
    (pages : Nat) (hpos : 1 ≤ pages) (hmax : pages ≤ MAX_L3_PAGES)
    (himpLen : (encodeVec encodeSharedMemImport [mkL3SharedImport pages]).length < 2 ^ 32)
    (hcSecLen : (encodeVec encodeFuncBodySimd [body]).length < 2 ^ 32) :
    ({ types        := [runSliceFuncType]
       sharedImport := mkL3SharedImport pages
       funcs        := [0]
       exports      := [{ name := "run_slice", desc := .func 0 }]
       codes        := [body] } : SharedRegionModule).Encodable := by
  dsimp only [SharedRegionModule.Encodable, mkL3SharedImport, L3_IMPORT_MOD_NAME, L3_IMPORT_FIELD_NAME]
  refine ⟨rfl, rfl, by rw [toUTF8_list_env]; decide, by rw [toUTF8_list_env]; exact fromUTF8?_env,
          by rw [toUTF8_list_memory]; decide, by rw [toUTF8_list_memory]; exact fromUTF8?_memory,
          rfl, hpos, hmax, himpLen,
          by decide, ?_, by decide,
          by decide, ?_, by decide,
          by decide, ?_, by decide +kernel,
          by simp, ?_, hcSecLen⟩
  · intro ft hft; simp only [List.mem_cons, List.not_mem_nil, or_false] at hft; subst hft; decide
  · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; subst hf; decide
  · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; subst he
    exact ⟨by rw [toUTF8_list_run_slice]; decide, by decide,
           by rw [toUTF8_list_run_slice]; exact fromUTF8?_run_slice⟩
  · intro fb hfb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hfb; subst hfb; exact hbody

/-- Positive 1A: Valid Level 3 scalar AND SIMD modules (both 1-page and 1200-page / 75 MiB!)
    decode & validate cleanly via `decodeSharedRegionModule` + `validateSharedRegionModule`,
    while being STRICTLY REJECTED by private `WrelaTargets.Isa.Wasm.decodeModule` and
    `WrelaTargets.Isa.WasmSimd.decodeSimdModule`! -/
theorem pos_l3_scalar_and_simd_decode_validate_and_private_reject :
    l3ScalarMatrixWorkerMod.isScalarOnly = true ∧
    l3SimdMatrixWorkerMod.isScalarOnly = false ∧
    decodeSharedRegionModule (encodeSharedRegionModule l3ScalarMatrixWorkerMod) = .ok l3ScalarMatrixWorkerMod ∧
    validateSharedRegionModule l3ScalarMatrixWorkerMod = .ok { mod := l3ScalarMatrixWorkerMod } ∧
    (WrelaTargets.Isa.Wasm.decodeModule (encodeSharedRegionModule l3ScalarMatrixWorkerMod)).isOk = false ∧
    (WrelaTargets.Isa.WasmSimd.decodeSimdModule (encodeSharedRegionModule l3ScalarMatrixWorkerMod)).isOk = false ∧
    decodeSharedRegionModule (encodeSharedRegionModule l3SimdMatrixWorkerMod) = .ok l3SimdMatrixWorkerMod ∧
    validateSharedRegionModule l3SimdMatrixWorkerMod = .ok { mod := l3SimdMatrixWorkerMod } ∧
    (WrelaTargets.Isa.Wasm.decodeModule (encodeSharedRegionModule l3SimdMatrixWorkerMod)).isOk = false ∧
    (WrelaTargets.Isa.WasmSimd.decodeSimdModule (encodeSharedRegionModule l3SimdMatrixWorkerMod)).isOk = false ∧
    decodeSharedRegionModule (encodeSharedRegionModule l3ScalarMatrixWorkerMod1200) = .ok l3ScalarMatrixWorkerMod1200 ∧
    validateSharedRegionModule l3ScalarMatrixWorkerMod1200 = .ok { mod := l3ScalarMatrixWorkerMod1200 } ∧
    decodeSharedRegionModule (encodeSharedRegionModule l3SimdMatrixWorkerMod1200) = .ok l3SimdMatrixWorkerMod1200 ∧
    validateSharedRegionModule l3SimdMatrixWorkerMod1200 = .ok { mod := l3SimdMatrixWorkerMod1200 } := by
  have hEncScBody : l3ScalarWorkerBody.Encodable := by
    refine ⟨by decide, ?_, ?_, by decide⟩
    · intro g hg; simp only [l3ScalarWorkerBody, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl <;> decide
    · unfold l3ScalarWorkerBody; simp [InstrsSimdEncodable, InstrSimd.Encodable]
  have hEncSimdBody : l3SimdWorkerBody.Encodable := by
    refine ⟨by decide, ?_, ?_, by decide⟩
    · intro g hg; simp only [l3SimdWorkerBody, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl <;> decide
    · unfold l3SimdWorkerBody; simp [InstrsSimdEncodable, InstrSimd.Encodable]
  have h1 : decodeSharedRegionModule (encodeSharedRegionModule l3ScalarMatrixWorkerMod) =
      .ok l3ScalarMatrixWorkerMod :=
    decodeSharedRegionModule_encodeSharedRegionModule l3ScalarMatrixWorkerMod
      (mkL3WorkerMod_encodable l3ScalarWorkerBody hEncScBody 1 (by decide) (by decide)
        (by decide +kernel) (by decide))
  have h2 : decodeSharedRegionModule (encodeSharedRegionModule l3SimdMatrixWorkerMod) =
      .ok l3SimdMatrixWorkerMod :=
    decodeSharedRegionModule_encodeSharedRegionModule l3SimdMatrixWorkerMod
      (mkL3WorkerMod_encodable l3SimdWorkerBody hEncSimdBody 1 (by decide) (by decide)
        (by decide +kernel) (by decide))
  have h3 : decodeSharedRegionModule (encodeSharedRegionModule l3ScalarMatrixWorkerMod1200) =
      .ok l3ScalarMatrixWorkerMod1200 :=
    decodeSharedRegionModule_encodeSharedRegionModule l3ScalarMatrixWorkerMod1200
      (mkL3WorkerMod_encodable l3ScalarWorkerBody hEncScBody 1200 (by decide) (by decide)
        (by decide +kernel) (by decide))
  have h4 : decodeSharedRegionModule (encodeSharedRegionModule l3SimdMatrixWorkerMod1200) =
      .ok l3SimdMatrixWorkerMod1200 :=
    decodeSharedRegionModule_encodeSharedRegionModule l3SimdMatrixWorkerMod1200
      (mkL3WorkerMod_encodable l3SimdWorkerBody hEncSimdBody 1200 (by decide) (by decide)
        (by decide +kernel) (by decide))
  have hp1 := private_profile_rejects_shared_import.1 _ _ h1
  have hp2 := private_profile_rejects_shared_import.1 _ _ h2
  exact ⟨rfl, rfl, h1, rfl, hp1.1, hp1.2, h2, rfl, hp2.1, hp2.2, h3, rfl, h4, rfl⟩

/-! ============================================================================
    2. Concrete Valid `L3RegionLayout` for `W = 2` and `W = 4` (Odd `3 × 5` Matrix
       + Empty Surplus Worker) with Live Scalar & SIMD Execution Proofs
    ============================================================================ -/

/-- Concrete odd-dimension feature-mask matrix: `H = 3` hosts × `J = 5` catalog rows.
    `J = 5` exercises BOTH the 4-wide SIMD vector path (`v128.load` on `j = 0..3`)
    AND the 1-row scalar remainder tail (`j = 4`)! -/
def testHosts : List (BitVec 32) :=
  [0x0000000F#32, 0x00000005#32, 0xFFFFFFFF#32]

def testCatalog : List (BitVec 32) :=
  [0x00000001#32, 0x00000003#32, 0x00000005#32, 0x00000010#32, 0x00000000#32]

/-- Write a list of little-endian `u32` words into a `WasmMem` starting at `base`. -/
def writeU32List (mem : WasmMem) (base : Nat) : List (BitVec 32) → WasmMem
  | [] => mem
  | x :: xs =>
    match mem.storeBytesNat base 4 x.toNat with
    | .ok mem' => writeU32List mem' (base + 4) xs
    | .error _ => mem

/-- Frozen initial shared memory (`pages = 1`, compact 64-byte literal backing inside `[0, 65536)`):
    - `avail_ptr = 0` (`3 × 4 = 12` bytes: `[0, 12)` = `[0x0000000F, 0x00000005, 0xFFFFFFFF]` LE)
    - `req_ptr = 12` (`5 × 4 = 20` bytes: `[12, 32)` = `[1, 3, 5, 16, 0]` LE)
    - `inputRegion = [0, 32)`
    - `out_base = 32` (`3 × 5 = 15` bytes: `[32, 47)`)
    - `scratch_base = 48` (`3 × 4 = 12` bytes: `[48, 60)`) -/
def testInitMem : WasmMem :=
  { pages := 1
    bytes := #[
      -- avail[0..2] (bytes 0..11)
      0x0F, 0x00, 0x00, 0x00,
      0x05, 0x00, 0x00, 0x00,
      0xFF, 0xFF, 0xFF, 0xFF,
      -- req[0..4] (bytes 12..31)
      0x01, 0x00, 0x00, 0x00,
      0x03, 0x00, 0x00, 0x00,
      0x05, 0x00, 0x00, 0x00,
      0x10, 0x00, 0x00, 0x00,
      0x00, 0x00, 0x00, 0x00,
      -- outputRegion [32, 47) + pad byte 47 (bytes 32..47)
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      -- scratchRegion [48, 60) + pad [60, 64) (bytes 48..63)
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0
    ] }

/-- Concrete `W = 2` layout over the odd `3 × 5` matrix:
    - Worker 0: hosts `[0, 2)` → `O_0 = [32, 42)`, `S_0 = [48, 56)`
    - Worker 1: hosts `[2, 3)` → `O_1 = [42, 47)`, `S_1 = [56, 60)` -/
def layoutW2 : L3RegionLayout 2 :=
  { pages         := 1
    inputRegion   := { base := 0, len := 32 }
    outputRegion  := fun i => match i.val with
      | 0 => { base := 32, len := 10 }
      | _ => { base := 42, len := 5 }
    scratchRegion := fun i => match i.val with
      | 0 => { base := 48, len := 8 }
      | _ => { base := 56, len := 4 } }

def rowStartW2 : Fin 2 → Nat := fun i => match i.val with | 0 => 0 | _ => 2
def rowEndW2   : Fin 2 → Nat := fun i => match i.val with | 0 => 2 | _ => 3

/-- Concrete `W = 4` layout over the odd `3 × 5` matrix WITH an empty surplus worker (`i = 3`):
    - Worker 0: hosts `[0, 1)` → `O_0 = [32, 37)`, `S_0 = [48, 52)`
    - Worker 1: hosts `[1, 2)` → `O_1 = [37, 42)`, `S_1 = [52, 56)`
    - Worker 2: hosts `[2, 3)` → `O_2 = [42, 47)`, `S_2 = [56, 60)`
    - Worker 3: hosts `[3, 3)` (EMPTY surplus partition!) → `O_3 = [47, 47)`, `S_3 = [60, 60)` -/
def layoutW4 : L3RegionLayout 4 :=
  { pages         := 1
    inputRegion   := { base := 0, len := 32 }
    outputRegion  := fun i => match i.val with
      | 0 => { base := 32, len := 5 }
      | 1 => { base := 37, len := 5 }
      | 2 => { base := 42, len := 5 }
      | _ => { base := 47, len := 0 }
    scratchRegion := fun i => match i.val with
      | 0 => { base := 48, len := 4 }
      | 1 => { base := 52, len := 4 }
      | 2 => { base := 56, len := 4 }
      | _ => { base := 60, len := 0 } }

def rowStartW4 : Fin 4 → Nat := fun i => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | _ => 3
def rowEndW4   : Fin 4 → Nat := fun i => match i.val with | 0 => 1 | 1 => 2 | 2 => 3 | _ => 3

def mkSliceArgs (scratchPtr hStart hEnd : Nat) : List Val :=
  [ .i32 0#32
  , .i32 12#32
  , .i32 32#32
  , .i32 (BitVec.ofNat 32 scratchPtr)
  , .i32 (BitVec.ofNat 32 hStart)
  , .i32 (BitVec.ofNat 32 hEnd)
  , .i32 5#32 ]

def jobsW2 (m : SharedRegionModule) : Fin 2 → L3WorkerJob := fun i =>
  { mod   := m
    entry := "run_slice"
    args  := mkSliceArgs (layoutW2.scratchRegion i).base (rowStartW2 i) (rowEndW2 i)
    fuel  := 450 }

def jobsW4 (m : SharedRegionModule) : Fin 4 → L3WorkerJob := fun i =>
  { mod   := m
    entry := "run_slice"
    args  := mkSliceArgs (layoutW4.scratchRegion i).base (rowStartW4 i) (rowEndW4 i)
    fuel  := 250 }

theorem pos_layoutW2_valid : L3LayoutValid layoutW2 :=
  (checkL3LayoutValid_iff layoutW2).mp rfl

theorem pos_layoutW4_valid : L3LayoutValid layoutW4 :=
  (checkL3LayoutValid_iff layoutW4).mp rfl

theorem pos_w2_scalar_access_safe :
    ∀ i : Fin 2,
      WorkerAccessSafe layoutW2 i
        (outcomeObs (execL3WorkerObs (jobsW2 l3ScalarMatrixWorkerMod i).mod
          (jobsW2 l3ScalarMatrixWorkerMod i).entry (jobsW2 l3ScalarMatrixWorkerMod i).args
          testInitMem (jobsW2 l3ScalarMatrixWorkerMod i).fuel)) := by
  intro ⟨v, hv⟩
  match v with
  | 0 =>
    have h : (⟨0, hv⟩ : Fin 2) = ⟨0, by decide⟩ := rfl
    rw [h]; exact (checkWorkerAccessSafe_iff layoutW2 ⟨0, by decide⟩ _).mp (by decide +kernel)
  | 1 =>
    have h : (⟨1, hv⟩ : Fin 2) = ⟨1, by decide⟩ := rfl
    rw [h]; exact (checkWorkerAccessSafe_iff layoutW2 ⟨1, by decide⟩ _).mp (by decide +kernel)
  | _ + 2 => omega

theorem pos_w2_simd_access_safe :
    ∀ i : Fin 2,
      WorkerAccessSafe layoutW2 i
        (outcomeObs (execL3WorkerObs (jobsW2 l3SimdMatrixWorkerMod i).mod
          (jobsW2 l3SimdMatrixWorkerMod i).entry (jobsW2 l3SimdMatrixWorkerMod i).args
          testInitMem (jobsW2 l3SimdMatrixWorkerMod i).fuel)) := by
  intro ⟨v, hv⟩
  match v with
  | 0 =>
    have h : (⟨0, hv⟩ : Fin 2) = ⟨0, by decide⟩ := rfl
    rw [h]; exact (checkWorkerAccessSafe_iff layoutW2 ⟨0, by decide⟩ _).mp (by decide +kernel)
  | 1 =>
    have h : (⟨1, hv⟩ : Fin 2) = ⟨1, by decide⟩ := rfl
    rw [h]; exact (checkWorkerAccessSafe_iff layoutW2 ⟨1, by decide⟩ _).mp (by decide +kernel)
  | _ + 2 => omega

theorem pos_w4_simd_access_safe :
    ∀ i : Fin 4,
      WorkerAccessSafe layoutW4 i
        (outcomeObs (execL3WorkerObs (jobsW4 l3SimdMatrixWorkerMod i).mod
          (jobsW4 l3SimdMatrixWorkerMod i).entry (jobsW4 l3SimdMatrixWorkerMod i).args
          testInitMem (jobsW4 l3SimdMatrixWorkerMod i).fuel)) := by
  intro ⟨v, hv⟩
  match v with
  | 0 =>
    have h : (⟨0, hv⟩ : Fin 4) = ⟨0, by decide⟩ := rfl
    rw [h]; exact (checkWorkerAccessSafe_iff layoutW4 ⟨0, by decide⟩ _).mp (by decide +kernel)
  | 1 =>
    have h : (⟨1, hv⟩ : Fin 4) = ⟨1, by decide⟩ := rfl
    rw [h]; exact (checkWorkerAccessSafe_iff layoutW4 ⟨1, by decide⟩ _).mp (by decide +kernel)
  | 2 =>
    have h : (⟨2, hv⟩ : Fin 4) = ⟨2, by decide⟩ := rfl
    rw [h]; exact (checkWorkerAccessSafe_iff layoutW4 ⟨2, by decide⟩ _).mp (by decide +kernel)
  | 3 =>
    have h : (⟨3, hv⟩ : Fin 4) = ⟨3, by decide⟩ := rfl
    rw [h]; exact (checkWorkerAccessSafe_iff layoutW4 ⟨3, by decide⟩ _).mp (by decide +kernel)
  | _ + 4 => omega

/-- Verify the SIMD worker actually executes 16-byte `v128.load` (`memLoad16`) in the hot path! -/
theorem pos_simd_worker_executes_v128_load :
    (outcomeObs (execL3WorkerObs l3SimdMatrixWorkerMod "run_slice"
      (mkSliceArgs 48 0 2) testInitMem 450)).any
      (fun ev => match ev with | .memLoad16 _ => true | _ => false) = true := by decide +kernel

/-- Positive 2A (`W = 2`, scalar & SIMD):
    Schedule independence (`[0, 1]` vs `[1, 0]` AND arbitrary interleaved schedules) +
    join equivalence to isolated private copies + exact match with serial `featureMaskMatrixRef`! -/
theorem pos_w2_schedule_indep_and_join_equiv :
    let jS := jobsW2 l3ScalarMatrixWorkerMod
    let jV := jobsW2 l3SimdMatrixWorkerMod
    let ord01 : List (Fin 2) := [⟨0, by decide⟩, ⟨1, by decide⟩]
    let ord10 : List (Fin 2) := [⟨1, by decide⟩, ⟨0, by decide⟩]
    runWorkersSequential jS testInitMem ord01 = runWorkersSequential jS testInitMem ord10 ∧
    runWorkersSequential jV testInitMem ord01 = runWorkersSequential jV testInitMem ord10 ∧
    (∀ sched, (∀ i : Fin 2, schedSteps sched i = (jS i).fuel) →
      gatherOutputs (runConcurrent jS (L3ConcurrentState.init jS testInitMem) sched).sharedMem layoutW2 =
        featureMaskMatrixRef testHosts testCatalog ∧
      gatherOutputs (runConcurrent jS (L3ConcurrentState.init jS testInitMem) sched).sharedMem layoutW2 =
        gatherPrivateCopyOutputs layoutW2 jS testInitMem) ∧
    (∀ sched, (∀ i : Fin 2, schedSteps sched i = (jV i).fuel) →
      gatherOutputs (runConcurrent jV (L3ConcurrentState.init jV testInitMem) sched).sharedMem layoutW2 =
        featureMaskMatrixRef testHosts testCatalog ∧
      gatherOutputs (runConcurrent jV (L3ConcurrentState.init jV testInitMem) sched).sharedMem layoutW2 =
        gatherPrivateCopyOutputs layoutW2 jV testInitMem) := by
  have hpart : ValidHostPartition 2 testHosts.length rowStartW2 rowEndW2 := rfl
  have hsliceS : ∀ i : Fin 2,
      readRegionBytes
        (outcomeMem (execL3WorkerObs (jobsW2 l3ScalarMatrixWorkerMod i).mod
          (jobsW2 l3ScalarMatrixWorkerMod i).entry (jobsW2 l3ScalarMatrixWorkerMod i).args
          testInitMem (jobsW2 l3ScalarMatrixWorkerMod i).fuel))
        (layoutW2.outputRegion i) =
      ((List.range (rowEndW2 i - rowStartW2 i)).map (fun k => rowStartW2 i + k)).flatMap
        (fun h => match testHosts[h]? with | some av => featureMaskRowRef av testCatalog | none => []) := by
    intro ⟨v, hv⟩
    match v with
    | 0 => have h : (⟨0, hv⟩ : Fin 2) = ⟨0, by decide⟩ := rfl; rw [h]; decide +kernel
    | 1 => have h : (⟨1, hv⟩ : Fin 2) = ⟨1, by decide⟩ := rfl; rw [h]; decide +kernel
    | _ + 2 => omega
  have hsliceV : ∀ i : Fin 2,
      readRegionBytes
        (outcomeMem (execL3WorkerObs (jobsW2 l3SimdMatrixWorkerMod i).mod
          (jobsW2 l3SimdMatrixWorkerMod i).entry (jobsW2 l3SimdMatrixWorkerMod i).args
          testInitMem (jobsW2 l3SimdMatrixWorkerMod i).fuel))
        (layoutW2.outputRegion i) =
      ((List.range (rowEndW2 i - rowStartW2 i)).map (fun k => rowStartW2 i + k)).flatMap
        (fun h => match testHosts[h]? with | some av => featureMaskRowRef av testCatalog | none => []) := by
    intro ⟨v, hv⟩
    match v with
    | 0 => have h : (⟨0, hv⟩ : Fin 2) = ⟨0, by decide⟩ := rfl; rw [h]; decide +kernel
    | 1 => have h : (⟨1, hv⟩ : Fin 2) = ⟨1, by decide⟩ := rfl; rw [h]; decide +kernel
    | _ + 2 => omega
  have hcov01 : ∀ i : Fin 2, i ∈ ([⟨0, by decide⟩, ⟨1, by decide⟩] : List (Fin 2)) := by
    intro ⟨v, hv⟩
    match v with
    | 0 => exact List.Mem.head _
    | 1 => exact List.Mem.tail _ (List.Mem.head _)
    | _ + 2 => omega
  have hcov10 : ∀ i : Fin 2, i ∈ ([⟨1, by decide⟩, ⟨0, by decide⟩] : List (Fin 2)) := by
    intro ⟨v, hv⟩
    match v with
    | 0 => exact List.Mem.tail _ (List.Mem.head _)
    | 1 => exact List.Mem.head _
    | _ + 2 => omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact l3_schedule_independence layoutW2 pos_layoutW2_valid (jobsW2 l3ScalarMatrixWorkerMod)
      testInitMem pos_w2_scalar_access_safe _ _ (by decide) (by decide) hcov01 hcov10
  · exact l3_schedule_independence layoutW2 pos_layoutW2_valid (jobsW2 l3SimdMatrixWorkerMod)
      testInitMem pos_w2_simd_access_safe _ _ (by decide) (by decide) hcov01 hcov10
  · intro sched hdone
    exact ⟨l3_join_matches_matrix_ref layoutW2 pos_layoutW2_valid (jobsW2 l3ScalarMatrixWorkerMod)
             testInitMem testHosts testCatalog rowStartW2 rowEndW2 hpart
             pos_w2_scalar_access_safe hsliceS sched hdone,
           l3_join_equiv_private_copy layoutW2 pos_layoutW2_valid (jobsW2 l3ScalarMatrixWorkerMod)
             testInitMem pos_w2_scalar_access_safe sched hdone⟩
  · intro sched hdone
    exact ⟨l3_join_matches_matrix_ref layoutW2 pos_layoutW2_valid (jobsW2 l3SimdMatrixWorkerMod)
             testInitMem testHosts testCatalog rowStartW2 rowEndW2 hpart
             pos_w2_simd_access_safe hsliceV sched hdone,
           l3_join_equiv_private_copy layoutW2 pos_layoutW2_valid (jobsW2 l3SimdMatrixWorkerMod)
             testInitMem pos_w2_simd_access_safe sched hdone⟩

/-- Positive 2B (`W = 4`, odd `3 × 5` matrix WITH empty surplus worker `3`, SIMD):
    Schedule independence (`[0, 1, 2, 3]` vs `[3, 1, 2, 0]` AND arbitrary interleaved schedules) +
    input immutability + join equivalence to private copies + exact serial matrix reference! -/
theorem pos_w4_odd_and_surplus_worker_join_equiv :
    let jV := jobsW4 l3SimdMatrixWorkerMod
    let ordA : List (Fin 4) := [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩]
    let ordB : List (Fin 4) := [⟨3, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩]
    runWorkersSequential jV testInitMem ordA = runWorkersSequential jV testInitMem ordB ∧
    (∀ sched, (∀ i : Fin 4, schedSteps sched i = (jV i).fuel) →
      MemAgreeOn (fun addr => layoutW4.inputRegion.contains addr)
        (runConcurrent jV (L3ConcurrentState.init jV testInitMem) sched).sharedMem testInitMem ∧
      gatherOutputs (runConcurrent jV (L3ConcurrentState.init jV testInitMem) sched).sharedMem layoutW4 =
        featureMaskMatrixRef testHosts testCatalog ∧
      gatherOutputs (runConcurrent jV (L3ConcurrentState.init jV testInitMem) sched).sharedMem layoutW4 =
        gatherPrivateCopyOutputs layoutW4 jV testInitMem) := by
  have hpart : ValidHostPartition 4 testHosts.length rowStartW4 rowEndW4 := rfl
  have hsliceV : ∀ i : Fin 4,
      readRegionBytes
        (outcomeMem (execL3WorkerObs (jobsW4 l3SimdMatrixWorkerMod i).mod
          (jobsW4 l3SimdMatrixWorkerMod i).entry (jobsW4 l3SimdMatrixWorkerMod i).args
          testInitMem (jobsW4 l3SimdMatrixWorkerMod i).fuel))
        (layoutW4.outputRegion i) =
      ((List.range (rowEndW4 i - rowStartW4 i)).map (fun k => rowStartW4 i + k)).flatMap
        (fun h => match testHosts[h]? with | some av => featureMaskRowRef av testCatalog | none => []) := by
    intro ⟨v, hv⟩
    match v with
    | 0 => have h : (⟨0, hv⟩ : Fin 4) = ⟨0, by decide⟩ := rfl; rw [h]; decide +kernel
    | 1 => have h : (⟨1, hv⟩ : Fin 4) = ⟨1, by decide⟩ := rfl; rw [h]; decide +kernel
    | 2 => have h : (⟨2, hv⟩ : Fin 4) = ⟨2, by decide⟩ := rfl; rw [h]; decide +kernel
    | 3 => have h : (⟨3, hv⟩ : Fin 4) = ⟨3, by decide⟩ := rfl; rw [h]; decide +kernel
    | _ + 4 => omega
  have hcovA : ∀ i : Fin 4, i ∈ ([⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩] : List (Fin 4)) := by
    intro ⟨v, hv⟩
    match v with
    | 0 => exact List.Mem.head _
    | 1 => exact List.Mem.tail _ (List.Mem.head _)
    | 2 => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
    | 3 => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
    | _ + 4 => omega
  have hcovB : ∀ i : Fin 4, i ∈ ([⟨3, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩] : List (Fin 4)) := by
    intro ⟨v, hv⟩
    match v with
    | 3 => exact List.Mem.head _
    | 1 => exact List.Mem.tail _ (List.Mem.head _)
    | 2 => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
    | 0 => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
    | _ + 4 => omega
  refine ⟨?_, ?_⟩
  · exact l3_schedule_independence layoutW4 pos_layoutW4_valid (jobsW4 l3SimdMatrixWorkerMod)
      testInitMem pos_w4_simd_access_safe _ _ (by decide) (by decide) hcovA hcovB
  · intro sched hdone
    refine ⟨l3_input_immutability layoutW4 pos_layoutW4_valid (jobsW4 l3SimdMatrixWorkerMod)
              testInitMem pos_w4_simd_access_safe sched (fun i => by rw [hdone i]; exact Nat.le_refl _),
            l3_join_matches_matrix_ref layoutW4 pos_layoutW4_valid (jobsW4 l3SimdMatrixWorkerMod)
              testInitMem testHosts testCatalog rowStartW4 rowEndW4 hpart
              pos_w4_simd_access_safe hsliceV sched hdone,
            l3_join_equiv_private_copy layoutW4 pos_layoutW4_valid (jobsW4 l3SimdMatrixWorkerMod)
              testInitMem pos_w4_simd_access_safe sched hdone⟩

/-! ============================================================================
    3. All 9 Mandatory Negative Refutations (`¬ ...`)
    ============================================================================ -/

/-- Helper to build a single-function `SharedRegionModule` with 0 params -> 0 results. -/
def mkProbeL3Mod (body : List InstrSimd) : SharedRegionModule :=
  { types        := [{ params := [], results := [] }]
    sharedImport := mkL3SharedImport 1
    funcs        := [0]
    exports      := [{ name := "probe", desc := .func 0 }]
    codes        := [{ locals := [], body := body }] }

/-- **Negative 1 (`neg_store_to_input`)**:
    A rogue worker executing `i32.store8` (1 byte) into `inputRegion` (`ea = 0`)
    STRICTLY VIOLATES `WorkerAccessSafe`! -/
def rogueStoreToInputMod : SharedRegionModule :=
  mkProbeL3Mod [.i32_const 0#32, .i32_const 0xFF#32, .i32_store8 { align := 0, offset := 0 }]

theorem neg_store_to_input :
    ¬ WorkerAccessSafe layoutW2 ⟨0, by decide⟩
        (outcomeObs (execL3WorkerObs rogueStoreToInputMod "probe" [] testInitMem 20)) := by
  intro hsafe
  have hchk : checkWorkerAccessSafe layoutW2 ⟨0, by decide⟩
      (outcomeObs (execL3WorkerObs rogueStoreToInputMod "probe" [] testInitMem 20)) = true :=
    (checkWorkerAccessSafe_iff _ _ _).mpr hsafe
  have hfalse : checkWorkerAccessSafe layoutW2 ⟨0, by decide⟩
      (outcomeObs (execL3WorkerObs rogueStoreToInputMod "probe" [] testInitMem 20)) = false := by decide +kernel
  rw [hfalse] at hchk; cases hchk

/-- **Negative 2 (`neg_aliasing_output_scratch`)**:
    Overlapping `outputRegion 0 = [32, 42)` and `scratchRegion 0 = [38, 46)`
    STRICTLY VIOLATES `L3LayoutValid`! -/
def aliasingOutScratchLayout : L3RegionLayout 2 :=
  { pages         := 1
    inputRegion   := { base := 0, len := 32 }
    outputRegion  := fun i => match i.val with
      | 0 => { base := 32, len := 10 }
      | _ => { base := 48, len := 5 }
    scratchRegion := fun i => match i.val with
      | 0 => { base := 38, len := 8 }  -- overlaps `outputRegion 0` on [38, 42)!
      | _ => { base := 56, len := 4 } }

theorem neg_aliasing_output_scratch : ¬ L3LayoutValid aliasingOutScratchLayout := by
  intro hv
  exact hv.outDisjScratch ⟨0, by decide⟩ 38 ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩

/-- **Negative 3 (`neg_peer_read`)**:
    Worker `0` reading 1 byte of worker `1`'s `outputRegion 1` (`ea = 42`)
    STRICTLY VIOLATES `WorkerAccessSafe` (even after worker `1` finishes)! -/
def roguePeerReadMod : SharedRegionModule :=
  mkProbeL3Mod [.i32_const 42#32, .i32_load8_u { align := 0, offset := 0 }, .drop]

theorem neg_peer_read :
    ¬ WorkerAccessSafe layoutW2 ⟨0, by decide⟩
        (outcomeObs (execL3WorkerObs roguePeerReadMod "probe" [] testInitMem 20)) := by
  intro hsafe
  have hchk : checkWorkerAccessSafe layoutW2 ⟨0, by decide⟩
      (outcomeObs (execL3WorkerObs roguePeerReadMod "probe" [] testInitMem 20)) = true :=
    (checkWorkerAccessSafe_iff _ _ _).mpr hsafe
  have hfalse : checkWorkerAccessSafe layoutW2 ⟨0, by decide⟩
      (outcomeObs (execL3WorkerObs roguePeerReadMod "probe" [] testInitMem 20)) = false := by decide +kernel
  rw [hfalse] at hchk; cases hchk

/-- **Negative 4 (`neg_cross_boundary_simd_tail`)**:
    A 16-byte `v128.store` starting at `outEnd - 8 = 42 - 8 = 34` (touching `[34, 50)`,
    spilling 8 bytes past `outputRegion 0 = [32, 42)` into worker `1`'s `outputRegion 1`!)
    STRICTLY VIOLATES `WorkerAccessSafe`! -/
def rogueCrossBoundarySimdTailMod : SharedRegionModule :=
  mkProbeL3Mod [.i32_const 34#32, .v128_const 0x112233445566778899AABBCCDDEEFF00#128,
                .v128_store { align := 0, offset := 0 }]

theorem neg_cross_boundary_simd_tail :
    ¬ WorkerAccessSafe layoutW2 ⟨0, by decide⟩
        (outcomeObs (execL3WorkerObs rogueCrossBoundarySimdTailMod "probe" [] testInitMem 20)) := by
  intro hsafe
  have hchk : checkWorkerAccessSafe layoutW2 ⟨0, by decide⟩
      (outcomeObs (execL3WorkerObs rogueCrossBoundarySimdTailMod "probe" [] testInitMem 20)) = true :=
    (checkWorkerAccessSafe_iff _ _ _).mpr hsafe
  have hfalse : checkWorkerAccessSafe layoutW2 ⟨0, by decide⟩
      (outcomeObs (execL3WorkerObs rogueCrossBoundarySimdTailMod "probe" [] testInitMem 20)) = false := by decide +kernel
  rw [hfalse] at hchk; cases hchk

/-- **Negative 5 (`neg_integer_wrap_region`)**:
    A 32-bit wrapping region `base = 0xFFFFFFF0`, `len = 32` wraps modulo `2^32` to `16 ≤ 65536`,
    yet FAILS exact `Nat` `L3LayoutValid` (`base + len = 4294967312 > 65536`)! -/
def wrapRegionLayout : L3RegionLayout 1 :=
  { pages         := 1
    inputRegion   := { base := 0, len := 36 }
    outputRegion  := fun _ => { base := 0xFFFFFFF0, len := 32 }
    scratchRegion := fun _ => { base := 128, len := 4 } }

theorem neg_integer_wrap_region :
    ((0xFFFFFFF0 + 32) % (2 ^ 32) ≤ wrapRegionLayout.memBytes) ∧
    ¬ L3LayoutValid wrapRegionLayout := by
  refine ⟨by decide, fun hv => ?_⟩
  have hb := hv.outputInBounds ⟨0, by decide⟩
  dsimp only [ByteRegion.inBounds, L3RegionLayout.memBytes, wrapRegionLayout, WASM_PAGE_SIZE] at hb
  omega

/-- **Negative 6 (`neg_two_writers_packed_byte`)**:
    Two workers sharing a single packed boundary byte (`outputRegion 0 = [32, 37)`,
    `outputRegion 1 = [36, 41)` sharing byte `36`!) STRICTLY VIOLATES `L3LayoutValid`! -/
def packedByteOverlapLayout : L3RegionLayout 2 :=
  { pages         := 1
    inputRegion   := { base := 0, len := 32 }
    outputRegion  := fun i => match i.val with
      | 0 => { base := 32, len := 5 }  -- [32, 37)
      | _ => { base := 36, len := 5 }  -- [36, 41) shares byte 36!
    scratchRegion := fun i => match i.val with
      | 0 => { base := 48, len := 4 }
      | _ => { base := 52, len := 4 } }

theorem neg_two_writers_packed_byte : ¬ L3LayoutValid packedByteOverlapLayout := by
  intro hv
  have hd := hv.peerOutDisjOut ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
  exact hd 36 ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩

/-- **Negative 7 (`neg_incomplete_output_no_publish`)**:
    Missing, active, trapped, cancelled, timed-out, or validation-failed worker status
    UNCONDITIONALLY FAILS `publishIfCommitted` (`= none`, ZERO partial publication)! -/
def mkHostStateW2 (gen : Nat) (s0 s1 : WorkerExecStatus) : L3HostState 2 :=
  { generation     := gen
    layout         := layoutW2
    layoutVerified := true
    inputFrozen    := true
    mem            := testInitMem
    workerStatus   := fun i => match i.val with | 0 => s0 | _ => s1
    retired        := false
    quarantined    := false }

theorem neg_incomplete_output_no_publish :
    publishIfCommitted (mkHostStateW2 101 (.completed 101) .pending) = none ∧
    publishIfCommitted (mkHostStateW2 101 (.completed 101) .active) = none ∧
    publishIfCommitted (mkHostStateW2 101 (.completed 101) (.trapped .unreachable)) = none ∧
    publishIfCommitted (mkHostStateW2 101 (.completed 101) .cancelled) = none ∧
    publishIfCommitted (mkHostStateW2 101 (.completed 101) .timedOut) = none ∧
    publishIfCommitted (mkHostStateW2 101 (.completed 101) .validationFailed) = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact l3_lifecycle_retire_and_no_partial_publish.1 _ ⟨1, by decide⟩ (by decide)

/-- **Negative 8 (`neg_stale_generation_rejected`)**:
    A worker completion carrying stale generation `100` when active generation is `101`
    is REJECTED by `recordCompletion` AND fails `publishIfCommitted` (`= none`); and
    after `retireAndScrub`, generation advances to `102` and all backing bytes are `0`! -/
theorem neg_stale_generation_rejected :
    let stLive := mkHostStateW2 101 (.completed 101) .active
    let stAfterStale := recordCompletion stLive ⟨1, by decide⟩ 100
    let stStaleStatus := mkHostStateW2 101 (.completed 101) (.completed 100)
    stAfterStale.workerStatus ⟨1, by decide⟩ = .active ∧
    publishIfCommitted stAfterStale = none ∧
    publishIfCommitted stStaleStatus = none ∧
    (retireAndScrub (mkHostStateW2 101 .cancelled .cancelled)).generation = 102 ∧
    publishIfCommitted (retireAndScrub (mkHostStateW2 101 .cancelled .cancelled)) = none ∧
    (∀ addr, (retireAndScrub (mkHostStateW2 101 .cancelled .cancelled)).mem.bytes.getD addr 0 = 0) := by
  have hstaleEq : recordCompletion (mkHostStateW2 101 (.completed 101) .active) ⟨1, by decide⟩ 100 =
      mkHostStateW2 101 (.completed 101) .active :=
    l3_lifecycle_retire_and_no_partial_publish.2.2.1 _ ⟨1, by decide⟩ 100 (by decide)
  have hret := l3_lifecycle_retire_and_no_partial_publish.2.2.2.1
    (mkHostStateW2 101 .cancelled .cancelled) rfl
  refine ⟨?_, ?_, ?_, hret.1, hret.2.2.1, hret.2.2.2⟩
  · rw [hstaleEq]; rfl
  · rw [hstaleEq]
    exact l3_lifecycle_retire_and_no_partial_publish.1 _ ⟨1, by decide⟩ (by decide)
  · exact l3_lifecycle_retire_and_no_partial_publish.1 _ ⟨1, by decide⟩ (by decide)

/-- Helper: wrap a single raw code body payload inside a valid Level 3 module envelope
    (type `() -> ()`, valid `env.memory 1 1 shared`, func 0, code section with `rawBody`). -/
def mkRawCodeL3Bytes (rawInstrBytes : List UInt8) : List UInt8 :=
  let bodyPayload := [0x00] ++ rawInstrBytes ++ [0x0B]
  let bodyEntry := encodeU32Leb bodyPayload.length ++ bodyPayload
  WASM_MAGIC ++ WASM_VERSION ++
    encodeSection 1 (encodeVec encodeFuncTypeSimd [{ params := [], results := [] }]) ++
    encodeSection 2 (encodeVec encodeSharedMemImportAscii [mkL3SharedImport 1]) ++
    encodeSection 3 (encodeVec encodeU32Leb [0]) ++
    encodeSection 10 (encodeU32Leb 1 ++ bodyEntry)

private local instance instDecidableEqExcept {ε α : Type} [DecidableEq ε] [DecidableEq α] :
    DecidableEq (Except ε α)
  | .ok a, .ok b =>
    if h : a = b then isTrue (congrArg Except.ok h) else isFalse (fun he => by cases he; exact h rfl)
  | .error a, .error b =>
    if h : a = b then isTrue (congrArg Except.error h) else isFalse (fun he => by cases he; exact h rfl)
  | .ok _, .error _ => isFalse (fun h => by cases h)
  | .error _, .ok _ => isFalse (fun h => by cases h)

private theorem decodeName_env (rest : List UInt8) :
    decodeName (3 :: 101 :: 110 :: 118 :: rest) = .ok ("env", rest) := by
  unfold decodeName
  rw [show decodeU32Leb (3 :: 101 :: 110 :: 118 :: rest) = .ok (3, 101 :: 110 :: 118 :: rest) from
        decodeU32Leb_encodeU32Leb 3 (by decide) _]
  simp only [takeExact, List.length_cons, show ¬ (rest.length + 1 + 1 + 1 < 3) by omega,
             ↓reduceIte, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
             fromUTF8?_env, bind, Except.bind, pure, Except.pure]

private theorem decodeName_memory (rest : List UInt8) :
    decodeName (6 :: 109 :: 101 :: 109 :: 111 :: 114 :: 121 :: rest) = .ok ("memory", rest) := by
  unfold decodeName
  rw [show decodeU32Leb (6 :: 109 :: 101 :: 109 :: 111 :: 114 :: 121 :: rest) =
        .ok (6, 109 :: 101 :: 109 :: 111 :: 114 :: 121 :: rest) from
        decodeU32Leb_encodeU32Leb 6 (by decide) _]
  simp only [takeExact, List.length_cons, show ¬ (rest.length + 1 + 1 + 1 + 1 + 1 + 1 < 6) by omega,
             ↓reduceIte, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
             fromUTF8?_memory, bind, Except.bind, pure, Except.pure]

private theorem decodeName_wasi (rest : List UInt8) :
    decodeName (22 :: 119 :: 97 :: 115 :: 105 :: 95 :: 115 :: 110 :: 97 :: 112 :: 115 :: 104 ::
                111 :: 116 :: 95 :: 112 :: 114 :: 101 :: 118 :: 105 :: 101 :: 119 :: 49 :: rest) =
      .ok ("wasi_snapshot_preview1", rest) := by
  unfold decodeName
  rw [show decodeU32Leb (22 :: 119 :: 97 :: 115 :: 105 :: 95 :: 115 :: 110 :: 97 :: 112 :: 115 :: 104 ::
        111 :: 116 :: 95 :: 112 :: 114 :: 101 :: 118 :: 105 :: 101 :: 119 :: 49 :: rest) =
        .ok (22, 119 :: 97 :: 115 :: 105 :: 95 :: 115 :: 110 :: 97 :: 112 :: 115 :: 104 ::
                 111 :: 116 :: 95 :: 112 :: 114 :: 101 :: 118 :: 105 :: 101 :: 119 :: 49 :: rest) from
        decodeU32Leb_encodeU32Leb 22 (by decide) _]
  simp only [takeExact, List.length_cons,
             show ¬ (rest.length + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 +
                     1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 < 22) by omega,
             ↓reduceIte, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
             fromUTF8?_wasi, bind, Except.bind, pure, Except.pure]

private def isDecodeSimdErr {α : Type} (r : Except DecodeSimdErr α) (e : DecodeSimdErr) : Bool :=
  match r with
  | .error e' => decide (e' = e)
  | .ok _     => false

private theorem isDecodeSimdErr_eq {α : Type} {r : Except DecodeSimdErr α} {e : DecodeSimdErr}
    (h : isDecodeSimdErr r e = true) : r = .error e := by
  cases r with
  | ok _ => cases h
  | error e' => simpa [isDecodeSimdErr] using h

/-- Helper: reduce `decodeSharedRegionModule` on `mkRawCodeL3Bytes raw` cleanly across
    the valid type/import/func prefix directly to `decodeFuncBodySimd` on the raw code body! -/
private theorem decode_mkRawCodeL3Bytes_err (raw : List UInt8) (err : DecodeSimdErr)
    (hlen2 : (encodeU32Leb 1 ++ (encodeU32Leb ([0x00] ++ raw ++ [0x0B]).length ++
      ([0x00] ++ raw ++ [0x0B]))).length < 2 ^ 32)
    (herr : decodeFuncBodySimd (encodeU32Leb ([0x00] ++ raw ++ [0x0B]).length ++
      ([0x00] ++ raw ++ [0x0B])) = .error err) :
    decodeSharedRegionModule (mkRawCodeL3Bytes raw) = .error (.simd err) := by
  let bodyPayload : List UInt8 := [0x00] ++ raw ++ [0x0B]
  let bodyEntry : List UInt8 := encodeU32Leb bodyPayload.length ++ bodyPayload
  let sec10Payload : List UInt8 := encodeU32Leb 1 ++ bodyEntry
  let sec10Bytes : List UInt8 := 0x0A :: (encodeU32Leb sec10Payload.length ++ sec10Payload)
  let sec3Bytes : List UInt8 := 0x03 :: 0x02 :: 0x01 :: 0x00 :: sec10Bytes
  let sec2Bytes : List UInt8 :=
    0x02 :: 0x10 :: 0x01 :: 0x03 :: 101 :: 110 :: 118 :: 0x06 :: 109 :: 101 :: 109 :: 111 :: 114 :: 121 ::
    0x02 :: 0x03 :: 0x01 :: 0x01 :: sec3Bytes
  let sec1Bytes : List UInt8 := 0x01 :: 0x04 :: 0x01 :: 0x60 :: 0x00 :: 0x00 :: sec2Bytes
  have hprefix : mkRawCodeL3Bytes raw =
      [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00] ++ sec1Bytes := by
    unfold mkRawCodeL3Bytes
    simp only [sec1Bytes, sec2Bytes, sec3Bytes, sec10Bytes, sec10Payload, bodyEntry, bodyPayload,
               WASM_MAGIC, WASM_VERSION, encodeSection, encodeVec, mkL3SharedImport,
               encodeU32Leb, encodeU32LebGo, List.append_assoc, List.cons_append, List.nil_append]
    rfl
  rw [hprefix]
  unfold decodeSharedRegionModule
  simp only [List.cons_append, List.nil_append]
  change decodeSectionsL3 6 0 {} sec1Bytes = .error (.simd err)
  -- Step 1: Type section
  dsimp only [sec1Bytes]
  conv => lhs; unfold decodeSectionsL3
  have hu1 : decodeU32Leb (0x04 :: 0x01 :: 0x60 :: 0x00 :: 0x00 :: sec2Bytes) =
      .ok (4, 0x01 :: 0x60 :: 0x00 :: 0x00 :: sec2Bytes) :=
    decodeU32Leb_encodeU32Leb 4 (by decide) _
  have htk1 : takeExact 4 (0x01 :: 0x60 :: 0x00 :: 0x00 :: sec2Bytes) =
      .ok ([0x01, 0x60, 0x00, 0x00], sec2Bytes) := by simp [takeExact]
  have ht1 : decodeVecSimd decodeFuncTypeSimd [0x01, 0x60, 0x00, 0x00] =
      .ok ([{ params := [], results := [] }], []) := by decide +kernel
  simp only [classifyL3Sec, show ¬ (1 ≤ 0) by decide, ↓reduceIte, hu1, htk1, ht1,
             Except.mapError, bind, Except.bind, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true]
  -- Step 2: Import section
  dsimp only [sec2Bytes]
  conv => lhs; unfold decodeSectionsL3
  have hu2 : decodeU32Leb (0x10 :: 0x01 :: 0x03 :: 101 :: 110 :: 118 :: 0x06 :: 109 :: 101 :: 109 :: 111 :: 114 :: 121 :: 0x02 :: 0x03 :: 0x01 :: 0x01 :: sec3Bytes) =
      .ok (16, 0x01 :: 0x03 :: 101 :: 110 :: 118 :: 0x06 :: 109 :: 101 :: 109 :: 111 :: 114 :: 121 :: 0x02 :: 0x03 :: 0x01 :: 0x01 :: sec3Bytes) :=
    decodeU32Leb_encodeU32Leb 16 (by decide) _
  have htk2 : takeExact 16 (0x01 :: 0x03 :: 101 :: 110 :: 118 :: 0x06 :: 109 :: 101 :: 109 :: 111 :: 114 :: 121 :: 0x02 :: 0x03 :: 0x01 :: 0x01 :: sec3Bytes) =
      .ok ([0x01, 0x03, 101, 110, 118, 0x06, 109, 101, 109, 111, 114, 121, 0x02, 0x03, 0x01, 0x01], sec3Bytes) := by
    simp [takeExact]
  have himp : decodeImportSecL3
      [0x01, 0x03, 101, 110, 118, 0x06, 109, 101, 109, 111, 114, 121, 0x02, 0x03, 0x01, 0x01] =
      .ok (mkL3SharedImport 1) := by
    unfold decodeImportSecL3 decodeSharedMemImport decodeSharedMemLimits mkL3SharedImport
    rw [show decodeU32Leb [0x01, 0x03, 101, 110, 118, 0x06, 109, 101, 109, 111, 114, 121, 0x02, 0x03, 0x01, 0x01] =
          .ok (1, [0x03, 101, 110, 118, 0x06, 109, 101, 109, 111, 114, 121, 0x02, 0x03, 0x01, 0x01]) by decide +kernel]
    simp only [Except.mapError, bind, Except.bind, decodeName_env, decodeName_memory]
    simp only [show (((0x03 : UInt8) &&& 0x04) != 0) = false by decide,
               show (((0x03 : UInt8) &&& 0x02) == 0) = false by decide,
               show (((0x03 : UInt8) &&& 0x01) == 0) = false by decide,
               show ((0x03 : UInt8) != 0x03) = false by decide,
               Bool.false_eq_true, ↓reduceIte]
    rw [show decodeU32Leb [0x01, 0x01] = .ok (1, [0x01]) by decide +kernel]
    dsimp only
    rw [show decodeU32Leb [0x01] = .ok (1, []) by decide +kernel]
    rfl
  simp only [classifyL3Sec, show ¬ (2 ≤ 1) by decide, ↓reduceIte, hu2, htk2, himp,
             Except.mapError, bind, Except.bind]
  -- Step 3: Func section
  dsimp only [sec3Bytes]
  conv => lhs; unfold decodeSectionsL3
  have hu3 : decodeU32Leb (0x02 :: 0x01 :: 0x00 :: sec10Bytes) =
      .ok (2, 0x01 :: 0x00 :: sec10Bytes) :=
    decodeU32Leb_encodeU32Leb 2 (by decide) _
  have htk3 : takeExact 2 (0x01 :: 0x00 :: sec10Bytes) = .ok ([0x01, 0x00], sec10Bytes) := by
    simp [takeExact]
  have hf3 : decodeVec decodeU32Leb [0x01, 0x00] = .ok ([0], []) := by decide +kernel
  simp only [classifyL3Sec, show ¬ (3 ≤ 2) by decide, ↓reduceIte, hu3, htk3, hf3,
             Except.mapError, bind, Except.bind, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true]
  -- Step 4: Code section
  dsimp only [sec10Bytes]
  conv => lhs; unfold decodeSectionsL3
  simp only [classifyL3Sec, show ¬ (10 ≤ 3) by decide, ↓reduceIte]
  rw [decodeU32Leb_encodeU32Leb _ hlen2]
  simp only [Except.mapError, bind, Except.bind]
  have htk4 : takeExact sec10Payload.length sec10Payload = .ok (sec10Payload, []) := by
    simp [takeExact]
  rw [htk4]
  dsimp only
  change (Except.mapError DecodeL3Err.simd (decodeVecSimd decodeFuncBodySimd (0x01 :: bodyEntry))) >>= _ = _
  unfold decodeVecSimd
  rw [show decodeU32Leb (0x01 :: bodyEntry) = .ok (1, bodyEntry) from
        decodeU32Leb_encodeU32Leb 1 (by decide) bodyEntry]
  simp only [Except.mapError, bind, Except.bind, decodeVecSimdN]
  rw [herr]

/-- Helper: reduce `decodeSharedRegionModule` on a section-2-only binary payload to `decodeImportSecL3`. -/
private theorem decode_sec2_only_err (payload : List UInt8) (err : DecodeL3Err)
    (hlen : payload.length < 2 ^ 32)
    (herr : decodeImportSecL3 payload = .error err) :
    decodeSharedRegionModule (WASM_MAGIC ++ WASM_VERSION ++ encodeSection 2 payload) = .error err := by
  unfold decodeSharedRegionModule encodeSection
  have hprefix : WASM_MAGIC ++ WASM_VERSION ++ ([2] ++ encodeU32Leb payload.length ++ payload) =
      0x00 :: 0x61 :: 0x73 :: 0x6D :: 0x01 :: 0x00 :: 0x00 :: 0x00 ::
      (2 :: (encodeU32Leb payload.length ++ payload)) := by
    simp [WASM_MAGIC, WASM_VERSION]
  rw [hprefix]
  have hlen8 : ¬ ((0x00 :: 0x61 :: 0x73 :: 0x6D :: 0x01 :: 0x00 :: 0x00 :: 0x00 ::
      (2 :: (encodeU32Leb payload.length ++ payload))).length < 8) := by simp
  simp only [hlen8, ↓reduceIte]
  change decodeSectionsL3 6 0 {} (2 :: (encodeU32Leb payload.length ++ payload)) = .error err
  conv => lhs; unfold decodeSectionsL3
  have hcl : classifyL3Sec 2 = .importSec := rfl
  simp only [hcl, show ¬ (2 ≤ 0) by decide, ↓reduceIte]
  rw [decodeU32Leb_encodeU32Leb _ hlen]
  simp only [Except.mapError, bind, Except.bind]
  have htk : takeExact payload.length payload = .ok (payload, []) := by simp [takeExact]
  rw [htk]
  simp only [herr]

/-- **Negative 9 (`neg_guest_atomic_and_relaxed_rejected`)**:
    End-to-end binary & validator rejection of EVERY forbidden guest feature:
    - Guest `0xFE` atomic opcodes (`memory.atomic.wait32` `0xFE 0x01`, `memory.atomic.notify`
      `0xFE 0x00`, `i32.atomic.load` `0xFE 0x10`)
    - Relaxed SIMD (`0xFD` + `subOp = 0x100` `i8x16.relaxed_swizzle`)
    - `memory.grow` (`0x40 0x00`)
    - Non-equal `minPages ≠ maxPages` (`initial = 1, maximum = 2`)
    - Non-shared memory import (`flags = 0x01`)
    - Extra import (`count = 2` in section 2) & non-memory function import (`kind = 0x00`)
    - Wrong import name (`"wasi_snapshot_preview1"."memory"`)
    - Internal memory section (section 5), start section (section 8), active data segment (section 11)
    - Table section (section 4) & `call_indirect` (`0x11`)
    - Scalar float (`0x43`) & float SIMD (`0xFD 0xE4`)
    - `v128` in exported function signature! -/
theorem neg_guest_atomic_and_relaxed_rejected :
    -- 1. Guest 0xFE atomics (`memory.atomic.notify`, `memory.atomic.wait32`, `i32.atomic.load`)
    decodeSharedRegionModule (mkRawCodeL3Bytes [0xFE, 0x00, 0x02, 0x00]) = .error (.simd (.base .atomicsForbidden)) ∧
    decodeSharedRegionModule (mkRawCodeL3Bytes [0xFE, 0x01, 0x02, 0x00]) = .error (.simd (.base .atomicsForbidden)) ∧
    decodeSharedRegionModule (mkRawCodeL3Bytes [0xFE, 0x10, 0x02, 0x00]) = .error (.simd (.base .atomicsForbidden)) ∧
    -- 2. Relaxed SIMD (`0xFD` + `0x100`)
    decodeSharedRegionModule (mkRawCodeL3Bytes ([0xFD] ++ encodeU32Leb 0x100)) = .error (.simd (.relaxedSimdForbidden 0x100)) ∧
    -- 3. `memory.grow` (`0x40`)
    decodeSharedRegionModule (mkRawCodeL3Bytes [0x40, 0x00]) = .error (.simd (.base .memoryGrowForbidden)) ∧
    -- 4. Non-equal `minPages != maxPages` (1 != 2)
    decodeSharedRegionModule
      (WASM_MAGIC ++ WASM_VERSION ++
        encodeSection 2 (encodeVec encodeSharedMemImportAscii
          [{ modName := "env", fieldName := "memory", limits := { minPages := 1, maxPages := 2 } }])) =
      .error (.unequalSharedMemLimits 1 2) ∧
    -- 5. Non-shared memory import (`flags = 0x01`)
    decodeSharedRegionModule
      (WASM_MAGIC ++ WASM_VERSION ++
        encodeSection 2 ([0x01] ++ encodeAsciiName "env" ++ encodeAsciiName "memory" ++ [0x02, 0x01, 0x01, 0x01])) =
      .error (.nonSharedMemoryImport 0x01) ∧
    -- 6. Extra import (`count = 2` in section 2)
    decodeSharedRegionModule
      (WASM_MAGIC ++ WASM_VERSION ++
        encodeSection 2 (encodeVec encodeSharedMemImportAscii [mkL3SharedImport 1, mkL3SharedImport 1])) =
      .error (.invalidImportCount 2) ∧
    -- 7. Function import (`kind = 0x00`, e.g. WASI/host callback)
    decodeSharedRegionModule
      (WASM_MAGIC ++ WASM_VERSION ++
        encodeSection 2 ([0x01] ++ encodeAsciiName "env" ++ encodeAsciiName "memory" ++ [0x00, 0x00])) =
      .error (.forbiddenImportKind 0x00) ∧
    -- 8. Wrong import name (`"wasi_snapshot_preview1"."memory"`)
    decodeSharedRegionModule
      (WASM_MAGIC ++ WASM_VERSION ++
        encodeSection 2 (encodeVec encodeSharedMemImportAscii
          [{ modName := "wasi_snapshot_preview1", fieldName := "memory",
             limits := { minPages := 1, maxPages := 1 } }])) =
      .error (.invalidImportName "wasi_snapshot_preview1" "memory") ∧
    -- 9. Internal memory section (section 5), start section (section 8), active data segment (section 11), table (section 4)
    decodeSharedRegionModule (WASM_MAGIC ++ WASM_VERSION ++ [0x05, 0x04, 0x01, 0x01, 0x01, 0x01]) =
      .error .forbiddenInternalMemorySection ∧
    decodeSharedRegionModule (WASM_MAGIC ++ WASM_VERSION ++ [0x08, 0x01, 0x00]) =
      .error (.simd (.base .forbiddenStartSection)) ∧
    decodeSharedRegionModule (WASM_MAGIC ++ WASM_VERSION ++ [0x0B, 0x01, 0x00]) =
      .error (.simd (.base .forbiddenDataSection)) ∧
    decodeSharedRegionModule (WASM_MAGIC ++ WASM_VERSION ++ [0x04, 0x01, 0x00]) =
      .error (.simd (.base .forbiddenTableSection)) ∧
    -- 10. `call_indirect`, scalar float, float SIMD
    decodeSharedRegionModule (mkRawCodeL3Bytes [0x11, 0x00, 0x00]) = .error (.simd (.base .callIndirectForbidden)) ∧
    decodeSharedRegionModule (mkRawCodeL3Bytes [0x43, 0x00, 0x00, 0x00, 0x00]) = .error (.simd (.base (.floatForbidden 0x43))) ∧
    decodeSharedRegionModule (mkRawCodeL3Bytes ([0xFD] ++ encodeU32Leb 0xE4)) = .error (.simd (.floatSimdForbidden 0xE4)) ∧
    -- 11. `v128` in exported function signature rejected by `validateSharedRegionModule`
    validateSharedRegionModule
      { types        := [{ params := [.v128], results := [] }]
        sharedImport := mkL3SharedImport 1
        funcs        := [0]
        exports      := [{ name := "bad_v128_entry", desc := .func 0 }]
        codes        := [{ locals := [], body := [] }] } =
      .error (.simd (.exportUsesV128 "bad_v128_entry")) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact decode_mkRawCodeL3Bytes_err _ _ (by decide) (isDecodeSimdErr_eq (by decide +kernel))
  · exact decode_mkRawCodeL3Bytes_err _ _ (by decide) (isDecodeSimdErr_eq (by decide +kernel))
  · exact decode_mkRawCodeL3Bytes_err _ _ (by decide) (isDecodeSimdErr_eq (by decide +kernel))
  · exact decode_mkRawCodeL3Bytes_err _ _ (by decide) (isDecodeSimdErr_eq (by decide +kernel))
  · exact decode_mkRawCodeL3Bytes_err _ _ (by decide) (isDecodeSimdErr_eq (by decide +kernel))
  · apply decode_sec2_only_err _ _ (by decide)
    have hb : encodeVec encodeSharedMemImportAscii
        [{ modName := "env", fieldName := "memory", limits := { minPages := 1, maxPages := 2 } }] =
        [1, 3, 101, 110, 118, 6, 109, 101, 109, 111, 114, 121, 2, 3, 1, 2] := by decide +kernel
    rw [hb]; unfold decodeImportSecL3 decodeSharedMemImport decodeSharedMemLimits
    rw [show decodeU32Leb [1, 3, 101, 110, 118, 6, 109, 101, 109, 111, 114, 121, 2, 3, 1, 2] =
          .ok (1, [3, 101, 110, 118, 6, 109, 101, 109, 111, 114, 121, 2, 3, 1, 2]) by decide +kernel]
    simp only [Except.mapError, bind, Except.bind, decodeName_env, decodeName_memory]
    simp only [show (((0x03 : UInt8) &&& 0x04) != 0) = false by decide,
               show (((0x03 : UInt8) &&& 0x02) == 0) = false by decide,
               show (((0x03 : UInt8) &&& 0x01) == 0) = false by decide,
               show ((0x03 : UInt8) != 0x03) = false by decide,
               Bool.false_eq_true, ↓reduceIte]
    rw [show decodeU32Leb [1, 2] = .ok (1, [2]) by decide +kernel]
    dsimp only
    rw [show decodeU32Leb [2] = .ok (2, []) by decide +kernel]
    rfl
  · apply decode_sec2_only_err _ _ (by decide)
    have hb : [0x01] ++ encodeAsciiName "env" ++ encodeAsciiName "memory" ++ [0x02, 0x01, 0x01, 0x01] =
        [1, 3, 101, 110, 118, 6, 109, 101, 109, 111, 114, 121, 2, 1, 1, 1] := by decide +kernel
    rw [hb]; unfold decodeImportSecL3 decodeSharedMemImport decodeSharedMemLimits
    rw [show decodeU32Leb [1, 3, 101, 110, 118, 6, 109, 101, 109, 111, 114, 121, 2, 1, 1, 1] =
          .ok (1, [3, 101, 110, 118, 6, 109, 101, 109, 111, 114, 121, 2, 1, 1, 1]) by decide +kernel]
    simp only [Except.mapError, bind, Except.bind, decodeName_env, decodeName_memory]
    rfl
  · apply decode_sec2_only_err _ _ (by decide)
    unfold decodeImportSecL3
    have hd : decodeU32Leb (encodeVec encodeSharedMemImportAscii [mkL3SharedImport 1, mkL3SharedImport 1]) =
        .ok (2, [3, 101, 110, 118, 6, 109, 101, 109, 111, 114, 121, 2, 3, 1, 1,
                 3, 101, 110, 118, 6, 109, 101, 109, 111, 114, 121, 2, 3, 1, 1]) := by decide +kernel
    rw [hd]; rfl
  · apply decode_sec2_only_err _ _ (by decide)
    have hb : [0x01] ++ encodeAsciiName "env" ++ encodeAsciiName "memory" ++ [0x00, 0x00] =
        [1, 3, 101, 110, 118, 6, 109, 101, 109, 111, 114, 121, 0, 0] := by decide +kernel
    rw [hb]; unfold decodeImportSecL3 decodeSharedMemImport
    rw [show decodeU32Leb [1, 3, 101, 110, 118, 6, 109, 101, 109, 111, 114, 121, 0, 0] =
          .ok (1, [3, 101, 110, 118, 6, 109, 101, 109, 111, 114, 121, 0, 0]) by decide +kernel]
    simp only [Except.mapError, bind, Except.bind, decodeName_env, decodeName_memory]
    rfl
  · apply decode_sec2_only_err _ _ (by decide)
    have hb : encodeVec encodeSharedMemImportAscii
        [{ modName := "wasi_snapshot_preview1", fieldName := "memory",
           limits := { minPages := 1, maxPages := 1 } }] =
        [1, 22, 119, 97, 115, 105, 95, 115, 110, 97, 112, 115, 104, 111, 116,
         95, 112, 114, 101, 118, 105, 101, 119, 49, 6, 109, 101, 109, 111, 114, 121, 2, 3, 1, 1] := by decide +kernel
    rw [hb]; unfold decodeImportSecL3 decodeSharedMemImport decodeSharedMemLimits
    rw [show decodeU32Leb [1, 22, 119, 97, 115, 105, 95, 115, 110, 97, 112, 115, 104, 111, 116,
         95, 112, 114, 101, 118, 105, 101, 119, 49, 6, 109, 101, 109, 111, 114, 121, 2, 3, 1, 1] =
          .ok (1, [22, 119, 97, 115, 105, 95, 115, 110, 97, 112, 115, 104, 111, 116,
         95, 112, 114, 101, 118, 105, 101, 119, 49, 6, 109, 101, 109, 111, 114, 121, 2, 3, 1, 1]) by decide +kernel]
    simp only [Except.mapError, bind, Except.bind, decodeName_wasi, decodeName_memory]
    simp only [show (((0x03 : UInt8) &&& 0x04) != 0) = false by decide,
               show (((0x03 : UInt8) &&& 0x02) == 0) = false by decide,
               show (((0x03 : UInt8) &&& 0x01) == 0) = false by decide,
               show ((0x03 : UInt8) != 0x03) = false by decide,
               Bool.false_eq_true, ↓reduceIte]
    rw [show decodeU32Leb [1, 1] = .ok (1, [1]) by decide +kernel]
    dsimp only
    rw [show decodeU32Leb [1] = .ok (1, []) by decide +kernel]
    rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact decode_mkRawCodeL3Bytes_err _ _ (by decide) (isDecodeSimdErr_eq (by decide +kernel))
  · exact decode_mkRawCodeL3Bytes_err _ _ (by decide) (isDecodeSimdErr_eq (by decide +kernel))
  · exact decode_mkRawCodeL3Bytes_err _ _ (by decide) (isDecodeSimdErr_eq (by decide +kernel))
  · rfl

/-! ============================================================================
    4. Master Shared-Regions Sanity Bundle (Wired into `WrelaCI.All`)
    ============================================================================ -/

def SharedRegionsSanityProp : Prop :=
  -- Core Tier 0B universal theorems
  (∀ m, m.Encodable →
    decodeSharedRegionModule (encodeSharedRegionModule m) = .ok m) ∧
  (∀ bs m, decodeSharedRegionModule bs = .ok m →
    (WrelaTargets.Isa.Wasm.decodeModule bs).isOk = false ∧
    (WrelaTargets.Isa.WasmSimd.decodeSimdModule bs).isOk = false) ∧
  (∀ {W : Nat} (L : L3RegionLayout W), checkL3LayoutValid L = true ↔ L3LayoutValid L) ∧
  (∀ {W : Nat} (mem : WasmMem) (L : L3RegionLayout W), L3LayoutValid L →
    ∀ i j : Fin W, i ≠ j → disjointMap (workerWriteHeap mem L i) (workerWriteHeap mem L j)) ∧
  (∀ {W : Nat} (L : L3RegionLayout W) (i : Fin W) (m : SharedRegionModule)
     (entry : String) (args : List Val) (mem1 mem2 : WasmMem) (fuel : Nat),
    MemAgreeOn (WorkerReadDomain L i) mem1 mem2 →
    WorkerAccessSafe L i (outcomeObs (execL3WorkerObs m entry args mem1 fuel)) →
    outcomeObs (execL3WorkerObs m entry args mem1 fuel) =
      outcomeObs (execL3WorkerObs m entry args mem2 fuel) ∧
    MemAgreeOn (fun addr => (L.outputRegion i).contains addr)
      (outcomeMem (execL3WorkerObs m entry args mem1 fuel))
      (outcomeMem (execL3WorkerObs m entry args mem2 fuel))) ∧
  -- Concrete positive suites (scalar & SIMD, W=2 & W=4 with odd dims & surplus worker)
  (decodeSharedRegionModule (encodeSharedRegionModule l3ScalarMatrixWorkerMod) = .ok l3ScalarMatrixWorkerMod ∧
   validateSharedRegionModule l3ScalarMatrixWorkerMod = .ok { mod := l3ScalarMatrixWorkerMod } ∧
   decodeSharedRegionModule (encodeSharedRegionModule l3SimdMatrixWorkerMod) = .ok l3SimdMatrixWorkerMod ∧
   validateSharedRegionModule l3SimdMatrixWorkerMod = .ok { mod := l3SimdMatrixWorkerMod } ∧
   L3LayoutValid layoutW2 ∧ L3LayoutValid layoutW4) ∧
  -- All 9 concrete negative refutations
  (¬ WorkerAccessSafe layoutW2 ⟨0, by decide⟩
      (outcomeObs (execL3WorkerObs rogueStoreToInputMod "probe" [] testInitMem 20)) ∧
   ¬ L3LayoutValid aliasingOutScratchLayout ∧
   ¬ WorkerAccessSafe layoutW2 ⟨0, by decide⟩
      (outcomeObs (execL3WorkerObs roguePeerReadMod "probe" [] testInitMem 20)) ∧
   ¬ WorkerAccessSafe layoutW2 ⟨0, by decide⟩
      (outcomeObs (execL3WorkerObs rogueCrossBoundarySimdTailMod "probe" [] testInitMem 20)) ∧
   ¬ L3LayoutValid wrapRegionLayout ∧
   ¬ L3LayoutValid packedByteOverlapLayout ∧
   publishIfCommitted (mkHostStateW2 101 (.completed 101) .pending) = none ∧
   publishIfCommitted (recordCompletion (mkHostStateW2 101 (.completed 101) .active) ⟨1, by decide⟩ 100) = none ∧
   decodeSharedRegionModule (mkRawCodeL3Bytes [0xFE, 0x01, 0x02, 0x00]) = .error (.simd (.base .atomicsForbidden)))

theorem shared_regions_sanity_check : SharedRegionsSanityProp :=
  ⟨ decodeSharedRegionModule_encodeSharedRegionModule
  , private_profile_rejects_shared_import.1
  , fun L => checkL3LayoutValid_iff L
  , fun mem L hv i j hij => ((l3Layout_sepStar_ownership mem L hv).2 i j hij).1
  , fun L i m entry args mem1 mem2 fuel hag hsafe =>
      let h := l3_worker_noninterference L i m entry args mem1 mem2 fuel hag hsafe
      ⟨h.2.1, h.2.2.2⟩
  , ⟨ pos_l3_scalar_and_simd_decode_validate_and_private_reject.2.2.1
    , pos_l3_scalar_and_simd_decode_validate_and_private_reject.2.2.2.1
    , pos_l3_scalar_and_simd_decode_validate_and_private_reject.2.2.2.2.2.2.1
    , pos_l3_scalar_and_simd_decode_validate_and_private_reject.2.2.2.2.2.2.2.1
    , pos_layoutW2_valid
    , pos_layoutW4_valid ⟩
  , ⟨ neg_store_to_input
    , neg_aliasing_output_scratch
    , neg_peer_read
    , neg_cross_boundary_simd_tail
    , neg_integer_wrap_region.2
    , neg_two_writers_packed_byte
    , neg_incomplete_output_no_publish.1
    , neg_stale_generation_rejected.2.1
    , neg_guest_atomic_and_relaxed_rejected.2.1 ⟩
  ⟩

end WrelaCI.SharedRegionsTests
