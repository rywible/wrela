/-
  FeatureMaskBatchSimdProof: Formal Zero-Sorry Proofs for Workload 2
  (Ordered `U32` Feature-Mask Batch: `(required[j] & available) == required[j]`)
  in BOTH `wasm_int` (scalar) and `wasm_simd128` (vector) profiles.

  Proves with ZERO `sorry`, ZERO custom `axiom`, ZERO `native_decide`,
  ZERO `bv_decide`, ZERO `unsafe`, ZERO `partial`, ZERO `implemented_by`,
  ZERO `Float`:
  1. Both `maskScalarMod : Wasm.WasmModule` and `maskSimdMod : WasmSimd.WasmSimdModule`
     are real binary-encodable modules that decode (`decodeModule_encodeModule` /
     `decodeSimdModule_encodeSimdModule`) and validate (`validateModule` /
     `validateSimdModule`) cleanly.
  2. `maskScalar_total_correct`: for EVERY valid length `n` (0, 1, 2, 3, 4, 5, 7,
     arbitrary `n` within disjoint linear memory bounds), `maskScalarMod` halts
     cleanly returning exact `featureMaskMatchCount req avail`, writing the EXACT
     stable ordered byte array `featureMaskBatchSpec req avail` at `[out_ptr, out_ptr + n)`,
     leaving ALL other bytes of memory unchanged, incurring ZERO OOB accesses,
     and satisfying `cost.total ≤ 30 * n + 7`.
  3. `maskSimd_total_correct`: for EVERY valid length `n`, `maskSimdMod`
     (4-wide `v128.load` + `v128.and` + `i32x4.eq` + `i32x4.extract_lane` vector
     loop + scalar remainder tail for `n % 4 ≠ 0`) halts cleanly writing the EXACT
     stable ordered output `featureMaskBatchSpec req avail`, leaving ALL other
     bytes unchanged, incurring ZERO OOB reads past `4 * n` bytes or writes past
     `n` bytes (explicit vector tail safety!), and satisfying
     `cost.total ≤ 81 * (n / 4) + 30 * (n % 4) + 24`.
  4. `maskSimd_executes_simd_hotpath`: for EVERY `n ≥ 4`, `maskSimdMod` incurs
     `cost.simd = 1 + 7 * (n / 4) ≥ 8 > 0` AND executes `WasmSimdObsEvent.memLoad16`
     in the observation trace.
  5. `maskSimd_equiv_maskScalar`: exact return-value AND byte-for-byte full
     linear-memory equivalence between `maskSimdMod` and `maskScalarMod`.
  6. Negative refutations:
     - `neg_maskSimd_rejected_by_scalar_profile`: scalar `Wasm.decodeModule`
       strictly rejects `encodeSimdModule maskSimdMod` with `.error .simdForbidden`.
     - `neg_reordered_mask_output_fails_spec`: a buggy SIMD module that swaps
       lanes 0 and 1 during output store validates cleanly yet violates the
       stable ordered `featureMaskBatchSpec` on a concrete valid input.
-/

import WrelaTargets.Isa.Wasm
import WrelaTargets.Isa.WasmSimd
import WorkloadSpecs

namespace WrelaTargets.Wasm.SimdWorkloads.FeatureMaskBatch

open WrelaTargets.Isa.Wasm
open WrelaTargets.Isa.WasmSimd
open WrelaTargets.Wasm.SimdWorkloads

/-! ## 1. Module Definitions (`maskScalarMod` & `maskSimdMod`) -/

/-- Scalar `wasm_int` loop body for `mask_batch(req_ptr, out_ptr, n, avail) -> i32`.
    Locals: 0=`req_ptr`, 1=`out_ptr`, 2=`n`, 3=`avail`, 4=`j`, 5=`req`, 6=`m`, 7=`cnt`. -/
def maskScalarLoopBody : List Instr :=
  [ .local_get 4
  , .local_get 2
  , .i32_ge_u
  , .br_if 1
  , .local_get 0
  , .local_get 4
  , .i32_const 2#32
  , .i32_shl
  , .i32_add
  , .i32_load { align := 0, offset := 0 }
  , .local_tee 5
  , .local_get 3
  , .i32_and
  , .local_get 5
  , .i32_eq
  , .local_set 6
  , .local_get 1
  , .local_get 4
  , .i32_add
  , .local_get 6
  , .i32_store8 { align := 0, offset := 0 }
  , .local_get 7
  , .local_get 6
  , .i32_add
  , .local_set 7
  , .local_get 4
  , .i32_const 1#32
  , .i32_add
  , .local_set 4
  , .br 0
  ]

def maskScalarFuncBody : FuncBody :=
  { locals := [{ count := 4, ty := .i32 }]
    body   := [ .block .empty [ .loop .empty maskScalarLoopBody ]
              , .local_get 7 ] }

/-- Real binary-encodable `wasm_int` scalar module for `mask_batch`. -/
def maskScalarMod : WasmModule :=
  { types   := [{ params := [.i32, .i32, .i32, .i32], results := [.i32] }]
    funcs   := [0]
    memory  := some { minPages := 8, maxPages := 8 }
    exports := [ { name := "memory", desc := .mem 0 }
               , { name := "mask_batch", desc := .func 0 } ]
    codes   := [maskScalarFuncBody] }

/-- Broadcast scalar `avail : i32` into all 4 `i32` lanes of `vavail` (local 8)
    using strictly `wasm_simd128` ops (`i64.extend_i32_u`, `i64.shl`, `i64.or`, `i64x2.splat`). -/
def maskSimdSetup : List InstrSimd :=
  [ .local_get 3
  , .i64_extend_i32_u
  , .i64_const 32#64
  , .i64_shl
  , .local_get 3
  , .i64_extend_i32_u
  , .i64_or
  , .i64x2_splat
  , .local_set 8
  ]

/-- Extract lane `k ∈ {0,1,2,3}` from `veq` (local 10), mask to `{0, 1}`,
    store at `out_ptr + j + k`, and add into `cnt` (local 5). -/
def maskSimdLaneStore (k : Nat) : List InstrSimd :=
  [ .local_get 10
  , .i32x4_extract_lane k
  , .i32_const 1#32
  , .i32_and
  , .local_set 6
  , .local_get 1
  , .local_get 4
  , .i32_add
  , .local_get 6
  , .i32_store8 { align := 0, offset := k }
  , .local_get 5
  , .local_get 6
  , .i32_add
  , .local_set 5
  ]

/-- 4-wide SIMD vector loop body for `mask_batch`:
    `v128.load` (16 bytes) + `v128.and` + `i32x4.eq` + 4 ordered lane stores.
    Locals: 0=`req_ptr`, 1=`out_ptr`, 2=`n`, 3=`avail`, 4=`j`, 5=`cnt`, 6=`m`, 7=`req`,
            8=`vavail`, 9=`vreq`, 10=`veq`. -/
def maskSimdVecBody : List InstrSimd :=
  [ .local_get 2
  , .local_get 4
  , .i32_sub
  , .i32_const 4#32
  , .i32_lt_u
  , .br_if 1
  , .local_get 0
  , .local_get 4
  , .i32_const 2#32
  , .i32_shl
  , .i32_add
  , .v128_load { align := 0, offset := 0 }
  , .local_set 9
  , .local_get 9
  , .local_get 8
  , .v128_and
  , .local_get 9
  , .i32x4_eq
  , .local_set 10
  ] ++
  maskSimdLaneStore 0 ++
  maskSimdLaneStore 1 ++
  maskSimdLaneStore 2 ++
  maskSimdLaneStore 3 ++
  [ .local_get 4
  , .i32_const 4#32
  , .i32_add
  , .local_set 4
  , .br 0
  ]

/-- Scalar remainder tail for `n % 4` trailing elements (0..3 elements, strictly
    zero out-of-range reads past `4 * n` bytes). -/
def maskSimdTailBody : List InstrSimd :=
  [ .local_get 4
  , .local_get 2
  , .i32_ge_u
  , .br_if 1
  , .local_get 0
  , .local_get 4
  , .i32_const 2#32
  , .i32_shl
  , .i32_add
  , .i32_load { align := 0, offset := 0 }
  , .local_tee 7
  , .local_get 3
  , .i32_and
  , .local_get 7
  , .i32_eq
  , .local_set 6
  , .local_get 1
  , .local_get 4
  , .i32_add
  , .local_get 6
  , .i32_store8 { align := 0, offset := 0 }
  , .local_get 5
  , .local_get 6
  , .i32_add
  , .local_set 5
  , .local_get 4
  , .i32_const 1#32
  , .i32_add
  , .local_set 4
  , .br 0
  ]

def maskSimdFuncBody : FuncBodySimd :=
  { locals := [ { count := 4, ty := .i32 }
              , { count := 3, ty := .v128 } ]
    body   := maskSimdSetup ++
              [ .block .empty [ .loop .empty maskSimdVecBody ]
              , .block .empty [ .loop .empty maskSimdTailBody ]
              , .local_get 5 ] }

/-- Real binary-encodable `wasm_simd128` vector module for `mask_batch`. -/
def maskSimdMod : WasmSimdModule :=
  { types   := [{ params := [.i32, .i32, .i32, .i32], results := [.i32] }]
    funcs   := [0]
    memory  := some { minPages := 8, maxPages := 8 }
    exports := [ { name := "memory", desc := .mem 0 }
               , { name := "mask_batch", desc := .func 0 } ]
    codes   := [maskSimdFuncBody] }

/-! ## 2. Canonical Decode/Encode Round-Trip & Validation Theorems -/

private theorem list_cons_getElem_drop {α : Type} (xs : List α) (i : Nat) (h : i < xs.length) :
    xs[i] :: xs.drop (i + 1) = xs.drop i := by
  induction xs generalizing i with
  | nil => simp at h
  | cons x tl ih =>
    cases i with
    | zero => rfl
    | succ i' =>
      simp only [List.getElem_cons_succ, List.drop_succ_cons]
      exact ih i' (by simpa using h)

private theorem byteArray_toList_eq (bs : ByteArray) : bs.toList = bs.data.toList := by
  have hloop : ∀ (k i : Nat) (r : List UInt8), bs.size - i = k →
      ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i := by
    intro k
    induction k with
    | zero =>
      intro i r hk
      rw [ByteArray.toList.loop.eq_def]
      have hnot : ¬ (i < bs.size) := by omega
      have hlen : bs.data.toList.length = bs.size := rfl
      have hle : bs.data.toList.length ≤ i := by omega
      simp [hnot, List.drop_eq_nil_of_le hle]
    | succ k' ih =>
      intro i r hk
      rw [ByteArray.toList.loop.eq_def]
      have hlt : i < bs.size := by omega
      simp only [hlt, ↓reduceIte]
      rw [ih (i + 1) (bs.get! i :: r) (by omega)]
      have hlt2 : i < bs.data.toList.length := hlt
      have hget : bs.get! i = bs.data.toList[i] := by
        simp [ByteArray.get!, hlt]
      rw [hget, List.reverse_cons, List.append_assoc, List.singleton_append,
          list_cons_getElem_drop bs.data.toList i hlt2]
  simpa [ByteArray.toList] using hloop bs.size 0 [] (by omega)

private theorem string_utf8_roundtrip (s : String) :
    String.fromUTF8? (ByteArray.mk s.toUTF8.toList.toArray) = some s := by
  have hba : ByteArray.mk s.toUTF8.toList.toArray = s.toByteArray := by
    rw [String.toUTF8, byteArray_toList_eq, Array.toArray_toList]
  rw [hba, String.fromUTF8?]
  simp [s.isValidUTF8, String.fromUTF8]

private theorem string_utf8_len (s : String) :
    s.toUTF8.toList.length = s.utf8ByteSize := by
  rw [String.toUTF8, byteArray_toList_eq]
  have h1 : s.toByteArray.data.toList.length = s.toByteArray.size := rfl
  rw [h1, String.size_toByteArray]

private theorem encodeU32Leb_len_le5 (n : Nat) : (encodeU32Leb n).length ≤ 5 := by
  unfold encodeU32Leb
  simp only [encodeU32LebGo]
  split <;> simp only [List.length_cons, List.length_nil]
  · omega
  · split <;> simp only [List.length_cons, List.length_nil]
    · omega
    · split <;> simp only [List.length_cons, List.length_nil]
      · omega
      · split <;> simp only [List.length_cons, List.length_nil] <;> omega

private theorem len_encodeI32Leb_1 : (encodeI32Leb 1#32).length = 1 := rfl
private theorem len_encodeI32Leb_2 : (encodeI32Leb 2#32).length = 1 := rfl
private theorem len_encodeI32Leb_4 : (encodeI32Leb 4#32).length = 1 := rfl
private theorem len_encodeI64Leb_32 : (encodeI64Leb 32#64).length = 1 := rfl

private theorem decodeExport_encodeExport_mask (e : Export)
    (hlen : e.name.toUTF8.toList.length < 2 ^ 32)
    (hidx : e.desc.index < 2 ^ 32)
    (rest : List UInt8) :
    decodeExport (encodeExport e ++ rest) = .ok (e, rest) := by
  cases e with | mk ename edesc =>
  unfold decodeExport encodeExport encodeName decodeName
  cases edesc with
  | func i =>
    simp only [ExportDesc.index] at hidx
    simp only [List.append_assoc]
    rw [decodeU32Leb_encodeU32Leb _ hlen]
    simp only [bind, Except.bind, pure, Except.pure, takeExact, List.length_append,
               Nat.not_lt_of_ge (Nat.le_add_right _ _), ↓reduceIte, List.take_left, List.drop_left,
               string_utf8_roundtrip, List.cons_append, List.nil_append]
    rw [decodeU32Leb_encodeU32Leb i hidx]
  | mem i =>
    simp only [ExportDesc.index] at hidx
    simp only [List.append_assoc]
    rw [decodeU32Leb_encodeU32Leb _ hlen]
    simp only [bind, Except.bind, pure, Except.pure, takeExact, List.length_append,
               Nat.not_lt_of_ge (Nat.le_add_right _ _), ↓reduceIte, List.take_left, List.drop_left,
               string_utf8_roundtrip, List.cons_append, List.nil_append]
    rw [decodeU32Leb_encodeU32Leb i hidx]

private theorem maskScalarBody_len_lt1000 : (encodeFuncBodyPayload maskScalarFuncBody).length < 1000 := by
  have h5 := encodeU32Leb_len_le5
  simp only [maskScalarFuncBody, maskScalarLoopBody, encodeFuncBodyPayload, encodeVec, encodeLocalDecl,
             encodeInstrs, encodeInstr, encodeMemArg, List.flatMap_cons, List.flatMap_nil,
             List.length_append, List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd,
             len_encodeI32Leb_1, len_encodeI32Leb_2]
  have a0 := h5 0; have a1 := h5 1; have a2 := h5 2; have a3 := h5 3
  have a4 := h5 4; have a5 := h5 5; have a6 := h5 6; have a7 := h5 7
  omega

theorem maskScalarMod_encodable : maskScalarMod.Encodable := by
  unfold WasmModule.Encodable maskScalarMod
  refine ⟨by decide, ?_, by decide, by decide, ?_, by decide, ?_, by decide, ?_, ?_, by decide, ?_, ?_⟩
  · intro ft hft; simp at hft; subst hft; decide
  · intro f hf; simp at hf; subst hf; decide
  · intro lim hlim; simp at hlim; subst hlim; decide
  · intro e he; simp at he
    rcases he with rfl | rfl <;>
      refine ⟨by rw [string_utf8_len]; decide, by decide, string_utf8_roundtrip _⟩
  · simp only [encodeVec, encodeExport, encodeName, encodeU32Leb, encodeU32LebGo,
               List.flatMap_cons, List.flatMap_nil, List.length_append, List.length_cons,
               List.length_nil, string_utf8_len]
    decide
  · intro fb hfb; simp at hfb; subst hfb
    refine ⟨by decide, ?_, ?_, by have := maskScalarBody_len_lt1000; omega⟩
    · intro d hd; simp [maskScalarFuncBody] at hd; subst hd; decide
    · simp [maskScalarFuncBody, maskScalarLoopBody, InstrsEncodable, Instr.Encodable]
  · simp only [encodeVec, encodeFuncBody, List.flatMap_cons, List.flatMap_nil,
               List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
    have h1 := encodeU32Leb_len_le5 1
    have h2 := encodeU32Leb_len_le5 (encodeFuncBodyPayload maskScalarFuncBody).length
    have h3 := maskScalarBody_len_lt1000
    omega

theorem maskScalarMod_decode_encode :
    decodeModule (encodeModule maskScalarMod) = .ok maskScalarMod :=
  decodeModule_encodeModule maskScalarMod maskScalarMod_encodable

private theorem valInstrs_step (m : WasmModule) (locs : Array ValType) (st st' : ValState)
    (i : Instr) (rest : List Instr) (h : validateInstr m locs st i = .ok st') :
    validateInstrs m locs st (i :: rest) = validateInstrs m locs st' rest := by
  simp only [validateInstrs, h, bind, Except.bind]

private theorem valInstrsSimd_step (m : WasmSimdModule) (locs : Array ValTypeSimd) (st st' : ValStateSimd)
    (i : InstrSimd) (rest : List InstrSimd) (h : validateInstrSimd m locs st i = .ok st') :
    validateInstrsSimd m locs st (i :: rest) = validateInstrsSimd m locs st' rest := by
  simp only [validateInstrsSimd, h, bind, Except.bind]

private theorem validateModule_ok_single (m : WasmModule) (lim : MemLimits) (e0 e1 : Export) (fb : FuncBody)
    (hfuncs : m.funcs = [0])
    (hcodes : m.codes = [fb])
    (htypes : 0 < m.types.length)
    (hmem : m.memory = some lim)
    (hmin : ¬ (lim.minPages > lim.maxPages))
    (hmax : ¬ (lim.maxPages > MAX_WASM_PAGES))
    (hexps : m.exports = [e0, e1])
    (huniq : checkUniqueExports [] [e0, e1] = .ok ())
    (he0 : validateExport m e0 = .ok ())
    (he1 : validateExport m e1 = .ok ())
    (hfn : validateFunc m 0 fb = .ok ()) :
    validateModule m = .ok { mod := m } := by
  unfold validateModule
  have hge : ¬ (0 ≥ m.types.length) := by omega
  simp only [hfuncs, hcodes, hmem, hexps, List.length_cons, List.length_nil, bne_self_eq_false,
             Bool.false_eq_true, ↓reduceIte, hmin, hmax, huniq,
             List.forIn_cons, List.forIn_nil, hge,
             he0, he1, validateFuncList, hfn, bind, Except.bind, pure, Except.pure]

private theorem validateSimdModule_ok_of_parts (m : WasmSimdModule) (lim : MemLimits)
    (h1 : (m.funcs.length != m.codes.length) = false)
    (h2 : validateFuncTypesInRange m.types.length m.funcs = .ok ())
    (hmem : m.memory = some lim)
    (hmin : ¬ (lim.minPages > lim.maxPages))
    (hmax : ¬ (lim.maxPages > MAX_WASM_PAGES))
    (h4 : checkUniqueExportsSimd [] m.exports = .ok ())
    (h5 : validateExportsSimd m m.exports = .ok ())
    (h6 : validateFuncListSimd m m.funcs m.codes = .ok ()) :
    validateSimdModule m = .ok { mod := m } := by
  unfold validateSimdModule
  simp only [h1, Bool.false_eq_true, ↓reduceIte, h2, hmem, hmin, hmax, h4, h5, h6,
             bind, Except.bind, pure, Except.pure]

theorem maskScalarMod_valid :
    validateModule maskScalarMod = .ok { mod := maskScalarMod } := by
  have hloop :
      validateInstrs maskScalarMod #[.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
        { vals := [],
          ctrls := [{ kind := .loop, endTypes := [], height := 0, unreachable := false },
                    { kind := .block, endTypes := [], height := 0, unreachable := false },
                    { kind := .func, endTypes := [.i32], height := 0, unreachable := false }] }
        maskScalarLoopBody =
      .ok { vals := [],
            ctrls := [{ kind := .loop, endTypes := [], height := 0, unreachable := true },
                      { kind := .block, endTypes := [], height := 0, unreachable := false },
                      { kind := .func, endTypes := [.i32], height := 0, unreachable := false }] } := by
    unfold maskScalarLoopBody
    repeat (rw [valInstrs_step _ _ _ _ _ _ rfl])
    rfl
  have hblk :
      validateInstr maskScalarMod #[.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
        { vals := [], ctrls := [{ kind := .func, endTypes := [.i32], height := 0, unreachable := false }] }
        (.block .empty [.loop .empty maskScalarLoopBody]) =
      .ok { vals := [], ctrls := [{ kind := .func, endTypes := [.i32], height := 0, unreachable := false }] } := by
    simp only [validateInstr, validateInstrs, ValState.pushCtrl, BlockType.resultTypes,
               List.length_nil, bind, Except.bind, pure, Except.pure]
    rw [hloop]; rfl
  have hfn : validateFunc maskScalarMod 0 maskScalarFuncBody = .ok () := by
    unfold validateFunc
    have hty : maskScalarMod.types[0]? = some { params := [.i32, .i32, .i32, .i32], results := [.i32] } := rfl
    rw [hty]; dsimp only
    have hloc : expandLocalTypes [.i32, .i32, .i32, .i32] maskScalarFuncBody.locals =
        .ok #[.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32] := rfl
    rw [hloc]
    simp only [bind, Except.bind, maskScalarFuncBody]
    rw [valInstrs_step _ _ _ _ _ _ hblk]
    rw [valInstrs_step _ _ _ _ _ _ rfl]
    rfl
  exact validateModule_ok_single maskScalarMod { minPages := 8, maxPages := 8 }
    { name := "memory", desc := .mem 0 } { name := "mask_batch", desc := .func 0 } maskScalarFuncBody
    rfl rfl (by decide) rfl (by decide) (by decide) rfl rfl rfl rfl hfn

private theorem encodeInstrsSimd_append (xs ys : List InstrSimd) :
    encodeInstrsSimd (xs ++ ys) = encodeInstrsSimd xs ++ encodeInstrsSimd ys := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [encodeInstrsSimd, ih, List.append_assoc]

private theorem maskSimdLane_len_lt100 (k : Nat) :
    (encodeInstrsSimd (maskSimdLaneStore k)).length < 100 := by
  have h5 := encodeU32Leb_len_le5
  simp only [maskSimdLaneStore, encodeInstrsSimd, encodeInstrSimd, encodeMemArg,
             List.length_append, List.length_cons, List.length_nil, Nat.zero_add, len_encodeI32Leb_1]
  have a0 := h5 0; have a1 := h5 1; have a4 := h5 4; have a5 := h5 5
  have a6 := h5 6; have a10 := h5 10; have ak := h5 k; have a27 := h5 27
  omega

private theorem maskSimdVec_len_lt600 : (encodeInstrsSimd maskSimdVecBody).length < 600 := by
  have h5 := encodeU32Leb_len_le5
  have hfl : ∀ xs ys : List InstrSimd,
      (encodeInstrsSimd (xs ++ ys)).length = (encodeInstrsSimd xs).length + (encodeInstrsSimd ys).length := by
    intro xs ys; rw [encodeInstrsSimd_append, List.length_append]
  unfold maskSimdVecBody
  rw [hfl, hfl, hfl, hfl, hfl]
  have l0 := maskSimdLane_len_lt100 0
  have l1 := maskSimdLane_len_lt100 1
  have l2 := maskSimdLane_len_lt100 2
  have l3 := maskSimdLane_len_lt100 3
  have hpre : (encodeInstrsSimd
      [ .local_get 2, .local_get 4, .i32_sub, .i32_const 4#32, .i32_lt_u, .br_if 1
      , .local_get 0, .local_get 4, .i32_const 2#32, .i32_shl, .i32_add
      , .v128_load { align := 0, offset := 0 }, .local_set 9
      , .local_get 9, .local_get 8, .v128_and, .local_get 9, .i32x4_eq, .local_set 10 ]).length < 150 := by
    simp only [encodeInstrsSimd, encodeInstrSimd, encodeMemArg,
               List.length_append, List.length_cons, List.length_nil, Nat.zero_add,
               len_encodeI32Leb_2, len_encodeI32Leb_4]
    have a0 := h5 0; have a1 := h5 1; have a2 := h5 2; have a4 := h5 4; have a8 := h5 8
    have a9 := h5 9; have a10 := h5 10; have a78 := h5 78; have a55 := h5 55; have a27 := h5 27
    omega
  have hpost : (encodeInstrsSimd [ .local_get 4, .i32_const 4#32, .i32_add, .local_set 4, .br 0 ]).length < 40 := by
    simp only [encodeInstrsSimd, encodeInstrSimd,
               List.length_append, List.length_cons, List.length_nil, Nat.zero_add, len_encodeI32Leb_4]
    have a0 := h5 0; have a4 := h5 4; omega
  omega

private theorem maskSimdBody_len_lt2000 : (encodeFuncBodySimdPayload maskSimdFuncBody).length < 2000 := by
  have h5 := encodeU32Leb_len_le5
  have hfl : ∀ xs ys : List InstrSimd,
      (encodeInstrsSimd (xs ++ ys)).length = (encodeInstrsSimd xs).length + (encodeInstrsSimd ys).length := by
    intro xs ys; rw [encodeInstrsSimd_append, List.length_append]
  unfold encodeFuncBodySimdPayload maskSimdFuncBody
  rw [List.length_append, List.length_append, hfl]
  have hloc : (encodeVec encodeLocalDeclSimd [{ count := 4, ty := .i32 }, { count := 3, ty := .v128 }]).length < 30 := by
    simp only [encodeVec, encodeLocalDeclSimd, List.flatMap_cons, List.flatMap_nil,
               List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
    have a2 := h5 (1 + 1); have a3 := h5 3; have a4 := h5 4; omega
  have hsetup : (encodeInstrsSimd maskSimdSetup).length < 100 := by
    simp only [maskSimdSetup, encodeInstrsSimd, encodeInstrSimd,
               List.length_append, List.length_cons, List.length_nil, Nat.zero_add, len_encodeI64Leb_32]
    have a3 := h5 3; have a8 := h5 8; have a18 := h5 18; omega
  have htail : (encodeInstrsSimd maskSimdTailBody).length < 300 := by
    simp only [maskSimdTailBody, encodeInstrsSimd, encodeInstrSimd, encodeMemArg,
               List.length_append, List.length_cons,
               List.length_nil, Nat.zero_add, len_encodeI32Leb_1, len_encodeI32Leb_2]
    have a0 := h5 0; have a1 := h5 1; have a2 := h5 2; have a3 := h5 3
    have a4 := h5 4; have a5 := h5 5; have a6 := h5 6; have a7 := h5 7
    omega
  have hvec := maskSimdVec_len_lt600
  have hblocks : (encodeInstrsSimd
      [ .block .empty [ .loop .empty maskSimdVecBody ]
      , .block .empty [ .loop .empty maskSimdTailBody ]
      , .local_get 5 ]).length < 1000 := by
    simp only [encodeInstrsSimd, encodeInstrSimd,
               List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
    have a5 := h5 5; omega
  simp only [List.length_cons, List.length_nil]
  omega

theorem maskSimdMod_encodable : maskSimdMod.Encodable := by
  unfold WasmSimdModule.Encodable maskSimdMod
  refine ⟨by decide, ?_, by decide, by decide, ?_, by decide, ?_, by decide, ?_, ?_, by decide, ?_, ?_⟩
  · intro ft hft; simp at hft; subst hft; decide
  · intro f hf; simp at hf; subst hf; decide
  · intro lim hlim; simp at hlim; subst hlim; decide
  · intro e he; simp at he
    rcases he with rfl | rfl <;>
      refine ⟨by rw [string_utf8_len]; decide, by decide, string_utf8_roundtrip _⟩
  · simp only [encodeVec, encodeExport, encodeName, encodeU32Leb, encodeU32LebGo,
               List.flatMap_cons, List.flatMap_nil, List.length_append, List.length_cons,
               List.length_nil, string_utf8_len]
    decide
  · intro fb hfb; simp at hfb; subst hfb
    refine ⟨by decide, ?_, ?_, by have := maskSimdBody_len_lt2000; omega⟩
    · intro d hd; simp [maskSimdFuncBody] at hd; rcases hd with rfl | rfl <;> decide
    · simp [maskSimdFuncBody, maskSimdSetup, maskSimdVecBody, maskSimdLaneStore, maskSimdTailBody,
            InstrsSimdEncodable, InstrSimd.Encodable]
  · simp only [encodeVec, encodeFuncBodySimd, List.flatMap_cons, List.flatMap_nil,
               List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
    have h1 := encodeU32Leb_len_le5 1
    have h2 := encodeU32Leb_len_le5 (encodeFuncBodySimdPayload maskSimdFuncBody).length
    have h3 := maskSimdBody_len_lt2000
    omega

theorem maskSimdMod_decode_encode :
    decodeSimdModule (encodeSimdModule maskSimdMod) = .ok maskSimdMod :=
  decodeSimdModule_encodeSimdModule maskSimdMod maskSimdMod_encodable

private theorem validateInstrsSimd_append (m : WasmSimdModule) (locs : Array ValTypeSimd)
    (st : ValStateSimd) (xs ys : List InstrSimd) :
    validateInstrsSimd m locs st (xs ++ ys) =
      (do let s1 ← validateInstrsSimd m locs st xs; validateInstrsSimd m locs s1 ys) := by
  induction xs generalizing st with
  | nil => simp [validateInstrsSimd, bind, Except.bind]
  | cons x rest ih =>
    simp only [List.cons_append, validateInstrsSimd, bind, Except.bind]
    cases validateInstrSimd m locs st x with
    | error e => rfl
    | ok s1 => exact ih s1

private theorem maskSimd_validate_setup (m : WasmSimdModule) :
    validateInstrsSimd m #[.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .v128, .v128, .v128]
      { vals := [], ctrls := [{ kind := .func, endTypes := [.i32], height := 0, unreachable := false }] }
      maskSimdSetup =
    .ok { vals := [], ctrls := [{ kind := .func, endTypes := [.i32], height := 0, unreachable := false }] } := by
  unfold maskSimdSetup
  repeat (rw [valInstrsSimd_step _ _ _ _ _ _ rfl])
  rfl

private theorem maskSimd_validate_lane (m : WasmSimdModule) (hm : m.memory.isSome = true)
    (k : Nat) (hk : k < 4) (ctrls : List CtrlFrameSimd)
    (hctrl : ctrls = [{ kind := .loop, endTypes := [], height := 0, unreachable := false },
                      { kind := .block, endTypes := [], height := 0, unreachable := false },
                      { kind := .func, endTypes := [.i32], height := 0, unreachable := false }]) :
    validateInstrsSimd m #[.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .v128, .v128, .v128]
      { vals := [], ctrls := ctrls } (maskSimdLaneStore k) =
    .ok { vals := [], ctrls := ctrls } := by
  subst hctrl
  unfold maskSimdLaneStore
  have hv128 : (ValTypeSimd.v128 == ValTypeSimd.v128) = true := rfl
  rw [valInstrsSimd_step _ _ _ _ _ _ rfl]
  rw [valInstrsSimd_step _ _ _ _ _ _ (by simp [validateInstrSimd, hk, validateUnOpSimd, ValStateSimd.popValExpect, ValStateSimd.popVal, ValStateSimd.pushVal, bind, Except.bind, pure, Except.pure, hv128]; rfl)]
  rw [valInstrsSimd_step _ _ _ _ _ _ rfl]
  rw [valInstrsSimd_step _ _ _ _ _ _ rfl]
  rw [valInstrsSimd_step _ _ _ _ _ _ rfl]
  rw [valInstrsSimd_step _ _ _ _ _ _ rfl]
  rw [valInstrsSimd_step _ _ _ _ _ _ rfl]
  rw [valInstrsSimd_step _ _ _ _ _ _ rfl]
  rw [valInstrsSimd_step _ _ _ _ _ _ rfl]
  rw [valInstrsSimd_step _ _ _ _ _ _ (by simp [validateInstrSimd, validateStoreSimd, checkMemOpSimd, hm, ValStateSimd.popValExpect, ValStateSimd.popVal, bind, Except.bind, pure, Except.pure]; rfl)]
  rw [valInstrsSimd_step _ _ _ _ _ _ rfl]
  rw [valInstrsSimd_step _ _ _ _ _ _ rfl]
  rw [valInstrsSimd_step _ _ _ _ _ _ rfl]
  rw [valInstrsSimd_step _ _ _ _ _ _ rfl]
  rfl

private theorem maskSimd_validate_vec :
    validateInstrsSimd maskSimdMod #[.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .v128, .v128, .v128]
      { vals := [],
        ctrls := [{ kind := .loop, endTypes := [], height := 0, unreachable := false },
                  { kind := .block, endTypes := [], height := 0, unreachable := false },
                  { kind := .func, endTypes := [.i32], height := 0, unreachable := false }] }
      maskSimdVecBody =
    .ok { vals := [],
          ctrls := [{ kind := .loop, endTypes := [], height := 0, unreachable := true },
                    { kind := .block, endTypes := [], height := 0, unreachable := false },
                    { kind := .func, endTypes := [.i32], height := 0, unreachable := false }] } := by
  unfold maskSimdVecBody
  rw [validateInstrsSimd_append, validateInstrsSimd_append, validateInstrsSimd_append,
      validateInstrsSimd_append, validateInstrsSimd_append]
  have hpre :
      validateInstrsSimd maskSimdMod #[.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .v128, .v128, .v128]
        { vals := [],
          ctrls := [{ kind := .loop, endTypes := [], height := 0, unreachable := false },
                    { kind := .block, endTypes := [], height := 0, unreachable := false },
                    { kind := .func, endTypes := [.i32], height := 0, unreachable := false }] }
        [ .local_get 2, .local_get 4, .i32_sub, .i32_const 4#32, .i32_lt_u, .br_if 1
        , .local_get 0, .local_get 4, .i32_const 2#32, .i32_shl, .i32_add
        , .v128_load { align := 0, offset := 0 }, .local_set 9
        , .local_get 9, .local_get 8, .v128_and, .local_get 9, .i32x4_eq, .local_set 10 ] =
      .ok { vals := [],
            ctrls := [{ kind := .loop, endTypes := [], height := 0, unreachable := false },
                      { kind := .block, endTypes := [], height := 0, unreachable := false },
                      { kind := .func, endTypes := [.i32], height := 0, unreachable := false }] } := by
    repeat (rw [valInstrsSimd_step _ _ _ _ _ _ rfl])
    rfl
  rw [hpre]; dsimp only [bind, Except.bind]
  rw [maskSimd_validate_lane maskSimdMod rfl 0 (by decide) _ rfl]; dsimp only [bind, Except.bind]
  rw [maskSimd_validate_lane maskSimdMod rfl 1 (by decide) _ rfl]; dsimp only [bind, Except.bind]
  rw [maskSimd_validate_lane maskSimdMod rfl 2 (by decide) _ rfl]; dsimp only [bind, Except.bind]
  rw [maskSimd_validate_lane maskSimdMod rfl 3 (by decide) _ rfl]; dsimp only [bind, Except.bind]
  repeat (rw [valInstrsSimd_step _ _ _ _ _ _ rfl])
  rfl

private theorem maskSimd_validate_tail (m : WasmSimdModule) (hm : m.memory.isSome = true) :
    validateInstrsSimd m #[.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .v128, .v128, .v128]
      { vals := [],
        ctrls := [{ kind := .loop, endTypes := [], height := 0, unreachable := false },
                  { kind := .block, endTypes := [], height := 0, unreachable := false },
                  { kind := .func, endTypes := [.i32], height := 0, unreachable := false }] }
      maskSimdTailBody =
    .ok { vals := [],
          ctrls := [{ kind := .loop, endTypes := [], height := 0, unreachable := true },
                    { kind := .block, endTypes := [], height := 0, unreachable := false },
                    { kind := .func, endTypes := [.i32], height := 0, unreachable := false }] } := by
  unfold maskSimdTailBody
  have hmemLoad : ∀ st, validateLoadSimd m st { align := 0, offset := 0 } 2 .i32 =
      (do let (_, s1) ← st.popValExpect (some .i32); return s1.pushVal (some .i32)) := by
    intro st; simp [validateLoadSimd, checkMemOpSimd, hm, bind, Except.bind]
  have hmemStore : ∀ st, validateStoreSimd m st { align := 0, offset := 0 } 0 .i32 =
      (do let (_, s1) ← st.popValExpect (some .i32); let (_, s2) ← s1.popValExpect (some .i32); return s2) := by
    intro st; simp [validateStoreSimd, checkMemOpSimd, hm, bind, Except.bind]
  repeat (first
    | rw [valInstrsSimd_step _ _ _ _ _ _ rfl]
    | rw [valInstrsSimd_step _ _ _ _ _ _ (by simp only [validateInstrSimd, hmemLoad, hmemStore]; rfl)])
  rfl

theorem maskSimdMod_valid :
    validateSimdModule maskSimdMod = .ok { mod := maskSimdMod } := by
  let locs : Array ValTypeSimd := #[.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .v128, .v128, .v128]
  let st0 : ValStateSimd := { vals := [], ctrls := [{ kind := .func, endTypes := [.i32], height := 0, unreachable := false }] }
  have hblk1 : validateInstrSimd maskSimdMod locs st0 (.block .empty [.loop .empty maskSimdVecBody]) = .ok st0 := by
    simp only [validateInstrSimd, validateInstrsSimd, ValStateSimd.pushCtrl, BlockTypeSimd.resultTypes,
               List.length_nil, bind, Except.bind, pure, Except.pure, locs, st0]
    rw [maskSimd_validate_vec]; rfl
  have hblk2 : validateInstrSimd maskSimdMod locs st0 (.block .empty [.loop .empty maskSimdTailBody]) = .ok st0 := by
    simp only [validateInstrSimd, validateInstrsSimd, ValStateSimd.pushCtrl, BlockTypeSimd.resultTypes,
               List.length_nil, bind, Except.bind, pure, Except.pure, locs, st0]
    rw [maskSimd_validate_tail maskSimdMod rfl]; rfl
  have hbody : validateInstrsSimd maskSimdMod locs st0 maskSimdFuncBody.body = .ok (st0.pushVal (some .i32)) := by
    unfold maskSimdFuncBody
    rw [validateInstrsSimd_append, maskSimd_validate_setup]
    simp only [bind, Except.bind]
    rw [valInstrsSimd_step _ _ _ _ _ _ hblk1]
    rw [valInstrsSimd_step _ _ _ _ _ _ hblk2]
    rw [valInstrsSimd_step _ _ _ _ _ _ (show validateInstrSimd maskSimdMod locs st0 (.local_get 5) = .ok (st0.pushVal (some .i32)) from rfl)]
    rfl
  have hfn : validateFuncSimd maskSimdMod 0 maskSimdFuncBody = .ok () := by
    unfold validateFuncSimd
    have hty : maskSimdMod.types[0]? = some { params := [.i32, .i32, .i32, .i32], results := [.i32] } := rfl
    rw [hty]; dsimp only
    have hloc : expandLocalTypesSimd [.i32, .i32, .i32, .i32] maskSimdFuncBody.locals = .ok locs := rfl
    rw [hloc]
    simp only [bind, Except.bind]
    rw [hbody]; rfl
  have hfl : validateFuncListSimd maskSimdMod maskSimdMod.funcs maskSimdMod.codes = .ok () := by
    change validateFuncListSimd maskSimdMod [0] [maskSimdFuncBody] = .ok ()
    simp only [validateFuncListSimd, hfn, bind, Except.bind]
  exact validateSimdModule_ok_of_parts maskSimdMod { minPages := 8, maxPages := 8 }
    rfl rfl rfl (by decide) (by decide) rfl rfl hfl

/-! ## 3. Memory Input/Output Contract & Observation Safety Predicates -/

/-- `MemHasU32Array mem base req` asserts `[base, base + 4 * req.length)` is in bounds
    of `mem` and every 4-byte little-endian load at `base + 4 * j` yields `req[j].toNat`. -/
def MemHasU32Array (mem : WasmMem) (base : Nat) (req : List UInt32) : Prop :=
  base + 4 * req.length ≤ mem.byteLen ∧
  ∀ (j : Nat) (hj : j < req.length),
    mem.loadBytesNat (base + 4 * j) 4 = .ok (req[j]'hj).toNat

/-- Valid invocation precondition for `mask_batch(req_ptr, out_ptr, n, avail)`:
    - Input `req[0..n)` is stored at `[req_ptr, req_ptr + 4*n)` in `mem`;
    - Output slice `[out_ptr, out_ptr + n)` is in bounds of `mem`;
    - Input and output regions are strictly disjoint so stores never overwrite inputs;
    - Neither region wraps 32-bit guest pointer arithmetic. -/
structure MaskBatchInput (mem : WasmMem) (req_ptr out_ptr : BitVec 32)
    (req : List UInt32) : Prop where
  reqMem      : MemHasU32Array mem req_ptr.toNat req
  outInBounds : out_ptr.toNat + req.length ≤ mem.byteLen
  disjoint    : out_ptr.toNat + req.length ≤ req_ptr.toNat ∨
                req_ptr.toNat + 4 * req.length ≤ out_ptr.toNat
  reqAddr32   : req_ptr.toNat + 4 * req.length < 2 ^ 32
  outAddr32   : out_ptr.toNat + req.length < 2 ^ 32

/-- Exact byte-level postcondition for prefix `k ≤ req.length` of `mask_batch`:
    - Memory dimensions (`pages`, `bytes.size`) are preserved;
    - Every byte `j < k` at `out_ptr + j` equals `featureMaskMatch req[j] avail`;
    - Every byte outside `[out_ptr, out_ptr + k)` equals its initial value in `mem0`. -/
def MemHasMaskPrefix (mem0 mem : WasmMem) (outBase : Nat) (req : List UInt32)
    (avail : UInt32) (k : Nat) : Prop :=
  mem.pages = mem0.pages ∧
  mem.bytes.size = mem0.bytes.size ∧
  (∀ j, j < k → (hjr : j < req.length) →
    mem.bytes.getD (outBase + j) 0 = featureMaskMatch (req[j]'hjr) avail) ∧
  (∀ p : Nat, (p < outBase ∨ outBase + k ≤ p) →
    mem.bytes.getD p 0 = mem0.bytes.getD p 0)

/-- Scalar observation safety: every load is strictly within `[reqBase, reqBase + 4*n)`,
    every store is strictly within `[outBase, outBase + n)`, and zero traps occur. -/
def MaskScalarObsSafe (reqBase outBase n : Nat) : WasmObsEvent → Prop
  | .memLoad ea w => reqBase ≤ ea ∧ ea + w ≤ reqBase + 4 * n
  | .memStore ea w => outBase ≤ ea ∧ ea + w ≤ outBase + n
  | .trap _ => False
  | _ => True

/-- SIMD observation safety: every scalar load AND every 16-byte `memLoad16` is
    strictly within `[reqBase, reqBase + 4*n)` (proving vector tail safety!),
    every store is strictly within `[outBase, outBase + n)`, and zero traps occur. -/
def MaskSimdObsSafe (reqBase outBase n : Nat) : WasmSimdObsEvent → Prop
  | .memLoad ea w => reqBase ≤ ea ∧ ea + w ≤ reqBase + 4 * n
  | .memLoad16 ea => reqBase ≤ ea ∧ ea + 16 ≤ reqBase + 4 * n
  | .memStore ea w => outBase ≤ ea ∧ ea + w ≤ outBase + n
  | .memStore16 _ => False
  | .trap _ => False
  | _ => True

/-! ## 4. BitVec, `v128` Lane & Memory-Update Algebraic Lemmas -/

private theorem bv32_ofNat_toNat (k : Nat) (hk : k < 2 ^ 32) :
    (BitVec.ofNat 32 k).toNat = k := by
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]

private theorem bv32_shl2_eq (j : Nat) (hj : 4 * j < 2 ^ 32) :
    BitVec.shiftLeft (BitVec.ofNat 32 j) ((2#32 : BitVec 32).toNat % 32) =
      BitVec.ofNat 32 (4 * j) := by
  apply BitVec.eq_of_toNat_eq
  have hj32 : j < 2 ^ 32 := by omega
  simp [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj32,
        Nat.mod_eq_of_lt hj, Nat.shiftLeft_eq]
  omega

private theorem bv32_add_toNat (p : BitVec 32) (k : Nat) (h : p.toNat + k < 2 ^ 32) :
    (p + BitVec.ofNat 32 k).toNat = p.toNat + k := by
  have hk : k < 2 ^ 32 := by omega
  simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt h]

private theorem bv32_add_ofNat (a b : Nat) (h : a + b < 2 ^ 32) :
    BitVec.ofNat 32 a + BitVec.ofNat 32 b = BitVec.ofNat 32 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  have ha : a < 2 ^ 32 := by omega
  have hb : b < 2 ^ 32 := by omega
  simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
        Nat.mod_eq_of_lt h]

private theorem bv32_sub_ofNat (n j : Nat) (hle : j ≤ n) (hn : n < 2 ^ 32) :
    BitVec.ofNat 32 n - BitVec.ofNat 32 j = BitVec.ofNat 32 (n - j) := by
  apply BitVec.eq_of_toNat_eq
  have hj : j < 2 ^ 32 := by omega
  have hsub : n - j < 2 ^ 32 := by omega
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hj,
             Nat.mod_eq_of_lt hsub]
  omega

private theorem u32_ofNat_toNat (u : UInt32) :
    BitVec.ofNat 32 u.toNat = u.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  have hlt : u.toNat < 2 ^ 32 := u.toBitVec.isLt
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  rfl

private theorem mask_match_bv_eq (r avail : UInt32) :
    ((r.toBitVec &&& avail.toBitVec) == r.toBitVec) = ((r &&& avail) == r) := by
  cases r with | ofBitVec rb =>
  cases avail with | ofBitVec ab =>
  rfl

private theorem mask_match_bv_to_u8 (r avail : UInt32) :
    UInt8.ofNat ((if (r.toBitVec &&& avail.toBitVec) == r.toBitVec then (1#32 : BitVec 32) else 0#32).toNat % 256) =
      featureMaskMatch r avail := by
  rw [mask_match_bv_eq]
  unfold featureMaskMatch
  cases ((r &&& avail) == r) <;> rfl

private theorem mask_match_bv_to_nat (r avail : UInt32) :
    (if (r.toBitVec &&& avail.toBitVec) == r.toBitVec then (1#32 : BitVec 32) else 0#32) =
      BitVec.ofNat 32 (featureMaskMatch r avail).toNat := by
  rw [mask_match_bv_eq]
  unfold featureMaskMatch
  cases ((r &&& avail) == r) <;> rfl

private theorem i32x4EqLane_and_one (r avail : UInt32) :
    (i32x4EqLane (r.toBitVec &&& avail.toBitVec) r.toBitVec) &&& 1#32 =
      BitVec.ofNat 32 (featureMaskMatch r avail).toNat := by
  unfold i32x4EqLane featureMaskMatch
  rw [mask_match_bv_eq]
  cases ((r &&& avail) == r) <;> decide

private theorem nat_mul_pow2_or_add (w a : Nat) (ha : a < 2 ^ w) :
    (a * 2 ^ w) ||| a = a + a * 2 ^ w := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_mul_two_pow]
  by_cases hi : i < w
  · have hge : ¬ (w ≤ i) := by omega
    simp only [hge, decide_false, Bool.false_and, Bool.false_or]
    have hpow : 2 ^ w = 2 ^ i * 2 ^ (w - i) := by rw [← Nat.pow_add]; congr 1; omega
    have hdiv : (a + a * 2 ^ w) / 2 ^ i = a / 2 ^ i + a * 2 ^ (w - i) := by
      rw [hpow, ← Nat.mul_assoc, Nat.mul_comm a (2 ^ i), Nat.mul_assoc,
          Nat.add_mul_div_left _ _ (Nat.two_pow_pos i)]
    have heven : 2 ^ (w - i) = 2 * 2 ^ (w - i - 1) := by
      have h1 : 2 ^ (w - i) = 2 ^ ((w - i - 1) + 1) := by congr 1; omega
      rw [h1, Nat.pow_succ, Nat.mul_comm]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv, heven]
    have hmod : (a / 2 ^ i + a * (2 * 2 ^ (w - i - 1))) % 2 = (a / 2 ^ i) % 2 := by
      rw [← Nat.mul_assoc, Nat.mul_comm a 2, Nat.mul_assoc, Nat.add_mul_mod_self_left]
    simp [hmod]
  · have hge : w ≤ i := by omega
    have hzero : a.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) hge))
    simp only [hge, decide_true, Bool.true_and, hzero, Bool.or_false]
    have hpow : 2 ^ i = 2 ^ w * 2 ^ (i - w) := by rw [← Nat.pow_add]; congr 1; omega
    have hdiv : (a + a * 2 ^ w) / 2 ^ i = a / 2 ^ (i - w) := by
      rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos w),
          Nat.div_eq_of_lt ha, Nat.zero_add]
    simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]

/-- Broadcasting `avail : BitVec 32` via `i64x2.splat((zext(avail) << 32) | zext(avail))`
    produces the exact 4-lane vector `mkI32x4 avail avail avail avail`. -/
private theorem splat_broadcast_u32 (avail : BitVec 32) :
    i64x2Splat
      (BitVec.shiftLeft (BitVec.zeroExtend 64 avail) ((32#64 : BitVec 64).toNat % 64) |||
       BitVec.zeroExtend 64 avail) =
    mkI32x4 avail avail avail avail := by
  unfold i64x2Splat mkI64x2 mkI32x4
  apply BitVec.eq_of_toNat_eq
  have ha : avail.toNat < 2 ^ 32 := avail.isLt
  have h64 :
      (BitVec.shiftLeft (BitVec.zeroExtend 64 avail) ((32#64 : BitVec 64).toNat % 64) |||
       BitVec.zeroExtend 64 avail).toNat =
      avail.toNat + avail.toNat * 2 ^ 32 := by
    have hmod32 : (32#64 : BitVec 64).toNat % 64 = 32 := by decide
    rw [hmod32]
    have hlo : (BitVec.zeroExtend 64 avail).toNat = avail.toNat := by
      simp [BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (show avail.toNat < 2 ^ 64 by omega)]
    have hhi : (BitVec.shiftLeft (BitVec.zeroExtend 64 avail) 32).toNat = avail.toNat * 2 ^ 32 := by
      simp [BitVec.toNat_shiftLeft, hlo, Nat.shiftLeft_eq,
            Nat.mod_eq_of_lt (show avail.toNat * 2 ^ 32 < 2 ^ 64 by omega)]
    rw [BitVec.toNat_or, hhi, hlo]
    exact nat_mul_pow2_or_add 32 avail.toNat ha
  rw [h64]
  have h128a : avail.toNat + avail.toNat * 2 ^ 32 + (avail.toNat + avail.toNat * 2 ^ 32) * 2 ^ 64 < 2 ^ 128 := by
    omega
  have h128b : avail.toNat + avail.toNat * 2 ^ 32 + avail.toNat * 2 ^ 64 + avail.toNat * 2 ^ 96 < 2 ^ 128 := by
    omega
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h128a, Nat.mod_eq_of_lt h128b]
  omega

/-- Bitwise `v128.and` distributes lane-wise across `mkI32x4`. -/
private theorem v128And_mkI32x4 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 32) :
    v128And (mkI32x4 a0 a1 a2 a3) (mkI32x4 b0 b1 b2 b3) =
      mkI32x4 (a0 &&& b0) (a1 &&& b1) (a2 &&& b2) (a3 &&& b3) := by
  unfold v128And
  have hAndLane : ∀ (x y : BitVec 128) (k : Nat),
      extractLaneI32x4 (x &&& y) k = extractLaneI32x4 x k &&& extractLaneI32x4 y k := by
    intro x y k
    apply BitVec.eq_of_toNat_eq
    apply Nat.eq_of_testBit_eq
    intro i
    unfold extractLaneI32x4
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.testBit_and, Nat.testBit_mod_two_pow,
               Nat.testBit_div_two_pow]
    by_cases hi : i < 32 <;> simp [hi]
  have hLane : ∀ (k : Nat) (hk : k < 4),
      extractLaneI32x4 (mkI32x4 a0 a1 a2 a3 &&& mkI32x4 b0 b1 b2 b3) k =
        extractLaneI32x4 (mkI32x4 (a0 &&& b0) (a1 &&& b1) (a2 &&& b2) (a3 &&& b3)) k := by
    intro k hk
    rw [hAndLane, extractLaneI32x4_mkI32x4 _ _ _ _ k hk,
        extractLaneI32x4_mkI32x4 _ _ _ _ k hk,
        extractLaneI32x4_mkI32x4 _ _ _ _ k hk]
    match k with
    | 0 | 1 | 2 | 3 => rfl
    | _ + 4 => omega
  apply BitVec.eq_of_toNat_eq
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 128
  · have hdiv : i / 32 < 4 := by omega
    have hmod : i % 32 < 32 := Nat.mod_lt _ (by omega)
    have hEq := congrArg (fun bv : BitVec 32 => bv.toNat.testBit (i % 32)) (hLane (i / 32) hdiv)
    unfold extractLaneI32x4 at hEq
    simp only [BitVec.toNat_ofNat, Nat.testBit_mod_two_pow, hmod, decide_true, Bool.true_and,
               Nat.testBit_div_two_pow] at hEq
    have hidx : i % 32 + 32 * (i / 32) = i := by omega
    rwa [hidx] at hEq
  · have hge : 128 ≤ i := by omega
    have h1 : (mkI32x4 a0 a1 a2 a3 &&& mkI32x4 b0 b1 b2 b3).toNat < 2 ^ i :=
      Nat.lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by omega) hge)
    have h2 : (mkI32x4 (a0 &&& b0) (a1 &&& b1) (a2 &&& b2) (a3 &&& b3)).toNat < 2 ^ i :=
      Nat.lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by omega) hge)
    rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]

/-- Connecting 4 consecutive `loadBytesNat ea 4` reads to a single 16-byte `readV128`. -/
private theorem loadBytesNat_go_shift (mem : WasmMem) (ea : Nat) :
    ∀ (k acc : Nat),
      WasmMem.loadBytesNat.go mem ea k acc =
        acc * 256 ^ k + WasmMem.loadBytesNat.go mem ea k 0 := by
  intro k
  induction k with
  | zero => intro acc; simp [WasmMem.loadBytesNat.go]
  | succ k' ih =>
    intro acc
    simp only [WasmMem.loadBytesNat.go]
    rw [ih (acc * 256 + (mem.bytes.getD (ea + k') 0).toNat),
        ih (0 * 256 + (mem.bytes.getD (ea + k') 0).toNat)]
    simp only [Nat.zero_mul, Nat.zero_add, Nat.add_mul, Nat.pow_succ, Nat.mul_assoc]
    rw [Nat.mul_comm (256 ^ k') 256]
    omega

private theorem loadBytesNat_go_split4 (mem : WasmMem) (ea k : Nat) :
    WasmMem.loadBytesNat.go mem ea (k + 4) 0 =
      WasmMem.loadBytesNat.go mem ea k 0 +
      WasmMem.loadBytesNat.go mem (ea + k) 4 0 * 256 ^ k := by
  simp only [WasmMem.loadBytesNat.go, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
  have h1 : ea + (k + 3) = ea + k + 3 := by omega
  have h2 : ea + (k + 2) = ea + k + 2 := by omega
  have h3 : ea + (k + 1) = ea + k + 1 := by omega
  rw [h1, h2, h3, loadBytesNat_go_shift mem ea k]
  omega

private theorem readV128_of_MemHasU32Array (mem : WasmMem) (base : Nat) (req : List UInt32)
    (harr : MemHasU32Array mem base req) (j : Nat) (hj : j + 3 < req.length) :
    readV128 mem (base + 4 * j) =
      .ok (mkI32x4 (req[j]'(by omega)).toBitVec
                   (req[j + 1]'(by omega)).toBitVec
                   (req[j + 2]'(by omega)).toBitVec
                   (req[j + 3]'hj).toBitVec) := by
  have hb16 : base + 4 * j + 16 ≤ mem.bytes.size := by
    have := harr.1; unfold WasmMem.byteLen at this; omega
  have h0 := harr.2 j (by omega)
  have h1 := harr.2 (j + 1) (by omega)
  have h2 := harr.2 (j + 2) (by omega)
  have h3 := harr.2 (j + 3) hj
  unfold WasmMem.loadBytesNat at h0 h1 h2 h3
  have hb0 : base + 4 * j + 4 ≤ mem.bytes.size := by omega
  have hb1 : base + 4 * (j + 1) + 4 ≤ mem.bytes.size := by omega
  have hb2 : base + 4 * (j + 2) + 4 ≤ mem.bytes.size := by omega
  have hb3 : base + 4 * (j + 3) + 4 ≤ mem.bytes.size := by omega
  simp only [hb0, hb1, hb2, hb3, ↓reduceIte, Except.ok.injEq] at h0 h1 h2 h3
  unfold readV128 V128_BYTE_WIDTH WasmMem.loadBytesNat
  simp only [hb16, ↓reduceIte, bind, Except.bind, pure, Except.pure, Except.ok.injEq]
  have hs12 := loadBytesNat_go_split4 mem (base + 4 * j) 12
  have hs8  := loadBytesNat_go_split4 mem (base + 4 * j) 8
  have hs4  := loadBytesNat_go_split4 mem (base + 4 * j) 4
  rw [show (16 : Nat) = 12 + 4 by rfl, hs12,
      show (12 : Nat) = 8 + 4 by rfl, hs8,
      show (8 : Nat) = 4 + 4 by rfl, hs4]
  rw [show base + 4 * j + 4 = base + 4 * (j + 1) by omega,
      show base + 4 * j + 8 = base + 4 * (j + 2) by omega,
      show base + 4 * j + 12 = base + 4 * (j + 3) by omega,
      h0, h1, h2, h3]
  unfold mkI32x4
  have hp4  : (256 ^ 4 : Nat) = 2 ^ 32 := by decide
  have hp8  : (256 ^ 8 : Nat) = 2 ^ 64 := by decide
  have hp12 : (256 ^ 12 : Nat) = 2 ^ 96 := by decide
  rw [hp4, hp8, hp12]
  simp only [UInt32.toNat, Nat.add_assoc]

/-- Exact 1-byte store formula for `WasmMem.storeBytesNat ea 1 v`. -/
private theorem storeBytesNat_one (mem : WasmMem) (ea v : Nat)
    (hb : ea + 1 ≤ mem.bytes.size) :
    mem.storeBytesNat ea 1 v =
      .ok { mem with bytes := mem.bytes.set! ea (UInt8.ofNat (v % 256)) } := by
  unfold WasmMem.storeBytesNat
  simp only [hb, ↓reduceIte, Except.ok.injEq]
  congr 1
  rw [WasmMem.storeBytesNat.go.eq_def]
  simp only [Nat.zero_lt_one, ↓reduceIte, Nat.add_zero]
  rw [WasmMem.storeBytesNat.go.eq_def]
  simp

/-- Helper: single-byte store at `outBase + k` preserves `MemHasU32Array` on a disjoint
    `reqBase` region and advances `MemHasMaskPrefix` from `k` to `k + 1`. -/
private theorem mem_store_step_preserves
    (mem0 mem : WasmMem) (reqBase outBase : Nat) (req : List UInt32) (avail : UInt32)
    (k : Nat) (hk : k < req.length)
    (hdisj : outBase + req.length ≤ reqBase ∨ reqBase + 4 * req.length ≤ outBase)
    (hreq : MemHasU32Array mem reqBase req)
    (hpref : MemHasMaskPrefix mem0 mem outBase req avail k)
    (houtB : outBase + req.length ≤ mem.byteLen) :
    let b := featureMaskMatch (req[k]'hk) avail
    let mem' : WasmMem := { mem with bytes := mem.bytes.set! (outBase + k) b }
    MemHasU32Array mem' reqBase req ∧
    MemHasMaskPrefix mem0 mem' outBase req avail (k + 1) ∧
    outBase + req.length ≤ mem'.byteLen := by
  intro b mem'
  have hsz : mem'.bytes.size = mem.bytes.size := by simp [mem', Array.set!]
  have hlen' : mem'.byteLen = mem.byteLen := hsz
  have hlt : outBase + k < mem.bytes.size := by unfold WasmMem.byteLen at houtB; omega
  have hgetSelf : mem'.bytes.getD (outBase + k) 0 = b := by
    simp [mem', Array.set!, Array.setIfInBounds, hlt, Array.getD]
  have hgetNe : ∀ p, p ≠ outBase + k → mem'.bytes.getD p 0 = mem.bytes.getD p 0 := by
    intro p hne
    by_cases hp : p < mem.bytes.size
    · simp [mem', Array.set!, Array.setIfInBounds, hlt, hp, Array.getD, Array.getElem_set_ne, Ne.symm hne]
    · simp [mem', Array.set!, Array.setIfInBounds, hlt, hp, Array.getD]
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨by rw [hlen']; exact hreq.1, ?_⟩
    intro j hj
    have hload := hreq.2 j hj
    unfold WasmMem.loadBytesNat at hload ⊢
    have hbj : reqBase + 4 * j + 4 ≤ mem.bytes.size := by
      have := hreq.1; unfold WasmMem.byteLen at this; omega
    have hbj' : reqBase + 4 * j + 4 ≤ mem'.bytes.size := by rw [hsz]; exact hbj
    simp only [hbj, ↓reduceIte] at hload
    simp only [hbj', ↓reduceIte]
    have hgoEq : WasmMem.loadBytesNat.go mem' (reqBase + 4 * j) 4 0 =
        WasmMem.loadBytesNat.go mem (reqBase + 4 * j) 4 0 := by
      simp only [WasmMem.loadBytesNat.go]
      rw [hgetNe (reqBase + 4 * j + 3) (by omega),
          hgetNe (reqBase + 4 * j + 2) (by omega),
          hgetNe (reqBase + 4 * j + 1) (by omega),
          hgetNe (reqBase + 4 * j + 0) (by omega)]
    rw [hgoEq]; exact hload
  · refine ⟨hpref.1, by rw [hsz]; exact hpref.2.1, ?_, ?_⟩
    · intro j hj hjr
      by_cases hjk : j = k
      · subst hjk; exact hgetSelf
      · rw [hgetNe (outBase + j) (by omega)]
        exact hpref.2.2.1 j (by omega) hjr
    · intro p hp
      rw [hgetNe p (by omega)]
      exact hpref.2.2.2 p (by omega)
  · rw [hlen']; exact houtB

private theorem list_all_rev {α : Type} {P : α → Prop} {xs : List α}
    (h : ∀ x ∈ xs, P x) : ∀ x ∈ xs.reverse, P x := by
  intro x hx
  exact h x (List.mem_reverse.mp hx)

private theorem list_all_append {α : Type} {P : α → Prop} {xs ys : List α}
    (hx : ∀ x ∈ xs, P x) (hy : ∀ y ∈ ys, P y) : ∀ z ∈ xs ++ ys, P z := by
  intro z hz
  rcases List.mem_append.mp hz with h | h
  · exact hx z h
  · exact hy z h

/-! ## 5. Scalar `maskScalarMod` Proof (`maskScalar_total_correct`) -/

/-- Exact fuel required for `maskScalarMod` on length `n`. -/
def maskScalarFuel (n : Nat) : Nat := 30 * n + 8

private def maskScalarCostStep : WasmCostVec :=
  { alu := 26, mem := 2, branch := 2, mulDiv := 0, call := 0 }

private theorem arr8_get0 (v0 v1 v2 v3 v4 v5 v6 v7 : Val) : (#[v0, v1, v2, v3, v4, v5, v6, v7] : Array Val)[0]? = some v0 := rfl
private theorem arr8_get1 (v0 v1 v2 v3 v4 v5 v6 v7 : Val) : (#[v0, v1, v2, v3, v4, v5, v6, v7] : Array Val)[1]? = some v1 := rfl
private theorem arr8_get2 (v0 v1 v2 v3 v4 v5 v6 v7 : Val) : (#[v0, v1, v2, v3, v4, v5, v6, v7] : Array Val)[2]? = some v2 := rfl
private theorem arr8_get3 (v0 v1 v2 v3 v4 v5 v6 v7 : Val) : (#[v0, v1, v2, v3, v4, v5, v6, v7] : Array Val)[3]? = some v3 := rfl
private theorem arr8_get4 (v0 v1 v2 v3 v4 v5 v6 v7 : Val) : (#[v0, v1, v2, v3, v4, v5, v6, v7] : Array Val)[4]? = some v4 := rfl
private theorem arr8_get5 (v0 v1 v2 v3 v4 v5 v6 v7 : Val) : (#[v0, v1, v2, v3, v4, v5, v6, v7] : Array Val)[5]? = some v5 := rfl
private theorem arr8_get6 (v0 v1 v2 v3 v4 v5 v6 v7 : Val) : (#[v0, v1, v2, v3, v4, v5, v6, v7] : Array Val)[6]? = some v6 := rfl
private theorem arr8_get7 (v0 v1 v2 v3 v4 v5 v6 v7 : Val) : (#[v0, v1, v2, v3, v4, v5, v6, v7] : Array Val)[7]? = some v7 := rfl
private theorem arr8_size (v0 v1 v2 v3 v4 v5 v6 v7 : Val) : (#[v0, v1, v2, v3, v4, v5, v6, v7] : Array Val).size = 8 := rfl

private theorem arr8_set4 (v0 v1 v2 v3 v4 v5 v6 v7 v' : Val) :
    (#[v0, v1, v2, v3, v4, v5, v6, v7] : Array Val).set! 4 v' = #[v0, v1, v2, v3, v', v5, v6, v7] := rfl
private theorem arr8_set5 (v0 v1 v2 v3 v4 v5 v6 v7 v' : Val) :
    (#[v0, v1, v2, v3, v4, v5, v6, v7] : Array Val).set! 5 v' = #[v0, v1, v2, v3, v4, v', v6, v7] := rfl
private theorem arr8_set6 (v0 v1 v2 v3 v4 v5 v6 v7 v' : Val) :
    (#[v0, v1, v2, v3, v4, v5, v6, v7] : Array Val).set! 6 v' = #[v0, v1, v2, v3, v4, v5, v', v7] := rfl
private theorem bv32_one_bne_zero : ((1#32 : BitVec 32) != 0#32) = true := rfl
private theorem bv32_zero_bne_zero : ((0#32 : BitVec 32) != 0#32) = false := rfl

private theorem arr8_set7 (v0 v1 v2 v3 v4 v5 v6 v7 v' : Val) :
    (#[v0, v1, v2, v3, v4, v5, v6, v7] : Array Val).set! 7 v' = #[v0, v1, v2, v3, v4, v5, v6, v'] := rfl

/-- Exact 30-step transition for one scalar iteration `j < req.length` of `maskScalarLoopBody`. -/
private theorem runWasmObsAux_succ (m : WasmModule) (fuel : Nat) (st : ExecState) (revObs : List WasmObsEvent) :
    runWasmObsAux m (fuel + 1) st revObs =
      match stepWasmObs m st with
      | .cont st' evs => runWasmObsAux m fuel st' (evs.reverse ++ revObs)
      | .halt vals mem cost evs => .ok vals mem cost (evs.reverse ++ revObs).reverse
      | .trap kind mem cost evs => .trap kind mem cost (evs.reverse ++ revObs).reverse := rfl

private theorem runSimdObsAux_succ (m : WasmSimdModule) (fuel : Nat) (st : ExecStateSimd) (revObs : List WasmSimdObsEvent) :
    runSimdObsAux m (fuel + 1) st revObs =
      match stepSimdObs m st with
      | .cont st' evs => runSimdObsAux m fuel st' (evs.reverse ++ revObs)
      | .halt vals mem cost evs => .ok vals mem cost (evs.reverse ++ revObs).reverse
      | .trap kind mem cost evs => .trap kind mem cost (evs.reverse ++ revObs).reverse := rfl

private theorem maskScalar_iter_step
    (mem : WasmMem) (req_ptr out_ptr : BitVec 32) (req : List UInt32) (avail : UInt32)
    (hreq : MemHasU32Array mem req_ptr.toNat req)
    (houtB : out_ptr.toNat + req.length ≤ mem.byteLen)
    (hreq32 : req_ptr.toNat + 4 * req.length < 2 ^ 32)
    (hout32 : out_ptr.toNat + req.length < 2 ^ 32)
    (j : Nat) (hj : j < req.length) (rPrev mPrev : BitVec 32) (cnt : Nat)
    (hcnt : cnt ≤ j)
    (cost : WasmCostVec) (restLabels : List LabelFrame) (fuel : Nat)
    (revObs : List WasmObsEvent) :
    let b := featureMaskMatch (req[j]'hj) avail
    let mem' : WasmMem := { mem with bytes := mem.bytes.set! (out_ptr.toNat + j) b }
    let locs0 : Array Val := #[.i32 req_ptr, .i32 out_ptr, .i32 (BitVec.ofNat 32 req.length),
                               .i32 avail.toBitVec, .i32 (BitVec.ofNat 32 j),
                               .i32 rPrev, .i32 mPrev, .i32 (BitVec.ofNat 32 cnt)]
    let lf0 : LabelFrame := { kind := .loop maskScalarLoopBody, arity := 0, resultArity := 0,
                              vals := [], rest := maskScalarLoopBody }
    let st0 : ExecState := { mem := mem, cost := cost,
                             frames := [{ locals := locs0, resultArity := 1, labels := lf0 :: restLabels }] }
    let locs1 : Array Val := #[.i32 req_ptr, .i32 out_ptr, .i32 (BitVec.ofNat 32 req.length),
                               .i32 avail.toBitVec, .i32 (BitVec.ofNat 32 (j + 1)),
                               .i32 (req[j]'hj).toBitVec, .i32 (BitVec.ofNat 32 b.toNat),
                               .i32 (BitVec.ofNat 32 (cnt + b.toNat))]
    let st1 : ExecState := { mem := mem', cost := cost.add maskScalarCostStep,
                             frames := [{ locals := locs1, resultArity := 1, labels := lf0 :: restLabels }] }
    let evs : List WasmObsEvent :=
      [ .branch false
      , .memLoad (req_ptr.toNat + 4 * j) 4
      , .memStore (out_ptr.toNat + j) 1
      , .br 0 ]
    runWasmObsAux maskScalarMod (fuel + 30) st0 revObs =
      runWasmObsAux maskScalarMod fuel st1 (evs.reverse ++ revObs) := by
  intro b mem' locs0 lf0 st0 locs1 st1 evs
  have hn32 : req.length < 2 ^ 32 := by omega
  have hj32 : j < 2 ^ 32 := by omega
  have hj1_32 : j + 1 < 2 ^ 32 := by omega
  have h4j32 : 4 * j < 2 ^ 32 := by omega
  have hreqAdd : req_ptr.toNat + 4 * j < 2 ^ 32 := by omega
  have houtAdd : out_ptr.toNat + j < 2 ^ 32 := by omega
  have hnotge : ¬ ((BitVec.ofNat 32 j).toNat ≥ (BitVec.ofNat 32 req.length).toNat) := by
    rw [bv32_ofNat_toNat j hj32, bv32_ofNat_toNat req.length hn32]; omega
  have hshl : BitVec.shiftLeft (BitVec.ofNat 32 j) ((2#32 : BitVec 32).toNat % 32) =
      BitVec.ofNat 32 (4 * j) := bv32_shl2_eq j h4j32
  have hreqEa : (req_ptr + BitVec.ofNat 32 (4 * j)).toNat + 0 = req_ptr.toNat + 4 * j := by
    rw [bv32_add_toNat req_ptr (4 * j) hreqAdd, Nat.add_zero]
  have houtEa : (out_ptr + BitVec.ofNat 32 j).toNat + 0 = out_ptr.toNat + j := by
    rw [bv32_add_toNat out_ptr j houtAdd, Nat.add_zero]
  have hload : mem.loadBytesNat (req_ptr.toNat + 4 * j) 4 = .ok (req[j]'hj).toNat := hreq.2 j hj
  have hstoreB : out_ptr.toNat + j + 1 ≤ mem.bytes.size := by
    unfold WasmMem.byteLen at houtB; omega
  have hbLe : b.toNat ≤ 1 := featureMaskMatch_toNat_le_one (req[j]'hj) avail
  have hcnt32 : cnt + b.toNat < 2 ^ 32 := by omega
  have hmEq : (if ((req[j]'hj).toBitVec &&& avail.toBitVec) == (req[j]'hj).toBitVec
               then (1#32 : BitVec 32) else 0#32) = BitVec.ofNat 32 b.toNat :=
    mask_match_bv_to_nat (req[j]'hj) avail
  have hstore : mem.storeBytesNat (out_ptr.toNat + j) 1 (BitVec.ofNat 32 b.toNat).toNat = .ok mem' := by
    rw [storeBytesNat_one mem (out_ptr.toNat + j) _ hstoreB]
    have hbmod : (BitVec.ofNat 32 b.toNat).toNat % 256 = b.toNat := by
      rw [bv32_ofNat_toNat b.toNat (by omega)]; omega
    have hu8 : UInt8.ofNat b.toNat = b := UInt8.ofNat_toNat
    simp only [mem', hbmod, hu8]
  have hcntAdd : BitVec.ofNat 32 cnt + BitVec.ofNat 32 b.toNat = BitVec.ofNat 32 (cnt + b.toNat) :=
    bv32_add_ofNat cnt b.toNat hcnt32
  have hjInc : BitVec.ofNat 32 j + 1#32 = BitVec.ofNat 32 (j + 1) := by
    simpa using bv32_add_ofNat j 1 hj1_32
  simp only [maskScalarLoopBody, st0, lf0, locs0, st1, locs1, evs]
  rw [show fuel + 30 = (fuel + 29) + 1 by omega, runWasmObsAux_succ]; simp only [stepWasmObs, arr8_get4, updateTopLabel]
  rw [show fuel + 29 = (fuel + 28) + 1 by omega, runWasmObsAux_succ]; simp only [stepWasmObs, arr8_get2, updateTopLabel]
  rw [show fuel + 28 = (fuel + 27) + 1 by omega, runWasmObsAux_succ]; simp only [stepWasmObs, updateTopLabel, boolToI32, decide_eq_false hnotge, Bool.false_eq_true, ↓reduceIte]
  rw [show fuel + 27 = (fuel + 26) + 1 by omega, runWasmObsAux_succ]; simp only [stepWasmObs, bv32_zero_bne_zero, Bool.false_eq_true, ↓reduceIte, updateTopLabel]
  rw [show fuel + 26 = (fuel + 25) + 1 by omega, runWasmObsAux_succ]; simp only [stepWasmObs, arr8_get0, updateTopLabel]
  rw [show fuel + 25 = (fuel + 24) + 1 by omega, runWasmObsAux_succ]; simp only [stepWasmObs, arr8_get4, updateTopLabel]
  rw [show fuel + 24 = (fuel + 23) + 1 by omega, runWasmObsAux_succ]; simp only [stepWasmObs, updateTopLabel]
  rw [show fuel + 23 = (fuel + 22) + 1 by omega, runWasmObsAux_succ]; simp only [stepWasmObs, updateTopLabel, hshl]
  rw [show fuel + 22 = (fuel + 21) + 1 by omega, runWasmObsAux_succ]; simp only [stepWasmObs, updateTopLabel]
  rw [show fuel + 21 = (fuel + 20) + 1 by omega, runWasmObsAux_succ]; simp only [stepWasmObs, execLoad, updateTopLabel, hreqEa, hload, u32_ofNat_toNat]
  rw [show fuel + 20 = (fuel + 19) + 1 by omega, runWasmObsAux_succ]; simp only [stepWasmObs, arr8_size, show (5 : Nat) < 8 by decide, ↓reduceIte, arr8_set5]
  rw [show fuel + 19 = (fuel + 18) + 1 by omega, runWasmObsAux_succ]; simp only [stepWasmObs, arr8_get3, updateTopLabel]
  rw [show fuel + 18 = (fuel + 17) + 1 by omega, runWasmObsAux_succ]; simp only [stepWasmObs, updateTopLabel]
  rw [show fuel + 17 = (fuel + 16) + 1 by omega, runWasmObsAux_succ]; simp only [stepWasmObs, arr8_get5, updateTopLabel]
  rw [show fuel + 16 = (fuel + 15) + 1 by omega, runWasmObsAux_succ]; simp only [stepWasmObs, updateTopLabel, boolToI32, hmEq]
  rw [show fuel + 15 = (fuel + 14) + 1 by omega, runWasmObsAux_succ]; simp only [stepWasmObs, arr8_size, show (6 : Nat) < 8 by decide, ↓reduceIte, arr8_set6]
  rw [show fuel + 14 = (fuel + 13) + 1 by omega, runWasmObsAux_succ]; simp only [stepWasmObs, arr8_get1, updateTopLabel]
  rw [show fuel + 13 = (fuel + 12) + 1 by omega, runWasmObsAux_succ]; simp only [stepWasmObs, arr8_get4, updateTopLabel]
  rw [show fuel + 12 = (fuel + 11) + 1 by omega, runWasmObsAux_succ]; simp only [stepWasmObs, updateTopLabel]
  rw [show fuel + 11 = (fuel + 10) + 1 by omega, runWasmObsAux_succ]; simp only [stepWasmObs, arr8_get6, updateTopLabel]
  rw [show fuel + 10 = (fuel + 9) + 1 by omega, runWasmObsAux_succ]; simp only [stepWasmObs, execStore32, updateTopLabel, houtEa, hstore]
  rw [show fuel + 9 = (fuel + 8) + 1 by omega, runWasmObsAux_succ]; simp only [stepWasmObs, arr8_get7, updateTopLabel]
  rw [show fuel + 8 = (fuel + 7) + 1 by omega, runWasmObsAux_succ]; simp only [stepWasmObs, arr8_get6, updateTopLabel]
  rw [show fuel + 7 = (fuel + 6) + 1 by omega, runWasmObsAux_succ]; simp only [stepWasmObs, updateTopLabel, hcntAdd]
  rw [show fuel + 6 = (fuel + 5) + 1 by omega, runWasmObsAux_succ]; simp only [stepWasmObs, arr8_size, show (7 : Nat) < 8 by decide, ↓reduceIte, arr8_set7]
  rw [show fuel + 5 = (fuel + 4) + 1 by omega, runWasmObsAux_succ]; simp only [stepWasmObs, arr8_get4, updateTopLabel]
  rw [show fuel + 4 = (fuel + 3) + 1 by omega, runWasmObsAux_succ]; simp only [stepWasmObs, updateTopLabel]
  rw [show fuel + 3 = (fuel + 2) + 1 by omega, runWasmObsAux_succ]; simp only [stepWasmObs, updateTopLabel, hjInc]
  rw [show fuel + 2 = (fuel + 1) + 1 by omega, runWasmObsAux_succ]; simp only [stepWasmObs, arr8_size, show (4 : Nat) < 8 by decide, ↓reduceIte, arr8_set4]
  rw [runWasmObsAux_succ]; simp only [stepWasmObs, execBranch, List.getElem?_cons_zero]
  have hcost : (((((((((((((((((((((((((((((cost.add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { branch := 1 }).add
      { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { mem := 1 }).add
      { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add
      { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { mem := 1 }).add { alu := 1 }).add
      { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add
      { alu := 1 }).add { branch := 1 } = cost.add maskScalarCostStep := by
    cases cost; simp [WasmCostVec.add, maskScalarCostStep]
  simp only [hcost, List.nil_append, List.reverse_cons, List.reverse_nil,
             List.cons_append, List.take_zero, List.drop_succ_cons, List.drop_zero,
             ↓reduceIte, Nat.not_lt_zero]

/-- Loop-invariant induction for `maskScalarMod` over remaining `rem = n - j` elements. -/
private theorem maskScalar_loop_ind
    (mem0 : WasmMem) (req_ptr out_ptr : BitVec 32) (req : List UInt32) (avail : UInt32)
    (hdisj : out_ptr.toNat + req.length ≤ req_ptr.toNat ∨
             req_ptr.toNat + 4 * req.length ≤ out_ptr.toNat)
    (hreq32 : req_ptr.toNat + 4 * req.length < 2 ^ 32)
    (hout32 : out_ptr.toNat + req.length < 2 ^ 32)
    (blockFrame funcFrame : LabelFrame)
    (hblk : blockFrame.kind = .block ∧ blockFrame.arity = 0)
    (hfunc : funcFrame = { kind := .func, arity := 1, resultArity := 1, vals := [], rest := [.local_get 7] }) :
    ∀ (rem j : Nat), j + rem = req.length → ∀ (mem : WasmMem),
      MemHasU32Array mem req_ptr.toNat req →
      MemHasMaskPrefix mem0 mem out_ptr.toNat req avail j →
      out_ptr.toNat + req.length ≤ mem.byteLen →
      ∀ (rPrev mPrev : BitVec 32)
      (cost : WasmCostVec) (revObs : List WasmObsEvent) (fuel : Nat),
      30 * rem + 6 ≤ fuel →
      (∀ ev ∈ revObs, MaskScalarObsSafe req_ptr.toNat out_ptr.toNat req.length ev) →
      let cnt := featureMaskMatchCount (req.take j) avail
      let locs : Array Val := #[.i32 req_ptr, .i32 out_ptr, .i32 (BitVec.ofNat 32 req.length),
                                .i32 avail.toBitVec, .i32 (BitVec.ofNat 32 j),
                                .i32 rPrev, .i32 mPrev, .i32 (BitVec.ofNat 32 cnt)]
      let lf : LabelFrame := { kind := .loop maskScalarLoopBody, arity := 0, resultArity := 0,
                               vals := [], rest := maskScalarLoopBody }
      let st : ExecState := { mem := mem, cost := cost,
                              frames := [{ locals := locs, resultArity := 1, labels := [lf, blockFrame, funcFrame] }] }
      ∃ memFinal finalCost finalObs,
        runWasmObsAux maskScalarMod fuel st revObs =
          .ok [.i32 (BitVec.ofNat 32 (featureMaskMatchCount req avail))] memFinal finalCost finalObs ∧
        MemHasMaskPrefix mem0 memFinal out_ptr.toNat req avail req.length ∧
        finalCost.total = cost.total + 30 * rem + 5 ∧
        (∀ ev ∈ finalObs, MaskScalarObsSafe req_ptr.toNat out_ptr.toNat req.length ev) := by
  intro rem
  induction rem with
  | zero =>
    intro j hsum mem hreq hpref houtB rPrev mPrev cost revObs fuel hfuel hobs
    have hjEq : j = req.length := by omega
    subst hjEq
    have hge : (BitVec.ofNat 32 req.length).toNat ≥ (BitVec.ofNat 32 req.length).toNat := Nat.le_refl _
    obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 6 := ⟨fuel - 6, by omega⟩
    dsimp only
    rw [List.take_length, hfunc]
    rw [show f' + 6 = (f' + 5) + 1 by omega]; unfold runWasmObsAux; simp only [stepWasmObs, maskScalarLoopBody, arr8_get4, updateTopLabel]
    rw [show f' + 5 = (f' + 4) + 1 by omega]; unfold runWasmObsAux; simp only [stepWasmObs, arr8_get2, updateTopLabel]
    rw [show f' + 4 = (f' + 3) + 1 by omega]; unfold runWasmObsAux; simp only [stepWasmObs, updateTopLabel, boolToI32, decide_eq_true hge, ↓reduceIte]
    rw [show f' + 3 = (f' + 2) + 1 by omega]; unfold runWasmObsAux
    simp only [stepWasmObs, bv32_one_bne_zero, ↓reduceIte, execBranch, List.getElem?_cons_succ, List.getElem?_cons_zero,
               hblk.1, hblk.2, Nat.not_lt_zero, List.take_zero, List.drop_succ_cons,
               List.drop_zero, List.nil_append]
    rw [show f' + 2 = (f' + 1) + 1 by omega]; unfold runWasmObsAux; simp only [stepWasmObs, arr8_get7, updateTopLabel]
    rw [show f' + 1 = f' + 1 by rfl]; unfold runWasmObsAux
    simp only [stepWasmObs, finishCallFrame, List.length_cons, List.length_nil,
               Nat.not_lt_of_ge (Nat.le_refl 1), ↓reduceIte, List.take_succ_cons, List.take_zero,
               List.reverse_cons, List.reverse_nil, List.nil_append]
    refine ⟨mem, _, _, rfl, hpref, ?_, ?_⟩
    · cases cost; simp [WasmCostVec.add, WasmCostVec.total]; omega
    · intro ev hev
      simp only [List.mem_reverse, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hev
      rcases hev with rfl | rfl | rfl | rfl | hprev
      · trivial
      · trivial
      · trivial
      · trivial
      · exact hobs ev hprev
  | succ rem' ih =>
    intro j hsum mem hreq hpref houtB rPrev mPrev cost revObs fuel hfuel hobs
    have hj : j < req.length := by omega
    have hcntLe : featureMaskMatchCount (req.take j) avail ≤ j := by
      have h := featureMaskMatchCount_le_length (req.take j) avail
      simp [List.length_take] at h; omega
    obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 30 := ⟨fuel - 30, by omega⟩
    dsimp only
    rw [maskScalar_iter_step mem req_ptr out_ptr req avail hreq houtB hreq32 hout32
        j hj rPrev mPrev _ hcntLe cost [blockFrame, funcFrame] f' revObs]
    rw [← featureMaskMatchCount_take_succ req avail j hj]
    obtain ⟨hreq', hpref', houtB'⟩ :=
      mem_store_step_preserves mem0 mem req_ptr.toNat out_ptr.toNat req avail j hj hdisj hreq hpref houtB
    have hobs' : ∀ ev ∈ ([ WasmObsEvent.branch false
                         , WasmObsEvent.memLoad (req_ptr.toNat + 4 * j) 4
                         , WasmObsEvent.memStore (out_ptr.toNat + j) 1
                         , WasmObsEvent.br 0 ].reverse ++ revObs),
        MaskScalarObsSafe req_ptr.toNat out_ptr.toNat req.length ev := by
      apply list_all_append _ hobs
      apply list_all_rev
      intro ev hev
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl
      · trivial
      · exact ⟨Nat.le_add_right _ _, by omega⟩
      · exact ⟨Nat.le_add_right _ _, by omega⟩
      · trivial
    obtain ⟨mf, fc, fo, hrun, hprefF, hcost, hsafe⟩ :=
      ih (j + 1) (by omega) _ hreq' hpref' houtB' _ _ (cost.add maskScalarCostStep) _ f' (by omega) hobs'
    refine ⟨mf, fc, fo, hrun, hprefF, ?_, hsafe⟩
    have hstepTot : (cost.add maskScalarCostStep).total = cost.total + 30 := by
      cases cost; simp [WasmCostVec.add, WasmCostVec.total, maskScalarCostStep]; omega
    omega

/-- Top-level total correctness theorem for scalar `maskScalarMod` (`wasm_int`):
    for EVERY valid input of ANY length `n` within disjoint memory bounds,
    `maskScalarMod` halts cleanly returning exact `featureMaskMatchCount req avail`,
    writes the EXACT stable ordered `featureMaskBatchSpec req avail` to
    `[out_ptr, out_ptr + n)`, leaves all other bytes untouched, incurs ZERO OOB
    accesses, and satisfies `cost.total ≤ 30 * n + 7`. -/
theorem maskScalar_total_correct
    (mem : WasmMem) (req_ptr out_ptr : BitVec 32) (req : List UInt32) (avail : UInt32)
    (hin : MaskBatchInput mem req_ptr out_ptr req)
    (fuel : Nat) (hfuel : maskScalarFuel req.length ≤ fuel) :
    ∃ memFinal cost obs,
      execModuleObs maskScalarMod "mask_batch"
        [.i32 req_ptr, .i32 out_ptr, .i32 (BitVec.ofNat 32 req.length), .i32 avail.toBitVec] mem fuel =
        .ok [.i32 (BitVec.ofNat 32 (featureMaskMatchCount req avail))] memFinal cost obs ∧
      MemHasMaskPrefix mem memFinal out_ptr.toNat req avail req.length ∧
      (∀ (j : Nat) (hj : j < req.length),
        memFinal.bytes.getD (out_ptr.toNat + j) 0 =
          (featureMaskBatchSpec req avail)[j]'(by rw [featureMaskBatchSpec_length]; exact hj)) ∧
      cost.total ≤ 30 * req.length + 7 ∧
      (∀ ev ∈ obs, MaskScalarObsSafe req_ptr.toNat out_ptr.toNat req.length ev) := by
  unfold execModuleObs
  have hfind : findExportedFunc maskScalarMod "mask_batch" = some 0 := rfl
  have hinit : initExecState maskScalarMod 0
      [.i32 req_ptr, .i32 out_ptr, .i32 (BitVec.ofNat 32 req.length), .i32 avail.toBitVec] mem =
      some { mem := mem, cost := WasmCostVec.zero,
             frames := [{ locals := #[.i32 req_ptr, .i32 out_ptr, .i32 (BitVec.ofNat 32 req.length), .i32 avail.toBitVec,
                                      .i32 0#32, .i32 0#32, .i32 0#32, .i32 0#32],
                          resultArity := 1,
                          labels := [{ kind := .func, arity := 1, resultArity := 1, vals := [],
                                       rest := [ .block .empty [ .loop .empty maskScalarLoopBody ], .local_get 7 ] }] }] } := rfl
  rw [hfind]; dsimp only; rw [hinit]
  dsimp only [runWasmObs]
  unfold maskScalarFuel at hfuel
  obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 2 := ⟨fuel - 2, by omega⟩
  rw [show f' + 2 = (f' + 1) + 1 by omega]; unfold runWasmObsAux; simp only [stepWasmObs, BlockType.arity]
  rw [show f' + 1 = f' + 1 by rfl]; unfold runWasmObsAux; simp only [stepWasmObs, BlockType.arity]
  let blkFr : LabelFrame := { kind := .block, arity := 0, resultArity := 0, vals := [], rest := [] }
  let fnFr : LabelFrame := { kind := .func, arity := 1, resultArity := 1, vals := [], rest := [.local_get 7] }
  have hpref0 : MemHasMaskPrefix mem mem out_ptr.toNat req avail 0 :=
    ⟨rfl, rfl, fun _ hj _ => by omega, fun _ _ => rfl⟩
  obtain ⟨mf, fc, fo, hrun, hprefF, hcost, hsafe⟩ :=
    maskScalar_loop_ind mem req_ptr out_ptr req avail hin.disjoint hin.reqAddr32 hin.outAddr32
      blkFr fnFr ⟨rfl, rfl⟩ rfl
      req.length 0 (by omega) mem hin.reqMem hpref0 hin.outInBounds 0#32 0#32
      ((WasmCostVec.zero.add { branch := 1 }).add { branch := 1 }) [] f' (by omega)
      (by intro ev hev; simp at hev)
  have hzeroTake : BitVec.ofNat 32 (featureMaskMatchCount (req.take 0) avail) = 0#32 := rfl
  have hzero32 : BitVec.ofNat 32 0 = 0#32 := rfl
  rw [hzeroTake, hzero32] at hrun
  refine ⟨mf, fc, fo, ?_, hprefF, ?_, ?_, hsafe⟩
  · simpa [blkFr, fnFr] using hrun
  · intro j hj
    rw [featureMaskBatchSpec_getElem req avail j hj]
    exact hprefF.2.2.1 j hj hj
  · have hinitCost : ((WasmCostVec.zero.add { branch := 1 }).add { branch := 1 }).total = 2 := rfl
    omega

/-! ## 6. Vector `maskSimdMod` Proof (`maskSimd_total_correct` & `maskSimd_executes_simd_hotpath`) -/

/-- Exact fuel required for `maskSimdMod` on length `n`. -/
def maskSimdFuel (n : Nat) : Nat := 80 * (n / 4) + 30 * (n % 4) + 25

private def maskSimdLaneCostStep : WasmSimdCostVec :=
  { alu := 12, mem := 1, branch := 0, mulDiv := 0, call := 0, simd := 1 }

private def maskSimdVecCostStep : WasmSimdCostVec :=
  { alu := 67, mem := 5, branch := 2, mulDiv := 0, call := 0, simd := 7 }

private def maskSimdTailCostStep : WasmSimdCostVec :=
  { alu := 26, mem := 2, branch := 2, mulDiv := 0, call := 0, simd := 0 }

private theorem arr11_get0 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 : ValSimd) : (#[v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] : Array ValSimd)[0]? = some v0 := rfl
private theorem arr11_get1 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 : ValSimd) : (#[v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] : Array ValSimd)[1]? = some v1 := rfl
private theorem arr11_get2 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 : ValSimd) : (#[v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] : Array ValSimd)[2]? = some v2 := rfl
private theorem arr11_get3 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 : ValSimd) : (#[v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] : Array ValSimd)[3]? = some v3 := rfl
private theorem arr11_get4 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 : ValSimd) : (#[v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] : Array ValSimd)[4]? = some v4 := rfl
private theorem arr11_get5 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 : ValSimd) : (#[v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] : Array ValSimd)[5]? = some v5 := rfl
private theorem arr11_get6 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 : ValSimd) : (#[v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] : Array ValSimd)[6]? = some v6 := rfl
private theorem arr11_get7 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 : ValSimd) : (#[v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] : Array ValSimd)[7]? = some v7 := rfl
private theorem arr11_get8 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 : ValSimd) : (#[v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] : Array ValSimd)[8]? = some v8 := rfl
private theorem arr11_get9 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 : ValSimd) : (#[v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] : Array ValSimd)[9]? = some v9 := rfl
private theorem arr11_get10 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 : ValSimd) : (#[v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] : Array ValSimd)[10]? = some v10 := rfl
private theorem arr11_size (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 : ValSimd) : (#[v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] : Array ValSimd).size = 11 := rfl

private theorem arr11_set4 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v' : ValSimd) :
    (#[v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] : Array ValSimd).set! 4 v' =
      #[v0, v1, v2, v3, v', v5, v6, v7, v8, v9, v10] := rfl
private theorem arr11_set5 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v' : ValSimd) :
    (#[v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] : Array ValSimd).set! 5 v' =
      #[v0, v1, v2, v3, v4, v', v6, v7, v8, v9, v10] := rfl
private theorem arr11_set6 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v' : ValSimd) :
    (#[v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] : Array ValSimd).set! 6 v' =
      #[v0, v1, v2, v3, v4, v5, v', v7, v8, v9, v10] := rfl
private theorem arr11_set7 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v' : ValSimd) :
    (#[v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] : Array ValSimd).set! 7 v' =
      #[v0, v1, v2, v3, v4, v5, v6, v', v8, v9, v10] := rfl
private theorem arr11_set8 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v' : ValSimd) :
    (#[v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] : Array ValSimd).set! 8 v' =
      #[v0, v1, v2, v3, v4, v5, v6, v7, v', v9, v10] := rfl
private theorem arr11_set9 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v' : ValSimd) :
    (#[v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] : Array ValSimd).set! 9 v' =
      #[v0, v1, v2, v3, v4, v5, v6, v7, v8, v', v10] := rfl
private theorem arr11_set10 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v' : ValSimd) :
    (#[v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] : Array ValSimd).set! 10 v' =
      #[v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v'] := rfl

/-- Compositional 14-step lemma for ONE lane `k < 4` of `maskSimdLaneStore k`. -/
private theorem maskSimd_lane_step
    (m : WasmSimdModule) (mem : WasmMem) (req_ptr out_ptr : BitVec 32) (n : Nat) (avail : UInt32)
    (j laneIdx offIdx : Nat) (hlane : laneIdx < 4) (cnt : Nat) (mPrev rPrev : BitVec 32)
    (vavail vreq veq : BitVec 128) (b : UInt8)
    (houtAdd : out_ptr.toNat + j < 2 ^ 32)
    (hstoreB : out_ptr.toNat + j + offIdx + 1 ≤ mem.bytes.size)
    (hb : (extractLaneI32x4 veq laneIdx &&& 1#32) = BitVec.ofNat 32 b.toNat)
    (hbLe : b.toNat ≤ 1)
    (hcnt32 : cnt + b.toNat < 2 ^ 32)
    (cost : WasmSimdCostVec) (kind : LabelKindSimd) (tailInstrs : List InstrSimd)
    (restLabels : List LabelFrameSimd) (fuel : Nat) (revObs : List WasmSimdObsEvent) :
    let mem' : WasmMem := { mem with bytes := mem.bytes.set! (out_ptr.toNat + j + offIdx) b }
    let locs0 : Array ValSimd :=
      #[.i32 req_ptr, .i32 out_ptr, .i32 (BitVec.ofNat 32 n), .i32 avail.toBitVec,
        .i32 (BitVec.ofNat 32 j), .i32 (BitVec.ofNat 32 cnt), .i32 mPrev, .i32 rPrev,
        .v128 vavail, .v128 vreq, .v128 veq]
    let locs1 : Array ValSimd :=
      #[.i32 req_ptr, .i32 out_ptr, .i32 (BitVec.ofNat 32 n), .i32 avail.toBitVec,
        .i32 (BitVec.ofNat 32 j), .i32 (BitVec.ofNat 32 (cnt + b.toNat)),
        .i32 (BitVec.ofNat 32 b.toNat), .i32 rPrev,
        .v128 vavail, .v128 vreq, .v128 veq]
    let laneInstrs : List InstrSimd :=
      [ .local_get 10, .i32x4_extract_lane laneIdx, .i32_const 1#32, .i32_and, .local_set 6
      , .local_get 1, .local_get 4, .i32_add, .local_get 6, .i32_store8 { align := 0, offset := offIdx }
      , .local_get 5, .local_get 6, .i32_add, .local_set 5 ]
    let lf0 : LabelFrameSimd := { kind := kind, arity := 0, resultArity := 0, vals := [],
                                  rest := laneInstrs ++ tailInstrs }
    let lf1 : LabelFrameSimd := { kind := kind, arity := 0, resultArity := 0, vals := [],
                                  rest := tailInstrs }
    let st0 : ExecStateSimd := { mem := mem, cost := cost,
                                 frames := [{ locals := locs0, resultArity := 1, labels := lf0 :: restLabels }] }
    let st1 : ExecStateSimd := { mem := mem', cost := cost.add maskSimdLaneCostStep,
                                 frames := [{ locals := locs1, resultArity := 1, labels := lf1 :: restLabels }] }
    runSimdObsAux m (fuel + 14) st0 revObs =
      runSimdObsAux m fuel st1 ([WasmSimdObsEvent.memStore (out_ptr.toNat + j + offIdx) 1].reverse ++ revObs) := by
  intro mem' locs0 locs1 laneInstrs lf0 lf1 st0 st1
  have houtEa : (out_ptr + BitVec.ofNat 32 j).toNat + offIdx = out_ptr.toNat + j + offIdx := by
    rw [bv32_add_toNat out_ptr j houtAdd]
  have hstore : mem.storeBytesNat (out_ptr.toNat + j + offIdx) 1 (BitVec.ofNat 32 b.toNat).toNat = .ok mem' := by
    rw [storeBytesNat_one mem (out_ptr.toNat + j + offIdx) _ hstoreB]
    have hbmod : (BitVec.ofNat 32 b.toNat).toNat % 256 = b.toNat := by
      rw [bv32_ofNat_toNat b.toNat (by omega)]; omega
    have hu8 : UInt8.ofNat b.toNat = b := UInt8.ofNat_toNat
    simp only [mem', hbmod, hu8]
  have hcntAdd : BitVec.ofNat 32 cnt + BitVec.ofNat 32 b.toNat = BitVec.ofNat 32 (cnt + b.toNat) :=
    bv32_add_ofNat cnt b.toNat hcnt32
  simp only [laneInstrs, List.cons_append, List.nil_append, st0, st1, lf0, lf1, locs0, locs1]
  rw [show fuel + 14 = (fuel + 13) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, arr11_get10, updateTopLabelSimd]
  rw [show fuel + 13 = (fuel + 12) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, hlane, ↓reduceIte, updateTopLabelSimd]
  rw [show fuel + 12 = (fuel + 11) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
  rw [show fuel + 11 = (fuel + 10) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd, hb]
  rw [show fuel + 10 = (fuel + 9) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, arr11_size, show (6 : Nat) < 11 by decide, ↓reduceIte, arr11_set6]
  rw [show fuel + 9 = (fuel + 8) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, arr11_get1, updateTopLabelSimd]
  rw [show fuel + 8 = (fuel + 7) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, arr11_get4, updateTopLabelSimd]
  rw [show fuel + 7 = (fuel + 6) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
  rw [show fuel + 6 = (fuel + 5) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, arr11_get6, updateTopLabelSimd]
  rw [show fuel + 5 = (fuel + 4) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, execStore32Simd, updateTopLabelSimd, houtEa, hstore]
  rw [show fuel + 4 = (fuel + 3) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, arr11_get5, updateTopLabelSimd]
  rw [show fuel + 3 = (fuel + 2) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, arr11_get6, updateTopLabelSimd]
  rw [show fuel + 2 = (fuel + 1) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd, hcntAdd]
  rw [runSimdObsAux_succ]; simp only [stepSimdObs, arr11_size, show (5 : Nat) < 11 by decide, ↓reduceIte, arr11_set5]
  have hcost : (((((((((((((cost.add { alu := 1 }).add { simd := 1 }).add { alu := 1 }).add { alu := 1 }).add
      { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { mem := 1 }).add
      { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 } = cost.add maskSimdLaneCostStep := by
    cases cost; simp [WasmSimdCostVec.add, maskSimdLaneCostStep]
  simp only [hcost, List.nil_append, List.reverse_cons, List.reverse_nil, List.cons_append]

/-- Exact 80-step transition for one 4-wide SIMD iteration (`j + 4 ≤ req.length`) of `maskSimdVecBody`. -/
private theorem maskSimd_vec_iter_step
    (m : WasmSimdModule)
    (mem0 mem : WasmMem) (req_ptr out_ptr : BitVec 32) (req : List UInt32) (avail : UInt32)
    (hdisj : out_ptr.toNat + req.length ≤ req_ptr.toNat ∨
             req_ptr.toNat + 4 * req.length ≤ out_ptr.toNat)
    (hreq32 : req_ptr.toNat + 4 * req.length < 2 ^ 32)
    (hout32 : out_ptr.toNat + req.length < 2 ^ 32)
    (hreq : MemHasU32Array mem req_ptr.toNat req)
    (hpref : MemHasMaskPrefix mem0 mem out_ptr.toNat req avail j)
    (houtB : out_ptr.toNat + req.length ≤ mem.byteLen)
    (hj : j + 3 < req.length) (mPrev rPrev : BitVec 32) (vreqPrev veqPrev : BitVec 128)
    (cost : WasmSimdCostVec) (restLabels : List LabelFrameSimd) (fuel : Nat)
    (revObs : List WasmSimdObsEvent) :
    let vavail := mkI32x4 avail.toBitVec avail.toBitVec avail.toBitVec avail.toBitVec
    let cnt0 := featureMaskMatchCount (req.take j) avail
    let b0 := featureMaskMatch (req[j]'(by omega)) avail
    let b1 := featureMaskMatch (req[j + 1]'(by omega)) avail
    let b2 := featureMaskMatch (req[j + 2]'(by omega)) avail
    let b3 := featureMaskMatch (req[j + 3]'hj) avail
    let mem1 : WasmMem := { mem with bytes := mem.bytes.set! (out_ptr.toNat + j) b0 }
    let mem2 : WasmMem := { mem1 with bytes := mem1.bytes.set! (out_ptr.toNat + j + 1) b1 }
    let mem3 : WasmMem := { mem2 with bytes := mem2.bytes.set! (out_ptr.toNat + j + 2) b2 }
    let mem4 : WasmMem := { mem3 with bytes := mem3.bytes.set! (out_ptr.toNat + j + 3) b3 }
    let locs0 : Array ValSimd :=
      #[.i32 req_ptr, .i32 out_ptr, .i32 (BitVec.ofNat 32 req.length), .i32 avail.toBitVec,
        .i32 (BitVec.ofNat 32 j), .i32 (BitVec.ofNat 32 cnt0), .i32 mPrev, .i32 rPrev,
        .v128 vavail, .v128 vreqPrev, .v128 veqPrev]
    let lf0 : LabelFrameSimd := { kind := .loop maskSimdVecBody, arity := 0, resultArity := 0,
                                  vals := [], rest := maskSimdVecBody }
    let st0 : ExecStateSimd := { mem := mem, cost := cost,
                                 frames := [{ locals := locs0, resultArity := 1, labels := lf0 :: restLabels }] }
    let evs : List WasmSimdObsEvent :=
      [ .branch false
      , .memLoad16 (req_ptr.toNat + 4 * j)
      , .memStore (out_ptr.toNat + j) 1
      , .memStore (out_ptr.toNat + j + 1) 1
      , .memStore (out_ptr.toNat + j + 2) 1
      , .memStore (out_ptr.toNat + j + 3) 1
      , .br 0 ]
    ∃ vreq' veq',
      let locs4 : Array ValSimd :=
        #[.i32 req_ptr, .i32 out_ptr, .i32 (BitVec.ofNat 32 req.length), .i32 avail.toBitVec,
          .i32 (BitVec.ofNat 32 (j + 4)),
          .i32 (BitVec.ofNat 32 (featureMaskMatchCount (req.take (j + 4)) avail)),
          .i32 (BitVec.ofNat 32 b3.toNat), .i32 rPrev,
          .v128 vavail, .v128 vreq', .v128 veq']
      let st4 : ExecStateSimd := { mem := mem4, cost := cost.add maskSimdVecCostStep,
                                   frames := [{ locals := locs4, resultArity := 1, labels := lf0 :: restLabels }] }
      runSimdObsAux m (fuel + 80) st0 revObs =
        runSimdObsAux m fuel st4 (evs.reverse ++ revObs) ∧
      MemHasU32Array mem4 req_ptr.toNat req ∧
      MemHasMaskPrefix mem0 mem4 out_ptr.toNat req avail (j + 4) ∧
      out_ptr.toNat + req.length ≤ mem4.byteLen := by
  intro vavail cnt0 b0 b1 b2 b3 mem1 mem2 mem3 mem4 locs0 lf0 st0 evs
  let r0 := (req[j]'(by omega)).toBitVec
  let r1 := (req[j + 1]'(by omega)).toBitVec
  let r2 := (req[j + 2]'(by omega)).toBitVec
  let r3 := (req[j + 3]'hj).toBitVec
  let vreq' := mkI32x4 r0 r1 r2 r3
  let veq' := i32x4Eq (v128And vreq' vavail) vreq'
  refine ⟨vreq', veq', ?_, ?_⟩
  · have hn32 : req.length < 2 ^ 32 := by omega
    have hj4_32 : j + 4 < 2 ^ 32 := by omega
    have h4j32 : 4 * j < 2 ^ 32 := by omega
    have hreqAdd : req_ptr.toNat + 4 * j < 2 ^ 32 := by omega
    have houtAdd : out_ptr.toNat + j < 2 ^ 32 := by omega
    have hsub : BitVec.ofNat 32 req.length - BitVec.ofNat 32 j = BitVec.ofNat 32 (req.length - j) :=
      bv32_sub_ofNat req.length j (by omega) hn32
    have hnotlt : ¬ ((BitVec.ofNat 32 (req.length - j)).toNat < (4#32 : BitVec 32).toNat) := by
      rw [bv32_ofNat_toNat (req.length - j) (by omega)]; simp; omega
    have hshl : BitVec.shiftLeft (BitVec.ofNat 32 j) ((2#32 : BitVec 32).toNat % 32) =
        BitVec.ofNat 32 (4 * j) := bv32_shl2_eq j h4j32
    have hreqEa : (req_ptr + BitVec.ofNat 32 (4 * j)).toNat + 0 = req_ptr.toNat + 4 * j := by
      rw [bv32_add_toNat req_ptr (4 * j) hreqAdd, Nat.add_zero]
    have hread : readV128 mem (req_ptr.toNat + 4 * j) = .ok vreq' :=
      readV128_of_MemHasU32Array mem req_ptr.toNat req hreq j hj
    have hveqLanes : ∀ (k : Nat) (hk : k < 4),
        extractLaneI32x4 veq' k =
          match k with
          | 0 => i32x4EqLane (r0 &&& avail.toBitVec) r0
          | 1 => i32x4EqLane (r1 &&& avail.toBitVec) r1
          | 2 => i32x4EqLane (r2 &&& avail.toBitVec) r2
          | _ => i32x4EqLane (r3 &&& avail.toBitVec) r3 := by
      intro k hk
      dsimp only [veq', vreq', vavail]
      rw [v128And_mkI32x4, i32x4_eq_lanes _ _ k hk,
          extractLaneI32x4_mkI32x4 _ _ _ _ k hk,
          extractLaneI32x4_mkI32x4 _ _ _ _ k hk]
      match k with
      | 0 | 1 | 2 | 3 => rfl
      | _ + 4 => omega
    have hb0eq : extractLaneI32x4 veq' 0 &&& 1#32 = BitVec.ofNat 32 b0.toNat := by
      rw [hveqLanes 0 (by omega)]; exact i32x4EqLane_and_one _ avail
    have hb1eq : extractLaneI32x4 veq' 1 &&& 1#32 = BitVec.ofNat 32 b1.toNat := by
      rw [hveqLanes 1 (by omega)]; exact i32x4EqLane_and_one _ avail
    have hb2eq : extractLaneI32x4 veq' 2 &&& 1#32 = BitVec.ofNat 32 b2.toNat := by
      rw [hveqLanes 2 (by omega)]; exact i32x4EqLane_and_one _ avail
    have hb3eq : extractLaneI32x4 veq' 3 &&& 1#32 = BitVec.ofNat 32 b3.toNat := by
      rw [hveqLanes 3 (by omega)]; exact i32x4EqLane_and_one _ avail
    have hcnt0Le : cnt0 ≤ j := by
      have h := featureMaskMatchCount_le_length (req.take j) avail
      simp [List.length_take] at h; omega
    have hb0Le : b0.toNat ≤ 1 := featureMaskMatch_toNat_le_one _ avail
    have hb1Le : b1.toNat ≤ 1 := featureMaskMatch_toNat_le_one _ avail
    have hb2Le : b2.toNat ≤ 1 := featureMaskMatch_toNat_le_one _ avail
    have hb3Le : b3.toNat ≤ 1 := featureMaskMatch_toNat_le_one _ avail
    have hsz1 : mem1.bytes.size = mem.bytes.size := by simp [mem1, Array.set!]
    have hsz2 : mem2.bytes.size = mem.bytes.size := by simp [mem2, hsz1, Array.set!]
    have hsz3 : mem3.bytes.size = mem.bytes.size := by simp [mem3, hsz2, Array.set!]
    have hmb : out_ptr.toNat + req.length ≤ mem.bytes.size := houtB
    have hjInc4 : BitVec.ofNat 32 j + 4#32 = BitVec.ofNat 32 (j + 4) := by
      simpa using bv32_add_ofNat j 4 hj4_32
    have hcnt4Eq : cnt0 + b0.toNat + b1.toNat + b2.toNat + b3.toNat =
        featureMaskMatchCount (req.take (j + 4)) avail := by
      have s0 := featureMaskMatchCount_take_succ req avail j (by omega)
      have s1 := featureMaskMatchCount_take_succ req avail (j + 1) (by omega)
      have s2 := featureMaskMatchCount_take_succ req avail (j + 2) (by omega)
      have s3 := featureMaskMatchCount_take_succ req avail (j + 3) hj
      have h4 : j + 3 + 1 = j + 4 := by omega
      have h3 : j + 2 + 1 = j + 3 := by omega
      have h2 : j + 1 + 1 = j + 2 := by omega
      rw [h4] at s3; rw [h3] at s2; rw [h2] at s1
      dsimp only [cnt0, b0, b1, b2, b3]
      omega
    -- Step 1..19: check `n - j < 4` (false), `v128.load`, `v128.and`, `i32x4.eq`
    have hlfExp : lf0 =
      { kind := .loop maskSimdVecBody, arity := 0, resultArity := 0, vals := [],
        rest := [ .local_get 2, .local_get 4, .i32_sub, .i32_const 4#32, .i32_lt_u, .br_if 1
                , .local_get 0, .local_get 4, .i32_const 2#32, .i32_shl, .i32_add
                , .v128_load { align := 0, offset := 0 }, .local_set 9
                , .local_get 9, .local_get 8, .v128_and, .local_get 9, .i32x4_eq, .local_set 10 ] ++
                maskSimdLaneStore 0 ++ maskSimdLaneStore 1 ++ maskSimdLaneStore 2 ++ maskSimdLaneStore 3 ++
                [ .local_get 4, .i32_const 4#32, .i32_add, .local_set 4, .br 0 ] } := rfl
    dsimp only [st0, locs0, evs]
    conv => lhs; rw [hlfExp]
    simp only [List.cons_append, List.nil_append, List.append_assoc]
    rw [show fuel + 80 = (fuel + 79) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, arr11_get2, updateTopLabelSimd]
    rw [show fuel + 79 = (fuel + 78) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, arr11_get4, updateTopLabelSimd]
    rw [show fuel + 78 = (fuel + 77) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd, hsub]
    rw [show fuel + 77 = (fuel + 76) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
    rw [show fuel + 76 = (fuel + 75) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd, boolToI32Simd, decide_eq_false hnotlt, Bool.false_eq_true, ↓reduceIte]
    rw [show fuel + 75 = (fuel + 74) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, bv32_zero_bne_zero, Bool.false_eq_true, ↓reduceIte, updateTopLabelSimd]
    rw [show fuel + 74 = (fuel + 73) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, arr11_get0, updateTopLabelSimd]
    rw [show fuel + 73 = (fuel + 72) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, arr11_get4, updateTopLabelSimd]
    rw [show fuel + 72 = (fuel + 71) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
    rw [show fuel + 71 = (fuel + 70) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd, hshl]
    rw [show fuel + 70 = (fuel + 69) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
    rw [show fuel + 69 = (fuel + 68) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, execLoadV128, updateTopLabelSimd, hreqEa, hread]
    rw [show fuel + 68 = (fuel + 67) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, arr11_size, show (9 : Nat) < 11 by decide, ↓reduceIte, arr11_set9]
    rw [show fuel + 67 = (fuel + 66) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, arr11_get9, updateTopLabelSimd]
    rw [show fuel + 66 = (fuel + 65) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, arr11_get8, updateTopLabelSimd]
    rw [show fuel + 65 = (fuel + 64) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
    rw [show fuel + 64 = (fuel + 63) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, arr11_get9, updateTopLabelSimd]
    rw [show fuel + 63 = (fuel + 62) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
    rw [show fuel + 62 = (fuel + 61) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, arr11_size, show (10 : Nat) < 11 by decide, ↓reduceIte, arr11_set10]
    have hcnt0_32 : cnt0 + b0.toNat < 2 ^ 32 := by omega
    have hcnt1_32 : cnt0 + b0.toNat + b1.toNat < 2 ^ 32 := by omega
    have hcnt2_32 : cnt0 + b0.toNat + b1.toNat + b2.toNat < 2 ^ 32 := by omega
    have hcnt3_32 : cnt0 + b0.toNat + b1.toNat + b2.toNat + b3.toNat < 2 ^ 32 := by omega
    -- 4 compositional lane stores (14 steps each = 56 steps: 61 -> 47 -> 33 -> 19 -> 5)
    rw [show fuel + 61 = (fuel + 47) + 14 by omega]
    rw [show maskSimdLaneStore 0 = [ .local_get 10, .i32x4_extract_lane 0, .i32_const 1#32, .i32_and, .local_set 6
        , .local_get 1, .local_get 4, .i32_add, .local_get 6, .i32_store8 { align := 0, offset := 0 }
        , .local_get 5, .local_get 6, .i32_add, .local_set 5 ] from rfl]
    rw [maskSimd_lane_step m mem req_ptr out_ptr req.length avail j 0 0 (by omega) cnt0 mPrev rPrev vavail vreq' veq' b0
          houtAdd (by omega) hb0eq hb0Le hcnt0_32 _ _ _ restLabels (fuel + 47)]
    simp only [Nat.add_zero]
    rw [show fuel + 47 = (fuel + 33) + 14 by omega]
    rw [show maskSimdLaneStore 1 = [ .local_get 10, .i32x4_extract_lane 1, .i32_const 1#32, .i32_and, .local_set 6
        , .local_get 1, .local_get 4, .i32_add, .local_get 6, .i32_store8 { align := 0, offset := 1 }
        , .local_get 5, .local_get 6, .i32_add, .local_set 5 ] from rfl]
    rw [maskSimd_lane_step m mem1 req_ptr out_ptr req.length avail j 1 1 (by omega) (cnt0 + b0.toNat) _ rPrev vavail vreq' veq' b1
          houtAdd (by rw [hsz1]; omega) hb1eq hb1Le hcnt1_32 _ _ _ restLabels (fuel + 33)]
    rw [show fuel + 33 = (fuel + 19) + 14 by omega]
    rw [show maskSimdLaneStore 2 = [ .local_get 10, .i32x4_extract_lane 2, .i32_const 1#32, .i32_and, .local_set 6
        , .local_get 1, .local_get 4, .i32_add, .local_get 6, .i32_store8 { align := 0, offset := 2 }
        , .local_get 5, .local_get 6, .i32_add, .local_set 5 ] from rfl]
    rw [maskSimd_lane_step m mem2 req_ptr out_ptr req.length avail j 2 2 (by omega) (cnt0 + b0.toNat + b1.toNat) _ rPrev vavail vreq' veq' b2
          houtAdd (by rw [hsz2]; omega) hb2eq hb2Le hcnt2_32 _ _ _ restLabels (fuel + 19)]
    rw [show fuel + 19 = (fuel + 5) + 14 by omega]
    rw [show maskSimdLaneStore 3 = [ .local_get 10, .i32x4_extract_lane 3, .i32_const 1#32, .i32_and, .local_set 6
        , .local_get 1, .local_get 4, .i32_add, .local_get 6, .i32_store8 { align := 0, offset := 3 }
        , .local_get 5, .local_get 6, .i32_add, .local_set 5 ] from rfl]
    rw [maskSimd_lane_step m mem3 req_ptr out_ptr req.length avail j 3 3 (by omega) (cnt0 + b0.toNat + b1.toNat + b2.toNat) _ rPrev vavail vreq' veq' b3
          houtAdd (by rw [hsz3]; omega) hb3eq hb3Le hcnt3_32 _ _ _ restLabels (fuel + 5)]
    -- Final 5 steps: `j += 4; br 0`
    rw [show fuel + 5 = (fuel + 4) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, arr11_get4, updateTopLabelSimd]
    rw [show fuel + 4 = (fuel + 3) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
    rw [show fuel + 3 = (fuel + 2) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd, hjInc4]
    rw [show fuel + 2 = (fuel + 1) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, arr11_size, show (4 : Nat) < 11 by decide, ↓reduceIte, arr11_set4]
    rw [runSimdObsAux_succ]; simp only [stepSimdObs, execBranchSimd, List.getElem?_cons_zero]
    have hcost : (((((((((((((((((((((((((((cost.add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add
        { alu := 1 }).add { alu := 1 }).add { branch := 1 }).add { alu := 1 }).add { alu := 1 }).add
        { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { mem := 1, simd := 1 }).add { alu := 1 }).add
        { alu := 1 }).add { alu := 1 }).add { simd := 1 }).add { alu := 1 }).add { simd := 1 }).add
        { alu := 1 }).add maskSimdLaneCostStep).add maskSimdLaneCostStep).add maskSimdLaneCostStep).add
        maskSimdLaneCostStep).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add
        { branch := 1 } = cost.add maskSimdVecCostStep := by
      cases cost; simp [WasmSimdCostVec.add, maskSimdLaneCostStep, maskSimdVecCostStep]
    simp only [hcost, hcnt4Eq, List.nil_append, List.reverse_cons, List.reverse_nil,
               List.cons_append, List.take_zero, List.drop_succ_cons, List.drop_zero,
               ↓reduceIte, Nat.not_lt_zero]
    rfl
  · obtain ⟨hr1, hp1, ho1⟩ :=
      mem_store_step_preserves mem0 mem req_ptr.toNat out_ptr.toNat req avail j (by omega) hdisj hreq hpref houtB
    obtain ⟨hr2, hp2, ho2⟩ :=
      mem_store_step_preserves mem0 mem1 req_ptr.toNat out_ptr.toNat req avail (j + 1) (by omega) hdisj hr1 hp1 ho1
    have h2 : out_ptr.toNat + (j + 1) = out_ptr.toNat + j + 1 := by omega
    rw [h2] at hr2 hp2 ho2
    obtain ⟨hr3, hp3, ho3⟩ :=
      mem_store_step_preserves mem0 mem2 req_ptr.toNat out_ptr.toNat req avail (j + 2) (by omega) hdisj hr2 hp2 ho2
    have h3 : out_ptr.toNat + (j + 2) = out_ptr.toNat + j + 2 := by omega
    rw [h3] at hr3 hp3 ho3
    obtain ⟨hr4, hp4, ho4⟩ :=
      mem_store_step_preserves mem0 mem3 req_ptr.toNat out_ptr.toNat req avail (j + 3) hj hdisj hr3 hp3 ho3
    have h4 : out_ptr.toNat + (j + 3) = out_ptr.toNat + j + 3 := by omega
    rw [h4] at hr4 hp4 ho4
    exact ⟨hr4, hp4, ho4⟩

/-- Exact 30-step transition for one scalar remainder tail iteration of `maskSimdTailBody`. -/
private theorem maskSimd_tail_iter_step
    (m : WasmSimdModule)
    (mem : WasmMem) (req_ptr out_ptr : BitVec 32) (req : List UInt32) (avail : UInt32)
    (hreq : MemHasU32Array mem req_ptr.toNat req)
    (houtB : out_ptr.toNat + req.length ≤ mem.byteLen)
    (hreq32 : req_ptr.toNat + 4 * req.length < 2 ^ 32)
    (hout32 : out_ptr.toNat + req.length < 2 ^ 32)
    (j : Nat) (hj : j < req.length) (cnt : Nat) (hcnt : cnt ≤ j)
    (mPrev rPrev : BitVec 32) (vavail vreq veq : BitVec 128)
    (cost : WasmSimdCostVec) (restLabels : List LabelFrameSimd) (fuel : Nat)
    (revObs : List WasmSimdObsEvent) :
    let b := featureMaskMatch (req[j]'hj) avail
    let mem' : WasmMem := { mem with bytes := mem.bytes.set! (out_ptr.toNat + j) b }
    let locs0 : Array ValSimd :=
      #[.i32 req_ptr, .i32 out_ptr, .i32 (BitVec.ofNat 32 req.length), .i32 avail.toBitVec,
        .i32 (BitVec.ofNat 32 j), .i32 (BitVec.ofNat 32 cnt), .i32 mPrev, .i32 rPrev,
        .v128 vavail, .v128 vreq, .v128 veq]
    let lf0 : LabelFrameSimd := { kind := .loop maskSimdTailBody, arity := 0, resultArity := 0,
                                  vals := [], rest := maskSimdTailBody }
    let st0 : ExecStateSimd := { mem := mem, cost := cost,
                                 frames := [{ locals := locs0, resultArity := 1, labels := lf0 :: restLabels }] }
    let locs1 : Array ValSimd :=
      #[.i32 req_ptr, .i32 out_ptr, .i32 (BitVec.ofNat 32 req.length), .i32 avail.toBitVec,
        .i32 (BitVec.ofNat 32 (j + 1)), .i32 (BitVec.ofNat 32 (cnt + b.toNat)),
        .i32 (BitVec.ofNat 32 b.toNat), .i32 (req[j]'hj).toBitVec,
        .v128 vavail, .v128 vreq, .v128 veq]
    let st1 : ExecStateSimd := { mem := mem', cost := cost.add maskSimdTailCostStep,
                                 frames := [{ locals := locs1, resultArity := 1, labels := lf0 :: restLabels }] }
    let evs : List WasmSimdObsEvent :=
      [ .branch false
      , .memLoad (req_ptr.toNat + 4 * j) 4
      , .memStore (out_ptr.toNat + j) 1
      , .br 0 ]
    runSimdObsAux m (fuel + 30) st0 revObs =
      runSimdObsAux m fuel st1 (evs.reverse ++ revObs) := by
  intro b mem' locs0 lf0 st0 locs1 st1 evs
  have hn32 : req.length < 2 ^ 32 := by omega
  have hj32 : j < 2 ^ 32 := by omega
  have hj1_32 : j + 1 < 2 ^ 32 := by omega
  have h4j32 : 4 * j < 2 ^ 32 := by omega
  have hreqAdd : req_ptr.toNat + 4 * j < 2 ^ 32 := by omega
  have houtAdd : out_ptr.toNat + j < 2 ^ 32 := by omega
  have hnotge : ¬ ((BitVec.ofNat 32 j).toNat ≥ (BitVec.ofNat 32 req.length).toNat) := by
    rw [bv32_ofNat_toNat j hj32, bv32_ofNat_toNat req.length hn32]; omega
  have hshl : BitVec.shiftLeft (BitVec.ofNat 32 j) ((2#32 : BitVec 32).toNat % 32) =
      BitVec.ofNat 32 (4 * j) := bv32_shl2_eq j h4j32
  have hreqEa : (req_ptr + BitVec.ofNat 32 (4 * j)).toNat + 0 = req_ptr.toNat + 4 * j := by
    rw [bv32_add_toNat req_ptr (4 * j) hreqAdd, Nat.add_zero]
  have houtEa : (out_ptr + BitVec.ofNat 32 j).toNat + 0 = out_ptr.toNat + j := by
    rw [bv32_add_toNat out_ptr j houtAdd, Nat.add_zero]
  have hload : mem.loadBytesNat (req_ptr.toNat + 4 * j) 4 = .ok (req[j]'hj).toNat := hreq.2 j hj
  have hstoreB : out_ptr.toNat + j + 1 ≤ mem.bytes.size := by
    unfold WasmMem.byteLen at houtB; omega
  have hbLe : b.toNat ≤ 1 := featureMaskMatch_toNat_le_one (req[j]'hj) avail
  have hcnt32 : cnt + b.toNat < 2 ^ 32 := by omega
  have hmEq : (if ((req[j]'hj).toBitVec &&& avail.toBitVec) == (req[j]'hj).toBitVec
               then (1#32 : BitVec 32) else 0#32) = BitVec.ofNat 32 b.toNat :=
    mask_match_bv_to_nat (req[j]'hj) avail
  have hstore : mem.storeBytesNat (out_ptr.toNat + j) 1 (BitVec.ofNat 32 b.toNat).toNat = .ok mem' := by
    rw [storeBytesNat_one mem (out_ptr.toNat + j) _ hstoreB]
    have hbmod : (BitVec.ofNat 32 b.toNat).toNat % 256 = b.toNat := by
      rw [bv32_ofNat_toNat b.toNat (by omega)]; omega
    have hu8 : UInt8.ofNat b.toNat = b := UInt8.ofNat_toNat
    simp only [mem', hbmod, hu8]
  have hcntAdd : BitVec.ofNat 32 cnt + BitVec.ofNat 32 b.toNat = BitVec.ofNat 32 (cnt + b.toNat) :=
    bv32_add_ofNat cnt b.toNat hcnt32
  have hjInc : BitVec.ofNat 32 j + 1#32 = BitVec.ofNat 32 (j + 1) := by
    simpa using bv32_add_ofNat j 1 hj1_32
  simp only [maskSimdTailBody, st0, lf0, locs0, st1, locs1, evs]
  rw [show fuel + 30 = (fuel + 29) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, arr11_get4, updateTopLabelSimd]
  rw [show fuel + 29 = (fuel + 28) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, arr11_get2, updateTopLabelSimd]
  rw [show fuel + 28 = (fuel + 27) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd, boolToI32Simd, decide_eq_false hnotge, Bool.false_eq_true, ↓reduceIte]
  rw [show fuel + 27 = (fuel + 26) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, bv32_zero_bne_zero, Bool.false_eq_true, ↓reduceIte, updateTopLabelSimd]
  rw [show fuel + 26 = (fuel + 25) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, arr11_get0, updateTopLabelSimd]
  rw [show fuel + 25 = (fuel + 24) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, arr11_get4, updateTopLabelSimd]
  rw [show fuel + 24 = (fuel + 23) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
  rw [show fuel + 23 = (fuel + 22) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd, hshl]
  rw [show fuel + 22 = (fuel + 21) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
  rw [show fuel + 21 = (fuel + 20) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, execLoadSimd, updateTopLabelSimd, hreqEa, hload, u32_ofNat_toNat]
  rw [show fuel + 20 = (fuel + 19) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, arr11_size, show (7 : Nat) < 11 by decide, ↓reduceIte, arr11_set7]
  rw [show fuel + 19 = (fuel + 18) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, arr11_get3, updateTopLabelSimd]
  rw [show fuel + 18 = (fuel + 17) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
  rw [show fuel + 17 = (fuel + 16) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, arr11_get7, updateTopLabelSimd]
  rw [show fuel + 16 = (fuel + 15) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd, boolToI32Simd, hmEq]
  rw [show fuel + 15 = (fuel + 14) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, arr11_size, show (6 : Nat) < 11 by decide, ↓reduceIte, arr11_set6]
  rw [show fuel + 14 = (fuel + 13) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, arr11_get1, updateTopLabelSimd]
  rw [show fuel + 13 = (fuel + 12) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, arr11_get4, updateTopLabelSimd]
  rw [show fuel + 12 = (fuel + 11) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
  rw [show fuel + 11 = (fuel + 10) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, arr11_get6, updateTopLabelSimd]
  rw [show fuel + 10 = (fuel + 9) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, execStore32Simd, updateTopLabelSimd, houtEa, hstore]
  rw [show fuel + 9 = (fuel + 8) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, arr11_get5, updateTopLabelSimd]
  rw [show fuel + 8 = (fuel + 7) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, arr11_get6, updateTopLabelSimd]
  rw [show fuel + 7 = (fuel + 6) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd, hcntAdd]
  rw [show fuel + 6 = (fuel + 5) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, arr11_size, show (5 : Nat) < 11 by decide, ↓reduceIte, arr11_set5]
  rw [show fuel + 5 = (fuel + 4) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, arr11_get4, updateTopLabelSimd]
  rw [show fuel + 4 = (fuel + 3) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
  rw [show fuel + 3 = (fuel + 2) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd, hjInc]
  rw [show fuel + 2 = (fuel + 1) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, arr11_size, show (4 : Nat) < 11 by decide, ↓reduceIte, arr11_set4]
  rw [runSimdObsAux_succ]; simp only [stepSimdObs, execBranchSimd, List.getElem?_cons_zero]
  have hcost : (((((((((((((((((((((((((((((cost.add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { branch := 1 }).add
      { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { mem := 1 }).add
      { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add
      { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { mem := 1 }).add { alu := 1 }).add
      { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add
      { alu := 1 }).add { branch := 1 } = cost.add maskSimdTailCostStep := by
    cases cost; simp [WasmSimdCostVec.add, maskSimdTailCostStep]
  simp only [hcost, List.nil_append, List.reverse_cons, List.reverse_nil,
             List.cons_append, List.take_zero, List.drop_succ_cons, List.drop_zero,
             ↓reduceIte, Nat.not_lt_zero]

/-- Induction for the scalar remainder tail loop (`0..3` elements) of `maskSimdMod`. -/
private theorem maskSimd_tail_loop_ind
    (mem0 : WasmMem) (req_ptr out_ptr : BitVec 32) (req : List UInt32) (avail : UInt32)
    (hdisj : out_ptr.toNat + req.length ≤ req_ptr.toNat ∨
             req_ptr.toNat + 4 * req.length ≤ out_ptr.toNat)
    (hreq32 : req_ptr.toNat + 4 * req.length < 2 ^ 32)
    (hout32 : out_ptr.toNat + req.length < 2 ^ 32)
    (blockFrame funcFrame : LabelFrameSimd)
    (hblk : blockFrame.kind = .block ∧ blockFrame.arity = 0)
    (hfunc : funcFrame = { kind := .func, arity := 1, resultArity := 1, vals := [], rest := [.local_get 5] }) :
    ∀ (rem j : Nat), j + rem = req.length → ∀ (mem : WasmMem),
      MemHasU32Array mem req_ptr.toNat req →
      MemHasMaskPrefix mem0 mem out_ptr.toNat req avail j →
      out_ptr.toNat + req.length ≤ mem.byteLen →
      ∀ (mPrev rPrev : BitVec 32) (vavail vreq veq : BitVec 128)
      (cost : WasmSimdCostVec) (revObs : List WasmSimdObsEvent) (fuel : Nat),
      30 * rem + 6 ≤ fuel →
      (∀ ev ∈ revObs, MaskSimdObsSafe req_ptr.toNat out_ptr.toNat req.length ev) →
      let cnt := featureMaskMatchCount (req.take j) avail
      let locs : Array ValSimd :=
        #[.i32 req_ptr, .i32 out_ptr, .i32 (BitVec.ofNat 32 req.length), .i32 avail.toBitVec,
          .i32 (BitVec.ofNat 32 j), .i32 (BitVec.ofNat 32 cnt), .i32 mPrev, .i32 rPrev,
          .v128 vavail, .v128 vreq, .v128 veq]
      let lf : LabelFrameSimd := { kind := .loop maskSimdTailBody, arity := 0, resultArity := 0,
                                   vals := [], rest := maskSimdTailBody }
      let st : ExecStateSimd :=
        { mem := mem, cost := cost,
          frames := [{ locals := locs, resultArity := 1, labels := [lf, blockFrame, funcFrame] }] }
      ∃ memFinal finalCost finalObs,
        runSimdObsAux maskSimdMod fuel st revObs =
          .ok [.i32 (BitVec.ofNat 32 (featureMaskMatchCount req avail))] memFinal finalCost finalObs ∧
        MemHasMaskPrefix mem0 memFinal out_ptr.toNat req avail req.length ∧
        finalCost.simd = cost.simd ∧
        finalCost.total = cost.total + 30 * rem + 5 ∧
        (∀ ev ∈ finalObs, MaskSimdObsSafe req_ptr.toNat out_ptr.toNat req.length ev) ∧
        (∀ ev ∈ revObs, ev ∈ finalObs) := by
  intro rem
  induction rem with
  | zero =>
    intro j hsum mem hreq hpref houtB mPrev rPrev vavail vreq veq cost revObs fuel hfuel hobs
    have hjEq : j = req.length := by omega
    subst hjEq
    have hge : (BitVec.ofNat 32 req.length).toNat ≥ (BitVec.ofNat 32 req.length).toNat := Nat.le_refl _
    obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 6 := ⟨fuel - 6, by omega⟩
    dsimp only
    rw [List.take_length, hfunc]
    rw [show f' + 6 = (f' + 5) + 1 by omega]; unfold runSimdObsAux; simp only [stepSimdObs, maskSimdTailBody, arr11_get4, updateTopLabelSimd]
    rw [show f' + 5 = (f' + 4) + 1 by omega]; unfold runSimdObsAux; simp only [stepSimdObs, arr11_get2, updateTopLabelSimd]
    rw [show f' + 4 = (f' + 3) + 1 by omega]; unfold runSimdObsAux; simp only [stepSimdObs, updateTopLabelSimd, boolToI32Simd, decide_eq_true hge, ↓reduceIte]
    rw [show f' + 3 = (f' + 2) + 1 by omega]; unfold runSimdObsAux
    simp only [stepSimdObs, bv32_one_bne_zero, ↓reduceIte, execBranchSimd, List.getElem?_cons_succ, List.getElem?_cons_zero,
               hblk.1, hblk.2, Nat.not_lt_zero, List.take_zero, List.drop_succ_cons,
               List.drop_zero, List.nil_append]
    rw [show f' + 2 = (f' + 1) + 1 by omega]; unfold runSimdObsAux; simp only [stepSimdObs, arr11_get5, updateTopLabelSimd]
    rw [show f' + 1 = f' + 1 by rfl]; unfold runSimdObsAux
    simp only [stepSimdObs, finishCallFrameSimd, List.length_cons, List.length_nil,
               Nat.not_lt_of_ge (Nat.le_refl 1), ↓reduceIte, List.take_succ_cons, List.take_zero,
               List.reverse_cons, List.reverse_nil, List.nil_append]
    refine ⟨mem, _, _, rfl, hpref, ?_, ?_, ?_, ?_⟩
    · cases cost; simp [WasmSimdCostVec.add]
    · cases cost; simp [WasmSimdCostVec.add, WasmSimdCostVec.total]; omega
    · intro ev hev
      simp only [List.mem_reverse, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hev
      rcases hev with rfl | rfl | rfl | rfl | hprev
      · trivial
      · trivial
      · trivial
      · trivial
      · exact hobs ev hprev
    · intro ev hev
      simp only [List.mem_reverse, List.mem_append]
      right; right; exact hev
  | succ rem' ih =>
    intro j hsum mem hreq hpref houtB mPrev rPrev vavail vreq veq cost revObs fuel hfuel hobs
    have hj : j < req.length := by omega
    have hcntLe : featureMaskMatchCount (req.take j) avail ≤ j := by
      have h := featureMaskMatchCount_le_length (req.take j) avail
      simp [List.length_take] at h; omega
    obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 30 := ⟨fuel - 30, by omega⟩
    dsimp only
    rw [maskSimd_tail_iter_step maskSimdMod mem req_ptr out_ptr req avail hreq houtB hreq32 hout32
        j hj _ hcntLe mPrev rPrev vavail vreq veq cost [blockFrame, funcFrame] f' revObs]
    rw [← featureMaskMatchCount_take_succ req avail j hj]
    obtain ⟨hreq', hpref', houtB'⟩ :=
      mem_store_step_preserves mem0 mem req_ptr.toNat out_ptr.toNat req avail j hj hdisj hreq hpref houtB
    have hobs' : ∀ ev ∈ ([ WasmSimdObsEvent.branch false
                         , WasmSimdObsEvent.memLoad (req_ptr.toNat + 4 * j) 4
                         , WasmSimdObsEvent.memStore (out_ptr.toNat + j) 1
                         , WasmSimdObsEvent.br 0 ].reverse ++ revObs),
        MaskSimdObsSafe req_ptr.toNat out_ptr.toNat req.length ev := by
      apply list_all_append _ hobs
      apply list_all_rev
      intro ev hev
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl
      · trivial
      · exact ⟨Nat.le_add_right _ _, by omega⟩
      · exact ⟨Nat.le_add_right _ _, by omega⟩
      · trivial
    obtain ⟨mf, fc, fo, hrun, hprefF, hsimd, hcost, hsafe, hmonoObs⟩ :=
      ih (j + 1) (by omega) _ hreq' hpref' houtB' _ _ vavail vreq veq
        (cost.add maskSimdTailCostStep) _ f' (by omega) hobs'
    refine ⟨mf, fc, fo, hrun, hprefF, ?_, ?_, hsafe, ?_⟩
    · rw [hsimd]; cases cost; simp [WasmSimdCostVec.add, maskSimdTailCostStep]
    · have hstepTot : (cost.add maskSimdTailCostStep).total = cost.total + 30 := by
        cases cost; simp [WasmSimdCostVec.add, WasmSimdCostVec.total, maskSimdTailCostStep]; omega
      omega
    · intro ev hev
      apply hmonoObs
      exact List.mem_append_right _ hev

/-- Induction for the 4-wide SIMD vector loop of `maskSimdMod` over `remQuads = (n - j) / 4` quads. -/
private theorem maskSimd_vec_loop_ind
    (mem0 : WasmMem) (req_ptr out_ptr : BitVec 32) (req : List UInt32) (avail : UInt32)
    (hdisj : out_ptr.toNat + req.length ≤ req_ptr.toNat ∨
             req_ptr.toNat + 4 * req.length ≤ out_ptr.toNat)
    (hreq32 : req_ptr.toNat + 4 * req.length < 2 ^ 32)
    (hout32 : out_ptr.toNat + req.length < 2 ^ 32)
    (blockFrame funcFrame : LabelFrameSimd)
    (hblk : blockFrame.kind = .block ∧ blockFrame.arity = 0)
    (hfunc : funcFrame =
      { kind := .func, arity := 1, resultArity := 1, vals := [],
        rest := [ .block .empty [ .loop .empty maskSimdTailBody ], .local_get 5 ] }) :
    ∀ (remQuads j : Nat), j + 4 * remQuads = 4 * (req.length / 4) → ∀ (mem : WasmMem),
      MemHasU32Array mem req_ptr.toNat req →
      MemHasMaskPrefix mem0 mem out_ptr.toNat req avail j →
      out_ptr.toNat + req.length ≤ mem.byteLen →
      ∀ (mPrev rPrev : BitVec 32) (vreqPrev veqPrev : BitVec 128)
      (cost : WasmSimdCostVec) (revObs : List WasmSimdObsEvent) (fuel : Nat),
      80 * remQuads + 30 * (req.length % 4) + 14 ≤ fuel →
      (∀ ev ∈ revObs, MaskSimdObsSafe req_ptr.toNat out_ptr.toNat req.length ev) →
      let vavail := mkI32x4 avail.toBitVec avail.toBitVec avail.toBitVec avail.toBitVec
      let cnt := featureMaskMatchCount (req.take j) avail
      let locs : Array ValSimd :=
        #[.i32 req_ptr, .i32 out_ptr, .i32 (BitVec.ofNat 32 req.length), .i32 avail.toBitVec,
          .i32 (BitVec.ofNat 32 j), .i32 (BitVec.ofNat 32 cnt), .i32 mPrev, .i32 rPrev,
          .v128 vavail, .v128 vreqPrev, .v128 veqPrev]
      let lf : LabelFrameSimd := { kind := .loop maskSimdVecBody, arity := 0, resultArity := 0,
                                   vals := [], rest := maskSimdVecBody }
      let st : ExecStateSimd :=
        { mem := mem, cost := cost,
          frames := [{ locals := locs, resultArity := 1, labels := [lf, blockFrame, funcFrame] }] }
      ∃ memFinal finalCost finalObs,
        runSimdObsAux maskSimdMod fuel st revObs =
          .ok [.i32 (BitVec.ofNat 32 (featureMaskMatchCount req avail))] memFinal finalCost finalObs ∧
        MemHasMaskPrefix mem0 memFinal out_ptr.toNat req avail req.length ∧
        finalCost.simd = cost.simd + 7 * remQuads ∧
        finalCost.total = cost.total + 81 * remQuads + 30 * (req.length % 4) + 13 ∧
        (∀ ev ∈ finalObs, MaskSimdObsSafe req_ptr.toNat out_ptr.toNat req.length ev) ∧
        (remQuads ≥ 1 → WasmSimdObsEvent.memLoad16 (req_ptr.toNat + 4 * j) ∈ finalObs) ∧
        (∀ ev ∈ revObs, ev ∈ finalObs) := by
  intro remQuads
  induction remQuads with
  | zero =>
    intro j hrem mem hreq hpref houtB mPrev rPrev vreqPrev veqPrev cost revObs fuel hfuel hobs
    have hjEq : j = 4 * (req.length / 4) := by omega
    have hremEq : j + req.length % 4 = req.length := by omega
    have hn32 : req.length < 2 ^ 32 := by omega
    have hsub : BitVec.ofNat 32 req.length - BitVec.ofNat 32 j = BitVec.ofNat 32 (req.length - j) :=
      bv32_sub_ofNat req.length j (by omega) hn32
    have hlt4 : (BitVec.ofNat 32 (req.length - j)).toNat < (4#32 : BitVec 32).toNat := by
      rw [bv32_ofNat_toNat (req.length - j) (by omega)]; simp; omega
    obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 8 := ⟨fuel - 8, by omega⟩
    dsimp only
    have hlfExp :
        ({ kind := .loop maskSimdVecBody, arity := 0, resultArity := 0, vals := [], rest := maskSimdVecBody } : LabelFrameSimd) =
        { kind := .loop maskSimdVecBody, arity := 0, resultArity := 0, vals := [],
          rest := [ .local_get 2, .local_get 4, .i32_sub, .i32_const 4#32, .i32_lt_u, .br_if 1
                  , .local_get 0, .local_get 4, .i32_const 2#32, .i32_shl, .i32_add
                  , .v128_load { align := 0, offset := 0 }, .local_set 9
                  , .local_get 9, .local_get 8, .v128_and, .local_get 9, .i32x4_eq, .local_set 10 ] ++
                  maskSimdLaneStore 0 ++ maskSimdLaneStore 1 ++ maskSimdLaneStore 2 ++ maskSimdLaneStore 3 ++
                  [ .local_get 4, .i32_const 4#32, .i32_add, .local_set 4, .br 0 ] } := rfl
    rw [hlfExp]
    simp only [List.cons_append, List.nil_append, List.append_assoc]
    -- 6 steps exit vector loop + 2 steps enter tail block & loop
    rw [show f' + 8 = (f' + 7) + 1 by omega]; unfold runSimdObsAux; simp only [stepSimdObs, arr11_get2, updateTopLabelSimd]
    rw [show f' + 7 = (f' + 6) + 1 by omega]; unfold runSimdObsAux; simp only [stepSimdObs, arr11_get4, updateTopLabelSimd]
    rw [show f' + 6 = (f' + 5) + 1 by omega]; unfold runSimdObsAux; simp only [stepSimdObs, updateTopLabelSimd, hsub]
    rw [show f' + 5 = (f' + 4) + 1 by omega]; unfold runSimdObsAux; simp only [stepSimdObs, updateTopLabelSimd]
    rw [show f' + 4 = (f' + 3) + 1 by omega]; unfold runSimdObsAux; simp only [stepSimdObs, updateTopLabelSimd, boolToI32Simd, decide_eq_true hlt4, ↓reduceIte]
    rw [show f' + 3 = (f' + 2) + 1 by omega]; unfold runSimdObsAux
    simp only [stepSimdObs, bv32_one_bne_zero, ↓reduceIte, execBranchSimd, List.getElem?_cons_succ, List.getElem?_cons_zero,
               hblk.1, hblk.2, Nat.not_lt_zero, List.take_zero, List.drop_succ_cons,
               List.drop_zero, List.nil_append, hfunc]
    rw [show f' + 2 = (f' + 1) + 1 by omega]; unfold runSimdObsAux; simp only [stepSimdObs, BlockTypeSimd.arity]
    rw [show f' + 1 = f' + 1 by rfl]; unfold runSimdObsAux; simp only [stepSimdObs, BlockTypeSimd.arity]
    let tailBlk : LabelFrameSimd := { kind := .block, arity := 0, resultArity := 0, vals := [], rest := [] }
    let tailFn : LabelFrameSimd := { kind := .func, arity := 1, resultArity := 1, vals := [], rest := [.local_get 5] }
    have hobs' : ∀ ev ∈ ([WasmSimdObsEvent.branch true, WasmSimdObsEvent.br 1].reverse ++ revObs),
        MaskSimdObsSafe req_ptr.toNat out_ptr.toNat req.length ev := by
      intro ev hev
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.mem_cons] at hev
      rcases hev with rfl | rfl | hp
      · trivial
      · trivial
      · exact hobs ev hp
    obtain ⟨mf, fc, fo, hrun, hprefF, hsimd, hcost, hsafe, hmono⟩ :=
      maskSimd_tail_loop_ind mem0 req_ptr out_ptr req avail hdisj hreq32 hout32
        tailBlk tailFn ⟨rfl, rfl⟩ rfl
        (req.length % 4) j hremEq mem hreq hpref houtB mPrev rPrev
        (mkI32x4 avail.toBitVec avail.toBitVec avail.toBitVec avail.toBitVec) vreqPrev veqPrev
        _ _ f' (by omega) hobs'
    refine ⟨mf, fc, fo, ?_, hprefF, ?_, ?_, hsafe, ?_, ?_⟩
    · simpa [tailBlk, tailFn] using hrun
    · rw [hsimd]; cases cost; simp [WasmSimdCostVec.add]
    · have hexitTot : ((((((((cost.add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add
          { alu := 1 }).add { alu := 1 }).add { branch := 1 }).add { branch := 1 }).add
          { branch := 1 }).total = cost.total + 8 := by
        cases cost; simp [WasmSimdCostVec.add, WasmSimdCostVec.total]; omega
      omega
    · intro hge; omega
    · intro ev hev
      apply hmono
      exact List.mem_append_right _ hev
  | succ rem' ih =>
    intro j hrem mem hreq hpref houtB mPrev rPrev vreqPrev veqPrev cost revObs fuel hfuel hobs
    have hj : j + 3 < req.length := by omega
    obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 80 := ⟨fuel - 80, by omega⟩
    dsimp only
    obtain ⟨vreq', veq', hstep, hreq4, hpref4, houtB4⟩ :=
      maskSimd_vec_iter_step maskSimdMod mem0 mem req_ptr out_ptr req avail hdisj hreq32 hout32
        hreq hpref houtB hj mPrev rPrev vreqPrev veqPrev cost [blockFrame, funcFrame] f' revObs
    rw [hstep]
    have hobs' : ∀ ev ∈ ([ WasmSimdObsEvent.branch false
                         , WasmSimdObsEvent.memLoad16 (req_ptr.toNat + 4 * j)
                         , WasmSimdObsEvent.memStore (out_ptr.toNat + j) 1
                         , WasmSimdObsEvent.memStore (out_ptr.toNat + j + 1) 1
                         , WasmSimdObsEvent.memStore (out_ptr.toNat + j + 2) 1
                         , WasmSimdObsEvent.memStore (out_ptr.toNat + j + 3) 1
                         , WasmSimdObsEvent.br 0 ].reverse ++ revObs),
        MaskSimdObsSafe req_ptr.toNat out_ptr.toNat req.length ev := by
      apply list_all_append _ hobs
      apply list_all_rev
      intro ev hev
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · trivial
      · exact ⟨Nat.le_add_right _ _, by omega⟩
      · exact ⟨Nat.le_add_right _ _, by omega⟩
      · exact ⟨by omega, by omega⟩
      · exact ⟨by omega, by omega⟩
      · exact ⟨by omega, by omega⟩
      · trivial
    obtain ⟨mf, fc, fo, hrun, hprefF, hsimd, hcost, hsafe, _, hmono⟩ :=
      ih (j + 4) (by omega) _ hreq4 hpref4 houtB4 _ rPrev vreq' veq'
        (cost.add maskSimdVecCostStep) _ f' (by omega) hobs'
    refine ⟨mf, fc, fo, hrun, hprefF, ?_, ?_, hsafe, ?_, ?_⟩
    · have hsimdStep : (cost.add maskSimdVecCostStep).simd = cost.simd + 7 := by
        cases cost; simp [WasmSimdCostVec.add, maskSimdVecCostStep]
      omega
    · have htotStep : (cost.add maskSimdVecCostStep).total = cost.total + 81 := by
        cases cost; simp [WasmSimdCostVec.add, WasmSimdCostVec.total, maskSimdVecCostStep]; omega
      omega
    · intro _
      apply hmono
      apply List.mem_append_left
      rw [List.mem_reverse]
      simp
    · intro ev hev
      apply hmono
      exact List.mem_append_right _ hev

/-- Top-level total correctness theorem for vector `maskSimdMod` (`wasm_simd128`):
    for EVERY valid length `n` (0, 1, 2, 3, 4, 5, 7, arbitrary `n` within disjoint
    memory bounds), `maskSimdMod` halts cleanly returning exact `featureMaskMatchCount req avail`,
    writes the EXACT stable ordered output `featureMaskBatchSpec req avail` to
    `[out_ptr, out_ptr + n)`, leaves ALL other bytes untouched, incurs ZERO OOB
    reads past `4 * n` bytes (proving vector tail safety!), incurs exact
    `cost.simd = 1 + 7 * (n / 4)`, and satisfies `cost.total ≤ 81 * (n / 4) + 30 * (n % 4) + 24`. -/
theorem maskSimd_total_correct
    (mem : WasmMem) (req_ptr out_ptr : BitVec 32) (req : List UInt32) (avail : UInt32)
    (hin : MaskBatchInput mem req_ptr out_ptr req)
    (fuel : Nat) (hfuel : maskSimdFuel req.length ≤ fuel) :
    ∃ memFinal cost obs,
      execSimdModuleObs maskSimdMod "mask_batch"
        [.i32 req_ptr, .i32 out_ptr, .i32 (BitVec.ofNat 32 req.length), .i32 avail.toBitVec] mem fuel =
        .ok [.i32 (BitVec.ofNat 32 (featureMaskMatchCount req avail))] memFinal cost obs ∧
      MemHasMaskPrefix mem memFinal out_ptr.toNat req avail req.length ∧
      (∀ (j : Nat) (hj : j < req.length),
        memFinal.bytes.getD (out_ptr.toNat + j) 0 =
          (featureMaskBatchSpec req avail)[j]'(by rw [featureMaskBatchSpec_length]; exact hj)) ∧
      cost.simd = 1 + 7 * (req.length / 4) ∧
      cost.total ≤ 81 * (req.length / 4) + 30 * (req.length % 4) + 24 ∧
      (∀ ev ∈ obs, MaskSimdObsSafe req_ptr.toNat out_ptr.toNat req.length ev) ∧
      (req.length ≥ 4 → WasmSimdObsEvent.memLoad16 req_ptr.toNat ∈ obs) := by
  unfold execSimdModuleObs
  have hfind : findExportedFuncSimd maskSimdMod "mask_batch" = some 0 := rfl
  have hinit : initExecStateSimd maskSimdMod 0
      [.i32 req_ptr, .i32 out_ptr, .i32 (BitVec.ofNat 32 req.length), .i32 avail.toBitVec] mem =
      some { mem := mem, cost := WasmSimdCostVec.zero,
             frames := [{ locals := #[.i32 req_ptr, .i32 out_ptr, .i32 (BitVec.ofNat 32 req.length), .i32 avail.toBitVec,
                                      .i32 0#32, .i32 0#32, .i32 0#32, .i32 0#32,
                                      .v128 0#128, .v128 0#128, .v128 0#128],
                          resultArity := 1,
                          labels := [{ kind := .func, arity := 1, resultArity := 1, vals := [],
                                       rest := maskSimdSetup ++
                                               [ .block .empty [ .loop .empty maskSimdVecBody ]
                                               , .block .empty [ .loop .empty maskSimdTailBody ]
                                               , .local_get 5 ] }] }] } := rfl
  rw [hfind]; dsimp only; rw [hinit]
  dsimp only [runSimdObs, maskSimdSetup, List.cons_append, List.nil_append]
  unfold maskSimdFuel at hfuel
  obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 11 := ⟨fuel - 11, by omega⟩
  -- 9 setup steps (`vavail := broadcast(avail)`) + 2 steps enter vector `block` & `loop`
  rw [show f' + 11 = (f' + 10) + 1 by omega]; unfold runSimdObsAux; simp only [stepSimdObs, arr11_get3, updateTopLabelSimd]
  rw [show f' + 10 = (f' + 9) + 1 by omega]; unfold runSimdObsAux; simp only [stepSimdObs, updateTopLabelSimd]
  rw [show f' + 9 = (f' + 8) + 1 by omega]; unfold runSimdObsAux; simp only [stepSimdObs, updateTopLabelSimd]
  rw [show f' + 8 = (f' + 7) + 1 by omega]; unfold runSimdObsAux; simp only [stepSimdObs, updateTopLabelSimd]
  rw [show f' + 7 = (f' + 6) + 1 by omega]; unfold runSimdObsAux; simp only [stepSimdObs, arr11_get3, updateTopLabelSimd]
  rw [show f' + 6 = (f' + 5) + 1 by omega]; unfold runSimdObsAux; simp only [stepSimdObs, updateTopLabelSimd]
  rw [show f' + 5 = (f' + 4) + 1 by omega]; unfold runSimdObsAux; simp only [stepSimdObs, updateTopLabelSimd]
  rw [show f' + 4 = (f' + 3) + 1 by omega]; unfold runSimdObsAux; simp only [stepSimdObs, updateTopLabelSimd, splat_broadcast_u32]
  rw [show f' + 3 = (f' + 2) + 1 by omega]; unfold runSimdObsAux; simp only [stepSimdObs, arr11_size, show (8 : Nat) < 11 by decide, ↓reduceIte, arr11_set8]
  rw [show f' + 2 = (f' + 1) + 1 by omega]; unfold runSimdObsAux; simp only [stepSimdObs, BlockTypeSimd.arity]
  rw [show f' + 1 = f' + 1 by rfl]; unfold runSimdObsAux; simp only [stepSimdObs, BlockTypeSimd.arity]
  let blkFr : LabelFrameSimd := { kind := .block, arity := 0, resultArity := 0, vals := [], rest := [] }
  let fnFr : LabelFrameSimd :=
    { kind := .func, arity := 1, resultArity := 1, vals := [],
      rest := [ .block .empty [ .loop .empty maskSimdTailBody ], .local_get 5 ] }
  have hpref0 : MemHasMaskPrefix mem mem out_ptr.toNat req avail 0 :=
    ⟨rfl, rfl, fun _ hj _ => by omega, fun _ _ => rfl⟩
  obtain ⟨mf, fc, fo, hrun, hprefF, hsimd, hcost, hsafe, hmem16, _⟩ :=
    maskSimd_vec_loop_ind mem req_ptr out_ptr req avail hin.disjoint hin.reqAddr32 hin.outAddr32
      blkFr fnFr ⟨rfl, rfl⟩ rfl
      (req.length / 4) 0 (by omega) mem hin.reqMem hpref0 hin.outInBounds 0#32 0#32 0#128 0#128
      _ [] f' (by omega) (by intro ev hev; simp at hev)
  have hzeroTake : BitVec.ofNat 32 (featureMaskMatchCount (req.take 0) avail) = 0#32 := rfl
  have hzero32 : BitVec.ofNat 32 0 = 0#32 := rfl
  rw [hzeroTake, hzero32] at hrun
  refine ⟨mf, fc, fo, ?_, hprefF, ?_, ?_, ?_, hsafe, ?_⟩
  · simpa [blkFr, fnFr] using hrun
  · intro j hj
    rw [featureMaskBatchSpec_getElem req avail j hj]
    exact hprefF.2.2.1 j hj hj
  · have hinitSimd : (((((((((((WasmSimdCostVec.zero.add { alu := 1 }).add { alu := 1 }).add
        { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add
        { simd := 1 }).add { alu := 1 }).add { branch := 1 }).add { branch := 1 }).simd = 1 := rfl
    omega
  · have hinitTot : (((((((((((WasmSimdCostVec.zero.add { alu := 1 }).add { alu := 1 }).add
        { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add
        { simd := 1 }).add { alu := 1 }).add { branch := 1 }).add { branch := 1 }).total = 11 := rfl
    omega
  · intro hge4
    have hq : req.length / 4 ≥ 1 := by omega
    have h := hmem16 hq
    simpa using h

/-- Non-vacuity / vector hotpath theorem (`maskSimd_executes_simd_hotpath`):
    For EVERY valid input of length `n ≥ 4`, `maskSimdMod` incurs strictly positive
    SIMD cost (`cost.simd ≥ 8 > 0`) AND emits `WasmSimdObsEvent.memLoad16` in the
    observation trace (proving 16-byte `v128.load` genuinely executes!). -/
theorem maskSimd_executes_simd_hotpath
    (mem : WasmMem) (req_ptr out_ptr : BitVec 32) (req : List UInt32) (avail : UInt32)
    (hin : MaskBatchInput mem req_ptr out_ptr req)
    (hge4 : req.length ≥ 4)
    (fuel : Nat) (hfuel : maskSimdFuel req.length ≤ fuel) :
    ∃ memFinal cost obs,
      execSimdModuleObs maskSimdMod "mask_batch"
        [.i32 req_ptr, .i32 out_ptr, .i32 (BitVec.ofNat 32 req.length), .i32 avail.toBitVec] mem fuel =
        .ok [.i32 (BitVec.ofNat 32 (featureMaskMatchCount req avail))] memFinal cost obs ∧
      cost.simd ≥ 8 ∧
      cost.simd > 0 ∧
      WasmSimdObsEvent.memLoad16 req_ptr.toNat ∈ obs := by
  obtain ⟨mf, cost, obs, hrun, _, _, hsimd, _, _, hmem16⟩ :=
    maskSimd_total_correct mem req_ptr out_ptr req avail hin fuel hfuel
  exact ⟨mf, cost, obs, hrun, by omega, by omega, hmem16 hge4⟩

/-! ## 7. Exact Byte-for-Byte Equivalence Between `maskSimdMod` and `maskScalarMod` -/

private theorem mem_eq_of_prefix
    (mem0 m1 m2 : WasmMem) (outBase : Nat) (req : List UInt32) (avail : UInt32)
    (h1 : MemHasMaskPrefix mem0 m1 outBase req avail req.length)
    (h2 : MemHasMaskPrefix mem0 m2 outBase req avail req.length) :
    m1 = m2 := by
  cases m1 with | mk p1 b1 =>
  cases m2 with | mk p2 b2 =>
  have hp : p1 = p2 := h1.1.trans h2.1.symm
  have hsz : b1.size = b2.size := h1.2.1.trans h2.2.1.symm
  have harr : b1 = b2 := by
    apply Array.ext hsz
    intro i hi1 hi2
    have hget1 : b1.getD i 0 = b1[i]'hi1 := by simp [Array.getD, hi1]
    have hget2 : b2.getD i 0 = b2[i]'hi2 := by simp [Array.getD, hi2]
    rw [← hget1, ← hget2]
    by_cases hin : outBase ≤ i ∧ i < outBase + req.length
    · have hj : i - outBase < req.length := by omega
      have hidx : outBase + (i - outBase) = i := by omega
      have e1 := h1.2.2.1 (i - outBase) hj hj
      have e2 := h2.2.2.1 (i - outBase) hj hj
      rw [hidx] at e1 e2
      rw [e1, e2]
    · have hout : i < outBase ∨ outBase + req.length ≤ i := by omega
      rw [h1.2.2.2 i hout, h2.2.2.2 i hout]
  subst hp; subst harr; rfl

/-- Exact return-value AND byte-for-byte linear-memory equivalence (`maskSimd_equiv_maskScalar`):
    On EVERY valid input of ANY length `n` (0, 1, 2, 3, 4, 5, 7, arbitrary `n`),
    `maskSimdMod` and `maskScalarMod` produce the exact same match count and the
    exact same byte-for-byte final linear memory. -/
theorem maskSimd_equiv_maskScalar
    (mem : WasmMem) (req_ptr out_ptr : BitVec 32) (req : List UInt32) (avail : UInt32)
    (hin : MaskBatchInput mem req_ptr out_ptr req)
    (fuel : Nat) (hfuel : max (maskScalarFuel req.length) (maskSimdFuel req.length) ≤ fuel) :
    ∃ valsScalar memFinal costScalar costSimd,
      execModule maskScalarMod "mask_batch"
        [.i32 req_ptr, .i32 out_ptr, .i32 (BitVec.ofNat 32 req.length), .i32 avail.toBitVec] mem fuel =
        .ok valsScalar memFinal costScalar ∧
      execSimdModule maskSimdMod "mask_batch"
        [.i32 req_ptr, .i32 out_ptr, .i32 (BitVec.ofNat 32 req.length), .i32 avail.toBitVec] mem fuel =
        .ok (valsScalar.map ValSimd.ofScalar) memFinal costSimd := by
  have hfs : maskScalarFuel req.length ≤ fuel := Nat.le_trans (Nat.le_max_left _ _) hfuel
  have hfv : maskSimdFuel req.length ≤ fuel := Nat.le_trans (Nat.le_max_right _ _) hfuel
  obtain ⟨mScal, cScal, _, hscal, hpScal, _, _, _⟩ :=
    maskScalar_total_correct mem req_ptr out_ptr req avail hin fuel hfs
  obtain ⟨mSimd, cSimd, _, hsimd, hpSimd, _, _, _, _, _⟩ :=
    maskSimd_total_correct mem req_ptr out_ptr req avail hin fuel hfv
  have hmemEq : mSimd = mScal :=
    mem_eq_of_prefix mem mSimd mScal out_ptr.toNat req avail hpSimd hpScal
  refine ⟨[.i32 (BitVec.ofNat 32 (featureMaskMatchCount req avail))], mScal, cScal, cSimd, ?_, ?_⟩
  · unfold execModule; rw [hscal]; rfl
  · unfold execSimdModule; rw [hsimd, hmemEq]; rfl

/-! ## 8. Negative Refutations -/

private theorem decodeU32Leb_byte (b : UInt8) (n : Nat) (hbn : b.toNat = n) (hb : n < 128) (rest : List UInt8) :
    decodeU32Leb (b :: rest) = .ok (n, rest) := by
  have h := decodeU32Leb_encodeU32Leb n (by omega) rest
  have henc : encodeU32Leb n = [b] := by
    unfold encodeU32Leb encodeU32LebGo
    have h1 : UInt8.ofNat n = b := by rw [← hbn]; exact UInt8.ofNat_toNat
    simp [hb, h1]
  simpa [henc] using h

private theorem decodeSections_type0 (rem : Nat) (m : WasmModule) (rest : List UInt8) :
    decodeSections (rem + 1) 0 m ((1 : UInt8) :: rest) =
      (do
        let (sz, r1) ← decodeU32Leb rest
        let (payload, r2) ← takeExact sz r1
        let m' ← do
          let (ts, remP) ← decodeVec decodeFuncType payload
          if !remP.isEmpty then .error .sectionSizeMismatch else .ok { m with types := ts }
        decodeSections rem 1 m' r2) := rfl

private theorem decodeSections_func1 (rem : Nat) (m : WasmModule) (rest : List UInt8) :
    decodeSections (rem + 1) 1 m ((3 : UInt8) :: rest) =
      (do
        let (sz, r1) ← decodeU32Leb rest
        let (payload, r2) ← takeExact sz r1
        let m' ← do
          let (fs, remP) ← decodeVec decodeU32Leb payload
          if !remP.isEmpty then .error .sectionSizeMismatch else .ok { m with funcs := fs }
        decodeSections rem 3 m' r2) := rfl

private theorem decodeSections_mem3 (rem : Nat) (m : WasmModule) (rest : List UInt8) :
    decodeSections (rem + 1) 3 m ((5 : UInt8) :: rest) =
      (do
        let (sz, r1) ← decodeU32Leb rest
        let (payload, r2) ← takeExact sz r1
        let m' ← do
          let (ms, remP) ← decodeVec decodeMemLimits payload
          if !remP.isEmpty then .error .sectionSizeMismatch else
            match ms with
            | [] => .ok { m with memory := none }
            | [lim] => .ok { m with memory := some lim }
            | _ => .error .multiMemoryForbidden
        decodeSections rem 5 m' r2) := rfl

/-- Negative refutation 1 (`neg_maskSimd_rejected_by_scalar_profile`):
    The scalar `wasm_int` decoder strictly REJECTS the exact canonical binary
    bytes of `maskSimdMod` with `.error .simdForbidden` (hitting the `v128` local
    type byte `0x7B` in the code section). -/
theorem neg_maskSimd_rejected_by_scalar_profile :
    WrelaTargets.Isa.Wasm.decodeModule (WrelaTargets.Isa.WasmSimd.encodeSimdModule maskSimdMod) =
      .error .simdForbidden := by
  have hexpLen : (encodeVec encodeExport maskSimdMod.exports).length < 2 ^ 32 := by
    simp only [maskSimdMod, encodeVec, encodeExport, encodeName, encodeU32Leb, encodeU32LebGo,
               List.flatMap_cons, List.flatMap_nil, List.length_append, List.length_cons,
               List.length_nil, string_utf8_len]
    decide
  have hdecExp : decodeVec decodeExport (encodeVec encodeExport maskSimdMod.exports) =
      .ok (maskSimdMod.exports, []) := by
    unfold decodeVec encodeVec
    simp only [maskSimdMod, List.length_cons, List.length_nil, List.flatMap_cons, List.flatMap_nil,
               List.append_nil]
    rw [decodeU32Leb_encodeU32Leb 2 (by decide)]
    simp only [bind, Except.bind, decodeVecN]
    rw [decodeExport_encodeExport_mask _ (by rw [string_utf8_len]; decide) (by decide)]
    dsimp only
    have h2 := decodeExport_encodeExport_mask { name := "mask_batch", desc := .func 0 }
      (by rw [string_utf8_len]; decide) (by decide) []
    rw [List.append_nil] at h2
    rw [h2]; rfl
  have hcodeRej :
      decodeSections 2 7
        ({ types := [{ params := [.i32, .i32, .i32, .i32], results := [.i32] }], funcs := [0],
           memory := some { minPages := 8, maxPages := 8 }, exports := maskSimdMod.exports, codes := [] } : WasmModule)
        (encodeCodeSecSimd maskSimdMod) = .error .simdForbidden := by
    have hbodyLen : (encodeFuncBodySimdPayload maskSimdFuncBody).length < 2 ^ 32 := by
      have := maskSimdBody_len_lt2000; omega
    have hsecLen : (encodeVec encodeFuncBodySimd [maskSimdFuncBody]).length < 2 ^ 32 := by
      simp only [encodeVec, encodeFuncBodySimd, List.flatMap_cons, List.flatMap_nil,
                 List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
      have h1 := encodeU32Leb_len_le5 1
      have h2 := encodeU32Leb_len_le5 (encodeFuncBodySimdPayload maskSimdFuncBody).length
      have h3 := maskSimdBody_len_lt2000
      omega
    unfold encodeCodeSecSimd encodeSection
    simp only [maskSimdMod, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
               List.cons_append, List.nil_append, decodeSections]
    rw [decodeU32Leb_encodeU32Leb _ hsecLen]
    simp only [bind, Except.bind, takeExact, Nat.lt_irrefl, ↓reduceIte, List.take_length, List.drop_length]
    unfold decodeVec encodeVec
    simp only [List.length_cons, List.length_nil, List.flatMap_cons, List.flatMap_nil,
               List.append_nil, encodeFuncBodySimd]
    rw [decodeU32Leb_encodeU32Leb 1 (by decide)]
    simp only [bind, Except.bind, decodeVecN, decodeFuncBody]
    rw [decodeU32Leb_encodeU32Leb _ hbodyLen]
    simp only [takeExact, Nat.lt_irrefl, ↓reduceIte, List.take_length, List.drop_length]
    unfold encodeFuncBodySimdPayload maskSimdFuncBody
    have hlocBytes : encodeVec encodeLocalDeclSimd
        [{ count := 4, ty := ValTypeSimd.i32 }, { count := 3, ty := ValTypeSimd.v128 }] =
        [2, 4, 0x7F, 3, 0x7B] := rfl
    rw [hlocBytes]
    have hvt127 : ∀ r, decodeValType (127 :: r) = .ok (.i32, r) := fun _ => rfl
    have hvt123 : ∀ r, decodeValType (123 :: r) = .error .simdForbidden := fun _ => rfl
    have hrej : ∀ tail : List UInt8,
        decodeVec decodeLocalDecl ([2, 4, 0x7F, 3, 0x7B] ++ tail) = .error .simdForbidden := by
      intro tail
      simp only [List.cons_append, List.nil_append, decodeVec]
      rw [decodeU32Leb_byte 2 2 rfl (by decide)]
      dsimp only [bind, Except.bind, pure, Except.pure, decodeVecN, decodeLocalDecl]
      rw [decodeU32Leb_byte 4 4 rfl (by decide)]
      dsimp only [bind, Except.bind, pure, Except.pure]
      rw [hvt127]; dsimp only [bind, Except.bind, pure, Except.pure]
      rw [decodeU32Leb_byte 3 3 rfl (by decide)]
      dsimp only [bind, Except.bind, pure, Except.pure]
      rw [hvt123]
    simp only [List.append_assoc]
    rw [hrej]; rfl
  unfold WrelaTargets.Isa.Wasm.decodeModule WrelaTargets.Isa.WasmSimd.encodeSimdModule
  have hprefix :
      WASM_MAGIC ++ WASM_VERSION ++ encodeTypeSecSimd maskSimdMod ++ encodeFuncSecSimd maskSimdMod ++
      encodeMemSecSimd maskSimdMod ++ encodeExportSecSimd maskSimdMod ++ encodeCodeSecSimd maskSimdMod =
      WASM_MAGIC ++ WASM_VERSION ++
        (encodeTypeSecSimd maskSimdMod ++ encodeFuncSecSimd maskSimdMod ++ encodeMemSecSimd maskSimdMod ++
         (7 :: encodeU32Leb (encodeVec encodeExport maskSimdMod.exports).length ++
           (encodeVec encodeExport maskSimdMod.exports ++ encodeCodeSecSimd maskSimdMod))) := by
    simp only [encodeExportSecSimd, encodeSection, maskSimdMod, List.isEmpty_cons, Bool.false_eq_true,
               ↓reduceIte, List.append_assoc, List.cons_append, List.nil_append]
  rw [hprefix]
  have hlen8 : ¬ ((WASM_MAGIC ++ WASM_VERSION ++
      (encodeTypeSecSimd maskSimdMod ++ encodeFuncSecSimd maskSimdMod ++ encodeMemSecSimd maskSimdMod ++
       (7 :: encodeU32Leb (encodeVec encodeExport maskSimdMod.exports).length ++
         (encodeVec encodeExport maskSimdMod.exports ++ encodeCodeSecSimd maskSimdMod)))).length < 8) := by
    simp only [WASM_MAGIC, WASM_VERSION, List.length_append, List.length_cons, List.length_nil]
    omega
  simp only [↓reduceIte, WASM_MAGIC, WASM_VERSION, List.append_assoc,
             List.cons_append, List.nil_append, List.take_succ_cons, List.take_zero,
             List.drop_succ_cons, List.drop_zero, bne_self_eq_false, Bool.false_eq_true]
  have htakeApp : ∀ (xs rest : List UInt8), takeExact xs.length (xs ++ rest) = .ok (xs, rest) := by
    intro xs rest; unfold takeExact; simp [Nat.not_lt_of_ge (Nat.le_add_right _ _)]
  have hvt127 : ∀ r, decodeValType (127 :: r) = .ok (.i32, r) := fun _ => rfl
  have hft96 : ∀ r, decodeFuncType (96 :: r) =
      (do let (ps, r1) ← decodeVec decodeValType r; let (rs, r2) ← decodeVec decodeValType r1; pure ({ params := ps, results := rs }, r2)) :=
    fun _ => rfl
  have hml1 : ∀ r, decodeMemLimits (1 :: r) =
      (do let (mn, r1) ← decodeU32Leb r; let (mx, r2) ← decodeU32Leb r1; pure ({ minPages := mn, maxPages := mx }, r2)) :=
    fun _ => rfl
  have hdecType : decodeVec decodeFuncType [1, 96, 4, 127, 127, 127, 127, 1, 127] =
      .ok ([{ params := [.i32, .i32, .i32, .i32], results := [.i32] }], []) := by
    unfold decodeVec
    rw [decodeU32Leb_byte 1 1 rfl (by decide)]
    dsimp only [bind, Except.bind, pure, Except.pure, decodeVecN]
    rw [hft96]; dsimp only [bind, Except.bind, pure, Except.pure, decodeVec]
    rw [decodeU32Leb_byte 4 4 rfl (by decide)]
    dsimp only [bind, Except.bind, pure, Except.pure, decodeVecN]
    rw [hvt127]; dsimp only [bind, Except.bind, pure, Except.pure]
    rw [hvt127]; dsimp only [bind, Except.bind, pure, Except.pure]
    rw [hvt127]; dsimp only [bind, Except.bind, pure, Except.pure]
    rw [hvt127]; dsimp only [bind, Except.bind, pure, Except.pure]
    rw [decodeU32Leb_byte 1 1 rfl (by decide)]
    dsimp only [bind, Except.bind, pure, Except.pure, decodeVecN]
    rw [hvt127]
  have hdecFunc : decodeVec decodeU32Leb [1, 0] = .ok ([0], []) := by
    unfold decodeVec
    rw [decodeU32Leb_byte 1 1 rfl (by decide)]
    dsimp only [bind, Except.bind, pure, Except.pure, decodeVecN]
    rw [decodeU32Leb_byte 0 0 rfl (by decide)]
  have hdecMem : decodeVec decodeMemLimits [1, 1, 8, 8] = .ok ([{ minPages := 8, maxPages := 8 }], []) := by
    unfold decodeVec
    rw [decodeU32Leb_byte 1 1 rfl (by decide)]
    dsimp only [bind, Except.bind, pure, Except.pure, decodeVecN]
    rw [hml1]; dsimp only [bind, Except.bind, pure, Except.pure]
    rw [decodeU32Leb_byte 8 8 rfl (by decide)]
    dsimp only [bind, Except.bind, pure, Except.pure]
    rw [decodeU32Leb_byte 8 8 rfl (by decide)]
  have h135 :
      ∀ tail,
        decodeSections 6 0 ({ types := [], funcs := [], memory := none, exports := [], codes := [] } : WasmModule)
          (encodeTypeSecSimd maskSimdMod ++ encodeFuncSecSimd maskSimdMod ++ encodeMemSecSimd maskSimdMod ++ tail) =
        decodeSections 3 5
          ({ types := [{ params := [.i32, .i32, .i32, .i32], results := [.i32] }], funcs := [0],
             memory := some { minPages := 8, maxPages := 8 }, exports := [], codes := [] } : WasmModule) tail := by
    intro tail
    have heq1 : encodeTypeSecSimd maskSimdMod ++ encodeFuncSecSimd maskSimdMod ++ encodeMemSecSimd maskSimdMod ++ tail =
        (1 :: 9 :: ([1, 96, 4, 127, 127, 127, 127, 1, 127] ++
        (3 :: 2 :: ([1, 0] ++ (5 :: 4 :: ([1, 1, 8, 8] ++ tail)))))) := rfl
    rw [heq1]
    rw [decodeSections_type0 5]
    rw [decodeU32Leb_byte 9 9 rfl (by decide)]
    dsimp only [bind, Except.bind]
    have ht9 : takeExact 9 ([1, 96, 4, 127, 127, 127, 127, 1, 127] ++
        (3 :: 2 :: ([1, 0] ++ (5 :: 4 :: ([1, 1, 8, 8] ++ tail))))) =
        .ok ([1, 96, 4, 127, 127, 127, 127, 1, 127], 3 :: 2 :: ([1, 0] ++ (5 :: 4 :: ([1, 1, 8, 8] ++ tail)))) :=
      htakeApp [1, 96, 4, 127, 127, 127, 127, 1, 127] _
    rw [ht9]; dsimp only [bind, Except.bind]
    rw [hdecType]; dsimp only [bind, Except.bind, List.isEmpty_nil, Bool.not_true]
    rw [decodeSections_func1 4]
    rw [decodeU32Leb_byte 2 2 rfl (by decide)]
    dsimp only [bind, Except.bind]
    have ht2 : takeExact 2 ([1, 0] ++ (5 :: 4 :: ([1, 1, 8, 8] ++ tail))) =
        .ok ([1, 0], 5 :: 4 :: ([1, 1, 8, 8] ++ tail)) := htakeApp [1, 0] _
    rw [ht2]; dsimp only [bind, Except.bind]
    rw [hdecFunc]; dsimp only [bind, Except.bind, List.isEmpty_nil, Bool.not_true]
    rw [decodeSections_mem3 3]
    rw [decodeU32Leb_byte 4 4 rfl (by decide)]
    dsimp only [bind, Except.bind]
    have ht4 : takeExact 4 ([1, 1, 8, 8] ++ tail) = .ok ([1, 1, 8, 8], tail) := htakeApp [1, 1, 8, 8] _
    rw [ht4]; dsimp only [bind, Except.bind]
    rw [hdecMem]; rfl
  rw [show encodeTypeSecSimd maskSimdMod ++ (encodeFuncSecSimd maskSimdMod ++ (encodeMemSecSimd maskSimdMod ++
      (7 :: (encodeU32Leb (encodeVec encodeExport maskSimdMod.exports).length ++
        (encodeVec encodeExport maskSimdMod.exports ++ encodeCodeSecSimd maskSimdMod))))) =
      encodeTypeSecSimd maskSimdMod ++ encodeFuncSecSimd maskSimdMod ++ encodeMemSecSimd maskSimdMod ++
      (7 :: (encodeU32Leb (encodeVec encodeExport maskSimdMod.exports).length ++
        (encodeVec encodeExport maskSimdMod.exports ++ encodeCodeSecSimd maskSimdMod))) by
    simp only [List.append_assoc]]
  rw [h135]
  unfold decodeSections
  simp only [show ¬ ((7 : UInt8).toNat ≤ 5) by decide, ↓reduceIte]
  rw [decodeU32Leb_encodeU32Leb _ hexpLen]
  have htakeExp :
      takeExact (encodeVec encodeExport maskSimdMod.exports).length
        (encodeVec encodeExport maskSimdMod.exports ++ encodeCodeSecSimd maskSimdMod) =
      .ok (encodeVec encodeExport maskSimdMod.exports, encodeCodeSecSimd maskSimdMod) := by
    unfold takeExact
    simp [Nat.not_lt_of_ge (Nat.le_add_right _ _)]
  simp only [bind, Except.bind, htakeExp, hdecExp, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  exact hcodeRej

/-- Buggy SIMD mask-batch module that swaps lanes 0 and 1 when writing outputs
    (still returns the right count `cnt`, but breaks stable catalog ordering!). -/
def maskSimdReorderedVecBody : List InstrSimd :=
  [ .local_get 2, .local_get 4, .i32_sub, .i32_const 4#32, .i32_lt_u, .br_if 1
  , .local_get 0, .local_get 4, .i32_const 2#32, .i32_shl, .i32_add
  , .v128_load { align := 0, offset := 0 }, .local_set 9
  , .local_get 9, .local_get 8, .v128_and, .local_get 9, .i32x4_eq, .local_set 10
  -- BUG: writes lane 1 at offset 0 and lane 0 at offset 1!
  , .local_get 10, .i32x4_extract_lane 1, .i32_const 1#32, .i32_and, .local_set 6
  , .local_get 1, .local_get 4, .i32_add, .local_get 6, .i32_store8 { align := 0, offset := 0 }
  , .local_get 5, .local_get 6, .i32_add, .local_set 5
  , .local_get 10, .i32x4_extract_lane 0, .i32_const 1#32, .i32_and, .local_set 6
  , .local_get 1, .local_get 4, .i32_add, .local_get 6, .i32_store8 { align := 0, offset := 1 }
  , .local_get 5, .local_get 6, .i32_add, .local_set 5
  ] ++
  maskSimdLaneStore 2 ++
  maskSimdLaneStore 3 ++
  [ .local_get 4, .i32_const 4#32, .i32_add, .local_set 4, .br 0 ]

def maskSimdBuggyReorderMod : WasmSimdModule :=
  { types   := [{ params := [.i32, .i32, .i32, .i32], results := [.i32] }]
    funcs   := [0]
    memory  := some { minPages := 8, maxPages := 8 }
    exports := [ { name := "memory", desc := .mem 0 }
               , { name := "mask_batch", desc := .func 0 } ]
    codes   := [{ locals := [{ count := 4, ty := .i32 }, { count := 3, ty := .v128 }]
                  body   := maskSimdSetup ++
                            [ .block .empty [ .loop .empty maskSimdReorderedVecBody ]
                            , .block .empty [ .loop .empty maskSimdTailBody ]
                            , .local_get 5 ] }] }

/-- Concrete memory holding `req = [1, 2, 0, 3]` at offset 0 (16 bytes) and 4-byte output at offset 16. -/
private def negMaskTestMem : WasmMem :=
  { pages := 1
    bytes := #[1, 0, 0, 0,  2, 0, 0, 0,  0, 0, 0, 0,  3, 0, 0, 0,
               0, 0, 0, 0] }

/-- Negative refutation 2 (`neg_reordered_mask_output_fails_spec`):
    `maskSimdBuggyReorderMod` (which swaps output positions 0 and 1) validates cleanly
    under `wasm_simd128` yet writes `out[0] = 0 ≠ 1 = (featureMaskBatchSpec [1,2,0,3] 1)[0]`
    on a concrete valid `MaskBatchInput`! -/
theorem neg_reordered_mask_output_fails_spec :
    validateSimdModule maskSimdBuggyReorderMod = .ok { mod := maskSimdBuggyReorderMod } ∧
    MaskBatchInput negMaskTestMem 0#32 16#32 [1, 2, 0, 3] ∧
    ∃ memFinal cost,
      execSimdModule maskSimdBuggyReorderMod "mask_batch"
        [.i32 0#32, .i32 16#32, .i32 4#32, .i32 1#32] negMaskTestMem 300 =
        .ok [.i32 2#32] memFinal cost ∧
      memFinal.bytes.getD 16 0 ≠ (featureMaskBatchSpec [1, 2, 0, 3] 1)[0]'(by decide) := by
  refine ⟨?_, ?_, ?_⟩
  · have hvec :
        validateInstrsSimd maskSimdBuggyReorderMod
          #[.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .v128, .v128, .v128]
          { vals := [],
            ctrls := [{ kind := .loop, endTypes := [], height := 0, unreachable := false },
                      { kind := .block, endTypes := [], height := 0, unreachable := false },
                      { kind := .func, endTypes := [.i32], height := 0, unreachable := false }] }
          maskSimdReorderedVecBody =
        .ok { vals := [],
              ctrls := [{ kind := .loop, endTypes := [], height := 0, unreachable := true },
                        { kind := .block, endTypes := [], height := 0, unreachable := false },
                        { kind := .func, endTypes := [.i32], height := 0, unreachable := false }] } := by
      unfold maskSimdReorderedVecBody
      rw [validateInstrsSimd_append, validateInstrsSimd_append, validateInstrsSimd_append]
      have hpre :
          validateInstrsSimd maskSimdBuggyReorderMod
            #[.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .v128, .v128, .v128]
            { vals := [],
              ctrls := [{ kind := .loop, endTypes := [], height := 0, unreachable := false },
                        { kind := .block, endTypes := [], height := 0, unreachable := false },
                        { kind := .func, endTypes := [.i32], height := 0, unreachable := false }] }
            [ .local_get 2, .local_get 4, .i32_sub, .i32_const 4#32, .i32_lt_u, .br_if 1
            , .local_get 0, .local_get 4, .i32_const 2#32, .i32_shl, .i32_add
            , .v128_load { align := 0, offset := 0 }, .local_set 9
            , .local_get 9, .local_get 8, .v128_and, .local_get 9, .i32x4_eq, .local_set 10
            , .local_get 10, .i32x4_extract_lane 1, .i32_const 1#32, .i32_and, .local_set 6
            , .local_get 1, .local_get 4, .i32_add, .local_get 6, .i32_store8 { align := 0, offset := 0 }
            , .local_get 5, .local_get 6, .i32_add, .local_set 5
            , .local_get 10, .i32x4_extract_lane 0, .i32_const 1#32, .i32_and, .local_set 6
            , .local_get 1, .local_get 4, .i32_add, .local_get 6, .i32_store8 { align := 0, offset := 1 }
            , .local_get 5, .local_get 6, .i32_add, .local_set 5 ] =
          .ok { vals := [],
                ctrls := [{ kind := .loop, endTypes := [], height := 0, unreachable := false },
                          { kind := .block, endTypes := [], height := 0, unreachable := false },
                          { kind := .func, endTypes := [.i32], height := 0, unreachable := false }] } := by
        repeat (rw [valInstrsSimd_step _ _ _ _ _ _ rfl])
        rfl
      rw [hpre]; dsimp only [bind, Except.bind]
      rw [maskSimd_validate_lane maskSimdBuggyReorderMod rfl 2 (by decide) _ rfl]; dsimp only [bind, Except.bind]
      rw [maskSimd_validate_lane maskSimdBuggyReorderMod rfl 3 (by decide) _ rfl]; dsimp only [bind, Except.bind]
      repeat (rw [valInstrsSimd_step _ _ _ _ _ _ rfl])
      rfl
    let locs : Array ValTypeSimd := #[.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .v128, .v128, .v128]
    let st0 : ValStateSimd := { vals := [], ctrls := [{ kind := .func, endTypes := [.i32], height := 0, unreachable := false }] }
    have hblk1 : validateInstrSimd maskSimdBuggyReorderMod locs st0 (.block .empty [.loop .empty maskSimdReorderedVecBody]) = .ok st0 := by
      simp only [validateInstrSimd, validateInstrsSimd, ValStateSimd.pushCtrl, BlockTypeSimd.resultTypes,
                 List.length_nil, bind, Except.bind, pure, Except.pure, locs, st0]
      rw [hvec]; rfl
    have hblk2 : validateInstrSimd maskSimdBuggyReorderMod locs st0 (.block .empty [.loop .empty maskSimdTailBody]) = .ok st0 := by
      simp only [validateInstrSimd, validateInstrsSimd, ValStateSimd.pushCtrl, BlockTypeSimd.resultTypes,
                 List.length_nil, bind, Except.bind, pure, Except.pure, locs, st0]
      rw [maskSimd_validate_tail maskSimdBuggyReorderMod rfl]; rfl
    have hbody :
        validateInstrsSimd maskSimdBuggyReorderMod locs st0
          (maskSimdSetup ++
            [ .block .empty [ .loop .empty maskSimdReorderedVecBody ]
            , .block .empty [ .loop .empty maskSimdTailBody ]
            , .local_get 5 ]) = .ok (st0.pushVal (some .i32)) := by
      rw [validateInstrsSimd_append, maskSimd_validate_setup]
      simp only [bind, Except.bind]
      rw [valInstrsSimd_step _ _ _ _ _ _ hblk1]
      rw [valInstrsSimd_step _ _ _ _ _ _ hblk2]
      rw [valInstrsSimd_step _ _ _ _ _ _ (show validateInstrSimd maskSimdBuggyReorderMod locs st0 (.local_get 5) = .ok (st0.pushVal (some .i32)) from rfl)]
      rfl
    have hfn : validateFuncSimd maskSimdBuggyReorderMod 0
        { locals := [{ count := 4, ty := .i32 }, { count := 3, ty := .v128 }]
          body   := maskSimdSetup ++
                    [ .block .empty [ .loop .empty maskSimdReorderedVecBody ]
                    , .block .empty [ .loop .empty maskSimdTailBody ]
                    , .local_get 5 ] } = .ok () := by
      unfold validateFuncSimd
      have hty : maskSimdBuggyReorderMod.types[0]? = some { params := [.i32, .i32, .i32, .i32], results := [.i32] } := rfl
      rw [hty]; dsimp only
      have hloc : expandLocalTypesSimd [.i32, .i32, .i32, .i32]
          [{ count := 4, ty := .i32 }, { count := 3, ty := .v128 }] =
          .ok #[.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .v128, .v128, .v128] := rfl
      rw [hloc]; dsimp only [bind, Except.bind]
      rw [hbody]; rfl
    have hfl : validateFuncListSimd maskSimdBuggyReorderMod maskSimdBuggyReorderMod.funcs maskSimdBuggyReorderMod.codes = .ok () := by
      change (do let _ ← validateFuncSimd maskSimdBuggyReorderMod 0 _; pure ()) = .ok ()
      rw [hfn]; rfl
    exact validateSimdModule_ok_of_parts maskSimdBuggyReorderMod { minPages := 8, maxPages := 8 }
      rfl rfl rfl (by decide) (by decide) rfl rfl hfl
  · refine ⟨⟨by decide, ?_⟩, by decide, Or.inr (by decide), by decide, by decide⟩
    intro j hj
    match j with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
    | _ + 4 => simp at hj; omega
  · refine ⟨{ pages := 1, bytes := #[1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 1, 1, 0] }, ?_, ?_, by decide⟩
    rotate_left 1
    · have hreqIn : MemHasU32Array negMaskTestMem 0 [1, 2, 0, 3] := by
        refine ⟨by decide, ?_⟩
        intro j hj
        match j with | 0 | 1 | 2 | 3 => rfl | _ + 4 => simp at hj; omega
      unfold execSimdModule execSimdModuleObs runSimdObs
      have hfind : findExportedFuncSimd maskSimdBuggyReorderMod "mask_batch" = some 0 := rfl
      rw [hfind]; dsimp only
      have hinit : initExecStateSimd maskSimdBuggyReorderMod 0
          [.i32 0#32, .i32 16#32, .i32 4#32, .i32 1#32] negMaskTestMem =
          some { mem := negMaskTestMem, cost := WasmSimdCostVec.zero,
                 frames := [{ locals := #[.i32 0#32, .i32 16#32, .i32 4#32, .i32 1#32,
                                          .i32 0#32, .i32 0#32, .i32 0#32, .i32 0#32,
                                          .v128 0#128, .v128 0#128, .v128 0#128],
                              resultArity := 1,
                              labels := [{ kind := .func, arity := 1, resultArity := 1, vals := [],
                                           rest := maskSimdSetup ++
                                                   [ .block .empty [ .loop .empty maskSimdReorderedVecBody ]
                                                   , .block .empty [ .loop .empty maskSimdTailBody ]
                                                   , .local_get 5 ] }] }] } := rfl
      rw [hinit]; dsimp only [maskSimdSetup, List.cons_append, List.nil_append]
      -- 9 setup steps + 2 enter block/loop = 11 steps (zero kernel `2^128` reduction!)
      rw [show (300 : Nat) = 299 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, arr11_get3, updateTopLabelSimd]
      rw [show (299 : Nat) = 298 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
      rw [show (298 : Nat) = 297 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
      rw [show (297 : Nat) = 296 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
      rw [show (296 : Nat) = 295 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, arr11_get3, updateTopLabelSimd]
      rw [show (295 : Nat) = 294 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
      rw [show (294 : Nat) = 293 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
      rw [show (293 : Nat) = 292 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd, splat_broadcast_u32]
      rw [show (292 : Nat) = 291 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, arr11_size, show (8 : Nat) < 11 by decide, ↓reduceIte, arr11_set8]
      rw [show (291 : Nat) = 290 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, BlockTypeSimd.arity]
      rw [show (290 : Nat) = 289 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, BlockTypeSimd.arity]
      -- 19 steps: check `4 - 0 < 4` (false), `v128.load`, `v128.and`, `i32x4.eq`
      let laneSwap0 : List InstrSimd :=
        [ .local_get 10, .i32x4_extract_lane 1, .i32_const 1#32, .i32_and, .local_set 6
        , .local_get 1, .local_get 4, .i32_add, .local_get 6, .i32_store8 { align := 0, offset := 0 }
        , .local_get 5, .local_get 6, .i32_add, .local_set 5 ]
      let laneSwap1 : List InstrSimd :=
        [ .local_get 10, .i32x4_extract_lane 0, .i32_const 1#32, .i32_and, .local_set 6
        , .local_get 1, .local_get 4, .i32_add, .local_get 6, .i32_store8 { align := 0, offset := 1 }
        , .local_get 5, .local_get 6, .i32_add, .local_set 5 ]
      let lane2 : List InstrSimd :=
        [ .local_get 10, .i32x4_extract_lane 2, .i32_const 1#32, .i32_and, .local_set 6
        , .local_get 1, .local_get 4, .i32_add, .local_get 6, .i32_store8 { align := 0, offset := 2 }
        , .local_get 5, .local_get 6, .i32_add, .local_set 5 ]
      let lane3 : List InstrSimd :=
        [ .local_get 10, .i32x4_extract_lane 3, .i32_const 1#32, .i32_and, .local_set 6
        , .local_get 1, .local_get 4, .i32_add, .local_get 6, .i32_store8 { align := 0, offset := 3 }
        , .local_get 5, .local_get 6, .i32_add, .local_set 5 ]
      let vecTail : List InstrSimd :=
        [ .local_get 4, .i32_const 4#32, .i32_add, .local_set 4, .br 0 ]
      have hlfExp :
          ({ kind := .loop maskSimdReorderedVecBody, arity := 0, resultArity := 0, vals := [], rest := maskSimdReorderedVecBody } : LabelFrameSimd) =
          { kind := .loop maskSimdReorderedVecBody, arity := 0, resultArity := 0, vals := [],
            rest := .local_get 2 :: .local_get 4 :: .i32_sub :: .i32_const 4#32 :: .i32_lt_u :: .br_if 1 ::
                    .local_get 0 :: .local_get 4 :: .i32_const 2#32 :: .i32_shl :: .i32_add ::
                    .v128_load { align := 0, offset := 0 } :: .local_set 9 ::
                    .local_get 9 :: .local_get 8 :: .v128_and :: .local_get 9 :: .i32x4_eq :: .local_set 10 ::
                    (laneSwap0 ++ (laneSwap1 ++ (lane2 ++ (lane3 ++ vecTail)))) } := rfl
      rw [hlfExp]
      have hread : readV128 negMaskTestMem 0 = .ok (mkI32x4 1#32 2#32 0#32 3#32) := by
        simpa using readV128_of_MemHasU32Array negMaskTestMem 0 [1, 2, 0, 3] hreqIn 0 (by decide)
      have hc0 : decide ((4#32 - 0#32 : BitVec 32).toNat < (4#32).toNat) = false := by decide
      have hsh0 : ((0#32 : BitVec 32) + BitVec.shiftLeft 0#32 ((2#32 : BitVec 32).toNat % 32)).toNat + 0 = 0 := by decide
      have hc1 : decide ((BitVec.ofNat 32 4 - (BitVec.ofNat 32 0 + 4#32)).toNat < (4#32).toNat) = true := by decide
      have hc2 : decide ((BitVec.ofNat 32 0 + 4#32).toNat ≥ (BitVec.ofNat 32 4).toNat) = true := by decide
      rw [show (289 : Nat) = 288 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, arr11_get2, updateTopLabelSimd]
      rw [show (288 : Nat) = 287 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, arr11_get4, updateTopLabelSimd]
      rw [show (287 : Nat) = 286 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
      rw [show (286 : Nat) = 285 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
      rw [show (285 : Nat) = 284 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd, boolToI32Simd, hc0, Bool.false_eq_true, ↓reduceIte]
      rw [show (284 : Nat) = 283 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, bv32_zero_bne_zero, Bool.false_eq_true, ↓reduceIte, updateTopLabelSimd]
      rw [show (283 : Nat) = 282 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, arr11_get0, updateTopLabelSimd]
      rw [show (282 : Nat) = 281 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, arr11_get4, updateTopLabelSimd]
      rw [show (281 : Nat) = 280 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
      rw [show (280 : Nat) = 279 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
      rw [show (279 : Nat) = 278 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
      rw [show (278 : Nat) = 277 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, execLoadV128, updateTopLabelSimd, hsh0, hread]
      rw [show (277 : Nat) = 276 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, arr11_size, show (9 : Nat) < 11 by decide, ↓reduceIte, arr11_set9]
      rw [show (276 : Nat) = 275 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, arr11_get9, updateTopLabelSimd]
      rw [show (275 : Nat) = 274 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, arr11_get8, updateTopLabelSimd]
      rw [show (274 : Nat) = 273 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
      rw [show (273 : Nat) = 272 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, arr11_get9, updateTopLabelSimd]
      rw [show (272 : Nat) = 271 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
      rw [show (271 : Nat) = 270 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, arr11_size, show (10 : Nat) < 11 by decide, ↓reduceIte, arr11_set10]
      -- Compute the 4 exact lane bits (`[1, 0, 1, 0]` for `req = [1, 2, 0, 3], avail = 1`)
      let veqC := i32x4Eq (v128And (mkI32x4 1#32 2#32 0#32 3#32) (mkI32x4 1#32 1#32 1#32 1#32)) (mkI32x4 1#32 2#32 0#32 3#32)
      have hl : ∀ (k : Nat) (hk : k < 4),
          extractLaneI32x4 veqC k =
            match k with | 0 => 0xFFFFFFFF#32 | 1 => 0#32 | 2 => 0xFFFFFFFF#32 | _ => 0#32 := by
        intro k hk
        dsimp only [veqC]
        rw [v128And_mkI32x4, i32x4_eq_lanes _ _ k hk,
            extractLaneI32x4_mkI32x4 _ _ _ _ k hk, extractLaneI32x4_mkI32x4 _ _ _ _ k hk]
        match k with | 0 | 1 | 2 | 3 => rfl | _ + 4 => omega
      have hb1 : extractLaneI32x4 veqC 1 &&& 1#32 = BitVec.ofNat 32 (0 : UInt8).toNat := by rw [hl 1 (by decide)]; rfl
      have hb0 : extractLaneI32x4 veqC 0 &&& 1#32 = BitVec.ofNat 32 (1 : UInt8).toNat := by rw [hl 0 (by decide)]; rfl
      have hb2 : extractLaneI32x4 veqC 2 &&& 1#32 = BitVec.ofNat 32 (1 : UInt8).toNat := by rw [hl 2 (by decide)]; rfl
      have hb3 : extractLaneI32x4 veqC 3 &&& 1#32 = BitVec.ofNat 32 (0 : UInt8).toNat := by rw [hl 3 (by decide)]; rfl
      -- 4 compositional lane stores (swapped: lane 1 -> off 0, lane 0 -> off 1, lane 2 -> off 2, lane 3 -> off 3)
      have hlocEq :
          (#[.i32 0#32, .i32 16#32, .i32 4#32, .i32 1#32, .i32 0#32, .i32 0#32, .i32 0#32, .i32 0#32,
             .v128 (mkI32x4 1#32 1#32 1#32 1#32), .v128 (mkI32x4 1#32 2#32 0#32 3#32), .v128 veqC] : Array ValSimd) =
          #[.i32 0#32, .i32 16#32, .i32 (BitVec.ofNat 32 4), .i32 (1 : UInt32).toBitVec,
            .i32 (BitVec.ofNat 32 0), .i32 (BitVec.ofNat 32 0), .i32 0#32, .i32 0#32,
            .v128 (mkI32x4 1#32 1#32 1#32 1#32), .v128 (mkI32x4 1#32 2#32 0#32 3#32), .v128 veqC] := rfl
      rw [hlocEq]
      let m1 : WasmMem := { negMaskTestMem with bytes := negMaskTestMem.bytes.set! ((16#32 : BitVec 32).toNat + 0 + 0) 0 }
      let m2 : WasmMem := { m1 with bytes := m1.bytes.set! ((16#32 : BitVec 32).toNat + 0 + 1) 1 }
      let m3 : WasmMem := { m2 with bytes := m2.bytes.set! ((16#32 : BitVec 32).toNat + 0 + 2) 1 }
      rw [show (270 : Nat) = 256 + 14 by rfl]
      rw [maskSimd_lane_step maskSimdBuggyReorderMod negMaskTestMem 0#32 16#32 4 1 0 1 0 (by decide) 0 0#32 0#32 _ _ veqC 0
            (by decide) (by decide) hb1 (by decide) (by decide) _ _ _ _ 256]
      rw [show (256 : Nat) = 242 + 14 by rfl]
      rw [maskSimd_lane_step maskSimdBuggyReorderMod m1 0#32 16#32 4 1 0 0 1 (by decide) (0 + (0 : UInt8).toNat) _ 0#32 _ _ veqC 1
            (by decide) (by decide) hb0 (by decide) (by decide) _ _ _ _ 242]
      rw [show (242 : Nat) = 228 + 14 by rfl]
      rw [maskSimd_lane_step maskSimdBuggyReorderMod m2 0#32 16#32 4 1 0 2 2 (by decide) (0 + (0 : UInt8).toNat + (1 : UInt8).toNat) _ 0#32 _ _ veqC 1
            (by decide) (by decide) hb2 (by decide) (by decide) _ _ _ _ 228]
      rw [show (228 : Nat) = 214 + 14 by rfl]
      rw [maskSimd_lane_step maskSimdBuggyReorderMod m3 0#32 16#32 4 1 0 3 3 (by decide) (0 + (0 : UInt8).toNat + (1 : UInt8).toNat + (1 : UInt8).toNat) _ 0#32 _ _ veqC 0
            (by decide) (by decide) hb3 (by decide) (by decide) _ _ _ _ 214]
      -- 5 steps: `j += 4; br 0`
      rw [show (214 : Nat) = 213 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, vecTail, arr11_get4, updateTopLabelSimd]
      rw [show (213 : Nat) = 212 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
      rw [show (212 : Nat) = 211 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
      rw [show (211 : Nat) = 210 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, arr11_size, show (4 : Nat) < 11 by decide, ↓reduceIte, arr11_set4]
      rw [show (210 : Nat) = 209 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, execBranchSimd, List.getElem?_cons_zero, List.take_zero, List.drop_succ_cons, List.drop_zero, List.nil_append, Nat.not_lt_zero, ↓reduceIte]
      -- 6 steps exit vec loop + 2 enter tail + 4 exit tail + 1 `local_get 5` + 1 halt = 14 steps
      rw [hlfExp]
      rw [show (209 : Nat) = 208 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, arr11_get2, updateTopLabelSimd]
      rw [show (208 : Nat) = 207 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, arr11_get4, updateTopLabelSimd]
      rw [show (207 : Nat) = 206 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
      rw [show (206 : Nat) = 205 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
      rw [show (205 : Nat) = 204 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd, boolToI32Simd, hc1, ↓reduceIte]
      rw [show (204 : Nat) = 203 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, bv32_one_bne_zero, ↓reduceIte, execBranchSimd, List.getElem?_cons_succ, List.getElem?_cons_zero, List.take_zero, List.drop_succ_cons, List.drop_zero, List.nil_append, Nat.not_lt_zero]
      rw [show (203 : Nat) = 202 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, BlockTypeSimd.arity]
      rw [show (202 : Nat) = 201 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, BlockTypeSimd.arity]
      rw [show (201 : Nat) = 200 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, maskSimdTailBody, arr11_get4, updateTopLabelSimd]
      rw [show (200 : Nat) = 199 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, arr11_get2, updateTopLabelSimd]
      rw [show (199 : Nat) = 198 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd, boolToI32Simd, hc2, ↓reduceIte]
      rw [show (198 : Nat) = 197 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, bv32_one_bne_zero, ↓reduceIte, execBranchSimd, List.getElem?_cons_succ, List.getElem?_cons_zero, List.take_zero, List.drop_succ_cons, List.drop_zero, List.nil_append, Nat.not_lt_zero]
      rw [show (197 : Nat) = 196 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, arr11_get5, updateTopLabelSimd]
      rw [show (196 : Nat) = 195 + 1 by rfl, runSimdObsAux_succ]
      simp only [stepSimdObs, finishCallFrameSimd, List.length_cons, List.length_nil,
                 Nat.not_lt_of_ge (Nat.le_refl 1), ↓reduceIte, List.take_succ_cons, List.take_zero,
                 List.reverse_cons, List.reverse_nil, List.nil_append, eraseSimdObs]
      rfl

/-! ## 9. Private-ABI `handle_frame` SIMD Module (`maskSimdFrameMod`) Reusing `maskSimdVecBody` -/

/-- Private-ABI `handle_frame(mode, in_len) -> i32` function body for `feature_mask_batch_u32`
    under `wasm_simd128`. Reuses the EXACT `maskSimdSetup`, `maskSimdVecBody`, and
    `maskSimdTailBody` hot loop with zero duplication!
    Locals: 0=`mode`/`req_ptr`, 1=`in_len`/`out_ptr`, 2=`n`, 3=`avail`, 4=`j`, 5=`cnt`, 6=`m`, 7=`req`,
            8=`vavail`, 9=`vreq`, 10=`veq`. -/
def maskSimdFrameFuncBody : FuncBodySimd :=
  { locals := [ { count := 6, ty := .i32 }
              , { count := 3, ty := .v128 } ]
    body :=
      [ .local_get 0
      , .i32_const 0#32
      , .i32_ne
      , .if_ .empty [.i32_const 0xFFFFFFFF#32, .return_] none
      , .local_get 1
      , .i32_const 8#32
      , .i32_lt_u
      , .if_ .empty [.i32_const 0xFFFFFFFE#32, .return_] none
      , .i32_const 0x002000#32
      , .i32_load { align := 2, offset := 0 }
      , .local_set 2
      , .i32_const 0x104000#32
      , .local_get 2
      , .i32_store { align := 2, offset := 0 }
      , .i32_const 0x002004#32
      , .local_get 2
      , .i32_const 2#32
      , .i32_shl
      , .i32_add
      , .i32_load { align := 2, offset := 0 }
      , .local_set 3
      , .i32_const 0x002004#32
      , .local_set 0
      , .i32_const 0x104004#32
      , .local_set 1 ] ++
      maskSimdSetup ++
      [ .block .empty [.loop .empty maskSimdVecBody]
      , .block .empty [.loop .empty maskSimdTailBody]
      , .local_get 2
      , .i32_const 4#32
      , .i32_add ] }

/-- Real binary-encodable `wasm_simd128` private-ABI module for `feature_mask_batch_u32`. -/
def maskSimdFrameMod : WasmSimdModule :=
  { types   := [{ params := [.i32, .i32], results := [.i32] }]
    funcs   := [0]
    memory  := some { minPages := 36, maxPages := 36 }
    exports := [ { name := "memory", desc := .mem 0 }
               , { name := "handle_frame", desc := .func 0 } ]
    codes   := [maskSimdFrameFuncBody] }

def maskSimdFrameBytes : List UInt8 := encodeSimdModule maskSimdFrameMod

private theorem len_encodeI32Leb_0 : (encodeI32Leb 0#32).length = 1 := rfl
private theorem len_encodeI32Leb_8 : (encodeI32Leb 8#32).length = 1 := rfl
private theorem len_encodeI32Leb_neg1 : (encodeI32Leb 0xFFFFFFFF#32).length = 1 := rfl
private theorem len_encodeI32Leb_neg2 : (encodeI32Leb 0xFFFFFFFE#32).length = 1 := rfl
private theorem len_encodeI32Leb_in0 : (encodeI32Leb 0x002000#32).length = 3 := rfl
private theorem len_encodeI32Leb_in4 : (encodeI32Leb 0x002004#32).length = 3 := rfl
private theorem len_encodeI32Leb_out0 : (encodeI32Leb 0x104000#32).length = 4 := rfl
private theorem len_encodeI32Leb_out4 : (encodeI32Leb 0x104004#32).length = 4 := rfl

private theorem maskSimdFrameBody_len_lt2500 : (encodeFuncBodySimdPayload maskSimdFrameFuncBody).length < 2500 := by
  have h5 := encodeU32Leb_len_le5
  have hfl : ∀ xs ys : List InstrSimd,
      (encodeInstrsSimd (xs ++ ys)).length = (encodeInstrsSimd xs).length + (encodeInstrsSimd ys).length := by
    intro xs ys; rw [encodeInstrsSimd_append, List.length_append]
  unfold encodeFuncBodySimdPayload maskSimdFrameFuncBody
  rw [List.length_append, List.length_append, hfl, hfl]
  have hloc : (encodeVec encodeLocalDeclSimd [{ count := 6, ty := .i32 }, { count := 3, ty := .v128 }]).length < 30 := by
    simp only [encodeVec, encodeLocalDeclSimd, List.flatMap_cons, List.flatMap_nil,
               List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
    have a2 := h5 (1 + 1); have a3 := h5 3; have a6 := h5 6; omega
  have hpro : (encodeInstrsSimd
      [ .local_get 0, .i32_const 0#32, .i32_ne, .if_ .empty [.i32_const 0xFFFFFFFF#32, .return_] none
      , .local_get 1, .i32_const 8#32, .i32_lt_u, .if_ .empty [.i32_const 0xFFFFFFFE#32, .return_] none
      , .i32_const 0x002000#32, .i32_load { align := 2, offset := 0 }, .local_set 2
      , .i32_const 0x104000#32, .local_get 2, .i32_store { align := 2, offset := 0 }
      , .i32_const 0x002004#32, .local_get 2, .i32_const 2#32, .i32_shl, .i32_add
      , .i32_load { align := 2, offset := 0 }, .local_set 3
      , .i32_const 0x002004#32, .local_set 0
      , .i32_const 0x104004#32, .local_set 1 ]).length < 300 := by
    simp only [encodeInstrsSimd, encodeInstrSimd, encodeMemArg,
               List.length_append, List.length_cons, List.length_nil, Nat.zero_add,
               len_encodeI32Leb_0, len_encodeI32Leb_2, len_encodeI32Leb_8,
               len_encodeI32Leb_neg1, len_encodeI32Leb_neg2, len_encodeI32Leb_in0,
               len_encodeI32Leb_in4, len_encodeI32Leb_out0, len_encodeI32Leb_out4]
    have a0 := h5 0; have a1 := h5 1; have a2 := h5 2; have a3 := h5 3; omega
  have hsetup : (encodeInstrsSimd maskSimdSetup).length < 100 := by
    simp only [maskSimdSetup, encodeInstrsSimd, encodeInstrSimd,
               List.length_append, List.length_cons, List.length_nil, Nat.zero_add, len_encodeI64Leb_32]
    have a3 := h5 3; have a8 := h5 8; have a18 := h5 18; omega
  have htail : (encodeInstrsSimd maskSimdTailBody).length < 300 := by
    simp only [maskSimdTailBody, encodeInstrsSimd, encodeInstrSimd, encodeMemArg,
               List.length_append, List.length_cons, List.length_nil, Nat.zero_add,
               len_encodeI32Leb_1, len_encodeI32Leb_2]
    have a0 := h5 0; have a1 := h5 1; have a2 := h5 2; have a3 := h5 3
    have a4 := h5 4; have a5 := h5 5; have a6 := h5 6; have a7 := h5 7; omega
  have hvec := maskSimdVec_len_lt600
  have hblocks : (encodeInstrsSimd
      [ .block .empty [.loop .empty maskSimdVecBody]
      , .block .empty [.loop .empty maskSimdTailBody]
      , .local_get 2, .i32_const 4#32, .i32_add ]).length < 1000 := by
    simp only [encodeInstrsSimd, encodeInstrSimd,
               List.length_append, List.length_cons, List.length_nil, Nat.zero_add, len_encodeI32Leb_4]
    have a2 := h5 2; omega
  simp only [List.length_cons, List.length_nil]
  omega

theorem maskSimdFrameMod_encodable : maskSimdFrameMod.Encodable := by
  unfold WasmSimdModule.Encodable maskSimdFrameMod
  refine ⟨by decide, ?_, by decide, by decide, ?_, by decide, ?_, by decide, ?_, ?_, by decide, ?_, ?_⟩
  · intro ft hft; simp at hft; subst hft; decide
  · intro f hf; simp at hf; subst hf; decide
  · intro lim hlim; simp at hlim; subst hlim; decide
  · intro e he; simp at he
    rcases he with rfl | rfl <;>
      refine ⟨by rw [string_utf8_len]; decide, by decide, string_utf8_roundtrip _⟩
  · simp only [encodeVec, encodeExport, encodeName, encodeU32Leb, encodeU32LebGo,
               List.flatMap_cons, List.flatMap_nil, List.length_append, List.length_cons,
               List.length_nil, string_utf8_len]
    decide
  · intro fb hfb; simp at hfb; subst hfb
    refine ⟨by decide, ?_, ?_, by have := maskSimdFrameBody_len_lt2500; omega⟩
    · intro d hd; simp [maskSimdFrameFuncBody] at hd; rcases hd with rfl | rfl <;> decide
    · simp [maskSimdFrameFuncBody, maskSimdSetup, maskSimdVecBody, maskSimdLaneStore, maskSimdTailBody,
            InstrsSimdEncodable, InstrSimd.Encodable]
  · simp only [encodeVec, encodeFuncBodySimd, List.flatMap_cons, List.flatMap_nil,
               List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
    have h1 := encodeU32Leb_len_le5 1
    have h2 := encodeU32Leb_len_le5 (encodeFuncBodySimdPayload maskSimdFrameFuncBody).length
    have h3 := maskSimdFrameBody_len_lt2500
    omega

theorem maskSimdFrameMod_decode_encode :
    decodeSimdModule maskSimdFrameBytes = .ok maskSimdFrameMod :=
  decodeSimdModule_encodeSimdModule maskSimdFrameMod maskSimdFrameMod_encodable

theorem maskSimdFrameMod_valid :
    validateSimdModule maskSimdFrameMod = .ok { mod := maskSimdFrameMod } := by
  let locs : Array ValTypeSimd := #[.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .v128, .v128, .v128]
  let st0 : ValStateSimd :=
    { vals := [], ctrls := [{ kind := .func, endTypes := [.i32], height := 0, unreachable := false }] }
  have hvec :
      validateInstrsSimd maskSimdFrameMod locs
        { vals := [],
          ctrls := [{ kind := .loop, endTypes := [], height := 0, unreachable := false },
                    { kind := .block, endTypes := [], height := 0, unreachable := false },
                    { kind := .func, endTypes := [.i32], height := 0, unreachable := false }] }
        maskSimdVecBody =
      .ok { vals := [],
            ctrls := [{ kind := .loop, endTypes := [], height := 0, unreachable := true },
                      { kind := .block, endTypes := [], height := 0, unreachable := false },
                      { kind := .func, endTypes := [.i32], height := 0, unreachable := false }] } := by
    unfold maskSimdVecBody
    rw [validateInstrsSimd_append, validateInstrsSimd_append, validateInstrsSimd_append,
        validateInstrsSimd_append, validateInstrsSimd_append]
    have hpre :
        validateInstrsSimd maskSimdFrameMod locs
          { vals := [],
            ctrls := [{ kind := .loop, endTypes := [], height := 0, unreachable := false },
                      { kind := .block, endTypes := [], height := 0, unreachable := false },
                      { kind := .func, endTypes := [.i32], height := 0, unreachable := false }] }
          [ .local_get 2, .local_get 4, .i32_sub, .i32_const 4#32, .i32_lt_u, .br_if 1
          , .local_get 0, .local_get 4, .i32_const 2#32, .i32_shl, .i32_add
          , .v128_load { align := 0, offset := 0 }, .local_set 9
          , .local_get 9, .local_get 8, .v128_and, .local_get 9, .i32x4_eq, .local_set 10 ] =
        .ok { vals := [],
              ctrls := [{ kind := .loop, endTypes := [], height := 0, unreachable := false },
                        { kind := .block, endTypes := [], height := 0, unreachable := false },
                        { kind := .func, endTypes := [.i32], height := 0, unreachable := false }] } := by
      repeat (rw [valInstrsSimd_step _ _ _ _ _ _ rfl])
      rfl
    rw [hpre]; dsimp only [bind, Except.bind]
    rw [maskSimd_validate_lane maskSimdFrameMod rfl 0 (by decide) _ rfl]; dsimp only [bind, Except.bind]
    rw [maskSimd_validate_lane maskSimdFrameMod rfl 1 (by decide) _ rfl]; dsimp only [bind, Except.bind]
    rw [maskSimd_validate_lane maskSimdFrameMod rfl 2 (by decide) _ rfl]; dsimp only [bind, Except.bind]
    rw [maskSimd_validate_lane maskSimdFrameMod rfl 3 (by decide) _ rfl]; dsimp only [bind, Except.bind]
    repeat (rw [valInstrsSimd_step _ _ _ _ _ _ rfl])
    rfl
  have hblk1 : validateInstrSimd maskSimdFrameMod locs st0 (.block .empty [.loop .empty maskSimdVecBody]) = .ok st0 := by
    simp only [validateInstrSimd, validateInstrsSimd, ValStateSimd.pushCtrl, BlockTypeSimd.resultTypes,
               List.length_nil, bind, Except.bind, pure, Except.pure, locs, st0]
    rw [hvec]; rfl
  have hblk2 : validateInstrSimd maskSimdFrameMod locs st0 (.block .empty [.loop .empty maskSimdTailBody]) = .ok st0 := by
    simp only [validateInstrSimd, validateInstrsSimd, ValStateSimd.pushCtrl, BlockTypeSimd.resultTypes,
               List.length_nil, bind, Except.bind, pure, Except.pure, locs, st0]
    rw [maskSimd_validate_tail maskSimdFrameMod rfl]; rfl
  have hbody : validateInstrsSimd maskSimdFrameMod locs st0 maskSimdFrameFuncBody.body = .ok (st0.pushVal (some .i32)) := by
    unfold maskSimdFrameFuncBody
    rw [validateInstrsSimd_append, validateInstrsSimd_append]
    have hpro : validateInstrsSimd maskSimdFrameMod locs st0
        [ .local_get 0, .i32_const 0#32, .i32_ne, .if_ .empty [.i32_const 0xFFFFFFFF#32, .return_] none
        , .local_get 1, .i32_const 8#32, .i32_lt_u, .if_ .empty [.i32_const 0xFFFFFFFE#32, .return_] none
        , .i32_const 0x002000#32, .i32_load { align := 2, offset := 0 }, .local_set 2
        , .i32_const 0x104000#32, .local_get 2, .i32_store { align := 2, offset := 0 }
        , .i32_const 0x002004#32, .local_get 2, .i32_const 2#32, .i32_shl, .i32_add
        , .i32_load { align := 2, offset := 0 }, .local_set 3
        , .i32_const 0x002004#32, .local_set 0
        , .i32_const 0x104004#32, .local_set 1 ] = .ok st0 := by
      repeat (rw [valInstrsSimd_step _ _ _ _ _ _ rfl])
      rfl
    rw [hpro]; dsimp only [bind, Except.bind]
    rw [maskSimd_validate_setup maskSimdFrameMod]; dsimp only [bind, Except.bind]
    rw [valInstrsSimd_step _ _ _ _ _ _ hblk1]
    rw [valInstrsSimd_step _ _ _ _ _ _ hblk2]
    repeat (rw [valInstrsSimd_step _ _ _ _ _ _ rfl])
    rfl
  have hfn : validateFuncSimd maskSimdFrameMod 0 maskSimdFrameFuncBody = .ok () := by
    unfold validateFuncSimd
    have hty : maskSimdFrameMod.types[0]? = some { params := [.i32, .i32], results := [.i32] } := rfl
    rw [hty]; dsimp only
    have hloc : expandLocalTypesSimd [.i32, .i32] maskSimdFrameFuncBody.locals = .ok locs := rfl
    rw [hloc]; simp only [bind, Except.bind]; rw [hbody]; rfl
  have hfl : validateFuncListSimd maskSimdFrameMod maskSimdFrameMod.funcs maskSimdFrameMod.codes = .ok () := by
    change validateFuncListSimd maskSimdFrameMod [0] [maskSimdFrameFuncBody] = .ok ()
    simp only [validateFuncListSimd, hfn, bind, Except.bind]
  exact validateSimdModule_ok_of_parts maskSimdFrameMod { minPages := 36, maxPages := 36 }
    rfl rfl rfl (by decide) (by decide) rfl rfl hfl

private theorem arr11_set0 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v' : ValSimd) :
    (#[v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] : Array ValSimd).set! 0 v' =
      #[v', v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] := rfl
private theorem arr11_set1 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v' : ValSimd) :
    (#[v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] : Array ValSimd).set! 1 v' =
      #[v0, v', v2, v3, v4, v5, v6, v7, v8, v9, v10] := rfl
private theorem arr11_set2 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v' : ValSimd) :
    (#[v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] : Array ValSimd).set! 2 v' =
      #[v0, v1, v', v3, v4, v5, v6, v7, v8, v9, v10] := rfl
private theorem arr11_set3 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v' : ValSimd) :
    (#[v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] : Array ValSimd).set! 3 v' =
      #[v0, v1, v2, v', v4, v5, v6, v7, v8, v9, v10] := rfl

private theorem maskSimdFrame_tail_loop_ind
    (mem0 : WasmMem) (req : List UInt32) (avail : UInt32) (hle : req.length ≤ 64)
    (blockFrame funcFrame : LabelFrameSimd)
    (hblk : blockFrame.kind = .block ∧ blockFrame.arity = 0)
    (hfunc : funcFrame =
      { kind := .func, arity := 1, resultArity := 1, vals := [],
        rest := [.local_get 2, .i32_const 4#32, .i32_add] }) :
    ∀ (rem j : Nat), j + rem = req.length → ∀ (mem : WasmMem),
      MemHasU32Array mem 0x002004 req →
      MemHasMaskPrefix mem0 mem 0x104004 req avail j →
      0x104004 + req.length ≤ mem.byteLen →
      ∀ (mPrev rPrev : BitVec 32) (vavail vreq veq : BitVec 128)
      (cost : WasmSimdCostVec) (revObs : List WasmSimdObsEvent) (fuel : Nat),
      30 * rem + 8 ≤ fuel →
      let cnt := featureMaskMatchCount (req.take j) avail
      let locs : Array ValSimd :=
        #[.i32 0x002004#32, .i32 0x104004#32, .i32 (BitVec.ofNat 32 req.length), .i32 avail.toBitVec,
          .i32 (BitVec.ofNat 32 j), .i32 (BitVec.ofNat 32 cnt), .i32 mPrev, .i32 rPrev,
          .v128 vavail, .v128 vreq, .v128 veq]
      let lf : LabelFrameSimd := { kind := .loop maskSimdTailBody, arity := 0, resultArity := 0,
                                   vals := [], rest := maskSimdTailBody }
      let st : ExecStateSimd :=
        { mem := mem, cost := cost,
          frames := [{ locals := locs, resultArity := 1, labels := [lf, blockFrame, funcFrame] }] }
      ∃ memFinal finalObs,
        runSimdObsAux maskSimdFrameMod fuel st revObs =
          .ok [.i32 (BitVec.ofNat 32 (req.length + 4))] memFinal
            { alu := cost.alu + 26 * rem + 6
              mem := cost.mem + 2 * rem
              branch := cost.branch + 2 * rem + 1
              mulDiv := cost.mulDiv
              call := cost.call
              simd := cost.simd } finalObs ∧
        MemHasMaskPrefix mem0 memFinal 0x104004 req avail req.length := by
  intro rem
  induction rem with
  | zero =>
    intro j hsum mem _ hpref _ mPrev rPrev vavail vreq veq cost revObs fuel hfuel
    have hjEq : j = req.length := by omega
    subst hjEq
    have hge : (BitVec.ofNat 32 req.length).toNat ≥ (BitVec.ofNat 32 req.length).toNat := Nat.le_refl _
    have hadd4 : BitVec.ofNat 32 req.length + 4#32 = BitVec.ofNat 32 (req.length + 4) := by
      simpa using bv32_add_ofNat req.length 4 (by omega)
    obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 8 := ⟨fuel - 8, by omega⟩
    dsimp only
    rw [hfunc]
    rw [show f' + 8 = (f' + 7) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, maskSimdTailBody, arr11_get4, updateTopLabelSimd]
    rw [show f' + 7 = (f' + 6) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, arr11_get2, updateTopLabelSimd]
    rw [show f' + 6 = (f' + 5) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd, boolToI32Simd, decide_eq_true hge, ↓reduceIte]
    rw [show f' + 5 = (f' + 4) + 1 by omega, runSimdObsAux_succ]
    simp only [stepSimdObs, bv32_one_bne_zero, ↓reduceIte, execBranchSimd, List.getElem?_cons_succ, List.getElem?_cons_zero,
               hblk.1, hblk.2, Nat.not_lt_zero, List.take_zero, List.drop_succ_cons,
               List.drop_zero, List.nil_append]
    rw [show f' + 4 = (f' + 3) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, arr11_get2, updateTopLabelSimd]
    rw [show f' + 3 = (f' + 2) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
    rw [show f' + 2 = (f' + 1) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd, hadd4]
    rw [runSimdObsAux_succ]
    simp only [stepSimdObs, finishCallFrameSimd, List.length_cons, List.length_nil,
               Nat.not_lt_of_ge (Nat.le_refl 1), ↓reduceIte, List.take_succ_cons, List.take_zero,
               List.reverse_cons, List.reverse_nil, List.nil_append]
    have hcostEq :
        (((((((cost.add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { branch := 1 }).add
          { alu := 1 }).add { alu := 1 }).add { alu := 1 }) =
        { alu := cost.alu + 26 * 0 + 6, mem := cost.mem + 2 * 0, branch := cost.branch + 2 * 0 + 1,
          mulDiv := cost.mulDiv, call := cost.call, simd := cost.simd } := by
      cases cost; simp [WasmSimdCostVec.add]
    rw [hcostEq]
    exact ⟨mem, _, rfl, hpref⟩
  | succ rem' ih =>
    intro j hsum mem hreq hpref houtB mPrev rPrev vavail vreq veq cost revObs fuel hfuel
    have hj : j < req.length := by omega
    have hcntLe : featureMaskMatchCount (req.take j) avail ≤ j := by
      have h := featureMaskMatchCount_le_length (req.take j) avail
      simp [List.length_take] at h; omega
    obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 30 := ⟨fuel - 30, by omega⟩
    dsimp only
    rw [maskSimd_tail_iter_step maskSimdFrameMod mem 0x002004#32 0x104004#32 req avail hreq houtB
        (by show 0x002004 + 4 * req.length < 2 ^ 32; omega)
        (by show 0x104004 + req.length < 2 ^ 32; omega)
        j hj _ hcntLe mPrev rPrev vavail vreq veq cost [blockFrame, funcFrame] f' revObs]
    rw [← featureMaskMatchCount_take_succ req avail j hj]
    have h104 : (0x104004#32 : BitVec 32).toNat = 0x104004 := rfl
    have h002 : (0x002004#32 : BitVec 32).toNat = 0x002004 := rfl
    simp only [h104, h002]
    obtain ⟨hreq', hpref', houtB'⟩ :=
      mem_store_step_preserves mem0 mem 0x002004 0x104004 req avail j hj (Or.inr (by omega)) hreq hpref houtB
    obtain ⟨mf, fo, hrun, hprefF⟩ :=
      ih (j + 1) (by omega) _ hreq' hpref' houtB' _ _ vavail vreq veq
        (cost.add maskSimdTailCostStep) _ f' (by omega)
    refine ⟨mf, fo, ?_, hprefF⟩
    rw [hrun]
    have hcostEq :
        ({ alu := (cost.add maskSimdTailCostStep).alu + 26 * rem' + 6
           mem := (cost.add maskSimdTailCostStep).mem + 2 * rem'
           branch := (cost.add maskSimdTailCostStep).branch + 2 * rem' + 1
           mulDiv := (cost.add maskSimdTailCostStep).mulDiv
           call := (cost.add maskSimdTailCostStep).call
           simd := (cost.add maskSimdTailCostStep).simd } : WasmSimdCostVec) =
        { alu := cost.alu + 26 * (rem' + 1) + 6, mem := cost.mem + 2 * (rem' + 1),
          branch := cost.branch + 2 * (rem' + 1) + 1, mulDiv := cost.mulDiv,
          call := cost.call, simd := cost.simd } := by
      cases cost; simp only [WasmSimdCostVec.add, maskSimdTailCostStep]; congr 1 <;> omega
    rw [hcostEq]

private theorem maskSimdFrame_vec_loop_ind
    (mem0 : WasmMem) (req : List UInt32) (avail : UInt32) (hle : req.length ≤ 64)
    (blockFrame funcFrame : LabelFrameSimd)
    (hblk : blockFrame.kind = .block ∧ blockFrame.arity = 0)
    (hfunc : funcFrame =
      { kind := .func, arity := 1, resultArity := 1, vals := [],
        rest := [.block .empty [.loop .empty maskSimdTailBody], .local_get 2, .i32_const 4#32, .i32_add] }) :
    ∀ (remQuads j : Nat), j + 4 * remQuads = 4 * (req.length / 4) → ∀ (mem : WasmMem),
      MemHasU32Array mem 0x002004 req →
      MemHasMaskPrefix mem0 mem 0x104004 req avail j →
      0x104004 + req.length ≤ mem.byteLen →
      ∀ (mPrev rPrev : BitVec 32) (vreqPrev veqPrev : BitVec 128)
      (cost : WasmSimdCostVec) (revObs : List WasmSimdObsEvent) (fuel : Nat),
      80 * remQuads + 30 * (req.length % 4) + 16 ≤ fuel →
      let vavail := mkI32x4 avail.toBitVec avail.toBitVec avail.toBitVec avail.toBitVec
      let cnt := featureMaskMatchCount (req.take j) avail
      let locs : Array ValSimd :=
        #[.i32 0x002004#32, .i32 0x104004#32, .i32 (BitVec.ofNat 32 req.length), .i32 avail.toBitVec,
          .i32 (BitVec.ofNat 32 j), .i32 (BitVec.ofNat 32 cnt), .i32 mPrev, .i32 rPrev,
          .v128 vavail, .v128 vreqPrev, .v128 veqPrev]
      let lf : LabelFrameSimd := { kind := .loop maskSimdVecBody, arity := 0, resultArity := 0,
                                   vals := [], rest := maskSimdVecBody }
      let st : ExecStateSimd :=
        { mem := mem, cost := cost,
          frames := [{ locals := locs, resultArity := 1, labels := [lf, blockFrame, funcFrame] }] }
      ∃ memFinal finalObs,
        runSimdObsAux maskSimdFrameMod fuel st revObs =
          .ok [.i32 (BitVec.ofNat 32 (req.length + 4))] memFinal
            { alu := cost.alu + 67 * remQuads + 26 * (req.length % 4) + 11
              mem := cost.mem + 5 * remQuads + 2 * (req.length % 4)
              branch := cost.branch + 2 * remQuads + 2 * (req.length % 4) + 4
              mulDiv := cost.mulDiv
              call := cost.call
              simd := cost.simd + 7 * remQuads } finalObs ∧
        MemHasMaskPrefix mem0 memFinal 0x104004 req avail req.length := by
  intro remQuads
  induction remQuads with
  | zero =>
    intro j hrem mem hreq hpref houtB mPrev rPrev vreqPrev veqPrev cost revObs fuel hfuel
    have hjEq : j = 4 * (req.length / 4) := by omega
    have hremEq : j + req.length % 4 = req.length := by omega
    have hsub := bv32_sub_ofNat req.length j (by omega) (by omega)
    have hlt4 : (BitVec.ofNat 32 (req.length - j)).toNat < (4#32 : BitVec 32).toNat := by
      rw [bv32_ofNat_toNat (req.length - j) (by omega)]; simp; omega
    obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 8 := ⟨fuel - 8, by omega⟩
    dsimp only
    have hlfExp :
        ({ kind := .loop maskSimdVecBody, arity := 0, resultArity := 0, vals := [], rest := maskSimdVecBody } : LabelFrameSimd) =
        { kind := .loop maskSimdVecBody, arity := 0, resultArity := 0, vals := [],
          rest := [ .local_get 2, .local_get 4, .i32_sub, .i32_const 4#32, .i32_lt_u, .br_if 1
                  , .local_get 0, .local_get 4, .i32_const 2#32, .i32_shl, .i32_add
                  , .v128_load { align := 0, offset := 0 }, .local_set 9
                  , .local_get 9, .local_get 8, .v128_and, .local_get 9, .i32x4_eq, .local_set 10 ] ++
                  maskSimdLaneStore 0 ++ maskSimdLaneStore 1 ++ maskSimdLaneStore 2 ++ maskSimdLaneStore 3 ++
                  [ .local_get 4, .i32_const 4#32, .i32_add, .local_set 4, .br 0 ] } := rfl
    rw [hlfExp]; simp only [List.cons_append, List.nil_append, List.append_assoc]
    rw [show f' + 8 = (f' + 7) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, arr11_get2, updateTopLabelSimd]
    rw [show f' + 7 = (f' + 6) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, arr11_get4, updateTopLabelSimd]
    rw [show f' + 6 = (f' + 5) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd, hsub]
    rw [show f' + 5 = (f' + 4) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
    rw [show f' + 4 = (f' + 3) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd, boolToI32Simd, decide_eq_true hlt4, ↓reduceIte]
    rw [show f' + 3 = (f' + 2) + 1 by omega, runSimdObsAux_succ]
    simp only [stepSimdObs, bv32_one_bne_zero, ↓reduceIte, execBranchSimd, List.getElem?_cons_succ, List.getElem?_cons_zero,
               hblk.1, hblk.2, Nat.not_lt_zero, List.take_zero, List.drop_succ_cons,
               List.drop_zero, List.nil_append, hfunc]
    rw [show f' + 2 = (f' + 1) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, BlockTypeSimd.arity]
    rw [runSimdObsAux_succ]; simp only [stepSimdObs, BlockTypeSimd.arity]
    let tailBlk : LabelFrameSimd := { kind := .block, arity := 0, resultArity := 0, vals := [], rest := [] }
    let tailFn : LabelFrameSimd :=
      { kind := .func, arity := 1, resultArity := 1, vals := [],
        rest := [.local_get 2, .i32_const 4#32, .i32_add] }
    obtain ⟨mf, fo, hrun, hprefF⟩ :=
      maskSimdFrame_tail_loop_ind mem0 req avail hle tailBlk tailFn ⟨rfl, rfl⟩ rfl
        (req.length % 4) j hremEq mem hreq hpref houtB mPrev rPrev
        (mkI32x4 avail.toBitVec avail.toBitVec avail.toBitVec avail.toBitVec) vreqPrev veqPrev
        _ _ f' (by omega)
    refine ⟨mf, fo, ?_, hprefF⟩
    have hcostEq :
        ({ alu := ((((((((cost.add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add
            { alu := 1 }).add { alu := 1 }).add { branch := 1 }).add { branch := 1 }).add { branch := 1 }).alu + 26 * (req.length % 4) + 6
           mem := ((((((((cost.add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add
            { alu := 1 }).add { alu := 1 }).add { branch := 1 }).add { branch := 1 }).add { branch := 1 }).mem + 2 * (req.length % 4)
           branch := ((((((((cost.add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add
            { alu := 1 }).add { alu := 1 }).add { branch := 1 }).add { branch := 1 }).add { branch := 1 }).branch + 2 * (req.length % 4) + 1
           mulDiv := ((((((((cost.add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add
            { alu := 1 }).add { alu := 1 }).add { branch := 1 }).add { branch := 1 }).add { branch := 1 }).mulDiv
           call := ((((((((cost.add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add
            { alu := 1 }).add { alu := 1 }).add { branch := 1 }).add { branch := 1 }).add { branch := 1 }).call
           simd := ((((((((cost.add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add
            { alu := 1 }).add { alu := 1 }).add { branch := 1 }).add { branch := 1 }).add { branch := 1 }).simd } : WasmSimdCostVec) =
        { alu := cost.alu + 67 * 0 + 26 * (req.length % 4) + 11
          mem := cost.mem + 5 * 0 + 2 * (req.length % 4)
          branch := cost.branch + 2 * 0 + 2 * (req.length % 4) + 4
          mulDiv := cost.mulDiv, call := cost.call, simd := cost.simd + 7 * 0 } := by
      cases cost; simp only [WasmSimdCostVec.add]; congr 1 <;> omega
    rw [← hcostEq]
    simpa [tailBlk, tailFn] using hrun
  | succ rem' ih =>
    intro j hrem mem hreq hpref houtB mPrev rPrev vreqPrev veqPrev cost revObs fuel hfuel
    have hj : j + 3 < req.length := by omega
    obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 80 := ⟨fuel - 80, by omega⟩
    dsimp only
    obtain ⟨vreq', veq', hstep, hreq4, hpref4, houtB4⟩ :=
      maskSimd_vec_iter_step maskSimdFrameMod mem0 mem 0x002004#32 0x104004#32 req avail
        (Or.inr (by show 0x002004 + 4 * req.length ≤ 0x104004; omega))
        (by show 0x002004 + 4 * req.length < 2 ^ 32; omega)
        (by show 0x104004 + req.length < 2 ^ 32; omega)
        hreq hpref houtB hj mPrev rPrev vreqPrev veqPrev cost [blockFrame, funcFrame] f' revObs
    rw [hstep]
    have h104 : (0x104004#32 : BitVec 32).toNat = 0x104004 := rfl
    have h002 : (0x002004#32 : BitVec 32).toNat = 0x002004 := rfl
    simp only [h104, h002] at hreq4 hpref4 houtB4 ⊢
    obtain ⟨mf, fo, hrun, hprefF⟩ :=
      ih (j + 4) (by omega) _ hreq4 hpref4 houtB4 _ rPrev vreq' veq'
        (cost.add maskSimdVecCostStep) _ f' (by omega)
    refine ⟨mf, fo, ?_, hprefF⟩
    rw [hrun]
    have hcostEq :
        ({ alu := (cost.add maskSimdVecCostStep).alu + 67 * rem' + 26 * (req.length % 4) + 11
           mem := (cost.add maskSimdVecCostStep).mem + 5 * rem' + 2 * (req.length % 4)
           branch := (cost.add maskSimdVecCostStep).branch + 2 * rem' + 2 * (req.length % 4) + 4
           mulDiv := (cost.add maskSimdVecCostStep).mulDiv
           call := (cost.add maskSimdVecCostStep).call
           simd := (cost.add maskSimdVecCostStep).simd + 7 * rem' } : WasmSimdCostVec) =
        { alu := cost.alu + 67 * (rem' + 1) + 26 * (req.length % 4) + 11
          mem := cost.mem + 5 * (rem' + 1) + 2 * (req.length % 4)
          branch := cost.branch + 2 * (rem' + 1) + 2 * (req.length % 4) + 4
          mulDiv := cost.mulDiv, call := cost.call, simd := cost.simd + 7 * (rem' + 1) } := by
      cases cost; simp only [WasmSimdCostVec.add, maskSimdVecCostStep]; congr 1 <;> omega
    rw [hcostEq]

/-- Top-level exact private-ABI `handle_frame` execution theorem for `maskSimdFrameMod` (`wasm_simd128`).
    Reuses `maskSimd_vec_iter_step` & `maskSimd_tail_iter_step`, proves exact per-axis SIMD cost
    (including `cost.simd = 1 + 7 * (n / 4)` and strictly reduced `cost.mem = 3 + 5 * (n / 4) + 2 * (n % 4)`!),
    and proves `MemHasMaskPrefix m1 finalMem 0x104004 req avail req.length`! -/
theorem maskSimdFrame_exec_exact
    (m0 m1 : WasmMem) (req : List UInt32) (avail : UInt32) (inLen : Nat)
    (hle : req.length ≤ 64) (hinLen : 8 ≤ inLen) (hinLen32 : inLen < 2 ^ 32)
    (_hm0Sz : m0.bytes.size = 2359296)
    (hm1Sz : m1.bytes.size = 2359296)
    (hLoadN : m0.loadBytesNat 0x002000 4 = .ok req.length)
    (hStoreLen : m0.storeBytesNat 0x104000 4 (BitVec.ofNat 32 req.length).toNat = .ok m1)
    (hLoadAvail1 : m1.loadBytesNat (0x002004 + 4 * req.length) 4 = .ok avail.toNat)
    (hLoadReq1 : ∀ (j : Nat) (hj : j < req.length), m1.loadBytesNat (0x002004 + 4 * j) 4 = .ok (req[j]'hj).toNat) :
    ∃ finalMem,
      execSimdModule maskSimdFrameMod "handle_frame" [.i32 0#32, .i32 (BitVec.ofNat 32 inLen)] m0 2200 =
        .ok [.i32 (BitVec.ofNat 32 (req.length + 4))] finalMem
          { alu := 39 + 67 * (req.length / 4) + 26 * (req.length % 4)
            mem := 3 + 5 * (req.length / 4) + 2 * (req.length % 4)
            branch := 8 + 2 * (req.length / 4) + 2 * (req.length % 4)
            mulDiv := 0
            call := 0
            simd := 1 + 7 * (req.length / 4) } ∧
      MemHasMaskPrefix m1 finalMem 0x104004 req avail req.length := by
  have hNotLt8 : ¬ ((BitVec.ofNat 32 inLen).toNat < (8#32 : BitVec 32).toNat) := by
    rw [bv32_ofNat_toNat inLen hinLen32]; simp; omega
  have hshlN := bv32_shl2_eq req.length (by omega)
  have hAvEa : ((0x002004#32 : BitVec 32) + BitVec.ofNat 32 (4 * req.length)).toNat + 0 = 0x002004 + 4 * req.length := by
    change (BitVec.ofNat 32 0x002004 + BitVec.ofNat 32 (4 * req.length)).toNat + 0 = 0x002004 + 4 * req.length
    rw [bv32_add_ofNat 0x002004 (4 * req.length) (by omega), Nat.add_zero]
    exact bv32_ofNat_toNat (0x002004 + 4 * req.length) (by omega)
  let blkFr : LabelFrameSimd := { kind := .block, arity := 0, resultArity := 0, vals := [], rest := [] }
  let fnFr : LabelFrameSimd :=
    { kind := .func, arity := 1, resultArity := 1, vals := [],
      rest := [.block .empty [.loop .empty maskSimdTailBody], .local_get 2, .i32_const 4#32, .i32_add] }
  have hreqMem : MemHasU32Array m1 0x002004 req :=
    ⟨by unfold WasmMem.byteLen; rw [hm1Sz]; omega, hLoadReq1⟩
  have hpref0 : MemHasMaskPrefix m1 m1 0x104004 req avail 0 :=
    ⟨rfl, rfl, fun _ hj _ => by omega, fun _ _ => rfl⟩
  have houtB0 : 0x104004 + req.length ≤ m1.byteLen := by unfold WasmMem.byteLen; rw [hm1Sz]; omega
  obtain ⟨finalMem, fo, hrun, hprefF⟩ :=
    maskSimdFrame_vec_loop_ind m1 req avail hle blkFr fnFr ⟨rfl, rfl⟩ rfl
      (req.length / 4) 0 (by omega) m1 hreqMem hpref0 houtB0 0#32 0#32 0#128 0#128
      { alu := 28, mem := 3, branch := 4, mulDiv := 0, call := 0, simd := 1 }
      [WasmSimdObsEvent.memLoad (0x002004 + 4 * req.length) 4, WasmSimdObsEvent.memStore 0x104000 4,
       WasmSimdObsEvent.memLoad 0x002000 4, WasmSimdObsEvent.branch false, WasmSimdObsEvent.branch false]
      2162 (by omega)
  have hzeroTake : BitVec.ofNat 32 (featureMaskMatchCount (req.take 0) avail) = 0#32 := rfl
  have hzero32 : BitVec.ofNat 32 0 = 0#32 := rfl
  rw [hzeroTake, hzero32] at hrun
  have hcostFin :
      ({ alu := 28 + 67 * (req.length / 4) + 26 * (req.length % 4) + 11
         mem := 3 + 5 * (req.length / 4) + 2 * (req.length % 4)
         branch := 4 + 2 * (req.length / 4) + 2 * (req.length % 4) + 4
         mulDiv := 0, call := 0, simd := 1 + 7 * (req.length / 4) } : WasmSimdCostVec) =
      { alu := 39 + 67 * (req.length / 4) + 26 * (req.length % 4)
        mem := 3 + 5 * (req.length / 4) + 2 * (req.length % 4)
        branch := 8 + 2 * (req.length / 4) + 2 * (req.length % 4)
        mulDiv := 0, call := 0, simd := 1 + 7 * (req.length / 4) } := by
    congr 1 <;> omega
  rw [hcostFin] at hrun
  refine ⟨finalMem, ?_, hprefF⟩
  unfold execSimdModule execSimdModuleObs
  have hfind : findExportedFuncSimd maskSimdFrameMod "handle_frame" = some 0 := rfl
  have hinit : initExecStateSimd maskSimdFrameMod 0 [.i32 0#32, .i32 (BitVec.ofNat 32 inLen)] m0 =
      some { mem := m0, cost := WasmSimdCostVec.zero,
             frames := [{ locals := #[.i32 0#32, .i32 (BitVec.ofNat 32 inLen), .i32 0#32, .i32 0#32,
                                      .i32 0#32, .i32 0#32, .i32 0#32, .i32 0#32,
                                      .v128 0#128, .v128 0#128, .v128 0#128],
                          resultArity := 1,
                          labels := [{ kind := .func, arity := 1, resultArity := 1, vals := [],
                                       rest := maskSimdFrameFuncBody.body }] }] } := rfl
  rw [hfind]; dsimp only; rw [hinit]
  dsimp only [runSimdObs, maskSimdFrameFuncBody, maskSimdSetup, List.cons_append, List.nil_append]
  -- 27 prologue steps + 9 maskSimdSetup steps + 2 block/loop enter steps = 38 steps (2200 -> 2162)
  rw [show (2200 : Nat) = 2199 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, arr11_get0, updateTopLabelSimd]
  rw [show (2199 : Nat) = 2198 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
  rw [show (2198 : Nat) = 2197 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd, boolToI32Simd]
  rw [show (2197 : Nat) = 2196 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, bv32_zero_bne_zero, Bool.false_eq_true, ↓reduceIte, Option.getD, BlockTypeSimd.arity]
  rw [show (2196 : Nat) = 2195 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, List.take_zero, List.nil_append, Nat.not_lt_zero, ↓reduceIte]
  rw [show (2195 : Nat) = 2194 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, arr11_get1, updateTopLabelSimd]
  rw [show (2194 : Nat) = 2193 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
  rw [show (2193 : Nat) = 2192 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd, boolToI32Simd, decide_eq_false hNotLt8, Bool.false_eq_true, ↓reduceIte]
  rw [show (2192 : Nat) = 2191 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, bv32_zero_bne_zero, Bool.false_eq_true, ↓reduceIte, Option.getD, BlockTypeSimd.arity]
  rw [show (2191 : Nat) = 2190 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, List.take_zero, List.nil_append, Nat.not_lt_zero, ↓reduceIte]
  rw [show (2190 : Nat) = 2189 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
  rw [show (2189 : Nat) = 2188 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, execLoadSimd, show (0x002000#32 : BitVec 32).toNat + 0 = 0x002000 by decide, hLoadN, updateTopLabelSimd]
  rw [show (2188 : Nat) = 2187 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, arr11_size, show (2 : Nat) < 11 by decide, ↓reduceIte, arr11_set2]
  rw [show (2187 : Nat) = 2186 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
  rw [show (2186 : Nat) = 2185 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, arr11_get2, updateTopLabelSimd]
  rw [show (2185 : Nat) = 2184 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, execStore32Simd, show (0x104000#32 : BitVec 32).toNat + 0 = 0x104000 by decide, hStoreLen, updateTopLabelSimd]
  rw [show (2184 : Nat) = 2183 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
  rw [show (2183 : Nat) = 2182 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, arr11_get2, updateTopLabelSimd]
  rw [show (2182 : Nat) = 2181 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
  rw [show (2181 : Nat) = 2180 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd, hshlN]
  rw [show (2180 : Nat) = 2179 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
  rw [show (2179 : Nat) = 2178 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, execLoadSimd, hAvEa, hLoadAvail1, u32_ofNat_toNat, updateTopLabelSimd]
  rw [show (2178 : Nat) = 2177 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, arr11_size, show (3 : Nat) < 11 by decide, ↓reduceIte, arr11_set3]
  rw [show (2177 : Nat) = 2176 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
  rw [show (2176 : Nat) = 2175 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, arr11_size, show (0 : Nat) < 11 by decide, ↓reduceIte, arr11_set0]
  rw [show (2175 : Nat) = 2174 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
  rw [show (2174 : Nat) = 2173 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, arr11_size, show (1 : Nat) < 11 by decide, ↓reduceIte, arr11_set1]
  -- 9 maskSimdSetup steps + 2 block/loop enter steps
  rw [show (2173 : Nat) = 2172 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, arr11_get3, updateTopLabelSimd]
  rw [show (2172 : Nat) = 2171 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
  rw [show (2171 : Nat) = 2170 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
  rw [show (2170 : Nat) = 2169 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
  rw [show (2169 : Nat) = 2168 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, arr11_get3, updateTopLabelSimd]
  rw [show (2168 : Nat) = 2167 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
  rw [show (2167 : Nat) = 2166 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
  rw [show (2166 : Nat) = 2165 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd, splat_broadcast_u32]
  rw [show (2165 : Nat) = 2164 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, arr11_size, show (8 : Nat) < 11 by decide, ↓reduceIte, arr11_set8]
  rw [show (2164 : Nat) = 2163 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, BlockTypeSimd.arity]
  rw [show (2163 : Nat) = 2162 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, BlockTypeSimd.arity]
  have hpreCost :
      (((((((((((((((((((((((((((((((((((WasmSimdCostVec.zero.add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { branch := 1 }).add
        { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { branch := 1 }).add { alu := 1 }).add { mem := 1 }).add
        { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { mem := 1 }).add { alu := 1 }).add { alu := 1 }).add
        { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { mem := 1 }).add { alu := 1 }).add { alu := 1 }).add
        { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add
        { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { simd := 1 }).add { alu := 1 }).add
        { branch := 1 }).add { branch := 1 } =
      ({ alu := 28, mem := 3, branch := 4, mulDiv := 0, call := 0, simd := 1 } : WasmSimdCostVec) := rfl
  simp only [hpreCost, List.reverse_nil, List.nil_append, List.reverse_cons, List.cons_append]
  have hrun' :
      runSimdObsAux maskSimdFrameMod 2162
        { mem := m1,
          cost := { alu := 28, mem := 3, branch := 4, mulDiv := 0, call := 0, simd := 1 },
          frames := [{ locals := #[.i32 0x002004#32, .i32 0x104004#32, .i32 (BitVec.ofNat 32 req.length),
                                   .i32 avail.toBitVec, .i32 0#32, .i32 0#32, .i32 0#32, .i32 0#32,
                                   .v128 (mkI32x4 avail.toBitVec avail.toBitVec avail.toBitVec avail.toBitVec),
                                   .v128 0#128, .v128 0#128],
                       resultArity := 1,
                       labels := [{ kind := .loop maskSimdVecBody, arity := 0, resultArity := 0,
                                    vals := [], rest := maskSimdVecBody },
                                  blkFr, fnFr] }] }
        [WasmSimdObsEvent.memLoad (0x002004 + 4 * req.length) 4, WasmSimdObsEvent.memStore 0x104000 4,
         WasmSimdObsEvent.memLoad 0x002000 4, WasmSimdObsEvent.branch false, WasmSimdObsEvent.branch false] =
      .ok [.i32 (BitVec.ofNat 32 (req.length + 4))] finalMem
        { alu := 39 + 67 * (req.length / 4) + 26 * (req.length % 4)
          mem := 3 + 5 * (req.length / 4) + 2 * (req.length % 4)
          branch := 8 + 2 * (req.length / 4) + 2 * (req.length % 4)
          mulDiv := 0, call := 0, simd := 1 + 7 * (req.length / 4) } fo := by
    simpa [blkFr, fnFr] using hrun
  change eraseSimdObs (runSimdObsAux maskSimdFrameMod 2162 _ _) = _
  rw [hrun']
  rfl

end WrelaTargets.Wasm.SimdWorkloads.FeatureMaskBatch
