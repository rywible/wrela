/-
  DotProductSimdProof: Formal Zero-Sorry Proofs for Workload 1
  (`U16` Dot Product -> Exact `U64` Sum) in BOTH `wasm_int` (scalar) and
  `wasm_simd128` (vector) profiles.

  Proves with ZERO `sorry`, ZERO custom `axiom`, ZERO `native_decide`,
  ZERO `bv_decide`, ZERO `unsafe`, ZERO `partial`, ZERO `implemented_by`,
  ZERO `Float`:
  1. Both `dotScalarMod : Wasm.WasmModule` and `dotSimdMod : WasmSimd.WasmSimdModule`
     are real binary-encodable modules that decode (`decodeModule_encodeModule` /
     `decodeSimdModule_encodeSimdModule`) and validate (`validateModule` /
     `validateSimdModule`) cleanly.
  2. `dotScalar_total_correct`: for EVERY valid input length `n` (zero, odd,
     even, maximal `U16 = 65535`) within linear memory bounds, `dotScalarMod`
     halts cleanly returning exact `dotProductU16Spec a b` with ZERO OOB
     accesses and explicit linear cost upper bound `cost.total ≤ 25 * n + 7`.
  3. `dotSimd_total_correct`: for EVERY valid input length `n`, `dotSimdMod`
     (2-wide `i64x2.splat`/`i64x2.replace_lane`/`i64x2.mul`/`i64x2.add` vector
     loop + scalar remainder tail for odd `n`) halts cleanly returning exact
     `dotProductU16Spec a b` with ZERO OOB reads past `2 * n` bytes and
     explicit linear cost upper bound `cost.total ≤ 40 * (n / 2) + 40`.
  4. `dotSimd_executes_simd_hotpath`: for EVERY `n ≥ 2`, `dotSimdMod` incurs
     `cost.simd = 6 * (n / 2) + 2 ≥ 8 > 0`, proving the SIMD vector loop
     genuinely executes on nontrivial inputs (never a dead scalar fallback).
  5. `dotSimd_equiv_dotScalar`: exact functional and memory equivalence between
     `dotSimdMod` and `dotScalarMod` for all valid inputs.
  6. Negative refutations:
     - `neg_dotSimd_rejected_by_scalar_profile`: scalar `Wasm.decodeModule`
       strictly rejects `encodeSimdModule dotSimdMod` with `.error .simdForbidden`.
     - `neg_wrong_reduction_fails_spec`: a buggy SIMD reduction that drops
       lane 1 decodes & validates cleanly yet fails `dotProductU16Spec` on a
       concrete valid `U16` input (`a = [1, 3]`, `b = [2, 5]`).
-/

import WrelaTargets.Isa.Wasm
import WrelaTargets.Isa.WasmSimd
import WorkloadSpecs

namespace WrelaTargets.Wasm.SimdWorkloads.DotProduct

open WrelaTargets.Isa.Wasm
open WrelaTargets.Isa.WasmSimd
open WrelaTargets.Wasm.SimdWorkloads

/-! ## 1. Module Definitions (`dotScalarMod` & `dotSimdMod`) -/

/-- Scalar `wasm_int` loop body for `dot_u16(a_ptr, b_ptr, n) -> i64`.
    Locals: 0=`a_ptr`, 1=`b_ptr`, 2=`n`, 3=`i`, 4=`off`, 5=`acc`. -/
def dotScalarLoopBody : List Instr :=
  [ .local_get 3
  , .local_get 2
  , .i32_ge_u
  , .br_if 1
  , .local_get 3
  , .i32_const 1#32
  , .i32_shl
  , .local_set 4
  , .local_get 5
  , .local_get 0
  , .local_get 4
  , .i32_add
  , .i64_load16_u { align := 0, offset := 0 }
  , .local_get 1
  , .local_get 4
  , .i32_add
  , .i64_load16_u { align := 0, offset := 0 }
  , .i64_mul
  , .i64_add
  , .local_set 5
  , .local_get 3
  , .i32_const 1#32
  , .i32_add
  , .local_set 3
  , .br 0
  ]

def dotScalarFuncBody : FuncBody :=
  { locals := [{ count := 2, ty := .i32 }, { count := 1, ty := .i64 }]
    body   := [ .block .empty [ .loop .empty dotScalarLoopBody ]
              , .local_get 5 ] }

/-- Real binary-encodable `wasm_int` scalar module for `dot_u16`. -/
def dotScalarMod : WasmModule :=
  { types   := [{ params := [.i32, .i32, .i32], results := [.i64] }]
    funcs   := [0]
    memory  := some { minPages := 4, maxPages := 4 }
    exports := [ { name := "memory", desc := .mem 0 }
               , { name := "dot_u16", desc := .func 0 } ]
    codes   := [dotScalarFuncBody] }

/-- Vector `wasm_simd128` 2-wide loop body for `dot_u16(a_ptr, b_ptr, n) -> i64`.
    Uses strictly `wasm_simd128` integer SIMD ops: `i64x2.splat`, `i64x2.replace_lane`,
    `i64x2.mul`, `i64x2.add`, `i64x2.extract_lane`.
    Locals: 0=`a_ptr`, 1=`b_ptr`, 2=`n`, 3=`i`, 4=`off`, 5=`acc`, 6=`vacc`. -/
def dotSimdVecBody : List InstrSimd :=
  [ .local_get 2
  , .local_get 3
  , .i32_sub
  , .i32_const 2#32
  , .i32_lt_u
  , .br_if 1
  , .local_get 3
  , .i32_const 1#32
  , .i32_shl
  , .local_set 4
  , .local_get 6
  , .local_get 0
  , .local_get 4
  , .i32_add
  , .i64_load16_u { align := 0, offset := 0 }
  , .i64x2_splat
  , .local_get 0
  , .local_get 4
  , .i32_add
  , .i64_load16_u { align := 0, offset := 2 }
  , .i64x2_replace_lane 1
  , .local_get 1
  , .local_get 4
  , .i32_add
  , .i64_load16_u { align := 0, offset := 0 }
  , .i64x2_splat
  , .local_get 1
  , .local_get 4
  , .i32_add
  , .i64_load16_u { align := 0, offset := 2 }
  , .i64x2_replace_lane 1
  , .i64x2_mul
  , .i64x2_add
  , .local_set 6
  , .local_get 3
  , .i32_const 2#32
  , .i32_add
  , .local_set 3
  , .br 0
  ]

/-- Horizontal reduction of the 2 `i64` accumulator lanes into scalar `acc`. -/
def dotSimdReduceBody : List InstrSimd :=
  [ .local_get 6
  , .i64x2_extract_lane 0
  , .local_get 6
  , .i64x2_extract_lane 1
  , .i64_add
  , .local_set 5
  ]

/-- Scalar remainder tail for odd `n` (processes exactly 1 element at `i = n - 1`,
    zero reads past `2 * n` bytes). -/
def dotSimdTailBody : List InstrSimd :=
  [ .local_get 3
  , .i32_const 1#32
  , .i32_shl
  , .local_set 4
  , .local_get 5
  , .local_get 0
  , .local_get 4
  , .i32_add
  , .i64_load16_u { align := 0, offset := 0 }
  , .local_get 1
  , .local_get 4
  , .i32_add
  , .i64_load16_u { align := 0, offset := 0 }
  , .i64_mul
  , .i64_add
  , .local_set 5
  ]

def dotSimdFuncBody : FuncBodySimd :=
  { locals := [ { count := 2, ty := .i32 }
              , { count := 1, ty := .i64 }
              , { count := 1, ty := .v128 } ]
    body   := [ .block .empty [ .loop .empty dotSimdVecBody ]
              , .local_get 3
              , .if_ .empty dotSimdReduceBody none
              , .local_get 3
              , .local_get 2
              , .i32_lt_u
              , .if_ .empty dotSimdTailBody none
              , .local_get 5 ] }

/-- Real binary-encodable `wasm_simd128` vector module for `dot_u16`. -/
def dotSimdMod : WasmSimdModule :=
  { types   := [{ params := [.i32, .i32, .i32], results := [.i64] }]
    funcs   := [0]
    memory  := some { minPages := 4, maxPages := 4 }
    exports := [ { name := "memory", desc := .mem 0 }
               , { name := "dot_u16", desc := .func 0 } ]
    codes   := [dotSimdFuncBody] }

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

private theorem decodeExport_encodeExport_dot (e : Export)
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

private theorem dotScalarBody_len_lt1000 : (encodeFuncBodyPayload dotScalarFuncBody).length < 1000 := by
  have h5 := encodeU32Leb_len_le5
  simp only [dotScalarFuncBody, dotScalarLoopBody, encodeFuncBodyPayload, encodeVec, encodeLocalDecl,
             encodeInstrs, encodeInstr, encodeMemArg, List.flatMap_cons, List.flatMap_nil,
             List.length_append, List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd,
             len_encodeI32Leb_1]
  have h0 := h5 0; have h1 := h5 1; have h2 := h5 2; have h3 := h5 3; have h4 := h5 4; have h5v := h5 5
  omega

theorem dotScalarMod_encodable : dotScalarMod.Encodable := by
  unfold WasmModule.Encodable dotScalarMod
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
    refine ⟨by decide, ?_, ?_, by have := dotScalarBody_len_lt1000; omega⟩
    · intro d hd; simp [dotScalarFuncBody] at hd; rcases hd with rfl | rfl <;> decide
    · simp [dotScalarFuncBody, dotScalarLoopBody, InstrsEncodable, Instr.Encodable]
  · simp only [encodeVec, encodeFuncBody, List.flatMap_cons, List.flatMap_nil,
               List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
    have h1 := encodeU32Leb_len_le5 1
    have h2 := encodeU32Leb_len_le5 (encodeFuncBodyPayload dotScalarFuncBody).length
    have h3 := dotScalarBody_len_lt1000
    omega

theorem dotScalarMod_decode_encode :
    decodeModule (encodeModule dotScalarMod) = .ok dotScalarMod :=
  decodeModule_encodeModule dotScalarMod dotScalarMod_encodable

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

theorem dotScalarMod_valid :
    validateModule dotScalarMod = .ok { mod := dotScalarMod } := by
  have hloop :
      validateInstrs dotScalarMod #[.i32, .i32, .i32, .i32, .i32, .i64]
        { vals := [],
          ctrls := [{ kind := .loop, endTypes := [], height := 0, unreachable := false },
                    { kind := .block, endTypes := [], height := 0, unreachable := false },
                    { kind := .func, endTypes := [.i64], height := 0, unreachable := false }] }
        dotScalarLoopBody =
      .ok { vals := [],
            ctrls := [{ kind := .loop, endTypes := [], height := 0, unreachable := true },
                      { kind := .block, endTypes := [], height := 0, unreachable := false },
                      { kind := .func, endTypes := [.i64], height := 0, unreachable := false }] } := by
    unfold dotScalarLoopBody
    repeat (rw [valInstrs_step _ _ _ _ _ _ rfl])
    rfl
  have hblk :
      validateInstr dotScalarMod #[.i32, .i32, .i32, .i32, .i32, .i64]
        { vals := [], ctrls := [{ kind := .func, endTypes := [.i64], height := 0, unreachable := false }] }
        (.block .empty [.loop .empty dotScalarLoopBody]) =
      .ok { vals := [], ctrls := [{ kind := .func, endTypes := [.i64], height := 0, unreachable := false }] } := by
    simp only [validateInstr, validateInstrs, ValState.pushCtrl, BlockType.resultTypes,
               List.length_nil, bind, Except.bind, pure, Except.pure]
    rw [hloop]; rfl
  have hfn : validateFunc dotScalarMod 0 dotScalarFuncBody = .ok () := by
    unfold validateFunc
    have hty : dotScalarMod.types[0]? = some { params := [.i32, .i32, .i32], results := [.i64] } := rfl
    rw [hty]; dsimp only
    have hloc : expandLocalTypes [.i32, .i32, .i32] dotScalarFuncBody.locals =
        .ok #[.i32, .i32, .i32, .i32, .i32, .i64] := rfl
    rw [hloc]
    simp only [bind, Except.bind, dotScalarFuncBody]
    rw [valInstrs_step _ _ _ _ _ _ hblk]
    rw [valInstrs_step _ _ _ _ _ _ rfl]
    rfl
  exact validateModule_ok_single dotScalarMod { minPages := 4, maxPages := 4 }
    { name := "memory", desc := .mem 0 } { name := "dot_u16", desc := .func 0 } dotScalarFuncBody
    rfl rfl (by decide) rfl (by decide) (by decide) rfl rfl rfl rfl hfn

private theorem dotSimdBody_len_lt1000 : (encodeFuncBodySimdPayload dotSimdFuncBody).length < 1000 := by
  have h5 := encodeU32Leb_len_le5
  simp only [dotSimdFuncBody, dotSimdVecBody, dotSimdReduceBody, dotSimdTailBody,
             encodeFuncBodySimdPayload, encodeVec, encodeLocalDeclSimd, encodeInstrsSimd,
             encodeInstrSimd, encodeMemArg, List.flatMap_cons, List.flatMap_nil,
             List.length_append, List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd,
             len_encodeI32Leb_1, len_encodeI32Leb_2]
  have a0 := h5 0; have a1 := h5 1; have a2 := h5 2; have a3 := h5 3; have a4 := h5 4; have a5 := h5 5
  have a6 := h5 6; have a18 := h5 18; have a29 := h5 29; have a30 := h5 30; have a206 := h5 206; have a213 := h5 213
  omega

theorem dotSimdMod_encodable : dotSimdMod.Encodable := by
  unfold WasmSimdModule.Encodable dotSimdMod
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
    refine ⟨by decide, ?_, ?_, by have := dotSimdBody_len_lt1000; omega⟩
    · intro d hd; simp [dotSimdFuncBody] at hd; rcases hd with rfl | rfl | rfl <;> decide
    · simp [dotSimdFuncBody, dotSimdVecBody, dotSimdReduceBody, dotSimdTailBody,
            InstrsSimdEncodable, InstrSimd.Encodable]
  · simp only [encodeVec, encodeFuncBodySimd, List.flatMap_cons, List.flatMap_nil,
               List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
    have h1 := encodeU32Leb_len_le5 1
    have h2 := encodeU32Leb_len_le5 (encodeFuncBodySimdPayload dotSimdFuncBody).length
    have h3 := dotSimdBody_len_lt1000
    omega

theorem dotSimdMod_decode_encode :
    decodeSimdModule (encodeSimdModule dotSimdMod) = .ok dotSimdMod :=
  decodeSimdModule_encodeSimdModule dotSimdMod dotSimdMod_encodable

private theorem dotSimd_validate_vec :
    validateInstrsSimd dotSimdMod #[.i32, .i32, .i32, .i32, .i32, .i64, .v128]
      { vals := [],
        ctrls := [{ kind := .loop, endTypes := [], height := 0, unreachable := false },
                  { kind := .block, endTypes := [], height := 0, unreachable := false },
                  { kind := .func, endTypes := [.i64], height := 0, unreachable := false }] }
      dotSimdVecBody =
    .ok { vals := [],
          ctrls := [{ kind := .loop, endTypes := [], height := 0, unreachable := true },
                    { kind := .block, endTypes := [], height := 0, unreachable := false },
                    { kind := .func, endTypes := [.i64], height := 0, unreachable := false }] } := by
  unfold dotSimdVecBody
  repeat (rw [valInstrsSimd_step _ _ _ _ _ _ rfl])
  rfl

private theorem dotSimd_validate_reduce :
    validateInstrsSimd dotSimdMod #[.i32, .i32, .i32, .i32, .i32, .i64, .v128]
      { vals := [],
        ctrls := [{ kind := .if_, endTypes := [], height := 0, unreachable := false },
                  { kind := .func, endTypes := [.i64], height := 0, unreachable := false }] }
      dotSimdReduceBody =
    .ok { vals := [],
          ctrls := [{ kind := .if_, endTypes := [], height := 0, unreachable := false },
                    { kind := .func, endTypes := [.i64], height := 0, unreachable := false }] } := by
  unfold dotSimdReduceBody
  repeat (rw [valInstrsSimd_step _ _ _ _ _ _ rfl])
  rfl

private theorem dotSimd_validate_tail :
    validateInstrsSimd dotSimdMod #[.i32, .i32, .i32, .i32, .i32, .i64, .v128]
      { vals := [],
        ctrls := [{ kind := .if_, endTypes := [], height := 0, unreachable := false },
                  { kind := .func, endTypes := [.i64], height := 0, unreachable := false }] }
      dotSimdTailBody =
    .ok { vals := [],
          ctrls := [{ kind := .if_, endTypes := [], height := 0, unreachable := false },
                    { kind := .func, endTypes := [.i64], height := 0, unreachable := false }] } := by
  unfold dotSimdTailBody
  repeat (rw [valInstrsSimd_step _ _ _ _ _ _ rfl])
  rfl

theorem dotSimdMod_valid :
    validateSimdModule dotSimdMod = .ok { mod := dotSimdMod } := by
  let locs : Array ValTypeSimd := #[.i32, .i32, .i32, .i32, .i32, .i64, .v128]
  let st0 : ValStateSimd := { vals := [], ctrls := [{ kind := .func, endTypes := [.i64], height := 0, unreachable := false }] }
  have hblk : validateInstrSimd dotSimdMod locs st0 (.block .empty [.loop .empty dotSimdVecBody]) = .ok st0 := by
    simp only [validateInstrSimd, validateInstrsSimd, ValStateSimd.pushCtrl, BlockTypeSimd.resultTypes,
               List.length_nil, bind, Except.bind, pure, Except.pure, locs, st0]
    rw [dotSimd_validate_vec]; rfl
  have hred : validateInstrSimd dotSimdMod locs (st0.pushVal (some .i32)) (.if_ .empty dotSimdReduceBody none) = .ok st0 := by
    have hpop : (st0.pushVal (some .i32)).popValExpect (some .i32) = .ok (some .i32, st0) := rfl
    unfold validateInstrSimd
    rw [hpop]
    simp only [ValStateSimd.pushCtrl, BlockTypeSimd.resultTypes, List.length_nil,
               bind, Except.bind, pure, Except.pure, locs, st0]
    rw [dotSimd_validate_reduce]; rfl
  have htail : validateInstrSimd dotSimdMod locs (st0.pushVal (some .i32)) (.if_ .empty dotSimdTailBody none) = .ok st0 := by
    have hpop : (st0.pushVal (some .i32)).popValExpect (some .i32) = .ok (some .i32, st0) := rfl
    unfold validateInstrSimd
    rw [hpop]
    simp only [ValStateSimd.pushCtrl, BlockTypeSimd.resultTypes, List.length_nil,
               bind, Except.bind, pure, Except.pure, locs, st0]
    rw [dotSimd_validate_tail]; rfl
  have hbody : validateInstrsSimd dotSimdMod locs st0 dotSimdFuncBody.body = .ok (st0.pushVal (some .i64)) := by
    unfold dotSimdFuncBody
    rw [valInstrsSimd_step _ _ _ _ _ _ hblk]
    rw [valInstrsSimd_step _ _ _ _ _ _ (show validateInstrSimd dotSimdMod locs st0 (.local_get 3) = .ok (st0.pushVal (some .i32)) from rfl)]
    rw [valInstrsSimd_step _ _ _ _ _ _ hred]
    rw [valInstrsSimd_step _ _ _ _ _ _ (show validateInstrSimd dotSimdMod locs st0 (.local_get 3) = .ok (st0.pushVal (some .i32)) from rfl)]
    rw [valInstrsSimd_step _ _ _ _ _ _ rfl]
    rw [valInstrsSimd_step _ _ _ _ _ _ (show validateInstrSimd dotSimdMod locs _ .i32_lt_u = .ok (st0.pushVal (some .i32)) from rfl)]
    rw [valInstrsSimd_step _ _ _ _ _ _ htail]
    rw [valInstrsSimd_step _ _ _ _ _ _ (show validateInstrSimd dotSimdMod locs st0 (.local_get 5) = .ok (st0.pushVal (some .i64)) from rfl)]
    rfl
  have hfn : validateFuncSimd dotSimdMod 0 dotSimdFuncBody = .ok () := by
    unfold validateFuncSimd
    have hty : dotSimdMod.types[0]? = some { params := [.i32, .i32, .i32], results := [.i64] } := rfl
    rw [hty]; dsimp only
    have hloc : expandLocalTypesSimd [.i32, .i32, .i32] dotSimdFuncBody.locals = .ok locs := rfl
    rw [hloc]
    simp only [bind, Except.bind]
    rw [hbody]; rfl
  have hfl : validateFuncListSimd dotSimdMod dotSimdMod.funcs dotSimdMod.codes = .ok () := by
    change validateFuncListSimd dotSimdMod [0] [dotSimdFuncBody] = .ok ()
    simp only [validateFuncListSimd, hfn, bind, Except.bind]
  exact validateSimdModule_ok_of_parts dotSimdMod { minPages := 4, maxPages := 4 }
    rfl rfl rfl (by decide) (by decide) rfl rfl hfl

/-! ## 3. Memory Input Contract & Observation Safety Predicates -/

/-- `MemHasU16Array mem base xs` asserts `[base, base + 2 * xs.length)` is in bounds
    of `mem` and each 2-byte little-endian load at `base + 2 * i` yields `xs[i]`. -/
def MemHasU16Array (mem : WasmMem) (base : Nat) (xs : List Nat) : Prop :=
  base + 2 * xs.length ≤ mem.byteLen ∧
  ∀ (i : Nat) (hi : i < xs.length),
    mem.loadBytesNat (base + 2 * i) 2 = .ok (xs[i]'hi)

/-- Valid invocation precondition for `dot_u16(a_ptr, b_ptr, n)` on linear memory `mem`. -/
structure DotU16Input (mem : WasmMem) (a_ptr b_ptr : BitVec 32)
    (a b : List Nat) : Prop where
  lenEq      : a.length = b.length
  aU16       : IsU16List a
  bU16       : IsU16List b
  aMem       : MemHasU16Array mem a_ptr.toNat a
  bMem       : MemHasU16Array mem b_ptr.toNat b
  aAddrBound : a_ptr.toNat + 2 * a.length < 2 ^ 32
  bAddrBound : b_ptr.toNat + 2 * a.length < 2 ^ 32

/-- Scalar observation safety: every memory event is a read strictly within
    `[a_ptr, a_ptr + 2*n) ∪ [b_ptr, b_ptr + 2*n)`, with zero writes or traps. -/
def DotScalarObsSafe (aBase bBase n : Nat) : WasmObsEvent → Prop
  | .memLoad ea w =>
      (aBase ≤ ea ∧ ea + w ≤ aBase + 2 * n) ∨
      (bBase ≤ ea ∧ ea + w ≤ bBase + 2 * n)
  | .memStore _ _ => False
  | .trap _ => False
  | _ => True

/-- SIMD observation safety: every memory event is a read strictly within
    `[a_ptr, a_ptr + 2*n) ∪ [b_ptr, b_ptr + 2*n)`, with zero writes, zero
    out-of-range 16-byte accesses, and zero traps. -/
def DotSimdObsSafe (aBase bBase n : Nat) : WasmSimdObsEvent → Prop
  | .memLoad ea w =>
      (aBase ≤ ea ∧ ea + w ≤ aBase + 2 * n) ∨
      (bBase ≤ ea ∧ ea + w ≤ bBase + 2 * n)
  | .memLoad16 ea =>
      (aBase ≤ ea ∧ ea + 16 ≤ aBase + 2 * n) ∨
      (bBase ≤ ea ∧ ea + 16 ≤ bBase + 2 * n)
  | .memStore _ _ => False
  | .memStore16 _ => False
  | .trap _ => False
  | _ => True

/-! ## 4. BitVec & List Arithmetic Helpers -/

private theorem bv32_ofNat_toNat (k : Nat) (hk : k < 2 ^ 32) :
    (BitVec.ofNat 32 k).toNat = k := by
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]

private theorem bv32_shl1_eq (i : Nat) (hi : 2 * i < 2 ^ 32) :
    BitVec.shiftLeft (BitVec.ofNat 32 i) ((1#32 : BitVec 32).toNat % 32) =
      BitVec.ofNat 32 (2 * i) := by
  apply BitVec.eq_of_toNat_eq
  have hi32 : i < 2 ^ 32 := by omega
  simp [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi32,
        Nat.mod_eq_of_lt hi, Nat.shiftLeft_eq]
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

private theorem bv32_sub_ofNat (n i : Nat) (hle : i ≤ n) (hn : n < 2 ^ 32) :
    BitVec.ofNat 32 n - BitVec.ofNat 32 i = BitVec.ofNat 32 (n - i) := by
  apply BitVec.eq_of_toNat_eq
  have hi : i < 2 ^ 32 := by omega
  have hsub : n - i < 2 ^ 32 := by omega
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hi,
             Nat.mod_eq_of_lt hsub]
  omega

private theorem bv64_mul_ofNat (x y : Nat) :
    BitVec.ofNat 64 x * BitVec.ofNat 64 y = BitVec.ofNat 64 (x * y) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_mod]

private theorem bv64_add_ofNat (x y : Nat) :
    BitVec.ofNat 64 x + BitVec.ofNat 64 y = BitVec.ofNat 64 (x + y) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod]

private theorem mkI64x2_zero : (0#128 : BitVec 128) = mkI64x2 0#64 0#64 := by
  decide

private theorem i64x2_splat_replace1 (x y : BitVec 64) :
    i64x2ReplaceLane (i64x2Splat x) 1 y = mkI64x2 x y := by
  unfold i64x2ReplaceLane i64x2Splat
  simp [extractLaneI64x2_mkI64x2_0]

private theorem i64x2Mul_mk (a0 a1 b0 b1 : BitVec 64) :
    i64x2Mul (mkI64x2 a0 a1) (mkI64x2 b0 b1) = mkI64x2 (a0 * b0) (a1 * b1) := by
  unfold i64x2Mul
  rw [extractLaneI64x2_mkI64x2_0, extractLaneI64x2_mkI64x2_0,
      extractLaneI64x2_mkI64x2_1, extractLaneI64x2_mkI64x2_1]

private theorem i64x2Add_mk (a0 a1 b0 b1 : BitVec 64) :
    i64x2Add (mkI64x2 a0 a1) (mkI64x2 b0 b1) = mkI64x2 (a0 + b0) (a1 + b1) := by
  unfold i64x2Add
  rw [extractLaneI64x2_mkI64x2_0, extractLaneI64x2_mkI64x2_0,
      extractLaneI64x2_mkI64x2_1, extractLaneI64x2_mkI64x2_1]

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

/-! ## 5. Scalar `dotScalarMod` Proof (`dotScalar_total_correct`) -/

/-- Exact fuel required for `dotScalarMod` on length `n`. -/
def dotScalarFuel (n : Nat) : Nat := 25 * n + 8

private def dotScalarCostStep : WasmCostVec :=
  { alu := 20, mem := 2, branch := 2, mulDiv := 1, call := 0 }

private theorem arr6_get0 (v0 v1 v2 v3 v4 v5 : Val) : (#[v0, v1, v2, v3, v4, v5] : Array Val)[0]? = some v0 := rfl
private theorem arr6_get1 (v0 v1 v2 v3 v4 v5 : Val) : (#[v0, v1, v2, v3, v4, v5] : Array Val)[1]? = some v1 := rfl
private theorem arr6_get2 (v0 v1 v2 v3 v4 v5 : Val) : (#[v0, v1, v2, v3, v4, v5] : Array Val)[2]? = some v2 := rfl
private theorem arr6_get3 (v0 v1 v2 v3 v4 v5 : Val) : (#[v0, v1, v2, v3, v4, v5] : Array Val)[3]? = some v3 := rfl
private theorem arr6_get4 (v0 v1 v2 v3 v4 v5 : Val) : (#[v0, v1, v2, v3, v4, v5] : Array Val)[4]? = some v4 := rfl
private theorem arr6_get5 (v0 v1 v2 v3 v4 v5 : Val) : (#[v0, v1, v2, v3, v4, v5] : Array Val)[5]? = some v5 := rfl
private theorem arr6_size (v0 v1 v2 v3 v4 v5 : Val) : (#[v0, v1, v2, v3, v4, v5] : Array Val).size = 6 := rfl

private theorem arr6_set3 (v0 v1 v2 v3 v4 v5 v' : Val) :
    (#[v0, v1, v2, v3, v4, v5] : Array Val).set! 3 v' = #[v0, v1, v2, v', v4, v5] := rfl

private theorem arr6_set4 (v0 v1 v2 v3 v4 v5 v' : Val) :
    (#[v0, v1, v2, v3, v4, v5] : Array Val).set! 4 v' = #[v0, v1, v2, v3, v', v5] := rfl

private theorem bv32_one_bne_zero : ((1#32 : BitVec 32) != 0#32) = true := rfl
private theorem bv32_zero_bne_zero : ((0#32 : BitVec 32) != 0#32) = false := rfl

private theorem arr6_set5 (v0 v1 v2 v3 v4 v5 v' : Val) :
    (#[v0, v1, v2, v3, v4, v5] : Array Val).set! 5 v' = #[v0, v1, v2, v3, v4, v'] := rfl

/-- Exact 25-step symbolic transition for one iteration `i < n` of `dotScalarLoopBody`. -/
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

private theorem dotScalar_iter_step
    (mem : WasmMem) (a_ptr b_ptr : BitVec 32) (a b : List Nat)
    (hin : DotU16Input mem a_ptr b_ptr a b)
    (i : Nat) (hi : i < a.length) (off : BitVec 32) (acc : BitVec 64)
    (cost : WasmCostVec) (restLabels : List LabelFrame) (fuel : Nat)
    (revObs : List WasmObsEvent) :
    let locs0 : Array Val := #[.i32 a_ptr, .i32 b_ptr, .i32 (BitVec.ofNat 32 a.length),
                               .i32 (BitVec.ofNat 32 i), .i32 off, .i64 acc]
    let lf0 : LabelFrame := { kind := .loop dotScalarLoopBody, arity := 0, resultArity := 0,
                              vals := [], rest := dotScalarLoopBody }
    let st0 : ExecState := { mem := mem, cost := cost,
                             frames := [{ locals := locs0, resultArity := 1, labels := lf0 :: restLabels }] }
    let locs1 : Array Val := #[.i32 a_ptr, .i32 b_ptr, .i32 (BitVec.ofNat 32 a.length),
                               .i32 (BitVec.ofNat 32 (i + 1)), .i32 (BitVec.ofNat 32 (2 * i)),
                               .i64 (acc + BitVec.ofNat 64 (a[i]'hi) * BitVec.ofNat 64 (b[i]'(by rw [← hin.lenEq]; exact hi)))]
    let st1 : ExecState := { mem := mem, cost := cost.add dotScalarCostStep,
                             frames := [{ locals := locs1, resultArity := 1, labels := lf0 :: restLabels }] }
    let evs : List WasmObsEvent :=
      [ .branch false
      , .memLoad (a_ptr.toNat + 2 * i) 2
      , .memLoad (b_ptr.toNat + 2 * i) 2
      , .br 0 ]
    runWasmObsAux dotScalarMod (fuel + 25) st0 revObs =
      runWasmObsAux dotScalarMod fuel st1 (evs.reverse ++ revObs) := by
  intro locs0 lf0 st0 locs1 st1 evs
  have hn32 : a.length < 2 ^ 32 := by have := hin.aAddrBound; omega
  have hi32 : i < 2 ^ 32 := by omega
  have hi1_32 : i + 1 < 2 ^ 32 := by omega
  have h2i32 : 2 * i < 2 ^ 32 := by have := hin.aAddrBound; omega
  have haAdd : a_ptr.toNat + 2 * i < 2 ^ 32 := by have := hin.aAddrBound; omega
  have hbAdd : b_ptr.toNat + 2 * i < 2 ^ 32 := by have := hin.bAddrBound; omega
  have hnotge : ¬ ((BitVec.ofNat 32 i).toNat ≥ (BitVec.ofNat 32 a.length).toNat) := by
    rw [bv32_ofNat_toNat i hi32, bv32_ofNat_toNat a.length hn32]; omega
  have hshl : BitVec.shiftLeft (BitVec.ofNat 32 i) ((1#32 : BitVec 32).toNat % 32) =
      BitVec.ofNat 32 (2 * i) := bv32_shl1_eq i h2i32
  have haEa : (a_ptr + BitVec.ofNat 32 (2 * i)).toNat + 0 = a_ptr.toNat + 2 * i := by
    rw [bv32_add_toNat a_ptr (2 * i) haAdd, Nat.add_zero]
  have hbEa : (b_ptr + BitVec.ofNat 32 (2 * i)).toNat + 0 = b_ptr.toNat + 2 * i := by
    rw [bv32_add_toNat b_ptr (2 * i) hbAdd, Nat.add_zero]
  have hloadA : mem.loadBytesNat (a_ptr.toNat + 2 * i) 2 = .ok (a[i]'hi) :=
    hin.aMem.2 i hi
  have hiB : i < b.length := by rw [← hin.lenEq]; exact hi
  have hloadB : mem.loadBytesNat (b_ptr.toNat + 2 * i) 2 = .ok (b[i]'hiB) :=
    hin.bMem.2 i hiB
  have hinc : BitVec.ofNat 32 i + 1#32 = BitVec.ofNat 32 (i + 1) := by
    simpa using bv32_add_ofNat i 1 hi1_32
  -- Execute 25 small steps cleanly
  simp only [dotScalarLoopBody, st0, lf0, locs0, st1, locs1, evs]
  rw [show fuel + 25 = (fuel + 24) + 1 by omega, runWasmObsAux_succ]; simp only [stepWasmObs, arr6_get3, updateTopLabel]
  rw [show fuel + 24 = (fuel + 23) + 1 by omega, runWasmObsAux_succ]; simp only [stepWasmObs, arr6_get2, updateTopLabel]
  rw [show fuel + 23 = (fuel + 22) + 1 by omega, runWasmObsAux_succ]; simp only [stepWasmObs, updateTopLabel, boolToI32, decide_eq_false hnotge, Bool.false_eq_true, ↓reduceIte]
  rw [show fuel + 22 = (fuel + 21) + 1 by omega, runWasmObsAux_succ]; simp only [stepWasmObs, bv32_zero_bne_zero, Bool.false_eq_true, ↓reduceIte, updateTopLabel]
  rw [show fuel + 21 = (fuel + 20) + 1 by omega, runWasmObsAux_succ]; simp only [stepWasmObs, arr6_get3, updateTopLabel]
  rw [show fuel + 20 = (fuel + 19) + 1 by omega, runWasmObsAux_succ]; simp only [stepWasmObs, updateTopLabel]
  rw [show fuel + 19 = (fuel + 18) + 1 by omega, runWasmObsAux_succ]; simp only [stepWasmObs, updateTopLabel, hshl]
  rw [show fuel + 18 = (fuel + 17) + 1 by omega, runWasmObsAux_succ]; simp only [stepWasmObs, arr6_size, show (4 : Nat) < 6 by decide, ↓reduceIte, arr6_set4]
  rw [show fuel + 17 = (fuel + 16) + 1 by omega, runWasmObsAux_succ]; simp only [stepWasmObs, arr6_get5, updateTopLabel]
  rw [show fuel + 16 = (fuel + 15) + 1 by omega, runWasmObsAux_succ]; simp only [stepWasmObs, arr6_get0, updateTopLabel]
  rw [show fuel + 15 = (fuel + 14) + 1 by omega, runWasmObsAux_succ]; simp only [stepWasmObs, arr6_get4, updateTopLabel]
  rw [show fuel + 14 = (fuel + 13) + 1 by omega, runWasmObsAux_succ]; simp only [stepWasmObs, updateTopLabel]
  rw [show fuel + 13 = (fuel + 12) + 1 by omega, runWasmObsAux_succ]; simp only [stepWasmObs, execLoad, updateTopLabel, haEa, hloadA]
  rw [show fuel + 12 = (fuel + 11) + 1 by omega, runWasmObsAux_succ]; simp only [stepWasmObs, arr6_get1, updateTopLabel]
  rw [show fuel + 11 = (fuel + 10) + 1 by omega, runWasmObsAux_succ]; simp only [stepWasmObs, arr6_get4, updateTopLabel]
  rw [show fuel + 10 = (fuel + 9) + 1 by omega, runWasmObsAux_succ]; simp only [stepWasmObs, updateTopLabel]
  rw [show fuel + 9 = (fuel + 8) + 1 by omega, runWasmObsAux_succ]; simp only [stepWasmObs, execLoad, updateTopLabel, hbEa, hloadB]
  rw [show fuel + 8 = (fuel + 7) + 1 by omega, runWasmObsAux_succ]; simp only [stepWasmObs, updateTopLabel]
  rw [show fuel + 7 = (fuel + 6) + 1 by omega, runWasmObsAux_succ]; simp only [stepWasmObs, updateTopLabel]
  rw [show fuel + 6 = (fuel + 5) + 1 by omega, runWasmObsAux_succ]; simp only [stepWasmObs, arr6_size, show (5 : Nat) < 6 by decide, ↓reduceIte, arr6_set5]
  rw [show fuel + 5 = (fuel + 4) + 1 by omega, runWasmObsAux_succ]; simp only [stepWasmObs, arr6_get3, updateTopLabel]
  rw [show fuel + 4 = (fuel + 3) + 1 by omega, runWasmObsAux_succ]; simp only [stepWasmObs, updateTopLabel]
  rw [show fuel + 3 = (fuel + 2) + 1 by omega, runWasmObsAux_succ]; simp only [stepWasmObs, updateTopLabel, hinc]
  rw [show fuel + 2 = (fuel + 1) + 1 by omega, runWasmObsAux_succ]; simp only [stepWasmObs, arr6_size, show (3 : Nat) < 6 by decide, ↓reduceIte, arr6_set3]
  rw [runWasmObsAux_succ]; simp only [stepWasmObs, execBranch, List.getElem?_cons_zero]
  have hcost : ((((((((((((((((((((((((cost.add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { branch := 1 }).add
      { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add
      { alu := 1 }).add { alu := 1 }).add { mem := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add
      { mem := 1 }).add { mulDiv := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add
      { alu := 1 }).add { alu := 1 }).add { branch := 1 } = cost.add dotScalarCostStep := by
    cases cost; simp [WasmCostVec.add, dotScalarCostStep]
  simp only [hcost, List.nil_append, List.reverse_cons, List.reverse_nil,
             List.cons_append, List.take_zero, List.drop_succ_cons, List.drop_zero,
             ↓reduceIte, Nat.not_lt_zero]

/-- Loop-invariant induction for `dotScalarMod` over remaining `rem = n - i` elements. -/
private theorem dotScalar_loop_ind
    (mem : WasmMem) (a_ptr b_ptr : BitVec 32) (a b : List Nat)
    (hin : DotU16Input mem a_ptr b_ptr a b)
    (blockFrame funcFrame : LabelFrame)
    (hblk : blockFrame.kind = .block ∧ blockFrame.arity = 0)
    (hfunc : funcFrame = { kind := .func, arity := 1, resultArity := 1, vals := [], rest := [.local_get 5] }) :
    ∀ (rem i : Nat), i + rem = a.length → ∀ (off : BitVec 32)
      (cost : WasmCostVec) (revObs : List WasmObsEvent) (fuel : Nat),
      25 * rem + 6 ≤ fuel →
      (∀ ev ∈ revObs, DotScalarObsSafe a_ptr.toNat b_ptr.toNat a.length ev) →
      let acc := BitVec.ofNat 64 (dotProductU16Spec (a.take i) (b.take i))
      let locs : Array Val := #[.i32 a_ptr, .i32 b_ptr, .i32 (BitVec.ofNat 32 a.length),
                                .i32 (BitVec.ofNat 32 i), .i32 off, .i64 acc]
      let lf : LabelFrame := { kind := .loop dotScalarLoopBody, arity := 0, resultArity := 0,
                               vals := [], rest := dotScalarLoopBody }
      let st : ExecState := { mem := mem, cost := cost,
                              frames := [{ locals := locs, resultArity := 1, labels := [lf, blockFrame, funcFrame] }] }
      ∃ finalCost finalObs,
        runWasmObsAux dotScalarMod fuel st revObs =
          .ok [.i64 (BitVec.ofNat 64 (dotProductU16Spec a b))] mem finalCost finalObs ∧
        finalCost.total = cost.total + 25 * rem + 5 ∧
        (∀ ev ∈ finalObs, DotScalarObsSafe a_ptr.toNat b_ptr.toNat a.length ev) := by
  intro rem
  induction rem with
  | zero =>
    intro i hsum off cost revObs fuel hfuel hobs
    have hiEq : i = a.length := by omega
    subst hiEq
    have hn32 : a.length < 2 ^ 32 := by have := hin.aAddrBound; omega
    have hge : (BitVec.ofNat 32 a.length).toNat ≥ (BitVec.ofNat 32 a.length).toNat := Nat.le_refl _
    have htakeA : a.take a.length = a := List.take_length
    have htakeB : b.take a.length = b := by rw [hin.lenEq]; exact List.take_length
    obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 6 := ⟨fuel - 6, by omega⟩
    dsimp only
    rw [htakeA, htakeB, hfunc]
    -- 4 steps to exit loop + 1 step local_get 5 + 1 step halt = 6 steps
    rw [show f' + 6 = (f' + 5) + 1 by omega]; unfold runWasmObsAux; simp only [stepWasmObs, dotScalarLoopBody, arr6_get3, updateTopLabel]
    rw [show f' + 5 = (f' + 4) + 1 by omega]; unfold runWasmObsAux; simp only [stepWasmObs, arr6_get2, updateTopLabel]
    rw [show f' + 4 = (f' + 3) + 1 by omega]; unfold runWasmObsAux; simp only [stepWasmObs, updateTopLabel, boolToI32, decide_eq_true hge, ↓reduceIte]
    rw [show f' + 3 = (f' + 2) + 1 by omega]; unfold runWasmObsAux
    simp only [stepWasmObs, bv32_one_bne_zero, ↓reduceIte, execBranch, List.getElem?_cons_succ, List.getElem?_cons_zero,
               hblk.1, hblk.2, Nat.not_lt_zero, List.take_zero, List.drop_succ_cons,
               List.drop_zero, List.nil_append]
    rw [show f' + 2 = (f' + 1) + 1 by omega]; unfold runWasmObsAux; simp only [stepWasmObs, arr6_get5, updateTopLabel]
    rw [show f' + 1 = f' + 1 by rfl]; unfold runWasmObsAux
    simp only [stepWasmObs, finishCallFrame, List.length_cons, List.length_nil,
               Nat.not_lt_of_ge (Nat.le_refl 1), ↓reduceIte, List.take_succ_cons, List.take_zero,
               List.reverse_cons, List.reverse_nil, List.nil_append]
    refine ⟨_, _, rfl, ?_, ?_⟩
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
    intro i hsum off cost revObs fuel hfuel hobs
    have hi : i < a.length := by omega
    have hiB : i < b.length := by rw [← hin.lenEq]; exact hi
    obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 25 := ⟨fuel - 25, by omega⟩
    dsimp only
    rw [dotScalar_iter_step mem a_ptr b_ptr a b hin i hi off _ cost [blockFrame, funcFrame] f' revObs]
    have haccEq :
        BitVec.ofNat 64 (dotProductU16Spec (a.take i) (b.take i)) +
          BitVec.ofNat 64 (a[i]'hi) * BitVec.ofNat 64 (b[i]'hiB) =
        BitVec.ofNat 64 (dotProductU16Spec (a.take (i + 1)) (b.take (i + 1))) := by
      rw [bv64_mul_ofNat, bv64_add_ofNat, dotProductU16Spec_take_succ a b i hi hiB]
    rw [haccEq]
    have hobs' : ∀ ev ∈ ([WasmObsEvent.branch false, WasmObsEvent.memLoad (a_ptr.toNat + 2 * i) 2,
                          WasmObsEvent.memLoad (b_ptr.toNat + 2 * i) 2, WasmObsEvent.br 0].reverse ++ revObs),
        DotScalarObsSafe a_ptr.toNat b_ptr.toNat a.length ev := by
      apply list_all_append _ hobs
      apply list_all_rev
      intro ev hev
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl
      · trivial
      · left; exact ⟨Nat.le_add_right _ _, by omega⟩
      · right; exact ⟨Nat.le_add_right _ _, by omega⟩
      · trivial
    obtain ⟨fc, fo, hrun, hcost, hsafe⟩ :=
      ih (i + 1) (by omega) (BitVec.ofNat 32 (2 * i)) (cost.add dotScalarCostStep) _ f' (by omega) hobs'
    refine ⟨fc, fo, hrun, ?_, hsafe⟩
    have hstepTot : (cost.add dotScalarCostStep).total = cost.total + 25 := by
      cases cost; simp [WasmCostVec.add, WasmCostVec.total, dotScalarCostStep]; omega
    omega

/-- Top-level total correctness theorem for scalar `dotScalarMod` (`wasm_int`):
    for EVERY valid `U16` input of ANY length `n` (zero, odd, even, maximal `65535`)
    within linear memory bounds, `dotScalarMod` halts cleanly returning the EXACT
    mathematical `dotProductU16Spec a b`, fits strictly in `U64`, incurs zero OOB
    accesses, and satisfies `cost.total ≤ 25 * n + 7`. -/
theorem dotScalar_total_correct
    (mem : WasmMem) (a_ptr b_ptr : BitVec 32) (a b : List Nat)
    (hin : DotU16Input mem a_ptr b_ptr a b)
    (fuel : Nat) (hfuel : dotScalarFuel a.length ≤ fuel) :
    ∃ cost obs,
      execModuleObs dotScalarMod "dot_u16"
        [.i32 a_ptr, .i32 b_ptr, .i32 (BitVec.ofNat 32 a.length)] mem fuel =
        .ok [.i64 (BitVec.ofNat 64 (dotProductU16Spec a b))] mem cost obs ∧
      dotProductU16Spec a b < U64_BOUND ∧
      cost.total ≤ 25 * a.length + 7 ∧
      (∀ ev ∈ obs, DotScalarObsSafe a_ptr.toNat b_ptr.toNat a.length ev) := by
  have hfit : dotProductU16Spec a b < U64_BOUND := by
    apply dotProductU16_fits_u64 a b hin.aU16 hin.bU16
    have := hin.aAddrBound
    unfold DOT_U16_MAX_LEN; omega
  unfold execModuleObs
  have hfind : findExportedFunc dotScalarMod "dot_u16" = some 0 := rfl
  have hinit : initExecState dotScalarMod 0 [.i32 a_ptr, .i32 b_ptr, .i32 (BitVec.ofNat 32 a.length)] mem =
      some { mem := mem, cost := WasmCostVec.zero,
             frames := [{ locals := #[.i32 a_ptr, .i32 b_ptr, .i32 (BitVec.ofNat 32 a.length), .i32 0#32, .i32 0#32, .i64 0#64],
                          resultArity := 1,
                          labels := [{ kind := .func, arity := 1, resultArity := 1, vals := [],
                                       rest := [ .block .empty [ .loop .empty dotScalarLoopBody ], .local_get 5 ] }] }] } := rfl
  rw [hfind]; dsimp only; rw [hinit]
  dsimp only [runWasmObs]
  unfold dotScalarFuel at hfuel
  obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 2 := ⟨fuel - 2, by omega⟩
  -- Step 1 & 2: enter `block` and `loop`
  rw [show f' + 2 = (f' + 1) + 1 by omega]; unfold runWasmObsAux; simp only [stepWasmObs, BlockType.arity]
  rw [show f' + 1 = f' + 1 by rfl]; unfold runWasmObsAux; simp only [stepWasmObs, BlockType.arity]
  have hzeroTake : BitVec.ofNat 64 (dotProductU16Spec (a.take 0) (b.take 0)) = 0#64 := rfl
  have hzero32 : BitVec.ofNat 32 0 = 0#32 := rfl
  let blkFr : LabelFrame := { kind := .block, arity := 0, resultArity := 0, vals := [], rest := [] }
  let fnFr : LabelFrame := { kind := .func, arity := 1, resultArity := 1, vals := [], rest := [.local_get 5] }
  obtain ⟨fc, fo, hrun, hcost, hsafe⟩ :=
    dotScalar_loop_ind mem a_ptr b_ptr a b hin blkFr fnFr ⟨rfl, rfl⟩ rfl
      a.length 0 (by omega) 0#32 ((WasmCostVec.zero.add { branch := 1 }).add { branch := 1 }) [] f' (by omega)
      (by intro ev hev; simp at hev)
  rw [hzeroTake, hzero32] at hrun
  refine ⟨fc, fo, ?_, hfit, ?_, hsafe⟩
  · simpa [blkFr, fnFr] using hrun
  · have hinitCost : ((WasmCostVec.zero.add { branch := 1 }).add { branch := 1 }).total = 2 := rfl
    omega

/-! ## 6. Vector `dotSimdMod` Proof (`dotSimd_total_correct` & `dotSimd_executes_simd_hotpath`) -/

/-- Exact fuel upper bound for `dotSimdMod` on length `n`. -/
def dotSimdFuel (n : Nat) : Nat := 39 * (n / 2) + 40

private def dotSimdVecStepCost : WasmSimdCostVec :=
  { alu := 27, mem := 4, branch := 2, mulDiv := 1, call := 0, simd := 6 }

private theorem arr7_get0 (v0 v1 v2 v3 v4 v5 v6 : ValSimd) : (#[v0, v1, v2, v3, v4, v5, v6] : Array ValSimd)[0]? = some v0 := rfl
private theorem arr7_get1 (v0 v1 v2 v3 v4 v5 v6 : ValSimd) : (#[v0, v1, v2, v3, v4, v5, v6] : Array ValSimd)[1]? = some v1 := rfl
private theorem arr7_get2 (v0 v1 v2 v3 v4 v5 v6 : ValSimd) : (#[v0, v1, v2, v3, v4, v5, v6] : Array ValSimd)[2]? = some v2 := rfl
private theorem arr7_get3 (v0 v1 v2 v3 v4 v5 v6 : ValSimd) : (#[v0, v1, v2, v3, v4, v5, v6] : Array ValSimd)[3]? = some v3 := rfl
private theorem arr7_get4 (v0 v1 v2 v3 v4 v5 v6 : ValSimd) : (#[v0, v1, v2, v3, v4, v5, v6] : Array ValSimd)[4]? = some v4 := rfl
private theorem arr7_get5 (v0 v1 v2 v3 v4 v5 v6 : ValSimd) : (#[v0, v1, v2, v3, v4, v5, v6] : Array ValSimd)[5]? = some v5 := rfl
private theorem arr7_get6 (v0 v1 v2 v3 v4 v5 v6 : ValSimd) : (#[v0, v1, v2, v3, v4, v5, v6] : Array ValSimd)[6]? = some v6 := rfl
private theorem arr7_size (v0 v1 v2 v3 v4 v5 v6 : ValSimd) : (#[v0, v1, v2, v3, v4, v5, v6] : Array ValSimd).size = 7 := rfl

private theorem arr7_set3 (v0 v1 v2 v3 v4 v5 v6 v' : ValSimd) :
    (#[v0, v1, v2, v3, v4, v5, v6] : Array ValSimd).set! 3 v' = #[v0, v1, v2, v', v4, v5, v6] := rfl

private theorem arr7_set4 (v0 v1 v2 v3 v4 v5 v6 v' : ValSimd) :
    (#[v0, v1, v2, v3, v4, v5, v6] : Array ValSimd).set! 4 v' = #[v0, v1, v2, v3, v', v5, v6] := rfl

private theorem arr7_set5 (v0 v1 v2 v3 v4 v5 v6 v' : ValSimd) :
    (#[v0, v1, v2, v3, v4, v5, v6] : Array ValSimd).set! 5 v' = #[v0, v1, v2, v3, v4, v', v6] := rfl

private theorem arr7_set6 (v0 v1 v2 v3 v4 v5 v6 v' : ValSimd) :
    (#[v0, v1, v2, v3, v4, v5, v6] : Array ValSimd).set! 6 v' = #[v0, v1, v2, v3, v4, v5, v'] := rfl

/-- Exact 39-step symbolic transition for one 2-wide SIMD iteration (`i + 2 ≤ n`) of `dotSimdVecBody`. -/
private theorem dotSimd_vec_iter_step
    (m : WasmSimdModule) (mem : WasmMem) (a_ptr b_ptr : BitVec 32) (a b : List Nat)
    (hin : DotU16Input mem a_ptr b_ptr a b)
    (i : Nat) (hi : i + 1 < a.length) (off : BitVec 32) (acc : BitVec 64)
    (s0 s1 : BitVec 64) (cost : WasmSimdCostVec) (restLabels : List LabelFrameSimd)
    (fuel : Nat) (revObs : List WasmSimdObsEvent) :
    let locs0 : Array ValSimd := #[.i32 a_ptr, .i32 b_ptr, .i32 (BitVec.ofNat 32 a.length),
                                   .i32 (BitVec.ofNat 32 i), .i32 off, .i64 acc, .v128 (mkI64x2 s0 s1)]
    let lf0 : LabelFrameSimd := { kind := .loop dotSimdVecBody, arity := 0, resultArity := 0,
                                  vals := [], rest := dotSimdVecBody }
    let st0 : ExecStateSimd := { mem := mem, cost := cost,
                                 frames := [{ locals := locs0, resultArity := 1, labels := lf0 :: restLabels }] }
    let a0 := BitVec.ofNat 64 (a[i]'(by omega))
    let a1 := BitVec.ofNat 64 (a[i + 1]'hi)
    let b0 := BitVec.ofNat 64 (b[i]'(by rw [← hin.lenEq]; omega))
    let b1 := BitVec.ofNat 64 (b[i + 1]'(by rw [← hin.lenEq]; exact hi))
    let locs1 : Array ValSimd := #[.i32 a_ptr, .i32 b_ptr, .i32 (BitVec.ofNat 32 a.length),
                                   .i32 (BitVec.ofNat 32 (i + 2)), .i32 (BitVec.ofNat 32 (2 * i)),
                                   .i64 acc, .v128 (mkI64x2 (s0 + a0 * b0) (s1 + a1 * b1))]
    let st1 : ExecStateSimd := { mem := mem, cost := cost.add dotSimdVecStepCost,
                                 frames := [{ locals := locs1, resultArity := 1, labels := lf0 :: restLabels }] }
    let evs : List WasmSimdObsEvent :=
      [ .branch false
      , .memLoad (a_ptr.toNat + 2 * i) 2
      , .memLoad (a_ptr.toNat + 2 * i + 2) 2
      , .memLoad (b_ptr.toNat + 2 * i) 2
      , .memLoad (b_ptr.toNat + 2 * i + 2) 2
      , .br 0 ]
    runSimdObsAux m (fuel + 39) st0 revObs =
      runSimdObsAux m fuel st1 (evs.reverse ++ revObs) := by
  intro locs0 lf0 st0 a0 a1 b0 b1 locs1 st1 evs
  have hn32 : a.length < 2 ^ 32 := by have := hin.aAddrBound; omega
  have hi32 : i < 2 ^ 32 := by omega
  have hi2_32 : i + 2 < 2 ^ 32 := by omega
  have h2i32 : 2 * i < 2 ^ 32 := by have := hin.aAddrBound; omega
  have haAdd : a_ptr.toNat + 2 * i < 2 ^ 32 := by have := hin.aAddrBound; omega
  have hbAdd : b_ptr.toNat + 2 * i < 2 ^ 32 := by have := hin.bAddrBound; omega
  have hsub : BitVec.ofNat 32 a.length - BitVec.ofNat 32 i = BitVec.ofNat 32 (a.length - i) :=
    bv32_sub_ofNat a.length i (by omega) hn32
  have hnotlt : ¬ ((BitVec.ofNat 32 (a.length - i)).toNat < (2#32 : BitVec 32).toNat) := by
    rw [bv32_ofNat_toNat (a.length - i) (by omega)]; simp; omega
  have hshl : BitVec.shiftLeft (BitVec.ofNat 32 i) ((1#32 : BitVec 32).toNat % 32) =
      BitVec.ofNat 32 (2 * i) := bv32_shl1_eq i h2i32
  have haEa0 : (a_ptr + BitVec.ofNat 32 (2 * i)).toNat + 0 = a_ptr.toNat + 2 * i := by
    rw [bv32_add_toNat a_ptr (2 * i) haAdd, Nat.add_zero]
  have haEa1 : (a_ptr + BitVec.ofNat 32 (2 * i)).toNat + 2 = a_ptr.toNat + 2 * (i + 1) := by
    rw [bv32_add_toNat a_ptr (2 * i) haAdd]; omega
  have hbEa0 : (b_ptr + BitVec.ofNat 32 (2 * i)).toNat + 0 = b_ptr.toNat + 2 * i := by
    rw [bv32_add_toNat b_ptr (2 * i) hbAdd, Nat.add_zero]
  have hbEa1 : (b_ptr + BitVec.ofNat 32 (2 * i)).toNat + 2 = b_ptr.toNat + 2 * (i + 1) := by
    rw [bv32_add_toNat b_ptr (2 * i) hbAdd]; omega
  have hloadA0 : mem.loadBytesNat (a_ptr.toNat + 2 * i) 2 = .ok (a[i]'(by omega)) :=
    hin.aMem.2 i (by omega)
  have hloadA1 : mem.loadBytesNat (a_ptr.toNat + 2 * (i + 1)) 2 = .ok (a[i + 1]'hi) :=
    hin.aMem.2 (i + 1) hi
  have hloadB0 : mem.loadBytesNat (b_ptr.toNat + 2 * i) 2 = .ok (b[i]'(by rw [← hin.lenEq]; omega)) :=
    hin.bMem.2 i (by rw [← hin.lenEq]; omega)
  have hloadB1 : mem.loadBytesNat (b_ptr.toNat + 2 * (i + 1)) 2 = .ok (b[i + 1]'(by rw [← hin.lenEq]; exact hi)) :=
    hin.bMem.2 (i + 1) (by rw [← hin.lenEq]; exact hi)
  have hinc2 : BitVec.ofNat 32 i + 2#32 = BitVec.ofNat 32 (i + 2) := by
    simpa using bv32_add_ofNat i 2 hi2_32
  simp only [dotSimdVecBody, st0, lf0, locs0, st1, locs1, evs]
  -- 6 steps: condition check (`n - i < 2`, false)
  rw [show fuel + 39 = (fuel + 38) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, arr7_get2, updateTopLabelSimd]
  rw [show fuel + 38 = (fuel + 37) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, arr7_get3, updateTopLabelSimd]
  rw [show fuel + 37 = (fuel + 36) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd, hsub]
  rw [show fuel + 36 = (fuel + 35) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
  rw [show fuel + 35 = (fuel + 34) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd, boolToI32Simd, decide_eq_false hnotlt, Bool.false_eq_true, ↓reduceIte]
  rw [show fuel + 34 = (fuel + 33) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, bv32_zero_bne_zero, Bool.false_eq_true, ↓reduceIte, updateTopLabelSimd]
  -- 4 steps: `off := i << 1`
  rw [show fuel + 33 = (fuel + 32) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, arr7_get3, updateTopLabelSimd]
  rw [show fuel + 32 = (fuel + 31) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
  rw [show fuel + 31 = (fuel + 30) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd, hshl]
  rw [show fuel + 30 = (fuel + 29) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, arr7_size, show (4 : Nat) < 7 by decide, ↓reduceIte, arr7_set4]
  -- 1 step: `local_get 6` (vacc)
  rw [show fuel + 29 = (fuel + 28) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, arr7_get6, updateTopLabelSimd]
  -- 10 steps: build `va = mkI64x2 a[i] a[i+1]`
  rw [show fuel + 28 = (fuel + 27) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, arr7_get0, updateTopLabelSimd]
  rw [show fuel + 27 = (fuel + 26) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, arr7_get4, updateTopLabelSimd]
  rw [show fuel + 26 = (fuel + 25) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
  rw [show fuel + 25 = (fuel + 24) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, execLoadSimd, updateTopLabelSimd, haEa0, hloadA0]
  rw [show fuel + 24 = (fuel + 23) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
  rw [show fuel + 23 = (fuel + 22) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, arr7_get0, updateTopLabelSimd]
  rw [show fuel + 22 = (fuel + 21) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, arr7_get4, updateTopLabelSimd]
  rw [show fuel + 21 = (fuel + 20) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
  rw [show fuel + 20 = (fuel + 19) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, execLoadSimd, updateTopLabelSimd, haEa1, hloadA1]
  rw [show fuel + 19 = (fuel + 18) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, show (1 : Nat) < 2 by decide, ↓reduceIte, updateTopLabelSimd, i64x2_splat_replace1]
  -- 10 steps: build `vb = mkI64x2 b[i] b[i+1]`
  rw [show fuel + 18 = (fuel + 17) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, arr7_get1, updateTopLabelSimd]
  rw [show fuel + 17 = (fuel + 16) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, arr7_get4, updateTopLabelSimd]
  rw [show fuel + 16 = (fuel + 15) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
  rw [show fuel + 15 = (fuel + 14) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, execLoadSimd, updateTopLabelSimd, hbEa0, hloadB0]
  rw [show fuel + 14 = (fuel + 13) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
  rw [show fuel + 13 = (fuel + 12) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, arr7_get1, updateTopLabelSimd]
  rw [show fuel + 12 = (fuel + 11) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, arr7_get4, updateTopLabelSimd]
  rw [show fuel + 11 = (fuel + 10) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
  rw [show fuel + 10 = (fuel + 9) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, execLoadSimd, updateTopLabelSimd, hbEa1, hloadB1]
  rw [show fuel + 9 = (fuel + 8) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, show (1 : Nat) < 2 by decide, ↓reduceIte, updateTopLabelSimd, i64x2_splat_replace1]
  -- 3 steps: `i64x2_mul`, `i64x2_add`, `local_set 6`
  rw [show fuel + 8 = (fuel + 7) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd, i64x2Mul_mk]
  rw [show fuel + 7 = (fuel + 6) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd, i64x2Add_mk]
  rw [show fuel + 6 = (fuel + 5) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, arr7_size, show (6 : Nat) < 7 by decide, ↓reduceIte, arr7_set6]
  -- 5 steps: `i := i + 2; br 0`
  rw [show fuel + 5 = (fuel + 4) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, arr7_get3, updateTopLabelSimd]
  rw [show fuel + 4 = (fuel + 3) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
  rw [show fuel + 3 = (fuel + 2) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd, hinc2]
  rw [show fuel + 2 = (fuel + 1) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, arr7_size, show (3 : Nat) < 7 by decide, ↓reduceIte, arr7_set3]
  rw [runSimdObsAux_succ]; simp only [stepSimdObs, execBranchSimd, List.getElem?_cons_zero]
  have hcost : ((((((((((((((((((((((((((((((((((((((cost.add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add
      { alu := 1 }).add { alu := 1 }).add { branch := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add
      { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { mem := 1 }).add
      { simd := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { mem := 1 }).add { simd := 1 }).add
      { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { mem := 1 }).add { simd := 1 }).add { alu := 1 }).add
      { alu := 1 }).add { alu := 1 }).add { mem := 1 }).add { simd := 1 }).add { mulDiv := 1, simd := 1 }).add
      { simd := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add
      { branch := 1 } = cost.add dotSimdVecStepCost := by
    cases cost; simp [WasmSimdCostVec.add, dotSimdVecStepCost]
  have h2i1 : a_ptr.toNat + 2 * (i + 1) = a_ptr.toNat + 2 * i + 2 := by omega
  have h2i1b : b_ptr.toNat + 2 * (i + 1) = b_ptr.toNat + 2 * i + 2 := by omega
  simp only [hcost, h2i1, h2i1b, a0, a1, b0, b1,
             List.nil_append, List.reverse_cons, List.reverse_nil,
             List.cons_append, List.take_zero, List.drop_succ_cons, List.drop_zero,
             ↓reduceIte, Nat.not_lt_zero]

/-- Post-vector-loop phase (horizontal reduction + odd remainder tail + return) of `dotSimdMod`. -/
private theorem dotSimd_post_loop
    (mem : WasmMem) (a_ptr b_ptr : BitVec 32) (a b : List Nat)
    (hin : DotU16Input mem a_ptr b_ptr a b)
    (i : Nat) (hiEven : i = 2 * (a.length / 2))
    (off : BitVec 32) (s0 s1 : BitVec 64)
    (hsumLanes : s0 + s1 = BitVec.ofNat 64 (dotProductU16Spec (a.take i) (b.take i)))
    (cost : WasmSimdCostVec) (revObs : List WasmSimdObsEvent) (fuel : Nat)
    (hfuel : 32 ≤ fuel)
    (hobs : ∀ ev ∈ revObs, DotSimdObsSafe a_ptr.toNat b_ptr.toNat a.length ev) :
    let locs : Array ValSimd := #[.i32 a_ptr, .i32 b_ptr, .i32 (BitVec.ofNat 32 a.length),
                                  .i32 (BitVec.ofNat 32 i), .i32 off, .i64 0#64, .v128 (mkI64x2 s0 s1)]
    let fnRest : List InstrSimd :=
      [ .local_get 3
      , .if_ .empty dotSimdReduceBody none
      , .local_get 3
      , .local_get 2
      , .i32_lt_u
      , .if_ .empty dotSimdTailBody none
      , .local_get 5 ]
    let st : ExecStateSimd :=
      { mem := mem, cost := cost,
        frames := [{ locals := locs, resultArity := 1,
                     labels := [{ kind := .func, arity := 1, resultArity := 1, vals := [], rest := fnRest }] }] }
    ∃ finalCost finalObs,
      runSimdObsAux dotSimdMod fuel st revObs =
        .ok [.i64 (BitVec.ofNat 64 (dotProductU16Spec a b))] mem finalCost finalObs ∧
      finalCost.simd = cost.simd + (if a.length ≥ 2 then 2 else 0) ∧
      finalCost.total ≤ cost.total + 32 ∧
      (∀ ev ∈ finalObs, DotSimdObsSafe a_ptr.toNat b_ptr.toNat a.length ev) := by
  intro locs fnRest st
  have hn32 : a.length < 2 ^ 32 := by have := hin.aAddrBound; omega
  have hi32 : i < 2 ^ 32 := by omega
  -- Helper for the tail + return phase starting at `[.local_get 3, .local_get 2, .i32_lt_u, .if_ ..., .local_get 5]`
  have hTailPhase :
      ∀ (acc0 : BitVec 64) (c0 : WasmSimdCostVec) (o0 : List WasmSimdObsEvent) (f0 : Nat),
        acc0 = BitVec.ofNat 64 (dotProductU16Spec (a.take i) (b.take i)) →
        23 ≤ f0 →
        (∀ ev ∈ o0, DotSimdObsSafe a_ptr.toNat b_ptr.toNat a.length ev) →
        let locsT : Array ValSimd := #[.i32 a_ptr, .i32 b_ptr, .i32 (BitVec.ofNat 32 a.length),
                                       .i32 (BitVec.ofNat 32 i), .i32 off, .i64 acc0, .v128 (mkI64x2 s0 s1)]
        let restT : List InstrSimd :=
          [ .local_get 3, .local_get 2, .i32_lt_u, .if_ .empty dotSimdTailBody none, .local_get 5 ]
        let stT : ExecStateSimd :=
          { mem := mem, cost := c0,
            frames := [{ locals := locsT, resultArity := 1,
                         labels := [{ kind := .func, arity := 1, resultArity := 1, vals := [], rest := restT }] }] }
        ∃ fc fo,
          runSimdObsAux dotSimdMod f0 stT o0 =
            .ok [.i64 (BitVec.ofNat 64 (dotProductU16Spec a b))] mem fc fo ∧
          fc.simd = c0.simd ∧
          fc.total ≤ c0.total + 22 ∧
          (∀ ev ∈ fo, DotSimdObsSafe a_ptr.toNat b_ptr.toNat a.length ev) := by
    intro acc0 c0 o0 f0 hacc0 hf0 ho0 locsT restT stT
    by_cases hlt : i < a.length
    · -- Odd length: `i = a.length - 1`, run 1 scalar remainder element
      have hi1 : i + 1 = a.length := by omega
      have hiB : i < b.length := by rw [← hin.lenEq]; exact hlt
      have hltBv : (BitVec.ofNat 32 i).toNat < (BitVec.ofNat 32 a.length).toNat := by
        rw [bv32_ofNat_toNat i hi32, bv32_ofNat_toNat a.length hn32]; exact hlt
      have h2i32 : 2 * i < 2 ^ 32 := by have := hin.aAddrBound; omega
      have haAdd : a_ptr.toNat + 2 * i < 2 ^ 32 := by have := hin.aAddrBound; omega
      have hbAdd : b_ptr.toNat + 2 * i < 2 ^ 32 := by have := hin.bAddrBound; omega
      have hshl : BitVec.shiftLeft (BitVec.ofNat 32 i) ((1#32 : BitVec 32).toNat % 32) =
          BitVec.ofNat 32 (2 * i) := bv32_shl1_eq i h2i32
      have haEa : (a_ptr + BitVec.ofNat 32 (2 * i)).toNat + 0 = a_ptr.toNat + 2 * i := by
        rw [bv32_add_toNat a_ptr (2 * i) haAdd, Nat.add_zero]
      have hbEa : (b_ptr + BitVec.ofNat 32 (2 * i)).toNat + 0 = b_ptr.toNat + 2 * i := by
        rw [bv32_add_toNat b_ptr (2 * i) hbAdd, Nat.add_zero]
      have hloadA : mem.loadBytesNat (a_ptr.toNat + 2 * i) 2 = .ok (a[i]'hlt) := hin.aMem.2 i hlt
      have hloadB : mem.loadBytesNat (b_ptr.toNat + 2 * i) 2 = .ok (b[i]'hiB) := hin.bMem.2 i hiB
      obtain ⟨f1, rfl⟩ : ∃ f1, f0 = f1 + 23 := ⟨f0 - 23, by omega⟩
      dsimp only [stT, locsT, restT]
      rw [show f1 + 23 = (f1 + 22) + 1 by omega]; unfold runSimdObsAux; simp only [stepSimdObs, arr7_get3, updateTopLabelSimd]
      rw [show f1 + 22 = (f1 + 21) + 1 by omega]; unfold runSimdObsAux; simp only [stepSimdObs, arr7_get2, updateTopLabelSimd]
      rw [show f1 + 21 = (f1 + 20) + 1 by omega]; unfold runSimdObsAux; simp only [stepSimdObs, updateTopLabelSimd, boolToI32Simd, decide_eq_true hltBv, ↓reduceIte]
      rw [show f1 + 20 = (f1 + 19) + 1 by omega]; unfold runSimdObsAux; simp only [stepSimdObs, bv32_one_bne_zero, ↓reduceIte, BlockTypeSimd.arity, dotSimdTailBody]
      -- 16 steps of `dotSimdTailBody`
      rw [show f1 + 19 = (f1 + 18) + 1 by omega]; unfold runSimdObsAux; simp only [stepSimdObs, arr7_get3, updateTopLabelSimd]
      rw [show f1 + 18 = (f1 + 17) + 1 by omega]; unfold runSimdObsAux; simp only [stepSimdObs, updateTopLabelSimd]
      rw [show f1 + 17 = (f1 + 16) + 1 by omega]; unfold runSimdObsAux; simp only [stepSimdObs, updateTopLabelSimd, hshl]
      rw [show f1 + 16 = (f1 + 15) + 1 by omega]; unfold runSimdObsAux; simp only [stepSimdObs, arr7_size, show (4 : Nat) < 7 by decide, ↓reduceIte, arr7_set4]
      rw [show f1 + 15 = (f1 + 14) + 1 by omega]; unfold runSimdObsAux; simp only [stepSimdObs, arr7_get5, updateTopLabelSimd]
      rw [show f1 + 14 = (f1 + 13) + 1 by omega]; unfold runSimdObsAux; simp only [stepSimdObs, arr7_get0, updateTopLabelSimd]
      rw [show f1 + 13 = (f1 + 12) + 1 by omega]; unfold runSimdObsAux; simp only [stepSimdObs, arr7_get4, updateTopLabelSimd]
      rw [show f1 + 12 = (f1 + 11) + 1 by omega]; unfold runSimdObsAux; simp only [stepSimdObs, updateTopLabelSimd]
      rw [show f1 + 11 = (f1 + 10) + 1 by omega]; unfold runSimdObsAux; simp only [stepSimdObs, execLoadSimd, updateTopLabelSimd, haEa, hloadA]
      rw [show f1 + 10 = (f1 + 9) + 1 by omega]; unfold runSimdObsAux; simp only [stepSimdObs, arr7_get1, updateTopLabelSimd]
      rw [show f1 + 9 = (f1 + 8) + 1 by omega]; unfold runSimdObsAux; simp only [stepSimdObs, arr7_get4, updateTopLabelSimd]
      rw [show f1 + 8 = (f1 + 7) + 1 by omega]; unfold runSimdObsAux; simp only [stepSimdObs, updateTopLabelSimd]
      rw [show f1 + 7 = (f1 + 6) + 1 by omega]; unfold runSimdObsAux; simp only [stepSimdObs, execLoadSimd, updateTopLabelSimd, hbEa, hloadB]
      rw [show f1 + 6 = (f1 + 5) + 1 by omega]; unfold runSimdObsAux; simp only [stepSimdObs, updateTopLabelSimd]
      rw [show f1 + 5 = (f1 + 4) + 1 by omega]; unfold runSimdObsAux; simp only [stepSimdObs, updateTopLabelSimd]
      rw [show f1 + 4 = (f1 + 3) + 1 by omega]; unfold runSimdObsAux; simp only [stepSimdObs, arr7_size, show (5 : Nat) < 7 by decide, ↓reduceIte, arr7_set5]
      -- Pop `if_` label, `local_get 5`, halt
      rw [show f1 + 3 = (f1 + 2) + 1 by omega]; unfold runSimdObsAux; simp only [stepSimdObs, List.take_zero, List.nil_append, Nat.not_lt_zero, ↓reduceIte]
      rw [show f1 + 2 = (f1 + 1) + 1 by omega]; unfold runSimdObsAux; simp only [stepSimdObs, arr7_get5, updateTopLabelSimd]
      rw [show f1 + 1 = f1 + 1 by rfl]; unfold runSimdObsAux
      simp only [stepSimdObs, finishCallFrameSimd, List.length_cons, List.length_nil,
                 Nat.not_lt_of_ge (Nat.le_refl 1), ↓reduceIte, List.take_succ_cons, List.take_zero,
                 List.reverse_cons, List.reverse_nil, List.nil_append]
      have hres : acc0 + BitVec.ofNat 64 (a[i]'hlt) * BitVec.ofNat 64 (b[i]'hiB) =
          BitVec.ofNat 64 (dotProductU16Spec a b) := by
        rw [hacc0, bv64_mul_ofNat, bv64_add_ofNat, ← dotProductU16Spec_take_succ a b i hlt hiB, hi1]
        have hta : a.take a.length = a := List.take_length
        have htb : b.take a.length = b := by rw [hin.lenEq]; exact List.take_length
        rw [hta, htb]
      rw [hres]
      refine ⟨_, _, rfl, ?_, ?_, ?_⟩
      · cases c0; simp [WasmSimdCostVec.add]
      · cases c0; simp [WasmSimdCostVec.add, WasmSimdCostVec.total]; omega
      · intro ev hev
        simp only [List.mem_reverse, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | hprev
        · trivial
        · trivial
        · right; exact ⟨Nat.le_add_right _ _, by omega⟩
        · left; exact ⟨Nat.le_add_right _ _, by omega⟩
        · trivial
        · exact ho0 ev hprev
    · -- Even length: `i = a.length`, skip scalar tail completely (zero extra reads!)
      have hiEq : i = a.length := by omega
      have hnotlt : ¬ ((BitVec.ofNat 32 i).toNat < (BitVec.ofNat 32 a.length).toNat) := by
        rw [bv32_ofNat_toNat i hi32, bv32_ofNat_toNat a.length hn32]; exact hlt
      have hres : acc0 = BitVec.ofNat 64 (dotProductU16Spec a b) := by
        rw [hacc0, hiEq]
        have hta : a.take a.length = a := List.take_length
        have htb : b.take a.length = b := by rw [hin.lenEq]; exact List.take_length
        rw [hta, htb]
      obtain ⟨f1, rfl⟩ : ∃ f1, f0 = f1 + 7 := ⟨f0 - 7, by omega⟩
      dsimp only [stT, locsT, restT]
      rw [show f1 + 7 = (f1 + 6) + 1 by omega]; unfold runSimdObsAux; simp only [stepSimdObs, arr7_get3, updateTopLabelSimd]
      rw [show f1 + 6 = (f1 + 5) + 1 by omega]; unfold runSimdObsAux; simp only [stepSimdObs, arr7_get2, updateTopLabelSimd]
      rw [show f1 + 5 = (f1 + 4) + 1 by omega]; unfold runSimdObsAux; simp only [stepSimdObs, updateTopLabelSimd, boolToI32Simd, decide_eq_false hnotlt, Bool.false_eq_true, ↓reduceIte]
      rw [show f1 + 4 = (f1 + 3) + 1 by omega]; unfold runSimdObsAux; simp only [stepSimdObs, bv32_zero_bne_zero, Bool.false_eq_true, ↓reduceIte, Option.getD, BlockTypeSimd.arity]
      rw [show f1 + 3 = (f1 + 2) + 1 by omega]; unfold runSimdObsAux; simp only [stepSimdObs, List.take_zero, List.nil_append, Nat.not_lt_zero, ↓reduceIte]
      rw [show f1 + 2 = (f1 + 1) + 1 by omega]; unfold runSimdObsAux; simp only [stepSimdObs, arr7_get5, updateTopLabelSimd]
      rw [show f1 + 1 = f1 + 1 by rfl]; unfold runSimdObsAux
      simp only [stepSimdObs, finishCallFrameSimd, List.length_cons, List.length_nil,
                 Nat.not_lt_of_ge (Nat.le_refl 1), ↓reduceIte, List.take_succ_cons, List.take_zero,
                 List.reverse_cons, List.reverse_nil, List.nil_append, hres]
      refine ⟨_, _, rfl, ?_, ?_, ?_⟩
      · cases c0; simp [WasmSimdCostVec.add]
      · cases c0; simp [WasmSimdCostVec.add, WasmSimdCostVec.total]; omega
      · intro ev hev
        simp only [List.mem_reverse, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hev
        rcases hev with rfl | rfl | rfl | hprev
        · trivial
        · trivial
        · trivial
        · exact ho0 ev hprev
  -- Now handle the reduction `if (i != 0)` phase!
  by_cases hge2 : a.length ≥ 2
  · -- `i = 2 * (n / 2) ≥ 2 ≠ 0`: execute `dotSimdReduceBody` (+2 simd!)
    have hne0 : (BitVec.ofNat 32 i != 0#32) = true := by
      simp only [bne_iff_ne, ne_eq]
      intro heq
      have h := congrArg BitVec.toNat heq
      rw [bv32_ofNat_toNat i hi32] at h
      simp at h; omega
    obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 9 := ⟨fuel - 9, by omega⟩
    dsimp only [st, locs, fnRest]
    rw [show f' + 9 = (f' + 8) + 1 by omega]; unfold runSimdObsAux; simp only [stepSimdObs, arr7_get3, updateTopLabelSimd]
    rw [show f' + 8 = (f' + 7) + 1 by omega]; unfold runSimdObsAux; simp only [stepSimdObs, hne0, ↓reduceIte, BlockTypeSimd.arity, dotSimdReduceBody]
    rw [show f' + 7 = (f' + 6) + 1 by omega]; unfold runSimdObsAux; simp only [stepSimdObs, arr7_get6, updateTopLabelSimd]
    rw [show f' + 6 = (f' + 5) + 1 by omega]; unfold runSimdObsAux; simp only [stepSimdObs, show (0 : Nat) < 2 by decide, ↓reduceIte, updateTopLabelSimd, extractLaneI64x2_mkI64x2_0]
    rw [show f' + 5 = (f' + 4) + 1 by omega]; unfold runSimdObsAux; simp only [stepSimdObs, arr7_get6, updateTopLabelSimd]
    rw [show f' + 4 = (f' + 3) + 1 by omega]; unfold runSimdObsAux; simp only [stepSimdObs, show (1 : Nat) < 2 by decide, ↓reduceIte, updateTopLabelSimd, extractLaneI64x2_mkI64x2_1]
    rw [show f' + 3 = (f' + 2) + 1 by omega]; unfold runSimdObsAux; simp only [stepSimdObs, updateTopLabelSimd]
    rw [show f' + 2 = (f' + 1) + 1 by omega]; unfold runSimdObsAux; simp only [stepSimdObs, arr7_size, show (5 : Nat) < 7 by decide, ↓reduceIte, arr7_set5]
    rw [show f' + 1 = f' + 1 by rfl]; unfold runSimdObsAux; simp only [stepSimdObs, List.take_zero, List.nil_append, Nat.not_lt_zero, ↓reduceIte]
    have ho' : ∀ ev ∈ ([WasmSimdObsEvent.branch true].reverse ++ revObs),
        DotSimdObsSafe a_ptr.toNat b_ptr.toNat a.length ev := by
      intro ev hev
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.mem_cons] at hev
      rcases hev with rfl | hp
      · trivial
      · exact hobs ev hp
    obtain ⟨fc, fo, hrun, hsimd, htot, hsafe⟩ := hTailPhase (s0 + s1) _ _ f' hsumLanes (by omega) ho'
    refine ⟨fc, fo, hrun, ?_, ?_, hsafe⟩
    · simp only [hge2, ↓reduceIte, hsimd]; cases cost; simp [WasmSimdCostVec.add]
    · have hredTot : ((((((((cost.add { alu := 1 }).add { branch := 1 }).add { alu := 1 }).add { simd := 1 }).add
          { alu := 1 }).add { simd := 1 }).add { alu := 1 }).add { alu := 1 }).total = cost.total + 8 := by
        cases cost; simp [WasmSimdCostVec.add, WasmSimdCostVec.total]; omega
      omega
  · -- `a.length < 2`: `i = 0`, skip reduction (zero SIMD ops executed!)
    have hi0 : i = 0 := by omega
    have heq0 : (BitVec.ofNat 32 i != 0#32) = false := by subst hi0; rfl
    have hacc0 : (0#64 : BitVec 64) = BitVec.ofNat 64 (dotProductU16Spec (a.take i) (b.take i)) := by
      subst hi0; rfl
    obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 3 := ⟨fuel - 3, by omega⟩
    dsimp only [st, locs, fnRest]
    rw [show f' + 3 = (f' + 2) + 1 by omega]; unfold runSimdObsAux; simp only [stepSimdObs, arr7_get3, updateTopLabelSimd]
    rw [show f' + 2 = (f' + 1) + 1 by omega]; unfold runSimdObsAux; simp only [stepSimdObs, heq0, Bool.false_eq_true, ↓reduceIte, Option.getD, BlockTypeSimd.arity]
    rw [show f' + 1 = f' + 1 by rfl]; unfold runSimdObsAux; simp only [stepSimdObs, List.take_zero, List.nil_append, Nat.not_lt_zero, ↓reduceIte]
    have ho' : ∀ ev ∈ ([WasmSimdObsEvent.branch false].reverse ++ revObs),
        DotSimdObsSafe a_ptr.toNat b_ptr.toNat a.length ev := by
      intro ev hev
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.mem_cons] at hev
      rcases hev with rfl | hp
      · trivial
      · exact hobs ev hp
    obtain ⟨fc, fo, hrun, hsimd, htot, hsafe⟩ := hTailPhase 0#64 _ _ f' hacc0 (by omega) ho'
    refine ⟨fc, fo, hrun, ?_, ?_, hsafe⟩
    · simp only [hge2, ↓reduceIte, hsimd]; cases cost; simp [WasmSimdCostVec.add]
    · have hskipTot : ((cost.add { alu := 1 }).add { branch := 1 }).total = cost.total + 2 := by
        cases cost; simp [WasmSimdCostVec.add, WasmSimdCostVec.total]; omega
      omega

/-- Loop-invariant induction for `dotSimdMod`'s 2-wide vector loop over `remPairs` pairs. -/
private theorem dotSimd_vec_loop_ind
    (mem : WasmMem) (a_ptr b_ptr : BitVec 32) (a b : List Nat)
    (hin : DotU16Input mem a_ptr b_ptr a b)
    (blockFrame funcFrame : LabelFrameSimd)
    (hblk : blockFrame.kind = .block ∧ blockFrame.arity = 0)
    (hfunc : funcFrame =
      { kind := .func, arity := 1, resultArity := 1, vals := [],
        rest := [ .local_get 3, .if_ .empty dotSimdReduceBody none
                , .local_get 3, .local_get 2, .i32_lt_u, .if_ .empty dotSimdTailBody none
                , .local_get 5 ] }) :
    ∀ (remPairs i : Nat), i + 2 * remPairs = 2 * (a.length / 2) →
      ∀ (off : BitVec 32) (s0 s1 : BitVec 64),
      s0 + s1 = BitVec.ofNat 64 (dotProductU16Spec (a.take i) (b.take i)) →
      ∀ (cost : WasmSimdCostVec) (revObs : List WasmSimdObsEvent) (fuel : Nat),
      39 * remPairs + 38 ≤ fuel →
      (∀ ev ∈ revObs, DotSimdObsSafe a_ptr.toNat b_ptr.toNat a.length ev) →
      let locs : Array ValSimd := #[.i32 a_ptr, .i32 b_ptr, .i32 (BitVec.ofNat 32 a.length),
                                    .i32 (BitVec.ofNat 32 i), .i32 off, .i64 0#64, .v128 (mkI64x2 s0 s1)]
      let lf : LabelFrameSimd := { kind := .loop dotSimdVecBody, arity := 0, resultArity := 0,
                                   vals := [], rest := dotSimdVecBody }
      let st : ExecStateSimd :=
        { mem := mem, cost := cost,
          frames := [{ locals := locs, resultArity := 1, labels := [lf, blockFrame, funcFrame] }] }
      ∃ finalCost finalObs,
        runSimdObsAux dotSimdMod fuel st revObs =
          .ok [.i64 (BitVec.ofNat 64 (dotProductU16Spec a b))] mem finalCost finalObs ∧
        finalCost.simd = cost.simd + 6 * remPairs + (if a.length ≥ 2 then 2 else 0) ∧
        finalCost.total ≤ cost.total + 40 * remPairs + 38 ∧
        (∀ ev ∈ finalObs, DotSimdObsSafe a_ptr.toNat b_ptr.toNat a.length ev) := by
  intro remPairs
  induction remPairs with
  | zero =>
    intro i hrem off s0 s1 hsumLanes cost revObs fuel hfuel hobs
    have hiEven : i = 2 * (a.length / 2) := by omega
    have hn32 : a.length < 2 ^ 32 := by have := hin.aAddrBound; omega
    have hsub : BitVec.ofNat 32 a.length - BitVec.ofNat 32 i = BitVec.ofNat 32 (a.length - i) :=
      bv32_sub_ofNat a.length i (by omega) hn32
    have hlt2 : (BitVec.ofNat 32 (a.length - i)).toNat < (2#32 : BitVec 32).toNat := by
      rw [bv32_ofNat_toNat (a.length - i) (by omega)]; simp; omega
    obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 6 := ⟨fuel - 6, by omega⟩
    dsimp only
    rw [show f' + 6 = (f' + 5) + 1 by omega]; unfold runSimdObsAux; simp only [stepSimdObs, dotSimdVecBody, arr7_get2, updateTopLabelSimd]
    rw [show f' + 5 = (f' + 4) + 1 by omega]; unfold runSimdObsAux; simp only [stepSimdObs, arr7_get3, updateTopLabelSimd]
    rw [show f' + 4 = (f' + 3) + 1 by omega]; unfold runSimdObsAux; simp only [stepSimdObs, updateTopLabelSimd, hsub]
    rw [show f' + 3 = (f' + 2) + 1 by omega]; unfold runSimdObsAux; simp only [stepSimdObs, updateTopLabelSimd]
    rw [show f' + 2 = (f' + 1) + 1 by omega]; unfold runSimdObsAux; simp only [stepSimdObs, updateTopLabelSimd, boolToI32Simd, decide_eq_true hlt2, ↓reduceIte]
    rw [show f' + 1 = f' + 1 by rfl]; unfold runSimdObsAux
    simp only [stepSimdObs, bv32_one_bne_zero, ↓reduceIte, execBranchSimd, List.getElem?_cons_succ, List.getElem?_cons_zero,
               hblk.1, hblk.2, Nat.not_lt_zero, List.take_zero, List.drop_succ_cons,
               List.drop_zero, List.nil_append, hfunc]
    have hobs' : ∀ ev ∈ ([WasmSimdObsEvent.branch true, WasmSimdObsEvent.br 1].reverse ++ revObs),
        DotSimdObsSafe a_ptr.toNat b_ptr.toNat a.length ev := by
      intro ev hev
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.mem_cons] at hev
      rcases hev with rfl | rfl | hp
      · trivial
      · trivial
      · exact hobs ev hp
    obtain ⟨fc, fo, hrun, hsimd, htot, hsafe⟩ :=
      dotSimd_post_loop mem a_ptr b_ptr a b hin i hiEven off s0 s1 hsumLanes _ _ f' (by omega) hobs'
    refine ⟨fc, fo, hrun, ?_, ?_, hsafe⟩
    · simp only [hsimd, Nat.mul_zero, Nat.add_zero]; cases cost; simp [WasmSimdCostVec.add]
    · have hexitTot : ((((((cost.add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add
          { alu := 1 }).add { branch := 1 }).total = cost.total + 6 := by
        cases cost; simp [WasmSimdCostVec.add, WasmSimdCostVec.total]; omega
      omega
  | succ rem' ih =>
    intro i hrem off s0 s1 hsumLanes cost revObs fuel hfuel hobs
    have hi : i + 1 < a.length := by omega
    have hiB : i + 1 < b.length := by rw [← hin.lenEq]; exact hi
    obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 39 := ⟨fuel - 39, by omega⟩
    dsimp only
    rw [dotSimd_vec_iter_step dotSimdMod mem a_ptr b_ptr a b hin i hi off 0#64 s0 s1 cost [blockFrame, funcFrame] f' revObs]
    have hsumNext :
        (s0 + BitVec.ofNat 64 (a[i]'(by omega)) * BitVec.ofNat 64 (b[i]'(by rw [← hin.lenEq]; omega))) +
        (s1 + BitVec.ofNat 64 (a[i + 1]'hi) * BitVec.ofNat 64 (b[i + 1]'hiB)) =
        BitVec.ofNat 64 (dotProductU16Spec (a.take (i + 2)) (b.take (i + 2))) := by
      have hreassoc :
          (s0 + BitVec.ofNat 64 (a[i]'(by omega)) * BitVec.ofNat 64 (b[i]'(by rw [← hin.lenEq]; omega))) +
          (s1 + BitVec.ofNat 64 (a[i + 1]'hi) * BitVec.ofNat 64 (b[i + 1]'hiB)) =
          (s0 + s1) + BitVec.ofNat 64 (a[i]'(by omega)) * BitVec.ofNat 64 (b[i]'(by rw [← hin.lenEq]; omega)) +
                      BitVec.ofNat 64 (a[i + 1]'hi) * BitVec.ofNat 64 (b[i + 1]'hiB) := by
        bv_omega
      rw [hreassoc, hsumLanes, bv64_mul_ofNat, bv64_mul_ofNat, bv64_add_ofNat, bv64_add_ofNat,
          dotProductU16Spec_take_add_two a b i hi hiB]
    have hobs' : ∀ ev ∈ ([ WasmSimdObsEvent.branch false
                         , WasmSimdObsEvent.memLoad (a_ptr.toNat + 2 * i) 2
                         , WasmSimdObsEvent.memLoad (a_ptr.toNat + 2 * i + 2) 2
                         , WasmSimdObsEvent.memLoad (b_ptr.toNat + 2 * i) 2
                         , WasmSimdObsEvent.memLoad (b_ptr.toNat + 2 * i + 2) 2
                         , WasmSimdObsEvent.br 0 ].reverse ++ revObs),
        DotSimdObsSafe a_ptr.toNat b_ptr.toNat a.length ev := by
      apply list_all_append _ hobs
      apply list_all_rev
      intro ev hev
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl
      · trivial
      · left; exact ⟨Nat.le_add_right _ _, by omega⟩
      · left; exact ⟨by omega, by omega⟩
      · right; exact ⟨Nat.le_add_right _ _, by omega⟩
      · right; exact ⟨by omega, by omega⟩
      · trivial
    obtain ⟨fc, fo, hrun, hsimd, htot, hsafe⟩ :=
      ih (i + 2) (by omega) (BitVec.ofNat 32 (2 * i)) _ _ hsumNext (cost.add dotSimdVecStepCost) _ f' (by omega) hobs'
    refine ⟨fc, fo, hrun, ?_, ?_, hsafe⟩
    · have hsimdStep : (cost.add dotSimdVecStepCost).simd = cost.simd + 6 := by
        cases cost; simp [WasmSimdCostVec.add, dotSimdVecStepCost]
      omega
    · have htotStep : (cost.add dotSimdVecStepCost).total = cost.total + 40 := by
        cases cost; simp [WasmSimdCostVec.add, WasmSimdCostVec.total, dotSimdVecStepCost]; omega
      omega

/-- Top-level total correctness theorem for vector `dotSimdMod` (`wasm_simd128`):
    for EVERY valid `U16` input of ANY length `n` (zero, odd, even, maximal `65535`)
    within linear memory bounds, `dotSimdMod` halts cleanly returning the EXACT
    mathematical `dotProductU16Spec a b`, fits strictly in `U64`, incurs ZERO OOB
    accesses past `2 * n` bytes, executes exact `cost.simd = 6 * (n / 2) + (if n ≥ 2 then 2 else 0)`,
    and satisfies `cost.total ≤ 40 * (n / 2) + 40`. -/
theorem dotSimd_total_correct
    (mem : WasmMem) (a_ptr b_ptr : BitVec 32) (a b : List Nat)
    (hin : DotU16Input mem a_ptr b_ptr a b)
    (fuel : Nat) (hfuel : dotSimdFuel a.length ≤ fuel) :
    ∃ cost obs,
      execSimdModuleObs dotSimdMod "dot_u16"
        [.i32 a_ptr, .i32 b_ptr, .i32 (BitVec.ofNat 32 a.length)] mem fuel =
        .ok [.i64 (BitVec.ofNat 64 (dotProductU16Spec a b))] mem cost obs ∧
      dotProductU16Spec a b < U64_BOUND ∧
      cost.simd = 6 * (a.length / 2) + (if a.length ≥ 2 then 2 else 0) ∧
      cost.total ≤ 40 * (a.length / 2) + 40 ∧
      (∀ ev ∈ obs, DotSimdObsSafe a_ptr.toNat b_ptr.toNat a.length ev) := by
  have hfit : dotProductU16Spec a b < U64_BOUND := by
    apply dotProductU16_fits_u64 a b hin.aU16 hin.bU16
    have := hin.aAddrBound
    unfold DOT_U16_MAX_LEN; omega
  unfold execSimdModuleObs
  have hfind : findExportedFuncSimd dotSimdMod "dot_u16" = some 0 := rfl
  have hinit : initExecStateSimd dotSimdMod 0 [.i32 a_ptr, .i32 b_ptr, .i32 (BitVec.ofNat 32 a.length)] mem =
      some { mem := mem, cost := WasmSimdCostVec.zero,
             frames := [{ locals := #[.i32 a_ptr, .i32 b_ptr, .i32 (BitVec.ofNat 32 a.length), .i32 0#32, .i32 0#32, .i64 0#64, .v128 0#128],
                          resultArity := 1,
                          labels := [{ kind := .func, arity := 1, resultArity := 1, vals := [],
                                       rest := [ .block .empty [ .loop .empty dotSimdVecBody ]
                                               , .local_get 3, .if_ .empty dotSimdReduceBody none
                                               , .local_get 3, .local_get 2, .i32_lt_u, .if_ .empty dotSimdTailBody none
                                               , .local_get 5 ] }] }] } := rfl
  rw [hfind]; dsimp only; rw [hinit]
  dsimp only [runSimdObs]
  unfold dotSimdFuel at hfuel
  obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 2 := ⟨fuel - 2, by omega⟩
  rw [show f' + 2 = (f' + 1) + 1 by omega]; unfold runSimdObsAux; simp only [stepSimdObs, BlockTypeSimd.arity]
  rw [show f' + 1 = f' + 1 by rfl]; unfold runSimdObsAux; simp only [stepSimdObs, BlockTypeSimd.arity]
  let blkFr : LabelFrameSimd := { kind := .block, arity := 0, resultArity := 0, vals := [], rest := [] }
  let fnFr : LabelFrameSimd :=
    { kind := .func, arity := 1, resultArity := 1, vals := [],
      rest := [ .local_get 3, .if_ .empty dotSimdReduceBody none
              , .local_get 3, .local_get 2, .i32_lt_u, .if_ .empty dotSimdTailBody none
              , .local_get 5 ] }
  obtain ⟨fc, fo, hrun, hsimd, htot, hsafe⟩ :=
    dotSimd_vec_loop_ind mem a_ptr b_ptr a b hin blkFr fnFr ⟨rfl, rfl⟩ rfl
      (a.length / 2) 0 (by omega) 0#32 0#64 0#64 (by rfl)
      ((WasmSimdCostVec.zero.add { branch := 1 }).add { branch := 1 }) [] f' (by omega)
      (by intro ev hev; simp at hev)
  have hzero32 : BitVec.ofNat 32 0 = 0#32 := rfl
  rw [hzero32, ← mkI64x2_zero] at hrun
  refine ⟨fc, fo, ?_, hfit, ?_, ?_, hsafe⟩
  · simpa [blkFr, fnFr] using hrun
  · have hinitSimd : ((WasmSimdCostVec.zero.add { branch := 1 }).add { branch := 1 }).simd = 0 := rfl
    omega
  · have hinitTot : ((WasmSimdCostVec.zero.add { branch := 1 }).add { branch := 1 }).total = 2 := rfl
    omega

/-- Non-vacuity / vector hotpath theorem (`dotSimd_executes_simd_hotpath`):
    For EVERY valid input of length `n ≥ 2`, `dotSimdMod` genuinely executes the
    2-wide SIMD vector path and incurs strictly positive SIMD cost (`cost.simd ≥ 8 > 0`). -/
theorem dotSimd_executes_simd_hotpath
    (mem : WasmMem) (a_ptr b_ptr : BitVec 32) (a b : List Nat)
    (hin : DotU16Input mem a_ptr b_ptr a b)
    (hge2 : a.length ≥ 2)
    (fuel : Nat) (hfuel : dotSimdFuel a.length ≤ fuel) :
    ∃ cost obs,
      execSimdModuleObs dotSimdMod "dot_u16"
        [.i32 a_ptr, .i32 b_ptr, .i32 (BitVec.ofNat 32 a.length)] mem fuel =
        .ok [.i64 (BitVec.ofNat 64 (dotProductU16Spec a b))] mem cost obs ∧
      cost.simd ≥ 8 ∧
      cost.simd > 0 := by
  obtain ⟨cost, obs, hrun, _, hsimd, _, _⟩ :=
    dotSimd_total_correct mem a_ptr b_ptr a b hin fuel hfuel
  refine ⟨cost, obs, hrun, ?_, ?_⟩ <;> (simp only [hge2, ↓reduceIte] at hsimd; omega)

/-! ## 7. Exact Equivalence Between `dotSimdMod` and `dotScalarMod` -/

/-- Exact functional and memory equivalence (`dotSimd_equiv_dotScalar`):
    On EVERY valid `U16` input of ANY length `n`, `dotSimdMod` and `dotScalarMod`
    halt cleanly with identical return values and identical linear memory. -/
theorem dotSimd_equiv_dotScalar
    (mem : WasmMem) (a_ptr b_ptr : BitVec 32) (a b : List Nat)
    (hin : DotU16Input mem a_ptr b_ptr a b)
    (fuel : Nat) (hfuel : max (dotScalarFuel a.length) (dotSimdFuel a.length) ≤ fuel) :
    ∃ valsScalar memScalar costScalar costSimd,
      execModule dotScalarMod "dot_u16"
        [.i32 a_ptr, .i32 b_ptr, .i32 (BitVec.ofNat 32 a.length)] mem fuel =
        .ok valsScalar memScalar costScalar ∧
      execSimdModule dotSimdMod "dot_u16"
        [.i32 a_ptr, .i32 b_ptr, .i32 (BitVec.ofNat 32 a.length)] mem fuel =
        .ok (valsScalar.map ValSimd.ofScalar) memScalar costSimd := by
  have hfs : dotScalarFuel a.length ≤ fuel := Nat.le_trans (Nat.le_max_left _ _) hfuel
  have hfv : dotSimdFuel a.length ≤ fuel := Nat.le_trans (Nat.le_max_right _ _) hfuel
  obtain ⟨cs, os, hscal, _, _, _⟩ := dotScalar_total_correct mem a_ptr b_ptr a b hin fuel hfs
  obtain ⟨cv, ov, hsimd, _, _, _, _⟩ := dotSimd_total_correct mem a_ptr b_ptr a b hin fuel hfv
  refine ⟨[.i64 (BitVec.ofNat 64 (dotProductU16Spec a b))], mem, cs, cv, ?_, ?_⟩
  · unfold execModule; rw [hscal]; rfl
  · unfold execSimdModule; rw [hsimd]; rfl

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

/-- Negative refutation 1 (`neg_dotSimd_rejected_by_scalar_profile`):
    The scalar `wasm_int` decoder strictly REJECTS the exact canonical binary
    bytes of `dotSimdMod` with `.error .simdForbidden` (hitting the `v128` local
    type byte `0x7B` in the code section). -/
theorem neg_dotSimd_rejected_by_scalar_profile :
    WrelaTargets.Isa.Wasm.decodeModule (WrelaTargets.Isa.WasmSimd.encodeSimdModule dotSimdMod) =
      .error .simdForbidden := by
  have hexpLen : (encodeVec encodeExport dotSimdMod.exports).length < 2 ^ 32 := by
    simp only [dotSimdMod, encodeVec, encodeExport, encodeName, encodeU32Leb, encodeU32LebGo,
               List.flatMap_cons, List.flatMap_nil, List.length_append, List.length_cons,
               List.length_nil, string_utf8_len]
    decide
  have hdecExp : decodeVec decodeExport (encodeVec encodeExport dotSimdMod.exports) =
      .ok (dotSimdMod.exports, []) := by
    unfold decodeVec encodeVec
    simp only [dotSimdMod, List.length_cons, List.length_nil, List.flatMap_cons, List.flatMap_nil,
               List.append_nil]
    rw [decodeU32Leb_encodeU32Leb 2 (by decide)]
    simp only [bind, Except.bind, decodeVecN]
    rw [decodeExport_encodeExport_dot _ (by rw [string_utf8_len]; decide) (by decide)]
    dsimp only
    have h2 := decodeExport_encodeExport_dot { name := "dot_u16", desc := .func 0 }
      (by rw [string_utf8_len]; decide) (by decide) []
    rw [List.append_nil] at h2
    rw [h2]; rfl
  have hcodeRej :
      decodeSections 2 7
        ({ types := [{ params := [.i32, .i32, .i32], results := [.i64] }], funcs := [0],
           memory := some { minPages := 4, maxPages := 4 }, exports := dotSimdMod.exports, codes := [] } : WasmModule)
        (encodeCodeSecSimd dotSimdMod) = .error .simdForbidden := by
    have hbodyLen : (encodeFuncBodySimdPayload dotSimdFuncBody).length < 2 ^ 32 := by
      have := dotSimdBody_len_lt1000; omega
    have hsecLen : (encodeVec encodeFuncBodySimd [dotSimdFuncBody]).length < 2 ^ 32 := by
      simp only [encodeVec, encodeFuncBodySimd, List.flatMap_cons, List.flatMap_nil,
                 List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
      have h1 := encodeU32Leb_len_le5 1
      have h2 := encodeU32Leb_len_le5 (encodeFuncBodySimdPayload dotSimdFuncBody).length
      have h3 := dotSimdBody_len_lt1000
      omega
    unfold encodeCodeSecSimd encodeSection
    simp only [dotSimdMod, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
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
    unfold encodeFuncBodySimdPayload dotSimdFuncBody
    have hlocBytes : encodeVec encodeLocalDeclSimd
        [{ count := 2, ty := ValTypeSimd.i32 }, { count := 1, ty := ValTypeSimd.i64 },
         { count := 1, ty := ValTypeSimd.v128 }] = [3, 2, 0x7F, 1, 0x7E, 1, 0x7B] := rfl
    rw [hlocBytes]
    have hvt127 : ∀ r, decodeValType (127 :: r) = .ok (.i32, r) := fun _ => rfl
    have hvt126 : ∀ r, decodeValType (126 :: r) = .ok (.i64, r) := fun _ => rfl
    have hvt123 : ∀ r, decodeValType (123 :: r) = .error .simdForbidden := fun _ => rfl
    have hrej : ∀ tail : List UInt8,
        decodeVec decodeLocalDecl ([3, 2, 0x7F, 1, 0x7E, 1, 0x7B] ++ tail) = .error .simdForbidden := by
      intro tail
      simp only [List.cons_append, List.nil_append, decodeVec]
      rw [decodeU32Leb_byte 3 3 rfl (by decide)]
      dsimp only [bind, Except.bind, pure, Except.pure, decodeVecN, decodeLocalDecl]
      rw [decodeU32Leb_byte 2 2 rfl (by decide)]
      dsimp only [bind, Except.bind, pure, Except.pure]
      rw [hvt127]
      dsimp only [bind, Except.bind, pure, Except.pure]
      rw [decodeU32Leb_byte 1 1 rfl (by decide)]
      dsimp only [bind, Except.bind, pure, Except.pure]
      rw [hvt126]
      dsimp only [bind, Except.bind, pure, Except.pure]
      rw [decodeU32Leb_byte 1 1 rfl (by decide)]
      dsimp only [bind, Except.bind, pure, Except.pure]
      rw [hvt123]
    simp only [List.append_assoc]
    rw [hrej]; rfl
  unfold WrelaTargets.Isa.Wasm.decodeModule WrelaTargets.Isa.WasmSimd.encodeSimdModule
  have hprefix :
      WASM_MAGIC ++ WASM_VERSION ++ encodeTypeSecSimd dotSimdMod ++ encodeFuncSecSimd dotSimdMod ++
      encodeMemSecSimd dotSimdMod ++ encodeExportSecSimd dotSimdMod ++ encodeCodeSecSimd dotSimdMod =
      WASM_MAGIC ++ WASM_VERSION ++
        (encodeTypeSecSimd dotSimdMod ++ encodeFuncSecSimd dotSimdMod ++ encodeMemSecSimd dotSimdMod ++
         (7 :: encodeU32Leb (encodeVec encodeExport dotSimdMod.exports).length ++
           (encodeVec encodeExport dotSimdMod.exports ++ encodeCodeSecSimd dotSimdMod))) := by
    simp only [encodeExportSecSimd, encodeSection, dotSimdMod, List.isEmpty_cons, Bool.false_eq_true,
               ↓reduceIte, List.append_assoc, List.cons_append, List.nil_append]
  rw [hprefix]
  have hlen8 : ¬ ((WASM_MAGIC ++ WASM_VERSION ++
      (encodeTypeSecSimd dotSimdMod ++ encodeFuncSecSimd dotSimdMod ++ encodeMemSecSimd dotSimdMod ++
       (7 :: encodeU32Leb (encodeVec encodeExport dotSimdMod.exports).length ++
         (encodeVec encodeExport dotSimdMod.exports ++ encodeCodeSecSimd dotSimdMod)))).length < 8) := by
    simp only [WASM_MAGIC, WASM_VERSION, List.length_append, List.length_cons, List.length_nil]
    omega
  simp only [↓reduceIte, WASM_MAGIC, WASM_VERSION, List.append_assoc,
             List.cons_append, List.nil_append, List.take_succ_cons, List.take_zero,
             List.drop_succ_cons, List.drop_zero, bne_self_eq_false, Bool.false_eq_true]
  -- Step through sections 1, 3, 5 in one clean shot
  have htakeApp : ∀ (xs rest : List UInt8), takeExact xs.length (xs ++ rest) = .ok (xs, rest) := by
    intro xs rest; unfold takeExact; simp [Nat.not_lt_of_ge (Nat.le_add_right _ _)]
  have hvt127 : ∀ r, decodeValType (127 :: r) = .ok (.i32, r) := fun _ => rfl
  have hvt126 : ∀ r, decodeValType (126 :: r) = .ok (.i64, r) := fun _ => rfl
  have hft96 : ∀ r, decodeFuncType (96 :: r) =
      (do let (ps, r1) ← decodeVec decodeValType r; let (rs, r2) ← decodeVec decodeValType r1; pure ({ params := ps, results := rs }, r2)) :=
    fun _ => rfl
  have hml1 : ∀ r, decodeMemLimits (1 :: r) =
      (do let (mn, r1) ← decodeU32Leb r; let (mx, r2) ← decodeU32Leb r1; pure ({ minPages := mn, maxPages := mx }, r2)) :=
    fun _ => rfl
  have hdecType : decodeVec decodeFuncType [1, 96, 3, 127, 127, 127, 1, 126] =
      .ok ([{ params := [.i32, .i32, .i32], results := [.i64] }], []) := by
    unfold decodeVec
    rw [decodeU32Leb_byte 1 1 rfl (by decide)]
    dsimp only [bind, Except.bind, pure, Except.pure, decodeVecN]
    rw [hft96]
    dsimp only [bind, Except.bind, pure, Except.pure, decodeVec]
    rw [decodeU32Leb_byte 3 3 rfl (by decide)]
    dsimp only [bind, Except.bind, pure, Except.pure, decodeVecN]
    rw [hvt127]; dsimp only [bind, Except.bind, pure, Except.pure]
    rw [hvt127]; dsimp only [bind, Except.bind, pure, Except.pure]
    rw [hvt127]; dsimp only [bind, Except.bind, pure, Except.pure]
    rw [decodeU32Leb_byte 1 1 rfl (by decide)]
    dsimp only [bind, Except.bind, pure, Except.pure, decodeVecN]
    rw [hvt126]
  have hdecFunc : decodeVec decodeU32Leb [1, 0] = .ok ([0], []) := by
    unfold decodeVec
    rw [decodeU32Leb_byte 1 1 rfl (by decide)]
    dsimp only [bind, Except.bind, pure, Except.pure, decodeVecN]
    rw [decodeU32Leb_byte 0 0 rfl (by decide)]
  have hdecMem : decodeVec decodeMemLimits [1, 1, 4, 4] = .ok ([{ minPages := 4, maxPages := 4 }], []) := by
    unfold decodeVec
    rw [decodeU32Leb_byte 1 1 rfl (by decide)]
    dsimp only [bind, Except.bind, pure, Except.pure, decodeVecN]
    rw [hml1]; dsimp only [bind, Except.bind, pure, Except.pure]
    rw [decodeU32Leb_byte 4 4 rfl (by decide)]
    dsimp only [bind, Except.bind, pure, Except.pure]
    rw [decodeU32Leb_byte 4 4 rfl (by decide)]
  have h135 :
      ∀ tail,
        decodeSections 6 0 ({ types := [], funcs := [], memory := none, exports := [], codes := [] } : WasmModule)
          (encodeTypeSecSimd dotSimdMod ++ encodeFuncSecSimd dotSimdMod ++ encodeMemSecSimd dotSimdMod ++ tail) =
        decodeSections 3 5
          ({ types := [{ params := [.i32, .i32, .i32], results := [.i64] }], funcs := [0],
             memory := some { minPages := 4, maxPages := 4 }, exports := [], codes := [] } : WasmModule) tail := by
    intro tail
    have heq1 : encodeTypeSecSimd dotSimdMod ++ encodeFuncSecSimd dotSimdMod ++ encodeMemSecSimd dotSimdMod ++ tail =
        (1 :: 8 :: ([1, 96, 3, 127, 127, 127, 1, 126] ++
        (3 :: 2 :: ([1, 0] ++ (5 :: 4 :: ([1, 1, 4, 4] ++ tail)))))) := rfl
    rw [heq1]
    rw [decodeSections_type0 5]
    rw [decodeU32Leb_byte 8 8 rfl (by decide)]
    dsimp only [bind, Except.bind]
    have ht8 : takeExact 8 ([1, 96, 3, 127, 127, 127, 1, 126] ++
        (3 :: 2 :: ([1, 0] ++ (5 :: 4 :: ([1, 1, 4, 4] ++ tail))))) =
        .ok ([1, 96, 3, 127, 127, 127, 1, 126], 3 :: 2 :: ([1, 0] ++ (5 :: 4 :: ([1, 1, 4, 4] ++ tail)))) :=
      htakeApp [1, 96, 3, 127, 127, 127, 1, 126] _
    rw [ht8]; dsimp only [bind, Except.bind]
    rw [hdecType]; dsimp only [bind, Except.bind, List.isEmpty_nil, Bool.not_true]
    rw [decodeSections_func1 4]
    rw [decodeU32Leb_byte 2 2 rfl (by decide)]
    dsimp only [bind, Except.bind]
    have ht2 : takeExact 2 ([1, 0] ++ (5 :: 4 :: ([1, 1, 4, 4] ++ tail))) =
        .ok ([1, 0], 5 :: 4 :: ([1, 1, 4, 4] ++ tail)) := htakeApp [1, 0] _
    rw [ht2]; dsimp only [bind, Except.bind]
    rw [hdecFunc]; dsimp only [bind, Except.bind, List.isEmpty_nil, Bool.not_true]
    rw [decodeSections_mem3 3]
    rw [decodeU32Leb_byte 4 4 rfl (by decide)]
    dsimp only [bind, Except.bind]
    have ht4 : takeExact 4 ([1, 1, 4, 4] ++ tail) = .ok ([1, 1, 4, 4], tail) := htakeApp [1, 1, 4, 4] _
    rw [ht4]; dsimp only [bind, Except.bind]
    rw [hdecMem]; rfl
  rw [show encodeTypeSecSimd dotSimdMod ++ (encodeFuncSecSimd dotSimdMod ++ (encodeMemSecSimd dotSimdMod ++
      (7 :: (encodeU32Leb (encodeVec encodeExport dotSimdMod.exports).length ++
        (encodeVec encodeExport dotSimdMod.exports ++ encodeCodeSecSimd dotSimdMod))))) =
      encodeTypeSecSimd dotSimdMod ++ encodeFuncSecSimd dotSimdMod ++ encodeMemSecSimd dotSimdMod ++
      (7 :: (encodeU32Leb (encodeVec encodeExport dotSimdMod.exports).length ++
        (encodeVec encodeExport dotSimdMod.exports ++ encodeCodeSecSimd dotSimdMod))) by
    simp only [List.append_assoc]]
  rw [h135]
  -- Step through section 7 (export) using `hdecExp`, then apply `hcodeRej`
  unfold decodeSections
  simp only [show ¬ ((7 : UInt8).toNat ≤ 5) by decide, ↓reduceIte]
  rw [decodeU32Leb_encodeU32Leb _ hexpLen]
  have htakeExp :
      takeExact (encodeVec encodeExport dotSimdMod.exports).length
        (encodeVec encodeExport dotSimdMod.exports ++ encodeCodeSecSimd dotSimdMod) =
      .ok (encodeVec encodeExport dotSimdMod.exports, encodeCodeSecSimd dotSimdMod) := by
    unfold takeExact
    simp [Nat.not_lt_of_ge (Nat.le_add_right _ _)]
  simp only [bind, Except.bind, htakeExp, hdecExp, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  exact hcodeRej

/-- Buggy SIMD dot-product module whose horizontal reduction drops lane 1
    (extracts only lane 0 instead of summing lane 0 + lane 1). -/
def dotSimdBuggyReduceMod : WasmSimdModule :=
  { types   := [{ params := [.i32, .i32, .i32], results := [.i64] }]
    funcs   := [0]
    memory  := some { minPages := 4, maxPages := 4 }
    exports := [ { name := "memory", desc := .mem 0 }
               , { name := "dot_u16", desc := .func 0 } ]
    codes   := [{ locals := [ { count := 2, ty := .i32 }
                            , { count := 1, ty := .i64 }
                            , { count := 1, ty := .v128 } ]
                  body   := [ .block .empty [ .loop .empty dotSimdVecBody ]
                            , .local_get 3
                            , .if_ .empty [ .local_get 6, .i64x2_extract_lane 0, .local_set 5 ] none
                            , .local_get 3
                            , .local_get 2
                            , .i32_lt_u
                            , .if_ .empty dotSimdTailBody none
                            , .local_get 5 ] }] }

/-- Concrete memory holding `a = [1, 3]` at offset 0 and `b = [2, 5]` at offset 16. -/
private def negDotTestMem : WasmMem :=
  { pages := 1
    bytes := #[1, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
               2, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }

/-- Negative refutation 2 (`neg_wrong_reduction_fails_spec`):
    `dotSimdBuggyReduceMod` (which drops lane 1 during horizontal reduction)
    validates cleanly under `wasm_simd128` yet returns `2` instead of the exact
    `dotProductU16Spec [1, 3] [2, 5] = 17` on a concrete valid `DotU16Input`. -/
theorem neg_wrong_reduction_fails_spec :
    validateSimdModule dotSimdBuggyReduceMod = .ok { mod := dotSimdBuggyReduceMod } ∧
    DotU16Input negDotTestMem 0#32 16#32 [1, 3] [2, 5] ∧
    (∃ cost,
      execSimdModule dotSimdBuggyReduceMod "dot_u16" [.i32 0#32, .i32 16#32, .i32 2#32] negDotTestMem 200 =
        .ok [.i64 2#64] negDotTestMem cost) ∧
    (2#64 : BitVec 64) ≠ BitVec.ofNat 64 (dotProductU16Spec [1, 3] [2, 5]) := by
  have hinTest : DotU16Input negDotTestMem 0#32 16#32 [1, 3] [2, 5] := by
    refine ⟨rfl, ?_, ?_, ?_, ?_, by decide, by decide⟩
    · intro x hx; simp at hx; rcases hx with rfl | rfl <;> (unfold U16_BOUND; omega)
    · intro x hx; simp at hx; rcases hx with rfl | rfl <;> (unfold U16_BOUND; omega)
    · refine ⟨by decide, ?_⟩
      intro i hi
      match i with
      | 0 => rfl
      | 1 => rfl
      | _ + 2 => simp at hi; omega
    · refine ⟨by decide, ?_⟩
      intro i hi
      match i with
      | 0 => rfl
      | 1 => rfl
      | _ + 2 => simp at hi; omega
  refine ⟨?_, hinTest, ?_, by decide⟩
  · have hvec : validateInstrsSimd dotSimdBuggyReduceMod #[.i32, .i32, .i32, .i32, .i32, .i64, .v128]
        { vals := [],
          ctrls := [{ kind := .loop, endTypes := [], height := 0, unreachable := false },
                    { kind := .block, endTypes := [], height := 0, unreachable := false },
                    { kind := .func, endTypes := [.i64], height := 0, unreachable := false }] }
        dotSimdVecBody =
      .ok { vals := [],
            ctrls := [{ kind := .loop, endTypes := [], height := 0, unreachable := true },
                      { kind := .block, endTypes := [], height := 0, unreachable := false },
                      { kind := .func, endTypes := [.i64], height := 0, unreachable := false }] } := by
      unfold dotSimdVecBody
      repeat (rw [valInstrsSimd_step _ _ _ _ _ _ rfl])
      rfl
    have htail : validateInstrsSimd dotSimdBuggyReduceMod #[.i32, .i32, .i32, .i32, .i32, .i64, .v128]
        { vals := [],
          ctrls := [{ kind := .if_, endTypes := [], height := 0, unreachable := false },
                    { kind := .func, endTypes := [.i64], height := 0, unreachable := false }] }
        dotSimdTailBody =
      .ok { vals := [],
            ctrls := [{ kind := .if_, endTypes := [], height := 0, unreachable := false },
                      { kind := .func, endTypes := [.i64], height := 0, unreachable := false }] } := by
      unfold dotSimdTailBody
      repeat (rw [valInstrsSimd_step _ _ _ _ _ _ rfl])
      rfl
    let locs : Array ValTypeSimd := #[.i32, .i32, .i32, .i32, .i32, .i64, .v128]
    let st0 : ValStateSimd := { vals := [], ctrls := [{ kind := .func, endTypes := [.i64], height := 0, unreachable := false }] }
    have hblk : validateInstrSimd dotSimdBuggyReduceMod locs st0 (.block .empty [.loop .empty dotSimdVecBody]) = .ok st0 := by
      simp only [validateInstrSimd, validateInstrsSimd, ValStateSimd.pushCtrl, BlockTypeSimd.resultTypes,
                 List.length_nil, bind, Except.bind, pure, Except.pure, locs, st0]
      rw [hvec]; rfl
    have htailIf : validateInstrSimd dotSimdBuggyReduceMod locs (st0.pushVal (some .i32)) (.if_ .empty dotSimdTailBody none) = .ok st0 := by
      have hpop : (st0.pushVal (some .i32)).popValExpect (some .i32) = .ok (some .i32, st0) := rfl
      unfold validateInstrSimd
      rw [hpop]
      simp only [ValStateSimd.pushCtrl, BlockTypeSimd.resultTypes, List.length_nil,
                 bind, Except.bind, pure, Except.pure, locs, st0]
      rw [htail]; rfl
    have hbody :
        validateInstrsSimd dotSimdBuggyReduceMod locs st0
          [ .block .empty [ .loop .empty dotSimdVecBody ]
          , .local_get 3
          , .if_ .empty [ .local_get 6, .i64x2_extract_lane 0, .local_set 5 ] none
          , .local_get 3
          , .local_get 2
          , .i32_lt_u
          , .if_ .empty dotSimdTailBody none
          , .local_get 5 ] = .ok (st0.pushVal (some .i64)) := by
      rw [valInstrsSimd_step _ _ _ _ _ _ hblk]
      rw [valInstrsSimd_step _ _ _ _ _ _ (show validateInstrSimd dotSimdBuggyReduceMod locs st0 (.local_get 3) = .ok (st0.pushVal (some .i32)) from rfl)]
      rw [valInstrsSimd_step _ _ _ _ _ _ (show validateInstrSimd dotSimdBuggyReduceMod locs (st0.pushVal (some .i32)) (.if_ .empty [ .local_get 6, .i64x2_extract_lane 0, .local_set 5 ] none) = .ok st0 from rfl)]
      rw [valInstrsSimd_step _ _ _ _ _ _ (show validateInstrSimd dotSimdBuggyReduceMod locs st0 (.local_get 3) = .ok (st0.pushVal (some .i32)) from rfl)]
      rw [valInstrsSimd_step _ _ _ _ _ _ rfl]
      rw [valInstrsSimd_step _ _ _ _ _ _ (show validateInstrSimd dotSimdBuggyReduceMod locs _ .i32_lt_u = .ok (st0.pushVal (some .i32)) from rfl)]
      rw [valInstrsSimd_step _ _ _ _ _ _ htailIf]
      rw [valInstrsSimd_step _ _ _ _ _ _ (show validateInstrSimd dotSimdBuggyReduceMod locs st0 (.local_get 5) = .ok (st0.pushVal (some .i64)) from rfl)]
      rfl
    have hfn : validateFuncSimd dotSimdBuggyReduceMod 0
        { locals := [ { count := 2, ty := .i32 }, { count := 1, ty := .i64 }, { count := 1, ty := .v128 } ]
          body   := [ .block .empty [ .loop .empty dotSimdVecBody ]
                    , .local_get 3
                    , .if_ .empty [ .local_get 6, .i64x2_extract_lane 0, .local_set 5 ] none
                    , .local_get 3
                    , .local_get 2
                    , .i32_lt_u
                    , .if_ .empty dotSimdTailBody none
                    , .local_get 5 ] } = .ok () := by
      unfold validateFuncSimd
      have hty : dotSimdBuggyReduceMod.types[0]? = some { params := [.i32, .i32, .i32], results := [.i64] } := rfl
      rw [hty]; dsimp only
      have hloc : expandLocalTypesSimd [.i32, .i32, .i32]
          [ { count := 2, ty := .i32 }, { count := 1, ty := .i64 }, { count := 1, ty := .v128 } ] =
          .ok #[.i32, .i32, .i32, .i32, .i32, .i64, .v128] := rfl
      rw [hloc]; dsimp only [bind, Except.bind]
      rw [hbody]; rfl
    have hfl : validateFuncListSimd dotSimdBuggyReduceMod dotSimdBuggyReduceMod.funcs dotSimdBuggyReduceMod.codes = .ok () := by
      change (do let _ ← validateFuncSimd dotSimdBuggyReduceMod 0 _; pure ()) = .ok ()
      rw [hfn]; rfl
    exact validateSimdModule_ok_of_parts dotSimdBuggyReduceMod { minPages := 4, maxPages := 4 }
      rfl rfl rfl (by decide) (by decide) rfl rfl hfl
  · refine ⟨?_, ?_⟩
    rotate_left 1
    unfold execSimdModule execSimdModuleObs runSimdObs
    have hfind : findExportedFuncSimd dotSimdBuggyReduceMod "dot_u16" = some 0 := rfl
    rw [hfind]; dsimp only
    have hinit : initExecStateSimd dotSimdBuggyReduceMod 0 [.i32 0#32, .i32 16#32, .i32 2#32] negDotTestMem =
        some { mem := negDotTestMem, cost := WasmSimdCostVec.zero,
               frames := [{ locals := #[.i32 0#32, .i32 16#32, .i32 2#32, .i32 0#32, .i32 0#32, .i64 0#64, .v128 0#128],
                            resultArity := 1,
                            labels := [{ kind := .func, arity := 1, resultArity := 1, vals := [],
                                         rest := [ .block .empty [ .loop .empty dotSimdVecBody ]
                                                 , .local_get 3
                                                 , .if_ .empty [ .local_get 6, .i64x2_extract_lane 0, .local_set 5 ] none
                                                 , .local_get 3, .local_get 2, .i32_lt_u
                                                 , .if_ .empty dotSimdTailBody none
                                                 , .local_get 5 ] }] }] } := rfl
    rw [hinit]; dsimp only
    -- 2 steps: enter `block` and `loop`
    rw [show (200 : Nat) = 198 + 1 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, BlockTypeSimd.arity]
    rw [runSimdObsAux_succ]; simp only [stepSimdObs, BlockTypeSimd.arity]
    -- 1 vector iteration (39 steps) via `dotSimd_vec_iter_step` (zero kernel `2^128` reduction!)
    rw [show (198 : Nat) = 159 + 39 by rfl, mkI64x2_zero]
    rw [show (0#32 : BitVec 32) = BitVec.ofNat 32 0 from rfl]
    rw [show (2#32 : BitVec 32) = BitVec.ofNat 32 [1, 3].length from rfl]
    rw [dotSimd_vec_iter_step dotSimdBuggyReduceMod negDotTestMem 0#32 16#32 [1, 3] [2, 5] hinTest 0 (by decide)
          (BitVec.ofNat 32 0) 0#64 0#64 0#64 _ _ 159 _]
    -- 6 steps exit vector loop (`2 - 2 < 2`)
    have hc1 : decide ((BitVec.ofNat 32 [1, 3].length - BitVec.ofNat 32 (0 + 2)).toNat < (2#32).toNat) = true := by decide
    have hc2 : ((BitVec.ofNat 32 (0 + 2)) != 0#32) = true := by decide
    have hc3 : decide ((BitVec.ofNat 32 (0 + 2)).toNat < (BitVec.ofNat 32 [1, 3].length).toNat) = false := by decide
    have h2v : (0#64 + BitVec.ofNat 64 ([1, 3][0]'(by decide)) * BitVec.ofNat 64 ([2, 5][0]'(by decide))) = 2#64 := by decide
    rw [show (159 : Nat) = 158 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, dotSimdVecBody, arr7_get2, updateTopLabelSimd]
    rw [show (158 : Nat) = 157 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, arr7_get3, updateTopLabelSimd]
    rw [show (157 : Nat) = 156 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
    rw [show (156 : Nat) = 155 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
    rw [show (155 : Nat) = 154 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd, boolToI32Simd, hc1, ↓reduceIte]
    rw [show (154 : Nat) = 153 + 1 by rfl, runSimdObsAux_succ]
    simp only [stepSimdObs, bv32_one_bne_zero, ↓reduceIte, execBranchSimd, List.getElem?_cons_succ, List.getElem?_cons_zero,
               Nat.not_lt_zero, List.take_zero, List.drop_succ_cons, List.drop_zero, List.nil_append]
    -- 6 steps buggy reduction (extracts ONLY lane 0 = `2#64`!)
    rw [show (153 : Nat) = 152 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, arr7_get3, updateTopLabelSimd]
    rw [show (152 : Nat) = 151 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, hc2, ↓reduceIte, BlockTypeSimd.arity]
    rw [show (151 : Nat) = 150 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, arr7_get6, updateTopLabelSimd]
    rw [show (150 : Nat) = 149 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, show (0 : Nat) < 2 by decide, ↓reduceIte, updateTopLabelSimd, extractLaneI64x2_mkI64x2_0, h2v]
    rw [show (149 : Nat) = 148 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, arr7_size, show (5 : Nat) < 7 by decide, ↓reduceIte, arr7_set5]
    rw [show (148 : Nat) = 147 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, List.take_zero, List.nil_append, Nat.not_lt_zero, ↓reduceIte]
    -- 7 steps skip tail (`2 < 2` false) + `local_get 5` + halt
    rw [show (147 : Nat) = 146 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, arr7_get3, updateTopLabelSimd]
    rw [show (146 : Nat) = 145 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, arr7_get2, updateTopLabelSimd]
    rw [show (145 : Nat) = 144 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd, boolToI32Simd, hc3, Bool.false_eq_true, ↓reduceIte]
    rw [show (144 : Nat) = 143 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, bv32_zero_bne_zero, Bool.false_eq_true, ↓reduceIte, Option.getD, BlockTypeSimd.arity]
    rw [show (143 : Nat) = 142 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, List.take_zero, List.nil_append, Nat.not_lt_zero, ↓reduceIte]
    rw [show (142 : Nat) = 141 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, arr7_get5, updateTopLabelSimd]
    rw [show (141 : Nat) = 140 + 1 by rfl, runSimdObsAux_succ]
    simp only [stepSimdObs, finishCallFrameSimd, List.length_cons, List.length_nil,
               Nat.not_lt_of_ge (Nat.le_refl 1), ↓reduceIte, List.take_succ_cons, List.take_zero,
               List.reverse_cons, List.reverse_nil, List.nil_append, eraseSimdObs]
    rfl

/-! ## 9. Private-ABI `handle_frame` SIMD Module (`dotSimdFrameMod`) Reusing `dotSimdVecBody` -/

/-- Private-ABI `handle_frame(mode, in_len) -> i32` function body for `dot_product_u16`
    under `wasm_simd128`. Reuses the EXACT `dotSimdVecBody`, `dotSimdReduceBody`, and
    `dotSimdTailBody` hot loop with zero duplication!
    Locals: 0=`mode`/`a_ptr`, 1=`in_len`/`b_ptr`, 2=`n`, 3=`i`, 4=`off`, 5=`acc`, 6=`vacc`. -/
def dotSimdFrameFuncBody : FuncBodySimd :=
  { locals := [ { count := 3, ty := .i32 }
              , { count := 1, ty := .i64 }
              , { count := 1, ty := .v128 } ]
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
      , .i32_const 0x002004#32
      , .local_set 0
      , .i32_const 0x002008#32
      , .local_get 2
      , .i32_const 1#32
      , .i32_shl
      , .i32_add
      , .local_set 1
      , .block .empty [.loop .empty dotSimdVecBody]
      , .local_get 3
      , .if_ .empty dotSimdReduceBody none
      , .local_get 3
      , .local_get 2
      , .i32_lt_u
      , .if_ .empty dotSimdTailBody none
      , .i32_const 0x104000#32
      , .local_get 5
      , .i64_store { align := 3, offset := 0 }
      , .i32_const 8#32 ] }

/-- Real binary-encodable `wasm_simd128` private-ABI module for `dot_product_u16`. -/
def dotSimdFrameMod : WasmSimdModule :=
  { types   := [{ params := [.i32, .i32], results := [.i32] }]
    funcs   := [0]
    memory  := some { minPages := 36, maxPages := 36 }
    exports := [ { name := "memory", desc := .mem 0 }
               , { name := "handle_frame", desc := .func 0 } ]
    codes   := [dotSimdFrameFuncBody] }

def dotSimdFrameBytes : List UInt8 := encodeSimdModule dotSimdFrameMod

private theorem len_encodeI32Leb_0 : (encodeI32Leb 0#32).length = 1 := rfl
private theorem len_encodeI32Leb_8 : (encodeI32Leb 8#32).length = 1 := rfl
private theorem len_encodeI32Leb_neg1 : (encodeI32Leb 0xFFFFFFFF#32).length = 1 := rfl
private theorem len_encodeI32Leb_neg2 : (encodeI32Leb 0xFFFFFFFE#32).length = 1 := rfl
private theorem len_encodeI32Leb_in0 : (encodeI32Leb 0x002000#32).length = 3 := rfl
private theorem len_encodeI32Leb_in4 : (encodeI32Leb 0x002004#32).length = 3 := rfl
private theorem len_encodeI32Leb_in8 : (encodeI32Leb 0x002008#32).length = 3 := rfl
private theorem len_encodeI32Leb_out0 : (encodeI32Leb 0x104000#32).length = 4 := rfl

private theorem dotSimdFrameBody_len_lt1000 : (encodeFuncBodySimdPayload dotSimdFrameFuncBody).length < 1000 := by
  have h5 := encodeU32Leb_len_le5
  simp only [dotSimdFrameFuncBody, dotSimdVecBody, dotSimdReduceBody, dotSimdTailBody,
             encodeFuncBodySimdPayload, encodeVec, encodeLocalDeclSimd, encodeInstrsSimd,
             encodeInstrSimd, encodeMemArg, List.flatMap_cons, List.flatMap_nil,
             List.length_append, List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd,
             len_encodeI32Leb_0, len_encodeI32Leb_1, len_encodeI32Leb_2, len_encodeI32Leb_8,
             len_encodeI32Leb_neg1, len_encodeI32Leb_neg2, len_encodeI32Leb_in0,
             len_encodeI32Leb_in4, len_encodeI32Leb_in8, len_encodeI32Leb_out0]
  have a0 := h5 0; have a1 := h5 1; have a2 := h5 2; have a3 := h5 3; have a4 := h5 4; have a5 := h5 5
  have a6 := h5 6; have a18 := h5 18; have a29 := h5 29; have a30 := h5 30; have a206 := h5 206; have a213 := h5 213
  omega

theorem dotSimdFrameMod_encodable : dotSimdFrameMod.Encodable := by
  unfold WasmSimdModule.Encodable dotSimdFrameMod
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
    refine ⟨by decide, ?_, ?_, by have := dotSimdFrameBody_len_lt1000; omega⟩
    · intro d hd; simp [dotSimdFrameFuncBody] at hd; rcases hd with rfl | rfl | rfl <;> decide
    · simp [dotSimdFrameFuncBody, dotSimdVecBody, dotSimdReduceBody, dotSimdTailBody,
            InstrsSimdEncodable, InstrSimd.Encodable]
  · simp only [encodeVec, encodeFuncBodySimd, List.flatMap_cons, List.flatMap_nil,
               List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
    have h1 := encodeU32Leb_len_le5 1
    have h2 := encodeU32Leb_len_le5 (encodeFuncBodySimdPayload dotSimdFrameFuncBody).length
    have h3 := dotSimdFrameBody_len_lt1000
    omega

theorem dotSimdFrameMod_decode_encode :
    decodeSimdModule dotSimdFrameBytes = .ok dotSimdFrameMod :=
  decodeSimdModule_encodeSimdModule dotSimdFrameMod dotSimdFrameMod_encodable

theorem dotSimdFrameMod_valid :
    validateSimdModule dotSimdFrameMod = .ok { mod := dotSimdFrameMod } := by
  let locs : Array ValTypeSimd := #[.i32, .i32, .i32, .i32, .i32, .i64, .v128]
  let st0 : ValStateSimd :=
    { vals := [], ctrls := [{ kind := .func, endTypes := [.i32], height := 0, unreachable := false }] }
  have hvec :
      validateInstrsSimd dotSimdFrameMod locs
        { vals := [],
          ctrls := [{ kind := .loop, endTypes := [], height := 0, unreachable := false },
                    { kind := .block, endTypes := [], height := 0, unreachable := false },
                    { kind := .func, endTypes := [.i32], height := 0, unreachable := false }] }
        dotSimdVecBody =
      .ok { vals := [],
            ctrls := [{ kind := .loop, endTypes := [], height := 0, unreachable := true },
                      { kind := .block, endTypes := [], height := 0, unreachable := false },
                      { kind := .func, endTypes := [.i32], height := 0, unreachable := false }] } := by
    unfold dotSimdVecBody; repeat (rw [valInstrsSimd_step _ _ _ _ _ _ rfl]); rfl
  have hredB :
      validateInstrsSimd dotSimdFrameMod locs
        { vals := [],
          ctrls := [{ kind := .if_, endTypes := [], height := 0, unreachable := false },
                    { kind := .func, endTypes := [.i32], height := 0, unreachable := false }] }
        dotSimdReduceBody =
      .ok { vals := [],
            ctrls := [{ kind := .if_, endTypes := [], height := 0, unreachable := false },
                      { kind := .func, endTypes := [.i32], height := 0, unreachable := false }] } := by
    unfold dotSimdReduceBody; repeat (rw [valInstrsSimd_step _ _ _ _ _ _ rfl]); rfl
  have htailB :
      validateInstrsSimd dotSimdFrameMod locs
        { vals := [],
          ctrls := [{ kind := .if_, endTypes := [], height := 0, unreachable := false },
                    { kind := .func, endTypes := [.i32], height := 0, unreachable := false }] }
        dotSimdTailBody =
      .ok { vals := [],
            ctrls := [{ kind := .if_, endTypes := [], height := 0, unreachable := false },
                      { kind := .func, endTypes := [.i32], height := 0, unreachable := false }] } := by
    unfold dotSimdTailBody; repeat (rw [valInstrsSimd_step _ _ _ _ _ _ rfl]); rfl
  have hblk : validateInstrSimd dotSimdFrameMod locs st0 (.block .empty [.loop .empty dotSimdVecBody]) = .ok st0 := by
    simp only [validateInstrSimd, validateInstrsSimd, ValStateSimd.pushCtrl, BlockTypeSimd.resultTypes,
               List.length_nil, bind, Except.bind, pure, Except.pure, locs, st0]
    rw [hvec]; rfl
  have hred : validateInstrSimd dotSimdFrameMod locs (st0.pushVal (some .i32)) (.if_ .empty dotSimdReduceBody none) = .ok st0 := by
    have hpop : (st0.pushVal (some .i32)).popValExpect (some .i32) = .ok (some .i32, st0) := rfl
    unfold validateInstrSimd; rw [hpop]
    simp only [ValStateSimd.pushCtrl, BlockTypeSimd.resultTypes, List.length_nil,
               bind, Except.bind, pure, Except.pure, locs, st0]
    rw [hredB]; rfl
  have htail : validateInstrSimd dotSimdFrameMod locs (st0.pushVal (some .i32)) (.if_ .empty dotSimdTailBody none) = .ok st0 := by
    have hpop : (st0.pushVal (some .i32)).popValExpect (some .i32) = .ok (some .i32, st0) := rfl
    unfold validateInstrSimd; rw [hpop]
    simp only [ValStateSimd.pushCtrl, BlockTypeSimd.resultTypes, List.length_nil,
               bind, Except.bind, pure, Except.pure, locs, st0]
    rw [htailB]; rfl
  have hpro : validateInstrsSimd dotSimdFrameMod locs st0
      [ .local_get 0, .i32_const 0#32, .i32_ne
      , .if_ .empty [.i32_const 0xFFFFFFFF#32, .return_] none
      , .local_get 1, .i32_const 8#32, .i32_lt_u
      , .if_ .empty [.i32_const 0xFFFFFFFE#32, .return_] none
      , .i32_const 0x002000#32, .i32_load { align := 2, offset := 0 }, .local_set 2
      , .i32_const 0x002004#32, .local_set 0
      , .i32_const 0x002008#32, .local_get 2, .i32_const 1#32, .i32_shl, .i32_add, .local_set 1 ] = .ok st0 := by
    repeat (rw [valInstrsSimd_step _ _ _ _ _ _ rfl])
    rfl
  have hbody : validateInstrsSimd dotSimdFrameMod locs st0 dotSimdFrameFuncBody.body = .ok (st0.pushVal (some .i32)) := by
    have hsplit : dotSimdFrameFuncBody.body =
        [ .local_get 0, .i32_const 0#32, .i32_ne
        , .if_ .empty [.i32_const 0xFFFFFFFF#32, .return_] none
        , .local_get 1, .i32_const 8#32, .i32_lt_u
        , .if_ .empty [.i32_const 0xFFFFFFFE#32, .return_] none
        , .i32_const 0x002000#32, .i32_load { align := 2, offset := 0 }, .local_set 2
        , .i32_const 0x002004#32, .local_set 0
        , .i32_const 0x002008#32, .local_get 2, .i32_const 1#32, .i32_shl, .i32_add, .local_set 1 ] ++
        [ .block .empty [.loop .empty dotSimdVecBody]
        , .local_get 3, .if_ .empty dotSimdReduceBody none
        , .local_get 3, .local_get 2, .i32_lt_u, .if_ .empty dotSimdTailBody none
        , .i32_const 0x104000#32, .local_get 5, .i64_store { align := 3, offset := 0 }, .i32_const 8#32 ] := rfl
    have happ : ∀ xs ys st, validateInstrsSimd dotSimdFrameMod locs st (xs ++ ys) =
        (do let s1 ← validateInstrsSimd dotSimdFrameMod locs st xs; validateInstrsSimd dotSimdFrameMod locs s1 ys) := by
      intro xs ys
      induction xs with
      | nil => intro st; simp [validateInstrsSimd, bind, Except.bind]
      | cons x tl ih =>
        intro st; simp only [List.cons_append, validateInstrsSimd, bind, Except.bind]
        cases validateInstrSimd dotSimdFrameMod locs st x with
        | error e => rfl
        | ok s1 => exact ih s1
    rw [hsplit, happ, hpro]; dsimp only [bind, Except.bind]
    rw [valInstrsSimd_step _ _ _ _ _ _ hblk]
    rw [valInstrsSimd_step _ _ _ _ _ _ (show validateInstrSimd dotSimdFrameMod locs st0 (.local_get 3) = .ok (st0.pushVal (some .i32)) from rfl)]
    rw [valInstrsSimd_step _ _ _ _ _ _ hred]
    rw [valInstrsSimd_step _ _ _ _ _ _ (show validateInstrSimd dotSimdFrameMod locs st0 (.local_get 3) = .ok (st0.pushVal (some .i32)) from rfl)]
    rw [valInstrsSimd_step _ _ _ _ _ _ rfl]
    rw [valInstrsSimd_step _ _ _ _ _ _ (show validateInstrSimd dotSimdFrameMod locs _ .i32_lt_u = .ok (st0.pushVal (some .i32)) from rfl)]
    rw [valInstrsSimd_step _ _ _ _ _ _ htail]
    repeat (rw [valInstrsSimd_step _ _ _ _ _ _ rfl])
    rfl
  have hfn : validateFuncSimd dotSimdFrameMod 0 dotSimdFrameFuncBody = .ok () := by
    unfold validateFuncSimd
    have hty : dotSimdFrameMod.types[0]? = some { params := [.i32, .i32], results := [.i32] } := rfl
    rw [hty]; dsimp only
    have hloc : expandLocalTypesSimd [.i32, .i32] dotSimdFrameFuncBody.locals = .ok locs := rfl
    rw [hloc]; simp only [bind, Except.bind]; rw [hbody]; rfl
  have hfl : validateFuncListSimd dotSimdFrameMod dotSimdFrameMod.funcs dotSimdFrameMod.codes = .ok () := by
    change validateFuncListSimd dotSimdFrameMod [0] [dotSimdFrameFuncBody] = .ok ()
    simp only [validateFuncListSimd, hfn, bind, Except.bind]
  exact validateSimdModule_ok_of_parts dotSimdFrameMod { minPages := 36, maxPages := 36 }
    rfl rfl rfl (by decide) (by decide) rfl rfl hfl

private theorem arr7_set0 (v0 v1 v2 v3 v4 v5 v6 v' : ValSimd) :
    (#[v0, v1, v2, v3, v4, v5, v6] : Array ValSimd).set! 0 v' = #[v', v1, v2, v3, v4, v5, v6] := rfl
private theorem arr7_set1 (v0 v1 v2 v3 v4 v5 v6 v' : ValSimd) :
    (#[v0, v1, v2, v3, v4, v5, v6] : Array ValSimd).set! 1 v' = #[v0, v', v2, v3, v4, v5, v6] := rfl
private theorem arr7_set2 (v0 v1 v2 v3 v4 v5 v6 v' : ValSimd) :
    (#[v0, v1, v2, v3, v4, v5, v6] : Array ValSimd).set! 2 v' = #[v0, v1, v', v3, v4, v5, v6] := rfl

private theorem dotSimdFrame_post_loop
    (mem finalMem : WasmMem) (a_ptr b_ptr : BitVec 32) (a b : List Nat)
    (hin : DotU16Input mem a_ptr b_ptr a b)
    (hStore : mem.storeBytesNat 0x104000 8 (BitVec.ofNat 64 (dotProductU16Spec a b)).toNat = .ok finalMem)
    (i : Nat) (hiEven : i = 2 * (a.length / 2))
    (off : BitVec 32) (s0 s1 : BitVec 64)
    (hsumLanes : s0 + s1 = BitVec.ofNat 64 (dotProductU16Spec (a.take i) (b.take i)))
    (cost : WasmSimdCostVec) (revObs : List WasmSimdObsEvent) (fuel : Nat) (hfuel : 36 ≤ fuel) :
    let locs : Array ValSimd := #[.i32 a_ptr, .i32 b_ptr, .i32 (BitVec.ofNat 32 a.length),
                                  .i32 (BitVec.ofNat 32 i), .i32 off, .i64 0#64, .v128 (mkI64x2 s0 s1)]
    let fnRest : List InstrSimd :=
      [ .local_get 3, .if_ .empty dotSimdReduceBody none
      , .local_get 3, .local_get 2, .i32_lt_u, .if_ .empty dotSimdTailBody none
      , .i32_const 0x104000#32, .local_get 5, .i64_store { align := 3, offset := 0 }, .i32_const 8#32 ]
    let st : ExecStateSimd :=
      { mem := mem, cost := cost,
        frames := [{ locals := locs, resultArity := 1,
                     labels := [{ kind := .func, arity := 1, resultArity := 1, vals := [], rest := fnRest }] }] }
    ∃ finalCost finalObs,
      runSimdObsAux dotSimdFrameMod fuel st revObs =
        .ok [.i32 8#32] finalMem finalCost finalObs ∧
      finalCost.alu ≤ cost.alu + (if a.length ≥ 2 then 5 else 1) + (if a.length % 2 = 1 then 16 else 3) + 3 ∧
      finalCost.mem = cost.mem + 2 * (a.length % 2) + 1 ∧
      finalCost.branch = cost.branch + 2 ∧
      finalCost.mulDiv = cost.mulDiv + a.length % 2 ∧
      finalCost.call = cost.call ∧
      finalCost.simd = cost.simd + (if a.length ≥ 2 then 2 else 0) := by
  intro locs fnRest st
  have hn32 : a.length < 2 ^ 32 := by have := hin.aAddrBound; omega
  have hi32 : i < 2 ^ 32 := by omega
  have hTailPhase :
      ∀ (acc0 : BitVec 64) (c0 : WasmSimdCostVec) (o0 : List WasmSimdObsEvent) (f0 : Nat),
        acc0 = BitVec.ofNat 64 (dotProductU16Spec (a.take i) (b.take i)) →
        26 ≤ f0 →
        let locsT : Array ValSimd := #[.i32 a_ptr, .i32 b_ptr, .i32 (BitVec.ofNat 32 a.length),
                                       .i32 (BitVec.ofNat 32 i), .i32 off, .i64 acc0, .v128 (mkI64x2 s0 s1)]
        let restT : List InstrSimd :=
          [ .local_get 3, .local_get 2, .i32_lt_u, .if_ .empty dotSimdTailBody none
          , .i32_const 0x104000#32, .local_get 5, .i64_store { align := 3, offset := 0 }, .i32_const 8#32 ]
        let stT : ExecStateSimd :=
          { mem := mem, cost := c0,
            frames := [{ locals := locsT, resultArity := 1,
                         labels := [{ kind := .func, arity := 1, resultArity := 1, vals := [], rest := restT }] }] }
        ∃ fc fo,
          runSimdObsAux dotSimdFrameMod f0 stT o0 = .ok [.i32 8#32] finalMem fc fo ∧
          fc.alu = c0.alu + (if a.length % 2 = 1 then 16 else 3) + 3 ∧
          fc.mem = c0.mem + 2 * (a.length % 2) + 1 ∧
          fc.branch = c0.branch + 1 ∧
          fc.mulDiv = c0.mulDiv + a.length % 2 ∧
          fc.call = c0.call ∧
          fc.simd = c0.simd := by
    intro acc0 c0 o0 f0 hacc0 hf0 locsT restT stT
    by_cases hlt : i < a.length
    · have hmod1 : a.length % 2 = 1 := by omega
      have hi1 : i + 1 = a.length := by omega
      have hiB : i < b.length := by rw [← hin.lenEq]; exact hlt
      have hltBv : (BitVec.ofNat 32 i).toNat < (BitVec.ofNat 32 a.length).toNat := by
        rw [bv32_ofNat_toNat i hi32, bv32_ofNat_toNat a.length hn32]; exact hlt
      have h2i32 : 2 * i < 2 ^ 32 := by have := hin.aAddrBound; omega
      have haAdd : a_ptr.toNat + 2 * i < 2 ^ 32 := by have := hin.aAddrBound; omega
      have hbAdd : b_ptr.toNat + 2 * i < 2 ^ 32 := by have := hin.bAddrBound; omega
      have hshl := bv32_shl1_eq i h2i32
      have haEa : (a_ptr + BitVec.ofNat 32 (2 * i)).toNat + 0 = a_ptr.toNat + 2 * i := by
        rw [bv32_add_toNat a_ptr (2 * i) haAdd, Nat.add_zero]
      have hbEa : (b_ptr + BitVec.ofNat 32 (2 * i)).toNat + 0 = b_ptr.toNat + 2 * i := by
        rw [bv32_add_toNat b_ptr (2 * i) hbAdd, Nat.add_zero]
      have hres : acc0 + BitVec.ofNat 64 (a[i]'hlt) * BitVec.ofNat 64 (b[i]'hiB) =
          BitVec.ofNat 64 (dotProductU16Spec a b) := by
        rw [hacc0, bv64_mul_ofNat, bv64_add_ofNat, ← dotProductU16Spec_take_succ a b i hlt hiB, hi1]
        rw [List.take_length, show b.take a.length = b by rw [hin.lenEq]; exact List.take_length]
      obtain ⟨f1, rfl⟩ : ∃ f1, f0 = f1 + 26 := ⟨f0 - 26, by omega⟩
      dsimp only [stT, locsT, restT]
      rw [show f1 + 26 = (f1 + 25) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, arr7_get3, updateTopLabelSimd]
      rw [show f1 + 25 = (f1 + 24) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, arr7_get2, updateTopLabelSimd]
      rw [show f1 + 24 = (f1 + 23) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd, boolToI32Simd, decide_eq_true hltBv, ↓reduceIte]
      rw [show f1 + 23 = (f1 + 22) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, bv32_one_bne_zero, ↓reduceIte, BlockTypeSimd.arity, dotSimdTailBody]
      rw [show f1 + 22 = (f1 + 21) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, arr7_get3, updateTopLabelSimd]
      rw [show f1 + 21 = (f1 + 20) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
      rw [show f1 + 20 = (f1 + 19) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd, hshl]
      rw [show f1 + 19 = (f1 + 18) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, arr7_size, show (4 : Nat) < 7 by decide, ↓reduceIte, arr7_set4]
      rw [show f1 + 18 = (f1 + 17) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, arr7_get5, updateTopLabelSimd]
      rw [show f1 + 17 = (f1 + 16) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, arr7_get0, updateTopLabelSimd]
      rw [show f1 + 16 = (f1 + 15) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, arr7_get4, updateTopLabelSimd]
      rw [show f1 + 15 = (f1 + 14) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
      rw [show f1 + 14 = (f1 + 13) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, execLoadSimd, updateTopLabelSimd, haEa, hin.aMem.2 i hlt]
      rw [show f1 + 13 = (f1 + 12) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, arr7_get1, updateTopLabelSimd]
      rw [show f1 + 12 = (f1 + 11) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, arr7_get4, updateTopLabelSimd]
      rw [show f1 + 11 = (f1 + 10) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
      rw [show f1 + 10 = (f1 + 9) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, execLoadSimd, updateTopLabelSimd, hbEa, hin.bMem.2 i hiB]
      rw [show f1 + 9 = (f1 + 8) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
      rw [show f1 + 8 = (f1 + 7) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
      rw [show f1 + 7 = (f1 + 6) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, arr7_size, show (5 : Nat) < 7 by decide, ↓reduceIte, arr7_set5]
      rw [show f1 + 6 = (f1 + 5) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, List.take_zero, List.nil_append, Nat.not_lt_zero, ↓reduceIte]
      rw [show f1 + 5 = (f1 + 4) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
      rw [show f1 + 4 = (f1 + 3) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, arr7_get5, updateTopLabelSimd]
      rw [show f1 + 3 = (f1 + 2) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, execStore64Simd, show (0x104000#32 : BitVec 32).toNat + 0 = 0x104000 by decide, hres, hStore, updateTopLabelSimd]
      rw [show f1 + 2 = (f1 + 1) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
      rw [runSimdObsAux_succ]
      simp only [stepSimdObs, finishCallFrameSimd, List.length_cons, List.length_nil,
                 Nat.not_lt_of_ge (Nat.le_refl 1), ↓reduceIte, List.take_succ_cons, List.take_zero,
                 List.reverse_cons, List.reverse_nil, List.nil_append]
      refine ⟨_, _, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (cases c0; simp [WasmSimdCostVec.add, hmod1]; try omega)
    · have hmod0 : a.length % 2 = 0 := by omega
      have hiEq : i = a.length := by omega
      have hnotlt : ¬ ((BitVec.ofNat 32 i).toNat < (BitVec.ofNat 32 a.length).toNat) := by
        rw [bv32_ofNat_toNat i hi32, bv32_ofNat_toNat a.length hn32]; exact hlt
      have hres : acc0 = BitVec.ofNat 64 (dotProductU16Spec a b) := by
        rw [hacc0, hiEq, List.take_length, show b.take a.length = b by rw [hin.lenEq]; exact List.take_length]
      obtain ⟨f1, rfl⟩ : ∃ f1, f0 = f1 + 10 := ⟨f0 - 10, by omega⟩
      dsimp only [stT, locsT, restT]
      rw [show f1 + 10 = (f1 + 9) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, arr7_get3, updateTopLabelSimd]
      rw [show f1 + 9 = (f1 + 8) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, arr7_get2, updateTopLabelSimd]
      rw [show f1 + 8 = (f1 + 7) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd, boolToI32Simd, decide_eq_false hnotlt, Bool.false_eq_true, ↓reduceIte]
      rw [show f1 + 7 = (f1 + 6) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, bv32_zero_bne_zero, Bool.false_eq_true, ↓reduceIte, Option.getD, BlockTypeSimd.arity]
      rw [show f1 + 6 = (f1 + 5) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, List.take_zero, List.nil_append, Nat.not_lt_zero, ↓reduceIte]
      rw [show f1 + 5 = (f1 + 4) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
      rw [show f1 + 4 = (f1 + 3) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, arr7_get5, updateTopLabelSimd]
      rw [show f1 + 3 = (f1 + 2) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, execStore64Simd, show (0x104000#32 : BitVec 32).toNat + 0 = 0x104000 by decide, hres, hStore, updateTopLabelSimd]
      rw [show f1 + 2 = (f1 + 1) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
      rw [runSimdObsAux_succ]
      simp only [stepSimdObs, finishCallFrameSimd, List.length_cons, List.length_nil,
                 Nat.not_lt_of_ge (Nat.le_refl 1), ↓reduceIte, List.take_succ_cons, List.take_zero,
                 List.reverse_cons, List.reverse_nil, List.nil_append]
      refine ⟨_, _, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (cases c0; simp [WasmSimdCostVec.add, hmod0]; try omega)
  by_cases hge2 : a.length ≥ 2
  · have hne0 : (BitVec.ofNat 32 i != 0#32) = true := by
      simp only [bne_iff_ne, ne_eq]; intro heq
      have h := congrArg BitVec.toNat heq; rw [bv32_ofNat_toNat i hi32] at h; simp at h; omega
    obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 9 := ⟨fuel - 9, by omega⟩
    dsimp only [st, locs, fnRest]
    rw [show f' + 9 = (f' + 8) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, arr7_get3, updateTopLabelSimd]
    rw [show f' + 8 = (f' + 7) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, hne0, ↓reduceIte, BlockTypeSimd.arity, dotSimdReduceBody]
    rw [show f' + 7 = (f' + 6) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, arr7_get6, updateTopLabelSimd]
    rw [show f' + 6 = (f' + 5) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, show (0 : Nat) < 2 by decide, ↓reduceIte, updateTopLabelSimd, extractLaneI64x2_mkI64x2_0]
    rw [show f' + 5 = (f' + 4) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, arr7_get6, updateTopLabelSimd]
    rw [show f' + 4 = (f' + 3) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, show (1 : Nat) < 2 by decide, ↓reduceIte, updateTopLabelSimd, extractLaneI64x2_mkI64x2_1]
    rw [show f' + 3 = (f' + 2) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
    rw [show f' + 2 = (f' + 1) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, arr7_size, show (5 : Nat) < 7 by decide, ↓reduceIte, arr7_set5]
    rw [runSimdObsAux_succ]; simp only [stepSimdObs, List.take_zero, List.nil_append, Nat.not_lt_zero, ↓reduceIte]
    obtain ⟨fc, fo, hrun, halu, hmem, hbr, hmd, hcall, hsimd⟩ := hTailPhase (s0 + s1) _ _ f' hsumLanes (by omega)
    refine ⟨fc, fo, hrun, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (simp only [hge2, ↓reduceIte] at *; cases cost; simp [WasmSimdCostVec.add] at halu hmem hbr hmd hcall hsimd ⊢; try omega)
  · have hi0 : i = 0 := by omega
    have heq0 : (BitVec.ofNat 32 i != 0#32) = false := by subst hi0; rfl
    have hacc0 : (0#64 : BitVec 64) = BitVec.ofNat 64 (dotProductU16Spec (a.take i) (b.take i)) := by subst hi0; rfl
    obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 3 := ⟨fuel - 3, by omega⟩
    dsimp only [st, locs, fnRest]
    rw [show f' + 3 = (f' + 2) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, arr7_get3, updateTopLabelSimd]
    rw [show f' + 2 = (f' + 1) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, heq0, Bool.false_eq_true, ↓reduceIte, Option.getD, BlockTypeSimd.arity]
    rw [runSimdObsAux_succ]; simp only [stepSimdObs, List.take_zero, List.nil_append, Nat.not_lt_zero, ↓reduceIte]
    obtain ⟨fc, fo, hrun, halu, hmem, hbr, hmd, hcall, hsimd⟩ := hTailPhase 0#64 _ _ f' hacc0 (by omega)
    refine ⟨fc, fo, hrun, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (simp only [hge2, ↓reduceIte] at *; cases cost; simp [WasmSimdCostVec.add] at halu hmem hbr hmd hcall hsimd ⊢; try omega)

private theorem dotSimdFrame_vec_loop_ind
    (mem finalMem : WasmMem) (a_ptr b_ptr : BitVec 32) (a b : List Nat)
    (hin : DotU16Input mem a_ptr b_ptr a b)
    (hStore : mem.storeBytesNat 0x104000 8 (BitVec.ofNat 64 (dotProductU16Spec a b)).toNat = .ok finalMem)
    (blockFrame funcFrame : LabelFrameSimd)
    (hblk : blockFrame.kind = .block ∧ blockFrame.arity = 0)
    (hfunc : funcFrame =
      { kind := .func, arity := 1, resultArity := 1, vals := [],
        rest := [ .local_get 3, .if_ .empty dotSimdReduceBody none
                , .local_get 3, .local_get 2, .i32_lt_u, .if_ .empty dotSimdTailBody none
                , .i32_const 0x104000#32, .local_get 5, .i64_store { align := 3, offset := 0 }, .i32_const 8#32 ] }) :
    ∀ (remPairs i : Nat), i + 2 * remPairs = 2 * (a.length / 2) →
      ∀ (off : BitVec 32) (s0 s1 : BitVec 64),
      s0 + s1 = BitVec.ofNat 64 (dotProductU16Spec (a.take i) (b.take i)) →
      ∀ (cost : WasmSimdCostVec) (revObs : List WasmSimdObsEvent) (fuel : Nat),
      39 * remPairs + 42 ≤ fuel →
      let locs : Array ValSimd := #[.i32 a_ptr, .i32 b_ptr, .i32 (BitVec.ofNat 32 a.length),
                                    .i32 (BitVec.ofNat 32 i), .i32 off, .i64 0#64, .v128 (mkI64x2 s0 s1)]
      let lf : LabelFrameSimd := { kind := .loop dotSimdVecBody, arity := 0, resultArity := 0,
                                   vals := [], rest := dotSimdVecBody }
      let st : ExecStateSimd :=
        { mem := mem, cost := cost,
          frames := [{ locals := locs, resultArity := 1, labels := [lf, blockFrame, funcFrame] }] }
      ∃ finalCost finalObs,
        runSimdObsAux dotSimdFrameMod fuel st revObs =
          .ok [.i32 8#32] finalMem finalCost finalObs ∧
        finalCost.alu ≤ cost.alu + 27 * remPairs + 5 + (if a.length ≥ 2 then 5 else 1) + (if a.length % 2 = 1 then 16 else 3) + 3 ∧
        finalCost.mem = cost.mem + 4 * remPairs + 2 * (a.length % 2) + 1 ∧
        finalCost.branch = cost.branch + 2 * remPairs + 3 ∧
        finalCost.mulDiv = cost.mulDiv + remPairs + a.length % 2 ∧
        finalCost.call = cost.call ∧
        finalCost.simd = cost.simd + 6 * remPairs + (if a.length ≥ 2 then 2 else 0) := by
  intro remPairs
  induction remPairs with
  | zero =>
    intro i hrem off s0 s1 hsumLanes cost revObs fuel hfuel
    have hiEven : i = 2 * (a.length / 2) := by omega
    have hn32 : a.length < 2 ^ 32 := by have := hin.aAddrBound; omega
    have hsub := bv32_sub_ofNat a.length i (by omega) hn32
    have hlt2 : (BitVec.ofNat 32 (a.length - i)).toNat < (2#32 : BitVec 32).toNat := by
      rw [bv32_ofNat_toNat (a.length - i) (by omega)]; simp; omega
    obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 6 := ⟨fuel - 6, by omega⟩
    dsimp only
    rw [show f' + 6 = (f' + 5) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, dotSimdVecBody, arr7_get2, updateTopLabelSimd]
    rw [show f' + 5 = (f' + 4) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, arr7_get3, updateTopLabelSimd]
    rw [show f' + 4 = (f' + 3) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd, hsub]
    rw [show f' + 3 = (f' + 2) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
    rw [show f' + 2 = (f' + 1) + 1 by omega, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd, boolToI32Simd, decide_eq_true hlt2, ↓reduceIte]
    rw [runSimdObsAux_succ]
    simp only [stepSimdObs, bv32_one_bne_zero, ↓reduceIte, execBranchSimd, List.getElem?_cons_succ, List.getElem?_cons_zero,
               hblk.1, hblk.2, Nat.not_lt_zero, List.take_zero, List.drop_succ_cons,
               List.drop_zero, List.nil_append, hfunc]
    obtain ⟨fc, fo, hrun, halu, hmem, hbr, hmd, hcall, hsimd⟩ :=
      dotSimdFrame_post_loop mem finalMem a_ptr b_ptr a b hin hStore i hiEven off s0 s1 hsumLanes _ _ f' (by omega)
    refine ⟨fc, fo, hrun, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (cases cost; simp [WasmSimdCostVec.add] at halu hmem hbr hmd hcall hsimd ⊢; try omega)
  | succ rem' ih =>
    intro i hrem off s0 s1 hsumLanes cost revObs fuel hfuel
    have hi : i + 1 < a.length := by omega
    have hiB : i + 1 < b.length := by rw [← hin.lenEq]; exact hi
    obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 39 := ⟨fuel - 39, by omega⟩
    dsimp only
    rw [dotSimd_vec_iter_step dotSimdFrameMod mem a_ptr b_ptr a b hin i hi off 0#64 s0 s1 cost [blockFrame, funcFrame] f' revObs]
    have hsumNext :
        (s0 + BitVec.ofNat 64 (a[i]'(by omega)) * BitVec.ofNat 64 (b[i]'(by rw [← hin.lenEq]; omega))) +
        (s1 + BitVec.ofNat 64 (a[i + 1]'hi) * BitVec.ofNat 64 (b[i + 1]'hiB)) =
        BitVec.ofNat 64 (dotProductU16Spec (a.take (i + 2)) (b.take (i + 2))) := by
      have hreassoc :
          (s0 + BitVec.ofNat 64 (a[i]'(by omega)) * BitVec.ofNat 64 (b[i]'(by rw [← hin.lenEq]; omega))) +
          (s1 + BitVec.ofNat 64 (a[i + 1]'hi) * BitVec.ofNat 64 (b[i + 1]'hiB)) =
          (s0 + s1) + BitVec.ofNat 64 (a[i]'(by omega)) * BitVec.ofNat 64 (b[i]'(by rw [← hin.lenEq]; omega)) +
                      BitVec.ofNat 64 (a[i + 1]'hi) * BitVec.ofNat 64 (b[i + 1]'hiB) := by
        bv_omega
      rw [hreassoc, hsumLanes, bv64_mul_ofNat, bv64_mul_ofNat, bv64_add_ofNat, bv64_add_ofNat,
          dotProductU16Spec_take_add_two a b i hi hiB]
    obtain ⟨fc, fo, hrun, halu, hmem, hbr, hmd, hcall, hsimd⟩ :=
      ih (i + 2) (by omega) (BitVec.ofNat 32 (2 * i)) _ _ hsumNext (cost.add dotSimdVecStepCost) _ f' (by omega)
    refine ⟨fc, fo, hrun, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (cases cost; simp [WasmSimdCostVec.add, dotSimdVecStepCost] at halu hmem hbr hmd hcall hsimd ⊢; try omega)

/-- Top-level exact private-ABI `handle_frame` execution theorem for `dotSimdFrameMod` (`wasm_simd128`).
    Reuses `dotSimd_vec_iter_step`, proves exact result storage at `0x104000`, proves exact per-axis
    SIMD cost bounds, and proves `cost.simd = 6 * (n / 2) + (if n ≥ 2 then 2 else 0)`! -/
theorem dotSimdFrame_exec_exact
    (m0 finalMem : WasmMem) (a b : List Nat) (inLen : Nat)
    (hlen : a.length = b.length) (hle : a.length ≤ 64) (hinLen : 8 ≤ inLen) (hinLen32 : inLen < 2 ^ 32)
    (haU16 : IsU16List a) (hbU16 : IsU16List b)
    (hSz : m0.bytes.size = 2359296)
    (hLoadN : m0.loadBytesNat 0x002000 4 = .ok a.length)
    (hLoadA : ∀ (i : Nat) (hi : i < a.length), m0.loadBytesNat (0x002004 + 2 * i) 2 = .ok (a[i]'hi))
    (hLoadB : ∀ (i : Nat) (hi : i < a.length), m0.loadBytesNat (0x002008 + 2 * a.length + 2 * i) 2 = .ok (b[i]'(by omega)))
    (hStore : m0.storeBytesNat 0x104000 8 (BitVec.ofNat 64 (dotProductU16Spec a b)).toNat = .ok finalMem) :
    ∃ cost,
      execSimdModule dotSimdFrameMod "handle_frame" [.i32 0#32, .i32 (BitVec.ofNat 32 inLen)] m0 2000 =
        .ok [.i32 8#32] finalMem cost ∧
      cost.alu ≤ 16 + 27 * (a.length / 2) + 5 + (if a.length ≥ 2 then 5 else 1) + (if a.length % 2 = 1 then 16 else 3) + 3 ∧
      cost.mem = 2 * a.length + 2 ∧
      cost.branch = 2 * (a.length / 2) + 7 ∧
      cost.mulDiv = a.length / 2 + a.length % 2 ∧
      cost.call = 0 ∧
      cost.simd = 6 * (a.length / 2) + (if a.length ≥ 2 then 2 else 0) := by
  let aPtr : BitVec 32 := 0x002004#32
  let bPtr : BitVec 32 := BitVec.ofNat 32 (0x002008 + 2 * a.length)
  have haPtrNat : aPtr.toNat = 0x002004 := rfl
  have hbPtrNat : bPtr.toNat = 0x002008 + 2 * a.length :=
    bv32_ofNat_toNat (0x002008 + 2 * a.length) (by omega)
  have hin : DotU16Input m0 aPtr bPtr a b :=
    { lenEq := hlen
      aU16 := haU16
      bU16 := hbU16
      aMem := ⟨by unfold WasmMem.byteLen; rw [haPtrNat, hSz]; omega,
               fun i hi => by rw [haPtrNat]; exact hLoadA i hi⟩
      bMem := ⟨by unfold WasmMem.byteLen; rw [hbPtrNat, hSz]; omega,
               fun i hi => by rw [hbPtrNat]; exact hLoadB i (by omega)⟩
      aAddrBound := by rw [haPtrNat]; omega
      bAddrBound := by rw [hbPtrNat]; omega }
  have hNotLt8 : ¬ ((BitVec.ofNat 32 inLen).toNat < (8#32 : BitVec 32).toNat) := by
    rw [bv32_ofNat_toNat inLen hinLen32]; simp; omega
  have hshlN := bv32_shl1_eq a.length (by omega)
  have hbPtrEq : (0x002008#32 : BitVec 32) + BitVec.ofNat 32 (2 * a.length) = bPtr := by
    change BitVec.ofNat 32 0x002008 + BitVec.ofNat 32 (2 * a.length) = _
    exact bv32_add_ofNat 0x002008 (2 * a.length) (by omega)
  let blkFr : LabelFrameSimd := { kind := .block, arity := 0, resultArity := 0, vals := [], rest := [] }
  let fnFr : LabelFrameSimd :=
    { kind := .func, arity := 1, resultArity := 1, vals := [],
      rest := [ .local_get 3, .if_ .empty dotSimdReduceBody none
              , .local_get 3, .local_get 2, .i32_lt_u, .if_ .empty dotSimdTailBody none
              , .i32_const 0x104000#32, .local_get 5, .i64_store { align := 3, offset := 0 }, .i32_const 8#32 ] }
  have hpreCost :
      ((((((((((((((((((((WasmSimdCostVec.zero.add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { branch := 1 }).add
        { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { branch := 1 }).add { alu := 1 }).add { mem := 1 }).add
        { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add
        { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { branch := 1 }).add { branch := 1 } =
      ({ alu := 16, mem := 1, branch := 4, mulDiv := 0, call := 0, simd := 0 } : WasmSimdCostVec) := rfl
  obtain ⟨fc, fo, hrun, halu, hmem, hbr, hmd, hcall, hsimd⟩ :=
    dotSimdFrame_vec_loop_ind m0 finalMem aPtr bPtr a b hin hStore blkFr fnFr ⟨rfl, rfl⟩ rfl
      (a.length / 2) 0 (by omega) 0#32 0#64 0#64 rfl
      { alu := 16, mem := 1, branch := 4, mulDiv := 0, call := 0, simd := 0 }
      [WasmSimdObsEvent.memLoad 0x002000 4, WasmSimdObsEvent.branch false, WasmSimdObsEvent.branch false]
      1977 (by omega)
  have hzero32 : BitVec.ofNat 32 0 = 0#32 := rfl
  rw [hzero32, ← mkI64x2_zero] at hrun
  dsimp only at halu hmem hbr hmd hcall hsimd
  refine ⟨fc, ?_, halu, by omega, by omega, by omega, hcall, by omega⟩
  unfold execSimdModule execSimdModuleObs
  have hfind : findExportedFuncSimd dotSimdFrameMod "handle_frame" = some 0 := rfl
  have hinit : initExecStateSimd dotSimdFrameMod 0 [.i32 0#32, .i32 (BitVec.ofNat 32 inLen)] m0 =
      some { mem := m0, cost := WasmSimdCostVec.zero,
             frames := [{ locals := #[.i32 0#32, .i32 (BitVec.ofNat 32 inLen), .i32 0#32, .i32 0#32, .i32 0#32, .i64 0#64, .v128 0#128],
                          resultArity := 1,
                          labels := [{ kind := .func, arity := 1, resultArity := 1, vals := [],
                                       rest := dotSimdFrameFuncBody.body }] }] } := rfl
  rw [hfind]; dsimp only; rw [hinit]
  dsimp only [runSimdObs, dotSimdFrameFuncBody]
  rw [show (2000 : Nat) = 1999 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, arr7_get0, updateTopLabelSimd]
  rw [show (1999 : Nat) = 1998 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
  rw [show (1998 : Nat) = 1997 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd, boolToI32Simd]
  rw [show (1997 : Nat) = 1996 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, bv32_zero_bne_zero, Bool.false_eq_true, ↓reduceIte, Option.getD, BlockTypeSimd.arity]
  rw [show (1996 : Nat) = 1995 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, List.take_zero, List.nil_append, Nat.not_lt_zero, ↓reduceIte]
  rw [show (1995 : Nat) = 1994 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, arr7_get1, updateTopLabelSimd]
  rw [show (1994 : Nat) = 1993 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
  rw [show (1993 : Nat) = 1992 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd, boolToI32Simd, decide_eq_false hNotLt8, Bool.false_eq_true, ↓reduceIte]
  rw [show (1992 : Nat) = 1991 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, bv32_zero_bne_zero, Bool.false_eq_true, ↓reduceIte, Option.getD, BlockTypeSimd.arity]
  rw [show (1991 : Nat) = 1990 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, List.take_zero, List.nil_append, Nat.not_lt_zero, ↓reduceIte]
  rw [show (1990 : Nat) = 1989 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
  rw [show (1989 : Nat) = 1988 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, execLoadSimd, show (0x002000#32 : BitVec 32).toNat + 0 = 0x002000 by decide, hLoadN, updateTopLabelSimd]
  rw [show (1988 : Nat) = 1987 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, arr7_size, show (2 : Nat) < 7 by decide, ↓reduceIte, arr7_set2]
  rw [show (1987 : Nat) = 1986 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
  rw [show (1986 : Nat) = 1985 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, arr7_size, show (0 : Nat) < 7 by decide, ↓reduceIte, arr7_set0]
  rw [show (1985 : Nat) = 1984 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
  rw [show (1984 : Nat) = 1983 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, arr7_get2, updateTopLabelSimd]
  rw [show (1983 : Nat) = 1982 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
  rw [show (1982 : Nat) = 1981 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd, hshlN]
  rw [show (1981 : Nat) = 1980 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd, hbPtrEq]
  rw [show (1980 : Nat) = 1979 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, arr7_size, show (1 : Nat) < 7 by decide, ↓reduceIte, arr7_set1]
  rw [show (1979 : Nat) = 1978 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, BlockTypeSimd.arity]
  rw [show (1978 : Nat) = 1977 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, BlockTypeSimd.arity]
  simp only [hpreCost, List.reverse_nil, List.nil_append, List.reverse_cons, List.cons_append]
  have hrun' :
      runSimdObsAux dotSimdFrameMod 1977
        { mem := m0,
          cost := { alu := 16, mem := 1, branch := 4, mulDiv := 0, call := 0, simd := 0 },
          frames := [{ locals := #[.i32 0x002004#32, .i32 bPtr, .i32 (BitVec.ofNat 32 a.length),
                                   .i32 0#32, .i32 0#32, .i64 0#64, .v128 0#128],
                       resultArity := 1,
                       labels := [{ kind := .loop dotSimdVecBody, arity := 0, resultArity := 0,
                                    vals := [], rest := dotSimdVecBody },
                                  blkFr, fnFr] }] }
        [WasmSimdObsEvent.memLoad 0x002000 4, WasmSimdObsEvent.branch false, WasmSimdObsEvent.branch false] =
      .ok [.i32 8#32] finalMem fc fo := by
    simpa [aPtr, blkFr, fnFr] using hrun
  change eraseSimdObs (runSimdObsAux dotSimdFrameMod 1977 _ _) = _
  rw [hrun']
  rfl

end WrelaTargets.Wasm.SimdWorkloads.DotProduct
