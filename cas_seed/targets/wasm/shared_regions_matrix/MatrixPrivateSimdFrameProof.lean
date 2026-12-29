/-
  MatrixPrivateSimdFrameProof: Genuine 4-Wide SIMD (`wasm_simd128`) Private-ABI
  `handle_frame` Proof for `feature_mask_matrix_u32` (`memory_mode private`,
  worker component for private `split_join` execution plan).

  ZERO `sorry`, ZERO custom `axiom` (strictly `{propext, Quot.sound, Classical.choice}`),
  ZERO `native_decide`, ZERO `bv_decide`, ZERO `unsafe`, ZERO `partial`,
  ZERO `implemented_by`, ZERO `Float`.
-/

import WrelaCore.Core.Canonical
import WrelaTargets.Isa.Wasm
import WrelaTargets.Isa.WasmTarget
import WrelaTargets.Isa.WasmSeqTarget
import WrelaTargets.Isa.WasmSimd
import WrelaTargets.Isa.WasmSimdTarget
import MatrixPrivateScalarFrameProof

set_option maxRecDepth 4096
set_option maxHeartbeats 800000

namespace CasSeed.Wasm.SharedRegionsMatrix.PrivateSimdFrame

open WrelaCore.Core.RelationalContract
open WrelaCore.Core.Canonical
open WrelaTargets.Isa.Wasm
open WrelaTargets.Isa.WasmTarget
open WrelaTargets.Isa.WasmSeqTarget
open WrelaTargets.Isa.WasmSimd
open WrelaTargets.Isa.WasmSimdTarget
open CasSeed.Wasm.SharedRegionsMatrix.PrivateScalarFrame

/-! ## 1. Genuine 4-Wide SIMD Private-ABI Matrix `handle_frame` Module -/

/-- Lane-extraction + byte store helper for lane `k ∈ {0,1,2,3}` from `veq` (local 13)
    into `row_out + j + k`. -/
def simdMatrixLaneStore (k : Nat) : List InstrSimd :=
  [ .local_get 13
  , .i32x4_extract_lane k
  , .i32_const 1#32
  , .i32_and
  , .local_set 9
  , .local_get 8
  , .local_get 5
  , .i32_add
  , .local_get 9
  , .i32_store8 { align := 0, offset := k } ]

/-- 4-wide SIMD inner loop (`while j + 4 ≤ J`):
    Locals (11 × `i32` + 3 × `v128` = 14 locals):
    0=`avail_ptr`, 1=`req_ptr`, 2=`H`, 3=`J`, 4=`h`, 5=`j`, 6=`avail_h`,
    7=`req_j`, 8=`row_out`, 9=`m`, 10=`total`, 11=`vavail`, 12=`vreq`, 13=`veq`. -/
def matrixPrivateSimdVecBody : List InstrSimd :=
  [ .local_get 5
  , .i32_const 4#32
  , .i32_add
  , .local_get 3
  , .i32_gt_u
  , .br_if 1
  , .local_get 1
  , .local_get 5
  , .i32_const 2#32
  , .i32_shl
  , .i32_add
  , .v128_load { align := 0, offset := 0 }
  , .local_set 12
  , .local_get 12
  , .local_get 11
  , .v128_and
  , .local_get 12
  , .i32x4_eq
  , .local_set 13 ] ++
  simdMatrixLaneStore 0 ++
  simdMatrixLaneStore 1 ++
  simdMatrixLaneStore 2 ++
  simdMatrixLaneStore 3 ++
  [ .local_get 5
  , .i32_const 4#32
  , .i32_add
  , .local_set 5
  , .br 0 ]

/-- Scalar remainder tail (`0..3` trailing rows, strictly in-bounds). -/
def matrixPrivateSimdTailBody : List InstrSimd :=
  [ .local_get 5
  , .local_get 3
  , .i32_ge_u
  , .br_if 1
  , .local_get 1
  , .local_get 5
  , .i32_const 2#32
  , .i32_shl
  , .i32_add
  , .i32_load { align := 2, offset := 0 }
  , .local_tee 7
  , .local_get 6
  , .i32_and
  , .local_get 7
  , .i32_eq
  , .local_set 9
  , .local_get 8
  , .local_get 5
  , .i32_add
  , .local_get 9
  , .i32_store8 { align := 0, offset := 0 }
  , .local_get 5
  , .i32_const 1#32
  , .i32_add
  , .local_set 5
  , .br 0 ]

/-- Outer `h`-loop body (broadcasts `avail[h]` into `v128` via `i64x2.splat`,
    runs 4-wide SIMD vector loop + scalar remainder tail). -/
def matrixPrivateSimdOuterBody : List InstrSimd :=
  [ .local_get 4
  , .local_get 2
  , .i32_ge_u
  , .br_if 1
  , .local_get 0
  , .local_get 4
  , .i32_const 2#32
  , .i32_shl
  , .i32_add
  , .i32_load { align := 2, offset := 0 }
  , .local_set 6
  , .local_get 6
  , .i64_extend_i32_u
  , .i64_const 32#64
  , .i64_shl
  , .local_get 6
  , .i64_extend_i32_u
  , .i64_or
  , .i64x2_splat
  , .local_set 11
  , .i32_const 0#32
  , .local_set 5
  , .block .empty [.loop .empty matrixPrivateSimdVecBody]
  , .block .empty [.loop .empty matrixPrivateSimdTailBody]
  , .local_get 8
  , .local_get 3
  , .i32_add
  , .local_set 8
  , .local_get 4
  , .i32_const 1#32
  , .i32_add
  , .local_set 4
  , .br 0 ]

def matrixPrivateSimdFrameBody : FuncBodySimd :=
  { locals := [{ count := 9, ty := .i32 }, { count := 3, ty := .v128 }]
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
      , .local_get 2
      , .i32_const 2#32
      , .i32_shl
      , .i32_add
      , .local_tee 1
      , .i32_load { align := 2, offset := 0 }
      , .local_set 3
      , .local_get 1
      , .i32_const 4#32
      , .i32_add
      , .local_set 1
      , .local_get 2
      , .local_get 3
      , .i32_mul
      , .local_tee 10
      , .i32_const 0x104000#32
      , .local_get 10
      , .i32_store { align := 2, offset := 0 }
      , .drop
      , .i32_const 0x002004#32
      , .local_set 0
      , .i32_const 0x104004#32
      , .local_set 8
      , .i32_const 0#32
      , .local_set 4
      , .block .empty [.loop .empty matrixPrivateSimdOuterBody]
      , .local_get 10
      , .i32_const 4#32
      , .i32_add ] }

def matrixPrivateSimdFrameMod : WasmSimdModule :=
  { types   := [{ params := [.i32, .i32], results := [.i32] }]
    funcs   := [0]
    memory  := some { minPages := 36, maxPages := 36 }
    exports := [ { name := "memory", desc := .mem 0 }
               , { name := "handle_frame", desc := .func 0 } ]
    codes   := [matrixPrivateSimdFrameBody] }

def matrixPrivateSimdFrameBytes : List UInt8 := encodeSimdModule matrixPrivateSimdFrameMod

/-! ## 2. Decode/Encode Round-Trip & Validation Proofs -/

theorem matrixPrivateSimdFrameMod_encodable : matrixPrivateSimdFrameMod.Encodable := by
  refine ⟨by decide, ?_, by decide, by decide, ?_, by decide, ?_, by decide, ?_,
          by decide +kernel, by decide, ?_, by decide +kernel⟩
  · intro ft hft; simp [matrixPrivateSimdFrameMod] at hft; subst hft; decide
  · intro f hf; simp [matrixPrivateSimdFrameMod] at hf; subst hf; decide
  · intro lim hlim; simp [matrixPrivateSimdFrameMod] at hlim; subst hlim; decide
  · intro e he; simp [matrixPrivateSimdFrameMod] at he
    rcases he with rfl | rfl <;> exact ⟨by decide +kernel, by decide, by decide +kernel⟩
  · intro fb hfb; simp [matrixPrivateSimdFrameMod] at hfb; subst hfb
    refine ⟨by decide, ?_, ?_, by decide +kernel⟩
    · intro d hd; simp [matrixPrivateSimdFrameBody] at hd
      rcases hd with rfl | rfl <;> decide
    · simp [matrixPrivateSimdFrameBody, matrixPrivateSimdOuterBody,
            matrixPrivateSimdVecBody, matrixPrivateSimdTailBody, simdMatrixLaneStore,
            InstrsSimdEncodable, InstrSimd.Encodable]

theorem matrixPrivateSimdFrameMod_decode_encode :
    decodeSimdModule matrixPrivateSimdFrameBytes = .ok matrixPrivateSimdFrameMod :=
  decodeSimdModule_encodeSimdModule matrixPrivateSimdFrameMod matrixPrivateSimdFrameMod_encodable

private theorem valInstrsSimd_step (m : WasmSimdModule) (locs : Array ValTypeSimd)
    (st st' : ValStateSimd) (i : InstrSimd) (rest : List InstrSimd)
    (h : validateInstrSimd m locs st i = .ok st') :
    validateInstrsSimd m locs st (i :: rest) = validateInstrsSimd m locs st' rest := by
  simp only [validateInstrsSimd, h, bind, Except.bind]

theorem matrixPrivateSimdFrameMod_valid :
    validateSimdModule matrixPrivateSimdFrameMod = .ok { mod := matrixPrivateSimdFrameMod } := by
  let loc14 : Array ValTypeSimd :=
    #[.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .v128, .v128, .v128]
  have hVec :
      validateInstrsSimd matrixPrivateSimdFrameMod loc14
        { vals := [],
          ctrls := [{ kind := .loop, endTypes := [], height := 0, unreachable := false },
                    { kind := .block, endTypes := [], height := 0, unreachable := false },
                    { kind := .loop, endTypes := [], height := 0, unreachable := false },
                    { kind := .block, endTypes := [], height := 0, unreachable := false },
                    { kind := .func, endTypes := [.i32], height := 0, unreachable := false }] }
        matrixPrivateSimdVecBody =
      .ok { vals := [],
            ctrls := [{ kind := .loop, endTypes := [], height := 0, unreachable := true },
                      { kind := .block, endTypes := [], height := 0, unreachable := false },
                      { kind := .loop, endTypes := [], height := 0, unreachable := false },
                      { kind := .block, endTypes := [], height := 0, unreachable := false },
                      { kind := .func, endTypes := [.i32], height := 0, unreachable := false }] } := by
    unfold matrixPrivateSimdVecBody simdMatrixLaneStore
    dsimp only [List.cons_append, List.nil_append]
    repeat (rw [valInstrsSimd_step _ _ _ _ _ _ rfl])
    rfl
  have hVecBlk :
      validateInstrSimd matrixPrivateSimdFrameMod loc14
        { vals := [],
          ctrls := [{ kind := .loop, endTypes := [], height := 0, unreachable := false },
                    { kind := .block, endTypes := [], height := 0, unreachable := false },
                    { kind := .func, endTypes := [.i32], height := 0, unreachable := false }] }
        (.block .empty [.loop .empty matrixPrivateSimdVecBody]) =
      .ok { vals := [],
            ctrls := [{ kind := .loop, endTypes := [], height := 0, unreachable := false },
                      { kind := .block, endTypes := [], height := 0, unreachable := false },
                      { kind := .func, endTypes := [.i32], height := 0, unreachable := false }] } := by
    simp only [validateInstrSimd, validateInstrsSimd, ValStateSimd.pushCtrl, BlockTypeSimd.resultTypes,
               List.length_nil, bind, Except.bind, pure, Except.pure]
    rw [hVec]; rfl
  have hTail :
      validateInstrsSimd matrixPrivateSimdFrameMod loc14
        { vals := [],
          ctrls := [{ kind := .loop, endTypes := [], height := 0, unreachable := false },
                    { kind := .block, endTypes := [], height := 0, unreachable := false },
                    { kind := .loop, endTypes := [], height := 0, unreachable := false },
                    { kind := .block, endTypes := [], height := 0, unreachable := false },
                    { kind := .func, endTypes := [.i32], height := 0, unreachable := false }] }
        matrixPrivateSimdTailBody =
      .ok { vals := [],
            ctrls := [{ kind := .loop, endTypes := [], height := 0, unreachable := true },
                      { kind := .block, endTypes := [], height := 0, unreachable := false },
                      { kind := .loop, endTypes := [], height := 0, unreachable := false },
                      { kind := .block, endTypes := [], height := 0, unreachable := false },
                      { kind := .func, endTypes := [.i32], height := 0, unreachable := false }] } := by
    unfold matrixPrivateSimdTailBody
    repeat (rw [valInstrsSimd_step _ _ _ _ _ _ rfl])
    rfl
  have hTailBlk :
      validateInstrSimd matrixPrivateSimdFrameMod loc14
        { vals := [],
          ctrls := [{ kind := .loop, endTypes := [], height := 0, unreachable := false },
                    { kind := .block, endTypes := [], height := 0, unreachable := false },
                    { kind := .func, endTypes := [.i32], height := 0, unreachable := false }] }
        (.block .empty [.loop .empty matrixPrivateSimdTailBody]) =
      .ok { vals := [],
            ctrls := [{ kind := .loop, endTypes := [], height := 0, unreachable := false },
                      { kind := .block, endTypes := [], height := 0, unreachable := false },
                      { kind := .func, endTypes := [.i32], height := 0, unreachable := false }] } := by
    simp only [validateInstrSimd, validateInstrsSimd, ValStateSimd.pushCtrl, BlockTypeSimd.resultTypes,
               List.length_nil, bind, Except.bind, pure, Except.pure]
    rw [hTail]; rfl
  have hOuter :
      validateInstrsSimd matrixPrivateSimdFrameMod loc14
        { vals := [],
          ctrls := [{ kind := .loop, endTypes := [], height := 0, unreachable := false },
                    { kind := .block, endTypes := [], height := 0, unreachable := false },
                    { kind := .func, endTypes := [.i32], height := 0, unreachable := false }] }
        matrixPrivateSimdOuterBody =
      .ok { vals := [],
            ctrls := [{ kind := .loop, endTypes := [], height := 0, unreachable := true },
                      { kind := .block, endTypes := [], height := 0, unreachable := false },
                      { kind := .func, endTypes := [.i32], height := 0, unreachable := false }] } := by
    unfold matrixPrivateSimdOuterBody
    repeat (first
      | rw [valInstrsSimd_step _ _ _ _ _ _ hVecBlk]
      | rw [valInstrsSimd_step _ _ _ _ _ _ hTailBlk]
      | rw [valInstrsSimd_step _ _ _ _ _ _ rfl])
    rfl
  have hOuterBlk :
      validateInstrSimd matrixPrivateSimdFrameMod loc14
        { vals := [], ctrls := [{ kind := .func, endTypes := [.i32], height := 0, unreachable := false }] }
        (.block .empty [.loop .empty matrixPrivateSimdOuterBody]) =
      .ok { vals := [], ctrls := [{ kind := .func, endTypes := [.i32], height := 0, unreachable := false }] } := by
    simp only [validateInstrSimd, validateInstrsSimd, ValStateSimd.pushCtrl, BlockTypeSimd.resultTypes,
               List.length_nil, bind, Except.bind, pure, Except.pure]
    rw [hOuter]; rfl
  have hAppend : ∀ (xs ys : List InstrSimd) (st st1 : ValStateSimd),
      validateInstrsSimd matrixPrivateSimdFrameMod loc14 st xs = .ok st1 →
      validateInstrsSimd matrixPrivateSimdFrameMod loc14 st (xs ++ ys) =
        validateInstrsSimd matrixPrivateSimdFrameMod loc14 st1 ys := by
    intro xs
    induction xs with
    | nil => intro ys st st1 h; injection h with heq; subst heq; rfl
    | cons i rest ih =>
      intro ys st st1 h
      simp only [List.cons_append, validateInstrsSimd, bind, Except.bind] at h ⊢
      cases hi : validateInstrSimd matrixPrivateSimdFrameMod loc14 st i with
      | error e => rw [hi] at h; cases h
      | ok st' => rw [hi] at h; exact ih ys st' st1 h
  have hfn : validateFuncSimd matrixPrivateSimdFrameMod 0 matrixPrivateSimdFrameBody = .ok () := by
    unfold validateFuncSimd
    have hty : matrixPrivateSimdFrameMod.types[0]? = some { params := [.i32, .i32], results := [.i32] } := rfl
    rw [hty]; dsimp only
    have hloc : expandLocalTypesSimd [.i32, .i32] matrixPrivateSimdFrameBody.locals = .ok loc14 := rfl
    rw [hloc]
    simp only [bind, Except.bind]
    let stInit : ValStateSimd :=
      { vals := [], ctrls := [{ kind := .func, endTypes := [.i32], height := 0, unreachable := false }] }
    let preInstrs : List InstrSimd :=
      [ .local_get 0, .i32_const 0#32, .i32_ne
      , .if_ .empty [.i32_const 0xFFFFFFFF#32, .return_] none
      , .local_get 1, .i32_const 8#32, .i32_lt_u
      , .if_ .empty [.i32_const 0xFFFFFFFE#32, .return_] none
      , .i32_const 0x002000#32, .i32_load { align := 2, offset := 0 }, .local_set 2
      , .i32_const 0x002004#32, .local_get 2, .i32_const 2#32, .i32_shl, .i32_add
      , .local_tee 1, .i32_load { align := 2, offset := 0 }, .local_set 3
      , .local_get 1, .i32_const 4#32, .i32_add, .local_set 1
      , .local_get 2, .local_get 3, .i32_mul, .local_tee 10
      , .i32_const 0x104000#32, .local_get 10, .i32_store { align := 2, offset := 0 }, .drop
      , .i32_const 0x002004#32, .local_set 0
      , .i32_const 0x104004#32, .local_set 8
      , .i32_const 0#32, .local_set 4 ]
    let postInstrs : List InstrSimd :=
      [ .block .empty [.loop .empty matrixPrivateSimdOuterBody]
      , .local_get 10, .i32_const 4#32, .i32_add ]
    have hPre : validateInstrsSimd matrixPrivateSimdFrameMod loc14 stInit preInstrs = .ok stInit := rfl
    have hBodySplit : matrixPrivateSimdFrameBody.body = preInstrs ++ postInstrs := rfl
    have hBodyEq :
        validateInstrsSimd matrixPrivateSimdFrameMod loc14 stInit matrixPrivateSimdFrameBody.body =
        .ok { vals := [some .i32],
              ctrls := [{ kind := .func, endTypes := [.i32], height := 0, unreachable := false }] } := by
      rw [hBodySplit, hAppend preInstrs postInstrs stInit stInit hPre]
      dsimp only [postInstrs]
      rw [valInstrsSimd_step _ _ _ _ _ _ hOuterBlk]
      rfl
    rw [hBodyEq]; rfl
  have hfl : validateFuncListSimd matrixPrivateSimdFrameMod [0] [matrixPrivateSimdFrameBody] = .ok () := by
    unfold validateFuncListSimd; rw [hfn]; rfl
  have hMod : validateSimdModule matrixPrivateSimdFrameMod =
      (validateFuncListSimd matrixPrivateSimdFrameMod [0] [matrixPrivateSimdFrameBody]).bind
        (fun _ => .ok { mod := matrixPrivateSimdFrameMod }) := rfl
  rw [hMod, hfl]; rfl

/-! ## 3. SIMD Bit-Level, Memory, and Array-14 Helpers -/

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
    rw [show ea + (a + b') = ea + a + b' by omega]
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
    intro p v hp hload; unfold WasmMem.loadBytesNat at hload
    simp only [hp, ↓reduceIte, Except.ok.injEq] at hload; exact hload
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
    rw [show ea + 4 + 4 = ea + 8 by omega] at s2
    rw [show ea + 8 + 4 = ea + 12 by omega] at s3
    change WasmMem.loadBytesNat.go mem ea (4 + 12) 0 = _
    rw [s1, s2, s3, loadBytesNat_go_shift mem ea 4 _, loadBytesNat_go_shift mem (ea + 4) 4 _,
        loadBytesNat_go_shift mem (ea + 8) 4 _, g0, g1, g2, g3]
    have hp4 : (256 ^ 4 : Nat) = 2 ^ 32 := by decide
    rw [hp4]; omega
  rw [h16]; rfl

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
          have hp : (2 ^ 32 : Nat) = 2 ^ idx * 2 ^ (32 - idx) := by rw [← Nat.pow_add]; congr 1; omega
          rw [hp, ← Nat.mul_assoc, Nat.mul_comm avail.toNat (2 ^ idx), Nat.mul_assoc,
              Nat.add_mul_div_left _ _ (Nat.two_pow_pos idx)]
        have heven : avail.toNat * 2 ^ (32 - idx) % 2 = 0 := by
          have h2 : 2 ^ (32 - idx) = 2 * 2 ^ (32 - idx - 1) := by rw [← Nat.pow_succ']; congr 1; omega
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
          rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hav hpow)]; decide
        have hdiv : (avail.toNat + avail.toNat * 2 ^ 32) / 2 ^ idx =
            avail.toNat / 2 ^ (idx - 32) := by
          have hp : (2 ^ idx : Nat) = 2 ^ 32 * 2 ^ (idx - 32) := by rw [← Nat.pow_add]; congr 1; omega
          rw [hp, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (by decide : 0 < 2 ^ 32),
              Nat.div_eq_of_lt hav, Nat.zero_add]
        simp only [hlt, decide_false, Bool.not_false, Bool.true_and, hltSub, hmsb, Bool.or_false]
        rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.testBit,
            Nat.shiftRight_eq_div_pow, hdiv]
        simp only [decide_true, Bool.true_and]
    change ((BitVec.zeroExtend 64 avail <<< 32) ||| BitVec.zeroExtend 64 avail).toNat = _
    rw [hlor, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold i64x2Splat mkI64x2 mkI32x4; rw [h64]; congr 1; omega

private theorem extractLaneI32x4_v128And (a b : BitVec 128) (l : Nat) :
    extractLaneI32x4 (v128And a b) l = extractLaneI32x4 a l &&& extractLaneI32x4 b l := by
  unfold extractLaneI32x4 v128And
  apply BitVec.eq_of_getLsbD_eq; intro idx hidx
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, hidx, decide_true, Bool.true_and]
  have htb : ∀ (x : BitVec 128), (x.toNat / 2 ^ (32 * l)).testBit idx = x.getLsbD (32 * l + idx) := by
    intro x; rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← Nat.pow_add]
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
  dsimp only; refine ⟨?_, ?_, ?_, ?_⟩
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

-- Array-14 lookup/update helpers
private theorem arr14_size (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : ValSimd) :
    (#[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13] : Array ValSimd).size = 14 := rfl
private theorem arr14_get0 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : ValSimd) : (#[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13])[0]? = some a0 := rfl
private theorem arr14_get1 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : ValSimd) : (#[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13])[1]? = some a1 := rfl
private theorem arr14_get2 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : ValSimd) : (#[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13])[2]? = some a2 := rfl
private theorem arr14_get3 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : ValSimd) : (#[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13])[3]? = some a3 := rfl
private theorem arr14_get4 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : ValSimd) : (#[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13])[4]? = some a4 := rfl
private theorem arr14_get5 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : ValSimd) : (#[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13])[5]? = some a5 := rfl
private theorem arr14_get6 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : ValSimd) : (#[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13])[6]? = some a6 := rfl
private theorem arr14_get7 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : ValSimd) : (#[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13])[7]? = some a7 := rfl
private theorem arr14_get8 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : ValSimd) : (#[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13])[8]? = some a8 := rfl
private theorem arr14_get9 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : ValSimd) : (#[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13])[9]? = some a9 := rfl
private theorem arr14_get10 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : ValSimd) : (#[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13])[10]? = some a10 := rfl
private theorem arr14_get11 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : ValSimd) : (#[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13])[11]? = some a11 := rfl
private theorem arr14_get12 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : ValSimd) : (#[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13])[12]? = some a12 := rfl
private theorem arr14_get13 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : ValSimd) : (#[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13])[13]? = some a13 := rfl

private theorem arr14_set0 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 v : ValSimd) : (#[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13]).set! 0 v = #[v, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13] := rfl
private theorem arr14_set1 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 v : ValSimd) : (#[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13]).set! 1 v = #[a0, v, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13] := rfl
private theorem arr14_set2 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 v : ValSimd) : (#[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13]).set! 2 v = #[a0, a1, v, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13] := rfl
private theorem arr14_set3 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 v : ValSimd) : (#[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13]).set! 3 v = #[a0, a1, a2, v, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13] := rfl
private theorem arr14_set4 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 v : ValSimd) : (#[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13]).set! 4 v = #[a0, a1, a2, a3, v, a5, a6, a7, a8, a9, a10, a11, a12, a13] := rfl
private theorem arr14_set5 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 v : ValSimd) : (#[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13]).set! 5 v = #[a0, a1, a2, a3, a4, v, a6, a7, a8, a9, a10, a11, a12, a13] := rfl
private theorem arr14_set6 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 v : ValSimd) : (#[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13]).set! 6 v = #[a0, a1, a2, a3, a4, a5, v, a7, a8, a9, a10, a11, a12, a13] := rfl
private theorem arr14_set7 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 v : ValSimd) : (#[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13]).set! 7 v = #[a0, a1, a2, a3, a4, a5, a6, v, a8, a9, a10, a11, a12, a13] := rfl
private theorem arr14_set8 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 v : ValSimd) : (#[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13]).set! 8 v = #[a0, a1, a2, a3, a4, a5, a6, a7, v, a9, a10, a11, a12, a13] := rfl
private theorem arr14_set9 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 v : ValSimd) : (#[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13]).set! 9 v = #[a0, a1, a2, a3, a4, a5, a6, a7, a8, v, a10, a11, a12, a13] := rfl
private theorem arr14_set10 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 v : ValSimd) : (#[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13]).set! 10 v = #[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, v, a11, a12, a13] := rfl
private theorem arr14_set11 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 v : ValSimd) : (#[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13]).set! 11 v = #[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, v, a12, a13] := rfl
private theorem arr14_set12 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 v : ValSimd) : (#[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13]).set! 12 v = #[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, v, a13] := rfl
private theorem arr14_set13 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 v : ValSimd) : (#[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13]).set! 13 v = #[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, v] := rfl

private theorem bv32_add_s (a b : Nat) (h : a + b < 2 ^ 32) :
    BitVec.ofNat 32 a + BitVec.ofNat 32 b = BitVec.ofNat 32 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show a < 2 ^ 32 by omega),
        Nat.mod_eq_of_lt (show b < 2 ^ 32 by omega), Nat.mod_eq_of_lt h]

private theorem bv32_mul_s (a b : Nat) (h : a * b < 2 ^ 32) :
    BitVec.ofNat 32 a * BitVec.ofNat 32 b = BitVec.ofNat 32 (a * b) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem bv32_shl2_s (k : Nat) (hk : 4 * k < 2 ^ 32) :
    (BitVec.ofNat 32 k).shiftLeft ((2#32 : BitVec 32).toNat % 32) = BitVec.ofNat 32 (4 * k) := by
  apply BitVec.eq_of_toNat_eq
  change (BitVec.ofNat 32 k <<< 2).toNat = (BitVec.ofNat 32 (4 * k)).toNat
  simp [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show k < 2 ^ 32 by omega), Nat.mod_eq_of_lt hk, Nat.shiftLeft_eq]
  omega

private theorem bv32_zero_bne_zero_s : ((0#32 : BitVec 32) != 0#32) = false := rfl

private theorem maskBv32_eq_byte_s (avail req : BitVec 32) :
    (if (req &&& avail) == req then (1#32 : BitVec 32) else 0#32).toNat =
      (scalarMaskByte avail req).toNat := by
  unfold scalarMaskByte; cases ((req &&& avail) == req) <;> rfl

private theorem setIfInBounds_getD_eq_s (a : Array UInt8) (i : Nat) (v : UInt8) (hi : i < a.size) :
    (a.set! i v).getD i 0 = v := by
  simp [Array.getD, hi]

private theorem setIfInBounds_getD_ne_s (a : Array UInt8) (i j : Nat) (v : UInt8) (hne : i ≠ j) :
    (a.set! i v).getD j 0 = a.getD j 0 := by
  by_cases hj : j < a.size
  · simp [Array.getD, hj, hne]
  · simp [Array.getD, hj]

private theorem storeBytesNat_1_s (mem : WasmMem) (addr : Nat) (b : UInt8)
    (hFit : addr + 1 ≤ mem.bytes.size) :
    ∃ mem',
      mem.storeBytesNat addr 1 b.toNat = .ok mem' ∧
      mem'.bytes.size = mem.bytes.size ∧
      mem'.bytes.getD addr 0 = b ∧
      (∀ p, p ≠ addr → mem'.bytes.getD p 0 = mem.bytes.getD p 0) := by
  unfold WasmMem.storeBytesNat; simp only [hFit, ↓reduceIte]
  let a1 := mem.bytes.set! addr (UInt8.ofNat (b.toNat % 256))
  have hGo : WasmMem.storeBytesNat.go addr 1 0 b.toNat mem.bytes = a1 := by
    unfold WasmMem.storeBytesNat.go; simp only [show (0 : Nat) < 1 by decide, ↓reduceIte, Nat.add_zero]
    unfold WasmMem.storeBytesNat.go; simp only [show ¬ ((1 : Nat) < 1) by decide, ↓reduceIte]; rfl
  refine ⟨{ mem with bytes := a1 }, by rw [hGo], by simp [a1], ?_, ?_⟩
  · change a1.getD addr 0 = b
    rw [setIfInBounds_getD_eq_s _ _ _ (by omega)]
    have hlt : b.toNat < 256 := b.toBitVec.isLt
    rw [Nat.mod_eq_of_lt hlt]; exact UInt8.ofNat_toNat
  · intro p hp; change a1.getD p 0 = mem.bytes.getD p 0
    exact setIfInBounds_getD_ne_s _ _ _ _ (Ne.symm hp)

private theorem storeBytesNat_4_s (mem : WasmMem) (base : Nat) (x : BitVec 32)
    (hFit : base + 4 ≤ mem.bytes.size) :
    ∃ mem',
      mem.storeBytesNat base 4 x.toNat = .ok mem' ∧
      mem'.bytes.size = mem.bytes.size ∧
      readBytes mem' base 4 = encodeU32LE x ∧
      (∀ addr, addr < base ∨ base + 4 ≤ addr → mem'.bytes.getD addr 0 = mem.bytes.getD addr 0) := by
  unfold WasmMem.storeBytesNat; simp only [hFit, ↓reduceIte]
  let a0 := mem.bytes.set! base (UInt8.ofNat (x.toNat % 256))
  let a1 := a0.set! (base + 1) (UInt8.ofNat ((x.toNat / 256) % 256))
  let a2 := a1.set! (base + 2) (UInt8.ofNat ((x.toNat / 256 / 256) % 256))
  let a3 := a2.set! (base + 3) (UInt8.ofNat ((x.toNat / 256 / 256 / 256) % 256))
  have hs0 : a0.size = mem.bytes.size := by simp [a0]
  have hs1 : a1.size = mem.bytes.size := by simp [a1, hs0]
  have hs2 : a2.size = mem.bytes.size := by simp [a2, hs1]
  have hs3 : a3.size = mem.bytes.size := by simp [a3, hs2]
  have hGo : WasmMem.storeBytesNat.go base 4 0 x.toNat mem.bytes = a3 := by
    unfold WasmMem.storeBytesNat.go; simp only [show (0 : Nat) < 4 by decide, ↓reduceIte, Nat.add_zero]
    unfold WasmMem.storeBytesNat.go; simp only [show (1 : Nat) < 4 by decide, ↓reduceIte]
    unfold WasmMem.storeBytesNat.go; simp only [show (2 : Nat) < 4 by decide, ↓reduceIte]
    unfold WasmMem.storeBytesNat.go; simp only [show (3 : Nat) < 4 by decide, ↓reduceIte]
    unfold WasmMem.storeBytesNat.go; simp only [show ¬ ((4 : Nat) < 4) by decide, ↓reduceIte]; rfl
  refine ⟨{ mem with bytes := a3 }, by rw [hGo], hs3, ?_, ?_⟩
  · change [a3.getD base 0, a3.getD (base + 1) 0, a3.getD (base + 1 + 1) 0, a3.getD (base + 1 + 1 + 1) 0] =
      encodeU32LE x
    rw [show base + 1 + 1 = base + 2 by omega, show base + 2 + 1 = base + 3 by omega]
    have hg0 : a3.getD base 0 = UInt8.ofNat (x.toNat % 256) := by
      rw [setIfInBounds_getD_ne_s _ _ _ _ (by omega), setIfInBounds_getD_ne_s _ _ _ _ (by omega),
          setIfInBounds_getD_ne_s _ _ _ _ (by omega), setIfInBounds_getD_eq_s _ _ _ (by omega)]
    have hg1 : a3.getD (base + 1) 0 = UInt8.ofNat ((x.toNat / 256) % 256) := by
      rw [setIfInBounds_getD_ne_s _ _ _ _ (by omega), setIfInBounds_getD_ne_s _ _ _ _ (by omega),
          setIfInBounds_getD_eq_s _ _ _ (by omega)]
    have hg2 : a3.getD (base + 2) 0 = UInt8.ofNat ((x.toNat / 256 / 256) % 256) := by
      rw [setIfInBounds_getD_ne_s _ _ _ _ (by omega), setIfInBounds_getD_eq_s _ _ _ (by omega)]
    have hg3 : a3.getD (base + 3) 0 = UInt8.ofNat ((x.toNat / 256 / 256 / 256) % 256) :=
      setIfInBounds_getD_eq_s _ _ _ (by omega)
    rw [hg0, hg1, hg2, hg3]; unfold encodeU32LE
    simp only [show x.toNat / 256 / 256 = x.toNat / 65536 by omega,
               show x.toNat / 65536 / 256 = x.toNat / 16777216 by omega]
  · intro addr hOut; change a3.getD addr 0 = mem.bytes.getD addr 0
    rw [setIfInBounds_getD_ne_s _ _ _ _ (by omega), setIfInBounds_getD_ne_s _ _ _ _ (by omega),
        setIfInBounds_getD_ne_s _ _ _ _ (by omega), setIfInBounds_getD_ne_s _ _ _ _ (by omega)]

private theorem readBytes_append_s (mem : WasmMem) (base n m : Nat) :
    readBytes mem base (n + m) = readBytes mem base n ++ readBytes mem (base + n) m := by
  induction n generalizing base with
  | zero => simp [readBytes]
  | succ k ih =>
    rw [show k + 1 + m = (k + m) + 1 by omega]; simp only [readBytes, List.cons_append]
    congr 1; rw [ih (base + 1), show base + 1 + k = base + (k + 1) by omega]

private theorem readBytes_pointwise_s (m1 m2 : WasmMem) (base n : Nat)
    (h : ∀ k, k < n → m1.bytes.getD (base + k) 0 = m2.bytes.getD (base + k) 0) :
    readBytes m1 base n = readBytes m2 base n := by
  induction n generalizing base with
  | zero => rfl
  | succ k ih =>
    simp only [readBytes]; congr 1
    · simpa using h 0 (by omega)
    · exact ih (base + 1) (fun j hj => by
        have := h (j + 1) (by omega); rwa [show base + (j + 1) = (base + 1) + j by omega] at this)

private theorem readBytes_list_s (mem : WasmMem) (base : Nat) (xs : List UInt8)
    (h : ∀ (j : Nat) (hj : j < xs.length), mem.bytes.getD (base + j) 0 = xs[j]'hj) :
    readBytes mem base xs.length = xs := by
  induction xs generalizing base with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.length_cons, readBytes]; congr 1
    · simpa using h 0 (Nat.zero_lt_succ rest.length)
    · exact ih (base + 1) (fun j hj => by
        have := h (j + 1) (Nat.succ_lt_succ hj)
        rwa [show base + (j + 1) = (base + 1) + j by omega] at this)

private theorem prepared_loads_s (initMem : WasmMem)
    (avail req : List (BitVec 32)) (entropyBytes : List UInt8)
    (hH : avail.length ≤ 8) (hJ : req.length ≤ 8)
    (hSz : initMem.bytes.size = standardPrivateLayout.memBytes) :
    let inputBytes :=
      encodeU32LE (BitVec.ofNat 32 avail.length) ++ avail.flatMap encodeU32LE ++
      encodeU32LE (BitVec.ofNat 32 req.length) ++ req.flatMap encodeU32LE
    let m0 := preparePrivateMem standardPrivateLayout initMem [] inputBytes entropyBytes
    m0.loadBytesNat 0x002000 4 = .ok avail.length ∧
    m0.loadBytesNat (0x002004 + 4 * avail.length) 4 = .ok req.length ∧
    (∀ (h : Nat) (hh : h < avail.length),
      m0.loadBytesNat (0x002004 + 4 * h) 4 = .ok (avail[h]'hh).toNat) ∧
    (∀ (j : Nat) (hj : j < req.length),
      m0.loadBytesNat (0x002008 + 4 * avail.length + 4 * j) 4 = .ok (req[j]'hj).toNat) := by
  intro inputBytes m0
  have hmemEq : standardPrivateLayout.memBytes = 2359296 := rfl
  have hm0Def : m0 = writeBytes (writeBytes (writeBytes initMem 0x001000 []) 0x002000 inputBytes)
      0x20A000 entropyBytes := rfl
  let mPre := writeBytes initMem 0x001000 []
  let mIn := writeBytes mPre 0x002000 inputBytes
  have hPreSz : mPre.bytes.size = 2359296 := by rw [writeBytes_size]; omega
  have hInSz : mIn.bytes.size = 2359296 := by rw [writeBytes_size]; exact hPreSz
  have hm0Sz : m0.bytes.size = 2359296 := by rw [hm0Def, writeBytes_size]; exact hInSz
  have writeBytes_app : ∀ (m : WasmMem) (base : Nat) (xs ys : List UInt8),
      writeBytes m base (xs ++ ys) = writeBytes (writeBytes m base xs) (base + xs.length) ys := by
    intro m base xs ys
    induction xs generalizing m base with
    | nil => simp [writeBytes]
    | cons x rest ih =>
      simp only [List.cons_append, List.length_cons, writeBytes]
      rw [ih, show base + 1 + rest.length = base + (rest.length + 1) by omega]
  have u8_mod : ∀ n : Nat, (UInt8.ofNat n).toNat = n % 256 := fun n => by
    change (BitVec.ofNat 8 n).toNat = n % 256; simp [BitVec.toNat_ofNat]
  have load4 : ∀ (mem : WasmMem) (base : Nat) (x : BitVec 32), base + 4 ≤ mem.bytes.size →
      (writeBytes mem base (encodeU32LE x)).loadBytesNat base 4 = .ok x.toNat := by
    intro mem base x hFit
    have hsz := writeBytes_size mem base (encodeU32LE x)
    unfold WasmMem.loadBytesNat; simp only [show base + 4 ≤ (writeBytes mem base (encodeU32LE x)).bytes.size by omega, ↓reduceIte]
    unfold WasmMem.loadBytesNat.go; unfold WasmMem.loadBytesNat.go
    unfold WasmMem.loadBytesNat.go; unfold WasmMem.loadBytesNat.go
    unfold WasmMem.loadBytesNat.go
    have hlen : (encodeU32LE x).length = 4 := rfl
    have h0 := writeBytes_getD_inside mem base (encodeU32LE x) 0 (by omega) (by omega)
    have h1 := writeBytes_getD_inside mem base (encodeU32LE x) 1 (by omega) (by omega)
    have h2 := writeBytes_getD_inside mem base (encodeU32LE x) 2 (by omega) (by omega)
    have h3 := writeBytes_getD_inside mem base (encodeU32LE x) 3 (by omega) (by omega)
    simp only [Nat.add_zero] at h0 ⊢
    rw [h0, h1, h2, h3]
    have hlt := x.isLt
    change Except.ok ((((0 * 256 + (UInt8.ofNat ((x.toNat / 16777216) % 256)).toNat) * 256 +
      (UInt8.ofNat ((x.toNat / 65536) % 256)).toNat) * 256 +
      (UInt8.ofNat ((x.toNat / 256) % 256)).toNat) * 256 +
      (UInt8.ofNat (x.toNat % 256)).toNat) = Except.ok x.toNat
    rw [u8_mod, u8_mod, u8_mod, u8_mod]; congr 1; omega
  have loadFm : ∀ (mem : WasmMem) (base : Nat) (xs : List (BitVec 32)),
      base + 4 * xs.length ≤ mem.bytes.size →
      ∀ (k : Nat) (hk : k < xs.length),
        (writeBytes mem base (xs.flatMap encodeU32LE)).loadBytesNat (base + 4 * k) 4 = .ok (xs[k]'hk).toNat := by
    intro mem base xs
    induction xs generalizing mem base with
    | nil => intro _ k hk; simp at hk
    | cons x rest ih =>
      intro hFit k hk
      simp only [List.flatMap_cons, List.length_cons] at hFit ⊢
      rw [writeBytes_app]
      have hxlen : (encodeU32LE x).length = 4 := rfl
      have hsz1 := writeBytes_size mem base (encodeU32LE x)
      cases k with
      | zero =>
        simp only [Nat.mul_zero, Nat.add_zero, List.getElem_cons_zero]
        have hsz2 := writeBytes_size (writeBytes mem base (encodeU32LE x)) (base + (encodeU32LE x).length) (rest.flatMap encodeU32LE)
        rw [loadBytesNat_congr_pointwise _ (writeBytes mem base (encodeU32LE x)) base 4 (by omega) hsz2.symm]
        · exact load4 mem base x (by omega)
        · intro off hoff; rw [hxlen]; exact writeBytes_getD_outside _ _ _ _ (Or.inl (by omega))
      | succ k' =>
        simp only [List.getElem_cons_succ]
        have hk' : k' < rest.length := by simp only [List.length_cons] at hk; omega
        rw [hxlen, show base + 4 * (k' + 1) = (base + 4) + 4 * k' by omega]
        exact ih (writeBytes mem base (encodeU32LE x)) (base + 4) (by omega) k' hk'
  have hm0EqIn : ∀ ea, ea + 4 ≤ 0x20A000 → m0.loadBytesNat ea 4 = mIn.loadBytesNat ea 4 := by
    intro ea hea
    rw [loadBytesNat_congr_pointwise m0 mIn ea 4 (by omega) (by omega)]
    intro k hk; exact writeBytes_getD_outside mIn 0x20A000 entropyBytes (ea + k) (Or.inl (by omega))
  have hmInSplit :
      mIn = writeBytes (writeBytes (writeBytes (writeBytes mPre 0x002000
        (encodeU32LE (BitVec.ofNat 32 avail.length))) 0x002004 (avail.flatMap encodeU32LE))
        (0x002004 + 4 * avail.length) (encodeU32LE (BitVec.ofNat 32 req.length)))
        (0x002008 + 4 * avail.length) (req.flatMap encodeU32LE) := by
    dsimp only [mIn, inputBytes]
    rw [writeBytes_app, writeBytes_app, writeBytes_app]
    simp only [show (encodeU32LE (BitVec.ofNat 32 avail.length)).length = 4 from rfl,
               show (encodeU32LE (BitVec.ofNat 32 req.length)).length = 4 from rfl,
               flatMap_encodeU32LE_length, List.length_append]
    rw [show 0x002000 + 4 = 0x002004 from rfl,
        show 0x002000 + (4 + 4 * avail.length) = 0x002004 + 4 * avail.length by omega,
        show 0x002000 + (4 + 4 * avail.length + 4) = 0x002008 + 4 * avail.length by omega]
  let mA := writeBytes mPre 0x002000 (encodeU32LE (BitVec.ofNat 32 avail.length))
  let mB := writeBytes mA 0x002004 (avail.flatMap encodeU32LE)
  let mC := writeBytes mB (0x002004 + 4 * avail.length) (encodeU32LE (BitVec.ofNat 32 req.length))
  have hmASz : mA.bytes.size = 2359296 := by rw [writeBytes_size]; exact hPreSz
  have hmBSz : mB.bytes.size = 2359296 := by rw [writeBytes_size]; exact hmASz
  have hmCSz : mC.bytes.size = 2359296 := by rw [writeBytes_size]; exact hmBSz
  have hInEq : mIn = writeBytes mC (0x002008 + 4 * avail.length) (req.flatMap encodeU32LE) := hmInSplit
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hm0EqIn _ (by omega), hInEq]
    rw [loadBytesNat_congr_pointwise _ mA 0x002000 4 (by rw [writeBytes_size, hmCSz]; omega)
          (by rw [hmASz, writeBytes_size, hmCSz])]
    · have h1 := load4 mPre 0x002000 (BitVec.ofNat 32 avail.length) (by omega)
      simpa [mA, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show avail.length < 2 ^ 32 by omega)] using h1
    · intro k hk
      rw [writeBytes_getD_outside _ _ _ _ (Or.inl (by omega)),
          writeBytes_getD_outside _ _ _ _ (Or.inl (by omega)),
          writeBytes_getD_outside _ _ _ _ (Or.inl (by omega))]
  · rw [hm0EqIn _ (by omega), hInEq]
    rw [loadBytesNat_congr_pointwise _ mC (0x002004 + 4 * avail.length) 4
          (by rw [writeBytes_size, hmCSz]; omega) (by rw [hmCSz, writeBytes_size, hmCSz])]
    · have h1 := load4 mB (0x002004 + 4 * avail.length) (BitVec.ofNat 32 req.length) (by omega)
      simpa [mC, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show req.length < 2 ^ 32 by omega)] using h1
    · intro k hk; exact writeBytes_getD_outside _ _ _ _ (Or.inl (by omega))
  · intro h hh
    rw [hm0EqIn _ (by omega), hInEq]
    rw [loadBytesNat_congr_pointwise _ mB (0x002004 + 4 * h) 4
          (by rw [writeBytes_size, hmCSz]; omega) (by rw [hmBSz, writeBytes_size, hmCSz])]
    · exact loadFm mA 0x002004 avail (by omega) h hh
    · intro k hk
      rw [writeBytes_getD_outside _ _ _ _ (Or.inl (by omega)),
          writeBytes_getD_outside _ _ _ _ (Or.inl (by omega))]
  · intro j hj
    rw [hm0EqIn _ (by omega), hInEq]
    exact loadFm mC (0x002008 + 4 * avail.length) req (by omega) j hj

/-! ## 4. Symbolic Execution Proofs (4-Wide SIMD Vec Loop, Tail Loop, Outer Loop, `handle_frame`) -/

private theorem runSimdObsAux_succ (m : WasmSimdModule) (fuel : Nat) (st : ExecStateSimd)
    (obs : List WasmSimdObsEvent) :
    runSimdObsAux m (fuel + 1) st obs =
      match stepSimdObs m st with
      | .cont st' evs => runSimdObsAux m fuel st' (evs.reverse ++ obs)
      | .halt vs mem cost evs => .ok vs mem cost (evs.reverse ++ obs).reverse
      | .trap msg mem cost evs => .trap msg mem cost (evs.reverse ++ obs).reverse := rfl

/-- 4-wide SIMD vector loop invariant: starting at `j` with `j + 4 * q ≤ J` and `J - (j + 4 * q) < 4`,
    runs `q` 4-lane vectorized iterations (`64 * q + 6` steps), writes `scalarMaskByte availH req[k]`
    for all `j ≤ k < j + 4 * q`, adds `{ alu := 50 * q + 5, mem := 5 * q, branch := 2 * q + 1, simd := 7 * q }`,
    and preserves all bytes outside `[rowOut + j, rowOut + j + 4 * q)`. -/
private theorem simd_vec_loop_ind
    (req : List (BitVec 32)) (availH : BitVec 32)
    (H J h rowOut reqPtr : Nat)
    (hJ : J = req.length) (hJle : J ≤ 8)
    (hRowBound : 0x104004 ≤ rowOut ∧ rowOut + J ≤ 0x104044)
    (hReqPtrBound : reqPtr + 4 * J ≤ 0x002100)
    (outLoopFr outBlkFr fnFr : LabelFrameSimd)
    (q j : Nat) (hqLe : j + 4 * q ≤ J) (hqRem : J - (j + 4 * q) < 4) :
    ∀ (mem : WasmMem),
      mem.bytes.size = 2359296 →
      (∀ (k : Nat) (hk : k < req.length),
        mem.loadBytesNat (reqPtr + 4 * k) 4 = .ok (req[k]'hk).toNat) →
      ∀ (v7 v9 : BitVec 32) (v12 v13 : BitVec 128) (cost : WasmSimdCostVec) (obs : List WasmSimdObsEvent),
      ∃ (mem' : WasmMem) (v9' : BitVec 32) (v12' v13' : BitVec 128) (obs' : List WasmSimdObsEvent),
        mem'.bytes.size = 2359296 ∧
        (∀ (k : Nat) (hk : k < req.length), j ≤ k → k < j + 4 * q →
          mem'.bytes.getD (rowOut + k) 0 = scalarMaskByte availH (req[k]'hk)) ∧
        (∀ p, p < rowOut + j ∨ rowOut + j + 4 * q ≤ p →
          mem'.bytes.getD p 0 = mem.bytes.getD p 0) ∧
        (∀ fuel,
          runSimdObsAux matrixPrivateSimdFrameMod (64 * q + 6 + fuel)
            { mem := mem, cost := cost,
              frames := [{ locals := #[.i32 0x002004#32, .i32 (BitVec.ofNat 32 reqPtr),
                                       .i32 (BitVec.ofNat 32 H), .i32 (BitVec.ofNat 32 J),
                                       .i32 (BitVec.ofNat 32 h), .i32 (BitVec.ofNat 32 j),
                                       .i32 availH, .i32 v7, .i32 (BitVec.ofNat 32 rowOut),
                                       .i32 v9, .i32 (BitVec.ofNat 32 (H * J)),
                                       .v128 (mkI32x4 availH availH availH availH),
                                       .v128 v12, .v128 v13],
                           resultArity := 1,
                           labels := [{ kind := .loop matrixPrivateSimdVecBody, arity := 0, resultArity := 0,
                                        vals := [], rest := matrixPrivateSimdVecBody },
                                      { kind := .block, arity := 0, resultArity := 0, vals := [], rest := [] },
                                      outLoopFr, outBlkFr, fnFr] }] } obs =
          runSimdObsAux matrixPrivateSimdFrameMod fuel
            { mem := mem',
              cost := { alu := cost.alu + 51 * q + 5
                        mem := cost.mem + 5 * q
                        branch := cost.branch + 2 * q + 1
                        mulDiv := cost.mulDiv
                        call := cost.call
                        simd := cost.simd + 7 * q },
              frames := [{ locals := #[.i32 0x002004#32, .i32 (BitVec.ofNat 32 reqPtr),
                                       .i32 (BitVec.ofNat 32 H), .i32 (BitVec.ofNat 32 J),
                                       .i32 (BitVec.ofNat 32 h), .i32 (BitVec.ofNat 32 (j + 4 * q)),
                                       .i32 availH, .i32 v7, .i32 (BitVec.ofNat 32 rowOut),
                                       .i32 v9', .i32 (BitVec.ofNat 32 (H * J)),
                                       .v128 (mkI32x4 availH availH availH availH),
                                       .v128 v12', .v128 v13'],
                           resultArity := 1,
                           labels := [outLoopFr, outBlkFr, fnFr] }] } obs') := by
  induction q generalizing j with
  | zero =>
    intro mem hSz _ v7 v9 v12 v13 cost obs
    refine ⟨mem, v9, v12, v13, WasmSimdObsEvent.br 1 :: WasmSimdObsEvent.branch true :: obs,
            hSz, fun _ _ h1 h2 => by omega, fun _ _ => rfl, fun fuel => ?_⟩
    have hAdd4 : BitVec.ofNat 32 j + (4#32 : BitVec 32) = BitVec.ofNat 32 (j + 4) := bv32_add_s j 4 (by omega)
    have hGtTrue : decide ((BitVec.ofNat 32 (j + 4)).toNat > (BitVec.ofNat 32 J).toNat) = true := by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show j + 4 < 2 ^ 32 by omega),
            Nat.mod_eq_of_lt (show J < 2 ^ 32 by omega)]; omega
    rw [show 64 * 0 + 6 + fuel = fuel + 1 + 1 + 1 + 1 + 1 + 1 by omega]
    unfold matrixPrivateSimdVecBody simdMatrixLaneStore
    dsimp only [List.cons_append, List.nil_append]
    rw [runSimdObsAux_succ]; simp only [stepSimdObs, arr14_get5, updateTopLabelSimd]
    rw [runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
    rw [runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd, hAdd4]
    rw [runSimdObsAux_succ]; simp only [stepSimdObs, arr14_get3, updateTopLabelSimd]
    rw [runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd, boolToI32Simd, hGtTrue, ↓reduceIte]
    rw [runSimdObsAux_succ]; simp only [stepSimdObs, show ((1#32 : BitVec 32) != 0#32) = true from rfl,
                                            ↓reduceIte, execBranchSimd, List.getElem?_cons_succ, List.getElem?_cons_zero,
                                            List.drop_succ_cons, List.drop_zero, List.length_nil, Nat.not_lt_zero,
                                            List.take_zero, List.nil_append, List.reverse_cons, List.reverse_nil,
                                            List.cons_append]
    have hCEq : (((((cost.add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { branch := 1 } =
        { alu := cost.alu + 51 * 0 + 5, mem := cost.mem + 5 * 0, branch := cost.branch + 2 * 0 + 1,
          mulDiv := cost.mulDiv, call := cost.call, simd := cost.simd + 7 * 0 } := by
      simp only [WasmSimdCostVec.add]; congr 1 <;> omega
    rw [hCEq, show j + 4 * 0 = j by omega]
  | succ q' ih =>
    intro mem hSz hLoadReq v7 v9 v12 v13 cost obs
    have h0Lt : j < req.length := by omega
    have h1Lt : j + 1 < req.length := by omega
    have h2Lt : j + 2 < req.length := by omega
    have h3Lt : j + 3 < req.length := by omega
    let r0 := req[j]'h0Lt
    let r1 := req[j + 1]'h1Lt
    let r2 := req[j + 2]'h2Lt
    let r3 := req[j + 3]'h3Lt
    let vreq := mkI32x4 r0 r1 r2 r3
    let vavail := mkI32x4 availH availH availH availH
    let veq := i32x4Eq (v128And vreq vavail) vreq
    have hLanes := simd_lane_match_eq r0 r1 r2 r3 availH
    have hl0 : extractLaneI32x4 (i32x4Eq (v128And vreq (mkI32x4 availH availH availH availH)) vreq) 0 &&& 1#32 =
        if (r0 &&& availH) == r0 then 1#32 else 0#32 := hLanes.1
    have hl1 : extractLaneI32x4 (i32x4Eq (v128And vreq (mkI32x4 availH availH availH availH)) vreq) 1 &&& 1#32 =
        if (r1 &&& availH) == r1 then 1#32 else 0#32 := hLanes.2.1
    have hl2 : extractLaneI32x4 (i32x4Eq (v128And vreq (mkI32x4 availH availH availH availH)) vreq) 2 &&& 1#32 =
        if (r2 &&& availH) == r2 then 1#32 else 0#32 := hLanes.2.2.1
    have hl3 : extractLaneI32x4 (i32x4Eq (v128And vreq (mkI32x4 availH availH availH availH)) vreq) 3 &&& 1#32 =
        if (r3 &&& availH) == r3 then 1#32 else 0#32 := hLanes.2.2.2
    have hAdd4 : BitVec.ofNat 32 j + (4#32 : BitVec 32) = BitVec.ofNat 32 (j + 4) := bv32_add_s j 4 (by omega)
    have hGtFalse : decide ((BitVec.ofNat 32 (j + 4)).toNat > (BitVec.ofNat 32 J).toNat) = false := by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show j + 4 < 2 ^ 32 by omega),
            Nat.mod_eq_of_lt (show J < 2 ^ 32 by omega)]; omega
    have hShl := bv32_shl2_s j (by omega)
    have hVReqEa : (BitVec.ofNat 32 reqPtr + BitVec.ofNat 32 (4 * j)).toNat + 0 = reqPtr + 4 * j := by
      rw [bv32_add_s reqPtr (4 * j) (by omega), Nat.add_zero]
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show reqPtr + 4 * j < 2 ^ 32 by omega)]
    have hRdV : readV128 mem (reqPtr + 4 * j) = .ok vreq :=
      readV128_four_u32s mem (reqPtr + 4 * j) r0 r1 r2 r3 (by omega)
        (hLoadReq j h0Lt)
        (by rw [show reqPtr + 4 * j + 4 = reqPtr + 4 * (j + 1) by omega]; exact hLoadReq (j + 1) h1Lt)
        (by rw [show reqPtr + 4 * j + 8 = reqPtr + 4 * (j + 2) by omega]; exact hLoadReq (j + 2) h2Lt)
        (by rw [show reqPtr + 4 * j + 12 = reqPtr + 4 * (j + 3) by omega]; exact hLoadReq (j + 3) h3Lt)
    have hOutEa0 : (BitVec.ofNat 32 rowOut + BitVec.ofNat 32 j).toNat + 0 = rowOut + j := by
      rw [bv32_add_s rowOut j (by omega), Nat.add_zero]
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show rowOut + j < 2 ^ 32 by omega)]
    have hOutEa1 : (BitVec.ofNat 32 rowOut + BitVec.ofNat 32 j).toNat + 1 = rowOut + j + 1 := by
      rw [bv32_add_s rowOut j (by omega)]
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show rowOut + j < 2 ^ 32 by omega)]
    have hOutEa2 : (BitVec.ofNat 32 rowOut + BitVec.ofNat 32 j).toNat + 2 = rowOut + j + 2 := by
      rw [bv32_add_s rowOut j (by omega)]
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show rowOut + j < 2 ^ 32 by omega)]
    have hOutEa3 : (BitVec.ofNat 32 rowOut + BitVec.ofNat 32 j).toNat + 3 = rowOut + j + 3 := by
      rw [bv32_add_s rowOut j (by omega)]
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show rowOut + j < 2 ^ 32 by omega)]
    obtain ⟨m1, hSt0, hm1Sz, hm1At, hm1Out⟩ := storeBytesNat_1_s mem (rowOut + j) (scalarMaskByte availH r0) (by omega)
    obtain ⟨m2, hSt1, hm2Sz, hm2At, hm2Out⟩ := storeBytesNat_1_s m1 (rowOut + j + 1) (scalarMaskByte availH r1) (by omega)
    obtain ⟨m3, hSt2, hm3Sz, hm3At, hm3Out⟩ := storeBytesNat_1_s m2 (rowOut + j + 2) (scalarMaskByte availH r2) (by omega)
    obtain ⟨m4, hSt3, hm4Sz, hm4At, hm4Out⟩ := storeBytesNat_1_s m3 (rowOut + j + 3) (scalarMaskByte availH r3) (by omega)
    have hSt0' : mem.storeBytesNat (rowOut + j) 1 (if (r0 &&& availH) == r0 then (1#32 : BitVec 32) else 0#32).toNat = .ok m1 := by
      rw [maskBv32_eq_byte_s]; exact hSt0
    have hSt1' : m1.storeBytesNat (rowOut + j + 1) 1 (if (r1 &&& availH) == r1 then (1#32 : BitVec 32) else 0#32).toNat = .ok m2 := by
      rw [maskBv32_eq_byte_s]; exact hSt1
    have hSt2' : m2.storeBytesNat (rowOut + j + 2) 1 (if (r2 &&& availH) == r2 then (1#32 : BitVec 32) else 0#32).toNat = .ok m3 := by
      rw [maskBv32_eq_byte_s]; exact hSt2
    have hSt3' : m3.storeBytesNat (rowOut + j + 3) 1 (if (r3 &&& availH) == r3 then (1#32 : BitVec 32) else 0#32).toNat = .ok m4 := by
      rw [maskBv32_eq_byte_s]; exact hSt3
    have hm4OutAll : ∀ p, p < rowOut + j ∨ rowOut + j + 4 ≤ p → m4.bytes.getD p 0 = mem.bytes.getD p 0 := by
      intro p hp
      rw [hm4Out p (by omega), hm3Out p (by omega), hm2Out p (by omega), hm1Out p (by omega)]
    have hLoadReq4 : ∀ (k : Nat) (hk : k < req.length),
        m4.loadBytesNat (reqPtr + 4 * k) 4 = .ok (req[k]'hk).toNat := by
      intro k hk
      rw [loadBytesNat_congr_pointwise m4 mem _ 4 (by omega) (by omega)]
      · exact hLoadReq k hk
      · intro off hoff; exact hm4OutAll _ (Or.inl (by omega))
    let cost1 : WasmSimdCostVec :=
      { alu := cost.alu + 51, mem := cost.mem + 5, branch := cost.branch + 2,
        mulDiv := cost.mulDiv, call := cost.call, simd := cost.simd + 7 }
    let obs1 : List WasmSimdObsEvent :=
      WasmSimdObsEvent.br 0 ::
      WasmSimdObsEvent.memStore (rowOut + j + 3) 1 ::
      WasmSimdObsEvent.memStore (rowOut + j + 2) 1 ::
      WasmSimdObsEvent.memStore (rowOut + j + 1) 1 ::
      WasmSimdObsEvent.memStore (rowOut + j) 1 ::
      WasmSimdObsEvent.memLoad16 (reqPtr + 4 * j) ::
      WasmSimdObsEvent.branch false :: obs
    obtain ⟨mem', v9', v12', v13', obs', hMem'Sz, hMem'Cells, hMem'Out, hRunRest⟩ :=
      ih (j + 4) (by omega) (by omega) m4 (by omega) hLoadReq4 v7
        (if (r3 &&& availH) == r3 then 1#32 else 0#32) vreq veq cost1 obs1
    refine ⟨mem', v9', v12', v13', obs', hMem'Sz, ?_, ?_, fun fuel => ?_⟩
    · intro k hk hjk hlt
      by_cases hk4 : k < j + 4
      · rw [hMem'Out (rowOut + k) (Or.inl (by omega))]
        have hCases : k = j ∨ k = j + 1 ∨ k = j + 2 ∨ k = j + 3 := by omega
        rcases hCases with rfl | rfl | rfl | rfl
        · rw [hm4Out _ (by omega), hm3Out _ (by omega), hm2Out _ (by omega), hm1At]
        · rw [show rowOut + (j + 1) = rowOut + j + 1 by omega,
              hm4Out _ (by omega), hm3Out _ (by omega), hm2At]
        · rw [show rowOut + (j + 2) = rowOut + j + 2 by omega,
              hm4Out _ (by omega), hm3At]
        · rw [show rowOut + (j + 3) = rowOut + j + 3 by omega, hm4At]
      · exact hMem'Cells k hk (by omega) (by omega)
    · intro p hp
      rw [hMem'Out p (by rcases hp with h1 | h2; exact Or.inl (by omega); exact Or.inr (by omega))]
      exact hm4OutAll p (by rcases hp with h1 | h2; exact Or.inl (by omega); exact Or.inr (by omega))
    · have hSplit : 64 * (q' + 1) + 6 + fuel =
          (64 * q' + 6 + fuel) +
          1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 +
          1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 +
          1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 +
          1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 := by omega
      rw [hSplit]
      unfold matrixPrivateSimdVecBody simdMatrixLaneStore
      dsimp only [List.cons_append, List.nil_append]
      -- Loop condition (6 steps)
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, arr14_get5, updateTopLabelSimd]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd, hAdd4]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, arr14_get3, updateTopLabelSimd]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd, boolToI32Simd, hGtFalse, Bool.false_eq_true, ↓reduceIte]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, bv32_zero_bne_zero_s, Bool.false_eq_true, ↓reduceIte, updateTopLabelSimd]
      -- v128.load + v128.and + i32x4.eq (13 steps)
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, arr14_get1, updateTopLabelSimd]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, arr14_get5, updateTopLabelSimd]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd, hShl]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, execLoadV128, hVReqEa, hRdV, updateTopLabelSimd]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, arr14_size, show (12 : Nat) < 14 by decide, ↓reduceIte, arr14_set12]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, arr14_get12, updateTopLabelSimd]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, arr14_get11, updateTopLabelSimd]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, arr14_get12, updateTopLabelSimd]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, arr14_size, show (13 : Nat) < 14 by decide, ↓reduceIte, arr14_set13]
      -- Lane 0 store (10 steps)
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, arr14_get13, updateTopLabelSimd]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, show (0 : Nat) < 4 by decide, ↓reduceIte, updateTopLabelSimd]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd, hl0]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, arr14_size, show (9 : Nat) < 14 by decide, ↓reduceIte, arr14_set9]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, arr14_get8, updateTopLabelSimd]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, arr14_get5, updateTopLabelSimd]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, arr14_get9, updateTopLabelSimd]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, execStore32Simd, hOutEa0, hSt0', updateTopLabelSimd]
      -- Lane 1 store (10 steps)
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, arr14_get13, updateTopLabelSimd]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, show (1 : Nat) < 4 by decide, ↓reduceIte, updateTopLabelSimd]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd, hl1]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, arr14_size, show (9 : Nat) < 14 by decide, ↓reduceIte, arr14_set9]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, arr14_get8, updateTopLabelSimd]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, arr14_get5, updateTopLabelSimd]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, arr14_get9, updateTopLabelSimd]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, execStore32Simd, hOutEa1, hSt1', updateTopLabelSimd]
      -- Lane 2 store (10 steps)
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, arr14_get13, updateTopLabelSimd]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, show (2 : Nat) < 4 by decide, ↓reduceIte, updateTopLabelSimd]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd, hl2]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, arr14_size, show (9 : Nat) < 14 by decide, ↓reduceIte, arr14_set9]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, arr14_get8, updateTopLabelSimd]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, arr14_get5, updateTopLabelSimd]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, arr14_get9, updateTopLabelSimd]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, execStore32Simd, hOutEa2, hSt2', updateTopLabelSimd]
      -- Lane 3 store (10 steps)
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, arr14_get13, updateTopLabelSimd]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, show (3 : Nat) < 4 by decide, ↓reduceIte, updateTopLabelSimd]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd, hl3]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, arr14_size, show (9 : Nat) < 14 by decide, ↓reduceIte, arr14_set9]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, arr14_get8, updateTopLabelSimd]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, arr14_get5, updateTopLabelSimd]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, arr14_get9, updateTopLabelSimd]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, execStore32Simd, hOutEa3, hSt3', updateTopLabelSimd]
      -- j += 4; br 0 (5 steps)
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, arr14_get5, updateTopLabelSimd]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd, hAdd4]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, arr14_size, show (5 : Nat) < 14 by decide, ↓reduceIte, arr14_set5]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, execBranchSimd, List.getElem?_cons_zero,
                                              List.length_nil, Nat.not_lt_zero, ↓reduceIte,
                                              List.take_zero, List.nil_append]
      have hCost1Eq :
          (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((cost.add { alu := 1 }).add
            { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { branch := 1 }).add
            { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add
            { mem := 1, simd := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { simd := 1 }).add
            { alu := 1 }).add { simd := 1 }).add { alu := 1 }).add
            { alu := 1 }).add { simd := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add
            { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { mem := 1 }).add
            { alu := 1 }).add { simd := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add
            { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { mem := 1 }).add
            { alu := 1 }).add { simd := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add
            { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { mem := 1 }).add
            { alu := 1 }).add { simd := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add
            { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { mem := 1 }).add
            { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { branch := 1 } = cost1 := by
        simp only [WasmSimdCostVec.add, cost1]; congr 1 <;> omega
      have hCostFin :
          ({ alu := cost1.alu + 51 * q' + 5, mem := cost1.mem + 5 * q',
             branch := cost1.branch + 2 * q' + 1, mulDiv := cost1.mulDiv,
             call := cost1.call, simd := cost1.simd + 7 * q' } : WasmSimdCostVec) =
          { alu := cost.alu + 51 * (q' + 1) + 5, mem := cost.mem + 5 * (q' + 1),
            branch := cost.branch + 2 * (q' + 1) + 1, mulDiv := cost.mulDiv,
            call := cost.call, simd := cost.simd + 7 * (q' + 1) } := by
        simp only [cost1]; congr 1 <;> omega
      rw [hCost1Eq]
      simp only [List.reverse_nil, List.nil_append, List.reverse_cons, List.cons_append]
      rw [show j + 4 * (q' + 1) = j + 4 + 4 * q' by omega, ← hCostFin]
      exact hRunRest fuel

/-- Scalar remainder tail loop invariant (`rem = J - j`). -/
private theorem simd_tail_loop_ind
    (req : List (BitVec 32)) (availH : BitVec 32)
    (H J h rowOut reqPtr : Nat)
    (hJ : J = req.length) (hJle : J ≤ 8)
    (hRowBound : 0x104004 ≤ rowOut ∧ rowOut + J ≤ 0x104044)
    (hReqPtrBound : reqPtr + 4 * J ≤ 0x002100)
    (outLoopFr outBlkFr fnFr : LabelFrameSimd)
    (rem j : Nat) (hjEq : j + rem = J) :
    ∀ (mem : WasmMem),
      mem.bytes.size = 2359296 →
      (∀ (k : Nat) (hk : k < req.length),
        mem.loadBytesNat (reqPtr + 4 * k) 4 = .ok (req[k]'hk).toNat) →
      ∀ (v7 v9 : BitVec 32) (v11 v12 v13 : BitVec 128) (cost : WasmSimdCostVec) (obs : List WasmSimdObsEvent),
      ∃ (mem' : WasmMem) (v7' v9' : BitVec 32) (obs' : List WasmSimdObsEvent),
        mem'.bytes.size = 2359296 ∧
        (∀ (k : Nat) (hk : k < req.length), j ≤ k →
          mem'.bytes.getD (rowOut + k) 0 = scalarMaskByte availH (req[k]'hk)) ∧
        (∀ p, p < rowOut + j ∨ rowOut + J ≤ p →
          mem'.bytes.getD p 0 = mem.bytes.getD p 0) ∧
        (∀ fuel,
          runSimdObsAux matrixPrivateSimdFrameMod (26 * rem + 4 + fuel)
            { mem := mem, cost := cost,
              frames := [{ locals := #[.i32 0x002004#32, .i32 (BitVec.ofNat 32 reqPtr),
                                       .i32 (BitVec.ofNat 32 H), .i32 (BitVec.ofNat 32 J),
                                       .i32 (BitVec.ofNat 32 h), .i32 (BitVec.ofNat 32 j),
                                       .i32 availH, .i32 v7, .i32 (BitVec.ofNat 32 rowOut),
                                       .i32 v9, .i32 (BitVec.ofNat 32 (H * J)),
                                       .v128 v11, .v128 v12, .v128 v13],
                           resultArity := 1,
                           labels := [{ kind := .loop matrixPrivateSimdTailBody, arity := 0, resultArity := 0,
                                        vals := [], rest := matrixPrivateSimdTailBody },
                                      { kind := .block, arity := 0, resultArity := 0, vals := [], rest := [] },
                                      outLoopFr, outBlkFr, fnFr] }] } obs =
          runSimdObsAux matrixPrivateSimdFrameMod fuel
            { mem := mem',
              cost := { alu := cost.alu + 22 * rem + 3
                        mem := cost.mem + 2 * rem
                        branch := cost.branch + 2 * rem + 1
                        mulDiv := cost.mulDiv
                        call := cost.call
                        simd := cost.simd },
              frames := [{ locals := #[.i32 0x002004#32, .i32 (BitVec.ofNat 32 reqPtr),
                                       .i32 (BitVec.ofNat 32 H), .i32 (BitVec.ofNat 32 J),
                                       .i32 (BitVec.ofNat 32 h), .i32 (BitVec.ofNat 32 J),
                                       .i32 availH, .i32 v7', .i32 (BitVec.ofNat 32 rowOut),
                                       .i32 v9', .i32 (BitVec.ofNat 32 (H * J)),
                                       .v128 v11, .v128 v12, .v128 v13],
                           resultArity := 1,
                           labels := [outLoopFr, outBlkFr, fnFr] }] } obs') := by
  induction rem generalizing j with
  | zero =>
    intro mem hSz _ v7 v9 v11 v12 v13 cost obs
    have hjEqJ : j = J := by omega
    subst j
    refine ⟨mem, v7, v9, WasmSimdObsEvent.br 1 :: WasmSimdObsEvent.branch true :: obs,
            hSz, fun _ _ _ => by omega, fun _ _ => rfl, fun fuel => ?_⟩
    have hgeTrue : decide ((BitVec.ofNat 32 J).toNat ≥ (BitVec.ofNat 32 J).toNat) = true := by simp
    rw [show 26 * 0 + 4 + fuel = fuel + 1 + 1 + 1 + 1 by omega]
    unfold matrixPrivateSimdTailBody
    rw [runSimdObsAux_succ]; simp only [stepSimdObs, arr14_get5, updateTopLabelSimd]
    rw [runSimdObsAux_succ]; simp only [stepSimdObs, arr14_get3, updateTopLabelSimd]
    rw [runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd, boolToI32Simd, hgeTrue, ↓reduceIte]
    rw [runSimdObsAux_succ]; simp only [stepSimdObs, show ((1#32 : BitVec 32) != 0#32) = true from rfl,
                                            ↓reduceIte, execBranchSimd, List.getElem?_cons_succ, List.getElem?_cons_zero,
                                            List.drop_succ_cons, List.drop_zero, List.length_nil, Nat.not_lt_zero,
                                            List.take_zero, List.nil_append, List.reverse_cons, List.reverse_nil,
                                            List.cons_append]
    have hCEq : (((cost.add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { branch := 1 } =
        { alu := cost.alu + 22 * 0 + 3, mem := cost.mem + 2 * 0, branch := cost.branch + 2 * 0 + 1,
          mulDiv := cost.mulDiv, call := cost.call, simd := cost.simd } := by
      simp only [WasmSimdCostVec.add]; congr 1 <;> omega
    rw [hCEq]
  | succ rem' ih =>
    intro mem hSz hLoadReq v7 v9 v11 v12 v13 cost obs
    have hjLt : j < req.length := by omega
    have hgeFalse : decide ((BitVec.ofNat 32 j).toNat ≥ (BitVec.ofNat 32 J).toNat) = false := by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show j < 2 ^ 32 by omega),
            Nat.mod_eq_of_lt (show J < 2 ^ 32 by omega)]; omega
    have hShl := bv32_shl2_s j (by omega)
    have hReqEa : (BitVec.ofNat 32 reqPtr + BitVec.ofNat 32 (4 * j)).toNat + 0 = reqPtr + 4 * j := by
      rw [bv32_add_s reqPtr (4 * j) (by omega), Nat.add_zero]
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show reqPtr + 4 * j < 2 ^ 32 by omega)]
    have hOutEa : (BitVec.ofNat 32 rowOut + BitVec.ofNat 32 j).toNat + 0 = rowOut + j := by
      rw [bv32_add_s rowOut j (by omega), Nat.add_zero]
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show rowOut + j < 2 ^ 32 by omega)]
    have hJ1 : BitVec.ofNat 32 j + (1#32 : BitVec 32) = BitVec.ofNat 32 (j + 1) := bv32_add_s j 1 (by omega)
    have hLd : mem.loadBytesNat (reqPtr + 4 * j) 4 = .ok (req[j]'hjLt).toNat := hLoadReq j hjLt
    let reqJ := req[j]'hjLt
    let mVal : BitVec 32 := if (reqJ &&& availH) == reqJ then 1#32 else 0#32
    have hBoolM : boolToI32Simd (((req[j]'hjLt) &&& availH) == (req[j]'hjLt)) = .i32 mVal := rfl
    have hReqNat : BitVec.ofNat 32 (req[j]'hjLt).toNat = req[j]'hjLt := BitVec.eq_of_toNat_eq (by simp)
    obtain ⟨mem1, hStoreOk, hMem1Sz, hMem1At, hMem1Out⟩ :=
      storeBytesNat_1_s mem (rowOut + j) (scalarMaskByte availH reqJ) (by omega)
    have hStoreM : mem.storeBytesNat (rowOut + j) 1 mVal.toNat = .ok mem1 := by
      rw [maskBv32_eq_byte_s]; exact hStoreOk
    have hLoadReq1 : ∀ (k : Nat) (hk : k < req.length),
        mem1.loadBytesNat (reqPtr + 4 * k) 4 = .ok (req[k]'hk).toNat := by
      intro k hk
      rw [loadBytesNat_congr_pointwise mem1 mem _ 4 (by omega) (by omega)]
      · exact hLoadReq k hk
      · intro off hoff; exact hMem1Out _ (by omega)
    let cost1 : WasmSimdCostVec :=
      { alu := cost.alu + 22, mem := cost.mem + 2, branch := cost.branch + 2,
        mulDiv := cost.mulDiv, call := cost.call, simd := cost.simd }
    let obs1 : List WasmSimdObsEvent :=
      WasmSimdObsEvent.br 0 ::
      WasmSimdObsEvent.memStore (rowOut + j) 1 ::
      WasmSimdObsEvent.memLoad (reqPtr + 4 * j) 4 ::
      WasmSimdObsEvent.branch false :: obs
    obtain ⟨mem', v7', v9', obs', hMem'Sz, hMem'Cells, hMem'Out, hRunRest⟩ :=
      ih (j + 1) (by omega) mem1 (by rw [hMem1Sz, hSz]) hLoadReq1 reqJ mVal v11 v12 v13 cost1 obs1
    refine ⟨mem', v7', v9', obs', hMem'Sz, ?_, ?_, fun fuel => ?_⟩
    · intro k hk hjk
      by_cases hkeq : k = j
      · subst hkeq; rw [hMem'Out (rowOut + k) (Or.inl (by omega)), hMem1At]
      · exact hMem'Cells k hk (by omega)
    · intro p hp
      rw [hMem'Out p (by rcases hp with h1 | h2; exact Or.inl (by omega); exact Or.inr h2)]
      exact hMem1Out p (by omega)
    · have hSplit : 26 * (rem' + 1) + 4 + fuel =
          (26 * rem' + 4 + fuel) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 +
          1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 := by omega
      rw [hSplit]
      unfold matrixPrivateSimdTailBody
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, arr14_get5, updateTopLabelSimd]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, arr14_get3, updateTopLabelSimd]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd, boolToI32Simd, hgeFalse, Bool.false_eq_true, ↓reduceIte]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, bv32_zero_bne_zero_s, Bool.false_eq_true, ↓reduceIte, updateTopLabelSimd]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, arr14_get1, updateTopLabelSimd]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, arr14_get5, updateTopLabelSimd]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd, hShl]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, execLoadSimd, hReqEa, hLd, hReqNat, updateTopLabelSimd]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, arr14_size, show (7 : Nat) < 14 by decide, ↓reduceIte, arr14_set7]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, arr14_get6, updateTopLabelSimd]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, arr14_get7, updateTopLabelSimd]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd, hBoolM]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, arr14_size, show (9 : Nat) < 14 by decide, ↓reduceIte, arr14_set9]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, arr14_get8, updateTopLabelSimd]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, arr14_get5, updateTopLabelSimd]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, arr14_get9, updateTopLabelSimd]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, execStore32Simd, hOutEa, hStoreM, updateTopLabelSimd]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, arr14_get5, updateTopLabelSimd]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd, hJ1]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, arr14_size, show (5 : Nat) < 14 by decide, ↓reduceIte, arr14_set5]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, execBranchSimd, List.getElem?_cons_zero,
                                              List.length_nil, Nat.not_lt_zero, ↓reduceIte,
                                              List.take_zero, List.nil_append]
      have hCostEq :
          (((((((((((((((((((((((((cost.add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add
            { branch := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add
            { alu := 1 }).add { mem := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add
            { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add
            { alu := 1 }).add { alu := 1 }).add { mem := 1 }).add { alu := 1 }).add { alu := 1 }).add
            { alu := 1 }).add { alu := 1 }).add { branch := 1 } = cost1 := by
        simp only [WasmSimdCostVec.add, cost1]; congr 1 <;> omega
      have hCostFin :
          ({ alu := cost1.alu + 22 * rem' + 3, mem := cost1.mem + 2 * rem',
             branch := cost1.branch + 2 * rem' + 1, mulDiv := cost1.mulDiv,
             call := cost1.call, simd := cost1.simd } : WasmSimdCostVec) =
          { alu := cost.alu + 22 * (rem' + 1) + 3, mem := cost.mem + 2 * (rem' + 1),
            branch := cost.branch + 2 * (rem' + 1) + 1, mulDiv := cost.mulDiv,
            call := cost.call, simd := cost.simd } := by
        simp only [cost1]; congr 1 <;> omega
      rw [hCostEq]
      simp only [List.reverse_nil, List.nil_append, List.reverse_cons, List.cons_append]
      rw [← hCostFin]
      exact hRunRest fuel

/-- Per-host step count of the SIMD outer loop body (`64*(J/4) + 26*(J%4) + 45`). -/
def simdRowSteps (J : Nat) : Nat := 64 * (J / 4) + 26 * (J % 4) + 45
def simdRowAlu (J : Nat) : Nat := 51 * (J / 4) + 22 * (J % 4) + 35
def simdRowMem (J : Nat) : Nat := 5 * (J / 4) + 2 * (J % 4) + 1
def simdRowBranch (J : Nat) : Nat := 2 * (J / 4) + 2 * (J % 4) + 8
def simdRowSimd (J : Nat) : Nat := 7 * (J / 4) + 1

/-- Outer `h`-loop invariant for `matrixPrivateSimdFrameMod`. -/
private theorem simd_outer_loop_ind
    (avail req : List (BitVec 32))
    (H J reqPtr : Nat)
    (hH : H = avail.length) (hJ : J = req.length) (hHle : H ≤ 8) (hJle : J ≤ 8)
    (hReqPtrBound : reqPtr + 4 * J ≤ 0x002100)
    (fnFr : LabelFrameSimd)
    (rem h : Nat) (hhEq : h + rem = H) :
    ∀ (mem : WasmMem),
      mem.bytes.size = 2359296 →
      (∀ (r : Nat) (hr : r < avail.length),
        mem.loadBytesNat (0x002004 + 4 * r) 4 = .ok (avail[r]'hr).toNat) →
      (∀ (k : Nat) (hk : k < req.length),
        mem.loadBytesNat (reqPtr + 4 * k) 4 = .ok (req[k]'hk).toNat) →
      ∀ (v5 v6 v7 v9 : BitVec 32) (v11 v12 v13 : BitVec 128) (cost : WasmSimdCostVec)
        (obs : List WasmSimdObsEvent),
      ∃ (mem' : WasmMem) (v5' v6' v7' v9' : BitVec 32) (v11' v12' v13' : BitVec 128)
        (obs' : List WasmSimdObsEvent),
        mem'.bytes.size = 2359296 ∧
        (∀ (r : Nat) (hr : r < avail.length) (c : Nat) (hc : c < req.length), h ≤ r →
          mem'.bytes.getD (0x104004 + r * J + c) 0 = scalarMaskByte (avail[r]'hr) (req[c]'hc)) ∧
        (∀ p, p < 0x104004 + h * J ∨ 0x104004 + H * J ≤ p →
          mem'.bytes.getD p 0 = mem.bytes.getD p 0) ∧
        (∀ fuel,
          runSimdObsAux matrixPrivateSimdFrameMod (simdRowSteps J * rem + 4 + fuel)
            { mem := mem, cost := cost,
              frames := [{ locals := #[.i32 0x002004#32, .i32 (BitVec.ofNat 32 reqPtr),
                                       .i32 (BitVec.ofNat 32 H), .i32 (BitVec.ofNat 32 J),
                                       .i32 (BitVec.ofNat 32 h), .i32 v5, .i32 v6, .i32 v7,
                                       .i32 (BitVec.ofNat 32 (0x104004 + h * J)),
                                       .i32 v9, .i32 (BitVec.ofNat 32 (H * J)),
                                       .v128 v11, .v128 v12, .v128 v13],
                           resultArity := 1,
                           labels := [{ kind := .loop matrixPrivateSimdOuterBody, arity := 0, resultArity := 0,
                                        vals := [], rest := matrixPrivateSimdOuterBody },
                                      { kind := .block, arity := 0, resultArity := 0, vals := [], rest := [] },
                                      fnFr] }] } obs =
          runSimdObsAux matrixPrivateSimdFrameMod fuel
            { mem := mem',
              cost := { alu := cost.alu + simdRowAlu J * rem + 3
                        mem := cost.mem + simdRowMem J * rem
                        branch := cost.branch + simdRowBranch J * rem + 1
                        mulDiv := cost.mulDiv
                        call := cost.call
                        simd := cost.simd + simdRowSimd J * rem },
              frames := [{ locals := #[.i32 0x002004#32, .i32 (BitVec.ofNat 32 reqPtr),
                                       .i32 (BitVec.ofNat 32 H), .i32 (BitVec.ofNat 32 J),
                                       .i32 (BitVec.ofNat 32 H), .i32 v5', .i32 v6', .i32 v7',
                                       .i32 (BitVec.ofNat 32 (0x104004 + H * J)),
                                       .i32 v9', .i32 (BitVec.ofNat 32 (H * J)),
                                       .v128 v11', .v128 v12', .v128 v13'],
                           resultArity := 1,
                           labels := [fnFr] }] } obs') := by
  induction rem generalizing h with
  | zero =>
    intro mem hSz _ _ v5 v6 v7 v9 v11 v12 v13 cost obs
    have hhEqH : h = H := by omega
    subst h
    refine ⟨mem, v5, v6, v7, v9, v11, v12, v13,
            WasmSimdObsEvent.br 1 :: WasmSimdObsEvent.branch true :: obs,
            hSz, fun _ _ _ _ _ => by omega, fun _ _ => rfl, fun fuel => ?_⟩
    have hgeTrue : decide ((BitVec.ofNat 32 H).toNat ≥ (BitVec.ofNat 32 H).toNat) = true := by simp
    rw [show simdRowSteps J * 0 + 4 + fuel = fuel + 1 + 1 + 1 + 1 by omega]
    unfold matrixPrivateSimdOuterBody
    rw [runSimdObsAux_succ]; simp only [stepSimdObs, arr14_get4, updateTopLabelSimd]
    rw [runSimdObsAux_succ]; simp only [stepSimdObs, arr14_get2, updateTopLabelSimd]
    rw [runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd, boolToI32Simd, hgeTrue, ↓reduceIte]
    rw [runSimdObsAux_succ]; simp only [stepSimdObs, show ((1#32 : BitVec 32) != 0#32) = true from rfl,
                                            ↓reduceIte, execBranchSimd, List.getElem?_cons_succ, List.getElem?_cons_zero,
                                            List.drop_succ_cons, List.drop_zero, List.length_nil, Nat.not_lt_zero,
                                            List.take_zero, List.nil_append, List.reverse_cons, List.reverse_nil,
                                            List.cons_append]
    have hCEq : (((cost.add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { branch := 1 } =
        { alu := cost.alu + simdRowAlu J * 0 + 3, mem := cost.mem + simdRowMem J * 0,
          branch := cost.branch + simdRowBranch J * 0 + 1, mulDiv := cost.mulDiv,
          call := cost.call, simd := cost.simd + simdRowSimd J * 0 } := by
      simp only [WasmSimdCostVec.add]; congr 1 <;> omega
    rw [hCEq]
  | succ rem' ih =>
    intro mem hSz hLoadAvail hLoadReq v5 v6 v7 v9 v11 v12 v13 cost obs
    have hhLt : h < avail.length := by omega
    have hgeFalse : decide ((BitVec.ofNat 32 h).toNat ≥ (BitVec.ofNat 32 H).toNat) = false := by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show h < 2 ^ 32 by omega),
            Nat.mod_eq_of_lt (show H < 2 ^ 32 by omega)]; omega
    have hShl := bv32_shl2_s h (by omega)
    have hAvEa : ((0x002004#32 : BitVec 32) + BitVec.ofNat 32 (4 * h)).toNat + 0 = 0x002004 + 4 * h := by
      change (BitVec.ofNat 32 0x002004 + BitVec.ofNat 32 (4 * h)).toNat + 0 = 0x002004 + 4 * h
      rw [bv32_add_s 0x002004 (4 * h) (by omega), Nat.add_zero]
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 0x002004 + 4 * h < 2 ^ 32 by omega)]
    have hLdAv : mem.loadBytesNat (0x002004 + 4 * h) 4 = .ok (avail[h]'hhLt).toNat := hLoadAvail h hhLt
    let avH := avail[h]'hhLt
    have hAvNat : BitVec.ofNat 32 (avail[h]'hhLt).toNat = avail[h]'hhLt := BitVec.eq_of_toNat_eq (by simp)
    have hSplat := i64x2Splat_dup32 (avail[h]'hhLt)
    have hRowMax : (h + 1) * J ≤ 64 := by
      have : (h + 1) * J ≤ H * J := Nat.mul_le_mul_right J (by omega)
      have : H * J ≤ 64 := Nat.mul_le_mul hHle hJle
      omega
    have hRowBound : 0x104004 ≤ 0x104004 + h * J ∧ 0x104004 + h * J + J ≤ 0x104044 := by
      rw [Nat.add_mul, Nat.one_mul] at hRowMax; omega
    let outAfterVecFr : LabelFrameSimd :=
      { kind := .loop matrixPrivateSimdOuterBody, arity := 0, resultArity := 0, vals := [],
        rest := [.block .empty [.loop .empty matrixPrivateSimdTailBody],
                 .local_get 8, .local_get 3, .i32_add, .local_set 8,
                 .local_get 4, .i32_const 1#32, .i32_add, .local_set 4, .br 0] }
    let outAfterTailFr : LabelFrameSimd :=
      { kind := .loop matrixPrivateSimdOuterBody, arity := 0, resultArity := 0, vals := [],
        rest := [.local_get 8, .local_get 3, .i32_add, .local_set 8,
                 .local_get 4, .i32_const 1#32, .i32_add, .local_set 4, .br 0] }
    let outBlkFr : LabelFrameSimd := { kind := .block, arity := 0, resultArity := 0, vals := [], rest := [] }
    let costPre : WasmSimdCostVec :=
      { alu := cost.alu + 19, mem := cost.mem + 1, branch := cost.branch + 3,
        mulDiv := cost.mulDiv, call := cost.call, simd := cost.simd + 1 }
    let obsPre : List WasmSimdObsEvent :=
      WasmSimdObsEvent.memLoad (0x002004 + 4 * h) 4 :: WasmSimdObsEvent.branch false :: obs
    let q := J / 4
    let r := J % 4
    have hq4r : 4 * q + r = J := by dsimp only [q, r]; omega
    obtain ⟨mem1, v9_1, v12_1, v13_1, obs1, hMem1Sz, hMem1Vec, hMem1Out, hRunVec⟩ :=
      simd_vec_loop_ind req avH H J h (0x104004 + h * J) reqPtr hJ hJle
        hRowBound hReqPtrBound outAfterVecFr outBlkFr fnFr q 0 (by omega) (by omega)
        mem hSz hLoadReq v7 v9 v12 v13 costPre obsPre
    have hLoadReq1 : ∀ (k : Nat) (hk : k < req.length),
        mem1.loadBytesNat (reqPtr + 4 * k) 4 = .ok (req[k]'hk).toNat := by
      intro k hk
      rw [loadBytesNat_congr_pointwise mem1 mem _ 4 (by omega) (by omega)]
      · exact hLoadReq k hk
      · intro off hoff; exact hMem1Out _ (Or.inl (by omega))
    let costMid : WasmSimdCostVec :=
      { alu := costPre.alu + 51 * q + 5, mem := costPre.mem + 5 * q,
        branch := costPre.branch + 2 * q + 3, mulDiv := costPre.mulDiv,
        call := costPre.call, simd := costPre.simd + 7 * q }
    obtain ⟨mem2, v7_2, v9_2, obs2, hMem2Sz, hMem2Tail, hMem2Out, hRunTail⟩ :=
      simd_tail_loop_ind req avH H J h (0x104004 + h * J) reqPtr hJ hJle
        hRowBound hReqPtrBound outAfterTailFr outBlkFr fnFr r (4 * q) (by omega)
        mem1 hMem1Sz hLoadReq1 v7 v9_1 (mkI32x4 avH avH avH avH) v12_1 v13_1 costMid obs1
    have hLoadAvail2 : ∀ (idx : Nat) (hidx : idx < avail.length),
        mem2.loadBytesNat (0x002004 + 4 * idx) 4 = .ok (avail[idx]'hidx).toNat := by
      intro idx hidx
      rw [loadBytesNat_congr_pointwise mem2 mem _ 4 (by omega) (by omega)]
      · exact hLoadAvail idx hidx
      · intro off hoff
        rw [hMem2Out _ (Or.inl (by omega)), hMem1Out _ (Or.inl (by omega))]
    have hLoadReq2 : ∀ (k : Nat) (hk : k < req.length),
        mem2.loadBytesNat (reqPtr + 4 * k) 4 = .ok (req[k]'hk).toNat := by
      intro k hk
      rw [loadBytesNat_congr_pointwise mem2 mem _ 4 (by omega) (by omega)]
      · exact hLoadReq k hk
      · intro off hoff
        rw [hMem2Out _ (Or.inl (by omega)), hMem1Out _ (Or.inl (by omega))]
    let costPost : WasmSimdCostVec :=
      { alu := cost.alu + simdRowAlu J, mem := cost.mem + simdRowMem J,
        branch := cost.branch + simdRowBranch J, mulDiv := cost.mulDiv,
        call := cost.call, simd := cost.simd + simdRowSimd J }
    obtain ⟨mem', v5', v6', v7', v9', v11', v12', v13', obs', hMem'Sz, hMem'Rows, hMem'Out, hRunRest⟩ :=
      ih (h + 1) (by omega) mem2 hMem2Sz hLoadAvail2 hLoadReq2
        (BitVec.ofNat 32 J) avH v7_2 v9_2 (mkI32x4 avH avH avH avH) v12_1 v13_1
        costPost (WasmSimdObsEvent.br 0 :: obs2)
    have hRowAdd : BitVec.ofNat 32 (0x104004 + h * J) + BitVec.ofNat 32 J =
        BitVec.ofNat 32 (0x104004 + (h + 1) * J) := by
      rw [bv32_add_s _ _ (by omega), Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    have hHAdd : BitVec.ofNat 32 h + (1#32 : BitVec 32) = BitVec.ofNat 32 (h + 1) := bv32_add_s h 1 (by omega)
    refine ⟨mem', v5', v6', v7', v9', v11', v12', v13', obs', hMem'Sz, ?_, ?_, fun fuel => ?_⟩
    · intro row hrow c hc hge
      by_cases hreq : row = h
      · subst hreq
        have hOutRow : 0x104004 + row * J + c < 0x104004 + (row + 1) * J := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        rw [hMem'Out _ (Or.inl hOutRow)]
        by_cases hc4 : c < 4 * q
        · rw [hMem2Out _ (Or.inl (by omega))]
          exact hMem1Vec c hc (Nat.zero_le c) (by omega)
        · exact hMem2Tail c hc (by omega)
      · exact hMem'Rows row hrow c hc (by omega)
    · intro p hp
      have hp1 : p < 0x104004 + (h + 1) * J ∨ 0x104004 + H * J ≤ p := by
        rcases hp with h1 | h2
        · exact Or.inl (by rw [Nat.add_mul, Nat.one_mul]; omega)
        · exact Or.inr h2
      rw [hMem'Out p hp1]
      have hp2 : p < 0x104004 + h * J + 4 * q ∨ 0x104004 + h * J + J ≤ p := by
        rcases hp with h1 | h2
        · exact Or.inl (by omega)
        · right; have : (h + 1) * J ≤ H * J := Nat.mul_le_mul_right J (by omega)
          rw [Nat.add_mul, Nat.one_mul] at this; omega
      rw [hMem2Out p hp2]
      apply hMem1Out p
      rcases hp with h1 | h2
      · exact Or.inl (by omega)
      · right; have : (h + 1) * J ≤ H * J := Nat.mul_le_mul_right J (by omega)
        rw [Nat.add_mul, Nat.one_mul] at this; omega
    · have hSplit1 : simdRowSteps J * (rem' + 1) + 4 + fuel =
          (64 * q + 6 + (2 + (26 * r + 4 + (9 + (simdRowSteps J * rem' + 4 + fuel))))) +
          1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 +
          1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 := by
        unfold simdRowSteps; dsimp only [q, r]; rw [Nat.mul_add, Nat.mul_one]; omega
      rw [hSplit1]
      unfold matrixPrivateSimdOuterBody
      -- 24 pre-vec steps
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, arr14_get4, updateTopLabelSimd]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, arr14_get2, updateTopLabelSimd]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd, boolToI32Simd, hgeFalse, Bool.false_eq_true, ↓reduceIte]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, bv32_zero_bne_zero_s, Bool.false_eq_true, ↓reduceIte, updateTopLabelSimd]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, arr14_get0, updateTopLabelSimd]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, arr14_get4, updateTopLabelSimd]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd, hShl]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, execLoadSimd, hAvEa, hLdAv, hAvNat, updateTopLabelSimd]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, arr14_size, show (6 : Nat) < 14 by decide, ↓reduceIte, arr14_set6]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, arr14_get6, updateTopLabelSimd]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, arr14_get6, updateTopLabelSimd]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd, hSplat]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, arr14_size, show (11 : Nat) < 14 by decide, ↓reduceIte, arr14_set11]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, arr14_size, show (5 : Nat) < 14 by decide, ↓reduceIte, arr14_set5]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, BlockTypeSimd.arity]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, BlockTypeSimd.arity]
      have hCostPreEq :
          (((((((((((((((((((((((cost.add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add
            { branch := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add
            { alu := 1 }).add { mem := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add
            { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add
            { simd := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { branch := 1 }).add
            { branch := 1 } = costPre := by
        simp only [WasmSimdCostVec.add, costPre]; congr 1 <;> omega
      rw [hCostPreEq]
      simp only [List.reverse_nil, List.nil_append, List.reverse_cons, List.cons_append]
      change runSimdObsAux matrixPrivateSimdFrameMod
        (64 * q + 6 + (2 + (26 * r + 4 + (9 + (simdRowSteps J * rem' + 4 + fuel)))))
        { mem := mem, cost := costPre,
          frames := [{ locals := #[.i32 0x002004#32, .i32 (BitVec.ofNat 32 reqPtr),
                                   .i32 (BitVec.ofNat 32 H), .i32 (BitVec.ofNat 32 J),
                                   .i32 (BitVec.ofNat 32 h), .i32 (BitVec.ofNat 32 0),
                                   .i32 avH, .i32 v7, .i32 (BitVec.ofNat 32 (0x104004 + h * J)),
                                   .i32 v9, .i32 (BitVec.ofNat 32 (H * J)),
                                   .v128 (mkI32x4 avH avH avH avH), .v128 v12, .v128 v13],
                       resultArity := 1,
                       labels := [{ kind := .loop matrixPrivateSimdVecBody, arity := 0, resultArity := 0,
                                    vals := [], rest := matrixPrivateSimdVecBody },
                                  { kind := .block, arity := 0, resultArity := 0, vals := [], rest := [] },
                                  outAfterVecFr, outBlkFr, fnFr] }] } obsPre = _
      rw [hRunVec]
      -- Enter tail block + loop (2 steps)
      rw [show 2 + (26 * r + 4 + (9 + (simdRowSteps J * rem' + 4 + fuel))) =
            (26 * r + 4 + (9 + (simdRowSteps J * rem' + 4 + fuel))) + 1 + 1 by omega]
      dsimp only [outAfterVecFr]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, BlockTypeSimd.arity]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, BlockTypeSimd.arity]
      have hCostMidEq :
          (({ alu := costPre.alu + 51 * q + 5, mem := costPre.mem + 5 * q,
              branch := costPre.branch + 2 * q + 1, mulDiv := costPre.mulDiv,
              call := costPre.call, simd := costPre.simd + 7 * q } : WasmSimdCostVec).add { branch := 1 }).add
            { branch := 1 } = costMid := by
        simp only [WasmSimdCostVec.add, costMid]; congr 1 <;> omega
      rw [hCostMidEq, show 0 + 4 * q = 4 * q by omega]
      simp only [List.reverse_nil, List.nil_append]
      change runSimdObsAux matrixPrivateSimdFrameMod
        (26 * r + 4 + (9 + (simdRowSteps J * rem' + 4 + fuel)))
        { mem := mem1, cost := costMid,
          frames := [{ locals := #[.i32 0x002004#32, .i32 (BitVec.ofNat 32 reqPtr),
                                   .i32 (BitVec.ofNat 32 H), .i32 (BitVec.ofNat 32 J),
                                   .i32 (BitVec.ofNat 32 h), .i32 (BitVec.ofNat 32 (4 * q)),
                                   .i32 avH, .i32 v7, .i32 (BitVec.ofNat 32 (0x104004 + h * J)),
                                   .i32 v9_1, .i32 (BitVec.ofNat 32 (H * J)),
                                   .v128 (mkI32x4 avH avH avH avH), .v128 v12_1, .v128 v13_1],
                       resultArity := 1,
                       labels := [{ kind := .loop matrixPrivateSimdTailBody, arity := 0, resultArity := 0,
                                    vals := [], rest := matrixPrivateSimdTailBody },
                                  { kind := .block, arity := 0, resultArity := 0, vals := [], rest := [] },
                                  outAfterTailFr, outBlkFr, fnFr] }] } obs1 = _
      rw [hRunTail]
      -- Post-tail update (9 steps)
      rw [show 9 + (simdRowSteps J * rem' + 4 + fuel) =
            (simdRowSteps J * rem' + 4 + fuel) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
      dsimp only [outAfterTailFr]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, arr14_get8, updateTopLabelSimd]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, arr14_get3, updateTopLabelSimd]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd, hRowAdd]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, arr14_size, show (8 : Nat) < 14 by decide, ↓reduceIte, arr14_set8]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, arr14_get4, updateTopLabelSimd]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd, hHAdd]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, arr14_size, show (4 : Nat) < 14 by decide, ↓reduceIte, arr14_set4]
      rw [runSimdObsAux_succ]; simp only [stepSimdObs, execBranchSimd, List.getElem?_cons_zero,
                                              List.length_nil, Nat.not_lt_zero, ↓reduceIte,
                                              List.take_zero, List.nil_append, List.reverse_cons, List.reverse_nil,
                                              List.cons_append]
      have hCostPostEq :
          ((((((((({ alu := costMid.alu + 22 * r + 3, mem := costMid.mem + 2 * r,
                     branch := costMid.branch + 2 * r + 1, mulDiv := costMid.mulDiv,
                     call := costMid.call, simd := costMid.simd } : WasmSimdCostVec).add
            { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add
            { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { branch := 1 } = costPost := by
        simp only [WasmSimdCostVec.add, costMid, costPre, costPost, simdRowAlu, simdRowMem,
                   simdRowBranch, simdRowSimd, q, r]
        congr 1 <;> omega
      have hCostFin :
          ({ alu := costPost.alu + simdRowAlu J * rem' + 3,
             mem := costPost.mem + simdRowMem J * rem',
             branch := costPost.branch + simdRowBranch J * rem' + 1,
             mulDiv := costPost.mulDiv, call := costPost.call,
             simd := costPost.simd + simdRowSimd J * rem' } : WasmSimdCostVec) =
          { alu := cost.alu + simdRowAlu J * (rem' + 1) + 3,
            mem := cost.mem + simdRowMem J * (rem' + 1),
            branch := cost.branch + simdRowBranch J * (rem' + 1) + 1,
            mulDiv := cost.mulDiv, call := cost.call,
            simd := cost.simd + simdRowSimd J * (rem' + 1) } := by
        simp only [costPost]; congr 1 <;> (rw [Nat.mul_add, Nat.mul_one]; omega)
      rw [hCostPostEq, ← hCostFin]
      exact hRunRest fuel

/-- Exact full-module execution theorem for `matrixPrivateSimdFrameMod` (proving genuine
    SIMD cost `simd = H * (7 * (J / 4) + 1) > 0` for all `H ≥ 1`). -/
theorem matrixPrivateSimdFrame_exec_exact (initMem : WasmMem)
    (avail req : List (BitVec 32)) (entropyBytes : List UInt8)
    (hH : avail.length ≤ 8) (hJ : req.length ≤ 8)
    (hSz : initMem.bytes.size = standardPrivateLayout.memBytes)
    (hEnt : entropyBytes.length ≤ standardPrivateLayout.entropyRegion.len) :
    let inputBytes :=
      encodeU32LE (BitVec.ofNat 32 avail.length) ++ avail.flatMap encodeU32LE ++
      encodeU32LE (BitVec.ofNat 32 req.length) ++ req.flatMap encodeU32LE
    let m0 := preparePrivateMem standardPrivateLayout initMem [] inputBytes entropyBytes
    ∃ finalMem,
      execSimdModule matrixPrivateSimdFrameMod "handle_frame"
        [.i32 0#32, .i32 (BitVec.ofNat 32 inputBytes.length)] m0 2500 =
        .ok [.i32 (BitVec.ofNat 32 (avail.length * req.length + 4))] finalMem
          { alu := simdRowAlu req.length * avail.length + 37
            mem := simdRowMem req.length * avail.length + 3
            branch := simdRowBranch req.length * avail.length + 5
            mulDiv := 1
            call := 0
            simd := simdRowSimd req.length * avail.length } ∧
      finalMem.bytes.size = standardPrivateLayout.memBytes ∧
      readBytes finalMem standardPrivateLayout.outputRegion.base (avail.length * req.length + 4) =
        encodeU32LE (BitVec.ofNat 32 (avail.length * req.length)) ++ scalarMatrixRef avail req ∧
      readBytes finalMem standardPrivateLayout.secretRegion.base standardPrivateLayout.secretRegion.len =
        readBytes initMem standardPrivateLayout.secretRegion.base standardPrivateLayout.secretRegion.len := by
  intro inputBytes m0
  have hmemEq : standardPrivateLayout.memBytes = 2359296 := rfl
  have hm0sz : m0.bytes.size = 2359296 := by rw [preparePrivateMem_size]; omega
  have hInLen : inputBytes.length = 8 + 4 * avail.length + 4 * req.length := by
    dsimp only [inputBytes]
    simp only [List.length_append, flatMap_encodeU32LE_length,
               show (encodeU32LE (BitVec.ofNat 32 avail.length)).length = 4 from rfl,
               show (encodeU32LE (BitVec.ofNat 32 req.length)).length = 4 from rfl]
    omega
  have hNotLt8 : ¬ ((BitVec.ofNat 32 inputBytes.length).toNat < (8#32 : BitVec 32).toNat) := by
    rw [hInLen]
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 8 + 4 * avail.length + 4 * req.length < 2 ^ 32 by omega)]
    omega
  have ⟨hLdH0, hLdJ0, hLdAv0, hLdReq0⟩ := prepared_loads_s initMem avail req entropyBytes hH hJ hSz
  have hLdH : m0.loadBytesNat 0x002000 4 = .ok avail.length := hLdH0
  have hLdJ : m0.loadBytesNat (0x002004 + 4 * avail.length) 4 = .ok req.length := hLdJ0
  have hHJle : avail.length * req.length ≤ 64 := Nat.mul_le_mul hH hJ
  obtain ⟨m1, hStoreOk, hm1sz, hm1LenRead, hm1Outside⟩ :=
    storeBytesNat_4_s m0 0x104000 (BitVec.ofNat 32 (avail.length * req.length)) (by omega)
  have hLdAv1 : ∀ (r : Nat) (hr : r < avail.length),
      m1.loadBytesNat (0x002004 + 4 * r) 4 = .ok (avail[r]'hr).toNat := by
    intro r hr
    rw [loadBytesNat_congr_pointwise m1 m0 _ 4 (by omega) (by omega)]
    · exact hLdAv0 r hr
    · intro k hk; exact hm1Outside _ (Or.inl (by omega))
  have hLdReq1 : ∀ (k : Nat) (hk : k < req.length),
      m1.loadBytesNat (0x002008 + 4 * avail.length + 4 * k) 4 = .ok (req[k]'hk).toNat := by
    intro k hk
    rw [loadBytesNat_congr_pointwise m1 m0 _ 4 (by omega) (by omega)]
    · exact hLdReq0 k hk
    · intro k' hk'; exact hm1Outside _ (Or.inl (by omega))
  let fnFr : LabelFrameSimd :=
    { kind := .func, arity := 1, resultArity := 1, vals := [],
      rest := [.local_get 10, .i32_const 4#32, .i32_add] }
  let costProl : WasmSimdCostVec := { alu := 31, mem := 3, branch := 4, mulDiv := 1, call := 0, simd := 0 }
  let obsProl : List WasmSimdObsEvent :=
    [WasmSimdObsEvent.memStore 0x104000 4,
     WasmSimdObsEvent.memLoad (0x002004 + 4 * avail.length) 4,
     WasmSimdObsEvent.memLoad 0x002000 4,
     WasmSimdObsEvent.branch false, WasmSimdObsEvent.branch false]
  obtain ⟨finalMem, v5', v6', v7', v9', v11', v12', v13', obs', hFinSz, hFinCells, hFinOut, hRunOuter⟩ :=
    simd_outer_loop_ind avail req avail.length req.length (0x002008 + 4 * avail.length)
      rfl rfl hH hJ (by omega) fnFr avail.length 0 (by omega)
      m1 (by omega) hLdAv1 hLdReq1 0#32 0#32 0#32 0#32 0#128 0#128 0#128 costProl obsProl
  have hRowStepsLe : simdRowSteps req.length ≤ 253 := by
    unfold simdRowSteps; omega
  have hFuelRem : simdRowSteps req.length * avail.length + 4 + 4 ≤ 2459 := by
    have h1 : simdRowSteps req.length * avail.length ≤ 253 * 8 := Nat.mul_le_mul hRowStepsLe hH
    omega
  have hShlH := bv32_shl2_s avail.length (by omega)
  have hJPtr : (0x002004#32 : BitVec 32) + BitVec.ofNat 32 (4 * avail.length) =
      BitVec.ofNat 32 (0x002004 + 4 * avail.length) := bv32_add_s _ _ (by omega)
  have hJEa : (BitVec.ofNat 32 (0x002004 + 4 * avail.length)).toNat + 0 = 0x002004 + 4 * avail.length := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 0x002004 + 4 * avail.length < 2 ^ 32 by omega)]
  have hReqPtrAdd : BitVec.ofNat 32 (0x002004 + 4 * avail.length) + (4#32 : BitVec 32) =
      BitVec.ofNat 32 (0x002008 + 4 * avail.length) := by
    rw [bv32_add_s _ _ (by omega)]; congr 1; omega
  have hMulHJ : BitVec.ofNat 32 avail.length * BitVec.ofNat 32 req.length =
      BitVec.ofNat 32 (avail.length * req.length) := bv32_mul_s _ _ (by omega)
  have hRetAdd : BitVec.ofNat 32 (avail.length * req.length) + (4#32 : BitVec 32) =
      BitVec.ofNat 32 (avail.length * req.length + 4) := bv32_add_s _ _ (by omega)
  refine ⟨finalMem, ?_, by omega, ?_, ?_⟩
  · unfold execSimdModule execSimdModuleObs
    have hfind : findExportedFuncSimd matrixPrivateSimdFrameMod "handle_frame" = some 0 := rfl
    have hinit : initExecStateSimd matrixPrivateSimdFrameMod 0
        [.i32 0#32, .i32 (BitVec.ofNat 32 inputBytes.length)] m0 =
        some { mem := m0, cost := WasmSimdCostVec.zero,
               frames := [{ locals := #[.i32 0#32, .i32 (BitVec.ofNat 32 inputBytes.length),
                                        .i32 0#32, .i32 0#32, .i32 0#32, .i32 0#32, .i32 0#32,
                                        .i32 0#32, .i32 0#32, .i32 0#32, .i32 0#32,
                                        .v128 0#128, .v128 0#128, .v128 0#128],
                            resultArity := 1,
                            labels := [{ kind := .func, arity := 1, resultArity := 1, vals := [],
                                         rest := matrixPrivateSimdFrameBody.body }] }] } := rfl
    rw [hfind]; dsimp only; rw [hinit]
    dsimp only [runSimdObs, matrixPrivateSimdFrameBody]
    -- 41 prologue steps: 2500 -> 2459
    rw [show (2500 : Nat) = 2499 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, arr14_get0, updateTopLabelSimd]
    rw [show (2499 : Nat) = 2498 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
    rw [show (2498 : Nat) = 2497 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd, boolToI32Simd]
    rw [show (2497 : Nat) = 2496 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, bv32_zero_bne_zero_s, Bool.false_eq_true, ↓reduceIte, Option.getD, BlockTypeSimd.arity]
    rw [show (2496 : Nat) = 2495 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, List.take_zero, List.nil_append, Nat.not_lt_zero, ↓reduceIte]
    rw [show (2495 : Nat) = 2494 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, arr14_get1, updateTopLabelSimd]
    rw [show (2494 : Nat) = 2493 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
    rw [show (2493 : Nat) = 2492 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd, boolToI32Simd, decide_eq_false hNotLt8, Bool.false_eq_true, ↓reduceIte]
    rw [show (2492 : Nat) = 2491 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, bv32_zero_bne_zero_s, Bool.false_eq_true, ↓reduceIte, Option.getD, BlockTypeSimd.arity]
    rw [show (2491 : Nat) = 2490 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, List.take_zero, List.nil_append, Nat.not_lt_zero, ↓reduceIte]
    rw [show (2490 : Nat) = 2489 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
    rw [show (2489 : Nat) = 2488 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, execLoadSimd, show (0x002000#32 : BitVec 32).toNat + 0 = 0x002000 by decide, hLdH, updateTopLabelSimd]
    rw [show (2488 : Nat) = 2487 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, arr14_size, show (2 : Nat) < 14 by decide, ↓reduceIte, arr14_set2]
    rw [show (2487 : Nat) = 2486 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
    rw [show (2486 : Nat) = 2485 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, arr14_get2, updateTopLabelSimd]
    rw [show (2485 : Nat) = 2484 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
    rw [show (2484 : Nat) = 2483 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd, hShlH]
    rw [show (2483 : Nat) = 2482 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd, hJPtr]
    rw [show (2482 : Nat) = 2481 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, arr14_size, show (1 : Nat) < 14 by decide, ↓reduceIte, arr14_set1]
    rw [show (2481 : Nat) = 2480 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, execLoadSimd, hJEa, hLdJ, updateTopLabelSimd]
    rw [show (2480 : Nat) = 2479 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, arr14_size, show (3 : Nat) < 14 by decide, ↓reduceIte, arr14_set3]
    rw [show (2479 : Nat) = 2478 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, arr14_get1, updateTopLabelSimd]
    rw [show (2478 : Nat) = 2477 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
    rw [show (2477 : Nat) = 2476 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd, hReqPtrAdd]
    rw [show (2476 : Nat) = 2475 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, arr14_size, show (1 : Nat) < 14 by decide, ↓reduceIte, arr14_set1]
    rw [show (2475 : Nat) = 2474 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, arr14_get2, updateTopLabelSimd]
    rw [show (2474 : Nat) = 2473 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, arr14_get3, updateTopLabelSimd]
    rw [show (2473 : Nat) = 2472 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd, hMulHJ]
    rw [show (2472 : Nat) = 2471 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, arr14_size, show (10 : Nat) < 14 by decide, ↓reduceIte, arr14_set10]
    rw [show (2471 : Nat) = 2470 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
    rw [show (2470 : Nat) = 2469 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, arr14_get10, updateTopLabelSimd]
    rw [show (2469 : Nat) = 2468 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, execStore32Simd, show (0x104000#32 : BitVec 32).toNat + 0 = 0x104000 by decide, hStoreOk, updateTopLabelSimd]
    rw [show (2468 : Nat) = 2467 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
    rw [show (2467 : Nat) = 2466 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
    rw [show (2466 : Nat) = 2465 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, arr14_size, show (0 : Nat) < 14 by decide, ↓reduceIte, arr14_set0]
    rw [show (2465 : Nat) = 2464 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
    rw [show (2464 : Nat) = 2463 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, arr14_size, show (8 : Nat) < 14 by decide, ↓reduceIte, arr14_set8]
    rw [show (2463 : Nat) = 2462 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
    rw [show (2462 : Nat) = 2461 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, arr14_size, show (4 : Nat) < 14 by decide, ↓reduceIte, arr14_set4]
    rw [show (2461 : Nat) = 2460 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, BlockTypeSimd.arity]
    rw [show (2460 : Nat) = 2459 + 1 by rfl, runSimdObsAux_succ]; simp only [stepSimdObs, BlockTypeSimd.arity]
    have hCostProlEq :
        ((((((((((((((((((((((((((((((((((((((WasmSimdCostVec.zero.add { alu := 1 }).add { alu := 1 }).add
          { alu := 1 }).add { branch := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add
          { branch := 1 }).add { alu := 1 }).add { mem := 1 }).add { alu := 1 }).add { alu := 1 }).add
          { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add
          { mem := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add
          { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { mulDiv := 1 }).add { alu := 1 }).add
          { alu := 1 }).add { alu := 1 }).add { mem := 1 }).add { alu := 1 }).add { alu := 1 }).add
          { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add
          { branch := 1 }).add { branch := 1 } = costProl := rfl
    have hRemSplit : (2459 : Nat) =
        simdRowSteps req.length * avail.length + 4 + (2459 - (simdRowSteps req.length * avail.length + 4)) := by omega
    let tailFuel := 2459 - (simdRowSteps req.length * avail.length + 4)
    have hTailGe : 4 ≤ tailFuel := by dsimp only [tailFuel]; omega
    obtain ⟨tf', htf⟩ : ∃ tf', tailFuel = tf' + 4 := ⟨tailFuel - 4, by omega⟩
    simp only [hCostProlEq, List.reverse_nil, List.nil_append, List.reverse_cons, List.cons_append]
    rw [show (0x104004#32 : BitVec 32) = BitVec.ofNat 32 (0x104004 + 0 * req.length) by simp]
    change eraseSimdObs (runSimdObsAux matrixPrivateSimdFrameMod 2459
      { mem := m1, cost := costProl,
        frames := [{ locals := #[.i32 0x002004#32, .i32 (BitVec.ofNat 32 (0x002008 + 4 * avail.length)),
                                 .i32 (BitVec.ofNat 32 avail.length), .i32 (BitVec.ofNat 32 req.length),
                                 .i32 (BitVec.ofNat 32 0), .i32 0#32, .i32 0#32, .i32 0#32,
                                 .i32 (BitVec.ofNat 32 (0x104004 + 0 * req.length)),
                                 .i32 0#32, .i32 (BitVec.ofNat 32 (avail.length * req.length)),
                                 .v128 0#128, .v128 0#128, .v128 0#128],
                     resultArity := 1,
                     labels := [{ kind := .loop matrixPrivateSimdOuterBody, arity := 0, resultArity := 0,
                                  vals := [], rest := matrixPrivateSimdOuterBody },
                                { kind := .block, arity := 0, resultArity := 0, vals := [], rest := [] },
                                fnFr] }] } obsProl) = _
    rw [hRemSplit, hRunOuter]
    change eraseSimdObs (runSimdObsAux matrixPrivateSimdFrameMod tailFuel _ obs') = _
    rw [htf, show tf' + 4 = tf' + 1 + 1 + 1 + 1 by omega]
    dsimp only [fnFr]
    rw [runSimdObsAux_succ]; simp only [stepSimdObs, arr14_get10, updateTopLabelSimd]
    rw [runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd]
    rw [runSimdObsAux_succ]; simp only [stepSimdObs, updateTopLabelSimd, hRetAdd]
    rw [runSimdObsAux_succ]; simp only [stepSimdObs, finishCallFrameSimd, List.length_cons, List.length_nil,
                                            show ¬ (1 < 1) by decide, ↓reduceIte, List.take_succ_cons,
                                            List.take_zero, List.reverse_cons, List.reverse_nil, List.nil_append,
                                            eraseSimdObs]
    congr 1; simp only [WasmSimdCostVec.add, costProl]; congr 1 <;> omega
  · rw [show avail.length * req.length + 4 = 4 + avail.length * req.length by omega]
    change readBytes finalMem 0x104000 (4 + avail.length * req.length) = _
    rw [readBytes_append_s finalMem 0x104000 4 (avail.length * req.length)]
    have h1 : readBytes finalMem 0x104000 4 =
        encodeU32LE (BitVec.ofNat 32 (avail.length * req.length)) := by
      rw [← hm1LenRead]; apply readBytes_pointwise_s
      intro k hk; exact hFinOut (0x104000 + k) (Or.inl (by omega))
    have h2 : readBytes finalMem (0x104000 + 4) (avail.length * req.length) =
        scalarMatrixRef avail req := by
      have hlenEq : (scalarMatrixRef avail req).length = avail.length * req.length :=
        scalarMatrixRef_length avail req
      rw [← hlenEq]; apply readBytes_list_s
      intro idx hidx
      have hidx' : idx < avail.length * req.length := by rw [← hlenEq]; exact hidx
      have hJpos : 0 < req.length := by
        cases hJ0 : req.length with | zero => rw [hJ0, Nat.mul_zero] at hidx'; omega | succ _ => omega
      let r := idx / req.length
      let c := idx % req.length
      have hr : r < avail.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx')
      have hc : c < req.length := Nat.mod_lt idx hJpos
      have hIdxEq : r * req.length + c = idx := by
        have := Nat.div_add_mod idx req.length; rw [Nat.mul_comm] at this; exact this
      have hGet := scalarMatrixRef_getElem? avail req r hr c hc
      rw [hIdxEq, List.getElem?_eq_getElem hidx] at hGet
      injection hGet with hValEq; rw [hValEq, ← hIdxEq]
      simpa [Nat.add_assoc] using hFinCells r hr c hc (Nat.zero_le r)
    rw [h1, h2]
  · have hSec1 : readBytes finalMem standardPrivateLayout.secretRegion.base standardPrivateLayout.secretRegion.len =
        readBytes m1 standardPrivateLayout.secretRegion.base standardPrivateLayout.secretRegion.len := by
      apply readBytes_pointwise_s; intro k hk
      exact hFinOut _ (Or.inr (by simp only [standardPrivateLayout] at hk ⊢; omega))
    have hSec2 : readBytes m1 standardPrivateLayout.secretRegion.base standardPrivateLayout.secretRegion.len =
        readBytes m0 standardPrivateLayout.secretRegion.base standardPrivateLayout.secretRegion.len := by
      apply readBytes_pointwise_s; intro k hk
      exact hm1Outside _ (Or.inr (by simp only [standardPrivateLayout] at hk ⊢; omega))
    rw [hSec1, hSec2]
    exact preparePrivateMem_preserves_secret standardPrivateLayout_valid initMem []
      inputBytes entropyBytes (by decide) (by rw [hInLen]; simp only [standardPrivateLayout]; omega) hEnt

/-! ## 5. Canonical Admission Theorems for `wasm_simd128` Private Split/Join Worker -/

def matrixPrivateSimdCostBound : WrelaCore.Constitution.CostBound :=
  { alu    := { linNum := 36, linDen := 1, logMul := 0, quadMul := 22, constVal := 37 }
    mem    := { linNum := 1,  linDen := 1, logMul := 0, quadMul := 2,  constVal := 3 }
    branch := { linNum := 8,  linDen := 1, logMul := 0, quadMul := 2,  constVal := 5 }
    mulDiv := { linNum := 0,  linDen := 1, logMul := 0, quadMul := 0,  constVal := 1 } }

def matrixPrivateSimdContract (expD : List UInt8) : WasmSimdAppContract :=
  { profile        := .wasm_simd128_private
    layout         := standardPrivateLayout
    entryName      := "handle_frame"
    entrySig       := .i32PairToI32
    expectedDigest := some expD
    fuelLimit      := 2500
    costBound      := { alu := 1253, mem := 115, branch := 133, mulDiv := 1, call := 0, simd := 120 } }

private theorem matrixPrivateSimd_unpack_ret (k : Nat) (hk : k ≤ 64) :
    unpackFrameRet (BitVec.ofNat 32 (k + 4)) = (0#32, k + 4, 0) := by
  have hfin : ∀ i : Fin 65, unpackFrameRet (BitVec.ofNat 32 (i.val + 4)) = (0#32, i.val + 4, 0) := by
    decide
  exact hfin ⟨k, by omega⟩

private theorem decode_u8_seq_outcome_s (bs : List UInt8) (hlen : bs.length ≤ 64) :
    decodeWasmSeqOutcome (.seq .u8 0 64) (BitVec.ofNat 32 (bs.length + 4))
      (encodeU32LE (BitVec.ofNat 32 bs.length) ++ bs) =
      some (.ok (.seq (bs.map (fun b => CanonVal.u64 b.toNat)))) := by
  unfold decodeWasmSeqOutcome
  have hNonNeg : ¬ ((BitVec.ofNat 32 (bs.length + 4)).toInt < 0) := by
    have hfin : ∀ k : Fin 65, ¬ ((BitVec.ofNat 32 (k.val + 4)).toInt < 0) := by decide
    exact hfin ⟨bs.length, by omega⟩
  simp only [hNonNeg, ↓reduceIte]
  unfold decodeWasmRetVal
  have u8_mod : ∀ n : Nat, (UInt8.ofNat n).toNat = n % 256 := fun n => by
    change (BitVec.ofNat 8 n).toNat = n % 256; simp [BitVec.toNat_ofNat]
  have hdec4 : decodeU32LE (encodeU32LE (BitVec.ofNat 32 bs.length) ++ bs) =
      .ok (BitVec.ofNat 32 bs.length, bs) := by
    unfold decodeU32LE encodeU32LE; simp only [List.cons_append, List.nil_append]
    have hlt : bs.length < 2 ^ 32 := by omega
    have hmod : (BitVec.ofNat 32 bs.length).toNat = bs.length := by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    rw [hmod, u8_mod, u8_mod, u8_mod, u8_mod]
    congr 2; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega
  rw [hdec4]; dsimp only
  have hmod : (BitVec.ofNat 32 bs.length).toNat = bs.length := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show bs.length < 2 ^ 32 by omega)]
  rw [hmod]
  simp only [show (decide (0 ≤ bs.length) && decide (bs.length ≤ 64)) = true by simp [hlen], ↓reduceIte]
  have hgo : ∀ (xs : List UInt8),
      decodeWasmElemList .u8 xs.length xs = some (xs.map (fun b => CanonVal.u64 b.toNat)) := by
    intro xs; induction xs with
    | nil => rfl
    | cons x rest ih => simp only [List.length_cons, decodeWasmElemList, ih, List.map_cons]; rfl
  rw [hgo bs]; rfl

theorem matrixPrivateSimdFrame_total_correct_canon
    (dep : CanonDeploy) (expD : List UInt8)
    (hLenD : expD.length = 32)
    (hDepExtra : dep.extraConstraints = [])
    (hVal : validatePrivateSimdApp (matrixPrivateSimdContract expD) matrixPrivateSimdFrameBytes (some expD) =
            .ok { mod := matrixPrivateSimdFrameMod }) :
    TotalCorrectWasmSimdCanon
      matrixCanonBehavior dep (matrixPrivateSimdContract expD)
      matrixPrivateSimdFrameBytes matrixPrivateSimdCostBound 0 8 (some expD) := by
  refine ⟨expD, rfl, hLenD, rfl, { mod := matrixPrivateSimdFrameMod }, hVal, rfl, rfl,
          ?_, by decide, by decide, ?_, ?_, rfl, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · simp [matrixPrivateSimdCostBound, WrelaCore.Constitution.CostBound.valid,
          WrelaCore.Constitution.AxisBound.valid]
  · rw [hDepExtra]; intro kv hkv; cases hkv
  · intro pm hpm; simp [matrixPureSpec] at hpm; rcases hpm with rfl | rfl <;> rfl
  · intro pm hpm; simp [matrixPureSpec] at hpm; rcases hpm with rfl | rfl <;> rfl
  · dsimp only [matrixPrivateSimdContract]; decide
  · dsimp only [matrixPrivateSimdContract]; decide
  · intro argVals inputBytes entropyBytes initMem hEnc _hInLe _hPg hSz hEnt _hDom
    obtain ⟨avail, req, hArgEq, hH, hJ, hInEq⟩ := unpack_matrix_pure_args argVals inputBytes hEnc
    subst hArgEq; subst hInEq
    have hHJle : avail.length * req.length ≤ 64 := Nat.mul_le_mul hH hJ
    obtain ⟨finalMem, hExec, hFinSz, hReadOut, hReadSec⟩ :=
      matrixPrivateSimdFrame_exec_exact initMem avail req entropyBytes hH hJ hSz hEnt
    refine ⟨BitVec.ofNat 32 (avail.length * req.length + 4), finalMem, _,
            .ok (.seq ((scalarMatrixRef avail req).map (fun b => CanonVal.u64 b.toNat))),
            hExec, hFinSz, ?_, ?_, ?_⟩
    · simp only [WasmSimdCostVec.le, matrixPrivateSimdContract]
      have hA : simdRowAlu req.length ≤ 152 := by unfold simdRowAlu; omega
      have hM : simdRowMem req.length ≤ 14 := by unfold simdRowMem; omega
      have hB : simdRowBranch req.length ≤ 16 := by unfold simdRowBranch; omega
      have hS : simdRowSimd req.length ≤ 15 := by unfold simdRowSimd; omega
      have hA8 := Nat.mul_le_mul hA hH
      have hM8 := Nat.mul_le_mul hM hH
      have hB8 := Nat.mul_le_mul hB hH
      have hS8 := Nat.mul_le_mul hS hH
      omega
    · rw [scalar_matrix_input_size]
      have hM1 : avail.length ≤ max avail.length req.length := Nat.le_max_left _ _
      have hM2 : req.length ≤ max avail.length req.length := Nat.le_max_right _ _
      have hMM : req.length * avail.length ≤ max avail.length req.length * max avail.length req.length :=
        Nat.mul_le_mul hM2 hM1
      have h22m : 22 * max avail.length req.length * max avail.length req.length =
          22 * (max avail.length req.length * max avail.length req.length) := Nat.mul_assoc _ _ _
      have h2m : 2 * max avail.length req.length * max avail.length req.length =
          2 * (max avail.length req.length * max avail.length req.length) := Nat.mul_assoc _ _ _
      have hRowAS : simdRowAlu req.length + simdRowSimd req.length ≤ 22 * req.length + 36 := by
        unfold simdRowAlu simdRowSimd; omega
      have hRowM : simdRowMem req.length ≤ 2 * req.length + 1 := by unfold simdRowMem; omega
      have hRowB : simdRowBranch req.length ≤ 2 * req.length + 8 := by unfold simdRowBranch; omega
      have hMulAS : (simdRowAlu req.length + simdRowSimd req.length) * avail.length ≤
          (22 * req.length + 36) * avail.length := Nat.mul_le_mul_right avail.length hRowAS
      have hMulM : simdRowMem req.length * avail.length ≤ (2 * req.length + 1) * avail.length :=
        Nat.mul_le_mul_right avail.length hRowM
      have hMulB : simdRowBranch req.length * avail.length ≤ (2 * req.length + 8) * avail.length :=
        Nat.mul_le_mul_right avail.length hRowB
      have hDistAS : simdRowAlu req.length * avail.length + simdRowSimd req.length * avail.length =
          (simdRowAlu req.length + simdRowSimd req.length) * avail.length := (Nat.add_mul _ _ _).symm
      have hE1 : (22 * req.length + 36) * avail.length = 22 * (req.length * avail.length) + 36 * avail.length := by
        rw [Nat.add_mul, Nat.mul_assoc]
      have hE2 : (2 * req.length + 1) * avail.length = 2 * (req.length * avail.length) + avail.length := by
        rw [Nat.add_mul, Nat.mul_assoc, Nat.one_mul]
      have hE3 : (2 * req.length + 8) * avail.length = 2 * (req.length * avail.length) + 8 * avail.length := by
        rw [Nat.add_mul, Nat.mul_assoc]
      simp only [wasmSimdCostWithinBound, wasmSimdCostToCoreCostVec, WrelaCore.Isa.Rv64.CostVec.le,
                 matrixPrivateSimdCostBound, WrelaCore.Constitution.CostBound.eval,
                 WrelaCore.Constitution.AxisBound.eval, WrelaCore.Semantics.ceilDiv,
                 beq_iff_eq, Nat.one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.div_one,
                 h22m, h2m]
      omega
    · rw [matrixPrivateSimd_unpack_ret (avail.length * req.length) hHJle]
      dsimp only [matrixPrivateSimdContract]
      refine ⟨by simp [standardPrivateLayout]; omega,
              rfl, ?_, scalar_matrix_canon_ensure_holds avail req hH hJ, hReadSec⟩
      rw [hReadOut, ← scalarMatrixRef_length avail req]
      exact decode_u8_seq_outcome_s (scalarMatrixRef avail req)
        (by rw [scalarMatrixRef_length]; exact hHJle)
  · intro argVals inputBytes entropyBytes mem1 mem2 hEnc _hInLe _hPg1 hSz1 _hPg2 hSz2 _hAgr hEnt _hDom
    obtain ⟨avail, req, hArgEq, hH, hJ, hInEq⟩ := unpack_matrix_pure_args argVals inputBytes hEnc
    subst hArgEq; subst hInEq
    have hHJle : avail.length * req.length ≤ 64 := Nat.mul_le_mul hH hJ
    obtain ⟨f1', hE1, _, hOut1, _⟩ :=
      matrixPrivateSimdFrame_exec_exact mem1 avail req entropyBytes hH hJ hSz1 hEnt
    obtain ⟨f2', hE2, _, hOut2, _⟩ :=
      matrixPrivateSimdFrame_exec_exact mem2 avail req entropyBytes hH hJ hSz2 hEnt
    intro m1 m2 ret1 f1 c1 ret2 f2 c2 hRun1 hRun2
    dsimp only [m1, m2, matrixPrivateSimdContract] at hRun1 hRun2
    change execSimdModule matrixPrivateSimdFrameMod "handle_frame" _ _ 2500 = _ at hRun1 hRun2
    rw [hE1] at hRun1; rw [hE2] at hRun2
    injection hRun1 with hV1 hF1 _; injection hV1 with hR1; injection hR1 with hRet1
    injection hRun2 with hV2 hF2 _; injection hV2 with hR2; injection hR2 with hRet2
    subst hRet1; subst hRet2
    refine ⟨rfl, ?_⟩
    rw [matrixPrivateSimd_unpack_ret (avail.length * req.length) hHJle]
    change extractPublicReplyMem standardPrivateLayout f1 0#32 0 (avail.length * req.length + 4) 0 =
           extractPublicReplyMem standardPrivateLayout f2 0#32 0 (avail.length * req.length + 4) 0
    unfold extractPublicReplyMem
    rw [← hF1, ← hF2, hOut1, hOut2]; rfl

end CasSeed.Wasm.SharedRegionsMatrix.PrivateSimdFrame
