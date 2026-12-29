/-
  FeatureMaskBatchScalarFrameProof: Private-ABI `handle_frame` proof for Workload 2
  (`feature_mask_batch_u32`) under the strictly scalar `wasm_int` profile, plus the
  shared target-independent canonical specification bridge (`feature_mask_batch_u32`
  `CanonBehavior` <-> `WorkloadSpecs.featureMaskBatchSpec`).

  CRITICAL TARGET-ISOLATION DISCIPLINE:
  - ZERO `WasmSimd` import! Imports ONLY `WrelaCore.Core.Canonical`,
    `WrelaTargets.Isa.Wasm`, `WrelaTargets.Isa.WasmTarget`,
    `WrelaTargets.Isa.WasmSeqTarget`, and `WorkloadSpecs`.
  - ZERO `sorry`, ZERO custom `axiom`, ZERO `native_decide`, ZERO `bv_decide`,
    ZERO `unsafe`, ZERO `partial`, ZERO `implemented_by`, ZERO `Float`.
-/

import WrelaCore.Core.Canonical
import WrelaTargets.Isa.Wasm
import WrelaTargets.Isa.WasmTarget
import WrelaTargets.Isa.WasmSeqTarget
import WorkloadSpecs

namespace WrelaTargets.Wasm.SimdWorkloads.FeatureMaskBatchScalarFrame

open WrelaCore.Core.RelationalContract
open WrelaCore.Core.Canonical
open WrelaTargets.Isa.Wasm
open WrelaTargets.Isa.WasmTarget
open WrelaTargets.Isa.WasmSeqTarget
open WrelaTargets.Wasm.SimdWorkloads

/-! ## 1. Shared Canonical Spec Definition & Bridge (`feature_mask_batch_u32`) -/

def maskCanonPureSpec : CanonPure :=
  { name := "feature_mask_batch_u32"
    params :=
      [ { name := "req", ty := .seq (.bitVec 32) 0 64 }
      , { name := "avail", ty := .bitVec 32 } ]
    retTy := .seq .u8 0 64
    dom :=
      .binOp .and
        (.binOp .lt (.var "avail") (.u64Lit 4294967296))
        (.quant .forallQ "j" (.u64Lit 0) (.call "len" [.var "req"])
          (.binOp .lt (.index (.var "req") (.var "j")) (.u64Lit 4294967296)))
    accept := .boolLit true
    ensure :=
      .binOp .and
        (.binOp .eq (.call "len" [.var "result"]) (.call "len" [.var "req"]))
        (.quant .forallQ "j" (.u64Lit 0) (.call "len" [.var "req"])
          (.binOp .eq (.index (.var "result") (.var "j"))
            (.ifE (.binOp .eq (.binOp .bitAnd (.index (.var "req") (.var "j")) (.var "avail"))
                              (.index (.var "req") (.var "j")))
                  (.u64Lit 1)
                  (.u64Lit 0))))
    tie := .unique }

def maskCanonBehavior : CanonBehavior := .pure maskCanonPureSpec

/-- Unpack packed `CanonVal.seq` elements of `BitVec<32>` into `List UInt32`. -/
theorem decode_u32_seq_from_encode (xs : List CanonVal) (bs : List UInt8)
    (h : encodeWasmElemList (.bitVec 32) xs = some bs) :
    ∃ req : List UInt32,
      xs = req.map (fun r => CanonVal.u64 r.toNat) ∧
      bs = req.flatMap (fun r => encodeU32LE r.toBitVec) := by
  induction xs generalizing bs with
  | nil =>
    simp [encodeWasmElemList] at h
    subst h
    exact ⟨[], rfl, rfl⟩
  | cons x rest ih =>
    unfold encodeWasmElemList at h
    cases hx : encodeWasmElemVal (.bitVec 32) x with
    | none => simp [hx] at h
    | some bx =>
      simp only [hx, bind, Option.bind] at h
      cases hr : encodeWasmElemList (.bitVec 32) rest with
      | none => simp [hr] at h
      | some br =>
        simp only [hr, pure, Option.some.injEq] at h
        subst h
        cases x with
        | u64 v =>
          simp only [encodeWasmElemVal] at hx
          by_cases hv : v < 2 ^ 32
          · simp only [hv, ↓reduceIte, Option.some.injEq] at hx
            subst hx
            obtain ⟨req, hreq, hbs⟩ := ih br hr
            let u : UInt32 := UInt32.ofNat v
            have huNat : u.toNat = v := by
              simp [u, Nat.mod_eq_of_lt hv]
            have huBv : u.toBitVec = BitVec.ofNat 32 v := by
              apply BitVec.eq_of_toNat_eq
              simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]
              exact huNat
            refine ⟨u :: req, by simp [hreq, huNat], by simp [hbs, huBv]⟩
          · simp [hv] at hx
        | _ => simp [encodeWasmElemVal] at hx

/-- Unpack `encodeWasmPureArgs` for `feature_mask_batch_u32` into `req : List UInt32` (len ≤ 64)
    and `avail : UInt32`, plus exact packed `inputBytes` layout. -/
theorem unpack_mask_pure_args (argVals : List CanonVal) (inputBytes : List UInt8)
    (hEnc : encodeWasmPureArgs maskCanonPureSpec.params argVals = some inputBytes) :
    ∃ (req : List UInt32) (avail : UInt32),
      argVals = [.seq (req.map (fun r => CanonVal.u64 r.toNat)), .u64 avail.toNat] ∧
      req.length ≤ 64 ∧
      inputBytes =
        encodeU32LE (BitVec.ofNat 32 req.length) ++
        req.flatMap (fun r => encodeU32LE r.toBitVec) ++
        encodeU32LE avail.toBitVec := by
  cases argVals with
  | nil => simp [encodeWasmPureArgs, maskCanonPureSpec] at hEnc
  | cons vr rest1 =>
    cases rest1 with
    | nil => simp [encodeWasmPureArgs, maskCanonPureSpec] at hEnc
    | cons va rest2 =>
      cases rest2 with
      | cons _ _ => simp [encodeWasmPureArgs, maskCanonPureSpec] at hEnc
      | nil =>
        cases hvr : encodeWasmParamVal (.seq (.bitVec 32) 0 64) vr with
        | none => simp [encodeWasmPureArgs, maskCanonPureSpec, hvr] at hEnc
        | some br =>
          cases hva : encodeWasmParamVal (.bitVec 32) va with
          | none => simp [encodeWasmPureArgs, maskCanonPureSpec, hvr, hva] at hEnc
          | some ba =>
            simp only [encodeWasmPureArgs, maskCanonPureSpec, hvr, hva, bind, Option.bind,
                       List.append_nil] at hEnc
            cases vr with
            | seq xs =>
              simp only [encodeWasmParamVal] at hvr
              by_cases hrx : (decide (0 ≤ xs.length) && decide (xs.length ≤ 64) && decide (xs.length < 2 ^ 32)) = true
              · simp only [hrx, ↓reduceIte] at hvr
                cases hbr : encodeWasmElemList (.bitVec 32) xs with
                | none => simp [hbr, bind, Option.bind] at hvr
                | some er =>
                  simp only [hbr, bind, Option.bind, pure, Option.some.injEq] at hvr
                  obtain ⟨req, hreqEq, herEq⟩ := decode_u32_seq_from_encode xs er hbr
                  subst hreqEq
                  have hreqLe : req.length ≤ 64 := by
                    simp only [List.length_map, Bool.and_eq_true, decide_eq_true_eq] at hrx
                    exact hrx.1.2
                  cases va with
                  | u64 av =>
                    simp only [encodeWasmParamVal, encodeWasmElemVal] at hva
                    by_cases hav : av < 2 ^ 32
                    · simp only [hav, ↓reduceIte, Option.some.injEq] at hva
                      let uAv : UInt32 := UInt32.ofNat av
                      have huNat : uAv.toNat = av := by
                        simp [uAv, Nat.mod_eq_of_lt hav]
                      have huBv : uAv.toBitVec = BitVec.ofNat 32 av := by
                        apply BitVec.eq_of_toNat_eq
                        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hav]
                        exact huNat
                      simp only [pure, Option.some.injEq] at hEnc
                      refine ⟨req, uAv, by simp [huNat], hreqLe, ?_⟩
                      rw [← hEnc, ← hvr, ← hva, herEq, huBv]
                      simp only [List.length_map, List.append_assoc]
                    · simp [hav] at hva
                  | _ => simp [encodeWasmParamVal, encodeWasmElemVal] at hva
              · simp only [hrx] at hvr; cases hvr
            | _ => simp [encodeWasmParamVal, encodeWasmElemVal] at hvr

/-- Bitwise AND of two `UInt32` values agrees with `BitVec 64` AND on their `.toNat` projections. -/
private theorem u32_and_toNat (r a : UInt32) :
    (r &&& a).toNat = r.toNat &&& a.toNat := by
  cases r with | ofBitVec rb =>
  cases a with | ofBitVec ab =>
  change (rb &&& ab).toNat = rb.toNat &&& ab.toNat
  exact BitVec.toNat_and rb ab

private theorem bv64_and_u32_toNat (r a : UInt32) :
    (BitVec.ofNat 64 r.toNat &&& BitVec.ofNat 64 a.toNat).toNat = (r &&& a).toNat := by
  have hr : r.toNat < 2 ^ 64 := by have := r.toBitVec.isLt; change r.toNat < 2 ^ 32 at this; omega
  have ha : a.toNat < 2 ^ 64 := by have := a.toBitVec.isLt; change a.toNat < 2 ^ 32 at this; omega
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt ha, ← u32_and_toNat]

private theorem u32_and_eq_iff (r a : UInt32) :
    ((r &&& a).toNat == r.toNat) = ((r &&& a) == r) := by
  by_cases h : (r &&& a) = r
  · rw [beq_iff_eq.mpr (congrArg UInt32.toNat h), beq_iff_eq.mpr h]
  · have hnat : (r &&& a).toNat ≠ r.toNat := by
      intro heq
      apply h
      cases r with | ofBitVec rb =>
      cases a with | ofBitVec ab =>
      change UInt32.ofBitVec (rb &&& ab) = UInt32.ofBitVec rb
      exact congrArg UInt32.ofBitVec (BitVec.eq_of_toNat_eq heq)
    rw [beq_eq_false_iff_ne.mpr hnat, beq_eq_false_iff_ne.mpr h]

/-- Helper: `foldlM` of `forallQ` in `feature_mask_batch_u32`'s `ensure` returns `some true`. -/
private theorem foldlM_mask_forall (req : List UInt32) (avail : UInt32) (_hle : req.length ≤ 64)
    (f : Nat) (hf : 6 ≤ f) :
    let resSeq := (featureMaskBatchSpec req avail).map (fun b => CanonVal.u64 b.toNat)
    let reqSeq := req.map (fun r => CanonVal.u64 r.toNat)
    ∀ k ≤ req.length,
      ((List.range k).map (fun j => 0 + j)).foldlM
        (fun (acc : Bool) j =>
          if !acc then some false
          else
            match evalExpr f []
                (envBind [("result", .seq resSeq), ("req", .seq reqSeq), ("avail", .u64 avail.toNat)] "j" (.u64 j)) []
                (.binOp .eq (.index (.var "result") (.var "j"))
                  (.ifE (.binOp .eq (.binOp .bitAnd (.index (.var "req") (.var "j")) (.var "avail"))
                                    (.index (.var "req") (.var "j")))
                        (.u64Lit 1)
                        (.u64Lit 0))) with
            | some (.bool b) => some b
            | _ => none) true = some true := by
  intro resSeq reqSeq k
  induction k with
  | zero => intro _; rfl
  | succ k' ih =>
    intro hk
    have hk' : k' ≤ req.length := by omega
    have hlt : k' < req.length := by omega
    rw [List.range_succ, List.map_append, List.map_singleton, List.foldlM_append, ih hk']
    simp only [bind, Option.bind, List.foldlM_cons, List.foldlM_nil, Nat.zero_add,
               Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 5 := ⟨f - 5, by omega⟩
    have hf'Pos : 1 ≤ f' := by omega
    have hgetReq : reqSeq[k']? = some (.u64 (req[k']'hlt).toNat) := by
      dsimp only [reqSeq]
      rw [List.getElem?_map, List.getElem?_eq_getElem hlt]; rfl
    have hgetRes : resSeq[k']? = some (.u64 (featureMaskMatch (req[k']'hlt) avail).toNat) := by
      dsimp only [resSeq]
      rw [List.getElem?_map, List.getElem?_eq_getElem (by rw [featureMaskBatchSpec_length]; exact hlt),
          featureMaskBatchSpec_getElem req avail k' hlt]
      rfl
    have h1r : u64InRange 1 = true := by decide
    have h0r : u64InRange 0 = true := by decide
    have hStepVal :
        evalExpr (f' + 5) []
          (envBind [("result", .seq resSeq), ("req", .seq reqSeq), ("avail", .u64 avail.toNat)] "j" (.u64 k')) []
          (.binOp .eq (.index (.var "result") (.var "j"))
            (.ifE (.binOp .eq (.binOp .bitAnd (.index (.var "req") (.var "j")) (.var "avail"))
                              (.index (.var "req") (.var "j")))
                  (.u64Lit 1)
                  (.u64Lit 0))) = some (.bool true) := by
      let envJ := envBind [("result", .seq resSeq), ("req", .seq reqSeq), ("avail", .u64 avail.toNat)] "j" (.u64 k')
      have hResJ : evalExpr (f' + 4) [] envJ [] (.index (.var "result") (.var "j")) =
          some (.u64 (featureMaskMatch (req[k']'hlt) avail).toNat) := by
        change evalExpr ((f' + 3) + 1) [] envJ [] (.index (.var "result") (.var "j")) = _
        unfold evalExpr; dsimp only
        have hv1 : evalExpr (f' + 3) [] envJ [] (.var "result") = some (.seq resSeq) := by
          change evalExpr ((f' + 2) + 1) [] envJ [] (.var "result") = _; unfold evalExpr; rfl
        have hv2 : evalExpr (f' + 3) [] envJ [] (.var "j") = some (.u64 k') := by
          change evalExpr ((f' + 2) + 1) [] envJ [] (.var "j") = _; unfold evalExpr; rfl
        rw [hv1, hv2]; exact hgetRes
      have hReqJ : ∀ g, evalExpr (g + 2) [] envJ [] (.index (.var "req") (.var "j")) =
          some (.u64 (req[k']'hlt).toNat) := by
        intro g
        unfold evalExpr; dsimp only
        have hv1 : evalExpr (g + 1) [] envJ [] (.var "req") = some (.seq reqSeq) := by unfold evalExpr; rfl
        have hv2 : evalExpr (g + 1) [] envJ [] (.var "j") = some (.u64 k') := by unfold evalExpr; rfl
        rw [hv1, hv2]; exact hgetReq
      have hAv : evalExpr (f' + 1) [] envJ [] (.var "avail") = some (.u64 avail.toNat) := by
        unfold evalExpr; rfl
      have hBitAnd : evalExpr (f' + 2) [] envJ [] (.binOp .bitAnd (.index (.var "req") (.var "j")) (.var "avail")) =
          some (.u64 (req[k']'hlt &&& avail).toNat) := by
        change evalExpr ((f' + 1) + 1) [] envJ [] _ = _
        unfold evalExpr; dsimp only
        have hReq1 : evalExpr (f' + 1) [] envJ [] (.index (.var "req") (.var "j")) =
            some (.u64 (req[k']'hlt).toNat) := by
          unfold evalExpr; dsimp only
          have hv1 : evalExpr f' [] envJ [] (.var "req") = some (.seq reqSeq) := by
            cases f' with
            | zero => exfalso; omega
            | succ _ => unfold evalExpr; rfl
          have hv2 : evalExpr f' [] envJ [] (.var "j") = some (.u64 k') := by
            cases f' with
            | zero => exfalso; omega
            | succ _ => unfold evalExpr; rfl
          rw [hv1, hv2]; exact hgetReq
        rw [hReq1, hAv]
        simp only [evalBinOp, bv64_and_u32_toNat]
      have hCond : evalExpr (f' + 4) [] envJ []
          (.ifE (.binOp .eq (.binOp .bitAnd (.index (.var "req") (.var "j")) (.var "avail"))
                            (.index (.var "req") (.var "j")))
                (.u64Lit 1) (.u64Lit 0)) =
          some (.u64 (featureMaskMatch (req[k']'hlt) avail).toNat) := by
        change evalExpr ((f' + 3) + 1) [] envJ [] _ = _
        unfold evalExpr; dsimp only
        have hEqE : evalExpr (f' + 3) [] envJ []
            (.binOp .eq (.binOp .bitAnd (.index (.var "req") (.var "j")) (.var "avail"))
                        (.index (.var "req") (.var "j"))) =
            some (.bool ((req[k']'hlt &&& avail) == req[k']'hlt)) := by
          change evalExpr ((f' + 2) + 1) [] envJ [] _ = _
          unfold evalExpr; dsimp only
          rw [hBitAnd, hReqJ f']
          simp only [evalBinOp, evalValEq, u32_and_eq_iff]
          rfl
        rw [hEqE]
        unfold featureMaskMatch
        cases ((req[k']'hlt &&& avail) == req[k']'hlt)
        · change evalExpr ((f' + 2) + 1) [] envJ [] (.u64Lit 0) = _; unfold evalExpr; simp [h0r]
        · change evalExpr ((f' + 2) + 1) [] envJ [] (.u64Lit 1) = _; unfold evalExpr; simp [h1r]
      change evalExpr ((f' + 4) + 1) [] envJ [] _ = _
      unfold evalExpr; dsimp only
      rw [hResJ, hCond]
      simp [evalBinOp, evalValEq]
    rw [hStepVal]
    rfl

/-- Exact canonical `ensure` proposition for `feature_mask_batch_u32`. -/
theorem mask_canon_ensure_holds (req : List UInt32) (avail : UInt32) (hle : req.length ≤ 64) :
    (toTransitionContract maskCanonBehavior).step []
      ("feature_mask_batch_u32", [.seq (req.map (fun r => CanonVal.u64 r.toNat)), .u64 avail.toNat])
      [] (.ok (.seq ((featureMaskBatchSpec req avail).map (fun b => CanonVal.u64 b.toNat)))) [] := by
  refine ⟨rfl, rfl, rfl,
          [("req", .seq (req.map (fun r => CanonVal.u64 r.toNat))), ("avail", .u64 avail.toNat)],
          rfl, rfl, ?_⟩
  unfold evalProp maskCanonPureSpec
  dsimp only [envBind]
  have hlenBound : (decide (req.length < 0) || decide (req.length > CANON_MAX_LIST_LEN)) = false := by
    unfold CANON_MAX_LIST_LEN; simp; omega
  have hfa := foldlM_mask_forall req avail hle 126 (by decide) req.length (Nat.le_refl _)
  let resSeq := (featureMaskBatchSpec req avail).map (fun b => CanonVal.u64 b.toNat)
  let reqSeq := req.map (fun r => CanonVal.u64 r.toNat)
  let env := [("result", CanonVal.seq resSeq), ("req", .seq reqSeq), ("avail", .u64 avail.toNat)]
  change evalExpr (127 + 1) [] env []
    (.binOp .and
      (.binOp .eq (.call "len" [.var "result"]) (.call "len" [.var "req"]))
      (.quant .forallQ "j" (.u64Lit 0) (.call "len" [.var "req"])
        (.binOp .eq (.index (.var "result") (.var "j"))
          (.ifE (.binOp .eq (.binOp .bitAnd (.index (.var "req") (.var "j")) (.var "avail"))
                            (.index (.var "req") (.var "j")))
                (.u64Lit 1)
                (.u64Lit 0))))) = some (.bool true)
  unfold evalExpr; dsimp only
  have hlenRes : evalExpr 126 [] env [] (.call "len" [.var "result"]) = some (.u64 req.length) := by
    unfold evalExpr; dsimp only
    simp only [List.mapM_cons, List.mapM_nil, pure, bind, Option.bind]
    unfold evalExpr; simp [env, resSeq, envLookup, evalBuiltinCall, featureMaskBatchSpec_length]
  have hlenReq : evalExpr 126 [] env [] (.call "len" [.var "req"]) = some (.u64 req.length) := by
    unfold evalExpr; dsimp only
    simp only [List.mapM_cons, List.mapM_nil, pure, bind, Option.bind]
    unfold evalExpr; simp [env, reqSeq, envLookup, evalBuiltinCall]
  have hlhs : evalExpr 127 [] env []
      (.binOp .eq (.call "len" [.var "result"]) (.call "len" [.var "req"])) = some (.bool true) := by
    unfold evalExpr; dsimp only; rw [hlenRes, hlenReq]; simp [evalBinOp, evalValEq]
  have hlo : evalExpr 126 [] env [] (.u64Lit 0) = some (.u64 0) := rfl
  have hrhs : evalExpr 127 [] env []
      (.quant .forallQ "j" (.u64Lit 0) (.call "len" [.var "req"])
        (.binOp .eq (.index (.var "result") (.var "j"))
          (.ifE (.binOp .eq (.binOp .bitAnd (.index (.var "req") (.var "j")) (.var "avail"))
                            (.index (.var "req") (.var "j")))
                (.u64Lit 1)
                (.u64Lit 0)))) = some (.bool true) := by
    unfold evalExpr; dsimp only
    rw [hlo, hlenReq]
    simp only [Nat.sub_zero, hlenBound, Bool.false_eq_true, ↓reduceIte]
    dsimp only [env]
    exact congrArg (Option.map CanonVal.bool) hfa
  rw [hlhs, hrhs]
  rfl

/-- Representative input size for `feature_mask_batch_u32` equals `req.length`. -/
theorem mask_canon_input_size (req : List UInt32) (avail : UInt32) :
    wasmPureInputSize maskCanonPureSpec.params
      [.seq (req.map (fun r => CanonVal.u64 r.toNat)), .u64 avail.toNat] = req.length := by
  simp [wasmPureInputSize, wasmPureInputSize.go, maskCanonPureSpec]

/-- Non-vacuity witness for `feature_mask_batch_u32` (concrete input `req = [1, 2, 0, 3], avail = 1 -> [1, 0, 1, 0]`). -/
theorem mask_canon_non_vacuous : NonVacuous maskCanonBehavior := by
  refine ⟨⟨[], rfl⟩,
          ⟨[], ("feature_mask_batch_u32", [.seq [.u64 1, .u64 2, .u64 0, .u64 3], .u64 1]),
           [], .seq [.u64 1, .u64 0, .u64 1, .u64 0], [],
            ⟨[], rfl, ReachableFrom.refl []⟩,
            ⟨rfl, [("req", .seq [.u64 1, .u64 2, .u64 0, .u64 3]), ("avail", .u64 1)], rfl, rfl⟩,
            ⟨rfl, [("req", .seq [.u64 1, .u64 2, .u64 0, .u64 3]), ("avail", .u64 1)], rfl, rfl⟩,
            ⟨rfl, rfl, rfl, [("req", .seq [.u64 1, .u64 2, .u64 0, .u64 3]), ("avail", .u64 1)], rfl, rfl, rfl⟩⟩,
          ?_⟩
  rintro ⟨s, i, _, hdom, hna⟩
  rcases hdom with ⟨hnm, pEnv, hp, _⟩
  exact False.elim (hna ⟨hnm, pEnv, hp, rfl⟩)

/-! ## 2. Scalar `wasm_int` Private-ABI `handle_frame` Module (`maskScalarFrameMod`) -/

/-- Exact scalar loop body (identical instruction sequence & local layout to `maskScalarLoopBody`).
    Locals: 0=`req_ptr`, 1=`out_ptr`, 2=`n`, 3=`avail`, 4=`j`, 5=`req`, 6=`m`, 7=`cnt`. -/
def maskScalarFrameLoopBody : List Instr :=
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

def maskScalarFrameFuncBody : FuncBody :=
  { locals := [{ count := 6, ty := .i32 }]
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
      , .local_set 1
      , .block .empty [.loop .empty maskScalarFrameLoopBody]
      , .local_get 2
      , .i32_const 4#32
      , .i32_add ] }

/-- Real binary-encodable `wasm_int` private-ABI module for `feature_mask_batch_u32`. -/
def maskScalarFrameMod : WasmModule :=
  { types   := [{ params := [.i32, .i32], results := [.i32] }]
    funcs   := [0]
    memory  := some { minPages := 36, maxPages := 36 }
    exports := [ { name := "memory", desc := .mem 0 }
               , { name := "handle_frame", desc := .func 0 } ]
    codes   := [maskScalarFrameFuncBody] }

def maskScalarFrameBytes : List UInt8 := encodeModule maskScalarFrameMod

/-! ## 3. Decode/Encode Round-Trip & Validation Proofs -/

theorem maskScalarFrameMod_encodable : maskScalarFrameMod.Encodable := by
  refine ⟨by decide, ?_, by decide, by decide, ?_, by decide, ?_, by decide, ?_,
          by decide +kernel, by decide, ?_, by decide +kernel⟩
  · intro ft hft; simp [maskScalarFrameMod] at hft; subst hft; decide
  · intro f hf; simp [maskScalarFrameMod] at hf; subst hf; decide
  · intro lim hlim; simp [maskScalarFrameMod] at hlim; subst hlim; decide
  · intro e he; simp [maskScalarFrameMod] at he
    rcases he with rfl | rfl <;> exact ⟨by decide +kernel, by decide, by decide +kernel⟩
  · intro fb hfb; simp [maskScalarFrameMod] at hfb; subst hfb
    refine ⟨by decide, ?_, ?_, by decide +kernel⟩
    · intro d hd; simp [maskScalarFrameFuncBody] at hd; subst hd; decide
    · simp [maskScalarFrameFuncBody, maskScalarFrameLoopBody, InstrsEncodable, Instr.Encodable]

theorem maskScalarFrameMod_decode_encode :
    decodeModule maskScalarFrameBytes = .ok maskScalarFrameMod :=
  decodeModule_encodeModule maskScalarFrameMod maskScalarFrameMod_encodable

private theorem valInstrs_step (m : WasmModule) (locs : Array ValType) (st st' : ValState)
    (i : Instr) (rest : List Instr) (h : validateInstr m locs st i = .ok st') :
    validateInstrs m locs st (i :: rest) = validateInstrs m locs st' rest := by
  simp only [validateInstrs, h, bind, Except.bind]

theorem maskScalarFrameMod_valid :
    validateModule maskScalarFrameMod = .ok { mod := maskScalarFrameMod } := by
  have hloop :
      validateInstrs maskScalarFrameMod #[.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
        { vals := [],
          ctrls := [{ kind := .loop, endTypes := [], height := 0, unreachable := false },
                    { kind := .block, endTypes := [], height := 0, unreachable := false },
                    { kind := .func, endTypes := [.i32], height := 0, unreachable := false }] }
        maskScalarFrameLoopBody =
      .ok { vals := [],
            ctrls := [{ kind := .loop, endTypes := [], height := 0, unreachable := true },
                      { kind := .block, endTypes := [], height := 0, unreachable := false },
                      { kind := .func, endTypes := [.i32], height := 0, unreachable := false }] } := by
    unfold maskScalarFrameLoopBody
    repeat (rw [valInstrs_step _ _ _ _ _ _ rfl])
    rfl
  have hblk :
      validateInstr maskScalarFrameMod #[.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
        { vals := [], ctrls := [{ kind := .func, endTypes := [.i32], height := 0, unreachable := false }] }
        (.block .empty [.loop .empty maskScalarFrameLoopBody]) =
      .ok { vals := [], ctrls := [{ kind := .func, endTypes := [.i32], height := 0, unreachable := false }] } := by
    simp only [validateInstr, validateInstrs, ValState.pushCtrl, BlockType.resultTypes,
               List.length_nil, bind, Except.bind, pure, Except.pure]
    rw [hloop]; rfl
  have hfn : validateFunc maskScalarFrameMod 0 maskScalarFrameFuncBody = .ok () := by
    unfold validateFunc
    have hty : maskScalarFrameMod.types[0]? = some { params := [.i32, .i32], results := [.i32] } := rfl
    rw [hty]; dsimp only
    have hloc : expandLocalTypes [.i32, .i32] maskScalarFrameFuncBody.locals =
        .ok #[.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32] := rfl
    rw [hloc]
    simp only [bind, Except.bind, maskScalarFrameFuncBody]
    repeat (first
      | rw [valInstrs_step _ _ _ _ _ _ hblk]
      | rw [valInstrs_step _ _ _ _ _ _ rfl])
    rfl
  unfold validateModule maskScalarFrameMod
  simp only [List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
             show ¬ (36 > 36) by decide, show ¬ (36 > MAX_WASM_PAGES) by decide,
             List.forIn_cons, List.forIn_nil, show ¬ (0 ≥ 1) by decide,
             validateFuncList, bind, Except.bind, pure, Except.pure]
  rfl

/-! ## 4. Packed Memory Helpers for `Seq<BitVec<32>>` Input & `Seq<U8>` Output -/

private theorem writeBytes_append (m : WasmMem) (base : Nat) (xs ys : List UInt8) :
    writeBytes m base (xs ++ ys) = writeBytes (writeBytes m base xs) (base + xs.length) ys := by
  induction xs generalizing m base with
  | nil => simp [writeBytes]
  | cons x rest ih =>
    simp only [List.cons_append, List.length_cons, writeBytes]
    rw [ih]
    have hidx : base + 1 + rest.length = base + (rest.length + 1) := by omega
    rw [hidx]

theorem flatMap_encodeU32LE_length (req : List UInt32) :
    (req.flatMap (fun r => encodeU32LE r.toBitVec)).length = 4 * req.length := by
  induction req with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.flatMap_cons, List.length_append, show (encodeU32LE x.toBitVec).length = 4 from rfl,
               List.length_cons, ih]
    omega

private theorem loadBytesNat_4_eq (mem : WasmMem) (ea : Nat) (hfit : ea + 4 ≤ mem.bytes.size) :
    mem.loadBytesNat ea 4 =
      .ok ((mem.bytes.getD ea 0).toNat +
           (mem.bytes.getD (ea + 1) 0).toNat * 256 +
           (mem.bytes.getD (ea + 2) 0).toNat * 65536 +
           (mem.bytes.getD (ea + 3) 0).toNat * 16777216) := by
  unfold WasmMem.loadBytesNat
  simp only [hfit, ↓reduceIte]
  unfold WasmMem.loadBytesNat.go
  unfold WasmMem.loadBytesNat.go
  unfold WasmMem.loadBytesNat.go
  unfold WasmMem.loadBytesNat.go
  unfold WasmMem.loadBytesNat.go
  simp only [Nat.add_zero]
  congr 1; omega

private theorem list_getD_eq {α : Type} (xs : List α) (i : Nat) (d : α) (hi : i < xs.length) :
    xs.getD i d = xs[i]'hi := by
  simp [List.getD, List.getElem?_eq_getElem hi]

theorem loadBytesNat_congr_pointwise (m1 m2 : WasmMem) (ea w : Nat)
    (h1 : ea + w ≤ m1.bytes.size) (hsz : m2.bytes.size = m1.bytes.size)
    (hpt : ∀ k, k < w → m1.bytes.getD (ea + k) 0 = m2.bytes.getD (ea + k) 0) :
    m1.loadBytesNat ea w = m2.loadBytesNat ea w := by
  unfold WasmMem.loadBytesNat
  have h2 : ea + w ≤ m2.bytes.size := by omega
  simp only [h1, h2, ↓reduceIte]
  congr 1
  have hgo : ∀ (rem acc : Nat), rem ≤ w →
      WasmMem.loadBytesNat.go m1 ea rem acc =
      WasmMem.loadBytesNat.go m2 ea rem acc := by
    intro rem
    induction rem with
    | zero => intro _ _; rfl
    | succ r' ih =>
      intro acc hle
      unfold WasmMem.loadBytesNat.go
      rw [hpt r' (by omega)]
      exact ih _ (by omega)
  exact hgo w 0 (Nat.le_refl w)

private theorem load_u32_from_writeBytes (mem : WasmMem) (base : Nat) (x : BitVec 32)
    (hFit : base + 4 ≤ mem.bytes.size) :
    (writeBytes mem base (encodeU32LE x)).loadBytesNat base 4 = .ok x.toNat := by
  have hsz : (writeBytes mem base (encodeU32LE x)).bytes.size = mem.bytes.size :=
    writeBytes_size _ _ _
  rw [loadBytesNat_4_eq _ _ (by omega)]
  have hlen : (encodeU32LE x).length = 4 := rfl
  have h0 := writeBytes_getD_inside mem base (encodeU32LE x) 0 (by omega) (by omega)
  have h1 := writeBytes_getD_inside mem base (encodeU32LE x) 1 (by omega) (by omega)
  have h2 := writeBytes_getD_inside mem base (encodeU32LE x) 2 (by omega) (by omega)
  have h3 := writeBytes_getD_inside mem base (encodeU32LE x) 3 (by omega) (by omega)
  simp only [Nat.add_zero] at h0
  rw [h0, h1, h2, h3]
  have hlt : x.toNat < 2 ^ 32 := x.isLt
  have hb0 : (encodeU32LE x).getD 0 0 = UInt8.ofNat (x.toNat % 256) := rfl
  have hb1 : (encodeU32LE x).getD 1 0 = UInt8.ofNat ((x.toNat / 256) % 256) := rfl
  have hb2 : (encodeU32LE x).getD 2 0 = UInt8.ofNat ((x.toNat / 65536) % 256) := rfl
  have hb3 : (encodeU32LE x).getD 3 0 = UInt8.ofNat ((x.toNat / 16777216) % 256) := rfl
  have hu8 : ∀ k : Nat, (UInt8.ofNat k).toNat = k % 256 := fun k => by
    simp [UInt8.ofNat, UInt8.toNat]
  rw [hb0, hb1, hb2, hb3, hu8, hu8, hu8, hu8]
  congr 1; omega

private theorem flatMap_encodeU32LE_getElem (req : List UInt32) (j : Nat) (hj : j < req.length) :
    let bs := req.flatMap (fun r => encodeU32LE r.toBitVec)
    bs[4 * j]'(by rw [flatMap_encodeU32LE_length]; omega) = UInt8.ofNat ((req[j]'hj).toNat % 256) ∧
    bs[4 * j + 1]'(by rw [flatMap_encodeU32LE_length]; omega) = UInt8.ofNat (((req[j]'hj).toNat / 256) % 256) ∧
    bs[4 * j + 2]'(by rw [flatMap_encodeU32LE_length]; omega) = UInt8.ofNat (((req[j]'hj).toNat / 65536) % 256) ∧
    bs[4 * j + 3]'(by rw [flatMap_encodeU32LE_length]; omega) = UInt8.ofNat (((req[j]'hj).toNat / 16777216) % 256) := by
  induction req generalizing j with
  | nil => simp at hj
  | cons x rest ih =>
    cases j with
    | zero =>
      simp only [List.flatMap_cons, encodeU32LE, List.cons_append, List.nil_append,
                 List.getElem_cons_zero, List.getElem_cons_succ]
      refine ⟨rfl, rfl, rfl, rfl⟩
    | succ j' =>
      have hj' : j' < rest.length := by simpa using hj
      have hsub := ih j' hj'
      have hstep : ∀ (b0 b1 b2 b3 : UInt8) (tl : List UInt8) (k : Nat) (hk : k < tl.length),
          (b0 :: b1 :: b2 :: b3 :: tl)[k + 4]'(by simp; omega) = tl[k]'hk := fun _ _ _ _ _ _ _ => rfl
      have hcons : (x :: rest).flatMap (fun r => encodeU32LE r.toBitVec) =
          UInt8.ofNat (x.toNat % 256) :: UInt8.ofNat ((x.toNat / 256) % 256) ::
          UInt8.ofNat ((x.toNat / 65536) % 256) :: UInt8.ofNat ((x.toNat / 16777216) % 256) ::
          rest.flatMap (fun r => encodeU32LE r.toBitVec) := rfl
      have e0 : 4 * (j' + 1) = 4 * j' + 4 := by omega
      have e1 : 4 * (j' + 1) + 1 = (4 * j' + 1) + 4 := by omega
      have e2 : 4 * (j' + 1) + 2 = (4 * j' + 2) + 4 := by omega
      have e3 : 4 * (j' + 1) + 3 = (4 * j' + 3) + 4 := by omega
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa only [hcons, e0, List.getElem_cons_succ] using hsub.1
      · simpa only [hcons, e1, List.getElem_cons_succ] using hsub.2.1
      · simpa only [hcons, e2, List.getElem_cons_succ] using hsub.2.2.1
      · simpa only [hcons, e3, List.getElem_cons_succ] using hsub.2.2.2

private theorem load_u32_from_writeBytes_flatMap (mem : WasmMem) (base : Nat) (req : List UInt32)
    (hFit : base + 4 * req.length ≤ mem.bytes.size) (j : Nat) (hj : j < req.length) :
    (writeBytes mem base (req.flatMap (fun r => encodeU32LE r.toBitVec))).loadBytesNat (base + 4 * j) 4 =
      .ok (req[j]'hj).toNat := by
  let bs := req.flatMap (fun r => encodeU32LE r.toBitVec)
  have hsz : (writeBytes mem base bs).bytes.size = mem.bytes.size :=
    writeBytes_size _ _ _
  change (writeBytes mem base bs).loadBytesNat (base + 4 * j) 4 = .ok (req[j]'hj).toNat
  rw [loadBytesNat_4_eq _ _ (by omega)]
  have hlen : bs.length = 4 * req.length := flatMap_encodeU32LE_length req
  have h0 := writeBytes_getD_inside mem base bs (4 * j) (by omega) (by omega)
  have h1 := writeBytes_getD_inside mem base bs (4 * j + 1) (by omega) (by omega)
  have h2 := writeBytes_getD_inside mem base bs (4 * j + 2) (by omega) (by omega)
  have h3 := writeBytes_getD_inside mem base bs (4 * j + 3) (by omega) (by omega)
  have hi1 : base + 4 * j + 1 = base + (4 * j + 1) := by omega
  have hi2 : base + 4 * j + 2 = base + (4 * j + 2) := by omega
  have hi3 : base + 4 * j + 3 = base + (4 * j + 3) := by omega
  rw [hi1, hi2, hi3, h0, h1, h2, h3]
  have ⟨g0, g1, g2, g3⟩ := flatMap_encodeU32LE_getElem req j hj
  rw [list_getD_eq _ _ _ (by omega), list_getD_eq _ _ _ (by omega),
      list_getD_eq _ _ _ (by omega), list_getD_eq _ _ _ (by omega), g0, g1, g2, g3]
  have hlt : (req[j]'hj).toNat < 2 ^ 32 := (req[j]'hj).toBitVec.isLt
  have hu8 : ∀ k : Nat, (UInt8.ofNat k).toNat = k % 256 := fun k => by
    simp [UInt8.ofNat, UInt8.toNat]
  rw [hu8, hu8, hu8, hu8]
  congr 1; omega

/-- Helper: storing a 32-bit little-endian integer at `ea` writes `encodeU32LE x` and leaves
    all bytes outside `[ea, ea + 4)` untouched. -/
theorem storeBytesNat_4_u32_readBytes (mem : WasmMem) (ea : Nat) (x : BitVec 32)
    (hFit : ea + 4 ≤ mem.bytes.size) :
    ∃ mem',
      mem.storeBytesNat ea 4 x.toNat = .ok mem' ∧
      mem'.bytes.size = mem.bytes.size ∧
      mem'.pages = mem.pages ∧
      readBytes mem' ea 4 = encodeU32LE x ∧
      (∀ idx, (idx < ea ∨ ea + 4 ≤ idx) → mem'.bytes.getD idx 0 = mem.bytes.getD idx 0) := by
  let mem' : WasmMem := { mem with bytes := WasmMem.storeBytesNat.go ea 4 0 x.toNat mem.bytes }
  have hOk : mem.storeBytesNat ea 4 x.toNat = .ok mem' := by
    unfold WasmMem.storeBytesNat; simp [hFit, mem']
  refine ⟨mem', hOk, (storeBytesNat_size hOk).1, rfl, ?_, fun _ hidx => storeBytesNat_getD_outside hOk hidx⟩
  let a0 := mem.bytes
  let a1 := a0.set! (ea + 0) (UInt8.ofNat (x.toNat % 256))
  let a2 := a1.set! (ea + 1) (UInt8.ofNat (x.toNat / 256 % 256))
  let a3 := a2.set! (ea + 2) (UInt8.ofNat (x.toNat / 65536 % 256))
  let a4 := a3.set! (ea + 3) (UInt8.ofNat (x.toNat / 16777216 % 256))
  have hgo : WasmMem.storeBytesNat.go ea 4 0 x.toNat mem.bytes = a4 := by
    have s0 : WasmMem.storeBytesNat.go ea 4 0 x.toNat a0 = WasmMem.storeBytesNat.go ea 4 1 (x.toNat / 256) a1 := by
      conv => lhs; unfold WasmMem.storeBytesNat.go
      simp only [show (0 : Nat) < 4 by decide, ↓reduceIte]; rfl
    have s1 : WasmMem.storeBytesNat.go ea 4 1 (x.toNat / 256) a1 = WasmMem.storeBytesNat.go ea 4 2 (x.toNat / 65536) a2 := by
      conv => lhs; unfold WasmMem.storeBytesNat.go
      simp only [show (1 : Nat) < 4 by decide, ↓reduceIte, Nat.div_div_eq_div_mul]; rfl
    have s2 : WasmMem.storeBytesNat.go ea 4 2 (x.toNat / 65536) a2 = WasmMem.storeBytesNat.go ea 4 3 (x.toNat / 16777216) a3 := by
      conv => lhs; unfold WasmMem.storeBytesNat.go
      simp only [show (2 : Nat) < 4 by decide, ↓reduceIte, Nat.div_div_eq_div_mul]; rfl
    have s3 : WasmMem.storeBytesNat.go ea 4 3 (x.toNat / 16777216) a3 = WasmMem.storeBytesNat.go ea 4 4 (x.toNat / 16777216 / 256) a4 := by
      conv => lhs; unfold WasmMem.storeBytesNat.go
      simp only [show (3 : Nat) < 4 by decide, ↓reduceIte]; rfl
    have s4 : WasmMem.storeBytesNat.go ea 4 4 (x.toNat / 16777216 / 256) a4 = a4 := by
      conv => lhs; unfold WasmMem.storeBytesNat.go; simp
    rw [s0, s1, s2, s3, s4]
  have getD_set!_self : ∀ (a : Array UInt8) (i : Nat) (v : UInt8), i < a.size → (a.set! i v).getD i 0 = v := by
    intro a i v hi; simp [Array.getD, Array.set!, hi]
  have getD_set!_ne : ∀ (a : Array UInt8) (i j : Nat) (v : UInt8), i ≠ j → (a.set! i v).getD j 0 = a.getD j 0 := by
    intro a i j v hne
    by_cases hi : i < a.size
    · by_cases hj : j < a.size
      · simp [Array.getD, Array.set!, Array.setIfInBounds, hi, hj, Array.getElem_set_ne hi hj hne]
      · simp [Array.getD, Array.set!, hj]
    · simp [Array.getD, Array.set!, Array.setIfInBounds, hi]
  have hs0 : a0.size = mem.bytes.size := rfl
  have hs1 : a1.size = mem.bytes.size := by simp [a1, a0]
  have hs2 : a2.size = mem.bytes.size := by simp [a2, hs1]
  have hs3 : a3.size = mem.bytes.size := by simp [a3, hs2]
  simp only [mem', hgo, readBytes, encodeU32LE]
  have g0 : a4.getD ea 0 = UInt8.ofNat (x.toNat % 256) := by
    dsimp only [a4, a3, a2, a1]
    rw [getD_set!_ne _ _ _ _ (by omega), getD_set!_ne _ _ _ _ (by omega), getD_set!_ne _ _ _ _ (by omega)]
    simpa [Nat.add_zero] using getD_set!_self a0 ea _ (by omega)
  have g1 : a4.getD (ea + 1) 0 = UInt8.ofNat (x.toNat / 256 % 256) := by
    dsimp only [a4, a3, a2]
    rw [getD_set!_ne _ _ _ _ (by omega), getD_set!_ne _ _ _ _ (by omega)]
    exact getD_set!_self a1 (ea + 1) _ (by omega)
  have g2 : a4.getD (ea + 2) 0 = UInt8.ofNat (x.toNat / 65536 % 256) := by
    dsimp only [a4, a3]
    rw [getD_set!_ne _ _ _ _ (by omega)]
    exact getD_set!_self a2 (ea + 2) _ (by omega)
  have g3 : a4.getD (ea + 3) 0 = UInt8.ofNat (x.toNat / 16777216 % 256) :=
    getD_set!_self a3 (ea + 3) _ (by omega)
  have hi2 : ea + 1 + 1 = ea + 2 := by omega
  have hi3 : ea + 1 + 1 + 1 = ea + 3 := by omega
  rw [hi2, hi3, g0, g1, g2, g3]

/-- For packed `feature_mask_batch_u32` input written via `preparePrivateMem`, reading `n` at `0x2000`,
    `req[j]` at `0x2004 + 4*j`, and `avail` at `0x2004 + 4*n` yields exact values! -/
theorem prepared_mask_loads (initMem : WasmMem) (req : List UInt32) (avail : UInt32)
    (entropyBytes : List UInt8) (hle : req.length ≤ 64)
    (hSz : initMem.bytes.size = standardPrivateLayout.memBytes) :
    let inputBytes :=
      encodeU32LE (BitVec.ofNat 32 req.length) ++
      req.flatMap (fun r => encodeU32LE r.toBitVec) ++
      encodeU32LE avail.toBitVec
    let m0 := preparePrivateMem standardPrivateLayout initMem [] inputBytes entropyBytes
    m0.loadBytesNat 0x002000 4 = .ok req.length ∧
    m0.loadBytesNat (0x002004 + 4 * req.length) 4 = .ok avail.toNat ∧
    (∀ (j : Nat) (hj : j < req.length),
      m0.loadBytesNat (0x002004 + 4 * j) 4 = .ok (req[j]'hj).toNat) := by
  intro inputBytes m0
  have hmemEq : standardPrivateLayout.memBytes = 2359296 := rfl
  have hRLen := flatMap_encodeU32LE_length req
  let m1 := writeBytes initMem 0x002000 (encodeU32LE (BitVec.ofNat 32 req.length))
  let m2 := writeBytes m1 0x002004 (req.flatMap (fun r => encodeU32LE r.toBitVec))
  let m3 := writeBytes m2 (0x002004 + 4 * req.length) (encodeU32LE avail.toBitVec)
  have hm0Eq : m0 = writeBytes m3 0x20A000 entropyBytes := by
    dsimp only [m0, inputBytes, m1, m2, m3]
    unfold preparePrivateMem
    simp only [writeBytes, standardPrivateLayout]
    rw [writeBytes_append, writeBytes_append]
    simp only [List.length_append, hRLen, show (encodeU32LE (BitVec.ofNat 32 req.length)).length = 4 from rfl]
    have hidx : 0x002000 + (4 + 4 * req.length) = 0x002004 + 4 * req.length := by omega
    rw [hidx]
  have hs1 : m1.bytes.size = 2359296 := by rw [writeBytes_size]; omega
  have hs2 : m2.bytes.size = 2359296 := by rw [writeBytes_size]; exact hs1
  have hs3 : m3.bytes.size = 2359296 := by rw [writeBytes_size]; exact hs2
  have hs0' : (writeBytes m3 0x20A000 entropyBytes).bytes.size = 2359296 := by rw [writeBytes_size]; exact hs3
  refine ⟨?_, ?_, ?_⟩
  · rw [hm0Eq]
    rw [loadBytesNat_congr_pointwise (writeBytes m3 0x20A000 entropyBytes) m1 0x002000 4 (by omega) (by omega)]
    · have h := load_u32_from_writeBytes initMem 0x002000 (BitVec.ofNat 32 req.length) (by omega)
      have hnat : (BitVec.ofNat 32 req.length).toNat = req.length := by
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show req.length < 2 ^ 32 by omega)]
      simpa [m1, hnat] using h
    · intro k hk
      rw [writeBytes_getD_outside m3 0x20A000 entropyBytes _ (Or.inl (by omega))]
      rw [writeBytes_getD_outside m2 (0x002004 + 4 * req.length) _ _ (Or.inl (by omega))]
      rw [writeBytes_getD_outside m1 0x002004 _ _ (Or.inl (by omega))]
  · rw [hm0Eq]
    rw [loadBytesNat_congr_pointwise (writeBytes m3 0x20A000 entropyBytes) m3 (0x002004 + 4 * req.length) 4 (by omega) (by omega)]
    · exact load_u32_from_writeBytes m2 (0x002004 + 4 * req.length) avail.toBitVec (by omega)
    · intro k hk
      rw [writeBytes_getD_outside m3 0x20A000 entropyBytes _ (Or.inl (by omega))]
  · intro j hj
    rw [hm0Eq]
    rw [loadBytesNat_congr_pointwise (writeBytes m3 0x20A000 entropyBytes) m2 (0x002004 + 4 * j) 4 (by omega) (by omega)]
    · exact load_u32_from_writeBytes_flatMap m1 0x002004 req (by omega) j hj
    · intro k hk
      rw [writeBytes_getD_outside m3 0x20A000 entropyBytes _ (Or.inl (by omega))]
      rw [writeBytes_getD_outside m2 (0x002004 + 4 * req.length) _ _ (Or.inl (by omega))]

theorem readBytes_eq_of_getD_list (mem : WasmMem) (base : Nat) (xs : List UInt8)
    (h : ∀ j (hj : j < xs.length), mem.bytes.getD (base + j) 0 = xs[j]'hj) :
    readBytes mem base xs.length = xs := by
  induction xs generalizing base with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.length_cons, readBytes]
    have h0 : mem.bytes.getD base 0 = x := by
      have h0' := h 0 (by simp)
      simpa using h0'
    rw [h0]
    congr 1
    apply ih (base + 1)
    intro j hj
    have hj' : j + 1 < (x :: rest).length := by simp; omega
    have h1 := h (j + 1) hj'
    simpa [Nat.add_assoc, Nat.add_comm 1 j] using h1

theorem readBytes_append_split (mem : WasmMem) (base n1 n2 : Nat) :
    readBytes mem base (n1 + n2) = readBytes mem base n1 ++ readBytes mem (base + n1) n2 := by
  induction n1 generalizing base with
  | zero => simp [readBytes]
  | succ k ih =>
    have hidx : k + 1 + n2 = (k + n2) + 1 := by omega
    rw [hidx, readBytes, readBytes, List.cons_append]
    congr 1
    rw [ih (base + 1), show base + 1 + k = base + (k + 1) by omega]

/-! ## 5. Exact Execution Theorem for `maskScalarFrameMod` -/

private def maskScalarFrameStepCost : WasmCostVec :=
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
private theorem arr8_set0 (v0 v1 v2 v3 v4 v5 v6 v7 v' : Val) : (#[v0, v1, v2, v3, v4, v5, v6, v7] : Array Val).set! 0 v' = #[v', v1, v2, v3, v4, v5, v6, v7] := rfl
private theorem arr8_set1 (v0 v1 v2 v3 v4 v5 v6 v7 v' : Val) : (#[v0, v1, v2, v3, v4, v5, v6, v7] : Array Val).set! 1 v' = #[v0, v', v2, v3, v4, v5, v6, v7] := rfl
private theorem arr8_set2 (v0 v1 v2 v3 v4 v5 v6 v7 v' : Val) : (#[v0, v1, v2, v3, v4, v5, v6, v7] : Array Val).set! 2 v' = #[v0, v1, v', v3, v4, v5, v6, v7] := rfl
private theorem arr8_set3 (v0 v1 v2 v3 v4 v5 v6 v7 v' : Val) : (#[v0, v1, v2, v3, v4, v5, v6, v7] : Array Val).set! 3 v' = #[v0, v1, v2, v', v4, v5, v6, v7] := rfl
private theorem arr8_set4 (v0 v1 v2 v3 v4 v5 v6 v7 v' : Val) : (#[v0, v1, v2, v3, v4, v5, v6, v7] : Array Val).set! 4 v' = #[v0, v1, v2, v3, v', v5, v6, v7] := rfl
private theorem arr8_set5 (v0 v1 v2 v3 v4 v5 v6 v7 v' : Val) : (#[v0, v1, v2, v3, v4, v5, v6, v7] : Array Val).set! 5 v' = #[v0, v1, v2, v3, v4, v', v6, v7] := rfl
private theorem arr8_set6 (v0 v1 v2 v3 v4 v5 v6 v7 v' : Val) : (#[v0, v1, v2, v3, v4, v5, v6, v7] : Array Val).set! 6 v' = #[v0, v1, v2, v3, v4, v5, v', v7] := rfl
private theorem arr8_set7 (v0 v1 v2 v3 v4 v5 v6 v7 v' : Val) : (#[v0, v1, v2, v3, v4, v5, v6, v7] : Array Val).set! 7 v' = #[v0, v1, v2, v3, v4, v5, v6, v'] := rfl

private theorem bv32_one_bne_zero : ((1#32 : BitVec 32) != 0#32) = true := rfl
private theorem bv32_zero_bne_zero : ((0#32 : BitVec 32) != 0#32) = false := rfl

private theorem runWasmObsAux_succ (m : WasmModule) (fuel : Nat) (st : ExecState) (revObs : List WasmObsEvent) :
    runWasmObsAux m (fuel + 1) st revObs =
      match stepWasmObs m st with
      | .cont st' evs => runWasmObsAux m fuel st' (evs.reverse ++ revObs)
      | .halt vals mem cost evs => .ok vals mem cost (evs.reverse ++ revObs).reverse
      | .trap kind mem cost evs => .trap kind mem cost (evs.reverse ++ revObs).reverse := rfl

private theorem bv32_shl2_small (k : Nat) (hk : 4 * k < 2 ^ 32) :
    BitVec.shiftLeft (BitVec.ofNat 32 k) ((2#32 : BitVec 32).toNat % 32) = BitVec.ofNat 32 (4 * k) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k < 2 ^ 32 by omega),
        Nat.mod_eq_of_lt hk, Nat.shiftLeft_eq]
  omega

private theorem bv32_add_ofNat_small (x y : Nat) (h : x + y < 2 ^ 32) :
    BitVec.ofNat 32 x + BitVec.ofNat 32 y = BitVec.ofNat 32 (x + y) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show x < 2 ^ 32 by omega),
        Nat.mod_eq_of_lt (show y < 2 ^ 32 by omega), Nat.mod_eq_of_lt h]

private theorem u32_ofNat_toNat (u : UInt32) : BitVec.ofNat 32 u.toNat = u.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  simp

private theorem mask_match_bv_to_nat (r avail : UInt32) :
    (if (r.toBitVec &&& avail.toBitVec) == r.toBitVec then (1#32 : BitVec 32) else 0#32) =
      BitVec.ofNat 32 (featureMaskMatch r avail).toNat := by
  have hEq : ((r.toBitVec &&& avail.toBitVec) == r.toBitVec) = ((r &&& avail) == r) := by
    cases r with | ofBitVec rb => cases avail with | ofBitVec ab => rfl
  rw [hEq]; unfold featureMaskMatch
  cases ((r &&& avail) == r) <;> rfl

private theorem storeBytesNat_one (mem : WasmMem) (ea v : Nat) (h : ea + 1 ≤ mem.bytes.size) :
    mem.storeBytesNat ea 1 v = .ok { mem with bytes := mem.bytes.set! ea (UInt8.ofNat (v % 256)) } := by
  unfold WasmMem.storeBytesNat
  simp only [h, ↓reduceIte]
  congr 1; congr 1
  conv => lhs; unfold WasmMem.storeBytesNat.go
  simp only [show (0 : Nat) < 1 by decide, ↓reduceIte, Nat.add_zero]
  conv => lhs; unfold WasmMem.storeBytesNat.go
  simp

private def MemPrefixAt (mem0 mem : WasmMem) (req : List UInt32) (avail : UInt32) (k : Nat) : Prop :=
  mem.bytes.size = mem0.bytes.size ∧
  (∀ j, j < k → (hj : j < req.length) →
    mem.bytes.getD (0x104004 + j) 0 = featureMaskMatch (req[j]'hj) avail) ∧
  (∀ p : Nat, (p < 0x104004 ∨ 0x104004 + k ≤ p) → mem.bytes.getD p 0 = mem0.bytes.getD p 0)

private theorem maskScalarFrame_iter_step
    (mem : WasmMem) (req : List UInt32) (avail : UInt32) (hle : req.length ≤ 64)
    (hSz : mem.bytes.size = standardPrivateLayout.memBytes)
    (hLoadReq : ∀ (j : Nat) (hj : j < req.length), mem.loadBytesNat (0x002004 + 4 * j) 4 = .ok (req[j]'hj).toNat)
    (j : Nat) (hj : j < req.length) (cnt : Nat) (hcnt : cnt ≤ j)
    (rPrev mPrev : BitVec 32) (cost : WasmCostVec) (restLabels : List LabelFrame) (fuel : Nat)
    (revObs : List WasmObsEvent) :
    let b := featureMaskMatch (req[j]'hj) avail
    let mem' : WasmMem := { mem with bytes := mem.bytes.set! (0x104004 + j) b }
    let locs0 : Array Val :=
      #[.i32 0x002004#32, .i32 0x104004#32, .i32 (BitVec.ofNat 32 req.length), .i32 avail.toBitVec,
        .i32 (BitVec.ofNat 32 j), .i32 rPrev, .i32 mPrev, .i32 (BitVec.ofNat 32 cnt)]
    let lf0 : LabelFrame := { kind := .loop maskScalarFrameLoopBody, arity := 0, resultArity := 0,
                              vals := [], rest := maskScalarFrameLoopBody }
    let st0 : ExecState := { mem := mem, cost := cost,
                             frames := [{ locals := locs0, resultArity := 1, labels := lf0 :: restLabels }] }
    let locs1 : Array Val :=
      #[.i32 0x002004#32, .i32 0x104004#32, .i32 (BitVec.ofNat 32 req.length), .i32 avail.toBitVec,
        .i32 (BitVec.ofNat 32 (j + 1)), .i32 (req[j]'hj).toBitVec,
        .i32 (BitVec.ofNat 32 b.toNat), .i32 (BitVec.ofNat 32 (cnt + b.toNat))]
    let st1 : ExecState := { mem := mem', cost := cost.add maskScalarFrameStepCost,
                             frames := [{ locals := locs1, resultArity := 1, labels := lf0 :: restLabels }] }
    let evs : List WasmObsEvent :=
      [ .branch false, .memLoad (0x002004 + 4 * j) 4, .memStore (0x104004 + j) 1, .br 0 ]
    runWasmObsAux maskScalarFrameMod (fuel + 30) st0 revObs =
      runWasmObsAux maskScalarFrameMod fuel st1 (evs.reverse ++ revObs) := by
  intro b mem' locs0 lf0 st0 locs1 st1 evs
  have hmemEq : standardPrivateLayout.memBytes = 2359296 := rfl
  have hnotge : ¬ ((BitVec.ofNat 32 j).toNat ≥ (BitVec.ofNat 32 req.length).toNat) := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show j < 2 ^ 32 by omega),
          Nat.mod_eq_of_lt (show req.length < 2 ^ 32 by omega)]; omega
  have hshl := bv32_shl2_small j (by omega)
  have hreqEa : ((0x002004#32 : BitVec 32) + BitVec.ofNat 32 (4 * j)).toNat + 0 = 0x002004 + 4 * j := by
    change (BitVec.ofNat 32 0x002004 + BitVec.ofNat 32 (4 * j)).toNat + 0 = 0x002004 + 4 * j
    rw [bv32_add_ofNat_small 0x002004 (4 * j) (by omega), Nat.add_zero]
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 0x002004 + 4 * j < 2 ^ 32 by omega)]
  have houtEa : ((0x104004#32 : BitVec 32) + BitVec.ofNat 32 j).toNat + 0 = 0x104004 + j := by
    change (BitVec.ofNat 32 0x104004 + BitVec.ofNat 32 j).toNat + 0 = 0x104004 + j
    rw [bv32_add_ofNat_small 0x104004 j (by omega), Nat.add_zero]
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 0x104004 + j < 2 ^ 32 by omega)]
  have hbLe : (featureMaskMatch (req[j]'hj) avail).toNat ≤ 1 := featureMaskMatch_toNat_le_one (req[j]'hj) avail
  have hmEq := mask_match_bv_to_nat (req[j]'hj) avail
  have hstore : mem.storeBytesNat (0x104004 + j) 1 (BitVec.ofNat 32 (featureMaskMatch (req[j]'hj) avail).toNat).toNat = .ok mem' := by
    rw [storeBytesNat_one mem (0x104004 + j) _ (by omega)]
    have hbmod : (BitVec.ofNat 32 (featureMaskMatch (req[j]'hj) avail).toNat).toNat % 256 = (featureMaskMatch (req[j]'hj) avail).toNat := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show (featureMaskMatch (req[j]'hj) avail).toNat < 2 ^ 32 by omega), Nat.mod_eq_of_lt (by omega)]
    simp only [mem', b, hbmod, UInt8.ofNat_toNat]
  have hcntAdd : BitVec.ofNat 32 cnt + BitVec.ofNat 32 (featureMaskMatch (req[j]'hj) avail).toNat =
      BitVec.ofNat 32 (cnt + (featureMaskMatch (req[j]'hj) avail).toNat) :=
    bv32_add_ofNat_small cnt _ (by omega)
  have hjInc : BitVec.ofNat 32 j + 1#32 = BitVec.ofNat 32 (j + 1) := by
    simpa using bv32_add_ofNat_small j 1 (by omega)
  simp only [maskScalarFrameLoopBody, st0, lf0, locs0, st1, locs1, evs]
  rw [show fuel + 30 = (fuel + 29) + 1 by omega, runWasmObsAux_succ]; simp only [stepWasmObs, arr8_get4, updateTopLabel]
  rw [show fuel + 29 = (fuel + 28) + 1 by omega, runWasmObsAux_succ]; simp only [stepWasmObs, arr8_get2, updateTopLabel]
  rw [show fuel + 28 = (fuel + 27) + 1 by omega, runWasmObsAux_succ]; simp only [stepWasmObs, updateTopLabel, boolToI32, decide_eq_false hnotge, Bool.false_eq_true, ↓reduceIte]
  rw [show fuel + 27 = (fuel + 26) + 1 by omega, runWasmObsAux_succ]; simp only [stepWasmObs, bv32_zero_bne_zero, Bool.false_eq_true, ↓reduceIte, updateTopLabel]
  rw [show fuel + 26 = (fuel + 25) + 1 by omega, runWasmObsAux_succ]; simp only [stepWasmObs, arr8_get0, updateTopLabel]
  rw [show fuel + 25 = (fuel + 24) + 1 by omega, runWasmObsAux_succ]; simp only [stepWasmObs, arr8_get4, updateTopLabel]
  rw [show fuel + 24 = (fuel + 23) + 1 by omega, runWasmObsAux_succ]; simp only [stepWasmObs, updateTopLabel]
  rw [show fuel + 23 = (fuel + 22) + 1 by omega, runWasmObsAux_succ]; simp only [stepWasmObs, updateTopLabel, hshl]
  rw [show fuel + 22 = (fuel + 21) + 1 by omega, runWasmObsAux_succ]; simp only [stepWasmObs, updateTopLabel]
  rw [show fuel + 21 = (fuel + 20) + 1 by omega, runWasmObsAux_succ]; simp only [stepWasmObs, execLoad, updateTopLabel, hreqEa, hLoadReq j hj, u32_ofNat_toNat]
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
      { alu := 1 }).add { branch := 1 } = cost.add maskScalarFrameStepCost := by
    cases cost; simp [WasmCostVec.add, maskScalarFrameStepCost]
  simp only [hcost, List.nil_append, List.reverse_cons, List.reverse_nil,
             List.cons_append, List.take_zero, List.drop_succ_cons, List.drop_zero,
             ↓reduceIte, Nat.not_lt_zero]
  rfl

private theorem maskScalarFrame_loop_ind
    (mem0 : WasmMem) (req : List UInt32) (avail : UInt32) (hle : req.length ≤ 64)
    (hSz0 : mem0.bytes.size = standardPrivateLayout.memBytes)
    (blockFrame funcFrame : LabelFrame)
    (hblk : blockFrame.kind = .block ∧ blockFrame.arity = 0)
    (hfunc : funcFrame =
      { kind := .func, arity := 1, resultArity := 1, vals := [],
        rest := [.local_get 2, .i32_const 4#32, .i32_add] }) :
    ∀ (rem j : Nat), j + rem = req.length → ∀ (mem : WasmMem),
      MemPrefixAt mem0 mem req avail j →
      (∀ (k : Nat) (hk : k < req.length), mem.loadBytesNat (0x002004 + 4 * k) 4 = .ok (req[k]'hk).toNat) →
      ∀ (rPrev mPrev : BitVec 32) (cost : WasmCostVec) (revObs : List WasmObsEvent) (fuel : Nat),
      30 * rem + 8 ≤ fuel →
      let cnt := featureMaskMatchCount (req.take j) avail
      let locs : Array Val :=
        #[.i32 0x002004#32, .i32 0x104004#32, .i32 (BitVec.ofNat 32 req.length), .i32 avail.toBitVec,
          .i32 (BitVec.ofNat 32 j), .i32 rPrev, .i32 mPrev, .i32 (BitVec.ofNat 32 cnt)]
      let lf : LabelFrame := { kind := .loop maskScalarFrameLoopBody, arity := 0, resultArity := 0,
                               vals := [], rest := maskScalarFrameLoopBody }
      let st : ExecState := { mem := mem, cost := cost,
                              frames := [{ locals := locs, resultArity := 1, labels := [lf, blockFrame, funcFrame] }] }
      ∃ finalMem finalObs,
        runWasmObsAux maskScalarFrameMod fuel st revObs =
          .ok [.i32 (BitVec.ofNat 32 (req.length + 4))] finalMem
            { alu := cost.alu + 26 * rem + 6
              mem := cost.mem + 2 * rem
              branch := cost.branch + 2 * rem + 1
              mulDiv := cost.mulDiv
              call := cost.call } finalObs ∧
        MemPrefixAt mem0 finalMem req avail req.length := by
  intro rem
  induction rem with
  | zero =>
    intro j hsum mem hpref hLoadReq rPrev mPrev cost revObs fuel hfuel
    have hjEq : j = req.length := by omega
    subst hjEq
    have hge : (BitVec.ofNat 32 req.length).toNat ≥ (BitVec.ofNat 32 req.length).toNat := Nat.le_refl _
    have hadd4 : BitVec.ofNat 32 req.length + 4#32 = BitVec.ofNat 32 (req.length + 4) := by
      simpa using bv32_add_ofNat_small req.length 4 (by omega)
    obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 8 := ⟨fuel - 8, by omega⟩
    dsimp only
    rw [hfunc]
    rw [show f' + 8 = (f' + 7) + 1 by omega, runWasmObsAux_succ]; simp only [stepWasmObs, maskScalarFrameLoopBody, arr8_get4, updateTopLabel]
    rw [show f' + 7 = (f' + 6) + 1 by omega, runWasmObsAux_succ]; simp only [stepWasmObs, arr8_get2, updateTopLabel]
    rw [show f' + 6 = (f' + 5) + 1 by omega, runWasmObsAux_succ]; simp only [stepWasmObs, updateTopLabel, boolToI32, decide_eq_true hge, ↓reduceIte]
    rw [show f' + 5 = (f' + 4) + 1 by omega, runWasmObsAux_succ]
    simp only [stepWasmObs, bv32_one_bne_zero, ↓reduceIte, execBranch, List.getElem?_cons_succ, List.getElem?_cons_zero,
               hblk.1, hblk.2, Nat.not_lt_zero, List.take_zero, List.drop_succ_cons,
               List.drop_zero, List.nil_append]
    rw [show f' + 4 = (f' + 3) + 1 by omega, runWasmObsAux_succ]; simp only [stepWasmObs, arr8_get2, updateTopLabel]
    rw [show f' + 3 = (f' + 2) + 1 by omega, runWasmObsAux_succ]; simp only [stepWasmObs, updateTopLabel]
    rw [show f' + 2 = (f' + 1) + 1 by omega, runWasmObsAux_succ]; simp only [stepWasmObs, updateTopLabel, hadd4]
    rw [runWasmObsAux_succ]
    simp only [stepWasmObs, finishCallFrame, List.length_cons, List.length_nil,
               Nat.not_lt_of_ge (Nat.le_refl 1), ↓reduceIte, List.take_succ_cons, List.take_zero,
               List.reverse_cons, List.reverse_nil, List.nil_append]
    have hcostEq :
        (((((((cost.add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { branch := 1 }).add
          { alu := 1 }).add { alu := 1 }).add { alu := 1 }) =
        { alu := cost.alu + 26 * 0 + 6, mem := cost.mem + 2 * 0,
          branch := cost.branch + 2 * 0 + 1, mulDiv := cost.mulDiv, call := cost.call } := by
      cases cost; simp [WasmCostVec.add]
    rw [hcostEq]
    exact ⟨mem, _, rfl, hpref⟩
  | succ rem' ih =>
    intro j hsum mem hpref hLoadReq rPrev mPrev cost revObs fuel hfuel
    have hj : j < req.length := by omega
    have hmemEq : standardPrivateLayout.memBytes = 2359296 := rfl
    have hSz : mem.bytes.size = standardPrivateLayout.memBytes := by rw [hpref.1, hSz0]
    have hcntLe : featureMaskMatchCount (req.take j) avail ≤ j := by
      have h := featureMaskMatchCount_le_length (req.take j) avail
      simp [List.length_take] at h; omega
    obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 30 := ⟨fuel - 30, by omega⟩
    dsimp only
    rw [maskScalarFrame_iter_step mem req avail hle hSz hLoadReq j hj _ hcntLe rPrev mPrev cost [blockFrame, funcFrame] f' revObs]
    rw [← featureMaskMatchCount_take_succ req avail j hj]
    let mem' : WasmMem := { mem with bytes := mem.bytes.set! (0x104004 + j) (featureMaskMatch (req[j]'hj) avail) }
    have hltSz : 0x104004 + j < mem.bytes.size := by omega
    have hpref' : MemPrefixAt mem0 mem' req avail (j + 1) := by
      refine ⟨by simp [mem', hpref.1], ?_, ?_⟩
      · intro k hk hkr
        by_cases hkeq : k = j
        · subst hkeq; simp [mem', Array.getD, Array.set!, hltSz]
        · have hne : 0x104004 + j ≠ 0x104004 + k := by omega
          have hget : mem'.bytes.getD (0x104004 + k) 0 = mem.bytes.getD (0x104004 + k) 0 := by
            by_cases hkB : 0x104004 + k < mem.bytes.size
            · simp [mem', Array.getD, Array.set!, Array.setIfInBounds, hltSz, hkB, Array.getElem_set_ne hltSz hkB hne]
            · simp [mem', Array.getD, Array.set!, hkB]
          rw [hget]; exact hpref.2.1 k (by omega) hkr
      · intro p hp
        have hne : 0x104004 + j ≠ p := by omega
        have hget : mem'.bytes.getD p 0 = mem.bytes.getD p 0 := by
          by_cases hpB : p < mem.bytes.size
          · simp [mem', Array.getD, Array.set!, Array.setIfInBounds, hltSz, hpB, Array.getElem_set_ne hltSz hpB hne]
          · simp [mem', Array.getD, Array.set!, hpB]
        rw [hget]; exact hpref.2.2 p (by omega)
    have hLoadReq' : ∀ (k : Nat) (hk : k < req.length), mem'.loadBytesNat (0x002004 + 4 * k) 4 = .ok (req[k]'hk).toNat := by
      intro k hk
      rw [loadBytesNat_congr_pointwise mem' mem (0x002004 + 4 * k) 4 (by simp [mem']; omega)
            (by simp [mem'])]
      · exact hLoadReq k hk
      · intro o ho
        have hne : 0x104004 + j ≠ 0x002004 + 4 * k + o := by omega
        by_cases hpB : 0x002004 + 4 * k + o < mem.bytes.size
        · simp [mem', Array.getD, Array.set!, Array.setIfInBounds, hltSz, hpB, Array.getElem_set_ne hltSz hpB hne]
        · simp [mem', Array.getD, Array.set!, hpB]
    obtain ⟨mf, fo, hrun, hprefF⟩ :=
      ih (j + 1) (by omega) mem' hpref' hLoadReq' _ _ (cost.add maskScalarFrameStepCost) _ f' (by omega)
    refine ⟨mf, fo, ?_, hprefF⟩
    rw [hrun]
    have hcostEq :
        ({ alu := (cost.add maskScalarFrameStepCost).alu + 26 * rem' + 6
           mem := (cost.add maskScalarFrameStepCost).mem + 2 * rem'
           branch := (cost.add maskScalarFrameStepCost).branch + 2 * rem' + 1
           mulDiv := (cost.add maskScalarFrameStepCost).mulDiv
           call := (cost.add maskScalarFrameStepCost).call } : WasmCostVec) =
        { alu := cost.alu + 26 * (rem' + 1) + 6
          mem := cost.mem + 2 * (rem' + 1)
          branch := cost.branch + 2 * (rem' + 1) + 1
          mulDiv := cost.mulDiv
          call := cost.call } := by
      cases cost; simp only [WasmCostVec.add, maskScalarFrameStepCost]; congr 1 <;> omega
    rw [hcostEq]

/-- Top-level exact private-ABI execution theorem for `maskScalarFrameMod` (`wasm_int`). -/
theorem maskScalarFrame_exec_exact (initMem : WasmMem) (req : List UInt32) (avail : UInt32)
    (entropyBytes : List UInt8) (hle : req.length ≤ 64)
    (hSz : initMem.bytes.size = standardPrivateLayout.memBytes)
    (hEnt : entropyBytes.length ≤ standardPrivateLayout.entropyRegion.len) :
    let inputBytes :=
      encodeU32LE (BitVec.ofNat 32 req.length) ++
      req.flatMap (fun r => encodeU32LE r.toBitVec) ++
      encodeU32LE avail.toBitVec
    let m0 := preparePrivateMem standardPrivateLayout initMem [] inputBytes entropyBytes
    ∃ finalMem,
      execModule maskScalarFrameMod "handle_frame"
        [.i32 0#32, .i32 (BitVec.ofNat 32 inputBytes.length)] m0 2200 =
        .ok [.i32 (BitVec.ofNat 32 (req.length + 4))] finalMem
          { alu := 26 * req.length + 26
            mem := 2 * req.length + 3
            branch := 2 * req.length + 5
            mulDiv := 0
            call := 0 } ∧
      finalMem.bytes.size = standardPrivateLayout.memBytes ∧
      readBytes finalMem standardPrivateLayout.outputRegion.base (req.length + 4) =
        encodeU32LE (BitVec.ofNat 32 req.length) ++ featureMaskBatchSpec req avail ∧
      readBytes finalMem standardPrivateLayout.secretRegion.base standardPrivateLayout.secretRegion.len =
        readBytes initMem standardPrivateLayout.secretRegion.base standardPrivateLayout.secretRegion.len := by
  intro inputBytes m0
  have hmemEq : standardPrivateLayout.memBytes = 2359296 := rfl
  have hm0sz : m0.bytes.size = 2359296 := by rw [preparePrivateMem_size]; omega
  have hInLen : inputBytes.length = 8 + 4 * req.length := by
    dsimp only [inputBytes]
    simp only [List.length_append, flatMap_encodeU32LE_length,
               show (encodeU32LE (BitVec.ofNat 32 req.length)).length = 4 from rfl,
               show (encodeU32LE avail.toBitVec).length = 4 from rfl]
    omega
  have hNotLt8 : ¬ ((BitVec.ofNat 32 inputBytes.length).toNat < (8#32 : BitVec 32).toNat) := by
    rw [hInLen]
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 8 + 4 * req.length < 2 ^ 32 by omega)]
  have ⟨hLoadN0, hLoadAvail0, hLoadReq0⟩ := prepared_mask_loads initMem req avail entropyBytes hle hSz
  have hLoadN : m0.loadBytesNat 0x002000 4 = .ok req.length := hLoadN0
  have hLoadAvail : m0.loadBytesNat (0x002004 + 4 * req.length) 4 = .ok avail.toNat := hLoadAvail0
  have hLoadReq : ∀ (j : Nat) (hj : j < req.length), m0.loadBytesNat (0x002004 + 4 * j) 4 = .ok (req[j]'hj).toNat := hLoadReq0
  have hStoreLen := storeBytesNat_4_u32_readBytes m0 0x104000 (BitVec.ofNat 32 req.length) (by omega)
  rcases hStoreLen with ⟨m1, hStoreOk, hm1sz, _, hm1LenRead, hm1Outside⟩
  have hLoadAvail1 : m1.loadBytesNat (0x002004 + 4 * req.length) 4 = .ok avail.toNat := by
    rw [loadBytesNat_congr_pointwise m1 m0 _ 4 (by omega) (by omega)]
    · exact hLoadAvail
    · intro k hk; exact hm1Outside _ (Or.inl (by omega))
  have hLoadReq1 : ∀ (j : Nat) (hj : j < req.length), m1.loadBytesNat (0x002004 + 4 * j) 4 = .ok (req[j]'hj).toNat := by
    intro j hj
    rw [loadBytesNat_congr_pointwise m1 m0 _ 4 (by omega) (by omega)]
    · exact hLoadReq j hj
    · intro k hk; exact hm1Outside _ (Or.inl (by omega))
  have hshlN := bv32_shl2_small req.length (by omega)
  have hAvEa : ((0x002004#32 : BitVec 32) + BitVec.ofNat 32 (4 * req.length)).toNat + 0 = 0x002004 + 4 * req.length := by
    change (BitVec.ofNat 32 0x002004 + BitVec.ofNat 32 (4 * req.length)).toNat + 0 = 0x002004 + 4 * req.length
    rw [bv32_add_ofNat_small 0x002004 (4 * req.length) (by omega), Nat.add_zero]
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 0x002004 + 4 * req.length < 2 ^ 32 by omega)]
  let blkFr : LabelFrame := { kind := .block, arity := 0, resultArity := 0, vals := [], rest := [] }
  let fnFr : LabelFrame :=
    { kind := .func, arity := 1, resultArity := 1, vals := [],
      rest := [.local_get 2, .i32_const 4#32, .i32_add] }
  have hpref0 : MemPrefixAt m1 m1 req avail 0 :=
    ⟨rfl, fun _ hj _ => by omega, fun _ _ => rfl⟩
  obtain ⟨finalMem, fo, hrun, hprefF⟩ :=
    maskScalarFrame_loop_ind m1 req avail hle (by omega)
      blkFr fnFr ⟨rfl, rfl⟩ rfl req.length 0 (by omega) m1 hpref0 hLoadReq1 0#32 0#32
      { alu := 20, mem := 3, branch := 4, mulDiv := 0, call := 0 }
      ([WasmObsEvent.memLoad (0x002004 + 4 * req.length) 4, WasmObsEvent.memStore 0x104000 4,
        WasmObsEvent.memLoad 0x002000 4, WasmObsEvent.branch false, WasmObsEvent.branch false])
      2171 (by omega)
  refine ⟨finalMem, ?_, by rw [hprefF.1, hm1sz, hm0sz, hmemEq], ?_, ?_⟩
  · unfold execModule execModuleObs
    have hfind : findExportedFunc maskScalarFrameMod "handle_frame" = some 0 := rfl
    have hinit : initExecState maskScalarFrameMod 0 [.i32 0#32, .i32 (BitVec.ofNat 32 inputBytes.length)] m0 =
        some { mem := m0, cost := WasmCostVec.zero,
               frames := [{ locals := #[.i32 0#32, .i32 (BitVec.ofNat 32 inputBytes.length), .i32 0#32, .i32 0#32,
                                        .i32 0#32, .i32 0#32, .i32 0#32, .i32 0#32],
                            resultArity := 1,
                            labels := [{ kind := .func, arity := 1, resultArity := 1, vals := [],
                                         rest := maskScalarFrameFuncBody.body }] }] } := rfl
    rw [hfind]; dsimp only; rw [hinit]
    dsimp only [runWasmObs, maskScalarFrameFuncBody]
    -- Execute 29 prologue + block/loop entry steps (2200 -> 2171)
    rw [show (2200 : Nat) = 2199 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, arr8_get0, updateTopLabel]
    rw [show (2199 : Nat) = 2198 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, updateTopLabel]
    rw [show (2198 : Nat) = 2197 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, updateTopLabel, boolToI32]
    rw [show (2197 : Nat) = 2196 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, bv32_zero_bne_zero, Bool.false_eq_true, ↓reduceIte, Option.getD, BlockType.arity]
    rw [show (2196 : Nat) = 2195 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, List.take_zero, List.nil_append, Nat.not_lt_zero, ↓reduceIte]
    rw [show (2195 : Nat) = 2194 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, arr8_get1, updateTopLabel]
    rw [show (2194 : Nat) = 2193 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, updateTopLabel]
    rw [show (2193 : Nat) = 2192 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, updateTopLabel, boolToI32, decide_eq_false hNotLt8, Bool.false_eq_true, ↓reduceIte]
    rw [show (2192 : Nat) = 2191 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, bv32_zero_bne_zero, Bool.false_eq_true, ↓reduceIte, Option.getD, BlockType.arity]
    rw [show (2191 : Nat) = 2190 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, List.take_zero, List.nil_append, Nat.not_lt_zero, ↓reduceIte]
    rw [show (2190 : Nat) = 2189 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, updateTopLabel]
    rw [show (2189 : Nat) = 2188 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, execLoad, show (0x002000#32 : BitVec 32).toNat + 0 = 0x002000 by decide, hLoadN, updateTopLabel]
    rw [show (2188 : Nat) = 2187 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, arr8_size, show (2 : Nat) < 8 by decide, ↓reduceIte, arr8_set2]
    rw [show (2187 : Nat) = 2186 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, updateTopLabel]
    rw [show (2186 : Nat) = 2185 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, arr8_get2, updateTopLabel]
    rw [show (2185 : Nat) = 2184 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, execStore32, show (0x104000#32 : BitVec 32).toNat + 0 = 0x104000 by decide, hStoreOk, updateTopLabel]
    rw [show (2184 : Nat) = 2183 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, updateTopLabel]
    rw [show (2183 : Nat) = 2182 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, arr8_get2, updateTopLabel]
    rw [show (2182 : Nat) = 2181 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, updateTopLabel]
    rw [show (2181 : Nat) = 2180 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, updateTopLabel, hshlN]
    rw [show (2180 : Nat) = 2179 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, updateTopLabel]
    rw [show (2179 : Nat) = 2178 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, execLoad, hAvEa, hLoadAvail1, u32_ofNat_toNat, updateTopLabel]
    rw [show (2178 : Nat) = 2177 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, arr8_size, show (3 : Nat) < 8 by decide, ↓reduceIte, arr8_set3]
    rw [show (2177 : Nat) = 2176 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, updateTopLabel]
    rw [show (2176 : Nat) = 2175 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, arr8_size, show (0 : Nat) < 8 by decide, ↓reduceIte, arr8_set0]
    rw [show (2175 : Nat) = 2174 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, updateTopLabel]
    rw [show (2174 : Nat) = 2173 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, arr8_size, show (1 : Nat) < 8 by decide, ↓reduceIte, arr8_set1]
    rw [show (2173 : Nat) = 2172 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, BlockType.arity]
    rw [show (2172 : Nat) = 2171 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, BlockType.arity]
    have hpreCost :
        ((((((((((((((((((((((((((WasmCostVec.zero.add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { branch := 1 }).add
          { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { branch := 1 }).add { alu := 1 }).add { mem := 1 }).add
          { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { mem := 1 }).add { alu := 1 }).add { alu := 1 }).add
          { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { mem := 1 }).add { alu := 1 }).add { alu := 1 }).add
          { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { branch := 1 }).add { branch := 1 } =
        ({ alu := 20, mem := 3, branch := 4, mulDiv := 0, call := 0 } : WasmCostVec) := rfl
    have hzeroTake : BitVec.ofNat 32 (featureMaskMatchCount (req.take 0) avail) = 0#32 := rfl
    have hzero32 : BitVec.ofNat 32 0 = 0#32 := rfl
    rw [hzeroTake, hzero32] at hrun
    have hcostFin :
        ({ alu := 20 + 26 * req.length + 6, mem := 3 + 2 * req.length,
           branch := 4 + 2 * req.length + 1, mulDiv := 0, call := 0 } : WasmCostVec) =
        { alu := 26 * req.length + 26, mem := 2 * req.length + 3,
          branch := 2 * req.length + 5, mulDiv := 0, call := 0 } := by
      congr 1 <;> omega
    rw [hcostFin] at hrun
    have hobsEq :
        ([WasmObsEvent.memLoad (0x002004 + 4 * req.length) 4].reverse ++
          ([WasmObsEvent.memStore 0x104000 4].reverse ++
            ([WasmObsEvent.memLoad 0x002000 4].reverse ++
              ([WasmObsEvent.branch false].reverse ++ ([WasmObsEvent.branch false].reverse ++ []))))) =
        [WasmObsEvent.memLoad (0x002004 + 4 * req.length) 4, WasmObsEvent.memStore 0x104000 4,
         WasmObsEvent.memLoad 0x002000 4, WasmObsEvent.branch false, WasmObsEvent.branch false] := rfl
    have hrun' :
        runWasmObsAux maskScalarFrameMod 2171
          { mem := m1,
            cost := { alu := 20, mem := 3, branch := 4, mulDiv := 0, call := 0 },
            frames := [{ locals := #[.i32 0x002004#32, .i32 0x104004#32, .i32 (BitVec.ofNat 32 req.length),
                                     .i32 avail.toBitVec, .i32 0#32, .i32 0#32, .i32 0#32, .i32 0#32],
                         resultArity := 1,
                         labels := [{ kind := .loop maskScalarFrameLoopBody, arity := 0, resultArity := 0,
                                      vals := [], rest := maskScalarFrameLoopBody },
                                    blkFr, fnFr] }] }
          [WasmObsEvent.memLoad (0x002004 + 4 * req.length) 4, WasmObsEvent.memStore 0x104000 4,
           WasmObsEvent.memLoad 0x002000 4, WasmObsEvent.branch false, WasmObsEvent.branch false] =
        .ok [.i32 (BitVec.ofNat 32 (req.length + 4))] finalMem
          { alu := 26 * req.length + 26, mem := 2 * req.length + 3,
            branch := 2 * req.length + 5, mulDiv := 0, call := 0 } fo := by
      simpa [blkFr, fnFr] using hrun
    simp only [hpreCost, List.reverse_nil, List.nil_append, List.reverse_cons, List.cons_append]
    change eraseObs (runWasmObsAux maskScalarFrameMod 2171 _ _) = _
    rw [hrun']
    rfl
  · rw [show req.length + 4 = 4 + req.length by omega]
    change readBytes finalMem 0x104000 (4 + req.length) = _
    rw [readBytes_append_split finalMem 0x104000 4 req.length]
    have h1 : readBytes finalMem 0x104000 4 = encodeU32LE (BitVec.ofNat 32 req.length) := by
      rw [← hm1LenRead]
      apply readBytes_eq_of_pointwise
      intro k hk
      exact hprefF.2.2 (0x104000 + k) (Or.inl (by omega))
    have h2 : readBytes finalMem (0x104000 + 4) req.length = featureMaskBatchSpec req avail := by
      have hlenEq : (featureMaskBatchSpec req avail).length = req.length := featureMaskBatchSpec_length req avail
      rw [← hlenEq]
      apply readBytes_eq_of_getD_list
      intro j hj
      have hj' : j < req.length := by rw [← hlenEq]; exact hj
      rw [featureMaskBatchSpec_getElem req avail j hj']
      exact hprefF.2.1 j hj' hj'
    rw [h1, h2]
  · have hSec1 : readBytes finalMem standardPrivateLayout.secretRegion.base standardPrivateLayout.secretRegion.len =
        readBytes m1 standardPrivateLayout.secretRegion.base standardPrivateLayout.secretRegion.len := by
      apply readBytes_eq_of_pointwise
      intro k hk
      exact hprefF.2.2 _ (Or.inr (by simp only [standardPrivateLayout] at hk ⊢; omega))
    have hSec2 : readBytes m1 standardPrivateLayout.secretRegion.base standardPrivateLayout.secretRegion.len =
        readBytes m0 standardPrivateLayout.secretRegion.base standardPrivateLayout.secretRegion.len := by
      apply readBytes_eq_of_pointwise
      intro k hk
      exact hm1Outside _ (Or.inr (by simp only [standardPrivateLayout] at hk ⊢; omega))
    rw [hSec1, hSec2]
    exact preparePrivateMem_preserves_secret standardPrivateLayout_valid initMem []
      inputBytes entropyBytes (by decide) (by rw [hInLen]; simp only [standardPrivateLayout]; omega) hEnt

end WrelaTargets.Wasm.SimdWorkloads.FeatureMaskBatchScalarFrame
