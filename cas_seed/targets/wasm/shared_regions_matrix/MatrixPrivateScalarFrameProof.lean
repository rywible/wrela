/-
  MatrixPrivateScalarFrameProof: Strictly Scalar Private-ABI `handle_frame`
  Proof for `feature_mask_matrix_u32` (`wasm_int`, `memory_mode private`).

  CRITICAL TARGET-ISOLATION DISCIPLINE:
  - ZERO `WasmSimd` import and ZERO `WasmSharedRegions` import!
  - Imports ONLY `WrelaCore.Core.Canonical`, `WrelaTargets.Isa.Wasm`,
    `WrelaTargets.Isa.WasmTarget`, and `WrelaTargets.Isa.WasmSeqTarget`.
  - ZERO `sorry`, ZERO custom `axiom` (strictly `{propext, Quot.sound, Classical.choice}`),
    ZERO `native_decide`, ZERO `bv_decide`, ZERO `unsafe`, ZERO `partial`,
    ZERO `implemented_by`, ZERO `Float`.
-/

import WrelaCore.Core.Canonical
import WrelaTargets.Isa.Wasm
import WrelaTargets.Isa.WasmTarget
import WrelaTargets.Isa.WasmSeqTarget

namespace CasSeed.Wasm.SharedRegionsMatrix.PrivateScalarFrame

open WrelaCore.Core.RelationalContract
open WrelaCore.Core.Canonical
open WrelaTargets.Isa.Wasm
open WrelaTargets.Isa.WasmTarget
open WrelaTargets.Isa.WasmSeqTarget

/-! ## 1. Pure Reference & Canonical Specification Bridge -/

def scalarMaskByte (avail req : BitVec 32) : UInt8 :=
  if (req &&& avail) == req then 1 else 0

def scalarMaskRow (avail : BitVec 32) (req : List (BitVec 32)) : List UInt8 :=
  req.map (fun r => scalarMaskByte avail r)

def scalarMatrixRef (avail req : List (BitVec 32)) : List UInt8 :=
  avail.flatMap (fun av => scalarMaskRow av req)

theorem scalarMaskRow_length (avail : BitVec 32) (req : List (BitVec 32)) :
    (scalarMaskRow avail req).length = req.length := by
  simp [scalarMaskRow]

theorem scalarMatrixRef_length (avail req : List (BitVec 32)) :
    (scalarMatrixRef avail req).length = avail.length * req.length := by
  induction avail with
  | nil => simp [scalarMatrixRef]
  | cons av rest ih =>
    simp only [scalarMatrixRef, List.flatMap_cons, List.length_append, List.length_cons,
               scalarMaskRow_length]
    change req.length + (scalarMatrixRef rest req).length = (rest.length + 1) * req.length
    rw [ih, Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem scalarMatrixRef_getElem? (avail req : List (BitVec 32))
    (h : Nat) (hh : h < avail.length) (j : Nat) (hj : j < req.length) :
    (scalarMatrixRef avail req)[h * req.length + j]? =
      some (scalarMaskByte (avail[h]'hh) (req[j]'hj)) := by
  induction avail generalizing h with
  | nil => simp at hh
  | cons av rest ih =>
    cases h with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, scalarMatrixRef, List.flatMap_cons,
                 List.getElem_cons_zero]
      rw [List.getElem?_append_left (by rw [scalarMaskRow_length]; exact hj)]
      simp [scalarMaskRow, hj]
    | succ h' =>
      simp only [scalarMatrixRef, List.flatMap_cons, List.getElem_cons_succ]
      have hlen : (scalarMaskRow av req).length = req.length := scalarMaskRow_length av req
      have hge : req.length ≤ (h' + 1) * req.length + j := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      rw [List.getElem?_append_right (by omega)]
      have hsub : (h' + 1) * req.length + j - (scalarMaskRow av req).length =
          h' * req.length + j := by
        rw [hlen, Nat.add_mul, Nat.one_mul]; omega
      rw [hsub]
      exact ih h' (by simp at hh; omega)

def matrixPureSpec : CanonPure :=
  { name := "feature_mask_matrix_u32"
    params :=
      [ { name := "avail", ty := .seq (.bitVec 32) 0 8 }
      , { name := "req",   ty := .seq (.bitVec 32) 0 8 } ]
    retTy := .seq .u8 0 64
    dom :=
      .binOp .and
        (.quant .forallQ "h" (.u64Lit 0) (.call "len" [.var "avail"])
          (.binOp .lt (.index (.var "avail") (.var "h")) (.u64Lit 4294967296)))
        (.quant .forallQ "j" (.u64Lit 0) (.call "len" [.var "req"])
          (.binOp .lt (.index (.var "req") (.var "j")) (.u64Lit 4294967296)))
    accept := .boolLit true
    ensure :=
      .binOp .and
        (.binOp .eq (.call "len" [.var "result"])
          (.binOp .mul (.call "len" [.var "avail"]) (.call "len" [.var "req"])))
        (.quant .forallQ "h" (.u64Lit 0) (.call "len" [.var "avail"])
          (.quant .forallQ "j" (.u64Lit 0) (.call "len" [.var "req"])
            (.binOp .eq
              (.index (.var "result")
                (.binOp .add (.binOp .mul (.var "h") (.call "len" [.var "req"])) (.var "j")))
              (.ifE
                (.binOp .eq
                  (.binOp .bitAnd (.index (.var "req") (.var "j")) (.index (.var "avail") (.var "h")))
                  (.index (.var "req") (.var "j")))
                (.u64Lit 1)
                (.u64Lit 0)))))
    tie := .unique }

def matrixCanonBehavior : CanonBehavior := .pure matrixPureSpec

private def innerCellExpr : CanonExpr :=
  .binOp .eq
    (.index (.var "result")
      (.binOp .add (.binOp .mul (.var "h") (.call "len" [.var "req"])) (.var "j")))
    (.ifE
      (.binOp .eq
        (.binOp .bitAnd (.index (.var "req") (.var "j")) (.index (.var "avail") (.var "h")))
        (.index (.var "req") (.var "j")))
      (.u64Lit 1)
      (.u64Lit 0))

private theorem bv64_and_bv32_toNat (a b : BitVec 32) :
    (BitVec.ofNat 64 a.toNat &&& BitVec.ofNat 64 b.toNat).toNat = (a &&& b).toNat := by
  have ha : a.toNat < 2 ^ 64 := by have := a.isLt; omega
  have hb : b.toNat < 2 ^ 64 := by have := b.isLt; omega
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, BitVec.toNat_and]

private theorem bv32_and_eq_iff (r a : BitVec 32) :
    ((r &&& a).toNat == r.toNat) = ((r &&& a) == r) := by
  by_cases h : (r &&& a) = r
  · rw [beq_iff_eq.mpr (congrArg BitVec.toNat h), beq_iff_eq.mpr h]
  · have hnat : (r &&& a).toNat ≠ r.toNat := fun heq => h (BitVec.eq_of_toNat_eq heq)
    rw [beq_eq_false_iff_ne.mpr hnat, beq_eq_false_iff_ne.mpr h]

private theorem evalExpr_innerCell_true (avail req : List (BitVec 32))
    (hH : avail.length ≤ 8) (hJ : req.length ≤ 8)
    (h : Nat) (hh : h < avail.length) (j : Nat) (hj : j < req.length)
    (f : Nat) (hf : 7 ≤ f) :
    let resSeq := (scalarMatrixRef avail req).map (fun b => CanonVal.u64 b.toNat)
    let availSeq := avail.map (fun x => CanonVal.u64 x.toNat)
    let reqSeq := req.map (fun x => CanonVal.u64 x.toNat)
    let env0 : CanonEnv := [("result", .seq resSeq), ("avail", .seq availSeq), ("req", .seq reqSeq)]
    let envH : CanonEnv := envBind env0 "h" (.u64 h)
    let envJ : CanonEnv := envBind envH "j" (.u64 j)
    evalExpr f [] envJ [] innerCellExpr = some (.bool true) := by
  intro resSeq availSeq reqSeq env0 envH envJ
  obtain ⟨f', rfl⟩ : ∃ f', f = f' + 6 := ⟨f - 6, by omega⟩
  have hRef := scalarMatrixRef_getElem? avail req h hh j hj
  have hResGet : resSeq[h * req.length + j]? =
      some (.u64 (scalarMaskByte (avail[h]'hh) (req[j]'hj)).toNat) := by
    dsimp only [resSeq]; rw [List.getElem?_map, hRef]; rfl
  have hReqGet : reqSeq[j]? = some (.u64 (req[j]'hj).toNat) := by
    dsimp only [reqSeq]; rw [List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
  have hAvailGet : availSeq[h]? = some (.u64 (avail[h]'hh).toNat) := by
    dsimp only [availSeq]; rw [List.getElem?_map, List.getElem?_eq_getElem hh]; rfl
  have hMulInRange : u64InRange (h * req.length) = true := by
    have hmul : h * req.length ≤ 64 := Nat.mul_le_mul (by omega : h ≤ 8) hJ
    unfold u64InRange; simp; omega
  have hAddInRange : u64InRange (h * req.length + j) = true := by
    have hmul : h * req.length ≤ 64 := Nat.mul_le_mul (by omega : h ≤ 8) hJ
    unfold u64InRange; simp; omega
  have h1r : u64InRange 1 = true := by decide
  have h0r : u64InRange 0 = true := by decide
  have hIdxEval : evalExpr (f' + 4) [] envJ []
      (.binOp .add (.binOp .mul (.var "h") (.call "len" [.var "req"])) (.var "j")) =
      some (.u64 (h * req.length + j)) := by
    change evalExpr ((f' + 3) + 1) [] envJ [] _ = _
    unfold evalExpr; dsimp only
    have hMulE : evalExpr (f' + 3) [] envJ []
        (.binOp .mul (.var "h") (.call "len" [.var "req"])) = some (.u64 (h * req.length)) := by
      change evalExpr ((f' + 2) + 1) [] envJ [] _ = _
      unfold evalExpr; dsimp only
      have hvH : evalExpr (f' + 2) [] envJ [] (.var "h") = some (.u64 h) := by
        change evalExpr ((f' + 1) + 1) [] envJ [] _ = _; unfold evalExpr; rfl
      have hLenReq : evalExpr (f' + 2) [] envJ [] (.call "len" [.var "req"]) = some (.u64 req.length) := by
        change evalExpr ((f' + 1) + 1) [] envJ [] _ = _
        unfold evalExpr; dsimp only
        simp only [List.mapM_cons, List.mapM_nil, pure, bind, Option.bind]
        change (match evalExpr (f' + 1) [] envJ [] (.var "req") with
                | some a => evalBuiltinCall "len" [a]
                | none => none) = _
        have hvReq : evalExpr (f' + 1) [] envJ [] (.var "req") = some (.seq reqSeq) := by
          unfold evalExpr; rfl
        rw [hvReq]; simp [evalBuiltinCall, reqSeq]
      rw [hvH, hLenReq]; simp [evalBinOp, hMulInRange]
    have hvJ : evalExpr (f' + 3) [] envJ [] (.var "j") = some (.u64 j) := by
      change evalExpr ((f' + 2) + 1) [] envJ [] _ = _; unfold evalExpr; rfl
    rw [hMulE, hvJ]; simp [evalBinOp, hAddInRange]
  have hResE : evalExpr (f' + 5) [] envJ []
      (.index (.var "result")
        (.binOp .add (.binOp .mul (.var "h") (.call "len" [.var "req"])) (.var "j"))) =
      some (.u64 (scalarMaskByte (avail[h]'hh) (req[j]'hj)).toNat) := by
    change evalExpr ((f' + 4) + 1) [] envJ [] _ = _
    unfold evalExpr; dsimp only
    have hvRes : evalExpr (f' + 4) [] envJ [] (.var "result") = some (.seq resSeq) := by
      change evalExpr ((f' + 3) + 1) [] envJ [] _ = _; unfold evalExpr; rfl
    rw [hvRes, hIdxEval]; exact hResGet
  have hReqIdx : ∀ g, evalExpr (g + 2) [] envJ [] (.index (.var "req") (.var "j")) =
      some (.u64 (req[j]'hj).toNat) := by
    intro g; unfold evalExpr; dsimp only
    have hv1 : evalExpr (g + 1) [] envJ [] (.var "req") = some (.seq reqSeq) := by unfold evalExpr; rfl
    have hv2 : evalExpr (g + 1) [] envJ [] (.var "j") = some (.u64 j) := by unfold evalExpr; rfl
    rw [hv1, hv2]; exact hReqGet
  have hAvailIdx : ∀ g, evalExpr (g + 2) [] envJ [] (.index (.var "avail") (.var "h")) =
      some (.u64 (avail[h]'hh).toNat) := by
    intro g; unfold evalExpr; dsimp only
    have hv1 : evalExpr (g + 1) [] envJ [] (.var "avail") = some (.seq availSeq) := by unfold evalExpr; rfl
    have hv2 : evalExpr (g + 1) [] envJ [] (.var "h") = some (.u64 h) := by unfold evalExpr; rfl
    rw [hv1, hv2]; exact hAvailGet
  have hBitAnd : evalExpr (f' + 3) [] envJ []
      (.binOp .bitAnd (.index (.var "req") (.var "j")) (.index (.var "avail") (.var "h"))) =
      some (.u64 ((req[j]'hj) &&& (avail[h]'hh)).toNat) := by
    change evalExpr ((f' + 2) + 1) [] envJ [] _ = _
    unfold evalExpr; dsimp only
    rw [hReqIdx f', hAvailIdx f']
    simp only [evalBinOp, bv64_and_bv32_toNat]
  have hCond : evalExpr (f' + 5) [] envJ []
      (.ifE
        (.binOp .eq
          (.binOp .bitAnd (.index (.var "req") (.var "j")) (.index (.var "avail") (.var "h")))
          (.index (.var "req") (.var "j")))
        (.u64Lit 1)
        (.u64Lit 0)) =
      some (.u64 (scalarMaskByte (avail[h]'hh) (req[j]'hj)).toNat) := by
    change evalExpr ((f' + 4) + 1) [] envJ [] _ = _
    unfold evalExpr; dsimp only
    have hEqE : evalExpr (f' + 4) [] envJ []
        (.binOp .eq
          (.binOp .bitAnd (.index (.var "req") (.var "j")) (.index (.var "avail") (.var "h")))
          (.index (.var "req") (.var "j"))) =
        some (.bool (((req[j]'hj) &&& (avail[h]'hh)) == (req[j]'hj))) := by
      change evalExpr ((f' + 3) + 1) [] envJ [] _ = _
      unfold evalExpr; dsimp only
      rw [hBitAnd, hReqIdx (f' + 1)]
      simp only [evalBinOp, evalValEq, bv32_and_eq_iff]; rfl
    rw [hEqE]
    unfold scalarMaskByte
    cases (((req[j]'hj) &&& (avail[h]'hh)) == (req[j]'hj))
    · change evalExpr ((f' + 3) + 1) [] envJ [] (.u64Lit 0) = _; unfold evalExpr; simp [h0r]
    · change evalExpr ((f' + 3) + 1) [] envJ [] (.u64Lit 1) = _; unfold evalExpr; simp [h1r]
  unfold innerCellExpr
  change evalExpr ((f' + 5) + 1) [] envJ [] _ = _
  unfold evalExpr; dsimp only
  rw [hResE, hCond]
  simp [evalBinOp, evalValEq]

private theorem foldlM_inner_forall (avail req : List (BitVec 32))
    (hH : avail.length ≤ 8) (hJ : req.length ≤ 8)
    (h : Nat) (hh : h < avail.length) (f : Nat) (hf : 7 ≤ f) :
    let resSeq := (scalarMatrixRef avail req).map (fun b => CanonVal.u64 b.toNat)
    let availSeq := avail.map (fun x => CanonVal.u64 x.toNat)
    let reqSeq := req.map (fun x => CanonVal.u64 x.toNat)
    let env0 : CanonEnv := [("result", .seq resSeq), ("avail", .seq availSeq), ("req", .seq reqSeq)]
    let envH : CanonEnv := envBind env0 "h" (.u64 h)
    ∀ k ≤ req.length,
      ((List.range k).map (fun j => 0 + j)).foldlM
        (fun (acc : Bool) j =>
          if !acc then some false
          else
            match evalExpr f [] (envBind envH "j" (.u64 j)) [] innerCellExpr with
            | some (.bool b) => some b
            | _ => none) true = some true := by
  intro resSeq availSeq reqSeq env0 envH k
  induction k with
  | zero => intro _; rfl
  | succ k' ih =>
    intro hk
    rw [List.range_succ, List.map_append, List.map_singleton, List.foldlM_append, ih (by omega)]
    simp only [bind, Option.bind, List.foldlM_cons, List.foldlM_nil, Nat.zero_add,
               Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [evalExpr_innerCell_true avail req hH hJ h hh k' hk f hf]; rfl

private theorem foldlM_outer_forall (avail req : List (BitVec 32))
    (hH : avail.length ≤ 8) (hJ : req.length ≤ 8)
    (f : Nat) (hf : 10 ≤ f) :
    let resSeq := (scalarMatrixRef avail req).map (fun b => CanonVal.u64 b.toNat)
    let availSeq := avail.map (fun x => CanonVal.u64 x.toNat)
    let reqSeq := req.map (fun x => CanonVal.u64 x.toNat)
    let env0 : CanonEnv := [("result", .seq resSeq), ("avail", .seq availSeq), ("req", .seq reqSeq)]
    ∀ k ≤ avail.length,
      ((List.range k).map (fun h => 0 + h)).foldlM
        (fun (acc : Bool) h =>
          if !acc then some false
          else
            match evalExpr f [] (envBind env0 "h" (.u64 h)) []
                (.quant .forallQ "j" (.u64Lit 0) (.call "len" [.var "req"]) innerCellExpr) with
            | some (.bool b) => some b
            | _ => none) true = some true := by
  intro resSeq availSeq reqSeq env0 k
  induction k with
  | zero => intro _; rfl
  | succ k' ih =>
    intro hk
    rw [List.range_succ, List.map_append, List.map_singleton, List.foldlM_append, ih (by omega)]
    simp only [bind, Option.bind, List.foldlM_cons, List.foldlM_nil, Nat.zero_add,
               Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 3 := ⟨f - 3, by omega⟩
    have hhi : (decide (req.length < 0) || decide (req.length > CANON_MAX_LIST_LEN)) = false := by
      unfold CANON_MAX_LIST_LEN; simp; omega
    let envH := envBind env0 "h" (.u64 k')
    have hStep :
        evalExpr (f' + 3) [] envH []
          (.quant .forallQ "j" (.u64Lit 0) (.call "len" [.var "req"]) innerCellExpr) =
        some (.bool true) := by
      change evalExpr ((f' + 2) + 1) [] envH [] _ = _
      unfold evalExpr; dsimp only
      have hlo : evalExpr (f' + 2) [] envH [] (.u64Lit 0) = some (.u64 0) := rfl
      have hlenReq : evalExpr (f' + 2) [] envH [] (.call "len" [.var "req"]) = some (.u64 req.length) := by
        change evalExpr ((f' + 1) + 1) [] envH [] _ = _
        unfold evalExpr; dsimp only
        simp only [List.mapM_cons, List.mapM_nil, pure, bind, Option.bind]
        change (match evalExpr (f' + 1) [] envH [] (.var "req") with
                | some a => evalBuiltinCall "len" [a]
                | none => none) = _
        have hvReq : evalExpr (f' + 1) [] envH [] (.var "req") = some (.seq reqSeq) := by
          unfold evalExpr; rfl
        rw [hvReq]; simp [evalBuiltinCall, reqSeq]
      rw [hlo, hlenReq]
      simp only [Nat.sub_zero, hhi, Bool.false_eq_true, ↓reduceIte]
      have hfa := foldlM_inner_forall avail req hH hJ k' hk (f' + 2) (by omega) req.length (Nat.le_refl _)
      exact congrArg (Option.map CanonVal.bool) hfa
    rw [hStep]; rfl

theorem scalar_matrix_canon_ensure_holds (avail req : List (BitVec 32))
    (hH : avail.length ≤ 8) (hJ : req.length ≤ 8) :
    (toTransitionContract matrixCanonBehavior).step []
      ("feature_mask_matrix_u32",
        [.seq (avail.map (fun x => CanonVal.u64 x.toNat)),
         .seq (req.map (fun x => CanonVal.u64 x.toNat))])
      [] (.ok (.seq ((scalarMatrixRef avail req).map (fun b => CanonVal.u64 b.toNat)))) [] := by
  refine ⟨rfl, rfl, rfl,
          [("avail", .seq (avail.map (fun x => CanonVal.u64 x.toNat))),
           ("req", .seq (req.map (fun x => CanonVal.u64 x.toNat)))],
          rfl, rfl, ?_⟩
  unfold evalProp matrixPureSpec
  dsimp only [envBind]
  have hlenBound : (decide (avail.length < 0) || decide (avail.length > CANON_MAX_LIST_LEN)) = false := by
    unfold CANON_MAX_LIST_LEN; simp; omega
  have hMulRange : u64InRange (avail.length * req.length) = true := by
    have hmul : avail.length * req.length ≤ 64 := Nat.mul_le_mul hH hJ
    unfold u64InRange; simp; omega
  let resSeq := (scalarMatrixRef avail req).map (fun b => CanonVal.u64 b.toNat)
  let availSeq := avail.map (fun x => CanonVal.u64 x.toNat)
  let reqSeq := req.map (fun x => CanonVal.u64 x.toNat)
  let env : CanonEnv := [("result", .seq resSeq), ("avail", .seq availSeq), ("req", .seq reqSeq)]
  change evalExpr (127 + 1) [] env []
    (.binOp .and
      (.binOp .eq (.call "len" [.var "result"])
        (.binOp .mul (.call "len" [.var "avail"]) (.call "len" [.var "req"])))
      (.quant .forallQ "h" (.u64Lit 0) (.call "len" [.var "avail"])
        (.quant .forallQ "j" (.u64Lit 0) (.call "len" [.var "req"]) innerCellExpr))) =
    some (.bool true)
  unfold evalExpr; dsimp only
  have hLenRes : evalExpr 126 [] env [] (.call "len" [.var "result"]) =
      some (.u64 (avail.length * req.length)) := by
    unfold evalExpr; dsimp only
    simp only [List.mapM_cons, List.mapM_nil, pure, bind, Option.bind]
    unfold evalExpr; simp [env, resSeq, envLookup, evalBuiltinCall, scalarMatrixRef_length]
  have hLenAvail : ∀ g, evalExpr (g + 2) [] env [] (.call "len" [.var "avail"]) =
      some (.u64 avail.length) := by
    intro g; unfold evalExpr; dsimp only
    simp only [List.mapM_cons, List.mapM_nil, pure, bind, Option.bind]
    unfold evalExpr; simp [env, availSeq, envLookup, evalBuiltinCall]
  have hLenReq : evalExpr 125 [] env [] (.call "len" [.var "req"]) = some (.u64 req.length) := by
    unfold evalExpr; dsimp only
    simp only [List.mapM_cons, List.mapM_nil, pure, bind, Option.bind]
    unfold evalExpr; simp [env, reqSeq, envLookup, evalBuiltinCall]
  have hLhs : evalExpr 127 [] env []
      (.binOp .eq (.call "len" [.var "result"])
        (.binOp .mul (.call "len" [.var "avail"]) (.call "len" [.var "req"]))) =
      some (.bool true) := by
    unfold evalExpr; dsimp only
    have hMul : evalExpr 126 [] env []
        (.binOp .mul (.call "len" [.var "avail"]) (.call "len" [.var "req"])) =
        some (.u64 (avail.length * req.length)) := by
      unfold evalExpr; dsimp only
      rw [hLenAvail 123, hLenReq]; simp [evalBinOp, hMulRange]
    rw [hLenRes, hMul]; simp [evalBinOp, evalValEq]
  have hlo : evalExpr 126 [] env [] (.u64Lit 0) = some (.u64 0) := rfl
  have hRhs : evalExpr 127 [] env []
      (.quant .forallQ "h" (.u64Lit 0) (.call "len" [.var "avail"])
        (.quant .forallQ "j" (.u64Lit 0) (.call "len" [.var "req"]) innerCellExpr)) =
      some (.bool true) := by
    unfold evalExpr; dsimp only
    rw [hlo, hLenAvail 124]
    simp only [Nat.sub_zero, hlenBound, Bool.false_eq_true, ↓reduceIte]
    have hfa := foldlM_outer_forall avail req hH hJ 126 (by decide) avail.length (Nat.le_refl _)
    exact congrArg (Option.map CanonVal.bool) hfa
  rw [hLhs, hRhs]; rfl

theorem scalar_matrix_canon_non_vacuous : NonVacuous matrixCanonBehavior := by
  refine ⟨⟨[], rfl⟩,
          ⟨[], ("feature_mask_matrix_u32", [.seq [], .seq []]), [], .seq [], [],
            ⟨[], rfl, ReachableFrom.refl []⟩,
            ⟨rfl, [("avail", .seq []), ("req", .seq [])], rfl, rfl⟩,
            ⟨rfl, [("avail", .seq []), ("req", .seq [])], rfl, rfl⟩,
            scalar_matrix_canon_ensure_holds [] [] (by decide) (by decide)⟩,
          ?_⟩
  rintro ⟨_, _, _, hdom, hna⟩
  rcases hdom with ⟨hnm, pEnv, hp, _⟩
  exact False.elim (hna ⟨hnm, pEnv, hp, rfl⟩)

theorem scalar_matrix_input_size (avail req : List (BitVec 32)) :
    wasmPureInputSize matrixPureSpec.params
      [.seq (avail.map (fun x => CanonVal.u64 x.toNat)),
       .seq (req.map (fun x => CanonVal.u64 x.toNat))] =
    max avail.length req.length := by
  simp [wasmPureInputSize, wasmPureInputSize.go, matrixPureSpec]

theorem decode_bv32_seq_from_encode (xs : List CanonVal) (bs : List UInt8)
    (h : encodeWasmElemList (.bitVec 32) xs = some bs) :
    ∃ ys : List (BitVec 32),
      xs = ys.map (fun r => CanonVal.u64 r.toNat) ∧
      bs = ys.flatMap (fun r => encodeU32LE r) := by
  induction xs generalizing bs with
  | nil =>
    simp [encodeWasmElemList] at h; subst h; exact ⟨[], rfl, rfl⟩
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
            obtain ⟨ys, hys, hbs⟩ := ih br hr
            refine ⟨BitVec.ofNat 32 v :: ys, ?_, by simp [hbs]⟩
            simp [hys, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]
          · simp [hv] at hx
        | _ => simp [encodeWasmElemVal] at hx

theorem unpack_matrix_pure_args (argVals : List CanonVal) (inputBytes : List UInt8)
    (hEnc : encodeWasmPureArgs matrixPureSpec.params argVals = some inputBytes) :
    ∃ (avail req : List (BitVec 32)),
      argVals = [.seq (avail.map (fun x => CanonVal.u64 x.toNat)),
                 .seq (req.map (fun x => CanonVal.u64 x.toNat))] ∧
      avail.length ≤ 8 ∧ req.length ≤ 8 ∧
      inputBytes =
        encodeU32LE (BitVec.ofNat 32 avail.length) ++
        avail.flatMap encodeU32LE ++
        encodeU32LE (BitVec.ofNat 32 req.length) ++
        req.flatMap encodeU32LE := by
  cases argVals with
  | nil => simp [encodeWasmPureArgs, matrixPureSpec] at hEnc
  | cons va rest1 =>
    cases rest1 with
    | nil => simp [encodeWasmPureArgs, matrixPureSpec] at hEnc
    | cons vr rest2 =>
      cases rest2 with
      | cons _ _ => simp [encodeWasmPureArgs, matrixPureSpec] at hEnc
      | nil =>
        cases hva : encodeWasmParamVal (.seq (.bitVec 32) 0 8) va with
        | none => simp [encodeWasmPureArgs, matrixPureSpec, hva] at hEnc
        | some ba =>
          cases hvr : encodeWasmParamVal (.seq (.bitVec 32) 0 8) vr with
          | none => simp [encodeWasmPureArgs, matrixPureSpec, hva, hvr] at hEnc
          | some br =>
            simp only [encodeWasmPureArgs, matrixPureSpec, hva, hvr, bind, Option.bind,
                       List.append_nil, pure, Option.some.injEq] at hEnc
            cases va with
            | seq xsa =>
              simp only [encodeWasmParamVal] at hva
              by_cases h1 : (decide (0 ≤ xsa.length) && decide (xsa.length ≤ 8) && decide (xsa.length < 2 ^ 32)) = true
              · simp only [h1, ↓reduceIte] at hva
                cases hea : encodeWasmElemList (.bitVec 32) xsa with
                | none => simp [hea] at hva
                | some ea =>
                  simp only [hea, bind, Option.bind, pure, Option.some.injEq] at hva
                  obtain ⟨avail, hAvEq, hEaEq⟩ := decode_bv32_seq_from_encode xsa ea hea
                  subst hAvEq
                  have hHle : avail.length ≤ 8 := by
                    simp only [List.length_map, Bool.and_eq_true, decide_eq_true_eq] at h1
                    exact h1.1.2
                  cases vr with
                  | seq xsr =>
                    simp only [encodeWasmParamVal] at hvr
                    by_cases h2 : (decide (0 ≤ xsr.length) && decide (xsr.length ≤ 8) && decide (xsr.length < 2 ^ 32)) = true
                    · simp only [h2, ↓reduceIte] at hvr
                      cases her : encodeWasmElemList (.bitVec 32) xsr with
                      | none => simp [her] at hvr
                      | some er =>
                        simp only [her, bind, Option.bind, pure, Option.some.injEq] at hvr
                        obtain ⟨req, hRqEq, hErEq⟩ := decode_bv32_seq_from_encode xsr er her
                        subst hRqEq
                        have hJle : req.length ≤ 8 := by
                          simp only [List.length_map, Bool.and_eq_true, decide_eq_true_eq] at h2
                          exact h2.1.2
                        refine ⟨avail, req, rfl, hHle, hJle, ?_⟩
                        rw [← hEnc, ← hva, ← hvr, hEaEq, hErEq]
                        simp only [List.length_map, List.append_assoc]
                    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hvr; cases hvr
                  | _ => simp [encodeWasmParamVal, encodeWasmElemVal] at hvr
              · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hva; cases hva
            | _ => simp [encodeWasmParamVal, encodeWasmElemVal] at hva

/-! ## 2. Strictly Scalar Private-ABI Matrix `handle_frame` Module (`matrixRefScalarFrameMod`) -/

/-- Inner `j`-loop body:
    Locals (11 × `i32`):
    0=`avail_ptr`, 1=`req_ptr`, 2=`H`, 3=`J`, 4=`h`, 5=`j`, 6=`avail_h`,
    7=`req_j`, 8=`row_out`, 9=`m`, 10=`total`. -/
def matrixRefScalarInnerBody : List Instr :=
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

/-- Outer `h`-loop body. -/
def matrixRefScalarOuterBody : List Instr :=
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
  , .i32_const 0#32
  , .local_set 5
  , .block .empty [.loop .empty matrixRefScalarInnerBody]
  , .local_get 8
  , .local_get 3
  , .i32_add
  , .local_set 8
  , .local_get 4
  , .i32_const 1#32
  , .i32_add
  , .local_set 4
  , .br 0 ]

def matrixRefScalarFrameBody : FuncBody :=
  { locals := [{ count := 9, ty := .i32 }]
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
      , .block .empty [.loop .empty matrixRefScalarOuterBody]
      , .local_get 10
      , .i32_const 4#32
      , .i32_add ] }

def matrixRefScalarFrameMod : WasmModule :=
  { types   := [{ params := [.i32, .i32], results := [.i32] }]
    funcs   := [0]
    memory  := some { minPages := 36, maxPages := 36 }
    exports := [ { name := "memory", desc := .mem 0 }
               , { name := "handle_frame", desc := .func 0 } ]
    codes   := [matrixRefScalarFrameBody] }

def matrixRefScalarFrameBytes : List UInt8 := encodeModule matrixRefScalarFrameMod

/-! ## 3. Decode/Encode Round-Trip & Validation Proofs -/

theorem matrixRefScalarFrameMod_encodable : matrixRefScalarFrameMod.Encodable := by
  refine ⟨by decide, ?_, by decide, by decide, ?_, by decide, ?_, by decide, ?_,
          by decide +kernel, by decide, ?_, by decide +kernel⟩
  · intro ft hft; simp [matrixRefScalarFrameMod] at hft; subst hft; decide
  · intro f hf; simp [matrixRefScalarFrameMod] at hf; subst hf; decide
  · intro lim hlim; simp [matrixRefScalarFrameMod] at hlim; subst hlim; decide
  · intro e he; simp [matrixRefScalarFrameMod] at he
    rcases he with rfl | rfl <;> exact ⟨by decide +kernel, by decide, by decide +kernel⟩
  · intro fb hfb; simp [matrixRefScalarFrameMod] at hfb; subst hfb
    refine ⟨by decide, ?_, ?_, by decide +kernel⟩
    · intro d hd; simp [matrixRefScalarFrameBody] at hd; subst hd; decide
    · simp [matrixRefScalarFrameBody, matrixRefScalarOuterBody, matrixRefScalarInnerBody,
            InstrsEncodable, Instr.Encodable]

theorem matrixRefScalarFrameMod_decode_encode :
    decodeModule matrixRefScalarFrameBytes = .ok matrixRefScalarFrameMod :=
  decodeModule_encodeModule matrixRefScalarFrameMod matrixRefScalarFrameMod_encodable

private theorem valInstrs_step (m : WasmModule) (locs : Array ValType) (st st' : ValState)
    (i : Instr) (rest : List Instr) (h : validateInstr m locs st i = .ok st') :
    validateInstrs m locs st (i :: rest) = validateInstrs m locs st' rest := by
  simp only [validateInstrs, h, bind, Except.bind]

theorem matrixRefScalarFrameMod_valid :
    validateModule matrixRefScalarFrameMod = .ok { mod := matrixRefScalarFrameMod } := by
  let loc11 : Array ValType :=
    #[.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  have hInner :
      validateInstrs matrixRefScalarFrameMod loc11
        { vals := [],
          ctrls := [{ kind := .loop, endTypes := [], height := 0, unreachable := false },
                    { kind := .block, endTypes := [], height := 0, unreachable := false },
                    { kind := .loop, endTypes := [], height := 0, unreachable := false },
                    { kind := .block, endTypes := [], height := 0, unreachable := false },
                    { kind := .func, endTypes := [.i32], height := 0, unreachable := false }] }
        matrixRefScalarInnerBody =
      .ok { vals := [],
            ctrls := [{ kind := .loop, endTypes := [], height := 0, unreachable := true },
                      { kind := .block, endTypes := [], height := 0, unreachable := false },
                      { kind := .loop, endTypes := [], height := 0, unreachable := false },
                      { kind := .block, endTypes := [], height := 0, unreachable := false },
                      { kind := .func, endTypes := [.i32], height := 0, unreachable := false }] } := by
    unfold matrixRefScalarInnerBody
    repeat (rw [valInstrs_step _ _ _ _ _ _ rfl])
    rfl
  have hInnerBlk :
      validateInstr matrixRefScalarFrameMod loc11
        { vals := [],
          ctrls := [{ kind := .loop, endTypes := [], height := 0, unreachable := false },
                    { kind := .block, endTypes := [], height := 0, unreachable := false },
                    { kind := .func, endTypes := [.i32], height := 0, unreachable := false }] }
        (.block .empty [.loop .empty matrixRefScalarInnerBody]) =
      .ok { vals := [],
            ctrls := [{ kind := .loop, endTypes := [], height := 0, unreachable := false },
                      { kind := .block, endTypes := [], height := 0, unreachable := false },
                      { kind := .func, endTypes := [.i32], height := 0, unreachable := false }] } := by
    simp only [validateInstr, validateInstrs, ValState.pushCtrl, BlockType.resultTypes,
               List.length_nil, bind, Except.bind, pure, Except.pure]
    rw [hInner]; rfl
  have hOuter :
      validateInstrs matrixRefScalarFrameMod loc11
        { vals := [],
          ctrls := [{ kind := .loop, endTypes := [], height := 0, unreachable := false },
                    { kind := .block, endTypes := [], height := 0, unreachable := false },
                    { kind := .func, endTypes := [.i32], height := 0, unreachable := false }] }
        matrixRefScalarOuterBody =
      .ok { vals := [],
            ctrls := [{ kind := .loop, endTypes := [], height := 0, unreachable := true },
                      { kind := .block, endTypes := [], height := 0, unreachable := false },
                      { kind := .func, endTypes := [.i32], height := 0, unreachable := false }] } := by
    unfold matrixRefScalarOuterBody
    repeat (first
      | rw [valInstrs_step _ _ _ _ _ _ hInnerBlk]
      | rw [valInstrs_step _ _ _ _ _ _ rfl])
    rfl
  have hOuterBlk :
      validateInstr matrixRefScalarFrameMod loc11
        { vals := [], ctrls := [{ kind := .func, endTypes := [.i32], height := 0, unreachable := false }] }
        (.block .empty [.loop .empty matrixRefScalarOuterBody]) =
      .ok { vals := [], ctrls := [{ kind := .func, endTypes := [.i32], height := 0, unreachable := false }] } := by
    simp only [validateInstr, validateInstrs, ValState.pushCtrl, BlockType.resultTypes,
               List.length_nil, bind, Except.bind, pure, Except.pure]
    rw [hOuter]; rfl
  have hfn : validateFunc matrixRefScalarFrameMod 0 matrixRefScalarFrameBody = .ok () := by
    unfold validateFunc
    have hty : matrixRefScalarFrameMod.types[0]? = some { params := [.i32, .i32], results := [.i32] } := rfl
    rw [hty]; dsimp only
    have hloc : expandLocalTypes [.i32, .i32] matrixRefScalarFrameBody.locals = .ok loc11 := rfl
    rw [hloc]
    simp only [bind, Except.bind, matrixRefScalarFrameBody]
    repeat (first
      | rw [valInstrs_step _ _ _ _ _ _ hOuterBlk]
      | rw [valInstrs_step _ _ _ _ _ _ rfl])
    rfl
  unfold validateModule matrixRefScalarFrameMod
  simp only [List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
             show ¬ (36 > 36) by decide, show ¬ (36 > MAX_WASM_PAGES) by decide,
             List.forIn_cons, List.forIn_nil, show ¬ (0 ≥ 1) by decide,
             validateFuncList, bind, Except.bind, pure, Except.pure]
  rfl

/-! ## 4. Memory, Array-11, and Execution Helpers -/

private theorem writeBytes_append (m : WasmMem) (base : Nat) (xs ys : List UInt8) :
    writeBytes m base (xs ++ ys) = writeBytes (writeBytes m base xs) (base + xs.length) ys := by
  induction xs generalizing m base with
  | nil => simp [writeBytes]
  | cons x rest ih =>
    simp only [List.cons_append, List.length_cons, writeBytes]
    rw [ih, show base + 1 + rest.length = base + (rest.length + 1) by omega]

theorem flatMap_encodeU32LE_length (xs : List (BitVec 32)) :
    (xs.flatMap encodeU32LE).length = 4 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.flatMap_cons, List.length_append, show (encodeU32LE x).length = 4 from rfl,
               List.length_cons, ih]; omega

private theorem loadBytesNat_4_eq (mem : WasmMem) (ea : Nat) (hfit : ea + 4 ≤ mem.bytes.size) :
    mem.loadBytesNat ea 4 =
      .ok ((mem.bytes.getD ea 0).toNat +
           (mem.bytes.getD (ea + 1) 0).toNat * 256 +
           (mem.bytes.getD (ea + 2) 0).toNat * 65536 +
           (mem.bytes.getD (ea + 3) 0).toNat * 16777216) := by
  unfold WasmMem.loadBytesNat; simp only [hfit, ↓reduceIte]
  unfold WasmMem.loadBytesNat.go; unfold WasmMem.loadBytesNat.go
  unfold WasmMem.loadBytesNat.go; unfold WasmMem.loadBytesNat.go
  unfold WasmMem.loadBytesNat.go
  simp only [Nat.add_zero]; congr 1; omega

theorem loadBytesNat_congr_pointwise (m1 m2 : WasmMem) (ea w : Nat)
    (h1 : ea + w ≤ m1.bytes.size) (hsz : m2.bytes.size = m1.bytes.size)
    (hpt : ∀ k, k < w → m1.bytes.getD (ea + k) 0 = m2.bytes.getD (ea + k) 0) :
    m1.loadBytesNat ea w = m2.loadBytesNat ea w := by
  unfold WasmMem.loadBytesNat
  have h2 : ea + w ≤ m2.bytes.size := by omega
  simp only [h1, h2, ↓reduceIte]; congr 1
  have hgo : ∀ (rem acc : Nat), rem ≤ w →
      WasmMem.loadBytesNat.go m1 ea rem acc = WasmMem.loadBytesNat.go m2 ea rem acc := by
    intro rem; induction rem with
    | zero => intro _ _; rfl
    | succ r' ih =>
      intro acc hle; unfold WasmMem.loadBytesNat.go
      rw [hpt r' (by omega)]; exact ih _ (by omega)
  exact hgo w 0 (Nat.le_refl w)

private theorem u8_ofNat_toNat_mod (n : Nat) : (UInt8.ofNat n).toNat = n % 256 := by
  change (BitVec.ofNat 8 n).toNat = n % 256
  simp [BitVec.toNat_ofNat]

private theorem load_u32_from_writeBytes (mem : WasmMem) (base : Nat) (x : BitVec 32)
    (hFit : base + 4 ≤ mem.bytes.size) :
    (writeBytes mem base (encodeU32LE x)).loadBytesNat base 4 = .ok x.toNat := by
  have hsz := writeBytes_size mem base (encodeU32LE x)
  rw [loadBytesNat_4_eq _ _ (by omega)]
  have hlen : (encodeU32LE x).length = 4 := rfl
  have h0 := writeBytes_getD_inside mem base (encodeU32LE x) 0 (by omega) (by omega)
  have h1 := writeBytes_getD_inside mem base (encodeU32LE x) 1 (by omega) (by omega)
  have h2 := writeBytes_getD_inside mem base (encodeU32LE x) 2 (by omega) (by omega)
  have h3 := writeBytes_getD_inside mem base (encodeU32LE x) 3 (by omega) (by omega)
  simp only [Nat.add_zero] at h0
  rw [h0, h1, h2, h3]
  have hlt : x.toNat < 2 ^ 32 := x.isLt
  have hb0 : ((encodeU32LE x).getD 0 0).toNat = x.toNat % 256 := by
    change (UInt8.ofNat (x.toNat % 256)).toNat = _; rw [u8_ofNat_toNat_mod]; omega
  have hb1 : ((encodeU32LE x).getD 1 0).toNat = (x.toNat / 256) % 256 := by
    change (UInt8.ofNat ((x.toNat / 256) % 256)).toNat = _; rw [u8_ofNat_toNat_mod]; omega
  have hb2 : ((encodeU32LE x).getD 2 0).toNat = (x.toNat / 65536) % 256 := by
    change (UInt8.ofNat ((x.toNat / 65536) % 256)).toNat = _; rw [u8_ofNat_toNat_mod]; omega
  have hb3 : ((encodeU32LE x).getD 3 0).toNat = (x.toNat / 16777216) % 256 := by
    change (UInt8.ofNat ((x.toNat / 16777216) % 256)).toNat = _; rw [u8_ofNat_toNat_mod]; omega
  rw [hb0, hb1, hb2, hb3]
  congr 1; omega

private theorem load_u32_from_flatMap (mem : WasmMem) (base : Nat) (xs : List (BitVec 32))
    (hFit : base + 4 * xs.length ≤ mem.bytes.size) :
    ∀ (k : Nat) (hk : k < xs.length),
      (writeBytes mem base (xs.flatMap encodeU32LE)).loadBytesNat (base + 4 * k) 4 =
        .ok (xs[k]'hk).toNat := by
  induction xs generalizing mem base with
  | nil => intro k hk; simp at hk
  | cons x rest ih =>
    intro k hk
    simp only [List.flatMap_cons, List.length_cons] at hFit ⊢
    rw [writeBytes_append]
    have hxlen : (encodeU32LE x).length = 4 := rfl
    have hsz1 : (writeBytes mem base (encodeU32LE x)).bytes.size = mem.bytes.size :=
      writeBytes_size _ _ _
    cases k with
    | zero =>
      simp only [Nat.mul_zero, Nat.add_zero, List.getElem_cons_zero]
      have hsz2 : (writeBytes (writeBytes mem base (encodeU32LE x)) (base + (encodeU32LE x).length) (rest.flatMap encodeU32LE)).bytes.size =
          (writeBytes mem base (encodeU32LE x)).bytes.size := writeBytes_size _ _ _
      rw [loadBytesNat_congr_pointwise _ (writeBytes mem base (encodeU32LE x)) base 4
            (by rw [hsz2, hsz1]; omega) hsz2.symm]
      · exact load_u32_from_writeBytes mem base x (by omega)
      · intro off hoff
        rw [hxlen]
        exact writeBytes_getD_outside _ _ _ _ (Or.inl (by omega))
    | succ k' =>
      simp only [List.getElem_cons_succ]
      have hk' : k' < rest.length := by simp only [List.length_cons] at hk; omega
      rw [hxlen, show base + 4 * (k' + 1) = (base + 4) + 4 * k' by omega]
      exact ih (writeBytes mem base (encodeU32LE x)) (base + 4) (by rw [hsz1]; omega) k' hk'

private theorem prepared_matrix_loads (initMem : WasmMem)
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
  have hm0EqIn : ∀ ea, ea + 4 ≤ 0x20A000 → m0.loadBytesNat ea 4 = mIn.loadBytesNat ea 4 := by
    intro ea hea
    rw [loadBytesNat_congr_pointwise m0 mIn ea 4 (by omega) (by omega)]
    intro k hk; exact writeBytes_getD_outside mIn 0x20A000 entropyBytes (ea + k) (Or.inl (by omega))
  -- Split `mIn` across the 4 concatenated pieces
  have hmInSplit :
      mIn =
        writeBytes
          (writeBytes
            (writeBytes
              (writeBytes mPre 0x002000 (encodeU32LE (BitVec.ofNat 32 avail.length)))
              0x002004 (avail.flatMap encodeU32LE))
            (0x002004 + 4 * avail.length) (encodeU32LE (BitVec.ofNat 32 req.length)))
          (0x002008 + 4 * avail.length) (req.flatMap encodeU32LE) := by
    dsimp only [mIn, inputBytes]
    rw [writeBytes_append, writeBytes_append, writeBytes_append]
    simp only [show (encodeU32LE (BitVec.ofNat 32 avail.length)).length = 4 from rfl,
               show (encodeU32LE (BitVec.ofNat 32 req.length)).length = 4 from rfl,
               flatMap_encodeU32LE_length, List.length_append]
    have h1 : 0x002000 + 4 = 0x002004 := rfl
    have h2 : 0x002000 + (4 + 4 * avail.length) = 0x002004 + 4 * avail.length := by omega
    have h3 : 0x002000 + (4 + 4 * avail.length + 4) = 0x002008 + 4 * avail.length := by omega
    rw [h1, h2, h3]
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
    · have h1 := load_u32_from_writeBytes mPre 0x002000 (BitVec.ofNat 32 avail.length) (by omega)
      simpa [mA, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show avail.length < 2 ^ 32 by omega)] using h1
    · intro k hk
      rw [writeBytes_getD_outside _ _ _ _ (Or.inl (by omega)),
          writeBytes_getD_outside _ _ _ _ (Or.inl (by omega)),
          writeBytes_getD_outside _ _ _ _ (Or.inl (by omega))]
  · rw [hm0EqIn _ (by omega), hInEq]
    rw [loadBytesNat_congr_pointwise _ mC (0x002004 + 4 * avail.length) 4
          (by rw [writeBytes_size, hmCSz]; omega) (by rw [hmCSz, writeBytes_size, hmCSz])]
    · have h1 := load_u32_from_writeBytes mB (0x002004 + 4 * avail.length)
        (BitVec.ofNat 32 req.length) (by omega)
      simpa [mC, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show req.length < 2 ^ 32 by omega)] using h1
    · intro k hk; exact writeBytes_getD_outside _ _ _ _ (Or.inl (by omega))
  · intro h hh
    rw [hm0EqIn _ (by omega), hInEq]
    rw [loadBytesNat_congr_pointwise _ mB (0x002004 + 4 * h) 4
          (by rw [writeBytes_size, hmCSz]; omega) (by rw [hmBSz, writeBytes_size, hmCSz])]
    · exact load_u32_from_flatMap mA 0x002004 avail (by omega) h hh
    · intro k hk
      rw [writeBytes_getD_outside _ _ _ _ (Or.inl (by omega)),
          writeBytes_getD_outside _ _ _ _ (Or.inl (by omega))]
  · intro j hj
    rw [hm0EqIn _ (by omega), hInEq]
    exact load_u32_from_flatMap mC (0x002008 + 4 * avail.length) req (by omega) j hj

private theorem setIfInBounds_getD_eq (a : Array UInt8) (i : Nat) (v : UInt8) (hi : i < a.size) :
    (a.set! i v).getD i 0 = v := by
  simp [Array.getD, hi]

private theorem setIfInBounds_getD_ne (a : Array UInt8) (i j : Nat) (v : UInt8) (hne : i ≠ j) :
    (a.set! i v).getD j 0 = a.getD j 0 := by
  by_cases hj : j < a.size
  · simp [Array.getD, hj, hne]
  · simp [Array.getD, hj]

private theorem storeBytesNat_4_u32_readBytes (mem : WasmMem) (base : Nat) (x : BitVec 32)
    (hFit : base + 4 ≤ mem.bytes.size) :
    ∃ mem',
      mem.storeBytesNat base 4 x.toNat = .ok mem' ∧
      mem'.bytes.size = mem.bytes.size ∧
      readBytes mem' base 4 = encodeU32LE x ∧
      (∀ addr, addr < base ∨ base + 4 ≤ addr → mem'.bytes.getD addr 0 = mem.bytes.getD addr 0) := by
  unfold WasmMem.storeBytesNat
  simp only [hFit, ↓reduceIte]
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
    unfold WasmMem.storeBytesNat.go; simp only [show ¬ ((4 : Nat) < 4) by decide, ↓reduceIte]
    rfl
  refine ⟨{ mem with bytes := a3 }, by rw [hGo], hs3, ?_, ?_⟩
  · change [a3.getD base 0, a3.getD (base + 1) 0, a3.getD (base + 1 + 1) 0, a3.getD (base + 1 + 1 + 1) 0] =
      encodeU32LE x
    rw [show base + 1 + 1 = base + 2 by omega, show base + 2 + 1 = base + 3 by omega]
    have hg0 : a3.getD base 0 = UInt8.ofNat (x.toNat % 256) := by
      rw [setIfInBounds_getD_ne _ _ _ _ (by omega), setIfInBounds_getD_ne _ _ _ _ (by omega),
          setIfInBounds_getD_ne _ _ _ _ (by omega), setIfInBounds_getD_eq _ _ _ (by omega)]
    have hg1 : a3.getD (base + 1) 0 = UInt8.ofNat ((x.toNat / 256) % 256) := by
      rw [setIfInBounds_getD_ne _ _ _ _ (by omega), setIfInBounds_getD_ne _ _ _ _ (by omega),
          setIfInBounds_getD_eq _ _ _ (by omega)]
    have hg2 : a3.getD (base + 2) 0 = UInt8.ofNat ((x.toNat / 256 / 256) % 256) := by
      rw [setIfInBounds_getD_ne _ _ _ _ (by omega), setIfInBounds_getD_eq _ _ _ (by omega)]
    have hg3 : a3.getD (base + 3) 0 = UInt8.ofNat ((x.toNat / 256 / 256 / 256) % 256) :=
      setIfInBounds_getD_eq _ _ _ (by omega)
    rw [hg0, hg1, hg2, hg3]
    unfold encodeU32LE
    simp only [show x.toNat / 256 / 256 = x.toNat / 65536 by omega,
               show x.toNat / 65536 / 256 = x.toNat / 16777216 by omega]
  · intro addr hOut
    change a3.getD addr 0 = mem.bytes.getD addr 0
    rw [setIfInBounds_getD_ne _ _ _ _ (by omega), setIfInBounds_getD_ne _ _ _ _ (by omega),
        setIfInBounds_getD_ne _ _ _ _ (by omega), setIfInBounds_getD_ne _ _ _ _ (by omega)]

private theorem storeBytesNat_1_byte (mem : WasmMem) (addr : Nat) (b : UInt8)
    (hFit : addr + 1 ≤ mem.bytes.size) :
    ∃ mem',
      mem.storeBytesNat addr 1 b.toNat = .ok mem' ∧
      mem'.bytes.size = mem.bytes.size ∧
      mem'.bytes.getD addr 0 = b ∧
      (∀ p, p ≠ addr → mem'.bytes.getD p 0 = mem.bytes.getD p 0) := by
  unfold WasmMem.storeBytesNat
  simp only [hFit, ↓reduceIte]
  let a1 := mem.bytes.set! addr (UInt8.ofNat (b.toNat % 256))
  have hGo : WasmMem.storeBytesNat.go addr 1 0 b.toNat mem.bytes = a1 := by
    unfold WasmMem.storeBytesNat.go; simp only [show (0 : Nat) < 1 by decide, ↓reduceIte, Nat.add_zero]
    unfold WasmMem.storeBytesNat.go; simp only [show ¬ ((1 : Nat) < 1) by decide, ↓reduceIte]; rfl
  refine ⟨{ mem with bytes := a1 }, by rw [hGo], Array.size_setIfInBounds, ?_, ?_⟩
  · change a1.getD addr 0 = b
    rw [setIfInBounds_getD_eq _ _ _ (by omega)]
    have hlt : b.toNat < 256 := b.toBitVec.isLt
    rw [Nat.mod_eq_of_lt hlt]; exact UInt8.ofNat_toNat
  · intro p hp
    change a1.getD p 0 = mem.bytes.getD p 0
    exact setIfInBounds_getD_ne _ _ _ _ (Ne.symm hp)

private theorem readBytes_append_split (mem : WasmMem) (base n m : Nat) :
    readBytes mem base (n + m) = readBytes mem base n ++ readBytes mem (base + n) m := by
  induction n generalizing base with
  | zero => simp [readBytes]
  | succ k ih =>
    rw [show k + 1 + m = (k + m) + 1 by omega]
    simp only [readBytes, List.cons_append]
    congr 1
    rw [ih (base + 1), show base + 1 + k = base + (k + 1) by omega]

private theorem readBytes_eq_of_pointwise (m1 m2 : WasmMem) (base n : Nat)
    (h : ∀ k, k < n → m1.bytes.getD (base + k) 0 = m2.bytes.getD (base + k) 0) :
    readBytes m1 base n = readBytes m2 base n := by
  induction n generalizing base with
  | zero => rfl
  | succ k ih =>
    simp only [readBytes]
    congr 1
    · simpa using h 0 (by omega)
    · exact ih (base + 1) (fun j hj => by
        have := h (j + 1) (by omega)
        rwa [show base + (j + 1) = (base + 1) + j by omega] at this)

private theorem readBytes_eq_of_getD_list (mem : WasmMem) (base : Nat) (xs : List UInt8)
    (h : ∀ (j : Nat) (hj : j < xs.length), mem.bytes.getD (base + j) 0 = xs[j]'hj) :
    readBytes mem base xs.length = xs := by
  induction xs generalizing base with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.length_cons, readBytes]
    congr 1
    · simpa using h 0 (Nat.zero_lt_succ rest.length)
    · exact ih (base + 1) (fun j hj => by
        have := h (j + 1) (Nat.succ_lt_succ hj)
        rwa [show base + (j + 1) = (base + 1) + j by omega] at this)

-- Array-11 lookup/update helpers
private theorem arr11_size (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Val) :
    (#[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10] : Array Val).size = 11 := rfl
private theorem arr11_get0 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Val) : (#[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10])[0]? = some a0 := rfl
private theorem arr11_get1 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Val) : (#[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10])[1]? = some a1 := rfl
private theorem arr11_get2 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Val) : (#[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10])[2]? = some a2 := rfl
private theorem arr11_get3 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Val) : (#[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10])[3]? = some a3 := rfl
private theorem arr11_get4 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Val) : (#[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10])[4]? = some a4 := rfl
private theorem arr11_get5 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Val) : (#[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10])[5]? = some a5 := rfl
private theorem arr11_get6 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Val) : (#[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10])[6]? = some a6 := rfl
private theorem arr11_get7 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Val) : (#[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10])[7]? = some a7 := rfl
private theorem arr11_get8 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Val) : (#[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10])[8]? = some a8 := rfl
private theorem arr11_get9 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Val) : (#[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10])[9]? = some a9 := rfl
private theorem arr11_get10 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Val) : (#[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10])[10]? = some a10 := rfl

private theorem arr11_set0 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 v : Val) : (#[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10]).set! 0 v = #[v, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10] := rfl
private theorem arr11_set1 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 v : Val) : (#[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10]).set! 1 v = #[a0, v, a2, a3, a4, a5, a6, a7, a8, a9, a10] := rfl
private theorem arr11_set2 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 v : Val) : (#[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10]).set! 2 v = #[a0, a1, v, a3, a4, a5, a6, a7, a8, a9, a10] := rfl
private theorem arr11_set3 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 v : Val) : (#[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10]).set! 3 v = #[a0, a1, a2, v, a4, a5, a6, a7, a8, a9, a10] := rfl
private theorem arr11_set4 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 v : Val) : (#[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10]).set! 4 v = #[a0, a1, a2, a3, v, a5, a6, a7, a8, a9, a10] := rfl
private theorem arr11_set5 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 v : Val) : (#[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10]).set! 5 v = #[a0, a1, a2, a3, a4, v, a6, a7, a8, a9, a10] := rfl
private theorem arr11_set6 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 v : Val) : (#[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10]).set! 6 v = #[a0, a1, a2, a3, a4, a5, v, a7, a8, a9, a10] := rfl
private theorem arr11_set7 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 v : Val) : (#[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10]).set! 7 v = #[a0, a1, a2, a3, a4, a5, a6, v, a8, a9, a10] := rfl
private theorem arr11_set8 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 v : Val) : (#[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10]).set! 8 v = #[a0, a1, a2, a3, a4, a5, a6, a7, v, a9, a10] := rfl
private theorem arr11_set9 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 v : Val) : (#[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10]).set! 9 v = #[a0, a1, a2, a3, a4, a5, a6, a7, a8, v, a10] := rfl
private theorem arr11_set10 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 v : Val) : (#[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10]).set! 10 v = #[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, v] := rfl

private theorem bv32_add_small (a b : Nat) (h : a + b < 2 ^ 32) :
    BitVec.ofNat 32 a + BitVec.ofNat 32 b = BitVec.ofNat 32 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show a < 2 ^ 32 by omega),
        Nat.mod_eq_of_lt (show b < 2 ^ 32 by omega), Nat.mod_eq_of_lt h]

private theorem bv32_mul_small (a b : Nat) (h : a * b < 2 ^ 32) :
    BitVec.ofNat 32 a * BitVec.ofNat 32 b = BitVec.ofNat 32 (a * b) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem bv32_shl2_small (k : Nat) (hk : 4 * k < 2 ^ 32) :
    (BitVec.ofNat 32 k).shiftLeft ((2#32 : BitVec 32).toNat % 32) = BitVec.ofNat 32 (4 * k) := by
  apply BitVec.eq_of_toNat_eq
  change (BitVec.ofNat 32 k <<< 2).toNat = (BitVec.ofNat 32 (4 * k)).toNat
  simp [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show k < 2 ^ 32 by omega),
        Nat.mod_eq_of_lt hk, Nat.shiftLeft_eq]
  omega

private theorem bv32_zero_bne_zero : ((0#32 : BitVec 32) != 0#32) = false := rfl

private theorem maskBv32_eq_scalarMaskByte (avail req : BitVec 32) :
    (if (req &&& avail) == req then (1#32 : BitVec 32) else 0#32).toNat =
      (scalarMaskByte avail req).toNat := by
  unfold scalarMaskByte
  cases ((req &&& avail) == req) <;> rfl

/-! ## 5. Step-Relation Execution Proofs (Inner Loop, Outer Loop, Full `handle_frame`) -/

private theorem runWasmObsAux_succ (m : WasmModule) (fuel : Nat) (st : ExecState) (obs : List WasmObsEvent) :
    runWasmObsAux m (fuel + 1) st obs =
      match stepWasmObs m st with
      | .cont st' evs => runWasmObsAux m fuel st' (evs.reverse ++ obs)
      | .halt vs mem cost evs => .ok vs mem cost (evs.reverse ++ obs).reverse
      | .trap msg mem cost evs => .trap msg mem cost (evs.reverse ++ obs).reverse := rfl

/-- Inner `j`-loop invariant: for fixed `h < avail.length`, starting from `j ≤ req.length`,
    executes `26 * (req.length - j) + 4` steps, writes `scalarMaskByte avail[h] req[k]`
    into `rowOut + k` for `j ≤ k < req.length`, preserves all other memory bytes, and
    returns control to the enclosing outer loop label. -/
private theorem scalar_inner_loop_ind
    (req : List (BitVec 32)) (availH : BitVec 32)
    (H J h rowOut reqPtr : Nat)
    (hJ : J = req.length) (hJle : J ≤ 8) (_hHle : H ≤ 8)
    (hRowBound : 0x104004 ≤ rowOut ∧ rowOut + J ≤ 0x104044)
    (hReqPtrBound : reqPtr + 4 * J ≤ 0x002100)
    (outLoopFr outBlkFr fnFr : LabelFrame)
    (rem j : Nat) (hjEq : j + rem = J) :
    ∀ (mem : WasmMem),
      mem.bytes.size = 2359296 →
      (∀ (k : Nat) (hk : k < req.length),
        mem.loadBytesNat (reqPtr + 4 * k) 4 = .ok (req[k]'hk).toNat) →
      ∀ (v7 v9 : BitVec 32) (cost : WasmCostVec) (obs : List WasmObsEvent),
      ∃ (mem' : WasmMem) (v7' v9' : BitVec 32) (obs' : List WasmObsEvent),
        mem'.bytes.size = 2359296 ∧
        (∀ (k : Nat) (hk : k < req.length), j ≤ k →
          mem'.bytes.getD (rowOut + k) 0 = scalarMaskByte availH (req[k]'hk)) ∧
        (∀ p, p < rowOut + j ∨ rowOut + J ≤ p →
          mem'.bytes.getD p 0 = mem.bytes.getD p 0) ∧
        (∀ fuel,
          runWasmObsAux matrixRefScalarFrameMod (26 * rem + 4 + fuel)
            { mem := mem, cost := cost,
              frames := [{ locals := #[.i32 0x002004#32, .i32 (BitVec.ofNat 32 reqPtr),
                                       .i32 (BitVec.ofNat 32 H), .i32 (BitVec.ofNat 32 J),
                                       .i32 (BitVec.ofNat 32 h), .i32 (BitVec.ofNat 32 j),
                                       .i32 availH, .i32 v7, .i32 (BitVec.ofNat 32 rowOut),
                                       .i32 v9, .i32 (BitVec.ofNat 32 (H * J))],
                           resultArity := 1,
                           labels := [{ kind := .loop matrixRefScalarInnerBody, arity := 0, resultArity := 0,
                                        vals := [], rest := matrixRefScalarInnerBody },
                                      { kind := .block, arity := 0, resultArity := 0, vals := [], rest := [] },
                                      outLoopFr, outBlkFr, fnFr] }] } obs =
          runWasmObsAux matrixRefScalarFrameMod fuel
            { mem := mem',
              cost := { alu := cost.alu + 22 * rem + 3
                        mem := cost.mem + 2 * rem
                        branch := cost.branch + 2 * rem + 1
                        mulDiv := cost.mulDiv
                        call := cost.call },
              frames := [{ locals := #[.i32 0x002004#32, .i32 (BitVec.ofNat 32 reqPtr),
                                       .i32 (BitVec.ofNat 32 H), .i32 (BitVec.ofNat 32 J),
                                       .i32 (BitVec.ofNat 32 h), .i32 (BitVec.ofNat 32 J),
                                       .i32 availH, .i32 v7', .i32 (BitVec.ofNat 32 rowOut),
                                       .i32 v9', .i32 (BitVec.ofNat 32 (H * J))],
                           resultArity := 1,
                           labels := [outLoopFr, outBlkFr, fnFr] }] } obs') := by
  induction rem generalizing j with
  | zero =>
    intro mem hSz _ v7 v9 cost obs
    have hjEqJ : j = J := by omega
    subst j
    refine ⟨mem, v7, v9, WasmObsEvent.br 1 :: WasmObsEvent.branch true :: obs, hSz, fun k hk hge => by omega,
            fun _ _ => rfl, fun fuel => ?_⟩
    have hgeTrue : decide ((BitVec.ofNat 32 J).toNat ≥ (BitVec.ofNat 32 J).toNat) = true := by simp
    rw [show 26 * 0 + 4 + fuel = fuel + 1 + 1 + 1 + 1 by omega]
    unfold matrixRefScalarInnerBody
    rw [runWasmObsAux_succ]; simp only [stepWasmObs, arr11_get5, updateTopLabel]
    rw [runWasmObsAux_succ]; simp only [stepWasmObs, arr11_get3, updateTopLabel]
    rw [runWasmObsAux_succ]; simp only [stepWasmObs, updateTopLabel, boolToI32, hgeTrue, ↓reduceIte]
    rw [runWasmObsAux_succ]; simp only [stepWasmObs, show ((1#32 : BitVec 32) != 0#32) = true from rfl,
                                        ↓reduceIte, execBranch, List.getElem?_cons_succ, List.getElem?_cons_zero,
                                        List.drop_succ_cons, List.drop_zero, List.length_nil, Nat.not_lt_zero,
                                        List.take_zero, List.nil_append, List.reverse_cons, List.reverse_nil,
                                        List.cons_append]
    have hCEq : (((cost.add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { branch := 1 } =
        { alu := cost.alu + 22 * 0 + 3, mem := cost.mem + 2 * 0, branch := cost.branch + 2 * 0 + 1,
          mulDiv := cost.mulDiv, call := cost.call } := by
      simp only [WasmCostVec.add]; congr 1 <;> omega
    rw [hCEq]
  | succ rem' ih =>
    intro mem hSz hLoadReq v7 v9 cost obs
    have hjLt : j < req.length := by omega
    have hgeFalse : decide ((BitVec.ofNat 32 j).toNat ≥ (BitVec.ofNat 32 J).toNat) = false := by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show j < 2 ^ 32 by omega),
            Nat.mod_eq_of_lt (show J < 2 ^ 32 by omega)]
      omega
    have hshl := bv32_shl2_small j (by omega)
    have hReqEa : (BitVec.ofNat 32 reqPtr + BitVec.ofNat 32 (4 * j)).toNat + 0 = reqPtr + 4 * j := by
      rw [bv32_add_small reqPtr (4 * j) (by omega), Nat.add_zero]
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show reqPtr + 4 * j < 2 ^ 32 by omega)]
    have hOutEa : (BitVec.ofNat 32 rowOut + BitVec.ofNat 32 j).toNat + 0 = rowOut + j := by
      rw [bv32_add_small rowOut j (by omega), Nat.add_zero]
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show rowOut + j < 2 ^ 32 by omega)]
    have hJ1 : BitVec.ofNat 32 j + (1#32 : BitVec 32) = BitVec.ofNat 32 (j + 1) :=
      bv32_add_small j 1 (by omega)
    have hLd : mem.loadBytesNat (reqPtr + 4 * j) 4 = .ok (req[j]'hjLt).toNat := hLoadReq j hjLt
    let reqJ := req[j]'hjLt
    let mVal : BitVec 32 := if (reqJ &&& availH) == reqJ then 1#32 else 0#32
    have hBoolM : boolToI32 (((req[j]'hjLt) &&& availH) == (req[j]'hjLt)) = .i32 mVal := rfl
    have hReqNat : BitVec.ofNat 32 (req[j]'hjLt).toNat = req[j]'hjLt :=
      BitVec.eq_of_toNat_eq (by simp)
    have hStore := storeBytesNat_1_byte mem (rowOut + j) (scalarMaskByte availH reqJ) (by omega)
    rcases hStore with ⟨mem1, hStoreOk, hMem1Sz, hMem1At, hMem1Out⟩
    have hStoreM : mem.storeBytesNat (rowOut + j) 1 mVal.toNat = .ok mem1 := by
      rw [show mVal.toNat = (scalarMaskByte availH reqJ).toNat from maskBv32_eq_scalarMaskByte availH reqJ]
      exact hStoreOk
    have hLoadReq1 : ∀ (k : Nat) (hk : k < req.length),
        mem1.loadBytesNat (reqPtr + 4 * k) 4 = .ok (req[k]'hk).toNat := by
      intro k hk
      rw [loadBytesNat_congr_pointwise mem1 mem _ 4 (by omega) (by omega)]
      · exact hLoadReq k hk
      · intro off hoff; exact hMem1Out _ (by omega)
    let cost1 : WasmCostVec :=
      { alu := cost.alu + 22, mem := cost.mem + 2, branch := cost.branch + 2,
        mulDiv := cost.mulDiv, call := cost.call }
    let obs1 : List WasmObsEvent :=
      WasmObsEvent.br 0 ::
      WasmObsEvent.memStore (rowOut + j) 1 ::
      WasmObsEvent.memLoad (reqPtr + 4 * j) 4 ::
      WasmObsEvent.branch false :: obs
    obtain ⟨mem', v7', v9', obs', hMem'Sz, hMem'Cells, hMem'Out, hRunRest⟩ :=
      ih (j + 1) (by omega) mem1 (by rw [hMem1Sz, hSz]) hLoadReq1 reqJ mVal cost1 obs1
    refine ⟨mem', v7', v9', obs', hMem'Sz, ?_, ?_, fun fuel => ?_⟩
    · intro k hk hjk
      by_cases hkeq : k = j
      · subst hkeq
        rw [hMem'Out (rowOut + k) (Or.inl (by omega)), hMem1At]
      · exact hMem'Cells k hk (by omega)
    · intro p hp
      rw [hMem'Out p (by rcases hp with h1 | h2; exact Or.inl (by omega); exact Or.inr h2)]
      exact hMem1Out p (by omega)
    · have hSplit : 26 * (rem' + 1) + 4 + fuel =
          (26 * rem' + 4 + fuel) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 +
          1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 := by omega
      rw [hSplit]
      unfold matrixRefScalarInnerBody
      rw [runWasmObsAux_succ]; simp only [stepWasmObs, arr11_get5, updateTopLabel]
      rw [runWasmObsAux_succ]; simp only [stepWasmObs, arr11_get3, updateTopLabel]
      rw [runWasmObsAux_succ]; simp only [stepWasmObs, updateTopLabel, boolToI32, hgeFalse, Bool.false_eq_true, ↓reduceIte]
      rw [runWasmObsAux_succ]; simp only [stepWasmObs, bv32_zero_bne_zero, Bool.false_eq_true, ↓reduceIte, updateTopLabel]
      rw [runWasmObsAux_succ]; simp only [stepWasmObs, arr11_get1, updateTopLabel]
      rw [runWasmObsAux_succ]; simp only [stepWasmObs, arr11_get5, updateTopLabel]
      rw [runWasmObsAux_succ]; simp only [stepWasmObs, updateTopLabel]
      rw [runWasmObsAux_succ]; simp only [stepWasmObs, updateTopLabel, hshl]
      rw [runWasmObsAux_succ]; simp only [stepWasmObs, updateTopLabel]
      rw [runWasmObsAux_succ]; simp only [stepWasmObs, execLoad, hReqEa, hLd, hReqNat, updateTopLabel]
      rw [runWasmObsAux_succ]; simp only [stepWasmObs, arr11_size, show (7 : Nat) < 11 by decide, ↓reduceIte, arr11_set7]
      rw [runWasmObsAux_succ]; simp only [stepWasmObs, arr11_get6, updateTopLabel]
      rw [runWasmObsAux_succ]; simp only [stepWasmObs, updateTopLabel]
      rw [runWasmObsAux_succ]; simp only [stepWasmObs, arr11_get7, updateTopLabel]
      rw [runWasmObsAux_succ]; simp only [stepWasmObs, updateTopLabel, hBoolM]
      rw [runWasmObsAux_succ]; simp only [stepWasmObs, arr11_size, show (9 : Nat) < 11 by decide, ↓reduceIte, arr11_set9]
      rw [runWasmObsAux_succ]; simp only [stepWasmObs, arr11_get8, updateTopLabel]
      rw [runWasmObsAux_succ]; simp only [stepWasmObs, arr11_get5, updateTopLabel]
      rw [runWasmObsAux_succ]; simp only [stepWasmObs, updateTopLabel]
      rw [runWasmObsAux_succ]; simp only [stepWasmObs, arr11_get9, updateTopLabel]
      rw [runWasmObsAux_succ]; simp only [stepWasmObs, execStore32, hOutEa, hStoreM, updateTopLabel]
      rw [runWasmObsAux_succ]; simp only [stepWasmObs, arr11_get5, updateTopLabel]
      rw [runWasmObsAux_succ]; simp only [stepWasmObs, updateTopLabel]
      rw [runWasmObsAux_succ]; simp only [stepWasmObs, updateTopLabel, hJ1]
      rw [runWasmObsAux_succ]; simp only [stepWasmObs, arr11_size, show (5 : Nat) < 11 by decide, ↓reduceIte, arr11_set5]
      rw [runWasmObsAux_succ]; simp only [stepWasmObs, execBranch, List.getElem?_cons_zero,
                                          List.length_nil, Nat.not_lt_zero, ↓reduceIte,
                                          List.take_zero, List.nil_append]
      have hCostEq :
          (((((((((((((((((((((((((cost.add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add
            { branch := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add
            { alu := 1 }).add { mem := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add
            { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add
            { alu := 1 }).add { alu := 1 }).add { mem := 1 }).add { alu := 1 }).add { alu := 1 }).add
            { alu := 1 }).add { alu := 1 }).add { branch := 1 } = cost1 := by
        simp only [WasmCostVec.add, cost1]; congr 1 <;> omega
      have hCostFin :
          ({ alu := cost1.alu + 22 * rem' + 3, mem := cost1.mem + 2 * rem',
             branch := cost1.branch + 2 * rem' + 1, mulDiv := cost1.mulDiv, call := cost1.call } : WasmCostVec) =
          { alu := cost.alu + 22 * (rem' + 1) + 3, mem := cost.mem + 2 * (rem' + 1),
            branch := cost.branch + 2 * (rem' + 1) + 1, mulDiv := cost.mulDiv, call := cost.call } := by
        simp only [cost1]; congr 1 <;> omega
      rw [hCostEq]
      simp only [List.reverse_nil, List.nil_append, List.reverse_cons, List.cons_append]
      rw [← hCostFin]
      exact hRunRest fuel

/-- Outer `h`-loop invariant: executes `(26 * J + 28) * (H - h) + 4` steps, writes
    `scalarMaskByte avail[r] req[c]` at `0x104004 + r * J + c` for all `h ≤ r < H, 0 ≤ c < J`,
    and leaves all bytes outside `[0x104004 + h * J, 0x104004 + H * J)` untouched. -/
private theorem scalar_outer_loop_ind
    (avail req : List (BitVec 32))
    (H J reqPtr : Nat)
    (hH : H = avail.length) (hJ : J = req.length) (hHle : H ≤ 8) (hJle : J ≤ 8)
    (hReqPtrBound : reqPtr + 4 * J ≤ 0x002100)
    (fnFr : LabelFrame)
    (rem h : Nat) (hhEq : h + rem = H) :
    ∀ (mem : WasmMem),
      mem.bytes.size = 2359296 →
      (∀ (r : Nat) (hr : r < avail.length),
        mem.loadBytesNat (0x002004 + 4 * r) 4 = .ok (avail[r]'hr).toNat) →
      (∀ (k : Nat) (hk : k < req.length),
        mem.loadBytesNat (reqPtr + 4 * k) 4 = .ok (req[k]'hk).toNat) →
      ∀ (v5 v6 v7 v9 : BitVec 32) (cost : WasmCostVec) (obs : List WasmObsEvent),
      ∃ (mem' : WasmMem) (v5' v6' v7' v9' : BitVec 32) (obs' : List WasmObsEvent),
        mem'.bytes.size = 2359296 ∧
        (∀ (r : Nat) (hr : r < avail.length) (c : Nat) (hc : c < req.length), h ≤ r →
          mem'.bytes.getD (0x104004 + r * J + c) 0 = scalarMaskByte (avail[r]'hr) (req[c]'hc)) ∧
        (∀ p, p < 0x104004 + h * J ∨ 0x104004 + H * J ≤ p →
          mem'.bytes.getD p 0 = mem.bytes.getD p 0) ∧
        (∀ fuel,
          runWasmObsAux matrixRefScalarFrameMod ((26 * J + 28) * rem + 4 + fuel)
            { mem := mem, cost := cost,
              frames := [{ locals := #[.i32 0x002004#32, .i32 (BitVec.ofNat 32 reqPtr),
                                       .i32 (BitVec.ofNat 32 H), .i32 (BitVec.ofNat 32 J),
                                       .i32 (BitVec.ofNat 32 h), .i32 v5, .i32 v6, .i32 v7,
                                       .i32 (BitVec.ofNat 32 (0x104004 + h * J)),
                                       .i32 v9, .i32 (BitVec.ofNat 32 (H * J))],
                           resultArity := 1,
                           labels := [{ kind := .loop matrixRefScalarOuterBody, arity := 0, resultArity := 0,
                                        vals := [], rest := matrixRefScalarOuterBody },
                                      { kind := .block, arity := 0, resultArity := 0, vals := [], rest := [] },
                                      fnFr] }] } obs =
          runWasmObsAux matrixRefScalarFrameMod fuel
            { mem := mem',
              cost := { alu := cost.alu + (22 * J + 22) * rem + 3
                        mem := cost.mem + (2 * J + 1) * rem
                        branch := cost.branch + (2 * J + 5) * rem + 1
                        mulDiv := cost.mulDiv
                        call := cost.call },
              frames := [{ locals := #[.i32 0x002004#32, .i32 (BitVec.ofNat 32 reqPtr),
                                       .i32 (BitVec.ofNat 32 H), .i32 (BitVec.ofNat 32 J),
                                       .i32 (BitVec.ofNat 32 H), .i32 v5', .i32 v6', .i32 v7',
                                       .i32 (BitVec.ofNat 32 (0x104004 + H * J)),
                                       .i32 v9', .i32 (BitVec.ofNat 32 (H * J))],
                           resultArity := 1,
                           labels := [fnFr] }] } obs') := by
  induction rem generalizing h with
  | zero =>
    intro mem hSz _ _ v5 v6 v7 v9 cost obs
    have hhEqH : h = H := by omega
    subst h
    refine ⟨mem, v5, v6, v7, v9, WasmObsEvent.br 1 :: WasmObsEvent.branch true :: obs, hSz, fun r hr _ _ hge => by omega,
            fun _ _ => rfl, fun fuel => ?_⟩
    have hgeTrue : decide ((BitVec.ofNat 32 H).toNat ≥ (BitVec.ofNat 32 H).toNat) = true := by simp
    rw [show (26 * J + 28) * 0 + 4 + fuel = fuel + 1 + 1 + 1 + 1 by omega]
    unfold matrixRefScalarOuterBody
    rw [runWasmObsAux_succ]; simp only [stepWasmObs, arr11_get4, updateTopLabel]
    rw [runWasmObsAux_succ]; simp only [stepWasmObs, arr11_get2, updateTopLabel]
    rw [runWasmObsAux_succ]; simp only [stepWasmObs, updateTopLabel, boolToI32, hgeTrue, ↓reduceIte]
    rw [runWasmObsAux_succ]; simp only [stepWasmObs, show ((1#32 : BitVec 32) != 0#32) = true from rfl,
                                        ↓reduceIte, execBranch, List.getElem?_cons_succ, List.getElem?_cons_zero,
                                        List.drop_succ_cons, List.drop_zero, List.length_nil, Nat.not_lt_zero,
                                        List.take_zero, List.nil_append, List.reverse_cons, List.reverse_nil,
                                        List.cons_append]
    have hCEq : (((cost.add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { branch := 1 } =
        { alu := cost.alu + (22 * J + 22) * 0 + 3, mem := cost.mem + (2 * J + 1) * 0,
          branch := cost.branch + (2 * J + 5) * 0 + 1, mulDiv := cost.mulDiv, call := cost.call } := by
      simp only [WasmCostVec.add]; congr 1 <;> omega
    rw [hCEq]
  | succ rem' ih =>
    intro mem hSz hLoadAvail hLoadReq v5 v6 v7 v9 cost obs
    have hhLt : h < avail.length := by omega
    have hgeFalse : decide ((BitVec.ofNat 32 h).toNat ≥ (BitVec.ofNat 32 H).toNat) = false := by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show h < 2 ^ 32 by omega),
            Nat.mod_eq_of_lt (show H < 2 ^ 32 by omega)]
      omega
    have hshl := bv32_shl2_small h (by omega)
    have hAvEa : ((0x002004#32 : BitVec 32) + BitVec.ofNat 32 (4 * h)).toNat + 0 = 0x002004 + 4 * h := by
      change (BitVec.ofNat 32 0x002004 + BitVec.ofNat 32 (4 * h)).toNat + 0 = 0x002004 + 4 * h
      rw [bv32_add_small 0x002004 (4 * h) (by omega), Nat.add_zero]
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 0x002004 + 4 * h < 2 ^ 32 by omega)]
    have hLdAv : mem.loadBytesNat (0x002004 + 4 * h) 4 = .ok (avail[h]'hhLt).toNat := hLoadAvail h hhLt
    let avH := avail[h]'hhLt
    have hAvNat : BitVec.ofNat 32 (avail[h]'hhLt).toNat = avail[h]'hhLt :=
      BitVec.eq_of_toNat_eq (by simp)
    have hRowMax : (h + 1) * J ≤ 64 := by
      have : (h + 1) * J ≤ H * J := Nat.mul_le_mul_right J (by omega)
      have : H * J ≤ 64 := Nat.mul_le_mul hHle hJle
      omega
    have hRowBound : 0x104004 ≤ 0x104004 + h * J ∧ 0x104004 + h * J + J ≤ 0x104044 := by
      rw [Nat.add_mul, Nat.one_mul] at hRowMax; omega
    let outContFr : LabelFrame :=
      { kind := .loop matrixRefScalarOuterBody, arity := 0, resultArity := 0, vals := [],
        rest := [.local_get 8, .local_get 3, .i32_add, .local_set 8,
                 .local_get 4, .i32_const 1#32, .i32_add, .local_set 4, .br 0] }
    let outBlkFr : LabelFrame := { kind := .block, arity := 0, resultArity := 0, vals := [], rest := [] }
    let costPre : WasmCostVec :=
      { alu := cost.alu + 11, mem := cost.mem + 1, branch := cost.branch + 3,
        mulDiv := cost.mulDiv, call := cost.call }
    let obsPre : List WasmObsEvent :=
      WasmObsEvent.memLoad (0x002004 + 4 * h) 4 :: WasmObsEvent.branch false :: obs
    obtain ⟨mem1, v7_1, v9_1, obs1, hMem1Sz, hMem1Row, hMem1Out, hRunInner⟩ :=
      scalar_inner_loop_ind req avH H J h (0x104004 + h * J) reqPtr hJ hJle hHle
        hRowBound hReqPtrBound outContFr outBlkFr fnFr J 0 (by omega)
        mem hSz hLoadReq v7 v9 costPre obsPre
    have hLoadAvail1 : ∀ (r : Nat) (hr : r < avail.length),
        mem1.loadBytesNat (0x002004 + 4 * r) 4 = .ok (avail[r]'hr).toNat := by
      intro r hr
      rw [loadBytesNat_congr_pointwise mem1 mem _ 4 (by omega) (by omega)]
      · exact hLoadAvail r hr
      · intro off hoff; exact hMem1Out _ (Or.inl (by omega))
    have hLoadReq1 : ∀ (k : Nat) (hk : k < req.length),
        mem1.loadBytesNat (reqPtr + 4 * k) 4 = .ok (req[k]'hk).toNat := by
      intro k hk
      rw [loadBytesNat_congr_pointwise mem1 mem _ 4 (by omega) (by omega)]
      · exact hLoadReq k hk
      · intro off hoff; exact hMem1Out _ (Or.inl (by omega))
    let costPost : WasmCostVec :=
      { alu := cost.alu + (22 * J + 22), mem := cost.mem + (2 * J + 1),
        branch := cost.branch + (2 * J + 5), mulDiv := cost.mulDiv, call := cost.call }
    obtain ⟨mem', v5', v6', v7', v9', obs', hMem'Sz, hMem'Rows, hMem'Out, hRunRest⟩ :=
      ih (h + 1) (by omega) mem1 hMem1Sz hLoadAvail1 hLoadReq1
        (BitVec.ofNat 32 J) avH v7_1 v9_1 costPost (WasmObsEvent.br 0 :: obs1)
    have hRowAdd : BitVec.ofNat 32 (0x104004 + h * J) + BitVec.ofNat 32 J =
        BitVec.ofNat 32 (0x104004 + (h + 1) * J) := by
      rw [bv32_add_small _ _ (by omega), Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    have hHAdd : BitVec.ofNat 32 h + (1#32 : BitVec 32) = BitVec.ofNat 32 (h + 1) :=
      bv32_add_small h 1 (by omega)
    refine ⟨mem', v5', v6', v7', v9', obs', hMem'Sz, ?_, ?_, fun fuel => ?_⟩
    · intro r hr c hc hge
      by_cases hreq : r = h
      · subst hreq
        have hOutRow : 0x104004 + r * J + c < 0x104004 + (r + 1) * J := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        rw [hMem'Out _ (Or.inl hOutRow)]
        exact hMem1Row c hc (Nat.zero_le c)
      · exact hMem'Rows r hr c hc (by omega)
    · intro p hp
      have hp1 : p < 0x104004 + (h + 1) * J ∨ 0x104004 + H * J ≤ p := by
        rcases hp with h1 | h2
        · exact Or.inl (by rw [Nat.add_mul, Nat.one_mul]; omega)
        · exact Or.inr h2
      rw [hMem'Out p hp1]
      apply hMem1Out p
      rcases hp with h1 | h2
      · exact Or.inl (by omega)
      · right
        have : (h + 1) * J ≤ H * J := Nat.mul_le_mul_right J (by omega)
        rw [Nat.add_mul, Nat.one_mul] at this; omega
    · have hSplit1 : (26 * J + 28) * (rem' + 1) + 4 + fuel =
          (26 * J + 4 + (9 + ((26 * J + 28) * rem' + 4 + fuel))) +
          1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      rw [hSplit1]
      unfold matrixRefScalarOuterBody
      rw [runWasmObsAux_succ]; simp only [stepWasmObs, arr11_get4, updateTopLabel]
      rw [runWasmObsAux_succ]; simp only [stepWasmObs, arr11_get2, updateTopLabel]
      rw [runWasmObsAux_succ]; simp only [stepWasmObs, updateTopLabel, boolToI32, hgeFalse, Bool.false_eq_true, ↓reduceIte]
      rw [runWasmObsAux_succ]; simp only [stepWasmObs, bv32_zero_bne_zero, Bool.false_eq_true, ↓reduceIte, updateTopLabel]
      rw [runWasmObsAux_succ]; simp only [stepWasmObs, arr11_get0, updateTopLabel]
      rw [runWasmObsAux_succ]; simp only [stepWasmObs, arr11_get4, updateTopLabel]
      rw [runWasmObsAux_succ]; simp only [stepWasmObs, updateTopLabel]
      rw [runWasmObsAux_succ]; simp only [stepWasmObs, updateTopLabel, hshl]
      rw [runWasmObsAux_succ]; simp only [stepWasmObs, updateTopLabel]
      rw [runWasmObsAux_succ]; simp only [stepWasmObs, execLoad, hAvEa, hLdAv, hAvNat, updateTopLabel]
      rw [runWasmObsAux_succ]; simp only [stepWasmObs, arr11_size, show (6 : Nat) < 11 by decide, ↓reduceIte, arr11_set6]
      rw [runWasmObsAux_succ]; simp only [stepWasmObs, updateTopLabel]
      rw [runWasmObsAux_succ]; simp only [stepWasmObs, arr11_size, show (5 : Nat) < 11 by decide, ↓reduceIte, arr11_set5]
      rw [runWasmObsAux_succ]; simp only [stepWasmObs, BlockType.arity]
      rw [runWasmObsAux_succ]; simp only [stepWasmObs, BlockType.arity]
      have hCostPreEq :
          ((((((((((((((cost.add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add
            { branch := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add
            { alu := 1 }).add { alu := 1 }).add { mem := 1 }).add { alu := 1 }).add
            { alu := 1 }).add { alu := 1 }).add { branch := 1 }).add { branch := 1 } = costPre := by
        simp only [WasmCostVec.add, costPre]; congr 1 <;> omega
      rw [hCostPreEq]
      simp only [List.reverse_nil, List.nil_append, List.reverse_cons, List.cons_append]
      change runWasmObsAux matrixRefScalarFrameMod
        (26 * J + 4 + (9 + ((26 * J + 28) * rem' + 4 + fuel)))
        { mem := mem, cost := costPre,
          frames := [{ locals := #[.i32 0x002004#32, .i32 (BitVec.ofNat 32 reqPtr),
                                   .i32 (BitVec.ofNat 32 H), .i32 (BitVec.ofNat 32 J),
                                   .i32 (BitVec.ofNat 32 h), .i32 (BitVec.ofNat 32 0), .i32 avH, .i32 v7,
                                   .i32 (BitVec.ofNat 32 (0x104004 + h * J)),
                                   .i32 v9, .i32 (BitVec.ofNat 32 (H * J))],
                       resultArity := 1,
                       labels := [{ kind := .loop matrixRefScalarInnerBody, arity := 0, resultArity := 0,
                                    vals := [], rest := matrixRefScalarInnerBody },
                                  { kind := .block, arity := 0, resultArity := 0, vals := [], rest := [] },
                                  outContFr, outBlkFr, fnFr] }] } obsPre = _
      rw [hRunInner (9 + ((26 * J + 28) * rem' + 4 + fuel))]
      rw [show 9 + ((26 * J + 28) * rem' + 4 + fuel) =
            ((26 * J + 28) * rem' + 4 + fuel) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
      dsimp only [outContFr]
      rw [runWasmObsAux_succ]; simp only [stepWasmObs, arr11_get8, updateTopLabel]
      rw [runWasmObsAux_succ]; simp only [stepWasmObs, arr11_get3, updateTopLabel]
      rw [runWasmObsAux_succ]; simp only [stepWasmObs, updateTopLabel, hRowAdd]
      rw [runWasmObsAux_succ]; simp only [stepWasmObs, arr11_size, show (8 : Nat) < 11 by decide, ↓reduceIte, arr11_set8]
      rw [runWasmObsAux_succ]; simp only [stepWasmObs, arr11_get4, updateTopLabel]
      rw [runWasmObsAux_succ]; simp only [stepWasmObs, updateTopLabel]
      rw [runWasmObsAux_succ]; simp only [stepWasmObs, updateTopLabel, hHAdd]
      rw [runWasmObsAux_succ]; simp only [stepWasmObs, arr11_size, show (4 : Nat) < 11 by decide, ↓reduceIte, arr11_set4]
      rw [runWasmObsAux_succ]; simp only [stepWasmObs, execBranch, List.getElem?_cons_zero,
                                          List.length_nil, Nat.not_lt_zero, ↓reduceIte,
                                          List.take_zero, List.nil_append, List.reverse_cons, List.reverse_nil,
                                          List.cons_append]
      have hCostPostEq :
          ((((((((({ alu := costPre.alu + 22 * J + 3, mem := costPre.mem + 2 * J,
                     branch := costPre.branch + 2 * J + 1, mulDiv := costPre.mulDiv,
                     call := costPre.call } : WasmCostVec).add { alu := 1 }).add { alu := 1 }).add
            { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add
            { alu := 1 }).add { alu := 1 }).add { branch := 1 } = costPost := by
        simp only [WasmCostVec.add, costPre, costPost]; congr 1 <;> omega
      have hCostFin :
          ({ alu := costPost.alu + (22 * J + 22) * rem' + 3,
             mem := costPost.mem + (2 * J + 1) * rem',
             branch := costPost.branch + (2 * J + 5) * rem' + 1,
             mulDiv := costPost.mulDiv, call := costPost.call } : WasmCostVec) =
          { alu := cost.alu + (22 * J + 22) * (rem' + 1) + 3,
            mem := cost.mem + (2 * J + 1) * (rem' + 1),
            branch := cost.branch + (2 * J + 5) * (rem' + 1) + 1,
            mulDiv := cost.mulDiv, call := cost.call } := by
        simp only [costPost]; congr 1 <;> (rw [Nat.mul_add, Nat.mul_one]; omega)
      rw [hCostPostEq, ← hCostFin]
      exact hRunRest fuel

/-- Exact full-module execution theorem for `matrixRefScalarFrameMod`. -/
theorem matrixRefScalarFrame_exec_exact (initMem : WasmMem)
    (avail req : List (BitVec 32)) (entropyBytes : List UInt8)
    (hH : avail.length ≤ 8) (hJ : req.length ≤ 8)
    (hSz : initMem.bytes.size = standardPrivateLayout.memBytes)
    (hEnt : entropyBytes.length ≤ standardPrivateLayout.entropyRegion.len) :
    let inputBytes :=
      encodeU32LE (BitVec.ofNat 32 avail.length) ++ avail.flatMap encodeU32LE ++
      encodeU32LE (BitVec.ofNat 32 req.length) ++ req.flatMap encodeU32LE
    let m0 := preparePrivateMem standardPrivateLayout initMem [] inputBytes entropyBytes
    ∃ finalMem,
      execModule matrixRefScalarFrameMod "handle_frame"
        [.i32 0#32, .i32 (BitVec.ofNat 32 inputBytes.length)] m0 2500 =
        .ok [.i32 (BitVec.ofNat 32 (avail.length * req.length + 4))] finalMem
          { alu := (22 * req.length + 22) * avail.length + 37
            mem := (2 * req.length + 1) * avail.length + 3
            branch := (2 * req.length + 5) * avail.length + 5
            mulDiv := 1
            call := 0 } ∧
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
  have ⟨hLdH0, hLdJ0, hLdAv0, hLdReq0⟩ := prepared_matrix_loads initMem avail req entropyBytes hH hJ hSz
  have hLdH : m0.loadBytesNat 0x002000 4 = .ok avail.length := hLdH0
  have hLdJ : m0.loadBytesNat (0x002004 + 4 * avail.length) 4 = .ok req.length := hLdJ0
  have hHJle : avail.length * req.length ≤ 64 := Nat.mul_le_mul hH hJ
  have hStoreLen := storeBytesNat_4_u32_readBytes m0 0x104000
    (BitVec.ofNat 32 (avail.length * req.length)) (by omega)
  rcases hStoreLen with ⟨m1, hStoreOk, hm1sz, hm1LenRead, hm1Outside⟩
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
  let fnFr : LabelFrame :=
    { kind := .func, arity := 1, resultArity := 1, vals := [],
      rest := [.local_get 10, .i32_const 4#32, .i32_add] }
  let costProl : WasmCostVec := { alu := 31, mem := 3, branch := 4, mulDiv := 1, call := 0 }
  let obsProl : List WasmObsEvent :=
    [WasmObsEvent.memStore 0x104000 4,
     WasmObsEvent.memLoad (0x002004 + 4 * avail.length) 4,
     WasmObsEvent.memLoad 0x002000 4,
     WasmObsEvent.branch false, WasmObsEvent.branch false]
  obtain ⟨finalMem, v5', v6', v7', v9', obs', hFinSz, hFinCells, hFinOut, hRunOuter⟩ :=
    scalar_outer_loop_ind avail req avail.length req.length (0x002008 + 4 * avail.length)
      rfl rfl hH hJ (by omega) fnFr avail.length 0 (by omega)
      m1 (by omega) hLdAv1 hLdReq1 0#32 0#32 0#32 0#32 costProl obsProl
  have hFuelRem : (26 * req.length + 28) * avail.length + 4 + 4 ≤ 2459 := by
    have h1 : (26 * req.length + 28) * avail.length ≤ (26 * 8 + 28) * 8 :=
      Nat.mul_le_mul (by omega) hH
    omega
  have hShlH := bv32_shl2_small avail.length (by omega)
  have hJPtr : (0x002004#32 : BitVec 32) + BitVec.ofNat 32 (4 * avail.length) =
      BitVec.ofNat 32 (0x002004 + 4 * avail.length) := bv32_add_small _ _ (by omega)
  have hJEa : (BitVec.ofNat 32 (0x002004 + 4 * avail.length)).toNat + 0 = 0x002004 + 4 * avail.length := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 0x002004 + 4 * avail.length < 2 ^ 32 by omega)]
  have hReqPtrAdd : BitVec.ofNat 32 (0x002004 + 4 * avail.length) + (4#32 : BitVec 32) =
      BitVec.ofNat 32 (0x002008 + 4 * avail.length) := by
    rw [bv32_add_small _ _ (by omega)]; congr 1; omega
  have hMulHJ : BitVec.ofNat 32 avail.length * BitVec.ofNat 32 req.length =
      BitVec.ofNat 32 (avail.length * req.length) := bv32_mul_small _ _ (by omega)
  have hRetAdd : BitVec.ofNat 32 (avail.length * req.length) + (4#32 : BitVec 32) =
      BitVec.ofNat 32 (avail.length * req.length + 4) := bv32_add_small _ _ (by omega)
  refine ⟨finalMem, ?_, by omega, ?_, ?_⟩
  · unfold execModule execModuleObs
    have hfind : findExportedFunc matrixRefScalarFrameMod "handle_frame" = some 0 := rfl
    have hinit : initExecState matrixRefScalarFrameMod 0
        [.i32 0#32, .i32 (BitVec.ofNat 32 inputBytes.length)] m0 =
        some { mem := m0, cost := WasmCostVec.zero,
               frames := [{ locals := #[.i32 0#32, .i32 (BitVec.ofNat 32 inputBytes.length),
                                        .i32 0#32, .i32 0#32, .i32 0#32, .i32 0#32, .i32 0#32,
                                        .i32 0#32, .i32 0#32, .i32 0#32, .i32 0#32],
                            resultArity := 1,
                            labels := [{ kind := .func, arity := 1, resultArity := 1, vals := [],
                                         rest := matrixRefScalarFrameBody.body }] }] } := rfl
    rw [hfind]; dsimp only; rw [hinit]
    dsimp only [runWasmObs, matrixRefScalarFrameBody]
    -- 41 prologue steps: 2500 -> 2459
    rw [show (2500 : Nat) = 2499 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, arr11_get0, updateTopLabel]
    rw [show (2499 : Nat) = 2498 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, updateTopLabel]
    rw [show (2498 : Nat) = 2497 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, updateTopLabel, boolToI32]
    rw [show (2497 : Nat) = 2496 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, bv32_zero_bne_zero, Bool.false_eq_true, ↓reduceIte, Option.getD, BlockType.arity]
    rw [show (2496 : Nat) = 2495 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, List.take_zero, List.nil_append, Nat.not_lt_zero, ↓reduceIte]
    rw [show (2495 : Nat) = 2494 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, arr11_get1, updateTopLabel]
    rw [show (2494 : Nat) = 2493 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, updateTopLabel]
    rw [show (2493 : Nat) = 2492 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, updateTopLabel, boolToI32, decide_eq_false hNotLt8, Bool.false_eq_true, ↓reduceIte]
    rw [show (2492 : Nat) = 2491 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, bv32_zero_bne_zero, Bool.false_eq_true, ↓reduceIte, Option.getD, BlockType.arity]
    rw [show (2491 : Nat) = 2490 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, List.take_zero, List.nil_append, Nat.not_lt_zero, ↓reduceIte]
    rw [show (2490 : Nat) = 2489 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, updateTopLabel]
    rw [show (2489 : Nat) = 2488 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, execLoad, show (0x002000#32 : BitVec 32).toNat + 0 = 0x002000 by decide, hLdH, updateTopLabel]
    rw [show (2488 : Nat) = 2487 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, arr11_size, show (2 : Nat) < 11 by decide, ↓reduceIte, arr11_set2]
    rw [show (2487 : Nat) = 2486 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, updateTopLabel]
    rw [show (2486 : Nat) = 2485 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, arr11_get2, updateTopLabel]
    rw [show (2485 : Nat) = 2484 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, updateTopLabel]
    rw [show (2484 : Nat) = 2483 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, updateTopLabel, hShlH]
    rw [show (2483 : Nat) = 2482 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, updateTopLabel, hJPtr]
    rw [show (2482 : Nat) = 2481 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, arr11_size, show (1 : Nat) < 11 by decide, ↓reduceIte, arr11_set1]
    rw [show (2481 : Nat) = 2480 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, execLoad, hJEa, hLdJ, updateTopLabel]
    rw [show (2480 : Nat) = 2479 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, arr11_size, show (3 : Nat) < 11 by decide, ↓reduceIte, arr11_set3]
    rw [show (2479 : Nat) = 2478 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, arr11_get1, updateTopLabel]
    rw [show (2478 : Nat) = 2477 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, updateTopLabel]
    rw [show (2477 : Nat) = 2476 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, updateTopLabel, hReqPtrAdd]
    rw [show (2476 : Nat) = 2475 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, arr11_size, show (1 : Nat) < 11 by decide, ↓reduceIte, arr11_set1]
    rw [show (2475 : Nat) = 2474 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, arr11_get2, updateTopLabel]
    rw [show (2474 : Nat) = 2473 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, arr11_get3, updateTopLabel]
    rw [show (2473 : Nat) = 2472 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, updateTopLabel, hMulHJ]
    rw [show (2472 : Nat) = 2471 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, arr11_size, show (10 : Nat) < 11 by decide, ↓reduceIte, arr11_set10]
    rw [show (2471 : Nat) = 2470 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, updateTopLabel]
    rw [show (2470 : Nat) = 2469 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, arr11_get10, updateTopLabel]
    rw [show (2469 : Nat) = 2468 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, execStore32, show (0x104000#32 : BitVec 32).toNat + 0 = 0x104000 by decide, hStoreOk, updateTopLabel]
    rw [show (2468 : Nat) = 2467 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, updateTopLabel]
    rw [show (2467 : Nat) = 2466 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, updateTopLabel]
    rw [show (2466 : Nat) = 2465 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, arr11_size, show (0 : Nat) < 11 by decide, ↓reduceIte, arr11_set0]
    rw [show (2465 : Nat) = 2464 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, updateTopLabel]
    rw [show (2464 : Nat) = 2463 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, arr11_size, show (8 : Nat) < 11 by decide, ↓reduceIte, arr11_set8]
    rw [show (2463 : Nat) = 2462 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, updateTopLabel]
    rw [show (2462 : Nat) = 2461 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, arr11_size, show (4 : Nat) < 11 by decide, ↓reduceIte, arr11_set4]
    rw [show (2461 : Nat) = 2460 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, BlockType.arity]
    rw [show (2460 : Nat) = 2459 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, BlockType.arity]
    have hCostProlEq :
        ((((((((((((((((((((((((((((((((((((((WasmCostVec.zero.add { alu := 1 }).add { alu := 1 }).add
          { alu := 1 }).add { branch := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add
          { branch := 1 }).add { alu := 1 }).add { mem := 1 }).add { alu := 1 }).add { alu := 1 }).add
          { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add
          { mem := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add
          { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { mulDiv := 1 }).add { alu := 1 }).add
          { alu := 1 }).add { alu := 1 }).add { mem := 1 }).add { alu := 1 }).add { alu := 1 }).add
          { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add
          { branch := 1 }).add { branch := 1 } = costProl := rfl
    have hRemSplit : (2459 : Nat) =
        (26 * req.length + 28) * avail.length + 4 + (2459 - ((26 * req.length + 28) * avail.length + 4)) := by omega
    let tailFuel := 2459 - ((26 * req.length + 28) * avail.length + 4)
    have hTailGe : 4 ≤ tailFuel := by dsimp only [tailFuel]; omega
    obtain ⟨tf', htf⟩ : ∃ tf', tailFuel = tf' + 4 := ⟨tailFuel - 4, by omega⟩
    simp only [hCostProlEq, List.reverse_nil, List.nil_append, List.reverse_cons, List.cons_append]
    rw [show (0x104004#32 : BitVec 32) = BitVec.ofNat 32 (0x104004 + 0 * req.length) by simp]
    change eraseObs (runWasmObsAux matrixRefScalarFrameMod 2459
      { mem := m1, cost := costProl,
        frames := [{ locals := #[.i32 0x002004#32, .i32 (BitVec.ofNat 32 (0x002008 + 4 * avail.length)),
                                 .i32 (BitVec.ofNat 32 avail.length), .i32 (BitVec.ofNat 32 req.length),
                                 .i32 (BitVec.ofNat 32 0), .i32 0#32, .i32 0#32, .i32 0#32,
                                 .i32 (BitVec.ofNat 32 (0x104004 + 0 * req.length)),
                                 .i32 0#32, .i32 (BitVec.ofNat 32 (avail.length * req.length))],
                     resultArity := 1,
                     labels := [{ kind := .loop matrixRefScalarOuterBody, arity := 0, resultArity := 0,
                                  vals := [], rest := matrixRefScalarOuterBody },
                                { kind := .block, arity := 0, resultArity := 0, vals := [], rest := [] },
                                fnFr] }] } obsProl) = _
    rw [hRemSplit, hRunOuter]
    change eraseObs (runWasmObsAux matrixRefScalarFrameMod tailFuel _ obs') = _
    rw [htf, show tf' + 4 = tf' + 1 + 1 + 1 + 1 by omega]
    dsimp only [fnFr]
    rw [runWasmObsAux_succ]; simp only [stepWasmObs, arr11_get10, updateTopLabel]
    rw [runWasmObsAux_succ]; simp only [stepWasmObs, updateTopLabel]
    rw [runWasmObsAux_succ]; simp only [stepWasmObs, updateTopLabel, hRetAdd]
    rw [runWasmObsAux_succ]; simp only [stepWasmObs, finishCallFrame, List.length_cons, List.length_nil,
                                        show ¬ (1 < 1) by decide, ↓reduceIte, List.take_succ_cons,
                                        List.take_zero, List.reverse_cons, List.reverse_nil, List.nil_append,
                                        eraseObs]
    congr 1; simp only [WasmCostVec.add, costProl]; congr 1 <;> omega
  · rw [show avail.length * req.length + 4 = 4 + avail.length * req.length by omega]
    change readBytes finalMem 0x104000 (4 + avail.length * req.length) = _
    rw [readBytes_append_split finalMem 0x104000 4 (avail.length * req.length)]
    have h1 : readBytes finalMem 0x104000 4 =
        encodeU32LE (BitVec.ofNat 32 (avail.length * req.length)) := by
      rw [← hm1LenRead]
      apply readBytes_eq_of_pointwise
      intro k hk; exact hFinOut (0x104000 + k) (Or.inl (by omega))
    have h2 : readBytes finalMem (0x104000 + 4) (avail.length * req.length) =
        scalarMatrixRef avail req := by
      have hlenEq : (scalarMatrixRef avail req).length = avail.length * req.length :=
        scalarMatrixRef_length avail req
      rw [← hlenEq]
      apply readBytes_eq_of_getD_list
      intro idx hidx
      have hidx' : idx < avail.length * req.length := by rw [← hlenEq]; exact hidx
      have hJpos : 0 < req.length := by
        cases hJ0 : req.length with
        | zero => rw [hJ0, Nat.mul_zero] at hidx'; omega
        | succ _ => omega
      let r := idx / req.length
      let c := idx % req.length
      have hr : r < avail.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx')
      have hc : c < req.length := Nat.mod_lt idx hJpos
      have hIdxEq : r * req.length + c = idx := by
        have := Nat.div_add_mod idx req.length
        rw [Nat.mul_comm] at this; exact this
      have hGet := scalarMatrixRef_getElem? avail req r hr c hc
      rw [hIdxEq, List.getElem?_eq_getElem hidx] at hGet
      injection hGet with hValEq
      rw [hValEq, ← hIdxEq]
      simpa [Nat.add_assoc] using hFinCells r hr c hc (Nat.zero_le r)
    rw [h1, h2]
  · have hSec1 : readBytes finalMem standardPrivateLayout.secretRegion.base standardPrivateLayout.secretRegion.len =
        readBytes m1 standardPrivateLayout.secretRegion.base standardPrivateLayout.secretRegion.len := by
      apply readBytes_eq_of_pointwise
      intro k hk
      exact hFinOut _ (Or.inr (by simp only [standardPrivateLayout] at hk ⊢; omega))
    have hSec2 : readBytes m1 standardPrivateLayout.secretRegion.base standardPrivateLayout.secretRegion.len =
        readBytes m0 standardPrivateLayout.secretRegion.base standardPrivateLayout.secretRegion.len := by
      apply readBytes_eq_of_pointwise
      intro k hk
      exact hm1Outside _ (Or.inr (by simp only [standardPrivateLayout] at hk ⊢; omega))
    rw [hSec1, hSec2]
    exact preparePrivateMem_preserves_secret standardPrivateLayout_valid initMem []
      inputBytes entropyBytes (by decide) (by rw [hInLen]; simp only [standardPrivateLayout]; omega) hEnt

/-! ## 6. Canonical Admission Theorems for `wasm_int` Reference -/

def matrixRefScalarCostBound : WrelaCore.Constitution.CostBound :=
  { alu    := { linNum := 22, linDen := 1, logMul := 0, quadMul := 22, constVal := 37 }
    mem    := { linNum := 1,  linDen := 1, logMul := 0, quadMul := 2,  constVal := 3 }
    branch := { linNum := 5,  linDen := 1, logMul := 0, quadMul := 2,  constVal := 5 }
    mulDiv := { linNum := 0,  linDen := 1, logMul := 0, quadMul := 0,  constVal := 1 } }

def matrixRefScalarContract (expD : List UInt8) : WasmAppContract :=
  { profile        := .wasm_int_private
    layout         := standardPrivateLayout
    entryName      := "handle_frame"
    entrySig       := .i32PairToI32
    expectedDigest := some expD
    fuelLimit      := 2500
    costBound      := { alu := 1621, mem := 139, branch := 173, mulDiv := 1, call := 0 } }

private theorem matrixRefScalar_unpack_ret (k : Nat) (hk : k ≤ 64) :
    unpackFrameRet (BitVec.ofNat 32 (k + 4)) = (0#32, k + 4, 0) := by
  have hfin : ∀ i : Fin 65, unpackFrameRet (BitVec.ofNat 32 (i.val + 4)) = (0#32, i.val + 4, 0) := by
    decide
  exact hfin ⟨k, by omega⟩

private theorem decode_u8_seq_outcome_roundtrip (bs : List UInt8) (hlen : bs.length ≤ 64) :
    decodeWasmSeqOutcome (.seq .u8 0 64) (BitVec.ofNat 32 (bs.length + 4))
      (encodeU32LE (BitVec.ofNat 32 bs.length) ++ bs) =
      some (.ok (.seq (bs.map (fun b => CanonVal.u64 b.toNat)))) := by
  unfold decodeWasmSeqOutcome
  have hNonNeg : ¬ ((BitVec.ofNat 32 (bs.length + 4)).toInt < 0) := by
    have hfin : ∀ k : Fin 65, ¬ ((BitVec.ofNat 32 (k.val + 4)).toInt < 0) := by decide
    exact hfin ⟨bs.length, by omega⟩
  simp only [hNonNeg, ↓reduceIte]
  unfold decodeWasmRetVal
  have hdec4 : decodeU32LE (encodeU32LE (BitVec.ofNat 32 bs.length) ++ bs) =
      .ok (BitVec.ofNat 32 bs.length, bs) := by
    unfold decodeU32LE encodeU32LE
    simp only [List.cons_append, List.nil_append]
    have hlt : bs.length < 2 ^ 32 := by omega
    have hmod : (BitVec.ofNat 32 bs.length).toNat = bs.length := by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    rw [hmod]
    have hb0 : (UInt8.ofNat (bs.length % 256)).toNat = bs.length % 256 := by
      rw [u8_ofNat_toNat_mod]; omega
    have hb1 : (UInt8.ofNat ((bs.length / 256) % 256)).toNat = (bs.length / 256) % 256 := by
      rw [u8_ofNat_toNat_mod]; omega
    have hb2 : (UInt8.ofNat ((bs.length / 65536) % 256)).toNat = (bs.length / 65536) % 256 := by
      rw [u8_ofNat_toNat_mod]; omega
    have hb3 : (UInt8.ofNat ((bs.length / 16777216) % 256)).toNat = (bs.length / 16777216) % 256 := by
      rw [u8_ofNat_toNat_mod]; omega
    rw [hb0, hb1, hb2, hb3]
    congr 2; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega
  rw [hdec4]; dsimp only
  have hmod : (BitVec.ofNat 32 bs.length).toNat = bs.length := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show bs.length < 2 ^ 32 by omega)]
  rw [hmod]
  simp only [show (decide (0 ≤ bs.length) && decide (bs.length ≤ 64)) = true by simp [hlen], ↓reduceIte]
  have hgo : ∀ (xs : List UInt8),
      decodeWasmElemList .u8 xs.length xs = some (xs.map (fun b => CanonVal.u64 b.toNat)) := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x rest ih =>
      simp only [List.length_cons, decodeWasmElemList, ih, List.map_cons]; rfl
  rw [hgo bs]; rfl

theorem matrixRefScalarFrame_total_correct_canon
    (dep : CanonDeploy) (expD : List UInt8)
    (hLenD : expD.length = 32)
    (hDepExtra : dep.extraConstraints = [])
    (hVal : validatePrivateApp (matrixRefScalarContract expD) matrixRefScalarFrameBytes (some expD) =
            .ok { mod := matrixRefScalarFrameMod }) :
    TotalCorrectWasmSeqCanon
      matrixCanonBehavior dep (matrixRefScalarContract expD)
      matrixRefScalarFrameBytes matrixRefScalarCostBound 0 8 (some expD) := by
  refine ⟨expD, rfl, hLenD, rfl, { mod := matrixRefScalarFrameMod }, hVal, rfl, rfl,
          ?_, by decide, by decide, ?_, ?_, rfl, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · simp [matrixRefScalarCostBound, WrelaCore.Constitution.CostBound.valid,
          WrelaCore.Constitution.AxisBound.valid]
  · rw [hDepExtra]; intro kv hkv; cases hkv
  · intro pm hpm; simp [matrixPureSpec] at hpm; rcases hpm with rfl | rfl <;> rfl
  · intro pm hpm; simp [matrixPureSpec] at hpm; rcases hpm with rfl | rfl <;> rfl
  · dsimp only [matrixRefScalarContract]; decide
  · dsimp only [matrixRefScalarContract]; decide
  · intro argVals inputBytes entropyBytes initMem hEnc _hInLe _hPg hSz hEnt _hDom
    obtain ⟨avail, req, hArgEq, hH, hJ, hInEq⟩ := unpack_matrix_pure_args argVals inputBytes hEnc
    subst hArgEq; subst hInEq
    have hHJle : avail.length * req.length ≤ 64 := Nat.mul_le_mul hH hJ
    obtain ⟨finalMem, hExec, hFinSz, hReadOut, hReadSec⟩ :=
      matrixRefScalarFrame_exec_exact initMem avail req entropyBytes hH hJ hSz hEnt
    refine ⟨BitVec.ofNat 32 (avail.length * req.length + 4), finalMem, _,
            .ok (.seq ((scalarMatrixRef avail req).map (fun b => CanonVal.u64 b.toNat))),
            hExec, hFinSz, ?_, ?_, ?_⟩
    · simp only [WasmCostVec.le, matrixRefScalarContract]
      have h22 : (22 * req.length + 22) * avail.length ≤ (22 * 8 + 22) * 8 :=
        Nat.mul_le_mul (by omega) hH
      have h2 : (2 * req.length + 1) * avail.length ≤ (2 * 8 + 1) * 8 :=
        Nat.mul_le_mul (by omega) hH
      have h2b : (2 * req.length + 5) * avail.length ≤ (2 * 8 + 5) * 8 :=
        Nat.mul_le_mul (by omega) hH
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
      have hE1 : (22 * req.length + 22) * avail.length = 22 * (req.length * avail.length) + 22 * avail.length := by
        rw [Nat.add_mul, Nat.mul_assoc]
      have hE2 : (2 * req.length + 1) * avail.length = 2 * (req.length * avail.length) + avail.length := by
        rw [Nat.add_mul, Nat.mul_assoc, Nat.one_mul]
      have hE3 : (2 * req.length + 5) * avail.length = 2 * (req.length * avail.length) + 5 * avail.length := by
        rw [Nat.add_mul, Nat.mul_assoc]
      simp only [wasmCostWithinBound, wasmCostToCoreCostVec, WrelaCore.Isa.Rv64.CostVec.le,
                 matrixRefScalarCostBound, WrelaCore.Constitution.CostBound.eval,
                 WrelaCore.Constitution.AxisBound.eval, WrelaCore.Semantics.ceilDiv,
                 beq_iff_eq, Nat.one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.div_one,
                 h22m, h2m, hE1, hE2, hE3]
      omega
    · rw [matrixRefScalar_unpack_ret (avail.length * req.length) hHJle]
      dsimp only [matrixRefScalarContract]
      refine ⟨by simp [standardPrivateLayout]; omega,
              rfl, ?_, scalar_matrix_canon_ensure_holds avail req hH hJ, hReadSec⟩
      rw [hReadOut, ← scalarMatrixRef_length avail req]
      exact decode_u8_seq_outcome_roundtrip (scalarMatrixRef avail req)
        (by rw [scalarMatrixRef_length]; exact hHJle)
  · intro argVals inputBytes entropyBytes mem1 mem2 hEnc _hInLe _hPg1 hSz1 _hPg2 hSz2 _hAgr hEnt _hDom
    obtain ⟨avail, req, hArgEq, hH, hJ, hInEq⟩ := unpack_matrix_pure_args argVals inputBytes hEnc
    subst hArgEq; subst hInEq
    have hHJle : avail.length * req.length ≤ 64 := Nat.mul_le_mul hH hJ
    obtain ⟨f1', hE1, _, hOut1, _⟩ :=
      matrixRefScalarFrame_exec_exact mem1 avail req entropyBytes hH hJ hSz1 hEnt
    obtain ⟨f2', hE2, _, hOut2, _⟩ :=
      matrixRefScalarFrame_exec_exact mem2 avail req entropyBytes hH hJ hSz2 hEnt
    intro m1 m2 ret1 f1 c1 ret2 f2 c2 hRun1 hRun2
    dsimp only [m1, m2, matrixRefScalarContract] at hRun1 hRun2
    change execModule matrixRefScalarFrameMod "handle_frame" _ _ 2500 = _ at hRun1 hRun2
    rw [hE1] at hRun1; rw [hE2] at hRun2
    injection hRun1 with hV1 hF1 _; injection hV1 with hR1; injection hR1 with hRet1
    injection hRun2 with hV2 hF2 _; injection hV2 with hR2; injection hR2 with hRet2
    subst hRet1; subst hRet2
    refine ⟨rfl, ?_⟩
    rw [matrixRefScalar_unpack_ret (avail.length * req.length) hHJle]
    change extractPublicReplyMem standardPrivateLayout f1 0#32 0 (avail.length * req.length + 4) 0 =
           extractPublicReplyMem standardPrivateLayout f2 0#32 0 (avail.length * req.length + 4) 0
    unfold extractPublicReplyMem
    rw [← hF1, ← hF2, hOut1, hOut2]; rfl

end CasSeed.Wasm.SharedRegionsMatrix.PrivateScalarFrame

