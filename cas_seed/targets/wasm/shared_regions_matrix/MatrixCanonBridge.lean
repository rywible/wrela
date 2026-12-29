/-
  MatrixCanonBridge: Zero-Sorry Canonical Specification Bridge for
  `feature_mask_matrix_u32` (Shared `BehaviorId` Across Scalar Reference,
  Private Split/Join SIMD, Level 3 `shared_regions` Scalar, and Level 3
  `shared_regions` SIMD).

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
import WrelaTargets.Isa.WasmSharedRegions
import WrelaTargets.Isa.WasmSharedRegionsTarget
import MatrixRef
import MatrixL3WorkersProof

namespace CasSeed.Wasm.SharedRegionsMatrix

open WrelaCore.Core.Canonical
open WrelaCore.Core.RelationalContract
open WrelaTargets.Isa.Wasm
open WrelaTargets.Isa.WasmTarget
open WrelaTargets.Isa.WasmSeqTarget
open WrelaTargets.Isa.WasmSimd
open WrelaTargets.Isa.WasmSimdTarget
open WrelaTargets.Isa.WasmSharedRegions
open WrelaTargets.Isa.WasmSharedRegionsTarget

/-! ## 1. Canonical `feature_mask_matrix_u32` Behavioral Specification -/

def featureMaskMatrixPure : CanonPure :=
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

def featureMaskMatrixBehavior : CanonBehavior := .pure featureMaskMatrixPure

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
    let resSeq := (matrixRef avail req).map (fun b => CanonVal.u64 b.toNat)
    let availSeq := avail.map (fun x => CanonVal.u64 x.toNat)
    let reqSeq := req.map (fun x => CanonVal.u64 x.toNat)
    let env0 : CanonEnv := [("result", .seq resSeq), ("avail", .seq availSeq), ("req", .seq reqSeq)]
    let envH : CanonEnv := envBind env0 "h" (.u64 h)
    let envJ : CanonEnv := envBind envH "j" (.u64 j)
    evalExpr f [] envJ [] innerCellExpr = some (.bool true) := by
  intro resSeq availSeq reqSeq env0 envH envJ
  obtain ⟨f', rfl⟩ : ∃ f', f = f' + 6 := ⟨f - 6, by omega⟩
  have hf'Pos : 1 ≤ f' := by omega
  have hRef := (matrixRef_refines_single_mask_batches avail req).2.2.2 h hh j hj
  have hResGet : resSeq[h * req.length + j]? =
      some (.u64 (if (req[j] &&& avail[h]) == req[j] then (1 : UInt8) else (0 : UInt8)).toNat) := by
    dsimp only [resSeq]
    rw [List.getElem?_map, hRef]; rfl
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
      some (.u64 (if (req[j] &&& avail[h]) == req[j] then (1 : UInt8) else (0 : UInt8)).toNat) := by
    change evalExpr ((f' + 4) + 1) [] envJ [] _ = _
    unfold evalExpr; dsimp only
    have hvRes : evalExpr (f' + 4) [] envJ [] (.var "result") = some (.seq resSeq) := by
      change evalExpr ((f' + 3) + 1) [] envJ [] _ = _; unfold evalExpr; rfl
    rw [hvRes, hIdxEval]; exact hResGet
  have hReqIdx : ∀ g, evalExpr (g + 2) [] envJ [] (.index (.var "req") (.var "j")) =
      some (.u64 (req[j]'hj).toNat) := by
    intro g
    unfold evalExpr; dsimp only
    have hv1 : evalExpr (g + 1) [] envJ [] (.var "req") = some (.seq reqSeq) := by unfold evalExpr; rfl
    have hv2 : evalExpr (g + 1) [] envJ [] (.var "j") = some (.u64 j) := by unfold evalExpr; rfl
    rw [hv1, hv2]; exact hReqGet
  have hAvailIdx : ∀ g, evalExpr (g + 2) [] envJ [] (.index (.var "avail") (.var "h")) =
      some (.u64 (avail[h]'hh).toNat) := by
    intro g
    unfold evalExpr; dsimp only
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
      some (.u64 (if (req[j] &&& avail[h]) == req[j] then (1 : UInt8) else (0 : UInt8)).toNat) := by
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
    let resSeq := (matrixRef avail req).map (fun b => CanonVal.u64 b.toNat)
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
    let resSeq := (matrixRef avail req).map (fun b => CanonVal.u64 b.toNat)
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

/-- Universal behavioral correctness bridge: `matrixRef avail req` satisfies
    `featureMaskMatrixBehavior`'s `ensure` clause for ALL `avail, req` of length `≤ 8`. -/
theorem matrix_canon_ensure_holds (avail req : List (BitVec 32))
    (hH : avail.length ≤ 8) (hJ : req.length ≤ 8) :
    (toTransitionContract featureMaskMatrixBehavior).step []
      ("feature_mask_matrix_u32",
        [.seq (avail.map (fun x => CanonVal.u64 x.toNat)),
         .seq (req.map (fun x => CanonVal.u64 x.toNat))])
      [] (.ok (.seq ((matrixRef avail req).map (fun b => CanonVal.u64 b.toNat)))) [] := by
  refine ⟨rfl, rfl, rfl,
          [("avail", .seq (avail.map (fun x => CanonVal.u64 x.toNat))),
           ("req", .seq (req.map (fun x => CanonVal.u64 x.toNat)))],
          rfl, rfl, ?_⟩
  unfold evalProp featureMaskMatrixPure
  dsimp only [envBind]
  have hlenBound : (decide (avail.length < 0) || decide (avail.length > CANON_MAX_LIST_LEN)) = false := by
    unfold CANON_MAX_LIST_LEN; simp; omega
  have hMulRange : u64InRange (avail.length * req.length) = true := by
    have hmul : avail.length * req.length ≤ 64 := Nat.mul_le_mul hH hJ
    unfold u64InRange; simp; omega
  let resSeq := (matrixRef avail req).map (fun b => CanonVal.u64 b.toNat)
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
    unfold evalExpr; simp [env, resSeq, envLookup, evalBuiltinCall, matrixRef_length]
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

/-- Non-vacuity witness for `featureMaskMatrixBehavior` (accepting empty `avail=[], req=[]`). -/
theorem matrix_canon_non_vacuous : NonVacuous featureMaskMatrixBehavior := by
  refine ⟨⟨[], rfl⟩,
          ⟨[], ("feature_mask_matrix_u32", [.seq [], .seq []]), [], .seq [], [],
            ⟨[], rfl, ReachableFrom.refl []⟩,
            ⟨rfl, [("avail", .seq []), ("req", .seq [])], rfl, rfl⟩,
            ⟨rfl, [("avail", .seq []), ("req", .seq [])], rfl, rfl⟩,
            matrix_canon_ensure_holds [] [] (by decide) (by decide)⟩,
          ?_⟩
  rintro ⟨_, _, _, hdom, hna⟩
  rcases hdom with ⟨hnm, pEnv, hp, _⟩
  exact False.elim (hna ⟨hnm, pEnv, hp, rfl⟩)

/-! ## 2. Helper Lemmas Bridging `CanonVal` & `MatrixL3WorkersProof` -/

theorem decodeCanonBitVec32Seq_roundtrip {v : CanonVal} {xs : List (BitVec 32)}
    (h : decodeCanonBitVec32Seq v = some xs) :
    v = .seq (xs.map (fun x => CanonVal.u64 x.toNat)) := by
  let f : CanonVal → Option (BitVec 32) := fun v =>
    match v with
    | .u64 n => if n < 2 ^ 32 then some (BitVec.ofNat 32 n) else none
    | _ => none
  cases v with
  | seq ys =>
    congr 1
    change ys.mapM f = some xs at h
    induction ys generalizing xs with
    | nil =>
      change some [] = some xs at h
      injection h with hEq; subst hEq; rfl
    | cons y rest ih =>
      rw [List.mapM_cons] at h
      cases hy : f y with
      | none => rw [hy] at h; cases h
      | some b =>
        rw [hy] at h
        cases hr : rest.mapM f with
        | none => rw [hr] at h; cases h
        | some tl =>
          rw [hr] at h
          simp only [bind, Option.bind, pure, Option.some.injEq] at h
          subst h
          cases y with
          | u64 n =>
            dsimp only [f] at hy
            by_cases hlt : n < 2 ^ 32
            · simp only [hlt, ↓reduceIte, Option.some.injEq] at hy
              subst hy
              simp only [List.map_cons, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
              congr 1
              exact ih hr
            · simp [hlt] at hy
          | _ => dsimp only [f] at hy; cases hy
  | _ => simp [decodeCanonBitVec32Seq] at h

theorem matrix_encode_implies_lengths_le8 {availVal reqVal : CanonVal} {avail req : List (BitVec 32)}
    (hA : decodeCanonBitVec32Seq availVal = some avail)
    (hR : decodeCanonBitVec32Seq reqVal = some req)
    (hEnc : (encodeWasmPureArgs featureMaskMatrixPure.params [availVal, reqVal]).isSome = true) :
    avail.length ≤ 8 ∧ req.length ≤ 8 := by
  have hAvEq := decodeCanonBitVec32Seq_roundtrip hA
  have hRqEq := decodeCanonBitVec32Seq_roundtrip hR
  subst hAvEq hRqEq
  unfold encodeWasmPureArgs featureMaskMatrixPure at hEnc
  dsimp only [encodeWasmParamVal] at hEnc
  by_cases h1 : avail.length ≤ 8 ∧ avail.length < 4294967296
  · by_cases h2 : req.length ≤ 8 ∧ req.length < 4294967296
    · exact ⟨h1.1, h2.1⟩
    · simp only [h1, encodeWasmPureArgs, encodeWasmParamVal, List.length_map, Nat.zero_le] at hEnc
      cases h : encodeWasmElemList (.bitVec 32) (avail.map (fun x => CanonVal.u64 x.toNat)) <;>
        simp [h, h2] at hEnc
  · simp [h1] at hEnc

theorem matrix_pure_input_size (avail req : List (BitVec 32)) :
    wasmPureInputSize featureMaskMatrixPure.params
      [.seq (avail.map (fun x => CanonVal.u64 x.toNat)),
       .seq (req.map (fun x => CanonVal.u64 x.toNat))] =
    max avail.length req.length := by
  simp [wasmPureInputSize, wasmPureInputSize.go, featureMaskMatrixPure]

theorem sharedMatrixInputLoaded_to_matrixInputLoaded {mem : WasmMem}
    {avail req : List (BitVec 32)} {pages : Nat}
    (h : SharedMatrixInputLoaded mem avail req pages) :
    MatrixInputLoaded mem avail req pages :=
  { pagesEq := h.1
    sizeEq := h.2.1
    hostsOk := fun k hk => by simpa [Nat.zero_add] using h.2.2.1 k hk
    catalogOk := fun j hj => by simpa [matrixReqPtr] using h.2.2.2 j hj }

theorem mkSharedMatrixLayout_eq_mkMatrixL3Layout (H J W pages : Nat) :
    mkSharedMatrixLayout H J W pages = mkMatrixL3Layout H J W pages := by
  unfold mkSharedMatrixLayout mkMatrixL3Layout buildMatrixL3Layout
    l3MatrixTotalBytes matrixL3TotalBytes matrixScratchBase matrixOutBase matrixInputBytes
    l3Align4 align4 l3SliceStart sliceStart l3SliceHosts sliceHosts
  have hCondEq :
      (1 ≤ W ∧ 1 ≤ pages ∧ pages ≤ MAX_L3_PAGES ∧
        (4 * H + 4 * J + H * J + 3) / 4 * 4 + 4 * H ≤ pages * WASM_PAGE_SIZE ∧
        (4 * H + 4 * J + H * J + 3) / 4 * 4 + 4 * H < 2 ^ 32) ↔
      (0 < W ∧ 1 ≤ pages ∧ pages ≤ MAX_L3_PAGES ∧
        (4 * H + 4 * J + H * J + 3) / 4 * 4 + 4 * H ≤ pages * WASM_PAGE_SIZE) := by
    constructor
    · rintro ⟨h1, h2, h3, h4, _⟩; exact ⟨by omega, h2, h3, h4⟩
    · rintro ⟨h1, h2, h3, h4⟩
      have hmax : pages * WASM_PAGE_SIZE ≤ MAX_L3_PAGES * WASM_PAGE_SIZE :=
        Nat.mul_le_mul_right WASM_PAGE_SIZE h3
      have hlt : MAX_L3_PAGES * WASM_PAGE_SIZE < 2 ^ 32 := by
        unfold MAX_L3_PAGES WASM_PAGE_SIZE; decide
      exact ⟨by omega, h2, h3, h4, by omega⟩
  by_cases hc :
      (0 < W ∧ 1 ≤ pages ∧ pages ≤ MAX_L3_PAGES ∧
        (4 * H + 4 * J + H * J + 3) / 4 * 4 + 4 * H ≤ pages * WASM_PAGE_SIZE)
  · have hc' := hCondEq.mpr hc
    simp [hc, hc']
  · have hc' : ¬ (1 ≤ W ∧ 1 ≤ pages ∧ pages ≤ MAX_L3_PAGES ∧
        (4 * H + 4 * J + H * J + 3) / 4 * 4 + 4 * H ≤ pages * WASM_PAGE_SIZE ∧
        (4 * H + 4 * J + H * J + 3) / 4 * 4 + 4 * H < 2 ^ 32) := fun h => hc (hCondEq.mp h)
    simp [hc, hc']

theorem l3MatrixWorkerArgs_eq_matrixWorkerArgs (H J W : Nat) (i : Fin W) :
    l3MatrixWorkerArgs H J W i = matrixWorkerArgs H J W i := by
  unfold l3MatrixWorkerArgs matrixWorkerArgs matrixReqPtr matrixOutBase matrixInputBytes
    matrixScratchBase l3Align4 align4 l3SliceStart sliceStart l3SliceEnd sliceEnd
    l3SliceHosts sliceHosts
  rfl

/-! ## 3. Canonical Level 3 `shared_regions` Cost Bound & Admission Theorems -/

/-- Uniform quadratic cost bound for `feature_mask_matrix_u32` Level 3 workers (`n = max H J ≤ 8`):
    `matrixWorkerFuel H J = 72 * (H + 1) * (J + 1) + 64 ≤ 72 * n^2 + 144 * n + 136`
    (equals `5896` at `n = 8`). We set each axis bound to `2 * (72 * n^2 + 144 * n + 136)` =
    `144 * n^2 + 288 * n + 272` (`11792` at `n = 8`) so that `contract.costBound` with
    `alu = mem = branch = mulDiv = call = simd = 5896` simultaneously bounds EVERY worker's
    `cost` (`cost.le contract.costBound`) AND satisfies `wasmSimdCostWithinBound contract.costBound`
    (`alu + simd = 11792 ≤ 11792` and `branch + call = 11792 ≤ 11792`). -/
def matrixL3CostBound : WrelaCore.Constitution.CostBound :=
  let ax : WrelaCore.Constitution.AxisBound :=
    { linNum := 288, linDen := 1, logMul := 0, quadMul := 144, constVal := 272 }
  { alu := ax, mem := ax, branch := ax, mulDiv := ax }

def matrixL3ScalarContract (expD : List UInt8) : WasmSharedRegionsAppContract :=
  { profile        := .wasm_shared_regions_scalar
    pages          := MATRIX_DEFAULT_PAGES
    entryName      := "run_slice"
    minWorkers     := 1
    maxWorkers     := 4
    expectedDigest := some expD
    fuelLimit      := 5896
    costBound      := { alu := 5896, mem := 5896, branch := 5896, mulDiv := 5896, call := 5896, simd := 5896 } }

def matrixL3SimdContract (expD : List UInt8) : WasmSharedRegionsAppContract :=
  { profile        := .wasm_shared_regions_simd128
    pages          := MATRIX_DEFAULT_PAGES
    entryName      := "run_slice"
    minWorkers     := 1
    maxWorkers     := 4
    expectedDigest := some expD
    fuelLimit      := 5896
    costBound      := { alu := 5896, mem := 5896, branch := 5896, mulDiv := 5896, call := 5896, simd := 5896 } }

private theorem matrixL3_fuel_le_eval (H J : Nat) :
    matrixWorkerFuel H J ≤ (matrixL3CostBound.eval (max H J)).alu ∧
    matrixWorkerFuel H J ≤ (matrixL3CostBound.eval (max H J)).mem ∧
    matrixWorkerFuel H J ≤ (matrixL3CostBound.eval (max H J)).branch ∧
    matrixWorkerFuel H J ≤ (matrixL3CostBound.eval (max H J)).mulDiv := by
  have hM1 : H + 1 ≤ max H J + 1 := Nat.add_le_add_right (Nat.le_max_left H J) 1
  have hM2 : J + 1 ≤ max H J + 1 := Nat.add_le_add_right (Nat.le_max_right H J) 1
  have hMul : (H + 1) * (J + 1) ≤ (max H J + 1) * (max H J + 1) := Nat.mul_le_mul hM1 hM2
  have hExp : (max H J + 1) * (max H J + 1) = max H J * max H J + 2 * max H J + 1 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
  have hFuel : matrixWorkerFuel H J ≤ 72 * (max H J * max H J) + 144 * max H J + 136 := by
    unfold matrixWorkerFuel
    have h72 : 72 * (H + 1) * (J + 1) = 72 * ((H + 1) * (J + 1)) := Nat.mul_assoc _ _ _
    rw [h72]
    have hle : 72 * ((H + 1) * (J + 1)) ≤ 72 * ((max H J + 1) * (max H J + 1)) :=
      Nat.mul_le_mul_left 72 hMul
    rw [hExp] at hle
    omega
  have h144 : 144 * max H J * max H J = 144 * (max H J * max H J) := Nat.mul_assoc _ _ _
  simp only [matrixL3CostBound, WrelaCore.Constitution.CostBound.eval,
             WrelaCore.Constitution.AxisBound.eval, WrelaCore.Semantics.ceilDiv,
             beq_iff_eq, Nat.one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.div_one, h144]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

private theorem readRegionBytes_eq_readBytes (mem : WasmMem) (base len : Nat) :
    (List.range len).map (fun k => mem.bytes.getD (base + k) 0) = readBytes mem base len := by
  induction len generalizing base with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Nat.add_zero, readBytes]
    congr 1
    have hStep : (fun k => mem.bytes.getD (base + k) 0) ∘ Nat.succ =
        (fun k => mem.bytes.getD ((base + 1) + k) 0) := by
      funext k
      simp only [Function.comp_apply]
      congr 1
      omega
    rw [hStep]
    exact ih (base + 1)

private theorem matrixL3_layout_some_of_le8 (H J W : Nat) (hH : H ≤ 8) (hJ : J ≤ 8)
    (hW : 1 ≤ W) :
    ∃ L, mkSharedMatrixLayout H J W MATRIX_DEFAULT_PAGES = some L ∧ L3LayoutValid L := by
  have hTot : l3MatrixTotalBytes H J ≤ MATRIX_DEFAULT_PAGES * WASM_PAGE_SIZE ∧
      l3MatrixTotalBytes H J < 2 ^ 32 := by
    unfold l3MatrixTotalBytes l3Align4 MATRIX_DEFAULT_PAGES WASM_PAGE_SIZE
    have hHJ : H * J ≤ 64 := Nat.mul_le_mul hH hJ
    omega
  have hCond : 1 ≤ W ∧ 1 ≤ MATRIX_DEFAULT_PAGES ∧ MATRIX_DEFAULT_PAGES ≤ MAX_L3_PAGES ∧
      l3MatrixTotalBytes H J ≤ MATRIX_DEFAULT_PAGES * WASM_PAGE_SIZE ∧
      l3MatrixTotalBytes H J < 2 ^ 32 :=
    ⟨hW, by decide, by decide, hTot.1, hTot.2⟩
  have hEq : mkSharedMatrixLayout H J W MATRIX_DEFAULT_PAGES =
      some { pages := MATRIX_DEFAULT_PAGES
             inputRegion := { base := 0, len := 4 * H + 4 * J }
             outputRegion := fun i =>
               { base := 4 * H + 4 * J + l3SliceStart H W i.val * J
                 len := l3SliceHosts H W i.val * J }
             scratchRegion := fun i =>
               { base := l3Align4 (4 * H + 4 * J + H * J) + 4 * l3SliceStart H W i.val
                 len := 4 * l3SliceHosts H W i.val } } := by
    unfold mkSharedMatrixLayout
    simp [hCond]
  exact ⟨_, hEq, mkSharedMatrixLayout_valid hEq⟩

/-- Top-level zero-sorry canonical admission theorem for Level 3 `shared_regions` scalar
    (`matrixL3ScalarMod`, target `wasm_shared_regions`). -/
theorem matrixL3Scalar_total_correct_canon
    (dep : CanonDeploy) (expD : List UInt8)
    (hLenD : expD.length = 32)
    (hDepMode : dep.memoryMode = .sharedRegions)
    (hDepTgt : dep.target = "wasm_shared_regions")
    (hDepMem : (matrixL3ScalarContract expD).memBytes ≤ dep.maxMemBytes)
    (hDepExtra : dep.extraConstraints = [])
    (hVal : validateSharedRegionsApp (matrixL3ScalarContract expD)
              (encodeSharedRegionModule matrixL3ScalarMod) (some expD) =
            .ok { mod := matrixL3ScalarMod }) :
    TotalCorrectWasmSharedRegionsCanon
      featureMaskMatrixBehavior dep (matrixL3ScalarContract expD)
      (encodeSharedRegionModule matrixL3ScalarMod) matrixL3CostBound 0 8 (some expD) := by
  refine ⟨expD, rfl, hLenD, rfl, hDepMode, hDepTgt, { mod := matrixL3ScalarMod }, hVal, hDepMem,
          ?_, by decide, by decide, ?_,
          by decide, by decide, by decide, by decide, by decide, by decide,
          by dsimp only [WasmSharedRegionsAppContract.memBytes, matrixL3ScalarContract]; decide,
          by decide, ?_⟩
  · simp [matrixL3CostBound, WrelaCore.Constitution.CostBound.valid,
          WrelaCore.Constitution.AxisBound.valid]
  · rw [hDepExtra]; intro kv hkv; cases hkv
  · intro availVal reqVal avail req hA hR hEnc _hDom W hWmin hWmax
    have ⟨hHle, hJle⟩ := matrix_encode_implies_lengths_le8 hA hR hEnc
    have hAvEq := decodeCanonBitVec32Seq_roundtrip hA
    have hRqEq := decodeCanonBitVec32Seq_roundtrip hR
    subst hAvEq hRqEq
    obtain ⟨L, hLay, hLayV⟩ := matrixL3_layout_some_of_le8 avail.length req.length W hHle hJle hWmin
    have hLayRef : mkMatrixL3Layout avail.length req.length W MATRIX_DEFAULT_PAGES = some L := by
      rw [← mkSharedMatrixLayout_eq_mkMatrixL3Layout]; exact hLay
    refine ⟨L, hLay, hLayV, ?_⟩
    intro initMem hLoad
    have hLoadRef := sharedMatrixInputLoaded_to_matrixInputLoaded hLoad
    have hFuelLe : matrixWorkerFuel avail.length req.length ≤ 5896 := by
      unfold matrixWorkerFuel
      have hMul : (avail.length + 1) * (req.length + 1) ≤ 9 * 9 :=
        Nat.mul_le_mul (by omega) (by omega)
      have h72 : 72 * (avail.length + 1) * (req.length + 1) = 72 * ((avail.length + 1) * (req.length + 1)) :=
        Nat.mul_assoc _ _ _
      omega
    have hWorkerAll : ∀ i : Fin W,
        ∃ retVal finalMem cost obs,
          execL3WorkerObs matrixL3ScalarMod "run_slice"
            (l3MatrixWorkerArgs avail.length req.length W i)
            initMem 5896 = .ok [.i64 retVal] finalMem cost obs ∧
          WorkerAccessSafe L i obs ∧
          cost.le (matrixL3ScalarContract expD).costBound ∧
          wasmSimdCostWithinBound cost matrixL3CostBound
            (wasmPureInputSize featureMaskMatrixPure.params
              [.seq (avail.map (fun x => CanonVal.u64 x.toNat)),
               .seq (req.map (fun x => CanonVal.u64 x.toNat))]) ∧
          readRegionBytes finalMem (L.outputRegion i) =
            ((List.range (sliceEnd avail.length W i.val - sliceStart avail.length W i.val)).map
              (fun k => sliceStart avail.length W i.val + k)).flatMap
              (fun h => match avail[h]? with | some av => featureMaskRowRef av req | none => []) := by
      intro i
      obtain ⟨tv, memF, costF, obsF, hExecK, _, hSafe, hOutReg⟩ :=
        matrixL3Scalar_worker_spec avail.length req.length MATRIX_DEFAULT_PAGES i L hLayRef
          avail req rfl rfl initMem hLoadRef
      have hCosts := execL3WorkerObs_cost_le_fuel matrixL3ScalarMod "run_slice"
        (matrixWorkerArgs avail.length req.length W i) initMem
        (matrixWorkerFuel avail.length req.length) [.i64 tv] memF costF obsF hExecK
      have hExec5896 := execL3WorkerObs_fuel_mono_ok matrixL3ScalarMod "run_slice"
        (matrixWorkerArgs avail.length req.length W i) initMem hFuelLe
        [.i64 tv] memF costF obsF hExecK
      rw [← l3MatrixWorkerArgs_eq_matrixWorkerArgs] at hExec5896
      have hEval := matrixL3_fuel_le_eval avail.length req.length
      refine ⟨tv, memF, costF, obsF, hExec5896, hSafe, ?_, ?_, hOutReg⟩
      · simp only [WasmSimdCostVec.le, matrixL3ScalarContract]; omega
      · rw [matrix_pure_input_size]
        simp only [wasmSimdCostWithinBound, wasmSimdCostToCoreCostVec, WrelaCore.Isa.Rv64.CostVec.le]
        omega
    refine ⟨fun i => let ⟨tv, mf, cf, ob, h1, h2, h3, h4, _⟩ := hWorkerAll i; ⟨tv, mf, cf, ob, h1, h2, h3, h4⟩, ?_⟩
    intro sched hFull
    let jobs : Fin W → L3WorkerJob := fun i =>
      { mod := matrixL3ScalarMod, entry := "run_slice",
        args := l3MatrixWorkerArgs avail.length req.length W i, fuel := 5896 }
    have hSafeJobs : ∀ i : Fin W,
        WorkerAccessSafe L i (outcomeObs (execL3WorkerObs (jobs i).mod (jobs i).entry (jobs i).args initMem (jobs i).fuel)) := by
      intro i
      obtain ⟨_, _, _, _, hExec, hSafe, _, _, _⟩ := hWorkerAll i
      change WorkerAccessSafe L i (outcomeObs (execL3WorkerObs matrixL3ScalarMod "run_slice"
        (l3MatrixWorkerArgs avail.length req.length W i) initMem 5896))
      rw [hExec]; exact hSafe
    have hSim := l3_concurrent_simulates_private_copies L hLayV jobs initMem hSafeJobs sched
      (fun i => Nat.le_of_eq (hFull i))
    have hJoin := l3_join_equiv_private_copy L hLayV jobs initMem hSafeJobs sched hFull
    have hGathEqRef : gatherOutputs (runConcurrent jobs (L3ConcurrentState.init jobs initMem) sched).sharedMem L =
        matrixRef avail req := by
      rw [hJoin]
      unfold gatherPrivateCopyOutputs
      have hPart : (List.finRange W).flatMap (fun i =>
          readRegionBytes (outcomeMem (execL3WorkerObs (jobs i).mod (jobs i).entry (jobs i).args initMem (jobs i).fuel))
            (L.outputRegion i)) =
          (List.finRange W).flatMap (fun i =>
            ((List.range (sliceEnd avail.length W i.val - sliceStart avail.length W i.val)).map
              (fun k => sliceStart avail.length W i.val + k)).flatMap
              (fun h => match avail[h]? with | some av => featureMaskRowRef av req | none => [])) := by
        congr 1
        funext i
        obtain ⟨_, _, _, _, hExec, _, _, _, hOutReg⟩ := hWorkerAll i
        change readRegionBytes (outcomeMem (execL3WorkerObs matrixL3ScalarMod "run_slice"
          (l3MatrixWorkerArgs avail.length req.length W i) initMem 5896)) (L.outputRegion i) = _
        rw [hExec]; exact hOutReg
      rw [hPart]
      have hValidPart := balancedPartition_valid W avail.length (Nat.lt_of_lt_of_le Nat.zero_lt_one hWmin)
      rw [← List.flatMap_assoc, hValidPart]
      have hRange : (List.range avail.length).map (fun h => avail[h]?) = avail.map some := by
        apply List.ext_getElem (by simp)
        intro k hk1 _
        simp only [List.getElem_map, List.getElem_range]
        have hk : k < avail.length := by simpa using hk1
        simp [hk]
      calc
        (List.range avail.length).flatMap
            (fun h => match avail[h]? with | some av => featureMaskRowRef av req | none => [])
          = ((List.range avail.length).map (fun h => avail[h]?)).flatMap
              (fun o => match o with | some av => featureMaskRowRef av req | none => []) := by
            rw [List.flatMap_map]
        _ = (avail.map some).flatMap
              (fun o => match o with | some av => featureMaskRowRef av req | none => []) := by
            rw [hRange]
        _ = avail.flatMap (fun av => featureMaskRowRef av req) := by
            rw [List.flatMap_map]
    refine ⟨?_, hSim.2.2.2, ?_, ?_⟩
    · refine ⟨hSim.1, hSim.2.1, fun addr hIn => ?_⟩
      exact hSim.2.2.2 addr (fun i hWr => writeDomain_disjoint_input hLayV i hWr hIn)
    · unfold gatherPrivateCopyOutputs readRegionBytes at hJoin
      change gatherOutputs (runConcurrent jobs (L3ConcurrentState.init jobs initMem) sched).sharedMem L =
        (List.finRange W).flatMap (fun i =>
          readBytes (outcomeMem (execL3WorkerObs (jobs i).mod (jobs i).entry (jobs i).args initMem (jobs i).fuel))
            (L.outputRegion i).base (L.outputRegion i).len)
      rw [hJoin]
      congr 1; funext i
      exact readRegionBytes_eq_readBytes _ _ _
    · change (toTransitionContract featureMaskMatrixBehavior).step []
        ("feature_mask_matrix_u32",
          [.seq (avail.map (fun x => CanonVal.u64 x.toNat)),
           .seq (req.map (fun x => CanonVal.u64 x.toNat))])
        [] (.ok (.seq ((gatherOutputs (runConcurrent jobs (L3ConcurrentState.init jobs initMem) sched).sharedMem L).map
          (fun b => CanonVal.u64 b.toNat)))) []
      rw [hGathEqRef]
      exact matrix_canon_ensure_holds avail req hHle hJle

/-- Top-level zero-sorry canonical admission theorem for Level 3 `shared_regions` SIMD
    (`matrixL3SimdMod`, target `wasm_shared_regions_simd128`). -/
theorem matrixL3Simd_total_correct_canon
    (dep : CanonDeploy) (expD : List UInt8)
    (hLenD : expD.length = 32)
    (hDepMode : dep.memoryMode = .sharedRegions)
    (hDepTgt : dep.target = "wasm_shared_regions_simd128")
    (hDepMem : (matrixL3SimdContract expD).memBytes ≤ dep.maxMemBytes)
    (hDepExtra : dep.extraConstraints = [])
    (hVal : validateSharedRegionsApp (matrixL3SimdContract expD)
              (encodeSharedRegionModule matrixL3SimdMod) (some expD) =
            .ok { mod := matrixL3SimdMod }) :
    TotalCorrectWasmSharedRegionsCanon
      featureMaskMatrixBehavior dep (matrixL3SimdContract expD)
      (encodeSharedRegionModule matrixL3SimdMod) matrixL3CostBound 0 8 (some expD) := by
  refine ⟨expD, rfl, hLenD, rfl, hDepMode, hDepTgt, { mod := matrixL3SimdMod }, hVal, hDepMem,
          ?_, by decide, by decide, ?_,
          by decide, by decide, by decide, by decide, by decide, by decide,
          by dsimp only [WasmSharedRegionsAppContract.memBytes, matrixL3SimdContract]; decide,
          by decide, ?_⟩
  · simp [matrixL3CostBound, WrelaCore.Constitution.CostBound.valid,
          WrelaCore.Constitution.AxisBound.valid]
  · rw [hDepExtra]; intro kv hkv; cases hkv
  · intro availVal reqVal avail req hA hR hEnc _hDom W hWmin hWmax
    have ⟨hHle, hJle⟩ := matrix_encode_implies_lengths_le8 hA hR hEnc
    have hAvEq := decodeCanonBitVec32Seq_roundtrip hA
    have hRqEq := decodeCanonBitVec32Seq_roundtrip hR
    subst hAvEq hRqEq
    obtain ⟨L, hLay, hLayV⟩ := matrixL3_layout_some_of_le8 avail.length req.length W hHle hJle hWmin
    have hLayRef : mkMatrixL3Layout avail.length req.length W MATRIX_DEFAULT_PAGES = some L := by
      rw [← mkSharedMatrixLayout_eq_mkMatrixL3Layout]; exact hLay
    refine ⟨L, hLay, hLayV, ?_⟩
    intro initMem hLoad
    have hLoadRef := sharedMatrixInputLoaded_to_matrixInputLoaded hLoad
    have hFuelLe : matrixWorkerFuel avail.length req.length ≤ 5896 := by
      unfold matrixWorkerFuel
      have hMul : (avail.length + 1) * (req.length + 1) ≤ 9 * 9 :=
        Nat.mul_le_mul (by omega) (by omega)
      have h72 : 72 * (avail.length + 1) * (req.length + 1) = 72 * ((avail.length + 1) * (req.length + 1)) :=
        Nat.mul_assoc _ _ _
      omega
    have hWorkerAll : ∀ i : Fin W,
        ∃ retVal finalMem cost obs,
          execL3WorkerObs matrixL3SimdMod "run_slice"
            (l3MatrixWorkerArgs avail.length req.length W i)
            initMem 5896 = .ok [.i64 retVal] finalMem cost obs ∧
          WorkerAccessSafe L i obs ∧
          cost.le (matrixL3SimdContract expD).costBound ∧
          wasmSimdCostWithinBound cost matrixL3CostBound
            (wasmPureInputSize featureMaskMatrixPure.params
              [.seq (avail.map (fun x => CanonVal.u64 x.toNat)),
               .seq (req.map (fun x => CanonVal.u64 x.toNat))]) ∧
          readRegionBytes finalMem (L.outputRegion i) =
            ((List.range (sliceEnd avail.length W i.val - sliceStart avail.length W i.val)).map
              (fun k => sliceStart avail.length W i.val + k)).flatMap
              (fun h => match avail[h]? with | some av => featureMaskRowRef av req | none => []) := by
      intro i
      obtain ⟨tv, memF, costF, obsF, hExecK, _, hSafe, _, _, hOutReg⟩ :=
        matrixL3Simd_worker_spec avail.length req.length MATRIX_DEFAULT_PAGES i L hLayRef
          avail req rfl rfl initMem hLoadRef
      have hCosts := execL3WorkerObs_cost_le_fuel matrixL3SimdMod "run_slice"
        (matrixWorkerArgs avail.length req.length W i) initMem
        (matrixWorkerFuel avail.length req.length) [.i64 tv] memF costF obsF hExecK
      have hExec5896 := execL3WorkerObs_fuel_mono_ok matrixL3SimdMod "run_slice"
        (matrixWorkerArgs avail.length req.length W i) initMem hFuelLe
        [.i64 tv] memF costF obsF hExecK
      rw [← l3MatrixWorkerArgs_eq_matrixWorkerArgs] at hExec5896
      have hEval := matrixL3_fuel_le_eval avail.length req.length
      refine ⟨tv, memF, costF, obsF, hExec5896, hSafe, ?_, ?_, hOutReg⟩
      · simp only [WasmSimdCostVec.le, matrixL3SimdContract]; omega
      · rw [matrix_pure_input_size]
        simp only [wasmSimdCostWithinBound, wasmSimdCostToCoreCostVec, WrelaCore.Isa.Rv64.CostVec.le]
        omega
    refine ⟨fun i => let ⟨tv, mf, cf, ob, h1, h2, h3, h4, _⟩ := hWorkerAll i; ⟨tv, mf, cf, ob, h1, h2, h3, h4⟩, ?_⟩
    intro sched hFull
    let jobs : Fin W → L3WorkerJob := fun i =>
      { mod := matrixL3SimdMod, entry := "run_slice",
        args := l3MatrixWorkerArgs avail.length req.length W i, fuel := 5896 }
    have hSafeJobs : ∀ i : Fin W,
        WorkerAccessSafe L i (outcomeObs (execL3WorkerObs (jobs i).mod (jobs i).entry (jobs i).args initMem (jobs i).fuel)) := by
      intro i
      obtain ⟨_, _, _, _, hExec, hSafe, _, _, _⟩ := hWorkerAll i
      change WorkerAccessSafe L i (outcomeObs (execL3WorkerObs matrixL3SimdMod "run_slice"
        (l3MatrixWorkerArgs avail.length req.length W i) initMem 5896))
      rw [hExec]; exact hSafe
    have hSim := l3_concurrent_simulates_private_copies L hLayV jobs initMem hSafeJobs sched
      (fun i => Nat.le_of_eq (hFull i))
    have hJoin := l3_join_equiv_private_copy L hLayV jobs initMem hSafeJobs sched hFull
    have hGathEqRef : gatherOutputs (runConcurrent jobs (L3ConcurrentState.init jobs initMem) sched).sharedMem L =
        matrixRef avail req := by
      rw [hJoin]
      unfold gatherPrivateCopyOutputs
      have hPart : (List.finRange W).flatMap (fun i =>
          readRegionBytes (outcomeMem (execL3WorkerObs (jobs i).mod (jobs i).entry (jobs i).args initMem (jobs i).fuel))
            (L.outputRegion i)) =
          (List.finRange W).flatMap (fun i =>
            ((List.range (sliceEnd avail.length W i.val - sliceStart avail.length W i.val)).map
              (fun k => sliceStart avail.length W i.val + k)).flatMap
              (fun h => match avail[h]? with | some av => featureMaskRowRef av req | none => [])) := by
        congr 1
        funext i
        obtain ⟨_, _, _, _, hExec, _, _, _, hOutReg⟩ := hWorkerAll i
        change readRegionBytes (outcomeMem (execL3WorkerObs matrixL3SimdMod "run_slice"
          (l3MatrixWorkerArgs avail.length req.length W i) initMem 5896)) (L.outputRegion i) = _
        rw [hExec]; exact hOutReg
      rw [hPart]
      have hValidPart := balancedPartition_valid W avail.length (Nat.lt_of_lt_of_le Nat.zero_lt_one hWmin)
      rw [← List.flatMap_assoc, hValidPart]
      have hRange : (List.range avail.length).map (fun h => avail[h]?) = avail.map some := by
        apply List.ext_getElem (by simp)
        intro k hk1 _
        simp only [List.getElem_map, List.getElem_range]
        have hk : k < avail.length := by simpa using hk1
        simp [hk]
      calc
        (List.range avail.length).flatMap
            (fun h => match avail[h]? with | some av => featureMaskRowRef av req | none => [])
          = ((List.range avail.length).map (fun h => avail[h]?)).flatMap
              (fun o => match o with | some av => featureMaskRowRef av req | none => []) := by
            rw [List.flatMap_map]
        _ = (avail.map some).flatMap
              (fun o => match o with | some av => featureMaskRowRef av req | none => []) := by
            rw [hRange]
        _ = avail.flatMap (fun av => featureMaskRowRef av req) := by
            rw [List.flatMap_map]
    refine ⟨?_, hSim.2.2.2, ?_, ?_⟩
    · refine ⟨hSim.1, hSim.2.1, fun addr hIn => ?_⟩
      exact hSim.2.2.2 addr (fun i hWr => writeDomain_disjoint_input hLayV i hWr hIn)
    · unfold gatherPrivateCopyOutputs readRegionBytes at hJoin
      change gatherOutputs (runConcurrent jobs (L3ConcurrentState.init jobs initMem) sched).sharedMem L =
        (List.finRange W).flatMap (fun i =>
          readBytes (outcomeMem (execL3WorkerObs (jobs i).mod (jobs i).entry (jobs i).args initMem (jobs i).fuel))
            (L.outputRegion i).base (L.outputRegion i).len)
      rw [hJoin]
      congr 1; funext i
      exact readRegionBytes_eq_readBytes _ _ _
    · change (toTransitionContract featureMaskMatrixBehavior).step []
        ("feature_mask_matrix_u32",
          [.seq (avail.map (fun x => CanonVal.u64 x.toNat)),
           .seq (req.map (fun x => CanonVal.u64 x.toNat))])
        [] (.ok (.seq ((gatherOutputs (runConcurrent jobs (L3ConcurrentState.init jobs initMem) sched).sharedMem L).map
          (fun b => CanonVal.u64 b.toNat)))) []
      rw [hGathEqRef]
      exact matrix_canon_ensure_holds avail req hHle hJle

end CasSeed.Wasm.SharedRegionsMatrix
