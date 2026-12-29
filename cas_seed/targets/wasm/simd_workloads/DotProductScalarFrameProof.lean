/-
  DotProductScalarFrameProof: Private-ABI `handle_frame` proof for Workload 1
  (`dot_product_u16`) under the strictly scalar `wasm_int` profile, plus the
  shared target-independent canonical specification bridge (`dot_product_u16`
  `CanonBehavior` <-> `WorkloadSpecs.dotProductU16Spec`).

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

namespace WrelaTargets.Wasm.SimdWorkloads.DotProductScalarFrame

open WrelaCore.Core.RelationalContract
open WrelaCore.Core.Canonical
open WrelaTargets.Isa.Wasm
open WrelaTargets.Isa.WasmTarget
open WrelaTargets.Isa.WasmSeqTarget
open WrelaTargets.Wasm.SimdWorkloads

/-! ## 1. Shared Canonical Spec Definition & Bridge (`dot_product_u16`) -/

def dotCanonPureSpec : CanonPure :=
  { name := "dot_product_u16"
    params :=
      [ { name := "a", ty := .seq (.bitVec 16) 0 64 }
      , { name := "b", ty := .seq (.bitVec 16) 0 64 } ]
    retTy := .u64
    dom :=
      .binOp .and
        (.binOp .eq (.call "len" [.var "a"]) (.call "len" [.var "b"]))
        (.quant .forallQ "i" (.u64Lit 0) (.call "len" [.var "a"])
          (.binOp .and
            (.binOp .lt (.index (.var "a") (.var "i")) (.u64Lit 65536))
            (.binOp .lt (.index (.var "b") (.var "i")) (.u64Lit 65536))))
    accept := .boolLit true
    ensure :=
      .binOp .eq (.var "result")
        (.quant .sumQ "i" (.u64Lit 0) (.call "len" [.var "a"])
          (.binOp .mul (.index (.var "a") (.var "i")) (.index (.var "b") (.var "i"))))
    tie := .unique }

def dotCanonBehavior : CanonBehavior := .pure dotCanonPureSpec

/-- Unpack packed `CanonVal.seq` elements of `BitVec<16>` into a `List Nat` with exact U16 bounds. -/
theorem decode_u16_seq_from_encode (xs : List CanonVal) (bs : List UInt8)
    (h : encodeWasmElemList (.bitVec 16) xs = some bs) :
    ∃ ns : List Nat,
      xs = ns.map CanonVal.u64 ∧
      IsU16List ns ∧
      bs = ns.flatMap encodeU16LE := by
  induction xs generalizing bs with
  | nil =>
    simp [encodeWasmElemList] at h
    subst h
    exact ⟨[], rfl, (fun _ hx => by cases hx), rfl⟩
  | cons x rest ih =>
    unfold encodeWasmElemList at h
    cases hx : encodeWasmElemVal (.bitVec 16) x with
    | none => simp [hx] at h
    | some bx =>
      simp only [hx, bind, Option.bind] at h
      cases hr : encodeWasmElemList (.bitVec 16) rest with
      | none => simp [hr] at h
      | some br =>
        simp only [hr, pure, Option.some.injEq] at h
        subst h
        cases x with
        | u64 v =>
          simp only [encodeWasmElemVal] at hx
          by_cases hv : v < 65536
          · simp only [hv, ↓reduceIte, Option.some.injEq] at hx
            subst hx
            obtain ⟨ns, hns, hu16, hbs⟩ := ih br hr
            refine ⟨v :: ns, by simp [hns], ?_, by simp [hbs]⟩
            intro y hy
            rcases List.mem_cons.mp hy with rfl | hmem
            · exact hv
            · exact hu16 y hmem
          · simp [hv] at hx
        | _ => simp [encodeWasmElemVal] at hx

/-- Unpack `encodeWasmPureArgs` for `dot_product_u16` into `a, b : List Nat` with length ≤ 64
    and exact packed `inputBytes` layout. -/
theorem unpack_dot_pure_args (argVals : List CanonVal) (inputBytes : List UInt8)
    (hEnc : encodeWasmPureArgs dotCanonPureSpec.params argVals = some inputBytes)
    (hDom : (toTransitionContract dotCanonBehavior).dom [] ("dot_product_u16", argVals)) :
    ∃ (a b : List Nat),
      argVals = [.seq (a.map CanonVal.u64), .seq (b.map CanonVal.u64)] ∧
      a.length = b.length ∧
      a.length ≤ 64 ∧
      IsU16List a ∧
      IsU16List b ∧
      inputBytes =
        encodeU32LE (BitVec.ofNat 32 a.length) ++ a.flatMap encodeU16LE ++
        encodeU32LE (BitVec.ofNat 32 a.length) ++ b.flatMap encodeU16LE := by
  cases argVals with
  | nil => simp [encodeWasmPureArgs, dotCanonPureSpec] at hEnc
  | cons va rest1 =>
    cases rest1 with
    | nil => simp [encodeWasmPureArgs, dotCanonPureSpec] at hEnc
    | cons vb rest2 =>
      cases rest2 with
      | cons _ _ => simp [encodeWasmPureArgs, dotCanonPureSpec] at hEnc
      | nil =>
        cases hva : encodeWasmParamVal (.seq (.bitVec 16) 0 64) va with
        | none => simp [encodeWasmPureArgs, dotCanonPureSpec, hva] at hEnc
        | some ba =>
          cases hvb : encodeWasmParamVal (.seq (.bitVec 16) 0 64) vb with
          | none => simp [encodeWasmPureArgs, dotCanonPureSpec, hva, hvb] at hEnc
          | some bb =>
            simp only [encodeWasmPureArgs, dotCanonPureSpec, hva, hvb, bind, Option.bind,
                       List.append_nil] at hEnc
            cases va with
            | seq xs =>
              cases vb with
              | seq ys =>
                simp only [encodeWasmParamVal] at hva hvb
                by_cases hxa : (decide (0 ≤ xs.length) && decide (xs.length ≤ 64) && decide (xs.length < 2 ^ 32)) = true
                · simp only [hxa, ↓reduceIte] at hva
                  by_cases hyb : (decide (0 ≤ ys.length) && decide (ys.length ≤ 64) && decide (ys.length < 2 ^ 32)) = true
                  · simp only [hyb, ↓reduceIte] at hvb
                    cases hba : encodeWasmElemList (.bitVec 16) xs with
                    | none => simp [hba, bind, Option.bind] at hva
                    | some ea =>
                      simp only [hba, bind, Option.bind, pure, Option.some.injEq] at hva
                      cases hbb : encodeWasmElemList (.bitVec 16) ys with
                      | none => simp [hbb, bind, Option.bind] at hvb
                      | some eb =>
                        simp only [hbb, bind, Option.bind, pure, Option.some.injEq] at hvb
                        obtain ⟨a, haEq, haU16, heaEq⟩ := decode_u16_seq_from_encode xs ea hba
                        obtain ⟨b, hbEq, hbU16, hebEq⟩ := decode_u16_seq_from_encode ys eb hbb
                        subst haEq; subst hbEq
                        have haLe : a.length ≤ 64 := by
                          simp only [List.length_map, Bool.and_eq_true, decide_eq_true_eq] at hxa
                          exact hxa.1.2
                        -- Extract `a.length = b.length` from `hDom`
                        rcases hDom with ⟨_, pEnv, hpEnv, hdomProp⟩
                        have hpEnvEq : pEnv = [("a", .seq (a.map CanonVal.u64)), ("b", .seq (b.map CanonVal.u64))] := by
                          simp [dotCanonPureSpec, bindParams] at hpEnv
                          exact hpEnv.symm
                        subst hpEnvEq
                        unfold evalProp dotCanonPureSpec at hdomProp
                        dsimp only at hdomProp
                        have hlenEq : a.length = b.length := by
                          let envD := [("a", CanonVal.seq (a.map CanonVal.u64)), ("b", .seq (b.map CanonVal.u64))]
                          change evalExpr (127 + 1) [] envD []
                            (.binOp .and
                              (.binOp .eq (.call "len" [.var "a"]) (.call "len" [.var "b"]))
                              (.quant .forallQ "i" (.u64Lit 0) (.call "len" [.var "a"])
                                (.binOp .and
                                  (.binOp .lt (.index (.var "a") (.var "i")) (.u64Lit 65536))
                                  (.binOp .lt (.index (.var "b") (.var "i")) (.u64Lit 65536))))) = some (.bool true) at hdomProp
                          unfold evalExpr at hdomProp; dsimp only at hdomProp
                          have hlenA : evalExpr 126 [] envD [] (.call "len" [.var "a"]) = some (.u64 a.length) := by
                            unfold evalExpr; dsimp only
                            simp only [List.mapM_cons, List.mapM_nil, pure, bind, Option.bind]
                            unfold evalExpr; simp [envD, envLookup, evalBuiltinCall]
                          have hlenB : evalExpr 126 [] envD [] (.call "len" [.var "b"]) = some (.u64 b.length) := by
                            unfold evalExpr; dsimp only
                            simp only [List.mapM_cons, List.mapM_nil, pure, bind, Option.bind]
                            unfold evalExpr; simp [envD, envLookup, evalBuiltinCall]
                          have hlhs : evalExpr 127 [] envD []
                              (.binOp .eq (.call "len" [.var "a"]) (.call "len" [.var "b"])) =
                              some (.bool (a.length == b.length)) := by
                            unfold evalExpr; dsimp only; rw [hlenA, hlenB]; rfl
                          rw [hlhs] at hdomProp
                          cases hq : evalExpr 127 [] envD []
                              (.quant .forallQ "i" (.u64Lit 0) (.call "len" [.var "a"])
                                (.binOp .and
                                  (.binOp .lt (.index (.var "a") (.var "i")) (.u64Lit 65536))
                                  (.binOp .lt (.index (.var "b") (.var "i")) (.u64Lit 65536)))) with
                          | none => simp [hq] at hdomProp
                          | some qv =>
                            rw [hq] at hdomProp
                            cases qv with
                            | bool qb =>
                              simp only [evalBinOp, Option.some.injEq, CanonVal.bool.injEq,
                                         Bool.and_eq_true, beq_iff_eq] at hdomProp
                              exact hdomProp.1
                            | _ => simp [evalBinOp] at hdomProp
                        simp only [pure, Option.some.injEq] at hEnc
                        refine ⟨a, b, rfl, hlenEq, haLe, haU16, hbU16, ?_⟩
                        rw [← hEnc, ← hva, ← hvb, heaEq, hebEq]
                        simp only [List.length_map, hlenEq, List.append_assoc]
                  · simp only [hyb] at hvb; cases hvb
                · simp only [hxa] at hva; cases hva
              | _ => simp [encodeWasmParamVal, encodeWasmElemVal] at hvb
            | _ => simp [encodeWasmParamVal, encodeWasmElemVal] at hva

/-- Helper: `foldlM` of `sumQ` over `List.range k` computes exact `dotProductU16Spec (a.take k) (b.take k)`. -/
private theorem foldlM_dot_sum (a b : List Nat) (ha : IsU16List a) (hb : IsU16List b)
    (hlen : a.length = b.length) (hle : a.length ≤ 64)
    (f : Nat) (hf : 4 ≤ f) (resVal : CanonVal) :
    ∀ k ≤ a.length,
      ((List.range k).map (fun j => 0 + j)).foldlM
        (fun acc i =>
          match evalExpr f []
              (envBind [("result", resVal), ("a", .seq (a.map CanonVal.u64)), ("b", .seq (b.map CanonVal.u64))] "i" (.u64 i)) []
              (.binOp .mul (.index (.var "a") (.var "i")) (.index (.var "b") (.var "i"))) with
          | some (.u64 v) => if u64InRange (acc + v) then some (acc + v) else none
          | _ => none) 0 =
      some (dotProductU16Spec (a.take k) (b.take k)) := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k' ih =>
    intro hk
    have hk' : k' ≤ a.length := by omega
    have hltA : k' < a.length := by omega
    have hltB : k' < b.length := by omega
    rw [List.range_succ, List.map_append, List.map_singleton, List.foldlM_append, ih hk']
    simp only [bind, Option.bind, List.foldlM_cons, List.foldlM_nil, Nat.zero_add]
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 4 := ⟨f - 4, by omega⟩
    have haK : a[k']'hltA < 65536 := ha (a[k']'hltA) (List.getElem_mem hltA)
    have hbK : b[k']'hltB < 65536 := hb (b[k']'hltB) (List.getElem_mem hltB)
    have hprodFit : u64InRange (a[k']'hltA * b[k']'hltB) = true := by
      unfold u64InRange; apply decide_eq_true
      have hmul : a[k']'hltA * b[k']'hltB ≤ 65535 * 65535 :=
        Nat.mul_le_mul (by omega) (by omega)
      omega
    have hsumFit : dotProductU16Spec (a.take k') (b.take k') + a[k']'hltA * b[k']'hltB < U64_BOUND := by
      rw [← dotProductU16Spec_take_succ a b k' hltA hltB]
      apply dotProductU16_take_fits_u64 a b (k' + 1) ha hb
      unfold DOT_U16_MAX_LEN; omega
    have hsumRange : u64InRange (dotProductU16Spec (a.take k') (b.take k') + a[k']'hltA * b[k']'hltB) = true := by
      unfold u64InRange; exact decide_eq_true hsumFit
    have hgetA : (a.map CanonVal.u64)[k']? = some (.u64 (a[k']'hltA)) := by
      rw [List.getElem?_map, List.getElem?_eq_getElem hltA]; rfl
    have hgetB : (b.map CanonVal.u64)[k']? = some (.u64 (b[k']'hltB)) := by
      rw [List.getElem?_map, List.getElem?_eq_getElem hltB]; rfl
    have hStepVal :
        evalExpr (f' + 4) []
          (envBind [("result", resVal), ("a", .seq (a.map CanonVal.u64)), ("b", .seq (b.map CanonVal.u64))] "i" (.u64 k')) []
          (.binOp .mul (.index (.var "a") (.var "i")) (.index (.var "b") (.var "i"))) =
        some (.u64 (a[k']'hltA * b[k']'hltB)) := by
      let envI := envBind [("result", resVal), ("a", .seq (a.map CanonVal.u64)), ("b", .seq (b.map CanonVal.u64))] "i" (.u64 k')
      have hEA : evalExpr (f' + 3) [] envI [] (.index (.var "a") (.var "i")) = some (.u64 (a[k']'hltA)) := by
        change evalExpr ((f' + 2) + 1) [] envI [] (.index (.var "a") (.var "i")) = _
        unfold evalExpr; dsimp only
        have hvA : evalExpr (f' + 2) [] envI [] (.var "a") = some (.seq (a.map CanonVal.u64)) := by
          change evalExpr ((f' + 1) + 1) [] envI [] (.var "a") = _; unfold evalExpr; rfl
        have hvI : evalExpr (f' + 2) [] envI [] (.var "i") = some (.u64 k') := by
          change evalExpr ((f' + 1) + 1) [] envI [] (.var "i") = _; unfold evalExpr; rfl
        rw [hvA, hvI]; exact hgetA
      have hEB : evalExpr (f' + 3) [] envI [] (.index (.var "b") (.var "i")) = some (.u64 (b[k']'hltB)) := by
        change evalExpr ((f' + 2) + 1) [] envI [] (.index (.var "b") (.var "i")) = _
        unfold evalExpr; dsimp only
        have hvB : evalExpr (f' + 2) [] envI [] (.var "b") = some (.seq (b.map CanonVal.u64)) := by
          change evalExpr ((f' + 1) + 1) [] envI [] (.var "b") = _; unfold evalExpr; rfl
        have hvI : evalExpr (f' + 2) [] envI [] (.var "i") = some (.u64 k') := by
          change evalExpr ((f' + 1) + 1) [] envI [] (.var "i") = _; unfold evalExpr; rfl
        rw [hvB, hvI]; exact hgetB
      change evalExpr ((f' + 3) + 1) [] envI [] (.binOp .mul (.index (.var "a") (.var "i")) (.index (.var "b") (.var "i"))) = _
      unfold evalExpr; dsimp only
      rw [hEA, hEB]
      simp only [evalBinOp, hprodFit, ↓reduceIte]
    rw [hStepVal]
    simp only [hsumRange, ↓reduceIte, dotProductU16Spec_take_succ a b k' hltA hltB]
    rfl

/-- Exact canonical `ensure` proposition for `dot_product_u16` holds for `dotProductU16Spec a b`. -/
theorem dot_canon_ensure_holds (a b : List Nat) (ha : IsU16List a) (hb : IsU16List b)
    (hlen : a.length = b.length) (hle : a.length ≤ 64) :
    (toTransitionContract dotCanonBehavior).step []
      ("dot_product_u16", [.seq (a.map CanonVal.u64), .seq (b.map CanonVal.u64)])
      [] (.ok (.u64 (dotProductU16Spec a b))) [] := by
  refine ⟨rfl, rfl, rfl,
          [("a", .seq (a.map CanonVal.u64)), ("b", .seq (b.map CanonVal.u64))], rfl, rfl, ?_⟩
  unfold evalProp dotCanonPureSpec
  dsimp only [envBind]
  have hlenBound : (decide (a.length < 0) || decide (a.length > CANON_MAX_LIST_LEN)) = false := by
    unfold CANON_MAX_LIST_LEN; simp; omega
  have hsum := foldlM_dot_sum a b ha hb hlen hle 126 (by decide)
    (.u64 (dotProductU16Spec a b)) a.length (Nat.le_refl _)
  rw [List.take_length, show b.take a.length = b by rw [hlen]; exact List.take_length] at hsum
  let env := [("result", CanonVal.u64 (dotProductU16Spec a b)),
              ("a", .seq (a.map CanonVal.u64)), ("b", .seq (b.map CanonVal.u64))]
  change evalExpr (127 + 1) [] env []
    (.binOp .eq (.var "result")
      (.quant .sumQ "i" (.u64Lit 0) (.call "len" [.var "a"])
        (.binOp .mul (.index (.var "a") (.var "i")) (.index (.var "b") (.var "i"))))) = some (.bool true)
  unfold evalExpr; dsimp only
  have hres : evalExpr 127 [] env [] (.var "result") = some (.u64 (dotProductU16Spec a b)) := rfl
  have hlo : evalExpr 126 [] env [] (.u64Lit 0) = some (.u64 0) := rfl
  have hhi : evalExpr 126 [] env [] (.call "len" [.var "a"]) = some (.u64 a.length) := by
    unfold evalExpr; dsimp only
    simp only [List.mapM_cons, List.mapM_nil, pure, bind, Option.bind]
    unfold evalExpr; simp [env, envLookup, evalBuiltinCall]
  have hrhs : evalExpr 127 [] env []
      (.quant .sumQ "i" (.u64Lit 0) (.call "len" [.var "a"])
        (.binOp .mul (.index (.var "a") (.var "i")) (.index (.var "b") (.var "i")))) =
      some (.u64 (dotProductU16Spec a b)) := by
    unfold evalExpr; dsimp only
    rw [hlo, hhi]
    simp only [Nat.sub_zero, hlenBound, Bool.false_eq_true, ↓reduceIte]
    dsimp only [env]
    exact congrArg (Option.map CanonVal.u64) hsum
  rw [hres, hrhs]
  simp [evalBinOp, evalValEq]

/-- Representative input size for `dot_product_u16` equals `a.length`. -/
theorem dot_canon_input_size (a b : List Nat) (hlen : a.length = b.length) :
    wasmPureInputSize dotCanonPureSpec.params
      [.seq (a.map CanonVal.u64), .seq (b.map CanonVal.u64)] = a.length := by
  simp [wasmPureInputSize, wasmPureInputSize.go, dotCanonPureSpec, hlen]

/-- Non-vacuity witness for `dot_product_u16` (using concrete valid input `a = [1, 3], b = [2, 5] -> 17`). -/
theorem dot_canon_non_vacuous : NonVacuous dotCanonBehavior := by
  refine ⟨⟨[], rfl⟩,
          ⟨[], ("dot_product_u16", [.seq [.u64 1, .u64 3], .seq [.u64 2, .u64 5]]), [], .u64 17, [],
            ⟨[], rfl, ReachableFrom.refl []⟩,
            ⟨rfl, [("a", .seq [.u64 1, .u64 3]), ("b", .seq [.u64 2, .u64 5])], rfl, rfl⟩,
            ⟨rfl, [("a", .seq [.u64 1, .u64 3]), ("b", .seq [.u64 2, .u64 5])], rfl, rfl⟩,
            ⟨rfl, rfl, rfl, [("a", .seq [.u64 1, .u64 3]), ("b", .seq [.u64 2, .u64 5])], rfl, rfl, rfl⟩⟩,
          ?_⟩
  rintro ⟨s, i, _, hdom, hna⟩
  rcases hdom with ⟨hnm, pEnv, hp, _⟩
  exact False.elim (hna ⟨hnm, pEnv, hp, rfl⟩)

/-! ## 2. Scalar `wasm_int` Private-ABI `handle_frame` Module (`dotScalarFrameMod`) -/

/-- Exact scalar loop body (identical instruction sequence & local layout to `dotScalarLoopBody`).
    Locals: 0=`a_ptr`, 1=`b_ptr`, 2=`n`, 3=`i`, 4=`off`, 5=`acc`. -/
def dotScalarFrameLoopBody : List Instr :=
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

def dotScalarFrameFuncBody : FuncBody :=
  { locals := [{ count := 3, ty := .i32 }, { count := 1, ty := .i64 }]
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
      , .block .empty [.loop .empty dotScalarFrameLoopBody]
      , .i32_const 0x104000#32
      , .local_get 5
      , .i64_store { align := 3, offset := 0 }
      , .i32_const 8#32 ] }

/-- Real binary-encodable `wasm_int` private-ABI module for `dot_product_u16`. -/
def dotScalarFrameMod : WasmModule :=
  { types   := [{ params := [.i32, .i32], results := [.i32] }]
    funcs   := [0]
    memory  := some { minPages := 36, maxPages := 36 }
    exports := [ { name := "memory", desc := .mem 0 }
               , { name := "handle_frame", desc := .func 0 } ]
    codes   := [dotScalarFrameFuncBody] }

def dotScalarFrameBytes : List UInt8 := encodeModule dotScalarFrameMod

/-! ## 3. Decode/Encode Round-Trip & Validation Proofs -/

theorem dotScalarFrameMod_encodable : dotScalarFrameMod.Encodable := by
  refine ⟨by decide, ?_, by decide, by decide, ?_, by decide, ?_, by decide, ?_,
          by decide +kernel, by decide, ?_, by decide +kernel⟩
  · intro ft hft; simp [dotScalarFrameMod] at hft; subst hft; decide
  · intro f hf; simp [dotScalarFrameMod] at hf; subst hf; decide
  · intro lim hlim; simp [dotScalarFrameMod] at hlim; subst hlim; decide
  · intro e he; simp [dotScalarFrameMod] at he
    rcases he with rfl | rfl <;> exact ⟨by decide +kernel, by decide, by decide +kernel⟩
  · intro fb hfb; simp [dotScalarFrameMod] at hfb; subst hfb
    refine ⟨by decide, ?_, ?_, by decide +kernel⟩
    · intro d hd; simp [dotScalarFrameFuncBody] at hd; rcases hd with rfl | rfl <;> decide
    · simp [dotScalarFrameFuncBody, dotScalarFrameLoopBody, InstrsEncodable, Instr.Encodable]

theorem dotScalarFrameMod_decode_encode :
    decodeModule dotScalarFrameBytes = .ok dotScalarFrameMod :=
  decodeModule_encodeModule dotScalarFrameMod dotScalarFrameMod_encodable

private theorem valInstrs_step (m : WasmModule) (locs : Array ValType) (st st' : ValState)
    (i : Instr) (rest : List Instr) (h : validateInstr m locs st i = .ok st') :
    validateInstrs m locs st (i :: rest) = validateInstrs m locs st' rest := by
  simp only [validateInstrs, h, bind, Except.bind]

theorem dotScalarFrameMod_valid :
    validateModule dotScalarFrameMod = .ok { mod := dotScalarFrameMod } := by
  have hloop :
      validateInstrs dotScalarFrameMod #[.i32, .i32, .i32, .i32, .i32, .i64]
        { vals := [],
          ctrls := [{ kind := .loop, endTypes := [], height := 0, unreachable := false },
                    { kind := .block, endTypes := [], height := 0, unreachable := false },
                    { kind := .func, endTypes := [.i32], height := 0, unreachable := false }] }
        dotScalarFrameLoopBody =
      .ok { vals := [],
            ctrls := [{ kind := .loop, endTypes := [], height := 0, unreachable := true },
                      { kind := .block, endTypes := [], height := 0, unreachable := false },
                      { kind := .func, endTypes := [.i32], height := 0, unreachable := false }] } := by
    unfold dotScalarFrameLoopBody
    repeat (rw [valInstrs_step _ _ _ _ _ _ rfl])
    rfl
  have hblk :
      validateInstr dotScalarFrameMod #[.i32, .i32, .i32, .i32, .i32, .i64]
        { vals := [], ctrls := [{ kind := .func, endTypes := [.i32], height := 0, unreachable := false }] }
        (.block .empty [.loop .empty dotScalarFrameLoopBody]) =
      .ok { vals := [], ctrls := [{ kind := .func, endTypes := [.i32], height := 0, unreachable := false }] } := by
    simp only [validateInstr, validateInstrs, ValState.pushCtrl, BlockType.resultTypes,
               List.length_nil, bind, Except.bind, pure, Except.pure]
    rw [hloop]; rfl
  have hfn : validateFunc dotScalarFrameMod 0 dotScalarFrameFuncBody = .ok () := by
    unfold validateFunc
    have hty : dotScalarFrameMod.types[0]? = some { params := [.i32, .i32], results := [.i32] } := rfl
    rw [hty]; dsimp only
    have hloc : expandLocalTypes [.i32, .i32] dotScalarFrameFuncBody.locals =
        .ok #[.i32, .i32, .i32, .i32, .i32, .i64] := rfl
    rw [hloc]
    simp only [bind, Except.bind, dotScalarFrameFuncBody]
    repeat (first
      | rw [valInstrs_step _ _ _ _ _ _ hblk]
      | rw [valInstrs_step _ _ _ _ _ _ rfl])
    rfl
  unfold validateModule dotScalarFrameMod
  simp only [List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
             show ¬ (36 > 36) by decide, show ¬ (36 > MAX_WASM_PAGES) by decide,
             List.forIn_cons, List.forIn_nil, show ¬ (0 ≥ 1) by decide,
             validateFuncList, bind, Except.bind, pure, Except.pure]
  rfl

/-! ## 4. Memory Loading Helpers for Packed `Seq<BitVec<16>>` Input -/

theorem writeBytes_append (m : WasmMem) (base : Nat) (xs ys : List UInt8) :
    writeBytes m base (xs ++ ys) = writeBytes (writeBytes m base xs) (base + xs.length) ys := by
  induction xs generalizing m base with
  | nil => simp [writeBytes]
  | cons x rest ih =>
    simp only [List.cons_append, List.length_cons, writeBytes]
    rw [ih]
    have hidx : base + 1 + rest.length = base + (rest.length + 1) := by omega
    rw [hidx]

theorem loadBytesNat_2_eq (mem : WasmMem) (ea : Nat) (hfit : ea + 2 ≤ mem.bytes.size) :
    mem.loadBytesNat ea 2 =
      .ok ((mem.bytes.getD ea 0).toNat + (mem.bytes.getD (ea + 1) 0).toNat * 256) := by
  unfold WasmMem.loadBytesNat
  simp only [hfit, ↓reduceIte]
  unfold WasmMem.loadBytesNat.go
  unfold WasmMem.loadBytesNat.go
  unfold WasmMem.loadBytesNat.go
  simp only [Nat.add_zero]
  congr 1; omega

theorem loadBytesNat_4_eq (mem : WasmMem) (ea : Nat) (hfit : ea + 4 ≤ mem.bytes.size) :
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

theorem flatMap_encodeU16LE_length (ns : List Nat) :
    (ns.flatMap encodeU16LE).length = 2 * ns.length := by
  induction ns with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.flatMap_cons, List.length_append, encodeU16LE_length, List.length_cons, ih]
    omega

theorem flatMap_encodeU16LE_getElem (ns : List Nat) (i : Nat) (hi : i < ns.length) :
    (ns.flatMap encodeU16LE)[2 * i]'(by rw [flatMap_encodeU16LE_length]; omega) =
      UInt8.ofNat (ns[i]'hi % 256) ∧
    (ns.flatMap encodeU16LE)[2 * i + 1]'(by rw [flatMap_encodeU16LE_length]; omega) =
      UInt8.ofNat ((ns[i]'hi / 256) % 256) := by
  induction ns generalizing i with
  | nil => simp at hi
  | cons x rest ih =>
    cases i with
    | zero => simp [encodeU16LE]
    | succ i' =>
      have hi' : i' < rest.length := by simpa using hi
      have hsub := ih i' hi'
      simp only [List.flatMap_cons, encodeU16LE, List.cons_append, List.nil_append,
                 List.getElem_cons_succ, show 2 * (i' + 1) = (2 * i' + 1) + 1 by omega]
      exact hsub

private theorem list_getD_eq {α : Type} (xs : List α) (i : Nat) (d : α) (hi : i < xs.length) :
    xs.getD i d = xs[i]'hi := by
  simp [List.getD, List.getElem?_eq_getElem hi]

theorem load_u16_from_writeBytes_flatMap (mem : WasmMem) (base : Nat) (ns : List Nat)
    (hU16 : IsU16List ns) (hFit : base + 2 * ns.length ≤ mem.bytes.size)
    (i : Nat) (hi : i < ns.length) :
    (writeBytes mem base (ns.flatMap encodeU16LE)).loadBytesNat (base + 2 * i) 2 =
      .ok (ns[i]'hi) := by
  have hsz : (writeBytes mem base (ns.flatMap encodeU16LE)).bytes.size = mem.bytes.size :=
    writeBytes_size _ _ _
  rw [loadBytesNat_2_eq _ _ (by omega)]
  have hlen : (ns.flatMap encodeU16LE).length = 2 * ns.length := flatMap_encodeU16LE_length ns
  have h0 := writeBytes_getD_inside mem base (ns.flatMap encodeU16LE) (2 * i) (by omega) (by omega)
  have h1 := writeBytes_getD_inside mem base (ns.flatMap encodeU16LE) (2 * i + 1) (by omega) (by omega)
  have hidx1 : base + 2 * i + 1 = base + (2 * i + 1) := by omega
  rw [hidx1, h0, h1]
  have ⟨g0, g1⟩ := flatMap_encodeU16LE_getElem ns i hi
  rw [list_getD_eq _ _ _ (by omega), list_getD_eq _ _ _ (by omega), g0, g1]
  have hv : ns[i]'hi < 65536 := hU16 (ns[i]'hi) (List.getElem_mem hi)
  have hu8 : ∀ k : Nat, (UInt8.ofNat k).toNat = k % 256 := fun k => by
    simp [UInt8.ofNat, UInt8.toNat]
  rw [hu8, hu8]
  congr 1; omega

theorem load_u32_from_writeBytes (mem : WasmMem) (base : Nat) (x : BitVec 32)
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

/-- For packed `dot_product_u16` input written via `preparePrivateMem`, reading `n` at `0x2000`,
    `a[i]` at `0x2004 + 2*i`, and `b[i]` at `0x2008 + 2*n + 2*i` yields exact values! -/
theorem prepared_dot_loads (initMem : WasmMem) (a b : List Nat) (entropyBytes : List UInt8)
    (hlen : a.length = b.length) (hle : a.length ≤ 64)
    (haU16 : IsU16List a) (hbU16 : IsU16List b)
    (hSz : initMem.bytes.size = standardPrivateLayout.memBytes) :
    let inputBytes :=
      encodeU32LE (BitVec.ofNat 32 a.length) ++ a.flatMap encodeU16LE ++
      encodeU32LE (BitVec.ofNat 32 a.length) ++ b.flatMap encodeU16LE
    let m0 := preparePrivateMem standardPrivateLayout initMem [] inputBytes entropyBytes
    m0.loadBytesNat 0x002000 4 = .ok a.length ∧
    (∀ (i : Nat) (hi : i < a.length), m0.loadBytesNat (0x002004 + 2 * i) 2 = .ok (a[i]'hi)) ∧
    (∀ (i : Nat) (hi : i < a.length),
      m0.loadBytesNat (0x002008 + 2 * a.length + 2 * i) 2 = .ok (b[i]'(by omega))) := by
  intro inputBytes m0
  have hmemEq : standardPrivateLayout.memBytes = 2359296 := rfl
  have hALen : (a.flatMap encodeU16LE).length = 2 * a.length := flatMap_encodeU16LE_length a
  have hBLen : (b.flatMap encodeU16LE).length = 2 * b.length := flatMap_encodeU16LE_length b
  let m1 := writeBytes initMem 0x002000 (encodeU32LE (BitVec.ofNat 32 a.length))
  let m2 := writeBytes m1 0x002004 (a.flatMap encodeU16LE)
  let m3 := writeBytes m2 (0x002004 + 2 * a.length) (encodeU32LE (BitVec.ofNat 32 a.length))
  let m4 := writeBytes m3 (0x002008 + 2 * a.length) (b.flatMap encodeU16LE)
  have hm0Eq : m0 = writeBytes m4 0x20A000 entropyBytes := by
    dsimp only [m0, inputBytes, m1, m2, m3, m4]
    unfold preparePrivateMem
    simp only [writeBytes, standardPrivateLayout]
    rw [writeBytes_append, writeBytes_append, writeBytes_append]
    simp only [List.length_append, hALen, show (encodeU32LE (BitVec.ofNat 32 a.length)).length = 4 from rfl]
    have hidx : 0x002000 + (4 + 2 * a.length + 4) = 0x002008 + 2 * a.length := by omega
    have hidx2 : 0x002000 + (4 + 2 * a.length) = 0x002004 + 2 * a.length := by omega
    rw [hidx, hidx2]
  have hs1 : m1.bytes.size = 2359296 := by rw [writeBytes_size]; omega
  have hs2 : m2.bytes.size = 2359296 := by rw [writeBytes_size]; exact hs1
  have hs3 : m3.bytes.size = 2359296 := by rw [writeBytes_size]; exact hs2
  have hs4 : m4.bytes.size = 2359296 := by rw [writeBytes_size]; exact hs3
  have hs0' : (writeBytes m4 0x20A000 entropyBytes).bytes.size = 2359296 := by rw [writeBytes_size]; exact hs4
  refine ⟨?_, ?_, ?_⟩
  · rw [hm0Eq]
    rw [loadBytesNat_congr_pointwise (writeBytes m4 0x20A000 entropyBytes) m1 0x002000 4 (by omega) (by omega)]
    · have h := load_u32_from_writeBytes initMem 0x002000 (BitVec.ofNat 32 a.length) (by omega)
      have hnat : (BitVec.ofNat 32 a.length).toNat = a.length := by
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show a.length < 2 ^ 32 by omega)]
      simpa [m1, hnat] using h
    · intro k hk
      rw [writeBytes_getD_outside m4 0x20A000 entropyBytes _ (Or.inl (by omega))]
      rw [writeBytes_getD_outside m3 (0x002008 + 2 * a.length) _ _ (Or.inl (by omega))]
      rw [writeBytes_getD_outside m2 (0x002004 + 2 * a.length) _ _ (Or.inl (by omega))]
      rw [writeBytes_getD_outside m1 0x002004 _ _ (Or.inl (by omega))]
  · intro i hi
    rw [hm0Eq]
    rw [loadBytesNat_congr_pointwise (writeBytes m4 0x20A000 entropyBytes) m2 (0x002004 + 2 * i) 2 (by omega) (by omega)]
    · exact load_u16_from_writeBytes_flatMap m1 0x002004 a haU16 (by omega) i hi
    · intro k hk
      rw [writeBytes_getD_outside m4 0x20A000 entropyBytes _ (Or.inl (by omega))]
      rw [writeBytes_getD_outside m3 (0x002008 + 2 * a.length) _ _ (Or.inl (by omega))]
      rw [writeBytes_getD_outside m2 (0x002004 + 2 * a.length) _ _ (Or.inl (by omega))]
  · intro i hi
    have hiB : i < b.length := by omega
    rw [hm0Eq]
    rw [loadBytesNat_congr_pointwise (writeBytes m4 0x20A000 entropyBytes) m4 (0x002008 + 2 * a.length + 2 * i) 2 (by omega) (by omega)]
    · exact load_u16_from_writeBytes_flatMap m3 (0x002008 + 2 * a.length) b hbU16 (by omega) i hiB
    · intro k hk
      rw [writeBytes_getD_outside m4 0x20A000 entropyBytes _ (Or.inl (by omega))]

/-! ## 5. Exact Execution Theorem for `dotScalarFrameMod` -/

private def dotScalarFrameStepCost : WasmCostVec :=
  { alu := 20, mem := 2, branch := 2, mulDiv := 1, call := 0 }

private theorem arr6_get0 (v0 v1 v2 v3 v4 v5 : Val) : (#[v0, v1, v2, v3, v4, v5] : Array Val)[0]? = some v0 := rfl
private theorem arr6_get1 (v0 v1 v2 v3 v4 v5 : Val) : (#[v0, v1, v2, v3, v4, v5] : Array Val)[1]? = some v1 := rfl
private theorem arr6_get2 (v0 v1 v2 v3 v4 v5 : Val) : (#[v0, v1, v2, v3, v4, v5] : Array Val)[2]? = some v2 := rfl
private theorem arr6_get3 (v0 v1 v2 v3 v4 v5 : Val) : (#[v0, v1, v2, v3, v4, v5] : Array Val)[3]? = some v3 := rfl
private theorem arr6_get4 (v0 v1 v2 v3 v4 v5 : Val) : (#[v0, v1, v2, v3, v4, v5] : Array Val)[4]? = some v4 := rfl
private theorem arr6_get5 (v0 v1 v2 v3 v4 v5 : Val) : (#[v0, v1, v2, v3, v4, v5] : Array Val)[5]? = some v5 := rfl
private theorem arr6_size (v0 v1 v2 v3 v4 v5 : Val) : (#[v0, v1, v2, v3, v4, v5] : Array Val).size = 6 := rfl
private theorem arr6_set0 (v0 v1 v2 v3 v4 v5 v' : Val) : (#[v0, v1, v2, v3, v4, v5] : Array Val).set! 0 v' = #[v', v1, v2, v3, v4, v5] := rfl
private theorem arr6_set1 (v0 v1 v2 v3 v4 v5 v' : Val) : (#[v0, v1, v2, v3, v4, v5] : Array Val).set! 1 v' = #[v0, v', v2, v3, v4, v5] := rfl
private theorem arr6_set2 (v0 v1 v2 v3 v4 v5 v' : Val) : (#[v0, v1, v2, v3, v4, v5] : Array Val).set! 2 v' = #[v0, v1, v', v3, v4, v5] := rfl
private theorem arr6_set3 (v0 v1 v2 v3 v4 v5 v' : Val) : (#[v0, v1, v2, v3, v4, v5] : Array Val).set! 3 v' = #[v0, v1, v2, v', v4, v5] := rfl
private theorem arr6_set4 (v0 v1 v2 v3 v4 v5 v' : Val) : (#[v0, v1, v2, v3, v4, v5] : Array Val).set! 4 v' = #[v0, v1, v2, v3, v', v5] := rfl
private theorem arr6_set5 (v0 v1 v2 v3 v4 v5 v' : Val) : (#[v0, v1, v2, v3, v4, v5] : Array Val).set! 5 v' = #[v0, v1, v2, v3, v4, v'] := rfl

private theorem bv32_one_bne_zero : ((1#32 : BitVec 32) != 0#32) = true := rfl
private theorem bv32_zero_bne_zero : ((0#32 : BitVec 32) != 0#32) = false := rfl

private theorem runWasmObsAux_succ (m : WasmModule) (fuel : Nat) (st : ExecState) (revObs : List WasmObsEvent) :
    runWasmObsAux m (fuel + 1) st revObs =
      match stepWasmObs m st with
      | .cont st' evs => runWasmObsAux m fuel st' (evs.reverse ++ revObs)
      | .halt vals mem cost evs => .ok vals mem cost (evs.reverse ++ revObs).reverse
      | .trap kind mem cost evs => .trap kind mem cost (evs.reverse ++ revObs).reverse := rfl

private theorem bv32_shl1_small (k : Nat) (hk : 2 * k < 2 ^ 32) :
    BitVec.shiftLeft (BitVec.ofNat 32 k) ((1#32 : BitVec 32).toNat % 32) = BitVec.ofNat 32 (2 * k) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k < 2 ^ 32 by omega),
        Nat.mod_eq_of_lt hk, Nat.shiftLeft_eq]
  omega

private theorem bv32_add_ofNat_small (x y : Nat) (h : x + y < 2 ^ 32) :
    BitVec.ofNat 32 x + BitVec.ofNat 32 y = BitVec.ofNat 32 (x + y) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show x < 2 ^ 32 by omega),
        Nat.mod_eq_of_lt (show y < 2 ^ 32 by omega), Nat.mod_eq_of_lt h]

private theorem dotScalarFrame_iter_step
    (mem : WasmMem) (a b : List Nat) (hlen : a.length = b.length) (hle : a.length ≤ 64)
    (hLoadA : ∀ (i : Nat) (hi : i < a.length), mem.loadBytesNat (0x002004 + 2 * i) 2 = .ok (a[i]'hi))
    (hLoadB : ∀ (i : Nat) (hi : i < a.length), mem.loadBytesNat (0x002008 + 2 * a.length + 2 * i) 2 = .ok (b[i]'(by omega)))
    (i : Nat) (hi : i < a.length) (off : BitVec 32) (acc : BitVec 64)
    (cost : WasmCostVec) (restLabels : List LabelFrame) (fuel : Nat) (revObs : List WasmObsEvent) :
    let aPtr : BitVec 32 := 0x002004#32
    let bPtr : BitVec 32 := BitVec.ofNat 32 (0x002008 + 2 * a.length)
    let locs0 : Array Val := #[.i32 aPtr, .i32 bPtr, .i32 (BitVec.ofNat 32 a.length),
                               .i32 (BitVec.ofNat 32 i), .i32 off, .i64 acc]
    let lf0 : LabelFrame := { kind := .loop dotScalarFrameLoopBody, arity := 0, resultArity := 0,
                              vals := [], rest := dotScalarFrameLoopBody }
    let st0 : ExecState := { mem := mem, cost := cost,
                             frames := [{ locals := locs0, resultArity := 1, labels := lf0 :: restLabels }] }
    let locs1 : Array Val := #[.i32 aPtr, .i32 bPtr, .i32 (BitVec.ofNat 32 a.length),
                               .i32 (BitVec.ofNat 32 (i + 1)), .i32 (BitVec.ofNat 32 (2 * i)),
                               .i64 (acc + BitVec.ofNat 64 (a[i]'hi) * BitVec.ofNat 64 (b[i]'(by omega)))]
    let st1 : ExecState := { mem := mem, cost := cost.add dotScalarFrameStepCost,
                             frames := [{ locals := locs1, resultArity := 1, labels := lf0 :: restLabels }] }
    let evs : List WasmObsEvent :=
      [ .branch false
      , .memLoad (0x002004 + 2 * i) 2
      , .memLoad (0x002008 + 2 * a.length + 2 * i) 2
      , .br 0 ]
    runWasmObsAux dotScalarFrameMod (fuel + 25) st0 revObs =
      runWasmObsAux dotScalarFrameMod fuel st1 (evs.reverse ++ revObs) := by
  intro aPtr bPtr locs0 lf0 st0 locs1 st1 evs
  have hnotge : ¬ ((BitVec.ofNat 32 i).toNat ≥ (BitVec.ofNat 32 a.length).toNat) := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2 ^ 32 by omega),
          Nat.mod_eq_of_lt (show a.length < 2 ^ 32 by omega)]; omega
  have hshl := bv32_shl1_small i (by omega)
  have haEa : (aPtr + BitVec.ofNat 32 (2 * i)).toNat + 0 = 0x002004 + 2 * i := by
    change (BitVec.ofNat 32 0x002004 + BitVec.ofNat 32 (2 * i)).toNat + 0 = 0x002004 + 2 * i
    rw [bv32_add_ofNat_small 0x002004 (2 * i) (by omega), Nat.add_zero]
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 0x002004 + 2 * i < 2 ^ 32 by omega)]
  have hbEa : (bPtr + BitVec.ofNat 32 (2 * i)).toNat + 0 = 0x002008 + 2 * a.length + 2 * i := by
    dsimp only [bPtr]
    rw [bv32_add_ofNat_small (0x002008 + 2 * a.length) (2 * i) (by omega), Nat.add_zero]
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 0x002008 + 2 * a.length + 2 * i < 2 ^ 32 by omega)]
  have hinc : BitVec.ofNat 32 i + 1#32 = BitVec.ofNat 32 (i + 1) := by
    simpa using bv32_add_ofNat_small i 1 (by omega)
  simp only [dotScalarFrameLoopBody, st0, lf0, locs0, st1, locs1, evs]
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
  rw [show fuel + 13 = (fuel + 12) + 1 by omega, runWasmObsAux_succ]; simp only [stepWasmObs, execLoad, updateTopLabel, haEa, hLoadA i hi]
  rw [show fuel + 12 = (fuel + 11) + 1 by omega, runWasmObsAux_succ]; simp only [stepWasmObs, arr6_get1, updateTopLabel]
  rw [show fuel + 11 = (fuel + 10) + 1 by omega, runWasmObsAux_succ]; simp only [stepWasmObs, arr6_get4, updateTopLabel]
  rw [show fuel + 10 = (fuel + 9) + 1 by omega, runWasmObsAux_succ]; simp only [stepWasmObs, updateTopLabel]
  rw [show fuel + 9 = (fuel + 8) + 1 by omega, runWasmObsAux_succ]; simp only [stepWasmObs, execLoad, updateTopLabel, hbEa, hLoadB i hi]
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
      { alu := 1 }).add { alu := 1 }).add { branch := 1 } = cost.add dotScalarFrameStepCost := by
    cases cost; simp [WasmCostVec.add, dotScalarFrameStepCost]
  simp only [hcost, List.nil_append, List.reverse_cons, List.reverse_nil,
             List.cons_append, List.take_zero, List.drop_succ_cons, List.drop_zero,
             ↓reduceIte, Nat.not_lt_zero]

private theorem bv64_mul_ofNat (x y : Nat) :
    BitVec.ofNat 64 x * BitVec.ofNat 64 y = BitVec.ofNat 64 (x * y) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_mod]

private theorem bv64_add_ofNat (x y : Nat) :
    BitVec.ofNat 64 x + BitVec.ofNat 64 y = BitVec.ofNat 64 (x + y) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod]

/-- Exact per-axis loop induction for `dotScalarFrameMod` finishing with `i64.store(0x104000, acc); return 8`. -/
private theorem dotScalarFrame_loop_ind
    (mem finalMem : WasmMem) (a b : List Nat) (hlen : a.length = b.length) (hle : a.length ≤ 64)
    (hLoadA : ∀ (i : Nat) (hi : i < a.length), mem.loadBytesNat (0x002004 + 2 * i) 2 = .ok (a[i]'hi))
    (hLoadB : ∀ (i : Nat) (hi : i < a.length), mem.loadBytesNat (0x002008 + 2 * a.length + 2 * i) 2 = .ok (b[i]'(by omega)))
    (hStore : mem.storeBytesNat 0x104000 8 (BitVec.ofNat 64 (dotProductU16Spec a b)).toNat = .ok finalMem)
    (blockFrame funcFrame : LabelFrame)
    (hblk : blockFrame.kind = .block ∧ blockFrame.arity = 0)
    (hfunc : funcFrame =
      { kind := .func, arity := 1, resultArity := 1, vals := [],
        rest := [.i32_const 0x104000#32, .local_get 5, .i64_store { align := 3, offset := 0 }, .i32_const 8#32] }) :
    ∀ (rem i : Nat), i + rem = a.length → ∀ (off : BitVec 32)
      (cost : WasmCostVec) (revObs : List WasmObsEvent) (fuel : Nat),
      25 * rem + 9 ≤ fuel →
      let aPtr : BitVec 32 := 0x002004#32
      let bPtr : BitVec 32 := BitVec.ofNat 32 (0x002008 + 2 * a.length)
      let acc := BitVec.ofNat 64 (dotProductU16Spec (a.take i) (b.take i))
      let locs : Array Val := #[.i32 aPtr, .i32 bPtr, .i32 (BitVec.ofNat 32 a.length),
                                .i32 (BitVec.ofNat 32 i), .i32 off, .i64 acc]
      let lf : LabelFrame := { kind := .loop dotScalarFrameLoopBody, arity := 0, resultArity := 0,
                               vals := [], rest := dotScalarFrameLoopBody }
      let st : ExecState := { mem := mem, cost := cost,
                              frames := [{ locals := locs, resultArity := 1, labels := [lf, blockFrame, funcFrame] }] }
      ∃ finalObs,
        runWasmObsAux dotScalarFrameMod fuel st revObs =
          .ok [.i32 8#32] finalMem
            { alu := cost.alu + 20 * rem + 6
              mem := cost.mem + 2 * rem + 1
              branch := cost.branch + 2 * rem + 1
              mulDiv := cost.mulDiv + rem
              call := cost.call } finalObs := by
  intro rem
  induction rem with
  | zero =>
    intro i hsum off cost revObs fuel hfuel
    have hiEq : i = a.length := by omega
    subst hiEq
    have hge : (BitVec.ofNat 32 a.length).toNat ≥ (BitVec.ofNat 32 a.length).toNat := Nat.le_refl _
    have htakeA : a.take a.length = a := List.take_length
    have htakeB : b.take a.length = b := by rw [hlen]; exact List.take_length
    obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 9 := ⟨fuel - 9, by omega⟩
    dsimp only
    rw [htakeA, htakeB, hfunc]
    rw [show f' + 9 = (f' + 8) + 1 by omega, runWasmObsAux_succ]; simp only [stepWasmObs, dotScalarFrameLoopBody, arr6_get3, updateTopLabel]
    rw [show f' + 8 = (f' + 7) + 1 by omega, runWasmObsAux_succ]; simp only [stepWasmObs, arr6_get2, updateTopLabel]
    rw [show f' + 7 = (f' + 6) + 1 by omega, runWasmObsAux_succ]; simp only [stepWasmObs, updateTopLabel, boolToI32, decide_eq_true hge, ↓reduceIte]
    rw [show f' + 6 = (f' + 5) + 1 by omega, runWasmObsAux_succ]
    simp only [stepWasmObs, bv32_one_bne_zero, ↓reduceIte, execBranch, List.getElem?_cons_succ, List.getElem?_cons_zero,
               hblk.1, hblk.2, Nat.not_lt_zero, List.take_zero, List.drop_succ_cons,
               List.drop_zero, List.nil_append]
    rw [show f' + 5 = (f' + 4) + 1 by omega, runWasmObsAux_succ]; simp only [stepWasmObs, updateTopLabel]
    rw [show f' + 4 = (f' + 3) + 1 by omega, runWasmObsAux_succ]; simp only [stepWasmObs, arr6_get5, updateTopLabel]
    rw [show f' + 3 = (f' + 2) + 1 by omega, runWasmObsAux_succ]; simp only [stepWasmObs, execStore64, show (0x104000#32 : BitVec 32).toNat + 0 = 0x104000 by decide, hStore, updateTopLabel]
    rw [show f' + 2 = (f' + 1) + 1 by omega, runWasmObsAux_succ]; simp only [stepWasmObs, updateTopLabel]
    rw [runWasmObsAux_succ]
    simp only [stepWasmObs, finishCallFrame, List.length_cons, List.length_nil,
               Nat.not_lt_of_ge (Nat.le_refl 1), ↓reduceIte, List.take_succ_cons, List.take_zero,
               List.reverse_cons, List.reverse_nil, List.nil_append]
    have hcostEq :
        ((((((((cost.add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { branch := 1 }).add
          { alu := 1 }).add { alu := 1 }).add { mem := 1 }).add { alu := 1 }) =
        { alu := cost.alu + 20 * 0 + 6, mem := cost.mem + 2 * 0 + 1,
          branch := cost.branch + 2 * 0 + 1, mulDiv := cost.mulDiv + 0, call := cost.call } := by
      cases cost; simp [WasmCostVec.add]
    rw [hcostEq]
    exact ⟨_, rfl⟩
  | succ rem' ih =>
    intro i hsum off cost revObs fuel hfuel
    have hi : i < a.length := by omega
    have hiB : i < b.length := by omega
    obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 25 := ⟨fuel - 25, by omega⟩
    dsimp only
    rw [dotScalarFrame_iter_step mem a b hlen hle hLoadA hLoadB i hi off _ cost [blockFrame, funcFrame] f' revObs]
    have haccEq :
        BitVec.ofNat 64 (dotProductU16Spec (a.take i) (b.take i)) +
          BitVec.ofNat 64 (a[i]'hi) * BitVec.ofNat 64 (b[i]'hiB) =
        BitVec.ofNat 64 (dotProductU16Spec (a.take (i + 1)) (b.take (i + 1))) := by
      rw [bv64_mul_ofNat, bv64_add_ofNat, dotProductU16Spec_take_succ a b i hi hiB]
    rw [haccEq]
    obtain ⟨fo, hrun⟩ :=
      ih (i + 1) (by omega) (BitVec.ofNat 32 (2 * i)) (cost.add dotScalarFrameStepCost) _ f' (by omega)
    refine ⟨fo, ?_⟩
    rw [hrun]
    have hcostEq :
        ({ alu := (cost.add dotScalarFrameStepCost).alu + 20 * rem' + 6
           mem := (cost.add dotScalarFrameStepCost).mem + 2 * rem' + 1
           branch := (cost.add dotScalarFrameStepCost).branch + 2 * rem' + 1
           mulDiv := (cost.add dotScalarFrameStepCost).mulDiv + rem'
           call := (cost.add dotScalarFrameStepCost).call } : WasmCostVec) =
        { alu := cost.alu + 20 * (rem' + 1) + 6
          mem := cost.mem + 2 * (rem' + 1) + 1
          branch := cost.branch + 2 * (rem' + 1) + 1
          mulDiv := cost.mulDiv + (rem' + 1)
          call := cost.call } := by
      cases cost; simp only [WasmCostVec.add, dotScalarFrameStepCost]; congr 1 <;> omega
    rw [hcostEq]

/-- Top-level exact private-ABI execution theorem for `dotScalarFrameMod` (`wasm_int`). -/
theorem dotScalarFrame_exec_exact (initMem : WasmMem) (a b : List Nat) (entropyBytes : List UInt8)
    (hlen : a.length = b.length) (hle : a.length ≤ 64)
    (haU16 : IsU16List a) (hbU16 : IsU16List b)
    (hSz : initMem.bytes.size = standardPrivateLayout.memBytes)
    (hEnt : entropyBytes.length ≤ standardPrivateLayout.entropyRegion.len) :
    let inputBytes :=
      encodeU32LE (BitVec.ofNat 32 a.length) ++ a.flatMap encodeU16LE ++
      encodeU32LE (BitVec.ofNat 32 a.length) ++ b.flatMap encodeU16LE
    let m0 := preparePrivateMem standardPrivateLayout initMem [] inputBytes entropyBytes
    ∃ finalMem,
      execModule dotScalarFrameMod "handle_frame"
        [.i32 0#32, .i32 (BitVec.ofNat 32 inputBytes.length)] m0 2000 =
        .ok [.i32 8#32] finalMem
          { alu := 20 * a.length + 22
            mem := 2 * a.length + 2
            branch := 2 * a.length + 5
            mulDiv := a.length
            call := 0 } ∧
      finalMem.bytes.size = standardPrivateLayout.memBytes ∧
      readBytes finalMem standardPrivateLayout.outputRegion.base 8 =
        encodeU64LE (BitVec.ofNat 64 (dotProductU16Spec a b)) ∧
      readBytes finalMem standardPrivateLayout.secretRegion.base standardPrivateLayout.secretRegion.len =
        readBytes initMem standardPrivateLayout.secretRegion.base standardPrivateLayout.secretRegion.len := by
  intro inputBytes m0
  have hmemEq : standardPrivateLayout.memBytes = 2359296 := rfl
  have hm0sz : m0.bytes.size = 2359296 := by rw [preparePrivateMem_size]; omega
  have hInLen : inputBytes.length = 8 + 4 * a.length := by
    dsimp only [inputBytes]
    simp only [List.length_append, flatMap_encodeU16LE_length,
               show (encodeU32LE (BitVec.ofNat 32 a.length)).length = 4 from rfl]
    omega
  have hNotLt8 : ¬ ((BitVec.ofNat 32 inputBytes.length).toNat < (8#32 : BitVec 32).toNat) := by
    rw [hInLen]
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 8 + 4 * a.length < 2 ^ 32 by omega)]
  have ⟨hLoadN0, hLoadA0, hLoadB0⟩ := prepared_dot_loads initMem a b entropyBytes hlen hle haU16 hbU16 hSz
  have hLoadN : m0.loadBytesNat 0x002000 4 = .ok a.length := hLoadN0
  have hLoadA : ∀ (i : Nat) (hi : i < a.length), m0.loadBytesNat (0x002004 + 2 * i) 2 = .ok (a[i]'hi) := hLoadA0
  have hLoadB : ∀ (i : Nat) (hi : i < a.length), m0.loadBytesNat (0x002008 + 2 * a.length + 2 * i) 2 = .ok (b[i]'(by omega)) := hLoadB0
  have hStore := storeBytesNat_8_u64_readBytes m0 0x104000 (BitVec.ofNat 64 (dotProductU16Spec a b)) (by omega)
  rcases hStore with ⟨finalMem, hStoreOk, hFinalSz, _, hOutRead, hStoreOutside⟩
  have hshlN := bv32_shl1_small a.length (by omega)
  have hbPtrEq : (0x002008#32 : BitVec 32) + BitVec.ofNat 32 (2 * a.length) =
      BitVec.ofNat 32 (0x002008 + 2 * a.length) :=
    bv32_add_ofNat_small 0x002008 (2 * a.length) (by omega)
  refine ⟨finalMem, ?_, by omega, hOutRead, ?_⟩
  · unfold execModule execModuleObs
    have hfind : findExportedFunc dotScalarFrameMod "handle_frame" = some 0 := rfl
    have hinit : initExecState dotScalarFrameMod 0 [.i32 0#32, .i32 (BitVec.ofNat 32 inputBytes.length)] m0 =
        some { mem := m0, cost := WasmCostVec.zero,
               frames := [{ locals := #[.i32 0#32, .i32 (BitVec.ofNat 32 inputBytes.length), .i32 0#32, .i32 0#32, .i32 0#32, .i64 0#64],
                            resultArity := 1,
                            labels := [{ kind := .func, arity := 1, resultArity := 1, vals := [],
                                         rest := dotScalarFrameFuncBody.body }] }] } := rfl
    rw [hfind]; dsimp only; rw [hinit]
    dsimp only [runWasmObs, dotScalarFrameFuncBody]
    -- Execute 23 prologue + block/loop entry steps (2000 -> 1977)
    rw [show (2000 : Nat) = 1999 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, arr6_get0, updateTopLabel]
    rw [show (1999 : Nat) = 1998 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, updateTopLabel]
    rw [show (1998 : Nat) = 1997 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, updateTopLabel, boolToI32]
    rw [show (1997 : Nat) = 1996 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, bv32_zero_bne_zero, Bool.false_eq_true, ↓reduceIte, Option.getD, BlockType.arity]
    rw [show (1996 : Nat) = 1995 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, List.take_zero, List.nil_append, Nat.not_lt_zero, ↓reduceIte]
    rw [show (1995 : Nat) = 1994 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, arr6_get1, updateTopLabel]
    rw [show (1994 : Nat) = 1993 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, updateTopLabel]
    rw [show (1993 : Nat) = 1992 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, updateTopLabel, boolToI32, decide_eq_false hNotLt8, Bool.false_eq_true, ↓reduceIte]
    rw [show (1992 : Nat) = 1991 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, bv32_zero_bne_zero, Bool.false_eq_true, ↓reduceIte, Option.getD, BlockType.arity]
    rw [show (1991 : Nat) = 1990 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, List.take_zero, List.nil_append, Nat.not_lt_zero, ↓reduceIte]
    rw [show (1990 : Nat) = 1989 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, updateTopLabel]
    rw [show (1989 : Nat) = 1988 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, execLoad, show (0x002000#32 : BitVec 32).toNat + 0 = 0x002000 by decide, hLoadN, updateTopLabel]
    rw [show (1988 : Nat) = 1987 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, arr6_size, show (2 : Nat) < 6 by decide, ↓reduceIte, arr6_set2]
    rw [show (1987 : Nat) = 1986 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, updateTopLabel]
    rw [show (1986 : Nat) = 1985 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, arr6_size, show (0 : Nat) < 6 by decide, ↓reduceIte, arr6_set0]
    rw [show (1985 : Nat) = 1984 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, updateTopLabel]
    rw [show (1984 : Nat) = 1983 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, arr6_get2, updateTopLabel]
    rw [show (1983 : Nat) = 1982 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, updateTopLabel]
    rw [show (1982 : Nat) = 1981 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, updateTopLabel, hshlN]
    rw [show (1981 : Nat) = 1980 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, updateTopLabel, hbPtrEq]
    rw [show (1980 : Nat) = 1979 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, arr6_size, show (1 : Nat) < 6 by decide, ↓reduceIte, arr6_set1]
    rw [show (1979 : Nat) = 1978 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, BlockType.arity]
    rw [show (1978 : Nat) = 1977 + 1 by rfl, runWasmObsAux_succ]; simp only [stepWasmObs, BlockType.arity]
    let blkFr : LabelFrame := { kind := .block, arity := 0, resultArity := 0, vals := [], rest := [] }
    let fnFr : LabelFrame :=
      { kind := .func, arity := 1, resultArity := 1, vals := [],
        rest := [.i32_const 0x104000#32, .local_get 5, .i64_store { align := 3, offset := 0 }, .i32_const 8#32] }
    have hpreCost :
        ((((((((((((((((((((WasmCostVec.zero.add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { branch := 1 }).add
          { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { branch := 1 }).add { alu := 1 }).add { mem := 1 }).add
          { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add
          { alu := 1 }).add { alu := 1 }).add { alu := 1 }).add { branch := 1 }).add { branch := 1 } =
        ({ alu := 16, mem := 1, branch := 4, mulDiv := 0, call := 0 } : WasmCostVec) := rfl
    obtain ⟨fo, hrun⟩ :=
      dotScalarFrame_loop_ind m0 finalMem a b hlen hle hLoadA hLoadB hStoreOk
        blkFr fnFr ⟨rfl, rfl⟩ rfl a.length 0 (by omega) 0#32
        { alu := 16, mem := 1, branch := 4, mulDiv := 0, call := 0 }
        ([WasmObsEvent.memLoad 0x002000 4, WasmObsEvent.branch false, WasmObsEvent.branch false])
        1977 (by omega)
    have hzeroTake : BitVec.ofNat 64 (dotProductU16Spec (a.take 0) (b.take 0)) = 0#64 := rfl
    have hzero32 : BitVec.ofNat 32 0 = 0#32 := rfl
    rw [hzeroTake, hzero32] at hrun
    have hcostFin :
        ({ alu := 16 + 20 * a.length + 6, mem := 1 + 2 * a.length + 1,
           branch := 4 + 2 * a.length + 1, mulDiv := 0 + a.length, call := 0 } : WasmCostVec) =
        { alu := 20 * a.length + 22, mem := 2 * a.length + 2,
          branch := 2 * a.length + 5, mulDiv := a.length, call := 0 } := by
      congr 1 <;> omega
    rw [hcostFin] at hrun
    have hobsEq :
        ([WasmObsEvent.memLoad 0x002000 4].reverse ++ ([WasmObsEvent.branch false].reverse ++ ([WasmObsEvent.branch false].reverse ++ []))) =
        [WasmObsEvent.memLoad 0x002000 4, WasmObsEvent.branch false, WasmObsEvent.branch false] := rfl
    have hrun' :
        runWasmObsAux dotScalarFrameMod 1977
          { mem := m0,
            cost := { alu := 16, mem := 1, branch := 4, mulDiv := 0, call := 0 },
            frames := [{ locals := #[.i32 0x002004#32, .i32 (BitVec.ofNat 32 (0x002008 + 2 * a.length)),
                                     .i32 (BitVec.ofNat 32 a.length), .i32 0#32, .i32 0#32, .i64 0#64],
                         resultArity := 1,
                         labels := [{ kind := .loop dotScalarFrameLoopBody, arity := 0, resultArity := 0,
                                      vals := [], rest := dotScalarFrameLoopBody },
                                    blkFr, fnFr] }] }
          [WasmObsEvent.memLoad 0x002000 4, WasmObsEvent.branch false, WasmObsEvent.branch false] =
        .ok [.i32 8#32] finalMem
          { alu := 20 * a.length + 22, mem := 2 * a.length + 2,
            branch := 2 * a.length + 5, mulDiv := a.length, call := 0 } fo := by
      simpa [blkFr, fnFr] using hrun
    simp only [hpreCost, List.reverse_nil, List.nil_append, List.reverse_cons, List.cons_append]
    change eraseObs (runWasmObsAux dotScalarFrameMod 1977 _ _) = _
    rw [hrun']
    rfl
  · have hSec1 : readBytes finalMem standardPrivateLayout.secretRegion.base standardPrivateLayout.secretRegion.len =
        readBytes m0 standardPrivateLayout.secretRegion.base standardPrivateLayout.secretRegion.len := by
      apply readBytes_eq_of_pointwise
      intro k hk
      apply hStoreOutside
      right
      simp only [standardPrivateLayout] at hk ⊢; omega
    rw [hSec1]
    exact preparePrivateMem_preserves_secret standardPrivateLayout_valid initMem []
      inputBytes entropyBytes (by decide) (by rw [hInLen]; simp only [standardPrivateLayout]; omega) hEnt

end WrelaTargets.Wasm.SimdWorkloads.DotProductScalarFrame
