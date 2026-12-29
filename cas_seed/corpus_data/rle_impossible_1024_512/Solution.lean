/-
  Zero-sorry 6-kernel impossibility refutation for `specs/algorithms/rle_impossible_1024_512.wrela`.
  Exhibits the 513-byte alternating witness [0, 1, 0, 1, ..., 0] requiring strictly
  513 > 512 runs, proving NO RV64IM binary and cost bound can satisfy TotalCorrectRv64.
-/
import WrelaCore.Core.Canonical

open WrelaCore.Isa.Rv64
open WrelaCore.Semantics
open WrelaCore.Constitution
open WrelaCore.Core.RelationalContract
open WrelaCore.Core.Canonical

def canonicalBehavior : WrelaCore.Core.Canonical.CanonBehavior :=
  WrelaCore.Core.Canonical.CanonBehavior.pure { name := "rle_impossible_1024_512", params := [{ name := "raw", ty := (WrelaCore.Core.Canonical.CanonType.seq WrelaCore.Core.Canonical.CanonType.u8 0 1024) }], retTy := WrelaCore.Core.Canonical.CanonType.u64, dom := (WrelaCore.Core.Canonical.CanonExpr.quant WrelaCore.Core.Canonical.CanonQuantKind.forallQ "i" (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) (WrelaCore.Core.Canonical.CanonExpr.call "len" [(WrelaCore.Core.Canonical.CanonExpr.var "raw")]) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.index (WrelaCore.Core.Canonical.CanonExpr.var "raw") (WrelaCore.Core.Canonical.CanonExpr.var "i")) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 255))), accept := (WrelaCore.Core.Canonical.CanonExpr.boolLit true), ensure := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "result") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 512)) (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.call "len" [(WrelaCore.Core.Canonical.CanonExpr.var "raw")]) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "result") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.ge (WrelaCore.Core.Canonical.CanonExpr.var "result") (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1) (WrelaCore.Core.Canonical.CanonExpr.quant WrelaCore.Core.Canonical.CanonQuantKind.countQ "i" (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.sub (WrelaCore.Core.Canonical.CanonExpr.call "len" [(WrelaCore.Core.Canonical.CanonExpr.var "raw")]) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.ne (WrelaCore.Core.Canonical.CanonExpr.index (WrelaCore.Core.Canonical.CanonExpr.var "raw") (WrelaCore.Core.Canonical.CanonExpr.var "i")) (WrelaCore.Core.Canonical.CanonExpr.index (WrelaCore.Core.Canonical.CanonExpr.var "raw") (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.var "i") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1))))))))), tie := WrelaCore.Core.Canonical.CanonTiePolicy.smallest }

section RleImpossibleProof

private def alt513Words : List Word :=
  (List.range 513).map (fun i => BitVec.ofNat 64 (i % 2))

private def alt513Vals : List CanonVal :=
  alt513Words.map wordToCanonVal

private theorem alt513Words_length : alt513Words.length = 513 := by
  simp [alt513Words]

private theorem alt513Vals_length : alt513Vals.length = 513 := by
  simp [alt513Vals, alt513Words]

private theorem alt513Vals_getElem? (i : Nat) (hi : i < 513) :
    alt513Vals[i]? = some (.u64 (i % 2)) := by
  have hi' : i < alt513Vals.length := by rw [alt513Vals_length]; exact hi
  rw [List.getElem?_eq_getElem hi']
  simp only [alt513Vals, alt513Words, List.getElem_map, List.getElem_range, wordToCanonVal,
    BitVec.toNat_ofNat]
  have hmod : i % 2 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hmod]

private theorem foldlM_forall_true {α : Type} (xs : List α) (f : α → Option CanonVal)
    (hf : ∀ x ∈ xs, f x = some (.bool true)) :
    xs.foldlM (fun (acc : Bool) x =>
      if !acc then some false
      else match f x with | some (.bool b) => some b | _ => none) true = some true := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.foldlM_cons, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      hf a (List.Mem.head _), Option.bind_eq_bind, Option.bind_some]
    exact ih (fun x hx => hf x (List.Mem.tail _ hx))

private theorem foldlM_count_all_true {α : Type} (xs : List α) (f : α → Option CanonVal)
    (hf : ∀ x ∈ xs, f x = some (.bool true)) :
    ∀ acc : Nat,
      xs.foldlM (fun acc x =>
        match f x with
        | some (.bool true) => some (acc + 1)
        | some (.bool false) => some acc
        | _ => none) acc = some (acc + xs.length) := by
  induction xs with
  | nil => intro acc; simp
  | cons a rest ih =>
    intro acc
    simp only [List.foldlM_cons, hf a (List.Mem.head _), Option.bind_eq_bind, Option.bind_some,
      List.length_cons]
    rw [ih (fun x hx => hf x (List.Mem.tail _ hx)) (acc + 1)]
    congr 1
    omega

private theorem eval_binOp_step (f : Nat) (o c n : CanonEnv) (op : CanonBinOp)
    (l r : CanonExpr) (vl vr : CanonVal)
    (hl : evalExpr f o c n l = some vl) (hr : evalExpr f o c n r = some vr) :
    evalExpr (f + 1) o c n (.binOp op l r) = evalBinOp op vl vr := by
  show (match evalExpr f o c n l, evalExpr f o c n r with
        | some lv, some rv => evalBinOp op lv rv
        | _, _ => none) = evalBinOp op vl vr
  rw [hl, hr]

private theorem eval_ifE_step (f : Nat) (o c n : CanonEnv) (cond t e : CanonExpr) (b : Bool)
    (hc : evalExpr f o c n cond = some (.bool b)) :
    evalExpr (f + 1) o c n (.ifE cond t e) =
      if b then evalExpr f o c n t else evalExpr f o c n e := by
  show (match evalExpr f o c n cond with
        | some (.bool true) => evalExpr f o c n t
        | some (.bool false) => evalExpr f o c n e
        | _ => none) = _
  rw [hc]
  cases b <;> rfl

private theorem eval_len_var (f : Nat) (o c n : CanonEnv) (nm : String) (xs : List CanonVal)
    (hl : envLookup c nm = some (.seq xs)) :
    evalExpr (f + 2) o c n (.call "len" [.var nm]) = some (.u64 xs.length) := by
  show (match [CanonExpr.var nm].mapM (evalExpr (f + 1) o c n) with
        | some vs => evalBuiltinCall "len" vs
        | none => none) = _
  have hv : evalExpr (f + 1) o c n (.var nm) = some (.seq xs) := hl
  simp only [List.mapM, List.mapM.loop, hv, Option.bind_eq_bind, Option.bind_some,
    List.reverse_cons, List.reverse_nil, List.nil_append, evalBuiltinCall]
  rfl

private theorem eval_index_step (f : Nat) (o c n : CanonEnv) (base idx : CanonExpr)
    (xs : List CanonVal) (k : Nat)
    (hb : evalExpr f o c n base = some (.seq xs))
    (hi : evalExpr f o c n idx = some (.u64 k)) :
    evalExpr (f + 1) o c n (.index base idx) = xs[k]? := by
  show (match evalExpr f o c n base, evalExpr f o c n idx with
        | some (.seq ys), some (.u64 i) => ys[i]?
        | _, _ => none) = xs[k]?
  rw [hb, hi]

private theorem eval_quant_forall_true (f : Nat) (o c n : CanonEnv) (vnm : String)
    (loE hiE body : CanonExpr) (loN hiN : Nat)
    (hlo : evalExpr f o c n loE = some (.u64 loN))
    (hhi : evalExpr f o c n hiE = some (.u64 hiN))
    (hloLe : loN ≤ hiN) (hcap : hiN - loN ≤ CANON_MAX_LIST_LEN)
    (hbody : ∀ k < hiN - loN, evalExpr f o (envBind c vnm (.u64 (loN + k))) n body = some (.bool true)) :
    evalExpr (f + 1) o c n (.quant .forallQ vnm loE hiE body) = some (.bool true) := by
  show (match evalExpr f o c n loE, evalExpr f o c n hiE with
        | some (.u64 l), some (.u64 h) =>
          if h < l || h - l > CANON_MAX_LIST_LEN then none
          else
            let idxs := (List.range (h - l)).map (fun k => l + k)
            (idxs.foldlM (fun (acc : Bool) i =>
              if !acc then some false
              else
                match evalExpr f o (envBind c vnm (.u64 i)) n body with
                | some (.bool b) => some b
                | _ => none) true).map CanonVal.bool
        | _, _ => none) = some (.bool true)
  rw [hlo, hhi]
  dsimp only
  have hcond : (hiN < loN || hiN - loN > CANON_MAX_LIST_LEN) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  rw [hcond]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [foldlM_forall_true _ _ (by
    intro i hi
    rw [List.mem_map] at hi
    rcases hi with ⟨k, hk, rfl⟩
    rw [List.mem_range] at hk
    exact hbody k hk)]
  rfl

private theorem eval_quant_count_all_true (f : Nat) (o c n : CanonEnv) (vnm : String)
    (loE hiE body : CanonExpr) (loN hiN : Nat)
    (hlo : evalExpr f o c n loE = some (.u64 loN))
    (hhi : evalExpr f o c n hiE = some (.u64 hiN))
    (hloLe : loN ≤ hiN) (hcap : hiN - loN ≤ CANON_MAX_LIST_LEN)
    (hbody : ∀ k < hiN - loN, evalExpr f o (envBind c vnm (.u64 (loN + k))) n body = some (.bool true)) :
    evalExpr (f + 1) o c n (.quant .countQ vnm loE hiE body) = some (.u64 (hiN - loN)) := by
  show (match evalExpr f o c n loE, evalExpr f o c n hiE with
        | some (.u64 l), some (.u64 h) =>
          if h < l || h - l > CANON_MAX_LIST_LEN then none
          else
            let idxs := (List.range (h - l)).map (fun k => l + k)
            (idxs.foldlM (fun acc i =>
              match evalExpr f o (envBind c vnm (.u64 i)) n body with
              | some (.bool true) => some (acc + 1)
              | some (.bool false) => some acc
              | _ => none) 0).map CanonVal.u64
        | _, _ => none) = some (.u64 (hiN - loN))
  rw [hlo, hhi]
  dsimp only
  have hcond : (hiN < loN || hiN - loN > CANON_MAX_LIST_LEN) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  rw [hcond]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [foldlM_count_all_true _ _ (by
    intro i hi
    rw [List.mem_map] at hi
    rcases hi with ⟨k, hk, rfl⟩
    rw [List.mem_range] at hk
    exact hbody k hk) 0]
  simp

private theorem alt513_dom_body (f k : Nat) (hk : k < 513) :
    evalExpr (f + 3) [] (envBind [("raw", .seq alt513Vals)] "i" (.u64 (0 + k))) []
      (.binOp .le (.index (.var "raw") (.var "i")) (.u64Lit 255)) = some (.bool true) := by
  simp only [Nat.zero_add]
  have hidx : evalExpr (f + 2) [] (envBind [("raw", .seq alt513Vals)] "i" (.u64 k)) []
      (.index (.var "raw") (.var "i")) = some (.u64 (k % 2)) := by
    rw [eval_index_step (f + 1) _ _ _ _ _ alt513Vals k rfl rfl]
    exact alt513Vals_getElem? k hk
  have h255 : evalExpr (f + 2) [] (envBind [("raw", .seq alt513Vals)] "i" (.u64 k)) []
      (.u64Lit 255) = some (.u64 255) := rfl
  rw [eval_binOp_step (f + 2) _ _ _ .le _ _ _ _ hidx h255]
  have hle : decide (k % 2 ≤ 255) = true := decide_eq_true (by omega)
  simp [evalBinOp, hle]

private theorem alt513_dom_holds :
    evalProp [] [("raw", .seq alt513Vals)] []
      (.quant .forallQ "i" (.u64Lit 0) (.call "len" [.var "raw"])
        (.binOp .le (.index (.var "raw") (.var "i")) (.u64Lit 255))) := by
  unfold evalProp
  have hfuel : CANON_EVAL_FUEL = 255 + 1 := rfl
  rw [hfuel]
  exact eval_quant_forall_true 255 [] [("raw", .seq alt513Vals)] [] "i" _ _ _ 0 513
    rfl (by rw [eval_len_var 253 _ _ _ "raw" alt513Vals rfl, alt513Vals_length])
    (by omega) (by decide) (fun k hk => alt513_dom_body 252 k hk)

private theorem alt513_count_body (f r k : Nat) (hk : k < 512) :
    evalExpr (f + 4) [] (envBind [("result", .u64 r), ("raw", .seq alt513Vals)] "i" (.u64 (0 + k))) []
      (.binOp .ne (.index (.var "raw") (.var "i"))
        (.index (.var "raw") (.binOp .add (.var "i") (.u64Lit 1)))) = some (.bool true) := by
  simp only [Nat.zero_add]
  let env : CanonEnv := envBind [("result", .u64 r), ("raw", .seq alt513Vals)] "i" (.u64 k)
  have h1 : evalExpr (f + 3) [] env [] (.index (.var "raw") (.var "i")) = some (.u64 (k % 2)) := by
    rw [eval_index_step (f + 2) _ _ _ _ _ alt513Vals k rfl rfl]
    exact alt513Vals_getElem? k (by omega)
  have hadd : evalExpr (f + 2) [] env [] (.binOp .add (.var "i") (.u64Lit 1)) = some (.u64 (k + 1)) := by
    rw [eval_binOp_step (f + 1) _ _ _ .add _ _ (.u64 k) (.u64 1) rfl rfl]
    have hrg : u64InRange (k + 1) = true := by unfold u64InRange; simp; omega
    simp [evalBinOp, hrg]
  have h2 : evalExpr (f + 3) [] env [] (.index (.var "raw") (.binOp .add (.var "i") (.u64Lit 1))) =
      some (.u64 ((k + 1) % 2)) := by
    rw [eval_index_step (f + 2) _ _ _ _ _ alt513Vals (k + 1) rfl hadd]
    exact alt513Vals_getElem? (k + 1) (by omega)
  rw [eval_binOp_step (f + 3) _ _ _ .ne _ _ _ _ h1 h2]
  have hne : (k % 2 == (k + 1) % 2) = false := by simp only [beq_eq_false_iff_ne]; omega
  simp [evalBinOp, evalValEq, hne]

private theorem alt513_count_transitions (f r : Nat) :
    evalExpr (f + 5) [] [("result", .u64 r), ("raw", .seq alt513Vals)] []
      (.quant .countQ "i" (.u64Lit 0)
        (.binOp .sub (.call "len" [.var "raw"]) (.u64Lit 1))
        (.binOp .ne (.index (.var "raw") (.var "i"))
          (.index (.var "raw") (.binOp .add (.var "i") (.u64Lit 1))))) = some (.u64 512) := by
  let env : CanonEnv := [("result", .u64 r), ("raw", .seq alt513Vals)]
  have hlen : evalExpr (f + 3) [] env [] (.call "len" [.var "raw"]) = some (.u64 513) := by
    rw [eval_len_var (f + 1) _ _ _ "raw" alt513Vals rfl, alt513Vals_length]
  have hhi : evalExpr (f + 4) [] env [] (.binOp .sub (.call "len" [.var "raw"]) (.u64Lit 1)) = some (.u64 512) := by
    rw [eval_binOp_step (f + 3) _ _ _ .sub _ _ (.u64 513) (.u64 1) hlen rfl]; rfl
  exact eval_quant_count_all_true (f + 4) [] env [] "i" _ _ _ 0 512
    rfl hhi (by omega) (by decide) (fun k hk => alt513_count_body f r k hk)

private theorem alt513_ensure_false (r : Nat) :
    ¬ evalProp [] [("result", .u64 r), ("raw", .seq alt513Vals)] []
      (.binOp .and
        (.binOp .le (.var "result") (.u64Lit 512))
        (.ifE (.binOp .eq (.call "len" [.var "raw"]) (.u64Lit 0))
          (.binOp .eq (.var "result") (.u64Lit 0))
          (.binOp .ge (.var "result")
            (.binOp .add (.u64Lit 1)
              (.quant .countQ "i" (.u64Lit 0)
                (.binOp .sub (.call "len" [.var "raw"]) (.u64Lit 1))
                (.binOp .ne (.index (.var "raw") (.var "i"))
                  (.index (.var "raw") (.binOp .add (.var "i") (.u64Lit 1))))))))) := by
  intro h
  unfold evalProp at h
  let env : CanonEnv := [("result", .u64 r), ("raw", .seq alt513Vals)]
  have hfuel : CANON_EVAL_FUEL = 255 + 1 := rfl
  rw [hfuel] at h
  have hL : evalExpr 255 [] env [] (.binOp .le (.var "result") (.u64Lit 512)) =
      some (.bool (decide (r ≤ 512))) := by
    rw [eval_binOp_step 254 [] env [] .le (.var "result") (.u64Lit 512) (.u64 r) (.u64 512) rfl rfl]; rfl
  have hLen : evalExpr 253 [] env [] (.call "len" [.var "raw"]) = some (.u64 513) := by
    rw [eval_len_var 251 [] env [] "raw" alt513Vals rfl, alt513Vals_length]
  have hCond : evalExpr 254 [] env [] (.binOp .eq (.call "len" [.var "raw"]) (.u64Lit 0)) =
      some (.bool false) := by
    rw [eval_binOp_step 253 [] env [] .eq (.call "len" [.var "raw"]) (.u64Lit 0) (.u64 513) (.u64 0) hLen rfl]; rfl
  have hAdd : evalExpr 253 [] env []
      (.binOp .add (.u64Lit 1)
        (.quant .countQ "i" (.u64Lit 0)
          (.binOp .sub (.call "len" [.var "raw"]) (.u64Lit 1))
          (.binOp .ne (.index (.var "raw") (.var "i"))
            (.index (.var "raw") (.binOp .add (.var "i") (.u64Lit 1)))))) =
      some (.u64 513) := by
    rw [eval_binOp_step 252 [] env [] .add (.u64Lit 1) _ (.u64 1) (.u64 512) rfl (alt513_count_transitions 247 r)]
    rfl
  have hElse : evalExpr 255 [] env []
      (.ifE (.binOp .eq (.call "len" [.var "raw"]) (.u64Lit 0))
        (.binOp .eq (.var "result") (.u64Lit 0))
        (.binOp .ge (.var "result")
          (.binOp .add (.u64Lit 1)
            (.quant .countQ "i" (.u64Lit 0)
              (.binOp .sub (.call "len" [.var "raw"]) (.u64Lit 1))
              (.binOp .ne (.index (.var "raw") (.var "i"))
                (.index (.var "raw") (.binOp .add (.var "i") (.u64Lit 1)))))))) =
      some (.bool (decide (r ≥ 513))) := by
    rw [eval_ifE_step 254 [] env [] _ _ _ false hCond]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [eval_binOp_step 253 [] env [] .ge (.var "result") _ (.u64 r) (.u64 513) rfl hAdd]
    rfl
  rw [eval_binOp_step 255 [] env [] .and _ _ _ _ hL hElse] at h
  simp only [evalBinOp, Option.some.injEq, CanonVal.bool.injEq, Bool.and_eq_true,
    decide_eq_true_eq] at h
  omega

theorem spec_impossible_aux :
    ¬ ∃ (words : List (BitVec 32)) (bound : WrelaCore.Constitution.CostBound),
      WrelaCore.Core.Canonical.TotalCorrectRv64 WrelaCore.Constitution.standardFrame canonicalBehavior words bound := by
  rintro ⟨words, bound, _, _, _, _, hExec⟩
  let inp : PureInput := { arrays := [alt513Words], scalars := [] }
  have hArgs : pureInputToArgs [{ name := "raw", ty := .seq .u8 0 1024 }] [alt513Words] [] =
      some [.seq alt513Vals] := by
    simp [pureInputToArgs, alt513Words_length, alt513Vals]
  have hDom : (toTransitionContract canonicalBehavior).dom [] ("rle_impossible_1024_512", [.seq alt513Vals]) :=
    ⟨rfl, [("raw", .seq alt513Vals)], rfl, alt513_dom_holds⟩
  have hLen : (inp.arrays.map List.length).sum ≤ standardFrame.maxArrayLen := by
    simp [inp, alt513Words_length, standardFrame, MAX_ARRAY_LEN]
  obtain ⟨steps, s', _, _, _, hStep⟩ :=
    hExec inp [.seq alt513Vals] (fun _ => 0#64) (fun _ => .es16) hArgs hDom hLen
  rcases hStep with ⟨_, _, _, pEnv, hpEnv, hOut⟩
  have hpEq : pEnv = [("raw", .seq alt513Vals)] := by
    simp [bindParams] at hpEnv
    exact hpEnv.symm
  subst hpEq
  by_cases hx11 : (s'.getReg .x11 == 0#64) = true
  · simp only [hx11, ↓reduceIte] at hOut
    exact alt513_ensure_false (s'.getReg .x10).toNat hOut.2
  · simp only [hx11, Bool.false_eq_true, ↓reduceIte] at hOut
    exact hOut rfl

end RleImpossibleProof

theorem spec_impossible :
  WrelaCore.Core.Canonical.SpecImpossibleRv64 WrelaCore.Constitution.standardFrame canonicalBehavior :=
  fun words bound h => spec_impossible_aux ⟨words, bound, h⟩
