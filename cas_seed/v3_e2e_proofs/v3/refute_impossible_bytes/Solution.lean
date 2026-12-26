/-
  refute_impossible_bytes/Solution.lean:
  Exact 6-kernel v3 behavioral CAS refutation proof (`Wrela.Constitution.V3Semantics.SpecImpossibleV3`)
  for `cas_seed/v3_e2e_proofs/v3/impossible_bytes.wrela` matching the EXACT
  `emit_v3_refute_challenge_lean` output from `crates/wrela-spec`.

  Witness: `data = [1, 2]` satisfies `Bytes[2..2]` and `data[0] < data[1]`, yet any
  `out : Bytes[1..2]` satisfying `out[0] < data[0]` and `out[0] > data[1]` requires
  `out[0] < 1 ∧ out[0] > 2`, which is impossible (`omega`).

  ZERO `sorry`, ZERO custom axioms, ZERO `native_decide`/`bv_decide`, ZERO floats.
-/
import Wrela.Constitution.V3Semantics

namespace RefuteImpossibleBytesProof

open Wrela.Constitution.V3Semantics

private abbrev targetPure : V3PureSpec :=
  { name := "impossible_bytes"
    params := []
    structs := []
    enums := []
    defs := []
    vocabs := []
    inputs := [⟨"data", V3Type.bytes 2 2⟩]
    outputs := [⟨"out", V3Type.bytes 1 2⟩]
    entropies := []
    requires :=
      [ V3Expr.binOp V3BinOp.lt
          (V3Expr.index (V3Expr.var "data") (V3Expr.u64Lit 0#64))
          (V3Expr.index (V3Expr.var "data") (V3Expr.u64Lit 1#64)) ]
    ensures :=
      [ V3Expr.binOp V3BinOp.lt
          (V3Expr.index (V3Expr.var "out") (V3Expr.u64Lit 0#64))
          (V3Expr.index (V3Expr.var "data") (V3Expr.u64Lit 0#64))
      , V3Expr.binOp V3BinOp.gt
          (V3Expr.index (V3Expr.var "out") (V3Expr.u64Lit 0#64))
          (V3Expr.index (V3Expr.var "data") (V3Expr.u64Lit 1#64)) ]
    tie := Wrela.Semantics.TiePolicy.any
    hypers := [] }

private theorem refute_aux : SpecImpossibleV3 (V3Spec.pure targetPure) := by
  refine ⟨[V3Val.bytes [1, 2]], ?_, ?_⟩
  · constructor
    · decide
    constructor
    · intro _ h; nomatch h
    constructor
    · refine ⟨rfl, fun i hi _ => ?_⟩
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0; rfl
    · intro req hreq
      simp only [List.mem_singleton] at hreq
      subst hreq
      unfold evalV3Pred V3_EVAL_FUEL evalV3PredAux
      simp [v3ExprHasTypedQuant, evalV3Expr, v3PureEnv, lookupStr, v3ValToNat?, v3ValOrd]
  · intro out ⟨⟨hlen, hty⟩, hens⟩
    match out with
    | [vOut] =>
      have hvOut : V3Val.hasType [] [] vOut (V3Type.bytes 1 2) := hty 0 (by decide) (by simp)
      cases vOut with
      | bytes bs =>
        unfold V3Val.hasType V3_TYPE_FUEL V3Val.hasTypeBool at hvOut
        simp only [decide_eq_true_eq] at hvOut
        have hlen1 : 0 < bs.length := by omega
        have h1 := hens _ (List.Mem.head _)
        have h2 := hens _ (List.Mem.tail _ (List.Mem.head _))
        unfold evalV3Pred V3_EVAL_FUEL evalV3PredAux at h1 h2
        have hget0 : bs[0]? = some (bs[0]'hlen1) := List.getElem?_eq_getElem hlen1
        have hlt256 : (bs[0]'hlen1).toNat < 256 := (bs[0]'hlen1).toNat_lt
        simp only [v3ExprHasTypedQuant] at h1 h2
        change evalV3Expr 128 (v3PureEnv targetPure [V3Val.bytes [1, 2]] [V3Val.bytes bs]) _ = V3Val.bool true at h1 h2
        simp [evalV3Expr, v3PureEnv, lookupStr, v3ValToNat?, hget0, v3ValOrd, hlt256] at h1 h2
        omega
      | _ =>
        unfold V3Val.hasType V3_TYPE_FUEL V3Val.hasTypeBool at hvOut
        simp at hvOut
    | [] | _ :: _ :: _ => simp at hlen

end RefuteImpossibleBytesProof

theorem spec_impossible :
Wrela.Constitution.V3Semantics.SpecImpossibleV3 (Wrela.Constitution.V3Semantics.V3Spec.pure { name := "impossible_bytes", params := [], structs := [], enums := [], defs := [], vocabs := [], inputs := [⟨"data", (Wrela.Constitution.V3Semantics.V3Type.bytes 2 2)⟩], outputs := [⟨"out", (Wrela.Constitution.V3Semantics.V3Type.bytes 1 2)⟩], entropies := [], requires := [(Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.lt (Wrela.Constitution.V3Semantics.V3Expr.index (Wrela.Constitution.V3Semantics.V3Expr.var "data") (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 0#64)) (Wrela.Constitution.V3Semantics.V3Expr.index (Wrela.Constitution.V3Semantics.V3Expr.var "data") (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 1#64)))], ensures := [(Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.lt (Wrela.Constitution.V3Semantics.V3Expr.index (Wrela.Constitution.V3Semantics.V3Expr.var "out") (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 0#64)) (Wrela.Constitution.V3Semantics.V3Expr.index (Wrela.Constitution.V3Semantics.V3Expr.var "data") (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 0#64))), (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.gt (Wrela.Constitution.V3Semantics.V3Expr.index (Wrela.Constitution.V3Semantics.V3Expr.var "out") (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 0#64)) (Wrela.Constitution.V3Semantics.V3Expr.index (Wrela.Constitution.V3Semantics.V3Expr.var "data") (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 1#64)))], tie := Wrela.Semantics.TiePolicy.any, hypers := [] }) :=
  RefuteImpossibleBytesProof.refute_aux
