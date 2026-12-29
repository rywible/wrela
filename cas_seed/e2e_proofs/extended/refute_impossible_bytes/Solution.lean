/-
  refute_impossible_bytes/Solution.lean:
  Exact 6-kernel v3 behavioral CAS refutation proof (`WrelaCore.Constitution.ExtendedSpec.SpecImpossibleExt`)
  for `cas_seed/e2e_proofs/extended/v3/impossible_bytes.wrela` matching the EXACT
  `emit_ext_refute_challenge_lean` output from `crates/wrela-spec`.

  Witness: `data = [1, 2]` satisfies `Bytes[2..2]` and `data[0] < data[1]`, yet any
  `out : Bytes[1..2]` satisfying `out[0] < data[0]` and `out[0] > data[1]` requires
  `out[0] < 1 ∧ out[0] > 2`, which is impossible (`omega`).

  ZERO `sorry`, ZERO custom axioms, ZERO `native_decide`/`bv_decide`, ZERO floats.
-/
import WrelaCore.Constitution.ExtendedSpec

namespace RefuteImpossibleBytesProof

open WrelaCore.Constitution.ExtendedSpec

private abbrev targetPure : ExtPureSpec :=
  { name := "impossible_bytes"
    params := []
    structs := []
    enums := []
    defs := []
    vocabs := []
    inputs := [⟨"data", ExtType.bytes 2 2⟩]
    outputs := [⟨"out", ExtType.bytes 1 2⟩]
    entropies := []
    requires :=
      [ ExtExpr.binOp ExtBinOp.lt
          (ExtExpr.index (ExtExpr.var "data") (ExtExpr.u64Lit 0#64))
          (ExtExpr.index (ExtExpr.var "data") (ExtExpr.u64Lit 1#64)) ]
    ensures :=
      [ ExtExpr.binOp ExtBinOp.lt
          (ExtExpr.index (ExtExpr.var "out") (ExtExpr.u64Lit 0#64))
          (ExtExpr.index (ExtExpr.var "data") (ExtExpr.u64Lit 0#64))
      , ExtExpr.binOp ExtBinOp.gt
          (ExtExpr.index (ExtExpr.var "out") (ExtExpr.u64Lit 0#64))
          (ExtExpr.index (ExtExpr.var "data") (ExtExpr.u64Lit 1#64)) ]
    tie := WrelaCore.Semantics.TiePolicy.any
    hypers := [] }

private theorem refute_aux : SpecImpossibleExt (ExtSpec.pure targetPure) := by
  apply Or.inl
  refine ⟨[ExtVal.bytes [1, 2]], ?_, ?_⟩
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
      change evalExtExpr 256 (extPureEnv targetPure [ExtVal.bytes [1, 2]] [] none) _ = ExtVal.bool true
      rfl
  · intro out ⟨⟨hlen, hty⟩, hens⟩
    match out with
    | [vOut] =>
      have hvOut : ExtVal.hasType [] [] vOut (ExtType.bytes 1 2) := hty 0 (by decide) (by simp)
      cases vOut with
      | bytes bs =>
        unfold ExtVal.hasType EXT_TYPE_FUEL ExtVal.hasTypeBool at hvOut
        simp only [decide_eq_true_eq] at hvOut
        have hlen1 : 0 < bs.length := by omega
        have h1 := hens _ (List.Mem.head _)
        have h2 := hens _ (List.Mem.tail _ (List.Mem.head _))
        have hget0 : bs[0]? = some (bs[0]'hlen1) := List.getElem?_eq_getElem hlen1
        have hlt256 : (bs[0]'hlen1).toNat < 256 := (bs[0]'hlen1).toNat_lt
        change evalExtExpr 256 (extPureEnv targetPure [ExtVal.bytes [1, 2]] [ExtVal.bytes bs] none) _ = ExtVal.bool true at h1 h2
        simp [evalExtExpr, extPureEnv, ExtEnv.lookup, lookupStr, extValToNat?, hget0, extValOrd, hlt256] at h1 h2
        omega
      | _ =>
        unfold ExtVal.hasType EXT_TYPE_FUEL ExtVal.hasTypeBool at hvOut
        simp at hvOut
    | [] | _ :: _ :: _ => simp at hlen

end RefuteImpossibleBytesProof

theorem spec_impossible :
WrelaCore.Constitution.ExtendedSpec.SpecImpossibleExt (WrelaCore.Constitution.ExtendedSpec.ExtSpec.pure { name := "impossible_bytes", params := [], structs := [], enums := [], defs := [], vocabs := [], inputs := [⟨"data", (WrelaCore.Constitution.ExtendedSpec.ExtType.bytes 2 2)⟩], outputs := [⟨"out", (WrelaCore.Constitution.ExtendedSpec.ExtType.bytes 1 2)⟩], entropies := [], requires := [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.lt (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "data") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "data") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 1#64)))], ensures := [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.lt (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "out") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "data") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64))), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.gt (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "out") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "data") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 1#64)))], tie := WrelaCore.Semantics.TiePolicy.any, hypers := [] }) :=
  RefuteImpossibleBytesProof.refute_aux
