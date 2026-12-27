import CoreFWire

/-! Tail-recursive field copying for the round-trip input decoder. -/
noncomputable section
namespace CoreFSlice
open WrelaCore.Grammar CoreFVM CoreF CoreFComb CoreFWire

/-- Arguments are the base offset, remaining length, and accumulated suffix.
    Scanning backward gives the original order without a second list traversal. -/
def sliceFn (self : Nat) : FFn :=
  ⟨3, .ite (.var 1)
    (.let_ (.binop .sub (.var 1) (.lit 1))
      (.tailCall self [.var 0, .var 3, .ctor 1
        [.unop .wireByte (.binop .add (.var 0) (.var 3)), .var 2]]))
    (.var 2)⟩

def sliceCost (n : Nat) : RCost := ⟨4 + 14 * n, 3 * n, 3 * n, 8, 0⟩

private theorem dec {wire prog frame e n c}
    (he : EvalEB wire prog frame e (encNat (n+1)) c) :
    EvalEB wire prog frame (.binop .sub e (.lit 1)) (encNat n) (c.binop .cLit) := by
  unfold encNat at *
  have h := EvalEB.binop (op := .sub) he (EvalEB.lit 1 (by decide))
  change EvalEB _ _ _ _ (.word (BitVec.ofNat 64 (n+1) - BitVec.ofNat 64 1)) _ at h
  rw [BitVec.ofNat_add, BitVec.add_sub_cancel] at h
  exact h

private theorem readAt {wire prog frame pos n}
    (hp : pos + n < 2^64) (h0 : frame[0]? = some (some (encNat pos)))
    (h3 : frame[3]? = some (some (encNat n))) :
    EvalEB wire prog frame (.unop .wireByte (.binop .add (.var 0) (.var 3)))
      (encU8 (wireByteAt wire (pos+n))) (RCost.cLit.binop .cLit).unop := by
  apply readByte _ hp
  unfold encNat
  rw [BitVec.ofNat_add]
  apply EvalEB.binop (op := .add)
  · exact EvalEB.var 0 _ (by decide) h0
  · apply EvalEB.var 3 _ (by decide)
    have hi : 3 < frame.length := by
      apply Nat.lt_of_not_ge
      intro h
      rw [List.getElem?_eq_none h] at h3
      contradiction
    rw [List.getElem?_append_left hi]
    exact h3

/-- The bound includes the terminal branch. The tail call does not grow
    either stack, and each cons allocates one tag and two payload words. -/
theorem slice_spec {wire : List UInt8} {prog : FProg} {self pos : Nat}
    (hf : self < prog.fns.length) (hfn : prog.fns[self] = sliceFn self)
    (n : Nat) (hcap : pos + n ≤ ROUNDTRIP_IN_CAP) (acc : List UInt8) :
    EvalTB wire prog [some (encNat pos), some (encNat n), some (encList encU8 acc)]
      (sliceFn self).body (encList encU8 (wireSliceBytes.go wire pos n acc)) (sliceCost n) := by
  induction n generalizing acc with
  | zero =>
    rw [wireSliceBytes.go]
    refine EvalTB.mono (EvalTB.ite_false (EvalEB.var 1 _ (by decide) rfl)
      (EvalTB.ret rfl (EvalEB.var 2 _ (by decide) rfl))) ?_
    simp only [List.length_cons, List.length_nil]
    exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  | succ n ih =>
    rw [wireSliceBytes.go]
    have hp : pos + n < 2^64 := by unfold ROUNDTRIP_IN_CAP at hcap; omega
    have hne : BitVec.ofNat 64 (n + 1) ≠ 0#64 := by
      intro h
      have h' := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold ROUNDTRIP_IN_CAP at hcap; omega)] at h'
      exact Nat.succ_ne_zero _ h'
    have hrec := ih (by omega) (wireByteAt wire (pos+n) :: acc)
    rw [← show prog.fns[self].body = (sliceFn self).body from congrArg FFn.body hfn] at hrec
    refine EvalTB.mono (EvalTB.ite_true (EvalEB.var 1 _ (by decide) rfl) hne
      (EvalTB.let_ (dec (n := n) (EvalEB.var 1 _ (by decide) rfl))
        (EvalTB.tailCall (vs := [encNat pos, encNat n, encList encU8
          (wireByteAt wire (pos+n) :: acc)]) hf (by rw [hfn]; rfl)
          (EvalArgsB.cons (EvalEB.var 0 _ (by decide) rfl)
            (EvalArgsB.cons (EvalEB.var 3 _ (by decide) rfl)
              (EvalArgsB.cons (EvalEB.ctorN (by decide) (by decide) (by decide)
                (EvalArgsB.cons (readAt hp rfl rfl)
                  (EvalArgsB.cons (EvalEB.var 2 _ (by decide) rfl) EvalArgsB.nil))) EvalArgsB.nil)))
          hrec))) ?_
    · simp only [RCost.le, RCost.iteT, RCost.letT, RCost.tailCallT, RCost.consA,
        RCost.ctorN, RCost.binop, RCost.unop, RCost.cLit, RCost.cNil, sliceCost,
        List.length_append, List.length_cons, List.length_nil]
      exact ⟨by omega, by omega, by omega, by omega, by omega⟩

/-- Calling convention for a fresh slice: supply the offset and byte length;
    the list accumulator starts empty. -/
theorem slice_call {wire : List UInt8} {prog : FProg} {self pos n frame start len cs cl}
    (hf : self < prog.fns.length) (hfn : prog.fns[self] = sliceFn self)
    (hcap : pos + n ≤ ROUNDTRIP_IN_CAP)
    (hs : EvalEB wire prog frame start (encNat pos) cs)
    (hl : EvalEB wire prog (frame ++ [none]) len (encNat n) cl) :
    EvalEB wire prog frame (.call self [start, len, .ctor 0 []])
      (encList encU8 (wireSliceBytes wire pos n))
      ((cs.consA (cl.consA (RCost.cLit.consA .cNil))).callE 3 (sliceCost n)) := by
  apply EvalEB.call (vs := [encNat pos, encNat n, encList encU8 []]) hf (by rw [hfn]; rfl)
  · exact EvalArgsB.cons hs (EvalArgsB.cons hl
      (EvalArgsB.cons (EvalEB.ctor0 0 (by decide)) EvalArgsB.nil))
  · rw [hfn]
    exact slice_spec hf hfn n hcap []

end CoreFSlice
