import CoreFComb

/-! Wire-field reads for the CoreF checker. Byte order, zero extension, and
    out-of-frame reads are those of the decoder, not the host's load ABI. -/

noncomputable section
namespace CoreFWire
open WrelaCore.Isa.Rv64 WrelaCore.Grammar CoreFVM CoreF CoreFComb

theorem readByte {wire prog frame e b pos}
    (he : EvalEB wire prog frame e (encNat pos) b) (hp : pos < 2^64) :
    EvalEB wire prog frame (.unop .wireByte e) (encU8 (wireByteAt wire pos)) b.unop := by
  have hr := EvalEB.unop_word (op := .wireByte) (w := BitVec.ofNat 64 pos)
    (by intro h; cases h) he
  simp only [evalUnopWord, FUnop.code, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp] at hr
  by_cases h : pos < wire.length
  · rw [if_pos h] at hr
    exact hr
  · rw [if_neg h] at hr
    unfold wireByteAt
    rw [List.getElem?_eq_none (Nat.le_of_not_lt h)]
    exact hr

/-- Evaluate higher bytes first, keeping just the accumulator and the current
    byte address on the stack. The argument slot never moves. -/
noncomputable def loadLE (slot : Nat) : Nat → Nat → FExpr
  | 0, _ => .lit 0
  | n+1, off =>
    .binop .add (.binop .mul (loadLE slot n (off+1)) (.lit 256))
      (.unop .wireByte (.binop .add (.var slot) (.lit off)))

noncomputable def bytesLE (wire : List UInt8) (pos : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, off => bytesLE wire pos n (off+1) * 256 + (wireByteAt wire (pos+off)).toNat

def loadCost (n : Nat) : RCost := ⟨1 + n * 7, 0, 0, 3, 0⟩

private theorem add {wire prog frame a b x y c d}
    (hx : EvalEB wire prog frame a (encNat x) c)
    (hy : EvalEB wire prog (frame ++ [none]) b (encNat y) d) :
    EvalEB wire prog frame (.binop .add a b) (encNat (x+y)) (c.binop d) := by
  unfold encNat at *
  rw [BitVec.ofNat_add]
  exact EvalEB.binop (op := .add) hx hy

private theorem mul256 {wire prog frame a x c}
    (hx : EvalEB wire prog frame a (encNat x) c) :
    EvalEB wire prog frame (.binop .mul a (.lit 256)) (encNat (x*256)) (c.binop .cLit) := by
  unfold encNat at *
  rw [BitVec.ofNat_mul]
  exact EvalEB.binop (op := .mul) hx (EvalEB.lit 256 (by decide))

theorem loadLE_spec {wire prog frame slot pos}
    (hs : slot < 2048) (hv : frame[slot]? = some (some (encNat pos)))
    (hp : pos ≤ ROUNDTRIP_IN_CAP) (n off : Nat) (h : off+n ≤ 8) :
    EvalEB wire prog frame (loadLE slot n off) (encNat (bytesLE wire pos n off)) (loadCost n) := by
  induction n generalizing off with
  | zero =>
    exact (EvalEB.lit 0 (by decide)).mono (b2 := loadCost 0)
      ⟨by decide, by decide, by decide, by decide, by decide⟩
  | succ n ih =>
    have hl : slot < frame.length := by
      apply Nat.lt_of_not_ge
      intro hlt
      rw [List.getElem?_eq_none hlt] at hv
      contradiction
    have hget : (frame ++ [none])[slot]? = some (some (encNat pos)) := by
      rw [List.getElem?_append_left hl]; exact hv
    have hbyte := readByte (wire := wire) (prog := prog)
      (add (EvalEB.var slot (encNat pos) hs hget) (EvalEB.lit off (by omega)))
      (by unfold ROUNDTRIP_IN_CAP at hp; omega)
    have hacc := mul256 (ih (off+1) (by omega))
    exact (add hacc (y := (wireByteAt wire (pos+off)).toNat) hbyte).mono (by
      unfold RCost.le RCost.unop RCost.binop loadCost RCost.cLit
      dsimp only
      exact ⟨by omega, by decide, by decide, by decide, by decide⟩)

/-- A full 64-bit field takes at most 57 bytecode steps, with no allocation or calls. -/
theorem loadU64_spec {wire prog frame slot pos}
    (hs : slot < 2048) (hv : frame[slot]? = some (some (encNat pos)))
    (hp : pos ≤ ROUNDTRIP_IN_CAP) :
    EvalEB wire prog frame (loadLE slot 8 0) (encWord (wireU64At wire pos)) (loadCost 8) := by
  have heq : encNat (bytesLE wire pos 8 0) = encWord (wireU64At wire pos) := by
    unfold encNat encWord wireU64At
    congr 2
    simp only [bytesLE, Nat.reduceAdd]
    omega
  rw [← heq]
  exact loadLE_spec hs hv hp 8 0 (by decide)

end CoreFWire
