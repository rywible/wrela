/-
  Wrela.Core.DataAndStreams: Core #1 unified v3+v4 float-free exact data types,
  inductive finite structures, and step-indexed productive streams with DBSP
  change-proportional (`len(delta)`) incremental cost bounds.

  Soundness discipline:
  - Total kernel-checked proofs strictly within `{propext, Quot.sound, Classical.choice}`.
  - Pure exact arithmetic with zero IEEE-754 floating-point values anywhere.
-/
import Wrela.Semantics
import Wrela.Isa.Rv64

namespace Wrela.Core.DataAndStreams

open Wrela.Semantics
open Wrela.Isa.Rv64

/-! ## 1. Dynamic Byte Buffers (`Bytes`) & Verified `U64` Packing/Unpacking -/

/-- Variable-length exact byte buffer. -/
abbrev Bytes := List UInt8

/-- Read byte `i` as a `Nat < 256`, defaulting to `0` out of bounds. -/
def byteNatAt (bs : Bytes) (i : Nat) : Nat :=
  (bs.getD i 0).toNat

private theorem byteNatAt_lt (bs : Bytes) (i : Nat) : byteNatAt bs i < 256 := by
  unfold byteNatAt
  exact (bs.getD i 0).toNat_lt

/-- Exact little-endian Horner assembly of 8 bytes into a `Nat`. -/
def pack8Nat (b0 b1 b2 b3 b4 b5 b6 b7 : Nat) : Nat :=
  b0 + 256 * (b1 + 256 * (b2 + 256 * (b3 + 256 * (b4 + 256 * (b5 + 256 * (b6 + 256 * b7))))))

private theorem pack8Nat_lt {b0 b1 b2 b3 b4 b5 b6 b7 : Nat}
    (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) (h3 : b3 < 256)
    (h4 : b4 < 256) (h5 : b5 < 256) (h6 : b6 < 256) (h7 : b7 < 256) :
    pack8Nat b0 b1 b2 b3 b4 b5 b6 b7 < 2 ^ 64 := by
  unfold pack8Nat
  omega

/-- Pack up to 8 bytes (little-endian, zero-padded) into a single `U64` word. -/
def packWordLE (bs : Bytes) : U64 :=
  BitVec.ofNat 64
    (pack8Nat
      (byteNatAt bs 0) (byteNatAt bs 1) (byteNatAt bs 2) (byteNatAt bs 3)
      (byteNatAt bs 4) (byteNatAt bs 5) (byteNatAt bs 6) (byteNatAt bs 7))

/-- Unpack a single `U64` word into exactly 8 little-endian bytes. -/
def unpackWordLE (w : U64) : Bytes :=
  let n := w.toNat
  [ UInt8.ofNat (n % 256)
  , UInt8.ofNat ((n / 256) % 256)
  , UInt8.ofNat ((n / 65536) % 256)
  , UInt8.ofNat ((n / 16777216) % 256)
  , UInt8.ofNat ((n / 4294967296) % 256)
  , UInt8.ofNat ((n / 1099511627776) % 256)
  , UInt8.ofNat ((n / 281474976710656) % 256)
  , UInt8.ofNat ((n / 72057594037927936) % 256) ]

@[simp]
theorem unpackWordLE_length (w : U64) : (unpackWordLE w).length = 8 := rfl

private theorem uint8_toNat_ofNat_mod (n : Nat) : (UInt8.ofNat n).toNat = n % 256 := by
  simp [UInt8.toNat_ofNat']

private theorem uint8_ofNat_toNat_eq (b : UInt8) : UInt8.ofNat b.toNat = b := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  simp

private theorem packWordLE_toNat (bs : Bytes) :
    (packWordLE bs).toNat =
      pack8Nat
        (byteNatAt bs 0) (byteNatAt bs 1) (byteNatAt bs 2) (byteNatAt bs 3)
        (byteNatAt bs 4) (byteNatAt bs 5) (byteNatAt bs 6) (byteNatAt bs 7) := by
  unfold packWordLE
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt
    (pack8Nat_lt (byteNatAt_lt bs 0) (byteNatAt_lt bs 1) (byteNatAt_lt bs 2) (byteNatAt_lt bs 3)
                 (byteNatAt_lt bs 4) (byteNatAt_lt bs 5) (byteNatAt_lt bs 6) (byteNatAt_lt bs 7))

/-- Exact word-level round-trip: unpacking a `U64` and repacking recovers the exact `U64`. -/
theorem packWordLE_unpackWordLE (w : U64) : packWordLE (unpackWordLE w) = w := by
  apply BitVec.eq_of_toNat_eq
  rw [packWordLE_toNat]
  unfold unpackWordLE byteNatAt pack8Nat
  simp only [List.getD_cons_zero, List.getD_cons_succ, uint8_toNat_ofNat_mod]
  have hw : w.toNat < 2 ^ 64 := w.isLt
  omega

/-- Exact 8-byte round-trip: packing 8 bytes into a `U64` and unpacking recovers all 8 bytes. -/
theorem unpackWordLE_packWordLE_exact (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    unpackWordLE (packWordLE [b0, b1, b2, b3, b4, b5, b6, b7]) =
      [b0, b1, b2, b3, b4, b5, b6, b7] := by
  unfold unpackWordLE
  rw [packWordLE_toNat]
  unfold byteNatAt pack8Nat
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  have h0 := b0.toNat_lt
  have h1 := b1.toNat_lt
  have h2 := b2.toNat_lt
  have h3 := b3.toNat_lt
  have h4 := b4.toNat_lt
  have h5 := b5.toNat_lt
  have h6 := b6.toNat_lt
  have h7 := b7.toNat_lt
  have e0 : (b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * (b3.toNat + 256 * (b4.toNat + 256 * (b5.toNat + 256 * (b6.toNat + 256 * b7.toNat))))))) % 256 = b0.toNat := by omega
  have e1 : (b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * (b3.toNat + 256 * (b4.toNat + 256 * (b5.toNat + 256 * (b6.toNat + 256 * b7.toNat))))))) / 256 % 256 = b1.toNat := by omega
  have e2 : (b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * (b3.toNat + 256 * (b4.toNat + 256 * (b5.toNat + 256 * (b6.toNat + 256 * b7.toNat))))))) / 65536 % 256 = b2.toNat := by omega
  have e3 : (b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * (b3.toNat + 256 * (b4.toNat + 256 * (b5.toNat + 256 * (b6.toNat + 256 * b7.toNat))))))) / 16777216 % 256 = b3.toNat := by omega
  have e4 : (b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * (b3.toNat + 256 * (b4.toNat + 256 * (b5.toNat + 256 * (b6.toNat + 256 * b7.toNat))))))) / 4294967296 % 256 = b4.toNat := by omega
  have e5 : (b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * (b3.toNat + 256 * (b4.toNat + 256 * (b5.toNat + 256 * (b6.toNat + 256 * b7.toNat))))))) / 1099511627776 % 256 = b5.toNat := by omega
  have e6 : (b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * (b3.toNat + 256 * (b4.toNat + 256 * (b5.toNat + 256 * (b6.toNat + 256 * b7.toNat))))))) / 281474976710656 % 256 = b6.toNat := by omega
  have e7 : (b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * (b3.toNat + 256 * (b4.toNat + 256 * (b5.toNat + 256 * (b6.toNat + 256 * b7.toNat))))))) / 72057594037927936 % 256 = b7.toNat := by omega
  rw [e0, e1, e2, e3, e4, e5, e6, e7]
  simp

private theorem unpackWordLE_packWordLE_prefix (bs : Bytes) (hlen : bs.length ≤ 8) :
    (unpackWordLE (packWordLE bs)).take bs.length = bs := by
  match bs with
  | [] => rfl
  | [b0] =>
    have h := unpackWordLE_packWordLE_exact b0 0 0 0 0 0 0 0
    have heq : packWordLE [b0] = packWordLE [b0, 0, 0, 0, 0, 0, 0, 0] := by
      simp [packWordLE, byteNatAt]
    rw [heq, h]; rfl
  | [b0, b1] =>
    have h := unpackWordLE_packWordLE_exact b0 b1 0 0 0 0 0 0
    have heq : packWordLE [b0, b1] = packWordLE [b0, b1, 0, 0, 0, 0, 0, 0] := by
      simp [packWordLE, byteNatAt]
    rw [heq, h]; rfl
  | [b0, b1, b2] =>
    have h := unpackWordLE_packWordLE_exact b0 b1 b2 0 0 0 0 0
    have heq : packWordLE [b0, b1, b2] = packWordLE [b0, b1, b2, 0, 0, 0, 0, 0] := by
      simp [packWordLE, byteNatAt]
    rw [heq, h]; rfl
  | [b0, b1, b2, b3] =>
    have h := unpackWordLE_packWordLE_exact b0 b1 b2 b3 0 0 0 0
    have heq : packWordLE [b0, b1, b2, b3] = packWordLE [b0, b1, b2, b3, 0, 0, 0, 0] := by
      simp [packWordLE, byteNatAt]
    rw [heq, h]; rfl
  | [b0, b1, b2, b3, b4] =>
    have h := unpackWordLE_packWordLE_exact b0 b1 b2 b3 b4 0 0 0
    have heq : packWordLE [b0, b1, b2, b3, b4] = packWordLE [b0, b1, b2, b3, b4, 0, 0, 0] := by
      simp [packWordLE, byteNatAt]
    rw [heq, h]; rfl
  | [b0, b1, b2, b3, b4, b5] =>
    have h := unpackWordLE_packWordLE_exact b0 b1 b2 b3 b4 b5 0 0
    have heq : packWordLE [b0, b1, b2, b3, b4, b5] = packWordLE [b0, b1, b2, b3, b4, b5, 0, 0] := by
      simp [packWordLE, byteNatAt]
    rw [heq, h]; rfl
  | [b0, b1, b2, b3, b4, b5, b6] =>
    have h := unpackWordLE_packWordLE_exact b0 b1 b2 b3 b4 b5 b6 0
    have heq : packWordLE [b0, b1, b2, b3, b4, b5, b6] = packWordLE [b0, b1, b2, b3, b4, b5, b6, 0] := by
      simp [packWordLE, byteNatAt]
    rw [heq, h]; rfl
  | [b0, b1, b2, b3, b4, b5, b6, b7] =>
    have h := unpackWordLE_packWordLE_exact b0 b1 b2 b3 b4 b5 b6 b7
    rw [h]; rfl
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    simp at hlen

/-- Pack a variable-length byte list into little-endian 8-byte `U64` chunks. -/
def packChunksLE : Bytes → List U64
  | [] => []
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
    packWordLE [b0, b1, b2, b3, b4, b5, b6, b7] :: packChunksLE rest
  | rem => [packWordLE rem]

/-- Unpack a list of `U64` chunks into flattened little-endian bytes. -/
def unpackChunksLE : List U64 → Bytes
  | []      => []
  | w :: ws => unpackWordLE w ++ unpackChunksLE ws

/-- Dynamic length-prefixed buffer packing from arbitrary `Bytes` to `List U64`:
    word 0 stores the exact byte length, followed by packed little-endian `U64` chunks. -/
def packBytesToU64 (bs : Bytes) : List U64 :=
  BitVec.ofNat 64 bs.length :: packChunksLE bs

/-- Dynamic length-prefixed buffer unpacking from `List U64` back to exact `Bytes`. -/
def unpackU64ToBytes : List U64 → Bytes
  | []          => []
  | lenW :: ws  => (unpackChunksLE ws).take lenW.toNat

private theorem unpackChunksLE_packChunksLE_take (bs : Bytes) :
    (unpackChunksLE (packChunksLE bs)).take bs.length = bs := by
  match bs with
  | [] => rfl
  | [b0] =>
    simpa [packChunksLE, unpackChunksLE] using unpackWordLE_packWordLE_prefix [b0] (by simp)
  | [b0, b1] =>
    simpa [packChunksLE, unpackChunksLE] using unpackWordLE_packWordLE_prefix [b0, b1] (by simp)
  | [b0, b1, b2] =>
    simpa [packChunksLE, unpackChunksLE] using unpackWordLE_packWordLE_prefix [b0, b1, b2] (by simp)
  | [b0, b1, b2, b3] =>
    simpa [packChunksLE, unpackChunksLE] using unpackWordLE_packWordLE_prefix [b0, b1, b2, b3] (by simp)
  | [b0, b1, b2, b3, b4] =>
    simpa [packChunksLE, unpackChunksLE] using unpackWordLE_packWordLE_prefix [b0, b1, b2, b3, b4] (by simp)
  | [b0, b1, b2, b3, b4, b5] =>
    simpa [packChunksLE, unpackChunksLE] using unpackWordLE_packWordLE_prefix [b0, b1, b2, b3, b4, b5] (by simp)
  | [b0, b1, b2, b3, b4, b5, b6] =>
    simpa [packChunksLE, unpackChunksLE] using unpackWordLE_packWordLE_prefix [b0, b1, b2, b3, b4, b5, b6] (by simp)
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
    unfold packChunksLE unpackChunksLE
    rw [unpackWordLE_packWordLE_exact b0 b1 b2 b3 b4 b5 b6 b7]
    have hlen : (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest).length = 8 + rest.length := by
      simp; omega
    rw [hlen]
    have htake : ([b0, b1, b2, b3, b4, b5, b6, b7] ++ unpackChunksLE (packChunksLE rest)).take (8 + rest.length) =
        [b0, b1, b2, b3, b4, b5, b6, b7] ++ (unpackChunksLE (packChunksLE rest)).take rest.length := by
      rw [List.take_append]
      simp [List.take_of_length_le]
    rw [htake, unpackChunksLE_packChunksLE_take rest]
    rfl

/-- Exact round-trip theorem for dynamic buffer packing/unpacking (`Bytes ↔ List U64`):
    every byte buffer of length `< 2^64` round-trips bit-for-bit without loss. -/
theorem unpackU64ToBytes_packBytesToU64 (bs : Bytes) (hlen : bs.length < 2 ^ 64) :
    unpackU64ToBytes (packBytesToU64 bs) = bs := by
  unfold packBytesToU64 unpackU64ToBytes
  dsimp only
  have htoNat : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hlen
  rw [htoNat]
  exact unpackChunksLE_packChunksLE_take bs

/-- Exact word-stream round-trip for raw chunk packing/unpacking. -/
theorem packChunksLE_unpackChunksLE (ws : List U64) :
    packChunksLE (unpackChunksLE ws) = ws := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    unfold unpackChunksLE
    have hlen : (unpackWordLE w).length = 8 := rfl
    have heq : unpackWordLE w =
        [ (unpackWordLE w)[0], (unpackWordLE w)[1], (unpackWordLE w)[2], (unpackWordLE w)[3]
        , (unpackWordLE w)[4], (unpackWordLE w)[5], (unpackWordLE w)[6], (unpackWordLE w)[7] ] := rfl
    rw [heq]
    simp only [List.cons_append, List.nil_append, packChunksLE]
    have hpack : packWordLE
        [ (unpackWordLE w)[0], (unpackWordLE w)[1], (unpackWordLE w)[2], (unpackWordLE w)[3]
        , (unpackWordLE w)[4], (unpackWordLE w)[5], (unpackWordLE w)[6], (unpackWordLE w)[7] ] = w := by
      rw [← heq]
      exact packWordLE_unpackWordLE w
    rw [hpack, ih]

/-! ## 2. Signed Two's-Complement 64-Bit Integers (`I64`) -/

/-- Architectural two's-complement signed 64-bit integer domain. -/
abbrev I64 := BitVec 64

namespace I64

/-- Minimum representable two's-complement 64-bit signed integer (`-2^63`). -/
def MIN_INT : Int := -(2 ^ 63)

/-- Maximum representable two's-complement 64-bit signed integer (`2^63 - 1`). -/
def MAX_INT : Int := 2 ^ 63 - 1

/-- Exact signed range predicate for `I64`. -/
def inSignedRange (n : Int) : Prop :=
  MIN_INT ≤ n ∧ n ≤ MAX_INT

/-- Exact two's-complement signed integer interpretation of an `I64`. -/
def toSignedInt (x : I64) : Int :=
  BitVec.toInt x

/-- Construct an `I64` from an integer (wrapping modulo `2^64`). -/
def ofSignedInt (n : Int) : I64 :=
  BitVec.ofInt 64 n

/-- Two's-complement signed operations (matching RV64IM architectural semantics). -/
def sadd (a b : I64) : I64 := a + b
def ssub (a b : I64) : I64 := a - b
def smul (a b : I64) : I64 := a * b
def sneg (a : I64) : I64 := -a
/-- Two's-complement signed 64-bit division matching Wrela specification (`x / 0 = 0`,
    `docs/V3_V4_GRAMMAR_SPEC.md` §4.1):
    - Division by zero returns `0#64` (never `-1`, never traps).
    - `MIN_INT / -1` wraps to `MIN_INT` (`0x8000000000000000#64`).
    - All other pairs return exact truncated-toward-zero quotient `Int.tdiv a.toInt b.toInt`
      (matching RISC-V `DIV` for every nonzero divisor `b ≠ 0#64`). -/
def sdiv (a b : I64) : I64 :=
  if b == 0#64 then
    0#64
  else if a == 0x8000000000000000#64 && b == 0xffffffffffffffff#64 then
    0x8000000000000000#64
  else
    BitVec.ofInt 64 (Int.tdiv a.toInt b.toInt)
/-- Two's-complement signed 64-bit remainder matching RISC-V `REM` (`Wrela.Isa.Rv64.rvRem64`):
    remainder by zero yields dividend `a` (preserving `b * sdiv a b + srem a b = a`),
    and `MIN_INT % -1` yields `0#64`. -/
def srem (a b : I64) : I64 :=
  if b == 0#64 then
    a
  else if a == 0x8000000000000000#64 && b == 0xffffffffffffffff#64 then
    0#64
  else
    BitVec.ofInt 64 (Int.tmod a.toInt b.toInt)
/-- Computable signed-range check `MIN_INT ≤ n ∧ n ≤ MAX_INT`. -/
def inSignedRangeBool (n : Int) : Bool :=
  decide (MIN_INT ≤ n ∧ n ≤ MAX_INT)

theorem inSignedRangeBool_eq_true_iff (n : Int) :
    inSignedRangeBool n = true ↔ inSignedRange n := by
  unfold inSignedRangeBool inSignedRange
  exact decide_eq_true_iff

/-- Checked non-overflowing signed 64-bit addition: returns `some (sadd a b)` iff
    `toSignedInt a + toSignedInt b ∈ [MIN_INT, MAX_INT]`, else `none` on overflow. -/
def saddChecked (a b : I64) : Option I64 :=
  if inSignedRangeBool (toSignedInt a + toSignedInt b) then
    some (sadd a b)
  else
    none

/-- Checked non-overflowing signed 64-bit subtraction: returns `some (ssub a b)` iff
    `toSignedInt a - toSignedInt b ∈ [MIN_INT, MAX_INT]`, else `none` on overflow. -/
def ssubChecked (a b : I64) : Option I64 :=
  if inSignedRangeBool (toSignedInt a - toSignedInt b) then
    some (ssub a b)
  else
    none

/-- Checked non-overflowing signed 64-bit multiplication: returns `some (smul a b)` iff
    `toSignedInt a * toSignedInt b ∈ [MIN_INT, MAX_INT]`, else `none` on overflow. -/
def smulChecked (a b : I64) : Option I64 :=
  if inSignedRangeBool (toSignedInt a * toSignedInt b) then
    some (smul a b)
  else
    none

/-- Checked non-overflowing signed 64-bit division: returns `some 0#64` on `b = 0#64`
    (matching Wrela `x / 0 = 0`), `none` on the sole signed overflow `MIN_INT / -1`,
    and `some (sdiv a b)` otherwise. -/
def sdivChecked (a b : I64) : Option I64 :=
  if b == 0#64 then
    some 0#64
  else if a == 0x8000000000000000#64 && b == 0xffffffffffffffff#64 then
    none
  else
    some (sdiv a b)
def sar  (a : I64) (sh : Nat) : I64 := BitVec.sshiftRight a (sh % 64)
def slt  (a b : I64) : Bool := BitVec.slt a b
def sle  (a b : I64) : Bool := BitVec.sle a b
def sgt  (a b : I64) : Bool := BitVec.slt b a
def sge  (a b : I64) : Bool := BitVec.sle b a
def smin (a b : I64) : I64 := if sle a b then a else b
def smax (a b : I64) : I64 := if sle a b then b else a
def sabs (a : I64) : I64 := if slt a 0#64 then -a else a

theorem toSignedInt_bounds (x : I64) : inSignedRange (toSignedInt x) := by
  unfold inSignedRange toSignedInt MIN_INT MAX_INT
  have h1 := BitVec.le_toInt x
  have h2 : BitVec.toInt x < 2 ^ (64 - 1) := BitVec.toInt_lt
  omega

private theorem bmod_64_exact (z : Int) (hlo : -(2 ^ 63 : Int) ≤ z) (hhi : z ≤ 2 ^ 63 - 1) :
    Int.bmod z (2 ^ 64) = z := by
  unfold Int.bmod
  dsimp only
  have hcast : ((2 ^ 64 : Nat) : Int) = (2 ^ 64 : Int) := by decide
  rw [hcast]
  have hmod : z % (2 ^ 64 : Int) = if 0 ≤ z then z else z + 2 ^ 64 := by
    by_cases hz : 0 ≤ z
    · simp only [hz, ↓reduceIte]
      exact Int.emod_eq_of_lt hz (by omega)
    · simp only [hz, ↓reduceIte]
      have hpos : 0 ≤ z + 2 ^ 64 := by omega
      have hlt : z + 2 ^ 64 < 2 ^ 64 := by omega
      have hadd : (z + 2 ^ 64) % (2 ^ 64 : Int) = z % (2 ^ 64 : Int) := Int.add_emod_right z (2 ^ 64)
      rw [← hadd]
      exact Int.emod_eq_of_lt hpos hlt
  rw [hmod]
  split <;> omega

theorem toSignedInt_ofSignedInt (n : Int) (hr : inSignedRange n) :
    toSignedInt (ofSignedInt n) = n := by
  unfold toSignedInt ofSignedInt
  unfold inSignedRange MIN_INT MAX_INT at hr
  rw [BitVec.toInt_ofInt]
  exact bmod_64_exact n hr.1 hr.2

theorem ofSignedInt_toSignedInt (x : I64) :
    ofSignedInt (toSignedInt x) = x := by
  unfold ofSignedInt toSignedInt
  exact BitVec.ofInt_toInt

theorem slt_iff (a b : I64) : slt a b = true ↔ toSignedInt a < toSignedInt b := by
  unfold slt toSignedInt
  exact BitVec.slt_iff_toInt_lt

theorem sle_iff (a b : I64) : sle a b = true ↔ toSignedInt a ≤ toSignedInt b := by
  unfold sle toSignedInt
  exact BitVec.sle_iff_toInt_le

theorem sadd_exact (a b : I64) (hr : inSignedRange (toSignedInt a + toSignedInt b)) :
    toSignedInt (sadd a b) = toSignedInt a + toSignedInt b := by
  unfold sadd toSignedInt at *
  unfold inSignedRange MIN_INT MAX_INT at hr
  rw [BitVec.toInt_add]
  exact bmod_64_exact (BitVec.toInt a + BitVec.toInt b) hr.1 hr.2

theorem ssub_exact (a b : I64) (hr : inSignedRange (toSignedInt a - toSignedInt b)) :
    toSignedInt (ssub a b) = toSignedInt a - toSignedInt b := by
  unfold ssub toSignedInt at *
  unfold inSignedRange MIN_INT MAX_INT at hr
  rw [BitVec.toInt_sub]
  exact bmod_64_exact (BitVec.toInt a - BitVec.toInt b) hr.1 hr.2

theorem smul_exact (a b : I64) (hr : inSignedRange (toSignedInt a * toSignedInt b)) :
    toSignedInt (smul a b) = toSignedInt a * toSignedInt b := by
  unfold smul toSignedInt at *
  unfold inSignedRange MIN_INT MAX_INT at hr
  rw [BitVec.toInt_mul]
  exact bmod_64_exact (BitVec.toInt a * BitVec.toInt b) hr.1 hr.2

/-- Soundness & completeness of `I64.saddChecked`: returns `some r` iff no signed overflow
    occurs, in which case `toSignedInt r = toSignedInt a + toSignedInt b` exactly! -/
theorem saddChecked_eq_some_iff (a b r : I64) :
    saddChecked a b = some r ↔
      inSignedRange (toSignedInt a + toSignedInt b) ∧ r = sadd a b := by
  unfold saddChecked
  by_cases h : inSignedRangeBool (toSignedInt a + toSignedInt b) = true
  · have hr := (inSignedRangeBool_eq_true_iff _).mp h
    simp only [h, ↓reduceIte, Option.some.injEq]
    exact ⟨fun heq => ⟨hr, heq.symm⟩, fun ⟨_, heq⟩ => heq.symm⟩
  · have hfalse : inSignedRangeBool (toSignedInt a + toSignedInt b) = false :=
      Bool.eq_false_iff.mpr h
    have hnr : ¬ inSignedRange (toSignedInt a + toSignedInt b) :=
      fun hr => h ((inSignedRangeBool_eq_true_iff _).mpr hr)
    simp [hfalse, hnr]

theorem saddChecked_sound {a b r : I64} (h : saddChecked a b = some r) :
    inSignedRange (toSignedInt a + toSignedInt b) ∧
    r = sadd a b ∧
    toSignedInt r = toSignedInt a + toSignedInt b := by
  obtain ⟨hr, rfl⟩ := (saddChecked_eq_some_iff a b r).mp h
  exact ⟨hr, rfl, sadd_exact a b hr⟩

theorem saddChecked_none_iff (a b : I64) :
    saddChecked a b = none ↔ ¬ inSignedRange (toSignedInt a + toSignedInt b) := by
  unfold saddChecked
  by_cases h : inSignedRangeBool (toSignedInt a + toSignedInt b) = true
  · have hr := (inSignedRangeBool_eq_true_iff _).mp h
    simp [h, hr]
  · have hfalse : inSignedRangeBool (toSignedInt a + toSignedInt b) = false :=
      Bool.eq_false_iff.mpr h
    have hnr : ¬ inSignedRange (toSignedInt a + toSignedInt b) :=
      fun hr => h ((inSignedRangeBool_eq_true_iff _).mpr hr)
    simp [hfalse, hnr]

/-- Soundness & completeness of `I64.ssubChecked`. -/
theorem ssubChecked_eq_some_iff (a b r : I64) :
    ssubChecked a b = some r ↔
      inSignedRange (toSignedInt a - toSignedInt b) ∧ r = ssub a b := by
  unfold ssubChecked
  by_cases h : inSignedRangeBool (toSignedInt a - toSignedInt b) = true
  · have hr := (inSignedRangeBool_eq_true_iff _).mp h
    simp only [h, ↓reduceIte, Option.some.injEq]
    exact ⟨fun heq => ⟨hr, heq.symm⟩, fun ⟨_, heq⟩ => heq.symm⟩
  · have hfalse : inSignedRangeBool (toSignedInt a - toSignedInt b) = false :=
      Bool.eq_false_iff.mpr h
    have hnr : ¬ inSignedRange (toSignedInt a - toSignedInt b) :=
      fun hr => h ((inSignedRangeBool_eq_true_iff _).mpr hr)
    simp [hfalse, hnr]

theorem ssubChecked_sound {a b r : I64} (h : ssubChecked a b = some r) :
    inSignedRange (toSignedInt a - toSignedInt b) ∧
    r = ssub a b ∧
    toSignedInt r = toSignedInt a - toSignedInt b := by
  obtain ⟨hr, rfl⟩ := (ssubChecked_eq_some_iff a b r).mp h
  exact ⟨hr, rfl, ssub_exact a b hr⟩

theorem ssubChecked_none_iff (a b : I64) :
    ssubChecked a b = none ↔ ¬ inSignedRange (toSignedInt a - toSignedInt b) := by
  unfold ssubChecked
  by_cases h : inSignedRangeBool (toSignedInt a - toSignedInt b) = true
  · have hr := (inSignedRangeBool_eq_true_iff _).mp h
    simp [h, hr]
  · have hfalse : inSignedRangeBool (toSignedInt a - toSignedInt b) = false :=
      Bool.eq_false_iff.mpr h
    have hnr : ¬ inSignedRange (toSignedInt a - toSignedInt b) :=
      fun hr => h ((inSignedRangeBool_eq_true_iff _).mpr hr)
    simp [hfalse, hnr]

/-- Soundness & completeness of `I64.smulChecked`. -/
theorem smulChecked_eq_some_iff (a b r : I64) :
    smulChecked a b = some r ↔
      inSignedRange (toSignedInt a * toSignedInt b) ∧ r = smul a b := by
  unfold smulChecked
  by_cases h : inSignedRangeBool (toSignedInt a * toSignedInt b) = true
  · have hr := (inSignedRangeBool_eq_true_iff _).mp h
    simp only [h, ↓reduceIte, Option.some.injEq]
    exact ⟨fun heq => ⟨hr, heq.symm⟩, fun ⟨_, heq⟩ => heq.symm⟩
  · have hfalse : inSignedRangeBool (toSignedInt a * toSignedInt b) = false :=
      Bool.eq_false_iff.mpr h
    have hnr : ¬ inSignedRange (toSignedInt a * toSignedInt b) :=
      fun hr => h ((inSignedRangeBool_eq_true_iff _).mpr hr)
    simp [hfalse, hnr]

theorem smulChecked_sound {a b r : I64} (h : smulChecked a b = some r) :
    inSignedRange (toSignedInt a * toSignedInt b) ∧
    r = smul a b ∧
    toSignedInt r = toSignedInt a * toSignedInt b := by
  obtain ⟨hr, rfl⟩ := (smulChecked_eq_some_iff a b r).mp h
  exact ⟨hr, rfl, smul_exact a b hr⟩

theorem smulChecked_none_iff (a b : I64) :
    smulChecked a b = none ↔ ¬ inSignedRange (toSignedInt a * toSignedInt b) := by
  unfold smulChecked
  by_cases h : inSignedRangeBool (toSignedInt a * toSignedInt b) = true
  · have hr := (inSignedRangeBool_eq_true_iff _).mp h
    simp [h, hr]
  · have hfalse : inSignedRangeBool (toSignedInt a * toSignedInt b) = false :=
      Bool.eq_false_iff.mpr h
    have hnr : ¬ inSignedRange (toSignedInt a * toSignedInt b) :=
      fun hr => h ((inSignedRangeBool_eq_true_iff _).mpr hr)
    simp [hfalse, hnr]

/-- Concrete overflow rejection witnesses for `saddChecked`, `ssubChecked`, `smulChecked`,
    and `sdivChecked`. -/
theorem checked_overflow_witnesses :
    saddChecked 0x7fffffffffffffff#64 1#64 = none ∧
    ssubChecked 0x8000000000000000#64 1#64 = none ∧
    smulChecked 0x0000000100000000#64 0x0000000100000000#64 = none ∧
    sdivChecked 0x8000000000000000#64 0xffffffffffffffff#64 = none := by
  decide

/-- Wrela spec §4.1 total division-by-zero law: `a / 0 = 0` for all `a : I64`. -/
theorem sdiv_zero_right (a : I64) :
    sdiv a 0#64 = 0#64 ∧ toSignedInt (sdiv a 0#64) = 0 := by
  refine ⟨by simp [sdiv], by simp [sdiv]; decide⟩

/-- For every nonzero divisor `b ≠ 0#64`, `I64.sdiv` agrees bit-for-bit with RV64M `DIV`
    (`Wrela.Isa.Rv64.rvDiv64`). -/
theorem sdiv_eq_rvDiv64_of_ne_zero (a b : I64) (hb : b ≠ 0#64) :
    sdiv a b = Wrela.Isa.Rv64.rvDiv64 a b := by
  unfold sdiv Wrela.Isa.Rv64.rvDiv64
  have hbeq : (b == 0#64) = false := beq_false_of_ne hb
  simp [hbeq]

/-- Exact bit-for-bit equality between `I64.srem` and RV64M `REM` (`Wrela.Isa.Rv64.rvRem64`). -/
theorem srem_eq_rvRem64 (a b : I64) : srem a b = Wrela.Isa.Rv64.rvRem64 a b := rfl

private theorem int_tdiv_inSignedRange {a b : I64}
    (hb0 : b ≠ 0#64)
    (hnoOvf : ¬ (a = 0x8000000000000000#64 ∧ b = 0xffffffffffffffff#64)) :
    inSignedRange (Int.tdiv a.toInt b.toInt) := by
  have ha := toSignedInt_bounds a
  have hb := toSignedInt_bounds b
  unfold inSignedRange MIN_INT MAX_INT at ha hb ⊢
  unfold toSignedInt at ha hb
  have hbIntNe0 : b.toInt ≠ 0 := by
    intro h0
    apply hb0
    have hof : BitVec.ofInt 64 b.toInt = BitVec.ofInt 64 0 := congrArg (BitVec.ofInt 64) h0
    simpa [BitVec.ofInt_toInt] using hof
  by_cases hb1 : b.toInt = 1
  · rw [hb1, Int.tdiv_one]
    exact ha
  · by_cases hbm1 : b.toInt = -1
    · have haNeMin : a.toInt ≠ -(2 ^ 63 : Int) := by
        intro haMin
        apply hnoOvf
        constructor
        · have hof := congrArg (BitVec.ofInt 64) haMin
          simpa [BitVec.ofInt_toInt] using hof
        · have hof := congrArg (BitVec.ofInt 64) hbm1
          simpa [BitVec.ofInt_toInt] using hof
      rw [hbm1, Int.tdiv_neg, Int.tdiv_one]
      omega
    · have hbAbs : 2 ≤ b.toInt.natAbs := by omega
      have haAbs : a.toInt.natAbs ≤ 2 ^ 63 := by omega
      have hdivAbs : (Int.tdiv a.toInt b.toInt).natAbs ≤ 2 ^ 62 := by
        rw [Int.natAbs_tdiv]
        have h1 : a.toInt.natAbs / b.toInt.natAbs ≤ a.toInt.natAbs / 2 :=
          Nat.div_le_div_left hbAbs (by decide)
        have h2 : a.toInt.natAbs / 2 ≤ 2 ^ 63 / 2 :=
          Nat.div_le_div_right haAbs
        exact Nat.le_trans h1 (Nat.le_trans h2 (by decide))
      omega

/-- Complete exactness specification for `I64.sdiv` (matching Wrela `x / 0 = 0` and RV64M `DIV`
    on nonzero divisors):
    1. Division by zero returns `0#64` (`toSignedInt = 0`, matching `V3_V4_GRAMMAR_SPEC.md` §4.1).
    2. For every `b ≠ 0#64`, `sdiv a b = Wrela.Isa.Rv64.rvDiv64 a b`.
    3. `MIN_INT / -1` wraps to `MIN_INT` (`0x8000000000000000#64`).
    4. All other pairs return exact truncated-toward-zero quotient `Int.tdiv a.toInt b.toInt`. -/
theorem sdiv_rv64_exact (a b : I64) :
    (b = 0#64 → sdiv a b = 0#64 ∧ toSignedInt (sdiv a b) = 0) ∧
    (b ≠ 0#64 → sdiv a b = Wrela.Isa.Rv64.rvDiv64 a b) ∧
    (a = 0x8000000000000000#64 → b = 0xffffffffffffffff#64 →
      sdiv a b = 0x8000000000000000#64 ∧ toSignedInt (sdiv a b) = MIN_INT) ∧
    (b ≠ 0#64 → ¬ (a = 0x8000000000000000#64 ∧ b = 0xffffffffffffffff#64) →
      toSignedInt (sdiv a b) = Int.tdiv (toSignedInt a) (toSignedInt b)) := by
  refine ⟨?_, sdiv_eq_rvDiv64_of_ne_zero a b, ?_, ?_⟩
  · intro hb; subst hb; exact sdiv_zero_right a
  · intro ha hb; subst ha; subst hb
    refine ⟨by decide, by decide⟩
  · intro hb0 hnoOvf
    unfold sdiv
    have hbeq0 : (b == 0#64) = false := beq_false_of_ne hb0
    have hovf : (a == 0x8000000000000000#64 && b == 0xffffffffffffffff#64) = false := by
      cases ha : (a == 0x8000000000000000#64) with
      | false => rfl
      | true =>
        cases hb : (b == 0xffffffffffffffff#64) with
        | false => rfl
        | true =>
          exact absurd ⟨beq_iff_eq.mp ha, beq_iff_eq.mp hb⟩ hnoOvf
    simp only [hbeq0, hovf, Bool.false_eq_true, ↓reduceIte]
    exact toSignedInt_ofSignedInt (Int.tdiv a.toInt b.toInt) (int_tdiv_inSignedRange hb0 hnoOvf)

/-- Soundness of `I64.sdivChecked`: returns `some r` iff not `MIN_INT / -1`, and satisfies
    `b = 0 → r = 0#64` and `b ≠ 0 → toSignedInt r = Int.tdiv (toSignedInt a) (toSignedInt b)`. -/
theorem sdivChecked_sound {a b r : I64} (h : sdivChecked a b = some r) :
    r = sdiv a b ∧
    (b = 0#64 → r = 0#64 ∧ toSignedInt r = 0) ∧
    (b ≠ 0#64 →
      ¬ (a = 0x8000000000000000#64 ∧ b = 0xffffffffffffffff#64) ∧
      toSignedInt r = Int.tdiv (toSignedInt a) (toSignedInt b)) := by
  unfold sdivChecked at h
  by_cases hb0 : b = 0#64
  · subst hb0
    simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
    subst h
    exact ⟨by simp [sdiv], fun _ => ⟨rfl, by decide⟩, fun hne => absurd rfl hne⟩
  · have hbeq0 : (b == 0#64) = false := beq_false_of_ne hb0
    simp only [hbeq0, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hovf : (a == 0x8000000000000000#64 && b == 0xffffffffffffffff#64) = true
    · simp [hovf] at h
    · have hovfF : (a == 0x8000000000000000#64 && b == 0xffffffffffffffff#64) = false :=
        Bool.eq_false_iff.mpr hovf
      simp only [hovfF, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h
      have hnoOvf : ¬ (a = 0x8000000000000000#64 ∧ b = 0xffffffffffffffff#64) := by
        rintro ⟨rfl, rfl⟩
        simp at hovfF
      exact ⟨rfl, fun h0 => absurd h0 hb0,
             fun _ => ⟨hnoOvf, (sdiv_rv64_exact a b).2.2.2 hb0 hnoOvf⟩⟩

end I64

/-! ## 3. Exact Rational Numbers (`WRat`) — Zero NaN, Total Order, Exact Arithmetic -/

/-- Exact rational number `num / den` with strictly positive denominator (`den > 0`).
    Guarantees zero `NaN`, zero `-0.0` anomalies, and exact arbitrary-precision arithmetic. -/
structure WRat where
  num    : Int
  den    : Nat
  denPos : den > 0
  deriving Repr

namespace WRat

/-- Canonical rational zero `0 / 1`. -/
def zero : WRat := ⟨0, 1, by omega⟩

/-- Canonical rational one `1 / 1`. -/
def one : WRat := ⟨1, 1, by omega⟩

/-- Embed an integer `n` as `n / 1`. -/
def ofInt (n : Int) : WRat := ⟨n, 1, by omega⟩

/-- Embed a natural number `n` as `n / 1`. -/
def ofNat (n : Nat) : WRat := ⟨(n : Int), 1, by omega⟩

/-- Exact rational addition. -/
def add (a b : WRat) : WRat :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.denPos b.denPos⟩

/-- Exact rational negation. -/
def neg (a : WRat) : WRat :=
  ⟨-a.num, a.den, a.denPos⟩

/-- Exact rational subtraction. -/
def sub (a b : WRat) : WRat :=
  add a (neg b)

/-- Exact rational multiplication. -/
def mul (a b : WRat) : WRat :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.denPos b.denPos⟩

/-- Exact rational absolute value. -/
def abs (a : WRat) : WRat :=
  ⟨Int.ofNat a.num.natAbs, a.den, a.denPos⟩

/-- Exact partial rational reciprocal (returns `none` on zero, never `NaN`). -/
def inv (a : WRat) : Option WRat :=
  if h : a.num = 0 then
    none
  else
    some ⟨if a.num < 0 then -(a.den : Int) else (a.den : Int), a.num.natAbs, Int.natAbs_pos.mpr h⟩

/-- Exact partial rational division. -/
def div (a b : WRat) : Option WRat :=
  (inv b).map (mul a)

/-- Total zero-safe rational division (returns `0` on zero divisor, zero `NaN`). -/
def divTotal (a b : WRat) : WRat :=
  (div a b).getD zero

/-- Exact mathematical equivalence of rationals (`a.num * b.den = b.num * a.den`). -/
def eqv (a b : WRat) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

/-- Exact rational less-than-or-equal (`a.num * b.den ≤ b.num * a.den`). -/
def le (a b : WRat) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

/-- Exact rational strict less-than (`a.num * b.den < b.num * a.den`). -/
def lt (a b : WRat) : Prop :=
  a.num * (b.den : Int) < b.num * (a.den : Int)

instance (a b : WRat) : Decidable (eqv a b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) = b.num * (a.den : Int)))

instance (a b : WRat) : Decidable (le a b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) ≤ b.num * (a.den : Int)))

instance (a b : WRat) : Decidable (lt a b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) < b.num * (a.den : Int)))

/-- Computable boolean comparisons. -/
def beq (a b : WRat) : Bool := decide (eqv a b)
def ble (a b : WRat) : Bool := decide (le a b)
def blt (a b : WRat) : Bool := decide (lt a b)

/-- Exact rational minimum and maximum. -/
def min (a b : WRat) : WRat := if ble a b then a else b
def max (a b : WRat) : WRat := if ble a b then b else a

instance : Add WRat := ⟨WRat.add⟩
instance : Sub WRat := ⟨WRat.sub⟩
instance : Mul WRat := ⟨WRat.mul⟩
instance : Neg WRat := ⟨WRat.neg⟩
instance : LE WRat := ⟨WRat.le⟩
instance : LT WRat := ⟨WRat.lt⟩

theorem den_int_pos (a : WRat) : (0 : Int) < (a.den : Int) := by
  have h := a.denPos; omega

theorem den_int_ne_zero (a : WRat) : (a.den : Int) ≠ 0 := by
  have h := a.denPos; omega

theorem eqv_refl (a : WRat) : eqv a a := rfl

theorem eqv_symm {a b : WRat} (h : eqv a b) : eqv b a := h.symm

theorem eqv_trans {a b c : WRat} (hab : eqv a b) (hbc : eqv b c) : eqv a c := by
  unfold eqv at *
  have h1 : a.num * (b.den : Int) * (c.den : Int) = b.num * (a.den : Int) * (c.den : Int) :=
    congrArg (· * (c.den : Int)) hab
  have h2 : b.num * (c.den : Int) * (a.den : Int) = c.num * (b.den : Int) * (a.den : Int) :=
    congrArg (· * (a.den : Int)) hbc
  have hmul : (a.num * (c.den : Int)) * (b.den : Int) = (c.num * (a.den : Int)) * (b.den : Int) := by
    calc (a.num * (c.den : Int)) * (b.den : Int)
        = a.num * (b.den : Int) * (c.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (b.den : Int), ← Int.mul_assoc]
      _ = b.num * (a.den : Int) * (c.den : Int) := h1
      _ = b.num * (c.den : Int) * (a.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
      _ = c.num * (b.den : Int) * (a.den : Int) := h2
      _ = (c.num * (a.den : Int)) * (b.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int), ← Int.mul_assoc]
  exact Int.eq_of_mul_eq_mul_right (den_int_ne_zero b) hmul

theorem le_refl (a : WRat) : le a a := Int.le_refl _

theorem le_of_eqv {a b : WRat} (h : eqv a b) : le a b := by
  unfold eqv at h; unfold le; omega

theorem le_antisymm_eqv {a b : WRat} (h1 : le a b) (h2 : le b a) : eqv a b := by
  unfold le at h1 h2; unfold eqv; omega

theorem le_total (a b : WRat) : le a b ∨ le b a := by
  unfold le; omega

theorem le_trans {a b c : WRat} (hab : le a b) (hbc : le b c) : le a c := by
  unfold le at *
  have hc0 : (0 : Int) ≤ (c.den : Int) := by have := c.denPos; omega
  have ha0 : (0 : Int) ≤ (a.den : Int) := by have := a.denPos; omega
  have h1 : a.num * (b.den : Int) * (c.den : Int) ≤ b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hab hc0
  have h2 : b.num * (c.den : Int) * (a.den : Int) ≤ c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hbc ha0
  have hmul : (a.num * (c.den : Int)) * (b.den : Int) ≤ (c.num * (a.den : Int)) * (b.den : Int) := by
    have s1 : (a.num * (c.den : Int)) * (b.den : Int) = a.num * (b.den : Int) * (c.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (b.den : Int), ← Int.mul_assoc]
    have s2 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
    have s3 : c.num * (b.den : Int) * (a.den : Int) = (c.num * (a.den : Int)) * (b.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int), ← Int.mul_assoc]
    omega
  exact Int.le_of_mul_le_mul_right hmul (den_int_pos b)

/-- Zero-NaN trichotomy & reflexivity guarantee: every rational is self-equal and totally ordered. -/
theorem no_nan (a b : WRat) :
    eqv a a ∧ le a a ∧ (lt a b ∨ eqv a b ∨ lt b a) := by
  refine ⟨rfl, Int.le_refl _, ?_⟩
  unfold lt eqv
  omega

theorem ble_iff (a b : WRat) : ble a b = true ↔ le a b := by
  unfold ble; exact decide_eq_true_iff

theorem blt_iff (a b : WRat) : blt a b = true ↔ lt a b := by
  unfold blt; exact decide_eq_true_iff

theorem beq_iff (a b : WRat) : beq a b = true ↔ eqv a b := by
  unfold beq; exact decide_eq_true_iff

theorem le_of_eqv_left {a b c : WRat} (he : eqv a b) (hle : le b c) : le a c :=
  le_trans (le_of_eqv he) hle

theorem le_of_eqv_right {a b c : WRat} (hle : le a b) (he : eqv b c) : le a c :=
  le_trans hle (le_of_eqv he)

theorem add_comm (a b : WRat) : eqv (a + b) (b + a) := by
  show eqv (add a b) (add b a)
  unfold eqv add
  simp only [Int.natCast_mul]
  have h1 : a.num * (b.den : Int) + b.num * (a.den : Int) =
            b.num * (a.den : Int) + a.num * (b.den : Int) := Int.add_comm _ _
  have h2 : ((b.den : Int) * (a.den : Int)) = ((a.den : Int) * (b.den : Int)) := Int.mul_comm _ _
  rw [h1, h2]

theorem add_assoc (a b c : WRat) : eqv ((a + b) + c) (a + (b + c)) := by
  show eqv (add (add a b) c) (add a (add b c))
  unfold eqv add
  simp only [Int.natCast_mul]
  have h1 : (a.num * ↑b.den + b.num * ↑a.den) * ↑c.den + c.num * (↑a.den * ↑b.den) =
            a.num * (↑b.den * ↑c.den) + (b.num * ↑c.den + c.num * ↑b.den) * ↑a.den := by
    rw [Int.add_mul, Int.add_mul, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc,
        Int.add_assoc]
    congr 1
    congr 1
    · rw [Int.mul_comm (↑a.den : Int) (↑c.den : Int)]
    · rw [Int.mul_comm (↑a.den : Int) (↑b.den : Int)]
  have h2 : (↑a.den : Int) * (↑b.den * ↑c.den) = ↑a.den * ↑b.den * ↑c.den := by
    rw [Int.mul_assoc]
  rw [h1, h2]

theorem add_zero (a : WRat) : eqv (a + zero) a := by
  show eqv (add a zero) a
  unfold eqv add zero
  simp

theorem zero_add (a : WRat) : eqv (zero + a) a :=
  eqv_trans (add_comm zero a) (add_zero a)

theorem add_neg_eqv_zero (a : WRat) : eqv (a + -a) zero := by
  show eqv (add a (neg a)) zero
  unfold eqv add neg zero
  simp [Int.neg_mul]
  omega

theorem sub_self_eqv_zero (a : WRat) : eqv (a - a) zero :=
  add_neg_eqv_zero a

theorem mul_comm (a b : WRat) : eqv (a * b) (b * a) := by
  show eqv (mul a b) (mul b a)
  unfold eqv mul
  simp only [Int.natCast_mul]
  rw [Int.mul_comm a.num b.num, Int.mul_comm (b.den : Int) (a.den : Int)]

theorem mul_assoc (a b c : WRat) : eqv ((a * b) * c) (a * (b * c)) := by
  show eqv (mul (mul a b) c) (mul a (mul b c))
  unfold eqv mul
  simp only [Int.natCast_mul]
  rw [Int.mul_assoc a.num b.num c.num, Int.mul_assoc (a.den : Int) (b.den : Int) (c.den : Int)]

theorem mul_one (a : WRat) : eqv (a * one) a := by
  show eqv (mul a one) a
  unfold eqv mul one
  simp

theorem one_mul (a : WRat) : eqv (one * a) a :=
  eqv_trans (mul_comm one a) (mul_one a)

theorem mul_zero (a : WRat) : eqv (a * zero) zero := by
  show eqv (mul a zero) zero
  unfold eqv mul zero
  simp

theorem zero_mul (a : WRat) : eqv (zero * a) zero :=
  eqv_trans (mul_comm zero a) (mul_zero a)

theorem mul_add_distrib (a b c : WRat) : eqv (a * (b + c)) (a * b + a * c) := by
  show eqv (mul a (add b c)) (add (mul a b) (mul a c))
  unfold eqv mul add
  simp only [Int.natCast_mul]
  have hl : a.num * (b.num * ↑c.den + c.num * ↑b.den) * (↑a.den * ↑b.den * (↑a.den * ↑c.den)) =
            (a.num * b.num * ↑c.den + a.num * c.num * ↑b.den) * (↑a.den * ↑b.den * (↑a.den * ↑c.den)) := by
    rw [Int.mul_add, ← Int.mul_assoc a.num b.num, ← Int.mul_assoc a.num c.num]
  rw [hl, Int.add_mul, Int.add_mul]
  congr 1
  · rw [Int.mul_assoc (a.num * b.num) (↑c.den : Int),
        Int.mul_assoc (a.num * b.num) ((↑a.den : Int) * ↑c.den)]
    congr 1
    calc (↑c.den : Int) * (↑a.den * ↑b.den * (↑a.den * ↑c.den))
        = (↑a.den * ↑c.den) * (↑c.den * (↑a.den * ↑b.den)) := by
          rw [Int.mul_comm (↑a.den * ↑b.den) (↑a.den * ↑c.den), ← Int.mul_assoc,
              Int.mul_comm (↑c.den : Int) (↑a.den * ↑c.den), Int.mul_assoc]
      _ = (↑a.den * ↑c.den) * (↑a.den * (↑b.den * ↑c.den)) := by
          congr 1
          rw [Int.mul_comm (↑c.den : Int) (↑a.den * ↑b.den), Int.mul_assoc]
  · rw [Int.mul_assoc (a.num * c.num) (↑b.den : Int),
        Int.mul_assoc (a.num * c.num) ((↑a.den : Int) * ↑b.den)]
    congr 1
    calc (↑b.den : Int) * (↑a.den * ↑b.den * (↑a.den * ↑c.den))
        = (↑a.den * ↑b.den) * (↑b.den * (↑a.den * ↑c.den)) := by
          rw [← Int.mul_assoc, Int.mul_comm (↑b.den : Int) (↑a.den * ↑b.den), Int.mul_assoc]
      _ = (↑a.den * ↑b.den) * (↑a.den * (↑b.den * ↑c.den)) := by
          congr 1
          rw [← Int.mul_assoc, Int.mul_comm (↑b.den : Int) (↑a.den : Int), Int.mul_assoc]

theorem add_mul_distrib (a b c : WRat) : eqv ((a + b) * c) (a * c + b * c) := by
  have h1 : eqv ((a + b) * c) (c * (a + b)) := mul_comm (a + b) c
  have h2 : eqv (c * (a + b)) (c * a + c * b) := mul_add_distrib c a b
  have h3 : eqv (c * a + c * b) (a * c + b * c) := by
    show eqv (add (mul c a) (mul c b)) (add (mul a c) (mul b c))
    unfold eqv add mul
    simp only [Int.natCast_mul]
    rw [Int.mul_comm c.num a.num, Int.mul_comm c.num b.num,
        Int.mul_comm (c.den : Int) (a.den : Int), Int.mul_comm (c.den : Int) (b.den : Int)]
  exact eqv_trans (eqv_trans h1 h2) h3

theorem add_eqv_add {a1 a2 b1 b2 : WRat} (ha : eqv a1 a2) (hb : eqv b1 b2) :
    eqv (a1 + b1) (a2 + b2) := by
  show eqv (add a1 b1) (add a2 b2)
  unfold eqv add at *
  simp only [Int.natCast_mul]
  rw [Int.add_mul, Int.add_mul]
  congr 1
  · calc a1.num * ↑b1.den * (↑a2.den * ↑b2.den)
        = (a1.num * ↑a2.den) * (↑b1.den * ↑b2.den) := by
          rw [Int.mul_assoc, ← Int.mul_assoc (↑b1.den : Int), Int.mul_comm (↑b1.den : Int) (↑a2.den : Int),
              Int.mul_assoc (↑a2.den : Int), ← Int.mul_assoc]
      _ = (a2.num * ↑a1.den) * (↑b1.den * ↑b2.den) := by rw [ha]
      _ = a2.num * ↑b2.den * (↑a1.den * ↑b1.den) := by
          rw [Int.mul_assoc, Int.mul_comm (↑b1.den : Int) (↑b2.den : Int),
              ← Int.mul_assoc (↑a1.den : Int), Int.mul_comm (↑a1.den : Int) (↑b2.den : Int),
              Int.mul_assoc (↑b2.den : Int), ← Int.mul_assoc]
  · calc b1.num * ↑a1.den * (↑a2.den * ↑b2.den)
        = (b1.num * ↑b2.den) * (↑a1.den * ↑a2.den) := by
          rw [Int.mul_assoc, Int.mul_comm (↑a2.den : Int) (↑b2.den : Int), ← Int.mul_assoc (↑a1.den : Int),
              Int.mul_comm (↑a1.den : Int) (↑b2.den : Int), Int.mul_assoc (↑b2.den : Int), ← Int.mul_assoc]
      _ = (b2.num * ↑b1.den) * (↑a1.den * ↑a2.den) := by rw [hb]
      _ = b2.num * ↑a2.den * (↑a1.den * ↑b1.den) := by
          rw [Int.mul_assoc, Int.mul_comm (↑a1.den : Int) (↑a2.den : Int), ← Int.mul_assoc (↑b1.den : Int),
              Int.mul_comm (↑b1.den : Int) (↑a2.den : Int), Int.mul_assoc (↑a2.den : Int),
              Int.mul_comm (↑b1.den : Int) (↑a1.den : Int), ← Int.mul_assoc]

theorem neg_eqv_neg {a b : WRat} (h : eqv a b) : eqv (-a) (-b) := by
  show eqv (neg a) (neg b)
  unfold eqv neg at *
  simp [Int.neg_mul, h]

theorem sub_eqv_sub {a1 a2 b1 b2 : WRat} (ha : eqv a1 a2) (hb : eqv b1 b2) :
    eqv (a1 - b1) (a2 - b2) :=
  add_eqv_add ha (neg_eqv_neg hb)

theorem mul_eqv_mul {a1 a2 b1 b2 : WRat} (ha : eqv a1 a2) (hb : eqv b1 b2) :
    eqv (a1 * b1) (a2 * b2) := by
  show eqv (mul a1 b1) (mul a2 b2)
  unfold eqv mul at *
  simp only [Int.natCast_mul]
  calc a1.num * b1.num * (↑a2.den * ↑b2.den)
      = (a1.num * ↑a2.den) * (b1.num * ↑b2.den) := by
        rw [Int.mul_assoc, ← Int.mul_assoc b1.num, Int.mul_comm b1.num (↑a2.den : Int),
            Int.mul_assoc (↑a2.den : Int), ← Int.mul_assoc]
    _ = (a2.num * ↑a1.den) * (b2.num * ↑b1.den) := by rw [ha, hb]
    _ = a2.num * b2.num * (↑a1.den * ↑b1.den) := by
        rw [Int.mul_assoc, ← Int.mul_assoc (↑a1.den : Int), Int.mul_comm (↑a1.den : Int) b2.num,
            Int.mul_assoc b2.num, ← Int.mul_assoc]

theorem add_le_add {a1 a2 b1 b2 : WRat} (ha : le a1 a2) (hb : le b1 b2) :
    le (a1 + b1) (a2 + b2) := by
  show le (add a1 b1) (add a2 b2)
  unfold le add at *
  simp only [Int.natCast_mul]
  have hb1 : (0 : Int) ≤ (b1.den : Int) := by have := b1.denPos; omega
  have hb2 : (0 : Int) ≤ (b2.den : Int) := by have := b2.denPos; omega
  have ha1 : (0 : Int) ≤ (a1.den : Int) := by have := a1.denPos; omega
  have ha2 : (0 : Int) ≤ (a2.den : Int) := by have := a2.denPos; omega
  have h1 : (a1.num * ↑a2.den) * (↑b1.den * ↑b2.den) ≤ (a2.num * ↑a1.den) * (↑b1.den * ↑b2.den) :=
    Int.mul_le_mul_of_nonneg_right ha (Int.mul_nonneg hb1 hb2)
  have h2 : (b1.num * ↑b2.den) * (↑a1.den * ↑a2.den) ≤ (b2.num * ↑b1.den) * (↑a1.den * ↑a2.den) :=
    Int.mul_le_mul_of_nonneg_right hb (Int.mul_nonneg ha1 ha2)
  have e1 : a1.num * ↑b1.den * (↑a2.den * ↑b2.den) = (a1.num * ↑a2.den) * (↑b1.den * ↑b2.den) := by
    rw [Int.mul_assoc, ← Int.mul_assoc (↑b1.den : Int), Int.mul_comm (↑b1.den : Int) (↑a2.den : Int),
        Int.mul_assoc (↑a2.den : Int), ← Int.mul_assoc]
  have e2 : a2.num * ↑b2.den * (↑a1.den * ↑b1.den) = (a2.num * ↑a1.den) * (↑b1.den * ↑b2.den) := by
    rw [Int.mul_assoc, ← Int.mul_assoc (↑b2.den : Int), Int.mul_comm (↑b2.den : Int) (↑a1.den : Int),
        Int.mul_assoc (↑a1.den : Int), Int.mul_comm (↑b2.den : Int) (↑b1.den : Int), ← Int.mul_assoc]
  have e3 : b1.num * ↑a1.den * (↑a2.den * ↑b2.den) = (b1.num * ↑b2.den) * (↑a1.den * ↑a2.den) := by
    rw [Int.mul_assoc, Int.mul_comm (↑a2.den : Int) (↑b2.den : Int), ← Int.mul_assoc (↑a1.den : Int),
        Int.mul_comm (↑a1.den : Int) (↑b2.den : Int), Int.mul_assoc (↑b2.den : Int), ← Int.mul_assoc]
  have e4 : b2.num * ↑a2.den * (↑a1.den * ↑b1.den) = (b2.num * ↑b1.den) * (↑a1.den * ↑a2.den) := by
    rw [Int.mul_assoc, Int.mul_comm (↑a1.den : Int) (↑b1.den : Int), ← Int.mul_assoc (↑a2.den : Int),
        Int.mul_comm (↑a2.den : Int) (↑b1.den : Int), Int.mul_assoc (↑b1.den : Int),
        Int.mul_comm (↑a2.den : Int) (↑a1.den : Int), ← Int.mul_assoc]
  rw [Int.add_mul, Int.add_mul, e1, e2, e3, e4]
  exact Int.add_le_add h1 h2

theorem zero_le_iff (a : WRat) : le zero a ↔ 0 ≤ a.num := by
  unfold le zero; simp

theorem zero_lt_iff (a : WRat) : lt zero a ↔ 0 < a.num := by
  unfold lt zero; simp

theorem le_one_iff (a : WRat) : le a one ↔ a.num ≤ (a.den : Int) := by
  unfold le one; simp

theorem mul_le_mul_of_nonneg_left {k a b : WRat} (hk : le zero k) (hab : le a b) :
    le (k * a) (k * b) := by
  show le (mul k a) (mul k b)
  rw [zero_le_iff] at hk
  unfold le mul at *
  simp only [Int.natCast_mul]
  have hkd : (0 : Int) ≤ (k.den : Int) := by have := k.denPos; omega
  have h := Int.mul_le_mul_of_nonneg_left hab (Int.mul_nonneg hk hkd)
  have e1 : k.num * a.num * (↑k.den * ↑b.den) = (k.num * ↑k.den) * (a.num * ↑b.den) := by
    rw [Int.mul_assoc, ← Int.mul_assoc a.num, Int.mul_comm a.num (↑k.den : Int),
        Int.mul_assoc (↑k.den : Int), ← Int.mul_assoc]
  have e2 : k.num * b.num * (↑k.den * ↑a.den) = (k.num * ↑k.den) * (b.num * ↑a.den) := by
    rw [Int.mul_assoc, ← Int.mul_assoc b.num, Int.mul_comm b.num (↑k.den : Int),
        Int.mul_assoc (↑k.den : Int), ← Int.mul_assoc]
  rw [e1, e2]
  exact h

theorem mul_le_mul_of_nonneg_right {k a b : WRat} (hk : le zero k) (hab : le a b) :
    le (a * k) (b * k) :=
  le_of_eqv_left (mul_comm a k) (le_of_eqv_right (mul_le_mul_of_nonneg_left hk hab) (mul_comm k b))

theorem mul_nonneg {a b : WRat} (ha : le zero a) (hb : le zero b) : le zero (a * b) := by
  rw [zero_le_iff] at *
  exact Int.mul_nonneg ha hb

theorem sq_nonneg (a : WRat) : le zero (a * a) := by
  rw [zero_le_iff]
  show 0 ≤ a.num * a.num
  by_cases h : 0 ≤ a.num
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -a.num := by omega
    have hmul : 0 ≤ (-a.num) * (-a.num) := Int.mul_nonneg hneg hneg
    simpa [Int.neg_mul, Int.mul_neg] using hmul

theorem abs_nonneg (a : WRat) : le zero (abs a) := by
  rw [zero_le_iff]
  exact Int.natCast_nonneg a.num.natAbs

theorem abs_eqv_of_eqv {a b : WRat} (h : eqv a b) : eqv (abs a) (abs b) := by
  unfold eqv abs at *
  dsimp only
  simp only [Int.ofNat_eq_natCast]
  have h1 : (a.num * ↑b.den).natAbs = (b.num * ↑a.den).natAbs := congrArg Int.natAbs h
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at h1
  have h2 : ((a.num.natAbs * b.den : Nat) : Int) = ((b.num.natAbs * a.den : Nat) : Int) :=
    congrArg Nat.cast h1
  simpa [Int.natCast_mul] using h2

theorem abs_neg (a : WRat) : abs (-a) = abs a := by
  show abs (neg a) = abs a
  unfold abs neg
  simp [Int.natAbs_neg]

theorem abs_sub_comm (a b : WRat) : eqv (abs (a - b)) (abs (b - a)) := by
  show eqv (abs (add a (neg b))) (abs (add b (neg a)))
  unfold eqv abs add neg
  simp only [Int.natCast_mul, Int.neg_mul]
  have h1 : (a.num * ↑b.den + -(b.num * ↑a.den)).natAbs =
            (b.num * ↑a.den + -(a.num * ↑b.den)).natAbs := by omega
  rw [h1, Int.mul_comm (b.den : Int) (a.den : Int)]

theorem abs_mul (a b : WRat) : eqv (abs (a * b)) (abs a * abs b) := by
  show eqv (abs (mul a b)) (mul (abs a) (abs b))
  unfold eqv abs mul
  simp only [Int.ofNat_eq_natCast, Int.natAbs_mul, Int.natCast_mul]

theorem abs_triangle (a b : WRat) : le (abs (a + b)) (abs a + abs b) := by
  show le (abs (add a b)) (add (abs a) (abs b))
  unfold le abs add
  simp only [Int.natCast_mul, Int.ofNat_eq_natCast]
  have ha := a.denPos
  have hb := b.denPos
  have hnat : (a.num * ↑b.den + b.num * ↑a.den).natAbs ≤
      (a.num * ↑b.den).natAbs + (b.num * ↑a.den).natAbs := by omega
  have h1 : ((a.num * ↑b.den).natAbs : Int) = (a.num.natAbs : Int) * ↑b.den := by
    rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natCast_mul]
  have h2 : ((b.num * ↑a.den).natAbs : Int) = (b.num.natAbs : Int) * ↑a.den := by
    rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natCast_mul]
  have hle : ((a.num * ↑b.den + b.num * ↑a.den).natAbs : Int) ≤
      (a.num.natAbs : Int) * ↑b.den + (b.num.natAbs : Int) * ↑a.den := by
    omega
  have hden0 : (0 : Int) ≤ (↑a.den * ↑b.den : Int) :=
    Int.mul_nonneg (by omega) (by omega)
  exact Int.mul_le_mul_of_nonneg_right hle hden0

theorem mul_inv_eqv_one {a b : WRat} (h : inv a = some b) : eqv (a * b) one := by
  unfold inv at h
  split at h
  · cases h
  · next hne =>
    cases h
    show eqv (mul a _) one
    unfold eqv mul one
    simp only [Int.natCast_mul, Int.one_mul]
    by_cases hlt : a.num < 0
    · simp only [hlt, ↓reduceIte]
      have hna : (a.num.natAbs : Int) = -a.num := by omega
      rw [hna, Int.mul_neg, Int.mul_neg]
      simp [Int.mul_comm]
    · simp only [hlt, ↓reduceIte]
      have hna : (a.num.natAbs : Int) = a.num := by omega
      rw [hna]
      simp [Int.mul_comm]

theorem inv_pos_of_pos {a b : WRat} (ha : lt zero a) (h : inv a = some b) : lt zero b := by
  rw [zero_lt_iff] at ha ⊢
  unfold inv at h
  split at h
  · cases h
  · cases h
    have hnot : ¬ (a.num < 0) := by omega
    simp only [hnot, ↓reduceIte]
    exact den_int_pos a

theorem abs_sub_le_of_bounds {x y eps : WRat}
    (h1 : le (x - y) eps) (h2 : le (y - x) eps) : le (abs (x - y)) eps := by
  change le (add x (neg y)) eps at h1
  change le (add y (neg x)) eps at h2
  show le (abs (add x (neg y))) eps
  unfold le add neg at h1 h2
  unfold le abs add neg
  simp only [Int.natCast_mul, Int.neg_mul, Int.ofNat_eq_natCast] at h1 h2 ⊢
  have h2' : (y.num * ↑x.den + -(x.num * ↑y.den)) * ↑eps.den ≤ eps.num * (↑x.den * ↑y.den) := by
    rw [Int.mul_comm (↑x.den : Int) (↑y.den : Int)]
    exact h2
  by_cases hsign : 0 ≤ x.num * ↑y.den + -(y.num * ↑x.den)
  · have hab : ((x.num * ↑y.den + -(y.num * ↑x.den)).natAbs : Int) =
        x.num * ↑y.den + -(y.num * ↑x.den) := by omega
    rw [hab]; exact h1
  · have hab : ((x.num * ↑y.den + -(y.num * ↑x.den)).natAbs : Int) =
        y.num * ↑x.den + -(x.num * ↑y.den) := by omega
    rw [hab]; exact h2'

end WRat

/-! ## 4. Exact Error-Bounded Reals (`RealBound`: `|out - exact| <= eps`) -/

/-- Exact rational error bound predicate: `0 ≤ eps ∧ |out - exact| ≤ eps`. -/
def RealBound (out exact eps : WRat) : Prop :=
  WRat.le WRat.zero eps ∧ WRat.le (WRat.abs (out - exact)) eps

namespace RealBound

theorem refl (x eps : WRat) (heps : WRat.le WRat.zero eps) : RealBound x x eps := by
  refine ⟨heps, ?_⟩
  have hz : WRat.eqv (WRat.abs (x - x)) WRat.zero := by
    have hsub := WRat.sub_self_eqv_zero x
    exact WRat.abs_eqv_of_eqv hsub
  exact WRat.le_of_eqv_left hz heps

theorem symm {a b eps : WRat} (h : RealBound a b eps) : RealBound b a eps :=
  ⟨h.1, WRat.le_of_eqv_left (WRat.abs_sub_comm b a) h.2⟩

theorem weaken {out exact e1 e2 : WRat} (h : RealBound out exact e1) (hle : WRat.le e1 e2) :
    RealBound out exact e2 :=
  ⟨WRat.le_trans h.1 hle, WRat.le_trans h.2 hle⟩

theorem add {a1 b1 e1 a2 b2 e2 : WRat}
    (h1 : RealBound a1 b1 e1) (h2 : RealBound a2 b2 e2) :
    RealBound (a1 + a2) (b1 + b2) (e1 + e2) := by
  refine ⟨?_, ?_⟩
  · have hz := WRat.add_le_add h1.1 h2.1
    exact WRat.le_of_eqv_left (WRat.eqv_symm (WRat.add_zero WRat.zero)) hz
  · have hrearr : WRat.eqv ((a1 + a2) - (b1 + b2)) ((a1 - b1) + (a2 - b2)) := by
      show WRat.eqv (WRat.add (WRat.add a1 a2) (WRat.neg (WRat.add b1 b2)))
                    (WRat.add (WRat.add a1 (WRat.neg b1)) (WRat.add a2 (WRat.neg b2)))
      have hneg : WRat.eqv (WRat.neg (WRat.add b1 b2)) (WRat.add (WRat.neg b1) (WRat.neg b2)) := by
        unfold WRat.eqv WRat.neg WRat.add
        simp only [Int.natCast_mul, Int.neg_add, Int.neg_mul]
      have hstep1 := WRat.add_eqv_add (WRat.eqv_refl (a1 + a2)) hneg
      have hstep2 : WRat.eqv ((a1 + a2) + (-b1 + -b2)) ((a1 + -b1) + (a2 + -b2)) := by
        have p1 := WRat.add_assoc a1 a2 (-b1 + -b2)
        have p2 := WRat.add_eqv_add (WRat.eqv_refl a1) (WRat.eqv_symm (WRat.add_assoc a2 (-b1) (-b2)))
        have p3 := WRat.add_eqv_add (WRat.eqv_refl a1)
                     (WRat.add_eqv_add (WRat.add_comm a2 (-b1)) (WRat.eqv_refl (-b2)))
        have p4 := WRat.add_eqv_add (WRat.eqv_refl a1) (WRat.add_assoc (-b1) a2 (-b2))
        have p5 := WRat.eqv_symm (WRat.add_assoc a1 (-b1) (a2 + -b2))
        exact WRat.eqv_trans p1 (WRat.eqv_trans p2 (WRat.eqv_trans p3 (WRat.eqv_trans p4 p5)))
      exact WRat.eqv_trans hstep1 hstep2
    have habs := WRat.abs_eqv_of_eqv hrearr
    have htri := WRat.abs_triangle (a1 - b1) (a2 - b2)
    have hsum := WRat.add_le_add h1.2 h2.2
    exact WRat.le_of_eqv_left habs (WRat.le_trans htri hsum)

theorem trans {a b c e1 e2 : WRat}
    (h1 : RealBound a b e1) (h2 : RealBound b c e2) :
    RealBound a c (e1 + e2) := by
  refine ⟨?_, ?_⟩
  · exact WRat.le_of_eqv_left (WRat.eqv_symm (WRat.add_zero WRat.zero)) (WRat.add_le_add h1.1 h2.1)
  · have hsplit : WRat.eqv (a - c) ((a - b) + (b - c)) := by
      have p1 : WRat.eqv ((a + -b) + (b + -c)) (a + ((-b + b) + -c)) := by
        have q1 := WRat.add_assoc a (-b) (b + -c)
        have q2 := WRat.add_eqv_add (WRat.eqv_refl a) (WRat.eqv_symm (WRat.add_assoc (-b) b (-c)))
        exact WRat.eqv_trans q1 q2
      have p2 : WRat.eqv (-b + b) WRat.zero :=
        WRat.eqv_trans (WRat.add_comm (-b) b) (WRat.add_neg_eqv_zero b)
      have p3 : WRat.eqv ((-b + b) + -c) (-c) :=
        WRat.eqv_trans (WRat.add_eqv_add p2 (WRat.eqv_refl (-c))) (WRat.zero_add (-c))
      have p4 : WRat.eqv (a + ((-b + b) + -c)) (a + -c) :=
        WRat.add_eqv_add (WRat.eqv_refl a) p3
      exact WRat.eqv_symm (WRat.eqv_trans p1 p4)
    have habs := WRat.abs_eqv_of_eqv hsplit
    exact WRat.le_of_eqv_left habs (WRat.le_trans (WRat.abs_triangle (a - b) (b - c)) (WRat.add_le_add h1.2 h2.2))

theorem scale {a b eps : WRat} (k : WRat) (h : RealBound a b eps) :
    RealBound (k * a) (k * b) (WRat.abs k * eps) := by
  refine ⟨WRat.mul_nonneg (WRat.abs_nonneg k) h.1, ?_⟩
  have hdist : WRat.eqv (k * a - k * b) (k * (a - b)) := by
    have hneg : WRat.eqv (-(k * b)) (k * -b) := by
      show WRat.eqv (WRat.neg (WRat.mul k b)) (WRat.mul k (WRat.neg b))
      unfold WRat.eqv WRat.neg WRat.mul
      simp [Int.mul_neg]
    exact WRat.eqv_trans (WRat.add_eqv_add (WRat.eqv_refl (k * a)) hneg)
      (WRat.eqv_symm (WRat.mul_add_distrib k a (-b)))
  have habs := WRat.eqv_trans (WRat.abs_eqv_of_eqv hdist) (WRat.abs_mul k (a - b))
  exact WRat.le_of_eqv_left habs (WRat.mul_le_mul_of_nonneg_left (WRat.abs_nonneg k) h.2)

end RealBound

/-! ## 5. Exact Scaled Integer Sugar (`Fixed scale`) with Truncated Multiply & Bounds -/

/-- Exact scaled fixed-point integer representing `raw / scale`. -/
structure Fixed (scale : Nat) where
  raw : Int
  deriving DecidableEq, BEq, Repr

namespace Fixed

def zero {scale : Nat} : Fixed scale := ⟨0⟩
def one  {scale : Nat} : Fixed scale := ⟨(scale : Int)⟩
def ofInt {scale : Nat} (n : Int) : Fixed scale := ⟨n * (scale : Int)⟩

def add {scale : Nat} (a b : Fixed scale) : Fixed scale := ⟨a.raw + b.raw⟩
def sub {scale : Nat} (a b : Fixed scale) : Fixed scale := ⟨a.raw - b.raw⟩
def neg {scale : Nat} (a : Fixed scale) : Fixed scale := ⟨-a.raw⟩

/-- Truncating (toward-zero) fixed-point multiplication: `trunc((a.raw * b.raw) / scale)`. -/
def mulTrunc {scale : Nat} (a b : Fixed scale) : Fixed scale :=
  ⟨(a.raw * b.raw).tdiv (scale : Int)⟩

/-- Convert a fixed-point value with `scale > 0` into its exact `WRat` denotation. -/
def toWRat {scale : Nat} (x : Fixed scale) (hs : scale > 0) : WRat :=
  ⟨x.raw, scale, hs⟩

/-- Raw integer range bounds predicate for fixed-point arithmetic. -/
def inBounds {scale : Nat} (lo hi : Int) (x : Fixed scale) : Prop :=
  lo ≤ x.raw ∧ x.raw ≤ hi

theorem toWRat_add {scale : Nat} (hs : scale > 0) (a b : Fixed scale) :
    WRat.eqv ((a.add b).toWRat hs) (a.toWRat hs + b.toWRat hs) := by
  show WRat.eqv ⟨a.raw + b.raw, scale, hs⟩ (WRat.add ⟨a.raw, scale, hs⟩ ⟨b.raw, scale, hs⟩)
  unfold WRat.eqv WRat.add
  simp only [Int.natCast_mul]
  rw [Int.add_mul, Int.add_mul, Int.mul_assoc, Int.mul_assoc]

theorem toWRat_sub {scale : Nat} (hs : scale > 0) (a b : Fixed scale) :
    WRat.eqv ((a.sub b).toWRat hs) (a.toWRat hs - b.toWRat hs) := by
  show WRat.eqv ⟨a.raw - b.raw, scale, hs⟩ (WRat.add ⟨a.raw, scale, hs⟩ (WRat.neg ⟨b.raw, scale, hs⟩))
  unfold WRat.eqv WRat.add WRat.neg
  simp only [Int.natCast_mul, Int.neg_mul]
  rw [Int.sub_mul, Int.add_mul, Int.neg_mul, Int.mul_assoc, Int.mul_assoc]
  omega

theorem add_bounds {scale : Nat} {lo1 hi1 lo2 hi2 : Int} {a b : Fixed scale}
    (ha : inBounds lo1 hi1 a) (hb : inBounds lo2 hi2 b) :
    inBounds (lo1 + lo2) (hi1 + hi2) (a.add b) := by
  unfold inBounds add at *; dsimp only; omega

theorem sub_bounds {scale : Nat} {lo1 hi1 lo2 hi2 : Int} {a b : Fixed scale}
    (ha : inBounds lo1 hi1 a) (hb : inBounds lo2 hi2 b) :
    inBounds (lo1 - hi2) (hi1 - lo2) (a.sub b) := by
  unfold inBounds sub at *; dsimp only; omega

theorem mulTrunc_bounds {scale : Nat} (_hs : scale > 0) {M1 M2 : Nat} {a b : Fixed scale}
    (ha : inBounds (-(M1 : Int)) (M1 : Int) a)
    (hb : inBounds (-(M2 : Int)) (M2 : Int) b) :
    inBounds (-((M1 * M2 / scale : Nat) : Int)) (((M1 * M2 / scale : Nat) : Int)) (a.mulTrunc b) := by
  unfold inBounds mulTrunc at *
  dsimp only
  have haNat : a.raw.natAbs ≤ M1 := by omega
  have hbNat : b.raw.natAbs ≤ M2 := by omega
  have hprod : (a.raw * b.raw).natAbs ≤ M1 * M2 := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul haNat hbNat
  have hdiv : ((a.raw * b.raw).tdiv (scale : Int)).natAbs ≤ M1 * M2 / scale := by
    rw [Int.natAbs_tdiv, Int.natAbs_natCast]
    exact Nat.div_le_div_right hprod
  omega

/-- Exact `RealBound` theorem for fixed-point truncated multiplication:
    `|mulTrunc(a, b) - a * b| ≤ 1 / scale`. -/
theorem mulTrunc_realBound {scale : Nat} (hs : scale > 0) (a b : Fixed scale) :
    RealBound ((a.mulTrunc b).toWRat hs) (a.toWRat hs * b.toWRat hs) ⟨1, scale, hs⟩ := by
  refine ⟨by rw [WRat.zero_le_iff]; dsimp only; omega, ?_⟩
  show WRat.le (WRat.abs (WRat.add ⟨(a.raw * b.raw).tdiv ↑scale, scale, hs⟩
                                   (WRat.neg (WRat.mul ⟨a.raw, scale, hs⟩ ⟨b.raw, scale, hs⟩))))
               ⟨1, scale, hs⟩
  unfold WRat.le WRat.abs WRat.add WRat.neg WRat.mul
  simp only [Int.natCast_mul, Int.one_mul, Int.neg_mul, Int.ofNat_eq_natCast]
  have htdiv : (scale : Int) * ((a.raw * b.raw).tdiv (scale : Int)) +
      (a.raw * b.raw).tmod (scale : Int) = a.raw * b.raw :=
    Int.mul_tdiv_add_tmod (a.raw * b.raw) (scale : Int)
  have hrem_lt : ((a.raw * b.raw).tmod (scale : Int)).natAbs < scale := by
    rw [Int.natAbs_tmod, Int.natAbs_natCast]
    exact Nat.mod_lt _ hs
  have hdiff : (a.raw * b.raw).tdiv ↑scale * (↑scale * ↑scale) + -(a.raw * b.raw * ↑scale) =
      -((a.raw * b.raw).tmod ↑scale * ↑scale) := by
    have hmul : (↑scale : Int) * (a.raw * b.raw).tdiv ↑scale * ↑scale +
        (a.raw * b.raw).tmod ↑scale * ↑scale = a.raw * b.raw * ↑scale := by
      rw [← Int.add_mul, htdiv]
    have hcomm : (a.raw * b.raw).tdiv ↑scale * (↑scale * ↑scale) =
        ↑scale * (a.raw * b.raw).tdiv ↑scale * ↑scale := by
      rw [← Int.mul_assoc, Int.mul_comm ((a.raw * b.raw).tdiv ↑scale) (↑scale : Int)]
    omega
  rw [hdiff]
  have hna : (-((a.raw * b.raw).tmod ↑scale * ↑scale)).natAbs =
      ((a.raw * b.raw).tmod ↑scale).natAbs * scale := by
    rw [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast]
  rw [hna, Int.natCast_mul]
  have hle_int : (((a.raw * b.raw).tmod ↑scale).natAbs : Int) ≤ (scale : Int) := by omega
  have hsq : (0 : Int) ≤ (scale : Int) * (scale : Int) := Int.mul_nonneg (by omega) (by omega)
  have h1 : (((a.raw * b.raw).tmod ↑scale).natAbs : Int) * ((scale : Int) * (scale : Int)) ≤
      (scale : Int) * ((scale : Int) * (scale : Int)) :=
    Int.mul_le_mul_of_nonneg_right hle_int hsq
  simpa [Int.mul_assoc] using h1

end Fixed

/-! ## 6. Inductive Finite Structures: Weighted Directed Graphs & Shortest Paths -/

/-- Weighted directed graph edge `src --(weight)--> dst`. -/
structure WEdge where
  src    : Nat
  dst    : Nat
  weight : Nat
  deriving DecidableEq, BEq, Repr

/-- Finite weighted directed graph over vertices `{0, ..., numNodes - 1}`. -/
structure FinGraph where
  numNodes : Nat
  edges    : List WEdge
  deriving DecidableEq, BEq, Repr

/-- Inductive finite directed path from vertex `u` to vertex `v` in graph `g`. -/
inductive GraphPath (g : FinGraph) : Nat → Nat → Type where
  | nil  (u : Nat) (hu : u < g.numNodes) : GraphPath g u u
  | cons {u v w : Nat} (e : WEdge)
         (he : e ∈ g.edges) (hsrc : e.src = u) (hdst : e.dst = v)
         (hu : u < g.numNodes) (hv : v < g.numNodes)
         (rest : GraphPath g v w) : GraphPath g u w

namespace GraphPath

/-- Exact total weight of a finite directed path. -/
def cost {g : FinGraph} : {u v : Nat} → GraphPath g u v → Nat
  | _, _, .nil _ _            => 0
  | _, _, .cons e _ _ _ _ _ r => e.weight + r.cost

/-- Concatenate two compatible paths `u ~> v` and `v ~> w`. -/
def append {g : FinGraph} : {u v w : Nat} → GraphPath g u v → GraphPath g v w → GraphPath g u w
  | _, _, _, .nil _ _, q                     => q
  | _, _, _, .cons e he hs hd hu hv r, q     => .cons e he hs hd hu hv (r.append q)

/-- Exact path cost additivity under concatenation. -/
theorem cost_append {g : FinGraph} {u v w : Nat}
    (p : GraphPath g u v) (q : GraphPath g v w) :
    (p.append q).cost = p.cost + q.cost := by
  induction p with
  | nil _ _ => simp [append, cost]
  | cons e he hs hd hu hv r ih =>
    simp [append, cost, ih, Nat.add_assoc]

end GraphPath

/-- Shortest-path optimality predicate: `d` is achieved by some path `u ~> v` and is a lower
    bound on every path `u ~> v` in `g`. -/
def HasShortestPath (g : FinGraph) (u v d : Nat) : Prop :=
  (∃ p : GraphPath g u v, p.cost = d) ∧
  (∀ p : GraphPath g u v, d ≤ p.cost)

/-- Shortest-path distance is unique. -/
theorem shortestPath_unique {g : FinGraph} {u v d1 d2 : Nat}
    (h1 : HasShortestPath g u v d1) (h2 : HasShortestPath g u v d2) :
    d1 = d2 := by
  obtain ⟨⟨p1, hp1⟩, hmin1⟩ := h1
  obtain ⟨⟨p2, hp2⟩, hmin2⟩ := h2
  have hle1 : d1 ≤ d2 := hp2 ▸ hmin1 p2
  have hle2 : d2 ≤ d1 := hp1 ▸ hmin2 p1
  omega

/-- Proved triangle inequality for shortest paths: `d(u, w) ≤ d(u, v) + d(v, w)`. -/
theorem shortestPath_triangle {g : FinGraph} {u v w duv dvw duw : Nat}
    (huv : HasShortestPath g u v duv)
    (hvw : HasShortestPath g v w dvw)
    (huw : HasShortestPath g u w duw) :
    duw ≤ duv + dvw := by
  obtain ⟨p, hp⟩ := huv.1
  obtain ⟨q, hq⟩ := hvw.1
  have hbound := huw.2 (p.append q)
  rw [GraphPath.cost_append, hp, hq] at hbound
  exact hbound

/-- Edge-relaxation triangle inequality: for every edge `v --(w)--> target`,
    `d(u, target) ≤ d(u, v) + w`. -/
theorem shortestPath_edge_triangle {g : FinGraph} {u v target dv dt : Nat}
    (e : WEdge) (he : e ∈ g.edges) (hsrc : e.src = v) (hdst : e.dst = target)
    (hv : v < g.numNodes) (ht : target < g.numNodes)
    (huv : HasShortestPath g u v dv)
    (hut : HasShortestPath g u target dt) :
    dt ≤ dv + e.weight := by
  obtain ⟨p, hp⟩ := huv.1
  let edgePath : GraphPath g v target :=
    GraphPath.cons e he hsrc hdst hv ht (GraphPath.nil target ht)
  have hbound := hut.2 (p.append edgePath)
  rw [GraphPath.cost_append, hp] at hbound
  simpa [edgePath, GraphPath.cost] using hbound

/-- Dual-potential lower bound (Bellman/Dijkstra optimality lemma):
    if `dist` satisfies `dist e.dst ≤ dist e.src + e.weight` on every edge, then
    for EVERY path `p : GraphPath g u v`, `dist v ≤ dist u + p.cost`. -/
theorem path_cost_ge_potential {g : FinGraph} (dist : Nat → Nat)
    (hrelax : ∀ e ∈ g.edges, dist e.dst ≤ dist e.src + e.weight) :
    ∀ {u v : Nat} (p : GraphPath g u v), dist v ≤ dist u + p.cost := by
  intro u v p
  induction p with
  | nil u _ => simp [GraphPath.cost]
  | cons e he hs hd _ _ r ih =>
    have hstep := hrelax e he
    rw [hs, hd] at hstep
    simp only [GraphPath.cost]
    omega

/-- General shortest-path optimality theorem from a feasible Bellman potential and witness path. -/
theorem shortestPath_of_potential {g : FinGraph} (dist : Nat → Nat) (src dst : Nat)
    (hsrc : dist src = 0)
    (hrelax : ∀ e ∈ g.edges, dist e.dst ≤ dist e.src + e.weight)
    (witness : GraphPath g src dst)
    (hwit : witness.cost = dist dst) :
    HasShortestPath g src dst (dist dst) := by
  refine ⟨⟨witness, hwit⟩, fun p => ?_⟩
  have h := path_cost_ge_potential dist hrelax p
  omega

/-- Concrete 4-node weighted routing graph with competing direct and multi-hop paths:
    - `0 -> 3` direct: cost 9
    - `0 -> 1 -> 3`: cost 4 + 3 = 7
    - `0 -> 2 -> 3`: cost 2 + 7 = 9
    - `0 -> 2 -> 1 -> 3`: cost 2 + 1 + 3 = 6 (unique optimal path!). -/
def sampleRoutingGraph : FinGraph :=
  { numNodes := 4
    edges :=
      [ { src := 0, dst := 1, weight := 4 }
      , { src := 0, dst := 2, weight := 2 }
      , { src := 2, dst := 1, weight := 1 }
      , { src := 1, dst := 3, weight := 3 }
      , { src := 2, dst := 3, weight := 7 }
      , { src := 0, dst := 3, weight := 9 } ] }

/-- Optimal shortest-path potential for `sampleRoutingGraph` from source `0`: `[0, 3, 2, 6]`. -/
def sampleRoutingDist : Nat → Nat
  | 0 => 0
  | 1 => 3
  | 2 => 2
  | _ => 6

/-- Proved shortest-path optimality for the concrete `sampleRoutingGraph` spec (`0 ~> 3` = 6). -/
theorem shortestPath_optimal : HasShortestPath sampleRoutingGraph 0 3 6 := by
  let e02 : WEdge := { src := 0, dst := 2, weight := 2 }
  let e21 : WEdge := { src := 2, dst := 1, weight := 1 }
  let e13 : WEdge := { src := 1, dst := 3, weight := 3 }
  let wit : GraphPath sampleRoutingGraph 0 3 :=
    GraphPath.cons e02 (by simp [sampleRoutingGraph, e02]) rfl rfl (by decide) (by decide)
      (GraphPath.cons e21 (by simp [sampleRoutingGraph, e21]) rfl rfl (by decide) (by decide)
        (GraphPath.cons e13 (by simp [sampleRoutingGraph, e13]) rfl rfl (by decide) (by decide)
          (GraphPath.nil 3 (by decide))))
  have hrelax : ∀ e ∈ sampleRoutingGraph.edges,
      sampleRoutingDist e.dst ≤ sampleRoutingDist e.src + e.weight := by
    intro e he
    simp only [sampleRoutingGraph, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact shortestPath_of_potential sampleRoutingDist 0 3 rfl hrelax wit rfl

/-! ## 7. Step-Indexed Productive Streams & DBSP Incremental `len(delta)` Cost Bounds -/

/-- One small-step tick of a stream processor on an input chunk:
    either `stutter` (internal work without emitting yet) or `emit` (produces next output chunk). -/
inductive StreamTick (State OutChunk : Type) where
  | stutter (next : State)
  | emit    (next : State) (out : OutChunk)
  deriving DecidableEq, BEq, Repr

/-- Step-indexed productive stream specification with internal state, explicit state invariant
    `stateInv`, input/output chunk types, and per-chunk worst-case step bound `chunkBound : I → Nat`. -/
structure StreamSpec (State InChunk OutChunk : Type) where
  initState  : State
  stateInv   : State → Prop := fun _ => True
  tick       : State → InChunk → StreamTick State OutChunk
  chunkBound : InChunk → Nat

/-- Run a stream on one input chunk with at most `fuel` ticks, returning `(nextState, out, stepsUsed)`. -/
def runChunkFuel {S I O : Type} (spec : StreamSpec S I O) (st : S) (inp : I) :
    Nat → Option (S × O × Nat)
  | 0 => none
  | fuel + 1 =>
    match spec.tick st inp with
    | .emit next out => some (next, out, 1)
    | .stutter next =>
      match runChunkFuel spec next inp fuel with
      | none => none
      | some (st', out, n) => some (st', out, n + 1)

theorem runChunkFuel_steps_le {S I O : Type} (spec : StreamSpec S I O) (st : S) (inp : I)
    (fuel : Nat) {st' : S} {out : O} {steps : Nat}
    (h : runChunkFuel spec st inp fuel = some (st', out, steps)) :
    steps ≤ fuel := by
  induction fuel generalizing st st' out steps with
  | zero => cases h
  | succ k ih =>
    unfold runChunkFuel at h
    cases ht : spec.tick st inp with
    | emit next o =>
      simp only [ht, Option.some.injEq, Prod.mk.injEq] at h
      omega
    | stutter next =>
      simp only [ht] at h
      cases hr : runChunkFuel spec next inp k with
      | none => simp [hr] at h
      | some res =>
        rcases res with ⟨st1, o1, n1⟩
        simp only [hr, Option.some.injEq, Prod.mk.injEq] at h
        have hle := ih next hr
        omega

/-- Productivity obligation with explicit state invariant and positive per-chunk step bound:
    1. `spec.stateInv spec.initState` holds initially.
    2. Every chunk has a positive step bound `1 ≤ spec.chunkBound inp`.
    3. From any invariant-satisfying state `st` and any input chunk `inp`, the stream emits
       an output chunk within `≤ spec.chunkBound inp` ticks and preserves `spec.stateInv`. -/
def ProductiveStream {S I O : Type} (spec : StreamSpec S I O) : Prop :=
  spec.stateInv spec.initState ∧
  (∀ inp : I, 1 ≤ spec.chunkBound inp) ∧
  ∀ (st : S) (inp : I),
    spec.stateInv st →
    ∃ st' out steps,
      steps ≤ spec.chunkBound inp ∧
      runChunkFuel spec st inp (spec.chunkBound inp) = some (st', out, steps) ∧
      spec.stateInv st'

/-- Step-indexed execution of stream `spec` on an infinite input stream `inputs : Nat → I`,
    returning the `(postState, outChunk, stepsUsed)` at chunk index `k : Nat`. -/
def runStreamAt {S I O : Type} (spec : StreamSpec S I O) (inputs : Nat → I) :
    Nat → Option (S × O × Nat)
  | 0 => runChunkFuel spec spec.initState (inputs 0) (spec.chunkBound (inputs 0))
  | k + 1 =>
    match runStreamAt spec inputs k with
    | none => none
    | some (st, _, _) => runChunkFuel spec st (inputs (k + 1)) (spec.chunkBound (inputs (k + 1)))

/-- Productive stream progress theorem: a productive stream produces every output chunk `k`
    within `≤ spec.chunkBound (inputs k)` steps and maintains `spec.stateInv` for ALL `k : Nat`. -/
theorem productive_stream_progress {S I O : Type} (spec : StreamSpec S I O)
    (hprod : ProductiveStream spec) (inputs : Nat → I) :
    ∀ k : Nat, ∃ st out steps,
      steps ≤ spec.chunkBound (inputs k) ∧
      runStreamAt spec inputs k = some (st, out, steps) ∧
      spec.stateInv st := by
  obtain ⟨hinit, _, hstep⟩ := hprod
  intro k
  induction k with
  | zero =>
    unfold runStreamAt
    exact hstep spec.initState (inputs 0) hinit
  | succ k ih =>
    obtain ⟨stPrev, outPrev, stepsPrev, _, hprev, hinvPrev⟩ := ih
    unfold runStreamAt
    rw [hprev]
    exact hstep stPrev (inputs (k + 1)) hinvPrev

/-- Adversarial divergent / stuttering stream that never emits an output chunk. -/
def stutteringStream (bound : Nat) : StreamSpec Nat Nat Nat :=
  { initState  := 0
    stateInv   := fun _ => True
    tick       := fun st _ => .stutter (st + 1)
    chunkBound := fun _ => bound }

private theorem stutteringStream_runChunkFuel_none (bound fuel st inp : Nat) :
    runChunkFuel (stutteringStream bound) st inp fuel = none := by
  induction fuel generalizing st with
  | zero => rfl
  | succ k ih =>
    unfold runChunkFuel
    have ht : (stutteringStream bound).tick st inp = .stutter (st + 1) := rfl
    rw [ht]
    dsimp only
    rw [ih (st + 1)]

/-- Adversarial rejection theorem: a stuttering/divergent stream violating `chunkBound`
    fails `ProductiveStream`. -/
theorem non_productive_stream_rejected (bound : Nat) :
    ¬ ProductiveStream (stutteringStream bound) := by
  intro ⟨_, _, hstep⟩
  obtain ⟨_, _, _, _, hsome, _⟩ := hstep 0 0 trivial
  rw [stutteringStream_runChunkFuel_none] at hsome
  cases hsome

/-- Adversarial bounded-violation stream: stutters 3 times before emitting while claiming
    `chunkBound := fun _ => 2`. -/
def slowStutterStream : StreamSpec Nat Nat Nat :=
  { initState  := 0
    stateInv   := fun _ => True
    tick       := fun st inp => if st < 3 then .stutter (st + 1) else .emit 0 inp
    chunkBound := fun _ => 2 }

/-- A stream whose chunk latency exceeds `chunkBound` also fails `ProductiveStream`. -/
theorem slow_stream_violating_bound_rejected : ¬ ProductiveStream slowStutterStream := by
  intro ⟨_, _, hstep⟩
  obtain ⟨_, _, _, _, hsome, _⟩ := hstep 0 42 trivial
  simp [runChunkFuel, slowStutterStream] at hsome

/-! ### DBSP Incremental Change-Proportional (`len(delta)`) Cost Model & Sum Equivalence -/

/-- A DBSP delta chunk is a list of signed integer changes `±v`. -/
abbrev Delta := List Int

/-- Change-proportional cost budget predicate: step cost is bounded linearly in `len(delta)`. -/
def DBSPCostBound (costFn : Delta → Nat) (slope overhead : Nat) : Prop :=
  ∀ d : Delta, costFn d ≤ slope * d.length + overhead

/-- Sum of an integer list (used both for full batch recomputation and single delta aggregation). -/
def listIntSum : List Int → Int
  | []      => 0
  | x :: xs => x + listIntSum xs

theorem listIntSum_append (xs ys : List Int) :
    listIntSum (xs ++ ys) = listIntSum xs + listIntSum ys := by
  induction xs with
  | nil => simp [listIntSum]
  | cons x rest ih =>
    simp [listIntSum, ih, Int.add_assoc]

/-- Exact operation count of processing one delta list: `len(delta) + 1` steps. -/
def dbspDeltaSteps : Delta → Nat
  | []      => 1
  | _ :: xs => 1 + dbspDeltaSteps xs

theorem dbspDeltaSteps_eq (d : Delta) : dbspDeltaSteps d = d.length + 1 := by
  induction d with
  | nil => rfl
  | cons _ rest ih =>
    simp [dbspDeltaSteps, ih]
    omega

/-- DBSP incremental running-sum step: updates accumulator `acc` using only `delta` in
    `O(len(delta))` steps (independent of historical dataset size). -/
def dbspSumStep (acc : Int) (d : Delta) : Int × Nat :=
  (acc + listIntSum d, dbspDeltaSteps d)

/-- Run the incremental DBSP sum operator over a sequence of delta chunks. -/
def dbspRunIncremental (acc : Int) : List Delta → Int
  | []      => acc
  | d :: ds => dbspRunIncremental (dbspSumStep acc d).1 ds

/-- Full batch recomputation: materialize the entire history (`deltas.flatten`) and sum from scratch. -/
def batchRecomputeSum (deltas : List Delta) : Int :=
  listIntSum deltas.flatten

private theorem dbspRunIncremental_shift (acc : Int) (deltas : List Delta) :
    dbspRunIncremental acc deltas = acc + batchRecomputeSum deltas := by
  induction deltas generalizing acc with
  | nil =>
    simp [dbspRunIncremental, batchRecomputeSum, listIntSum]
  | cons d ds ih =>
    simp only [dbspRunIncremental, dbspSumStep, batchRecomputeSum, List.flatten_cons]
    rw [ih (acc + listIntSum d), listIntSum_append]
    unfold batchRecomputeSum
    omega

/-- DBSP incremental sum equivalence & change-proportional cost theorem:
    an incremental `delta`-updating stream computes the exact same running sum as full batch
    recomputation over all historical records while running in `O(len(delta))` steps per chunk! -/
theorem dbsp_incremental_sum_equiv (deltas : List Delta) :
    dbspRunIncremental 0 deltas = batchRecomputeSum deltas ∧
    DBSPCostBound (fun d => (dbspSumStep 0 d).2) 1 1 := by
  constructor
  · rw [dbspRunIncremental_shift]; omega
  · intro d
    simp only [dbspSumStep, dbspDeltaSteps_eq]
    omega

/-- Step-indexed productive DBSP stream over delta chunks with exact `O(len(delta))` tick count:
    processes a bounded delta chunk `(d.length ≤ maxDelta)` in `1` emission tick when batched
    or `d.length + 1` micro-ticks with `chunkBound := maxDelta + 1`. -/
def dbspMicroTick : (Int × Option Delta) → Delta → StreamTick (Int × Option Delta) Int
  | (acc, none), d =>
    match d with
    | []      => .emit (acc, none) acc
    | x :: xs => .stutter (acc + x, some xs)
  | (acc, some []), _ =>
    .emit (acc, none) acc
  | (acc, some (x :: xs)), _ =>
    .stutter (acc + x, some xs)

/-- Bounded-delta `StreamSpec` for the DBSP incremental running sum with explicit ready-state
    invariant `stateInv := fun st => st.2 = none` and exact per-chunk change-proportional
    step bound `chunkBound := fun inp => inp.val.length + 1`. -/
def dbspSumStream (maxDelta : Nat) : StreamSpec (Int × Option Delta) { d : Delta // d.length ≤ maxDelta } Int :=
  { initState  := (0, none)
    stateInv   := fun st => st.2 = none
    tick       := fun st inp => dbspMicroTick st inp.val
    chunkBound := fun inp => inp.val.length + 1 }

private theorem dbspMicroTick_pending_run (maxDelta : Nat) (acc : Int) (rem : Delta)
    (inp : { d : Delta // d.length ≤ maxDelta }) (fuel : Nat) (hfuel : rem.length + 1 ≤ fuel) :
    runChunkFuel (dbspSumStream maxDelta) (acc, some rem) inp fuel =
      some ((acc + listIntSum rem, none), acc + listIntSum rem, rem.length + 1) := by
  induction rem generalizing acc fuel with
  | nil =>
    cases fuel with
    | zero => simp at hfuel
    | succ k =>
      unfold runChunkFuel
      have ht : (dbspSumStream maxDelta).tick (acc, some []) inp = .emit (acc, none) acc := rfl
      rw [ht]
      simp [listIntSum]
  | cons x xs ih =>
    cases fuel with
    | zero => simp at hfuel
    | succ k =>
      simp only [List.length_cons] at hfuel
      unfold runChunkFuel
      have ht : (dbspSumStream maxDelta).tick (acc, some (x :: xs)) inp = .stutter (acc + x, some xs) := rfl
      rw [ht]
      dsimp only
      rw [ih (acc + x) k (by omega)]
      simp only [listIntSum, List.length_cons, Int.add_assoc]

/-- Exact per-chunk micro-tick equivalence for `dbspSumStream`:
    from any ready state `(acc, none)`, processing chunk `inp` with exact per-chunk fuel
    `inp.val.length + 1` (or any larger fuel) emits `acc + listIntSum inp.val` in strictly
    `inp.val.length + 1` ticks and returns to ready state `(acc + listIntSum inp.val, none)`. -/
theorem dbspSumStream_chunk_fuel_exact (maxDelta : Nat) (acc : Int)
    (inp : { d : Delta // d.length ≤ maxDelta }) (fuel : Nat)
    (hfuel : inp.val.length + 1 ≤ fuel) :
    runChunkFuel (dbspSumStream maxDelta) (acc, none) inp fuel =
      some ((acc + listIntSum inp.val, none), acc + listIntSum inp.val, inp.val.length + 1) := by
  rcases inp with ⟨d, hd⟩
  cases d with
  | nil =>
    cases fuel with
    | zero => simp at hfuel
    | succ k =>
      unfold runChunkFuel
      have ht : (dbspSumStream maxDelta).tick (acc, none) ⟨[], hd⟩ = .emit (acc, none) acc := rfl
      rw [ht]
      simp [listIntSum]
  | cons x xs =>
    cases fuel with
    | zero => simp at hfuel
    | succ k =>
      simp only [List.length_cons] at hd hfuel
      unfold runChunkFuel
      have ht : (dbspSumStream maxDelta).tick (acc, none) ⟨x :: xs, hd⟩ = .stutter (acc + x, some xs) := rfl
      rw [ht]
      dsimp only
      rw [dbspMicroTick_pending_run maxDelta (acc + x) xs ⟨x :: xs, hd⟩ k (by omega)]
      simp only [listIntSum, List.length_cons, Int.add_assoc]

/-- Exact micro-tick equivalence and `len(delta) + 1` cost bound for `dbspSumStream` at `maxDelta + 1`. -/
theorem dbspSumStream_chunk_exact (maxDelta : Nat) (acc : Int)
    (inp : { d : Delta // d.length ≤ maxDelta }) :
    runChunkFuel (dbspSumStream maxDelta) (acc, none) inp (maxDelta + 1) =
      some ((acc + listIntSum inp.val, none), acc + listIntSum inp.val, inp.val.length + 1) :=
  dbspSumStream_chunk_fuel_exact maxDelta acc inp (maxDelta + 1) (by have := inp.property; omega)

/-- Direct `ProductiveStream` proof for `dbspSumStream maxDelta` against `stateInv := fun st => st.2 = none`
    and per-chunk change-proportional bound `chunkBound := fun inp => inp.val.length + 1`! -/
theorem dbspSumStream_productive (maxDelta : Nat) :
    ProductiveStream (dbspSumStream maxDelta) := by
  refine ⟨rfl, fun inp => by simp [dbspSumStream], ?_⟩
  intro st inp hinv
  rcases st with ⟨acc, rem⟩
  change rem = none at hinv
  subst hinv
  refine ⟨(acc + listIntSum inp.val, none), acc + listIntSum inp.val, inp.val.length + 1,
          Nat.le_refl _,
          dbspSumStream_chunk_fuel_exact maxDelta acc inp (inp.val.length + 1) (Nat.le_refl _),
          rfl⟩

/-! ### Generalized Parametric DBSP over Arbitrary Abelian Groups (`DbspGroup α`) & Keyed Deltas -/

/-- Abelian group structure underlying general DBSP Z-sets, keyed multi-aggregates,
    and incremental view maintenance (`D` differentiation and `I` integration). -/
structure DbspGroup (α : Type) where
  zero      : α
  add       : α → α → α
  neg       : α → α
  add_assoc : ∀ a b c : α, add (add a b) c = add a (add b c)
  add_comm  : ∀ a b : α, add a b = add b a
  zero_add  : ∀ a : α, add zero a = a
  add_neg   : ∀ a : α, add a (neg a) = zero

namespace DbspGroup

def sub {α : Type} (G : DbspGroup α) (a b : α) : α :=
  G.add a (G.neg b)

theorem add_zero {α : Type} (G : DbspGroup α) (a : α) : G.add a G.zero = a := by
  rw [G.add_comm, G.zero_add]

theorem neg_add {α : Type} (G : DbspGroup α) (a : α) : G.add (G.neg a) a = G.zero := by
  rw [G.add_comm, G.add_neg]

theorem add_sub_cancel {α : Type} (G : DbspGroup α) (a b : α) :
    G.add (G.sub a b) b = a := by
  unfold sub
  rw [G.add_assoc, G.neg_add, G.add_zero]

theorem sub_add_cancel {α : Type} (G : DbspGroup α) (a b : α) :
    G.sub (G.add a b) a = b := by
  unfold sub
  rw [G.add_comm a b, G.add_assoc, G.add_neg, G.add_zero]

end DbspGroup

/-- Keyed DBSP delta chunk: list of `(key, groupDelta)` updates. -/
abbrev KeyedDelta (α : Type) := List (U64 × α)

/-- Keyed DBSP materialized state (Z-set / keyed aggregate map `U64 → α`). -/
abbrev KeyedState (α : Type) := U64 → α

/-- Empty keyed DBSP state mapping every key to `G.zero`. -/
def KeyedState.empty {α : Type} (G : DbspGroup α) : KeyedState α :=
  fun _ => G.zero

/-- Pointwise group addition of two keyed DBSP states. -/
def KeyedState.add {α : Type} (G : DbspGroup α) (s1 s2 : KeyedState α) : KeyedState α :=
  fun k => G.add (s1 k) (s2 k)

/-- Pointwise group subtraction of two keyed DBSP states. -/
def KeyedState.sub {α : Type} (G : DbspGroup α) (s1 s2 : KeyedState α) : KeyedState α :=
  fun k => G.sub (s1 k) (s2 k)

/-- Exact keyed batch aggregation over a single delta list at key `k`. -/
def keyedDeltaSumAt {α : Type} (G : DbspGroup α) (d : KeyedDelta α) (k : U64) : α :=
  d.foldr (fun kv acc => if kv.1 == k then G.add kv.2 acc else acc) G.zero

theorem keyedDeltaSumAt_append {α : Type} (G : DbspGroup α) (d1 d2 : KeyedDelta α) (k : U64) :
    keyedDeltaSumAt G (d1 ++ d2) k = G.add (keyedDeltaSumAt G d1 k) (keyedDeltaSumAt G d2 k) := by
  induction d1 with
  | nil =>
    simp only [List.nil_append, keyedDeltaSumAt, List.foldr_nil, G.zero_add]
  | cons kv rest ih =>
    simp only [List.cons_append, keyedDeltaSumAt, List.foldr_cons] at ih ⊢
    by_cases h : kv.1 == k
    · simp only [h, ↓reduceIte]
      rw [ih, G.add_assoc]
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      exact ih

/-- Single-key update helper for incremental DBSP state mutation. -/
def keyedStateUpdate {α : Type} (G : DbspGroup α) (st : KeyedState α) (kv : U64 × α) : KeyedState α :=
  fun k => if kv.1 == k then G.add (st k) kv.2 else st k

/-- Apply a keyed delta chunk incrementally in one `O(len(delta))` foldl pass. -/
def dbspKeyedApplyDelta {α : Type} (G : DbspGroup α) (st : KeyedState α) (d : KeyedDelta α) :
    KeyedState α :=
  d.foldl (keyedStateUpdate G) st

/-- Exact operation count of processing one keyed delta chunk: `len(delta) + 1`. -/
def dbspKeyedDeltaSteps {α : Type} : KeyedDelta α → Nat
  | []      => 1
  | _ :: xs => 1 + dbspKeyedDeltaSteps xs

theorem dbspKeyedDeltaSteps_eq {α : Type} (d : KeyedDelta α) :
    dbspKeyedDeltaSteps d = d.length + 1 := by
  induction d with
  | nil => rfl
  | cons _ rest ih => simp [dbspKeyedDeltaSteps, ih]; omega

/-- Incremental keyed DBSP step returning `(updatedState, stepsUsed)`. -/
def dbspKeyedStep {α : Type} (G : DbspGroup α) (st : KeyedState α) (d : KeyedDelta α) :
    KeyedState α × Nat :=
  (dbspKeyedApplyDelta G st d, dbspKeyedDeltaSteps d)

/-- Run incremental keyed DBSP over a sequence of keyed delta chunks. -/
def dbspKeyedRunIncremental {α : Type} (G : DbspGroup α) (st : KeyedState α) :
    List (KeyedDelta α) → KeyedState α
  | []      => st
  | d :: ds => dbspKeyedRunIncremental G (dbspKeyedStep G st d).1 ds

/-- Full batch recomputation over all historical keyed deltas flattened from scratch. -/
def dbspKeyedBatchRecompute {α : Type} (G : DbspGroup α) (deltas : List (KeyedDelta α)) :
    KeyedState α :=
  fun k => keyedDeltaSumAt G deltas.flatten k

private theorem dbspKeyedApplyDelta_at {α : Type} (G : DbspGroup α) (d : KeyedDelta α)
    (st : KeyedState α) (k : U64) :
    dbspKeyedApplyDelta G st d k = G.add (st k) (keyedDeltaSumAt G d k) := by
  induction d generalizing st with
  | nil =>
    simp only [dbspKeyedApplyDelta, List.foldl_nil, keyedDeltaSumAt, List.foldr_nil, G.add_zero]
  | cons kv rest ih =>
    change dbspKeyedApplyDelta G (keyedStateUpdate G st kv) rest k =
      G.add (st k) (if kv.1 == k then G.add kv.2 (keyedDeltaSumAt G rest k) else keyedDeltaSumAt G rest k)
    rw [ih (keyedStateUpdate G st kv)]
    unfold keyedStateUpdate
    by_cases h : kv.1 == k
    · simp only [h, ↓reduceIte]
      rw [G.add_assoc]
    · simp only [h, Bool.false_eq_true, ↓reduceIte]

private theorem dbspKeyedRunIncremental_shift {α : Type} (G : DbspGroup α)
    (deltas : List (KeyedDelta α)) (st : KeyedState α) (k : U64) :
    dbspKeyedRunIncremental G st deltas k =
      G.add (st k) (dbspKeyedBatchRecompute G deltas k) := by
  induction deltas generalizing st with
  | nil =>
    simp only [dbspKeyedRunIncremental, dbspKeyedBatchRecompute, List.flatten_nil,
               keyedDeltaSumAt, List.foldr_nil, G.add_zero]
  | cons d ds ih =>
    unfold dbspKeyedRunIncremental dbspKeyedStep
    dsimp only
    rw [ih (dbspKeyedApplyDelta G st d), dbspKeyedApplyDelta_at]
    unfold dbspKeyedBatchRecompute
    simp only [List.flatten_cons, keyedDeltaSumAt_append]
    rw [G.add_assoc]

/-- **General Parametric DBSP Incremental Equivalence & Change-Proportional Cost Theorem
    (`dbsp_group_incremental_eq`):**
    For ANY Abelian group `G : DbspGroup α` and ANY stream of keyed delta chunks `deltas`,
    incremental keyed DBSP computes the EXACT same materialized state at every key `k : U64`
    as full batch recomputation over `deltas.flatten`, while running in strictly
    `len(delta) + 1` steps per chunk! -/
theorem dbsp_group_incremental_eq {α : Type} (G : DbspGroup α) (deltas : List (KeyedDelta α)) :
    (∀ k : U64,
      dbspKeyedRunIncremental G (KeyedState.empty G) deltas k =
        dbspKeyedBatchRecompute G deltas k) ∧
    (∀ d : KeyedDelta α, (dbspKeyedStep G (KeyedState.empty G) d).2 ≤ d.length + 1) := by
  constructor
  · intro k
    rw [dbspKeyedRunIncremental_shift, KeyedState.empty, G.zero_add]
  · intro d
    simp [dbspKeyedStep, dbspKeyedDeltaSteps_eq]

/-- DBSP stream differentiation operator `D(s)[0] = s[0]`, `D(s)[t+1] = s[t+1] - s[t]`. -/
def dbspDiff {α : Type} (G : DbspGroup α) (s : Nat → KeyedState α) : Nat → KeyedState α
  | 0     => s 0
  | t + 1 => KeyedState.sub G (s (t + 1)) (s t)

/-- DBSP stream integration operator `I(d)[0] = d[0]`, `I(d)[t+1] = I(d)[t] + d[t+1]`. -/
def dbspIntegrate {α : Type} (G : DbspGroup α) (d : Nat → KeyedState α) : Nat → KeyedState α
  | 0     => d 0
  | t + 1 => KeyedState.add G (dbspIntegrate G d t) (d (t + 1))

/-- Fundamental DBSP inversion law #1 (`I ∘ D = id`): integrating differentiated streams
    recovers the exact keyed state at every time `t` and key `k`! -/
theorem dbsp_group_integrate_diff {α : Type} (G : DbspGroup α) (s : Nat → KeyedState α) :
    ∀ (t : Nat) (k : U64), dbspIntegrate G (dbspDiff G s) t k = s t k := by
  intro t k
  induction t with
  | zero => rfl
  | succ m ih =>
    change G.add (dbspIntegrate G (dbspDiff G s) m k) (G.sub (s (m + 1) k) (s m k)) = s (m + 1) k
    rw [ih, G.add_comm, G.add_sub_cancel]

/-- Fundamental DBSP inversion law #2 (`D ∘ I = id`): differentiating integrated deltas
    recovers the exact keyed delta at every time `t` and key `k`! -/
theorem dbsp_group_diff_integrate {α : Type} (G : DbspGroup α) (d : Nat → KeyedState α) :
    ∀ (t : Nat) (k : U64), dbspDiff G (dbspIntegrate G d) t k = d t k := by
  intro t k
  cases t with
  | zero => rfl
  | succ m =>
    exact G.sub_add_cancel (dbspIntegrate G d m k) (d (m + 1) k)

/-- Standard integer Z-set / running-sum group `DbspGroup Int`. -/
def dbspGroupInt : DbspGroup Int where
  zero      := 0
  add       := (· + ·)
  neg       := (- ·)
  add_assoc := Int.add_assoc
  add_comm  := Int.add_comm
  zero_add  := Int.zero_add
  add_neg   := by intro a; omega

/-- Product Abelian group `DbspGroup (α × β)` supporting multi-column keyed aggregates
    (e.g., simultaneous `(count, sum)` Z-sets in a single incremental pass!). -/
def dbspGroupProd {α β : Type} (G1 : DbspGroup α) (G2 : DbspGroup β) : DbspGroup (α × β) where
  zero      := (G1.zero, G2.zero)
  add       := fun x y => (G1.add x.1 y.1, G2.add x.2 y.2)
  neg       := fun x => (G1.neg x.1, G2.neg x.2)
  add_assoc := fun a b c => Prod.ext (G1.add_assoc a.1 b.1 c.1) (G2.add_assoc a.2 b.2 c.2)
  add_comm  := fun a b => Prod.ext (G1.add_comm a.1 b.1) (G2.add_comm a.2 b.2)
  zero_add  := fun a => Prod.ext (G1.zero_add a.1) (G2.zero_add a.2)
  add_neg   := fun a => Prod.ext (G1.add_neg a.1) (G2.add_neg a.2)

/-- Micro-tick transition for a productive keyed DBSP stream over any `DbspGroup α`. -/
def dbspKeyedMicroTick {α : Type} (G : DbspGroup α) :
    (KeyedState α × Option (KeyedDelta α)) → KeyedDelta α →
      StreamTick (KeyedState α × Option (KeyedDelta α)) (KeyedState α)
  | (st, none), d =>
    match d with
    | []       => .emit (st, none) st
    | kv :: xs => .stutter (keyedStateUpdate G st kv, some xs)
  | (st, some []), _ =>
    .emit (st, none) st
  | (st, some (kv :: xs)), _ =>
    .stutter (keyedStateUpdate G st kv, some xs)

/-- Productive `StreamSpec` for general parametric keyed DBSP over any `DbspGroup α`
    with exact `len(delta) + 1` per-chunk step bound! -/
def dbspKeyedStream {α : Type} (G : DbspGroup α) (maxDelta : Nat) :
    StreamSpec (KeyedState α × Option (KeyedDelta α))
      { d : KeyedDelta α // d.length ≤ maxDelta } (KeyedState α) :=
  { initState  := (KeyedState.empty G, none)
    stateInv   := fun st => st.2 = none
    tick       := fun st inp => dbspKeyedMicroTick G st inp.val
    chunkBound := fun inp => inp.val.length + 1 }

private theorem dbspKeyedMicroTick_pending_run {α : Type} (G : DbspGroup α) (maxDelta : Nat)
    (st : KeyedState α) (rem : KeyedDelta α)
    (inp : { d : KeyedDelta α // d.length ≤ maxDelta }) (fuel : Nat)
    (hfuel : rem.length + 1 ≤ fuel) :
    runChunkFuel (dbspKeyedStream G maxDelta) (st, some rem) inp fuel =
      some ((dbspKeyedApplyDelta G st rem, none), dbspKeyedApplyDelta G st rem, rem.length + 1) := by
  induction rem generalizing st fuel with
  | nil =>
    cases fuel with
    | zero => simp at hfuel
    | succ k =>
      unfold runChunkFuel
      have ht : (dbspKeyedStream G maxDelta).tick (st, some []) inp = .emit (st, none) st := rfl
      rw [ht]
      rfl
  | cons kv xs ih =>
    cases fuel with
    | zero => simp at hfuel
    | succ k =>
      simp only [List.length_cons] at hfuel
      unfold runChunkFuel
      have ht : (dbspKeyedStream G maxDelta).tick (st, some (kv :: xs)) inp =
          .stutter (keyedStateUpdate G st kv, some xs) := rfl
      rw [ht]
      dsimp only
      rw [ih (keyedStateUpdate G st kv) k (by omega)]
      rfl

theorem dbspKeyedStream_chunk_fuel_exact {α : Type} (G : DbspGroup α) (maxDelta : Nat)
    (st : KeyedState α) (inp : { d : KeyedDelta α // d.length ≤ maxDelta })
    (fuel : Nat) (hfuel : inp.val.length + 1 ≤ fuel) :
    runChunkFuel (dbspKeyedStream G maxDelta) (st, none) inp fuel =
      some ((dbspKeyedApplyDelta G st inp.val, none),
            dbspKeyedApplyDelta G st inp.val, inp.val.length + 1) := by
  rcases inp with ⟨d, hd⟩
  cases d with
  | nil =>
    cases fuel with
    | zero => simp at hfuel
    | succ k =>
      unfold runChunkFuel
      have ht : (dbspKeyedStream G maxDelta).tick (st, none) ⟨[], hd⟩ = .emit (st, none) st := rfl
      rw [ht]
      rfl
  | cons kv xs =>
    cases fuel with
    | zero => simp at hfuel
    | succ k =>
      simp only [List.length_cons] at hd hfuel
      unfold runChunkFuel
      have ht : (dbspKeyedStream G maxDelta).tick (st, none) ⟨kv :: xs, hd⟩ =
          .stutter (keyedStateUpdate G st kv, some xs) := rfl
      rw [ht]
      dsimp only
      rw [dbspKeyedMicroTick_pending_run G maxDelta (keyedStateUpdate G st kv) xs ⟨kv :: xs, hd⟩ k (by omega)]
      rfl

/-- Productivity theorem for generalized keyed DBSP streams over ANY `DbspGroup α`! -/
theorem dbspKeyedStream_productive {α : Type} (G : DbspGroup α) (maxDelta : Nat) :
    ProductiveStream (dbspKeyedStream G maxDelta) := by
  refine ⟨rfl, fun inp => by simp [dbspKeyedStream], ?_⟩
  intro st inp hinv
  rcases st with ⟨cur, rem⟩
  change rem = none at hinv
  subst hinv
  refine ⟨(dbspKeyedApplyDelta G cur inp.val, none), dbspKeyedApplyDelta G cur inp.val,
          inp.val.length + 1, Nat.le_refl _,
          dbspKeyedStream_chunk_fuel_exact G maxDelta cur inp (inp.val.length + 1) (Nat.le_refl _),
          rfl⟩

end Wrela.Core.DataAndStreams
