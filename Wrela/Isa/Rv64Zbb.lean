/-
  Wrela.Isa.Rv64Zbb: Audited RV64 Zbb (Basic Bit-Manipulation) ISA extension
  covering `CLZ`, `CTZ`, `CPOP`, `MINU`, and `MAXU` over raw 32-bit machine
  words, with proved encode/decode round-trip theorems, strict disjointness
  from base `Wrela.Isa.Rv64.decode`, single-cycle ALU `CostVec` accounting,
  and algebraic links to `Wrela.Semantics.popcountNat` and first-free-bit
  allocation (`seats`).
-/

import Wrela.Isa.Rv64
import Wrela.Semantics

namespace Wrela.Isa.Rv64Zbb

open Wrela.Isa.Rv64

/-! ## Zbb Instruction Set (5 Instructions) -/

/-- Roadmap RV64 Zbb bit-manipulation instructions. -/
inductive ZbbInstr where
  | clz  (rd rs1 : Reg)
  | ctz  (rd rs1 : Reg)
  | cpop (rd rs1 : Reg)
  | minu (rd rs1 rs2 : Reg)
  | maxu (rd rs1 rs2 : Reg)
  deriving DecidableEq, BEq, Repr

/-- Single-cycle ALU cost for every Zbb instruction (`alu = 1`, all other axes `0`). -/
def instrCostZbb : ZbbInstr → CostVec
  | .clz ..  => { alu := 1 }
  | .ctz ..  => { alu := 1 }
  | .cpop .. => { alu := 1 }
  | .minu .. => { alu := 1 }
  | .maxu .. => { alu := 1 }

@[simp]
theorem instrCostZbb_alu (i : ZbbInstr) : (instrCostZbb i).alu = 1 := by
  cases i <;> rfl

@[simp]
theorem instrCostZbb_mem (i : ZbbInstr) : (instrCostZbb i).mem = 0 := by
  cases i <;> rfl

@[simp]
theorem instrCostZbb_branch (i : ZbbInstr) : (instrCostZbb i).branch = 0 := by
  cases i <;> rfl

@[simp]
theorem instrCostZbb_mulDiv (i : ZbbInstr) : (instrCostZbb i).mulDiv = 0 := by
  cases i <;> rfl

@[simp]
theorem instrCostZbb_total (i : ZbbInstr) : (instrCostZbb i).total = 1 := by
  cases i <;> rfl

/-! ## Bit-Exact RISC-V Zbb 1.0 Encoding & Decoding -/

/-- Encode a Zbb instruction into its standard 32-bit RISC-V machine word. -/
def encodeZbb : ZbbInstr → InstWord
  | .clz  rd rs1     => encI 0x600#12 rs1 0x1#3 rd 0x13#7
  | .ctz  rd rs1     => encI 0x601#12 rs1 0x1#3 rd 0x13#7
  | .cpop rd rs1     => encI 0x602#12 rs1 0x1#3 rd 0x13#7
  | .minu rd rs1 rs2 => encR 0x05#7 rs2 rs1 0x5#3 rd 0x33#7
  | .maxu rd rs1 rs2 => encR 0x05#7 rs2 rs1 0x7#3 rd 0x33#7

private def decodeZbbOp13 (f3 : Nat) (rd rs1 : Reg) (f12 : Nat) : Option ZbbInstr :=
  if f3 == 0x1 then
    if f12 == 0x600 then some (.clz rd rs1)
    else if f12 == 0x601 then some (.ctz rd rs1)
    else if f12 == 0x602 then some (.cpop rd rs1)
    else none
  else none

private def decodeZbbOp33 (f7 f3 : Nat) (rd rs1 rs2 : Reg) : Option ZbbInstr :=
  if f7 == 0x05 then
    if f3 == 0x5 then some (.minu rd rs1 rs2)
    else if f3 == 0x7 then some (.maxu rd rs1 rs2)
    else none
  else none

/-- Decode a raw 32-bit machine word into a `ZbbInstr`, or `none` if not one of the
    5 supported Zbb encodings. -/
def decodeZbb (w : InstWord) : Option ZbbInstr :=
  let op := (w.extractLsb' 0 7).toNat
  if op == 0x13 then
    decodeZbbOp13 (w.extractLsb' 12 3).toNat
      (Reg.ofBitVec5 (w.extractLsb' 7 5))
      (Reg.ofBitVec5 (w.extractLsb' 15 5))
      (w.extractLsb' 20 12).toNat
  else if op == 0x33 then
    decodeZbbOp33 (w.extractLsb' 25 7).toNat (w.extractLsb' 12 3).toNat
      (Reg.ofBitVec5 (w.extractLsb' 7 5))
      (Reg.ofBitVec5 (w.extractLsb' 15 5))
      (Reg.ofBitVec5 (w.extractLsb' 20 5))
  else none

/-! ## Encode/Decode Round-Trip & Disjointness Proofs -/

private theorem bitvec_extract_pack {w : Nat} (x lo mid hi s m : Nat)
    (hx : x < 2 ^ w)
    (heq : x = lo + (mid + hi * 2 ^ m) * 2 ^ s)
    (hlo : lo < 2 ^ s) (hmid : mid < 2 ^ m) :
    ((BitVec.ofNat w x).extractLsb' s m).toNat = mid := by
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt hx, heq,
      Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide : 0 < 2)),
      Nat.div_eq_of_lt hlo, Nat.zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hmid]

private theorem nat_split_step (n a b : Nat) :
    n / a % b + (n / (a * b)) * b = n / a := by
  rw [← Nat.div_div_eq_div_mul, Nat.mul_comm, Nat.add_comm]
  exact Nat.div_add_mod (n / a) b

private theorem nat_div_mod_lt (n a b : Nat) (h : n < a * b) :
    n / a % b = n / a := by
  apply Nat.mod_eq_of_lt
  exact Nat.div_lt_of_lt_mul h

private theorem extract_encR (funct7 : BitVec 7) (rs2 rs1 : Reg) (funct3 : BitVec 3)
    (rd : Reg) (opcode : BitVec 7) :
    let w := encR funct7 rs2 rs1 funct3 rd opcode
    w.extractLsb' 0 7 = opcode ∧
    w.extractLsb' 7 5 = Reg.toBitVec5 rd ∧
    w.extractLsb' 12 3 = funct3 ∧
    w.extractLsb' 15 5 = Reg.toBitVec5 rs1 ∧
    w.extractLsb' 20 5 = Reg.toBitVec5 rs2 ∧
    w.extractLsb' 25 7 = funct7 := by
  have h1 := opcode.isLt
  have h2 := (Reg.toBitVec5 rd).isLt
  have h3 := funct3.isLt
  have h4 := (Reg.toBitVec5 rs1).isLt
  have h5 := (Reg.toBitVec5 rs2).isLt
  have h6 := funct7.isLt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _ 0 opcode.toNat
      ((Reg.toBitVec5 rd).toNat + funct3.toNat * 32 + (Reg.toBitVec5 rs1).toNat * 256 +
       (Reg.toBitVec5 rs2).toNat * 8192 + funct7.toNat * 262144)
      0 7 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _ opcode.toNat (Reg.toBitVec5 rd).toNat
      (funct3.toNat + (Reg.toBitVec5 rs1).toNat * 8 +
       (Reg.toBitVec5 rs2).toNat * 256 + funct7.toNat * 8192)
      7 5 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _ (opcode.toNat + (Reg.toBitVec5 rd).toNat * 128) funct3.toNat
      ((Reg.toBitVec5 rs1).toNat + (Reg.toBitVec5 rs2).toNat * 32 + funct7.toNat * 1024)
      12 3 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _
      (opcode.toNat + (Reg.toBitVec5 rd).toNat * 128 + funct3.toNat * 4096)
      (Reg.toBitVec5 rs1).toNat
      ((Reg.toBitVec5 rs2).toNat + funct7.toNat * 32)
      15 5 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _
      (opcode.toNat + (Reg.toBitVec5 rd).toNat * 128 + funct3.toNat * 4096 +
       (Reg.toBitVec5 rs1).toNat * 32768)
      (Reg.toBitVec5 rs2).toNat funct7.toNat
      20 5 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _
      (opcode.toNat + (Reg.toBitVec5 rd).toNat * 128 + funct3.toNat * 4096 +
       (Reg.toBitVec5 rs1).toNat * 32768 + (Reg.toBitVec5 rs2).toNat * 1048576)
      funct7.toNat 0
      25 7 (by omega) (by omega) (by omega) (by omega)

private theorem extract_encI (imm : BitVec 12) (rs1 : Reg) (funct3 : BitVec 3)
    (rd : Reg) (opcode : BitVec 7) :
    let w := encI imm rs1 funct3 rd opcode
    w.extractLsb' 0 7 = opcode ∧
    w.extractLsb' 7 5 = Reg.toBitVec5 rd ∧
    w.extractLsb' 12 3 = funct3 ∧
    w.extractLsb' 15 5 = Reg.toBitVec5 rs1 ∧
    w.extractLsb' 20 12 = imm := by
  have h1 := opcode.isLt
  have h2 := (Reg.toBitVec5 rd).isLt
  have h3 := funct3.isLt
  have h4 := (Reg.toBitVec5 rs1).isLt
  have h5 := imm.isLt
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _ 0 opcode.toNat
      ((Reg.toBitVec5 rd).toNat + funct3.toNat * 32 +
       (Reg.toBitVec5 rs1).toNat * 256 + imm.toNat * 8192)
      0 7 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _ opcode.toNat (Reg.toBitVec5 rd).toNat
      (funct3.toNat + (Reg.toBitVec5 rs1).toNat * 8 + imm.toNat * 256)
      7 5 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _ (opcode.toNat + (Reg.toBitVec5 rd).toNat * 128) funct3.toNat
      ((Reg.toBitVec5 rs1).toNat + imm.toNat * 32)
      12 3 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _
      (opcode.toNat + (Reg.toBitVec5 rd).toNat * 128 + funct3.toNat * 4096)
      (Reg.toBitVec5 rs1).toNat imm.toNat
      15 5 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _
      (opcode.toNat + (Reg.toBitVec5 rd).toNat * 128 + funct3.toNat * 4096 +
       (Reg.toBitVec5 rs1).toNat * 32768)
      imm.toNat 0
      20 12 (by omega) (by omega) (by omega) (by omega)

private theorem of_ite_nat {a b : Nat} {t e : Option ZbbInstr} {w : InstWord} {i : ZbbInstr}
    (ht : a = b → t = some i → encodeZbb i = w) (he : e = some i → encodeZbb i = w)
    (h : (if (a == b) = true then t else e) = some i) : encodeZbb i = w := by
  cases hc : (a == b) with
  | true =>
    simp only [hc, ↓reduceIte] at h
    exact ht (beq_iff_eq.mp hc) h
  | false =>
    simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
    exact he h

private theorem reconstruct_encI (w : InstWord) (imm : BitVec 12) (f3 : BitVec 3) (op : BitVec 7)
    (hop : (w.extractLsb' 0 7).toNat = op.toNat)
    (hf3 : (w.extractLsb' 12 3).toNat = f3.toNat)
    (himm : (w.extractLsb' 20 12).toNat = imm.toNat) :
    encI imm (Reg.ofBitVec5 (w.extractLsb' 15 5))
      f3 (Reg.ofBitVec5 (w.extractLsb' 7 5)) op = w := by
  apply BitVec.eq_of_toNat_eq
  unfold encI
  rw [BitVec.toNat_ofNat, Reg.toBitVec5_ofBitVec5, Reg.toBitVec5_ofBitVec5,
      ← hop, ← hf3, ← himm]
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have hw := w.isLt
  have s4 := nat_div_mod_lt w.toNat 1048576 4096 (by omega)
  have s3 := nat_split_step w.toNat 32768 32
  have s2 := nat_split_step w.toNat 4096 8
  have s1 := nat_split_step w.toNat 128 32
  have s0 : w.toNat / 1 % 128 + w.toNat / 128 * 128 = w.toNat := by
    rw [Nat.div_one, Nat.mul_comm, Nat.add_comm]
    exact Nat.div_add_mod w.toNat 128
  have hsum :
      w.toNat / 1 % 128 + w.toNat / 128 % 32 * 128 + w.toNat / 4096 % 8 * 4096 +
      w.toNat / 32768 % 32 * 32768 + w.toNat / 1048576 % 4096 * 1048576 = w.toNat := by
    rw [s4]
    calc
      w.toNat / 1 % 128 + w.toNat / 128 % 32 * 128 + w.toNat / 4096 % 8 * 4096 +
          w.toNat / 32768 % 32 * 32768 + w.toNat / 1048576 * 1048576
        = w.toNat / 1 % 128 + w.toNat / 128 % 32 * 128 + w.toNat / 4096 % 8 * 4096 +
          (w.toNat / 32768 % 32 + w.toNat / (32768 * 32) * 32) * 32768 := by omega
      _ = w.toNat / 1 % 128 + w.toNat / 128 % 32 * 128 +
          (w.toNat / 4096 % 8 + w.toNat / (4096 * 8) * 8) * 4096 := by rw [s3]; omega
      _ = w.toNat / 1 % 128 + (w.toNat / 128 % 32 + w.toNat / (128 * 32) * 32) * 128 := by
          rw [s2]; omega
      _ = w.toNat := by rw [s1]; exact s0
  rw [hsum, Nat.mod_eq_of_lt hw]

private theorem reconstruct_encR (w : InstWord) (f7 : BitVec 7) (f3 : BitVec 3) (op : BitVec 7)
    (hop : (w.extractLsb' 0 7).toNat = op.toNat)
    (hf3 : (w.extractLsb' 12 3).toNat = f3.toNat)
    (hf7 : (w.extractLsb' 25 7).toNat = f7.toNat) :
    encR f7 (Reg.ofBitVec5 (w.extractLsb' 20 5)) (Reg.ofBitVec5 (w.extractLsb' 15 5))
      f3 (Reg.ofBitVec5 (w.extractLsb' 7 5)) op = w := by
  apply BitVec.eq_of_toNat_eq
  unfold encR
  rw [BitVec.toNat_ofNat, Reg.toBitVec5_ofBitVec5, Reg.toBitVec5_ofBitVec5,
      Reg.toBitVec5_ofBitVec5, ← hop, ← hf3, ← hf7]
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have hw := w.isLt
  have s5 := nat_div_mod_lt w.toNat 33554432 128 (by omega)
  have s4 := nat_split_step w.toNat 1048576 32
  have s3 := nat_split_step w.toNat 32768 32
  have s2 := nat_split_step w.toNat 4096 8
  have s1 := nat_split_step w.toNat 128 32
  have s0 : w.toNat / 1 % 128 + w.toNat / 128 * 128 = w.toNat := by
    rw [Nat.div_one, Nat.mul_comm, Nat.add_comm]
    exact Nat.div_add_mod w.toNat 128
  have hsum :
      w.toNat / 1 % 128 + w.toNat / 128 % 32 * 128 + w.toNat / 4096 % 8 * 4096 +
      w.toNat / 32768 % 32 * 32768 + w.toNat / 1048576 % 32 * 1048576 +
      w.toNat / 33554432 % 128 * 33554432 = w.toNat := by
    rw [s5]
    calc
      w.toNat / 1 % 128 + w.toNat / 128 % 32 * 128 + w.toNat / 4096 % 8 * 4096 +
          w.toNat / 32768 % 32 * 32768 + w.toNat / 1048576 % 32 * 1048576 +
          w.toNat / 33554432 * 33554432
        = w.toNat / 1 % 128 + w.toNat / 128 % 32 * 128 + w.toNat / 4096 % 8 * 4096 +
          w.toNat / 32768 % 32 * 32768 +
          (w.toNat / 1048576 % 32 + w.toNat / (1048576 * 32) * 32) * 1048576 := by omega
      _ = w.toNat / 1 % 128 + w.toNat / 128 % 32 * 128 + w.toNat / 4096 % 8 * 4096 +
          (w.toNat / 32768 % 32 + w.toNat / (32768 * 32) * 32) * 32768 := by rw [s4]; omega
      _ = w.toNat / 1 % 128 + w.toNat / 128 % 32 * 128 +
          (w.toNat / 4096 % 8 + w.toNat / (4096 * 8) * 8) * 4096 := by rw [s3]; omega
      _ = w.toNat / 1 % 128 + (w.toNat / 128 % 32 + w.toNat / (128 * 32) * 32) * 128 := by
          rw [s2]; omega
      _ = w.toNat := by rw [s1]; exact s0
  rw [hsum, Nat.mod_eq_of_lt hw]

/-- Round-trip theorem: decoding the encoding of any `ZbbInstr` recovers it verbatim. -/
theorem decodeZbb_encodeZbb (i : ZbbInstr) : decodeZbb (encodeZbb i) = some i := by
  cases i with
  | clz rd rs1 =>
    have h := extract_encI 0x600#12 rs1 0x1#3 rd 0x13#7
    unfold encodeZbb decodeZbb decodeZbbOp13
    rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2,
        Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5]
    rfl
  | ctz rd rs1 =>
    have h := extract_encI 0x601#12 rs1 0x1#3 rd 0x13#7
    unfold encodeZbb decodeZbb decodeZbbOp13
    rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2,
        Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5]
    rfl
  | cpop rd rs1 =>
    have h := extract_encI 0x602#12 rs1 0x1#3 rd 0x13#7
    unfold encodeZbb decodeZbb decodeZbbOp13
    rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2,
        Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5]
    rfl
  | minu rd rs1 rs2 =>
    have h := extract_encR 0x05#7 rs2 rs1 0x5#3 rd 0x33#7
    unfold encodeZbb decodeZbb decodeZbbOp33
    rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2,
        Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5]
    rfl
  | maxu rd rs1 rs2 =>
    have h := extract_encR 0x05#7 rs2 rs1 0x7#3 rd 0x33#7
    unfold encodeZbb decodeZbb decodeZbbOp33
    rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2,
        Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5]
    rfl

/-- Converse round-trip theorem: every 32-bit machine word accepted by `decodeZbb`
    re-encodes bit-for-bit identically, proving `decodeZbb` has zero reserved or
    ignored bit holes. -/
theorem encodeZbb_decodeZbb (w : InstWord) (i : ZbbInstr) (h : decodeZbb w = some i) :
    encodeZbb i = w := by
  revert h
  unfold decodeZbb; dsimp only
  apply of_ite_nat (fun hop => by
    unfold decodeZbbOp13
    apply of_ite_nat (fun hf3 => by
      apply of_ite_nat (fun hf12 h => by cases h; exact reconstruct_encI w 0x600#12 0x1#3 0x13#7 hop hf3 hf12)
      apply of_ite_nat (fun hf12 h => by cases h; exact reconstruct_encI w 0x601#12 0x1#3 0x13#7 hop hf3 hf12)
      apply of_ite_nat (fun hf12 h => by cases h; exact reconstruct_encI w 0x602#12 0x1#3 0x13#7 hop hf3 hf12)
      intro h; cases h)
    intro h; cases h)
  apply of_ite_nat (fun hop => by
    unfold decodeZbbOp33
    apply of_ite_nat (fun hf7 => by
      apply of_ite_nat (fun hf3 h => by cases h; exact reconstruct_encR w 0x05#7 0x5#3 0x33#7 hop hf3 hf7)
      apply of_ite_nat (fun hf3 h => by cases h; exact reconstruct_encR w 0x05#7 0x7#3 0x33#7 hop hf3 hf7)
      intro h; cases h)
    intro h; cases h)
  intro h; cases h

/-- Strict disjointness: any 32-bit machine word accepted by `decodeZbb` is rejected
    by base `Rv64.decode`. -/
theorem decode_none_of_decodeZbb_some {w : InstWord} {i : ZbbInstr}
    (h : decodeZbb w = some i) : Rv64.decode w = none := by
  have henc : encodeZbb i = w := encodeZbb_decodeZbb w i h
  rw [← henc]
  cases i with
  | clz rd rs1 =>
    have hx := extract_encI 0x600#12 rs1 0x1#3 rd 0x13#7
    unfold encodeZbb Rv64.decode; dsimp only
    rw [hx.1, hx.2.2.1, hx.2.2.2.2]; rfl
  | ctz rd rs1 =>
    have hx := extract_encI 0x601#12 rs1 0x1#3 rd 0x13#7
    unfold encodeZbb Rv64.decode; dsimp only
    rw [hx.1, hx.2.2.1, hx.2.2.2.2]; rfl
  | cpop rd rs1 =>
    have hx := extract_encI 0x602#12 rs1 0x1#3 rd 0x13#7
    unfold encodeZbb Rv64.decode; dsimp only
    rw [hx.1, hx.2.2.1, hx.2.2.2.2]; rfl
  | minu rd rs1 rs2 =>
    have hx := extract_encR 0x05#7 rs2 rs1 0x5#3 rd 0x33#7
    unfold encodeZbb Rv64.decode; dsimp only
    rw [hx.1, hx.2.2.1, hx.2.2.2.2.2]; rfl
  | maxu rd rs1 rs2 =>
    have hx := extract_encR 0x05#7 rs2 rs1 0x7#3 rd 0x33#7
    unfold encodeZbb Rv64.decode; dsimp only
    rw [hx.1, hx.2.2.1, hx.2.2.2.2.2]; rfl

/-- Corollary: no encoded `ZbbInstr` decodes as a base `Rv64.Instr`. -/
theorem decode_encodeZbb_none (i : ZbbInstr) : Rv64.decode (encodeZbb i) = none :=
  decode_none_of_decodeZbb_some (decodeZbb_encodeZbb i)

/-- Symmetric disjointness: any 32-bit machine word accepted by base `Rv64.decode` is
    rejected by `decodeZbb`. -/
theorem decodeZbb_none_of_decode_some {w : InstWord} {i : Instr}
    (h : Rv64.decode w = some i) : decodeZbb w = none := by
  cases hz : decodeZbb w with
  | none => rfl
  | some z =>
    have hnone := decode_none_of_decodeZbb_some hz
    rw [hnone] at h
    cases h

/-! ## Pure Bit-Exact Semantics -/

/-- Count leading zeros scanning downwards from bit `k - 1` to `0`. -/
def clzNatAux (w : Word) : Nat → Nat
  | 0     => 0
  | k + 1 => if w.getLsbD k then 0 else 1 + clzNatAux w k

/-- Natural-number count of leading zero bits in a 64-bit word (`0..64`). -/
def clzNat (w : Word) : Nat :=
  clzNatAux w 64

/-- Architectural 64-bit `CLZ` result. -/
def clz64 (w : Word) : Word :=
  BitVec.ofNat 64 (clzNat w)

/-- Count trailing zeros starting from bit index `start` for `rem` steps upward. -/
def ctzNatAux (w : Word) : Nat → Nat → Nat
  | _, 0     => 0
  | i, n + 1 => if w.getLsbD i then 0 else 1 + ctzNatAux w (i + 1) n

/-- Natural-number count of trailing zero bits in a 64-bit word (`0..64`). -/
def ctzNat (w : Word) : Nat :=
  ctzNatAux w 0 64

/-- Architectural 64-bit `CTZ` result. -/
def ctz64 (w : Word) : Word :=
  BitVec.ofNat 64 (ctzNat w)

/-- Population count over bit positions `0 .. n - 1` of a 64-bit word. -/
def cpopNatAux (w : Word) : Nat → Nat
  | 0     => 0
  | k + 1 => cpopNatAux w k + (if w.getLsbD k then 1 else 0)

/-- Natural-number population count over all 64 bits (`0..64`). -/
def cpopNat (w : Word) : Nat :=
  cpopNatAux w 64

/-- Architectural 64-bit `CPOP` result. -/
def cpop64 (w : Word) : Word :=
  BitVec.ofNat 64 (cpopNat w)

/-- Architectural 64-bit unsigned minimum (`MINU`). -/
def minu64 (a b : Word) : Word :=
  if BitVec.ult a b then a else b

/-- Architectural 64-bit unsigned maximum (`MAXU`). -/
def maxu64 (a b : Word) : Word :=
  if BitVec.ult a b then b else a

/-! ## Execution Semantics & Conservative Extension Step -/

/-- Execute a single decoded Zbb instruction (without modifying `cost`).
    Per RISC-V A §8.3, Zbb instructions are not part of the base RV64I
    constrained `LR`/`SC` subset and conservatively clear `lrReservation`. -/
def execZbb (s : MachineState) (i : ZbbInstr) : Option MachineState :=
  let pc4 := s.pc + 4#64
  match i with
  | .clz rd rs1 =>
    some (((s.setReg rd (clz64 (s.getReg rs1))).setPC pc4).clearLrReservation)
  | .ctz rd rs1 =>
    some (((s.setReg rd (ctz64 (s.getReg rs1))).setPC pc4).clearLrReservation)
  | .cpop rd rs1 =>
    some (((s.setReg rd (cpop64 (s.getReg rs1))).setPC pc4).clearLrReservation)
  | .minu rd rs1 rs2 =>
    some (((s.setReg rd (minu64 (s.getReg rs1) (s.getReg rs2))).setPC pc4).clearLrReservation)
  | .maxu rd rs1 rs2 =>
    some (((s.setReg rd (maxu64 (s.getReg rs1) (s.getReg rs2))).setPC pc4).clearLrReservation)

/-- Single architectural step over RV64IM + Zbb. Because `Rv64.decode` and `decodeZbb`
    are proved strictly disjoint, dispatch order cannot create ambiguity. -/
def stepWithZbb (s : MachineState) : Option MachineState :=
  match s.code s.pc with
  | none => none
  | some word =>
    match Rv64.decode word with
    | some instr =>
      match execInstr s instr with
      | none => none
      | some s' => some (s'.addCost (instrCost instr))
    | none =>
      match decodeZbb word with
      | none => none
      | some zinstr =>
        match execZbb s zinstr with
        | none => none
        | some s' => some (s'.addCost (instrCostZbb zinstr))

/-- Execute `n` architectural steps over RV64IM + Zbb. -/
def stepWithZbbN : Nat → MachineState → Option MachineState
  | 0, s => some s
  | n + 1, s =>
    match stepWithZbb s with
    | none => none
    | some s' => stepWithZbbN n s'

/-- Embed a `ZbbInstr` into the unified `Rv64.ExtInstr` type. -/
def ZbbInstr.toExt : ZbbInstr → ExtInstr
  | .clz  rd rs1     => .clz rd rs1
  | .ctz  rd rs1     => .ctz rd rs1
  | .cpop rd rs1     => .cpop rd rs1
  | .minu rd rs1 rs2 => .minu rd rs1 rs2
  | .maxu rd rs1 rs2 => .maxu rd rs1 rs2

theorem encodeExt_toExt (i : ZbbInstr) : encodeExt i.toExt = encodeZbb i := by
  cases i <;> rfl

theorem instrCostExt_toExt (i : ZbbInstr) : instrCostExt i.toExt = instrCostZbb i := by
  cases i <;> rfl

private theorem extClzNatAux_eq (w : Word) (n : Nat) : extClzNatAux w n = clzNatAux w n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [extClzNatAux, clzNatAux, ih]

private theorem extCtzNatAux_eq (w : Word) (i n : Nat) : extCtzNatAux w i n = ctzNatAux w i n := by
  induction n generalizing i with
  | zero => rfl
  | succ k ih => simp [extCtzNatAux, ctzNatAux, ih]

private theorem extCpopNatAux_eq (w : Word) (n : Nat) : extCpopNatAux w n = cpopNatAux w n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [extCpopNatAux, cpopNatAux, ih]

theorem extClz64_eq_clz64 (w : Word) : extClz64 w = clz64 w := by
  unfold extClz64 clz64 extClzNat clzNat; rw [extClzNatAux_eq]

theorem extCtz64_eq_ctz64 (w : Word) : extCtz64 w = ctz64 w := by
  unfold extCtz64 ctz64 extCtzNat ctzNat; rw [extCtzNatAux_eq]

theorem extCpop64_eq_cpop64 (w : Word) : extCpop64 w = cpop64 w := by
  unfold extCpop64 cpop64 extCpopNat cpopNat; rw [extCpopNatAux_eq]

theorem execExt_toExt (s : MachineState) (i : ZbbInstr) :
    execExt s i.toExt = execZbb s i := by
  cases i <;> simp [ZbbInstr.toExt, execExt, execZbb,
    extClz64_eq_clz64, extCtz64_eq_ctz64, extCpop64_eq_cpop64, extMinu64, minu64, extMaxu64, maxu64]

/-- Exact equivalence: every succeeding `stepWithZbb` step produces the exact same
    state under unified `Rv64.step`. -/
theorem step_of_stepWithZbb {s s' : MachineState} (h : stepWithZbb s = some s') :
    Rv64.step s = some s' := by
  unfold stepWithZbb at h
  unfold Rv64.step
  cases hw : s.code s.pc with
  | none => simp [hw] at h
  | some w =>
    simp only [hw] at h ⊢
    cases hd : Rv64.decode w with
    | some i =>
      simp only [hd] at h ⊢
      exact h
    | none =>
      simp only [hd] at h ⊢
      cases hz : decodeZbb w with
      | none => simp [hz] at h
      | some zi =>
        simp only [hz] at h
        have henc : encodeExt zi.toExt = w := by rw [encodeExt_toExt, encodeZbb_decodeZbb w zi hz]
        have hdext : decodeExt w = some zi.toExt := by rw [← henc, decodeExt_encodeExt]
        rw [hdext]
        dsimp only
        rw [execExt_toExt, instrCostExt_toExt]
        exact h

/-- Multi-step equivalence: any `stepWithZbbN` execution is witnessed identically by `Rv64.stepN`. -/
theorem stepN_of_stepWithZbbN {n : Nat} {s s' : MachineState} (h : stepWithZbbN n s = some s') :
    Rv64.stepN n s = some s' := by
  induction n generalizing s with
  | zero => exact h
  | succ m ih =>
    unfold stepWithZbbN at h
    cases hs : stepWithZbb s with
    | none => simp [hs] at h
    | some s1 =>
      simp only [hs] at h
      rw [stepN_cons m s s1 (step_of_stepWithZbb hs)]
      exact ih h

/-- Direct fetch-step equivalence for any encoded `ZbbInstr`. -/
theorem step_eq_stepWithZbb_of_encodeZbb (s : MachineState) (i : ZbbInstr)
    (hfetch : s.code s.pc = some (encodeZbb i)) :
    Rv64.step s = stepWithZbb s := by
  rw [← encodeExt_toExt i] at hfetch
  rw [step_encodeExt s i.toExt hfetch, execExt_toExt, instrCostExt_toExt]
  rw [encodeExt_toExt i] at hfetch
  unfold stepWithZbb
  rw [hfetch]; dsimp only
  rw [decode_encodeZbb_none i]; dsimp only
  rw [decodeZbb_encodeZbb i]; dsimp only
  cases execZbb s i <;> rfl

/-- Conservative extension on base RV64IM instructions: whenever `s` fetches a base
    RV64IM instruction and `Rv64.step` succeeds, `stepWithZbb` agrees verbatim. -/
theorem stepWithZbb_of_base {s s' : MachineState} {w : InstWord} {i : Instr}
    (hw : s.code s.pc = some w) (hd : Rv64.decode w = some i)
    (h : Rv64.step s = some s') :
    stepWithZbb s = some s' := by
  unfold Rv64.step at h
  unfold stepWithZbb
  simp only [hw, hd] at h ⊢
  exact h

theorem stepWithZbb_encodeZbb (s : MachineState) (i : ZbbInstr)
    (hfetch : s.code s.pc = some (encodeZbb i)) :
    stepWithZbb s = (execZbb s i).map (fun s' => s'.addCost (instrCostZbb i)) := by
  unfold stepWithZbb
  rw [hfetch]
  dsimp only
  rw [decode_encodeZbb_none i]
  dsimp only
  rw [decodeZbb_encodeZbb i]
  dsimp only
  cases execZbb s i <;> rfl

theorem stepWithZbb_clz (s : MachineState) (rd rs1 : Reg)
    (h : s.code s.pc = some (encodeZbb (.clz rd rs1))) :
    stepWithZbb s = some ((((s.setReg rd (clz64 (s.getReg rs1))).setPC (s.pc + 4#64)).clearLrReservation).addCost { alu := 1 }) := by
  rw [stepWithZbb_encodeZbb s (.clz rd rs1) h]; rfl

theorem stepWithZbb_ctz (s : MachineState) (rd rs1 : Reg)
    (h : s.code s.pc = some (encodeZbb (.ctz rd rs1))) :
    stepWithZbb s = some ((((s.setReg rd (ctz64 (s.getReg rs1))).setPC (s.pc + 4#64)).clearLrReservation).addCost { alu := 1 }) := by
  rw [stepWithZbb_encodeZbb s (.ctz rd rs1) h]; rfl

theorem stepWithZbb_cpop (s : MachineState) (rd rs1 : Reg)
    (h : s.code s.pc = some (encodeZbb (.cpop rd rs1))) :
    stepWithZbb s = some ((((s.setReg rd (cpop64 (s.getReg rs1))).setPC (s.pc + 4#64)).clearLrReservation).addCost { alu := 1 }) := by
  rw [stepWithZbb_encodeZbb s (.cpop rd rs1) h]; rfl

theorem stepWithZbb_minu (s : MachineState) (rd rs1 rs2 : Reg)
    (h : s.code s.pc = some (encodeZbb (.minu rd rs1 rs2))) :
    stepWithZbb s = some ((((s.setReg rd (minu64 (s.getReg rs1) (s.getReg rs2))).setPC (s.pc + 4#64)).clearLrReservation).addCost { alu := 1 }) := by
  rw [stepWithZbb_encodeZbb s (.minu rd rs1 rs2) h]; rfl

theorem stepWithZbb_maxu (s : MachineState) (rd rs1 rs2 : Reg)
    (h : s.code s.pc = some (encodeZbb (.maxu rd rs1 rs2))) :
    stepWithZbb s = some ((((s.setReg rd (maxu64 (s.getReg rs1) (s.getReg rs2))).setPC (s.pc + 4#64)).clearLrReservation).addCost { alu := 1 }) := by
  rw [stepWithZbb_encodeZbb s (.maxu rd rs1 rs2) h]; rfl

theorem execZbb_cost {s s' : MachineState} {i : ZbbInstr} (h : execZbb s i = some s') :
    s'.cost = s.cost := by
  cases i <;> simp only [execZbb, Option.some.injEq] at h <;> subst h <;> simp

theorem execZbb_code {s s' : MachineState} {i : ZbbInstr} (h : execZbb s i = some s') :
    s'.code = s.code := by
  cases i <;> simp only [execZbb, Option.some.injEq] at h <;> subst h <;> simp

theorem stepWithZbb_cost_total {s s' : MachineState} (h : stepWithZbb s = some s') :
    s'.cost.total = s.cost.total + 1 := by
  unfold stepWithZbb at h
  cases hw : s.code s.pc with
  | none => simp [hw] at h
  | some w =>
    simp only [hw] at h
    cases hd : Rv64.decode w with
    | some i =>
      simp only [hd] at h
      cases he : execInstr s i with
      | none => simp [he] at h
      | some s1 =>
        simp only [he, Option.some.injEq] at h
        subst h
        rw [MachineState.cost_addCost, CostVec.total_add, execInstr_cost he, instrCost_total]
    | none =>
      simp only [hd] at h
      cases hz : decodeZbb w with
      | none => simp [hz] at h
      | some zi =>
        simp only [hz] at h
        cases he : execZbb s zi with
        | none => simp [he] at h
        | some s1 =>
          simp only [he, Option.some.injEq] at h
          subst h
          rw [MachineState.cost_addCost, CostVec.total_add, execZbb_cost he, instrCostZbb_total]

theorem stepWithZbb_cost_le {s s' : MachineState} (h : stepWithZbb s = some s') :
    s.cost.le s'.cost := by
  unfold stepWithZbb at h
  cases hw : s.code s.pc with
  | none => simp [hw] at h
  | some w =>
    simp only [hw] at h
    cases hd : Rv64.decode w with
    | some i =>
      simp only [hd] at h
      cases he : execInstr s i with
      | none => simp [he] at h
      | some s1 =>
        simp only [he, Option.some.injEq] at h
        subst h
        rw [MachineState.cost_addCost, execInstr_cost he]
        exact CostVec.le_add_right _ _
    | none =>
      simp only [hd] at h
      cases hz : decodeZbb w with
      | none => simp [hz] at h
      | some zi =>
        simp only [hz] at h
        cases he : execZbb s zi with
        | none => simp [he] at h
        | some s1 =>
          simp only [he, Option.some.injEq] at h
          subst h
          rw [MachineState.cost_addCost, execZbb_cost he]
          exact CostVec.le_add_right _ _

theorem stepWithZbb_code {s s' : MachineState} (h : stepWithZbb s = some s') :
    s'.code = s.code := by
  unfold stepWithZbb at h
  cases hw : s.code s.pc with
  | none => simp [hw] at h
  | some w =>
    simp only [hw] at h
    cases hd : Rv64.decode w with
    | some i =>
      simp only [hd] at h
      cases he : execInstr s i with
      | none => simp [he] at h
      | some s1 =>
        simp only [he, Option.some.injEq] at h
        subst h
        simp [execInstr_code he]
    | none =>
      simp only [hd] at h
      cases hz : decodeZbb w with
      | none => simp [hz] at h
      | some zi =>
        simp only [hz] at h
        cases he : execZbb s zi with
        | none => simp [he] at h
        | some s1 =>
          simp only [he, Option.some.injEq] at h
          subst h
          simp [execZbb_code he]

/-! ## Algebraic Helper Theorems (`cpop64` ↔ `Wrela.Semantics.popcount`, `ctz64` ↔ `seats`, `clz64`, `minu64`/`maxu64`) -/

private theorem cpopNatAux_eq_popcountNatAux (w : Word) (n : Nat) :
    cpopNatAux w n = Wrela.Semantics.popcountNatAux w n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [cpopNatAux, Wrela.Semantics.popcountNatAux, ih]

/-- `cpopNat` coincides identically with `Wrela.Semantics.popcountNat`. -/
theorem cpopNat_eq_popcountNat (w : Word) :
    cpopNat w = Wrela.Semantics.popcountNat w :=
  cpopNatAux_eq_popcountNatAux w 64

/-- `cpop64` computes the exact 64-bit word returned by `Wrela.Semantics.popcountNat`. -/
theorem cpop64_eq_popcountNat (w : Word) :
    cpop64 w = BitVec.ofNat 64 (Wrela.Semantics.popcountNat w) := by
  unfold cpop64
  rw [cpopNat_eq_popcountNat]

/-- Direct bridge to `Wrela.Semantics.evalExpr` on `.popcount`. -/
theorem evalExpr_popcount_eq_cpop64 (env : Wrela.Semantics.EvalEnv) (e : Wrela.Semantics.WExpr) :
    Wrela.Semantics.evalExpr env (.popcount e) = cpop64 (Wrela.Semantics.evalExpr env e) := by
  simp only [Wrela.Semantics.evalExpr, cpop64_eq_popcountNat]

private theorem cpopNatAux_le (w : Word) (n : Nat) : cpopNatAux w n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [cpopNatAux]
    cases w.getLsbD k <;> simp <;> omega

theorem cpopNat_le_64 (w : Word) : cpopNat w ≤ 64 :=
  cpopNatAux_le w 64

theorem cpop64_toNat (w : Word) : (cpop64 w).toNat = Wrela.Semantics.popcountNat w := by
  rw [cpop64_eq_popcountNat, BitVec.toNat_ofNat]
  have hle : Wrela.Semantics.popcountNat w ≤ 64 := by
    rw [← cpopNat_eq_popcountNat]; exact cpopNat_le_64 w
  exact Nat.mod_eq_of_lt (by omega)

private theorem cpopNatAux_eq_zero_iff (w : Word) (n : Nat) :
    cpopNatAux w n = 0 ↔ ∀ k < n, w.getLsbD k = false := by
  induction n with
  | zero =>
    constructor
    · intro _ k hk; omega
    · intro _; rfl
  | succ m ih =>
    simp only [cpopNatAux]
    constructor
    · intro h k hk
      cases hb : w.getLsbD m with
      | true => rw [hb] at h; simp at h
      | false =>
        rw [hb] at h; simp at h
        by_cases hkm : k = m
        · subst hkm; exact hb
        · exact (ih.mp h) k (by omega)
    · intro hall
      have hm := hall m (by omega)
      rw [hm]; simp
      exact ih.mpr (fun k hk => hall k (by omega))

private theorem cpopNatAux_eq_n_iff (w : Word) (n : Nat) :
    cpopNatAux w n = n ↔ ∀ k < n, w.getLsbD k = true := by
  induction n with
  | zero =>
    constructor
    · intro _ k hk; omega
    · intro _; rfl
  | succ m ih =>
    simp only [cpopNatAux]
    have hle := cpopNatAux_le w m
    constructor
    · intro h k hk
      cases hb : w.getLsbD m with
      | false => rw [hb] at h; simp at h; omega
      | true =>
        rw [hb] at h; simp at h
        by_cases hkm : k = m
        · subst hkm; exact hb
        · exact (ih.mp h) k (by omega)
    · intro hall
      have hm := hall m (by omega)
      rw [hm]; simp
      exact ih.mpr (fun k hk => hall k (by omega))

private theorem bitvec64_eq_of_getLsbD {a b : Word}
    (h : ∀ k < 64, a.getLsbD k = b.getLsbD k) : a = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  exact h i hi

theorem cpopNat_eq_zero_iff (w : Word) : cpopNat w = 0 ↔ w = 0#64 := by
  rw [cpopNat, cpopNatAux_eq_zero_iff]
  constructor
  · intro h
    apply bitvec64_eq_of_getLsbD
    intro k hk
    rw [h k hk]
    simp
  · intro hw k _
    subst hw
    simp

theorem cpopNat_eq_64_iff (w : Word) : cpopNat w = 64 ↔ w = 0xffffffffffffffff#64 := by
  rw [cpopNat, cpopNatAux_eq_n_iff]
  constructor
  · intro h
    apply bitvec64_eq_of_getLsbD
    intro k hk
    rw [h k hk]
    have hones : (0xffffffffffffffff#64 : Word) = BitVec.allOnes 64 := rfl
    rw [hones, BitVec.getLsbD_allOnes]
    simp [hk]
  · intro hw k hk
    subst hw
    have hones : (0xffffffffffffffff#64 : Word) = BitVec.allOnes 64 := rfl
    rw [hones, BitVec.getLsbD_allOnes]
    simp [hk]

private theorem getLsbD_one_shl (k j : Nat) (hk : k < 64) (hj : j < 64) :
    ((1#64 : Word) <<< k).getLsbD j = decide (j = k) := by
  rw [BitVec.getLsbD_shiftLeft]
  by_cases hle : j < k
  · have hne : j ≠ k := by omega
    simp [hj, hle, hne]
  · have hge : k ≤ j := by omega
    have hnotlt : ¬ j < k := hle
    simp only [hj, decide_true, Bool.true_and, hnotlt, decide_false, Bool.not_false, Bool.true_and]
    by_cases heq : j = k
    · subst heq; simp
    · have hpos : j - k ≥ 1 := by omega
      have htb : Nat.testBit 1 (j - k) = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have h2 : 2 ≤ 2 ^ (j - k) := by
          calc 2 = 2 ^ 1 := rfl
            _ ≤ 2 ^ (j - k) := Nat.pow_le_pow_right (by decide : 0 < 2) hpos
        have hdiv : 1 / 2 ^ (j - k) = 0 := Nat.div_eq_of_lt (by omega)
        simp [hdiv]
      rw [BitVec.getLsbD_ofNat]
      simp [htb, heq]

private theorem cpopNatAux_setBit_lt (w : Word) (k n : Nat) (hk : k < 64) (hn : n ≤ k) :
    cpopNatAux (w ||| (1#64 <<< k)) n = cpopNatAux w n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [cpopNatAux]
    rw [ih (by omega), BitVec.getLsbD_or, getLsbD_one_shl k m hk (by omega)]
    have hne : m ≠ k := by omega
    simp [hne]

private theorem cpopNatAux_setBit_ge (w : Word) (k n : Nat)
    (hk : k < n) (hn : n ≤ 64) (hfree : w.getLsbD k = false) :
    cpopNatAux (w ||| (1#64 <<< k)) n = cpopNatAux w n + 1 := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [cpopNatAux]
    by_cases hkm : k = m
    · subst hkm
      rw [cpopNatAux_setBit_lt w k k (by omega) (Nat.le_refl k)]
      rw [BitVec.getLsbD_or, getLsbD_one_shl k k (by omega) (by omega), hfree]
      simp
    · rw [ih (by omega) (by omega), BitVec.getLsbD_or, getLsbD_one_shl k m (by omega) (by omega)]
      have hne : m ≠ k := by omega
      simp [hne]
      omega

/-- Setting a free bit `k < 64` increases `cpopNat` (and `popcountNat`) by exactly `1`. -/
theorem cpopNat_setBit (w : Word) (k : Nat) (hk : k < 64) (hfree : w.getLsbD k = false) :
    cpopNat (w ||| (1#64 <<< k)) = cpopNat w + 1 :=
  cpopNatAux_setBit_ge w k 64 hk (Nat.le_refl 64) hfree

/-! ### `ctzNat` / `ctz64` First-Set-Bit & `seats` First-Free-Bit Theorems -/

private theorem ctzNatAux_le (w : Word) (i n : Nat) : ctzNatAux w i n ≤ n := by
  induction n generalizing i with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
    simp only [ctzNatAux]
    cases w.getLsbD i
    · simp only [Bool.false_eq_true, ↓reduceIte]; have := ih (i + 1); omega
    · simp

theorem ctzNat_le_64 (w : Word) : ctzNat w ≤ 64 :=
  ctzNatAux_le w 0 64

theorem ctz64_toNat (w : Word) : (ctz64 w).toNat = ctzNat w := by
  unfold ctz64
  rw [BitVec.toNat_ofNat]
  have hle := ctzNat_le_64 w
  exact Nat.mod_eq_of_lt (by omega)

private theorem ctzNatAux_bit_false (w : Word) (i n : Nat) :
    ∀ d < ctzNatAux w i n, w.getLsbD (i + d) = false := by
  induction n generalizing i with
  | zero => intro d hd; simp [ctzNatAux] at hd
  | succ m ih =>
    intro d hd
    simp only [ctzNatAux] at hd
    cases hb : w.getLsbD i with
    | true => rw [hb] at hd; simp at hd
    | false =>
      rw [hb] at hd; simp at hd
      cases d with
      | zero => simpa using hb
      | succ d' =>
        have h' := ih (i + 1) d' (by omega)
        have hidx : i + (d' + 1) = (i + 1) + d' := by omega
        rw [hidx]
        exact h'

private theorem ctzNatAux_bit_true (w : Word) (i n : Nat)
    (hlt : ctzNatAux w i n < n) : w.getLsbD (i + ctzNatAux w i n) = true := by
  induction n generalizing i with
  | zero => omega
  | succ m ih =>
    simp only [ctzNatAux] at hlt ⊢
    cases hb : w.getLsbD i with
    | true => simp [hb]
    | false =>
      rw [hb] at hlt
      simp only [Bool.false_eq_true, ↓reduceIte] at hlt ⊢
      have h' := ih (i + 1) (by omega)
      have hidx : i + (1 + ctzNatAux w (i + 1) m) = (i + 1) + ctzNatAux w (i + 1) m := by omega
      rw [hidx]
      exact h'

private theorem ctzNatAux_le_of_bit (w : Word) (i n d : Nat)
    (hd : d < n) (hbit : w.getLsbD (i + d) = true) :
    ctzNatAux w i n ≤ d := by
  induction n generalizing i d with
  | zero => omega
  | succ m ih =>
    simp only [ctzNatAux]
    cases hb : w.getLsbD i with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases d with
      | zero => simp at hbit; rw [hb] at hbit; cases hbit
      | succ d' =>
        have hidx : (i + 1) + d' = i + (d' + 1) := by omega
        have h' := ih (i + 1) d' (by omega) (by rw [hidx]; exact hbit)
        omega

/-- Every bit strictly below `ctzNat w` is `false`. -/
theorem ctzNat_bit_false_lt (w : Word) {k : Nat} (hk : k < ctzNat w) :
    w.getLsbD k = false := by
  simpa using ctzNatAux_bit_false w 0 64 k hk

/-- Whenever `ctzNat w < 64`, bit `ctzNat w` of `w` is `true`. -/
theorem ctzNat_bit_true (w : Word) (hlt : ctzNat w < 64) :
    w.getLsbD (ctzNat w) = true := by
  unfold ctzNat at hlt ⊢
  simpa using ctzNatAux_bit_true w 0 64 hlt

/-- Any set bit `k < 64` bounds `ctzNat w` from above (`ctzNat w ≤ k`). -/
theorem ctzNat_le_of_bit_true (w : Word) {k : Nat} (hk : k < 64) (hbit : w.getLsbD k = true) :
    ctzNat w ≤ k :=
  ctzNatAux_le_of_bit w 0 64 k hk (by simpa using hbit)

/-- `ctzNat w = 64` if and only if `w = 0#64`. -/
theorem ctzNat_eq_64_iff (w : Word) : ctzNat w = 64 ↔ w = 0#64 := by
  constructor
  · intro h
    apply bitvec64_eq_of_getLsbD
    intro k hk
    rw [ctzNat_bit_false_lt w (by omega)]
    simp
  · intro hw
    subst hw
    have hle := ctzNat_le_64 0#64
    by_cases hlt : ctzNat 0#64 < 64
    · have ht := ctzNat_bit_true 0#64 hlt
      simp at ht
    · omega

/-- First-free-bit (`seats` allocator) characterization:
    `ctzNat (~~~taken)` returns `64` iff all 64 seats are taken (`0xffffffffffffffff`). -/
theorem ctzNat_not_eq_64_iff (taken : Word) :
    ctzNat (~~~taken) = 64 ↔ taken = 0xffffffffffffffff#64 := by
  rw [ctzNat_eq_64_iff]
  constructor
  · intro h
    apply bitvec64_eq_of_getLsbD
    intro k hk
    have hk0 := congrArg (fun x : Word => x.getLsbD k) h
    rw [BitVec.getLsbD_not, BitVec.getLsbD_zero] at hk0
    simp only [hk, decide_true, Bool.true_and, Bool.not_eq_false'] at hk0
    have hones : (0xffffffffffffffff#64 : Word) = BitVec.allOnes 64 := rfl
    rw [hones, BitVec.getLsbD_allOnes]
    simp [hk, hk0]
  · intro ht
    subst ht
    apply bitvec64_eq_of_getLsbD
    intro k hk
    rw [BitVec.getLsbD_not, BitVec.getLsbD_zero]
    have hones : (0xffffffffffffffff#64 : Word) = BitVec.allOnes 64 := rfl
    rw [hones, BitVec.getLsbD_allOnes]
    simp [hk]

/-- First-free-bit (`seats` allocator): when a free seat exists (`ctzNat (~~~taken) < 64`),
    bit `ctzNat (~~~taken)` of `taken` is `false` (unoccupied). -/
theorem seats_first_free_is_free (taken : Word) (hlt : ctzNat (~~~taken) < 64) :
    taken.getLsbD (ctzNat (~~~taken)) = false := by
  have ht := ctzNat_bit_true (~~~taken) hlt
  rw [BitVec.getLsbD_not] at ht
  simp only [hlt, decide_true, Bool.true_and, Bool.not_eq_true'] at ht
  exact ht

/-- First-free-bit (`seats` allocator): every seat strictly smaller than `ctzNat (~~~taken)`
    is already occupied (`true`), proving smallest-free tie-breaking. -/
theorem seats_first_free_is_smallest (taken : Word) {s : Nat} (hs : s < ctzNat (~~~taken)) :
    taken.getLsbD s = true := by
  have hle := ctzNat_le_64 (~~~taken)
  have hs64 : s < 64 := by omega
  have hf := ctzNat_bit_false_lt (~~~taken) hs
  rw [BitVec.getLsbD_not] at hf
  simp only [hs64, decide_true, Bool.true_and, Bool.not_eq_false'] at hf
  exact hf

/-- First-free-bit (`seats` allocator): if any seat `s < 64` is free, then
    `ctzNat (~~~taken) ≤ s` (hence `< 64`). -/
theorem seats_first_free_le (taken : Word) {s : Nat} (hs : s < 64)
    (hfree : taken.getLsbD s = false) :
    ctzNat (~~~taken) ≤ s := by
  apply ctzNat_le_of_bit_true (~~~taken) hs
  rw [BitVec.getLsbD_not, hfree]
  simp [hs]

/-- Combined `seats` reserve invariant theorem: reserving seat `s = ctzNat (~~~taken)`
    when `taken ≠ 0xffffffffffffffff` sets a free smallest seat and increments `popcountNat` by 1. -/
theorem seats_reserve_ctz_spec (taken : Word) (hnotfull : taken ≠ 0xffffffffffffffff#64) :
    let s := ctzNat (~~~taken)
    s < 64 ∧
    taken.getLsbD s = false ∧
    (∀ j < s, taken.getLsbD j = true) ∧
    Wrela.Semantics.popcountNat (taken ||| (1#64 <<< s)) = Wrela.Semantics.popcountNat taken + 1 := by
  have hle := ctzNat_le_64 (~~~taken)
  have hne : ctzNat (~~~taken) ≠ 64 := by
    intro h64
    exact hnotfull ((ctzNat_not_eq_64_iff taken).mp h64)
  have hlt : ctzNat (~~~taken) < 64 := by omega
  have hfree := seats_first_free_is_free taken hlt
  refine ⟨hlt, hfree, fun j hj => seats_first_free_is_smallest taken hj, ?_⟩
  rw [← cpopNat_eq_popcountNat, ← cpopNat_eq_popcountNat]
  exact cpopNat_setBit taken (ctzNat (~~~taken)) hlt hfree

/-! ### `clzNat` / `clz64` Algebraic Properties -/

private theorem clzNatAux_le (w : Word) (n : Nat) : clzNatAux w n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [clzNatAux]
    cases w.getLsbD k <;> simp <;> omega

theorem clzNat_le_64 (w : Word) : clzNat w ≤ 64 :=
  clzNatAux_le w 64

theorem clz64_toNat (w : Word) : (clz64 w).toNat = clzNat w := by
  unfold clz64
  rw [BitVec.toNat_ofNat]
  have hle := clzNat_le_64 w
  exact Nat.mod_eq_of_lt (by omega)

private theorem clzNatAux_bit_false (w : Word) (n : Nat) :
    ∀ k, n - clzNatAux w n ≤ k → k < n → w.getLsbD k = false := by
  induction n with
  | zero => intro k _ hk; omega
  | succ m ih =>
    intro k hlo hhi
    simp only [clzNatAux] at hlo
    cases hb : w.getLsbD m with
    | true => rw [hb] at hlo; simp at hlo; omega
    | false =>
      rw [hb] at hlo; simp at hlo
      by_cases hkm : k = m
      · subst hkm; exact hb
      · exact ih k (by omega) (by omega)

private theorem clzNatAux_bit_true (w : Word) (n : Nat)
    (hlt : clzNatAux w n < n) : w.getLsbD (n - 1 - clzNatAux w n) = true := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [clzNatAux] at hlt ⊢
    cases hb : w.getLsbD m with
    | true => simp [hb]
    | false =>
      rw [hb] at hlt
      simp only [Bool.false_eq_true, ↓reduceIte] at hlt ⊢
      have h' := ih (by omega)
      have hidx : m + 1 - 1 - (1 + clzNatAux w m) = m - 1 - clzNatAux w m := by omega
      rw [hidx]
      exact h'

theorem clzNat_eq_64_iff (w : Word) : clzNat w = 64 ↔ w = 0#64 := by
  constructor
  · intro h
    apply bitvec64_eq_of_getLsbD
    intro k hk
    rw [clzNatAux_bit_false w 64 k (by unfold clzNat at h; omega) hk]
    simp
  · intro hw
    subst hw
    have hle := clzNat_le_64 0#64
    by_cases hlt : clzNat 0#64 < 64
    · have ht := clzNatAux_bit_true 0#64 64 hlt
      simp at ht
    · omega

theorem clzNat_bit_true (w : Word) (hlt : clzNat w < 64) :
    w.getLsbD (63 - clzNat w) = true :=
  clzNatAux_bit_true w 64 hlt

/-! ### `minu64` / `maxu64` Algebraic Links to `Wrela.Semantics` -/

/-- `minu64` coincides identically with `Wrela.Semantics.evalArith .min`. -/
theorem minu64_eq_evalArith_min (a b : Word) :
    minu64 a b = Wrela.Semantics.evalArith .min a b := by
  unfold minu64 Wrela.Semantics.evalArith
  simp only [BitVec.ult]
  by_cases hlt : a.toNat < b.toNat
  · have hle : a.toNat ≤ b.toNat := Nat.le_of_lt hlt
    simp [hlt, hle]
  · by_cases heq : a.toNat = b.toNat
    · have hab : a = b := BitVec.eq_of_toNat_eq heq
      subst hab
      simp
    · have hnotle : ¬ a.toNat ≤ b.toNat := by omega
      simp [hlt, hnotle]

/-- `maxu64` coincides identically with `Wrela.Semantics.evalArith .max`. -/
theorem maxu64_eq_evalArith_max (a b : Word) :
    maxu64 a b = Wrela.Semantics.evalArith .max a b := by
  unfold maxu64 Wrela.Semantics.evalArith
  simp only [BitVec.ult]
  by_cases hlt : a.toNat < b.toNat
  · have hle : a.toNat ≤ b.toNat := Nat.le_of_lt hlt
    simp [hlt, hle]
  · by_cases heq : a.toNat = b.toNat
    · have hab : a = b := BitVec.eq_of_toNat_eq heq
      subst hab
      simp
    · have hnotle : ¬ a.toNat ≤ b.toNat := by omega
      simp [hlt, hnotle]

theorem minu64_comm (a b : Word) : minu64 a b = minu64 b a := by
  unfold minu64
  simp only [BitVec.ult]
  by_cases h1 : a.toNat < b.toNat
  · have h2 : ¬ b.toNat < a.toNat := by omega
    simp [h1, h2]
  · by_cases h2 : b.toNat < a.toNat
    · simp [h1, h2]
    · have hab : a = b := BitVec.eq_of_toNat_eq (by omega)
      subst hab; simp

theorem maxu64_comm (a b : Word) : maxu64 a b = maxu64 b a := by
  unfold maxu64
  simp only [BitVec.ult]
  by_cases h1 : a.toNat < b.toNat
  · have h2 : ¬ b.toNat < a.toNat := by omega
    simp [h1, h2]
  · by_cases h2 : b.toNat < a.toNat
    · simp [h1, h2]
    · have hab : a = b := BitVec.eq_of_toNat_eq (by omega)
      subst hab; simp

theorem minu64_toNat (a b : Word) : (minu64 a b).toNat = min a.toNat b.toNat := by
  unfold minu64
  simp only [BitVec.ult]
  by_cases h : a.toNat < b.toNat <;> simp [h] <;> omega

theorem maxu64_toNat (a b : Word) : (maxu64 a b).toNat = max a.toNat b.toNat := by
  unfold maxu64
  simp only [BitVec.ult]
  by_cases h : a.toNat < b.toNat <;> simp [h] <;> omega

end Wrela.Isa.Rv64Zbb
