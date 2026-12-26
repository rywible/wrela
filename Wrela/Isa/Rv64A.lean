/-
  Wrela.Isa.Rv64A: Audited RV64A (64-bit Atomics: `LR.D`, `SC.D`, `AMO*.D`),
  `FENCE`, and `Zkr` (`SEED`) ISA extension over raw 32-bit machine words,
  with proved `decodeA_encodeA` / `encodeA_decodeA` round-trip theorems, strict
  disjointness from base `Wrela.Isa.Rv64.decode`, deterministic reservation-set
  and entropy-tape execution semantics `execA`, and `CostVec` accounting.
-/

import Wrela.Isa.Rv64

namespace Wrela.Isa.Rv64A

open Wrela.Isa.Rv64

/-! ## RV64A + FENCE / FENCE.TSO + Zkr Instruction Set (12 Instructions) -/

/-- Exact RV64A 64-bit atomic instructions plus `FENCE`, `FENCE.TSO`, and `Zkr` `SEED`. -/
inductive AInstr where
  | lr_d      (rd rs1 : Reg) (aq rl : Bool)
  | sc_d      (rd rs1 rs2 : Reg) (aq rl : Bool)
  | amoswap_d (rd rs1 rs2 : Reg) (aq rl : Bool)
  | amoadd_d  (rd rs1 rs2 : Reg) (aq rl : Bool)
  | amoand_d  (rd rs1 rs2 : Reg) (aq rl : Bool)
  | amoor_d   (rd rs1 rs2 : Reg) (aq rl : Bool)
  | amoxor_d  (rd rs1 rs2 : Reg) (aq rl : Bool)
  | amominu_d (rd rs1 rs2 : Reg) (aq rl : Bool)
  | amomaxu_d (rd rs1 rs2 : Reg) (aq rl : Bool)
  | fence     (pred succ : BitVec 4)
  | fence_tso
  | seed      (rd : Reg)
  deriving DecidableEq, BEq, Repr

/-- Hardware cost classification: atomics and `FENCE`/`FENCE.TSO` charge 1 `mem` step;
    `SEED` (CSR instruction) charges 1 `alu` step. -/
def instrCostA : AInstr → CostVec
  | .lr_d ..      => { mem := 1 }
  | .sc_d ..      => { mem := 1 }
  | .amoswap_d .. => { mem := 1 }
  | .amoadd_d ..  => { mem := 1 }
  | .amoand_d ..  => { mem := 1 }
  | .amoor_d ..   => { mem := 1 }
  | .amoxor_d ..  => { mem := 1 }
  | .amominu_d .. => { mem := 1 }
  | .amomaxu_d .. => { mem := 1 }
  | .fence ..     => { mem := 1 }
  | .fence_tso    => { mem := 1 }
  | .seed ..      => { alu := 1 }

@[simp]
theorem instrCostA_total (i : AInstr) : (instrCostA i).total = 1 := by
  cases i <;> rfl

/-! ## Bit-Exact RISC-V A / FENCE / Zkr Encoding & Decoding -/

/-- Pack 5-bit AMO `funct5` together with `aq` (bit 1) and `rl` (bit 0) into `funct7`. -/
def packAmoF7 (f5 : BitVec 5) (aq rl : Bool) : BitVec 7 :=
  BitVec.ofNat 7 ((if rl then 1 else 0) + (if aq then 2 else 0) + f5.toNat * 4)

/-- Encode a 64-bit RV64A instruction (`opcode = 0x2f`, `funct3 = 3`). -/
def encAmo (f5 : BitVec 5) (aq rl : Bool) (rs2 rs1 rd : Reg) : InstWord :=
  encR (packAmoF7 f5 aq rl) rs2 rs1 0x3#3 rd 0x2f#7

/-- Encode `FENCE pred, succ` (`opcode = 0x0f`, `funct3 = 0`, `fm = 0`, `rd = 0`, `rs1 = 0`). -/
def encFence (pred succ : BitVec 4) : InstWord :=
  BitVec.ofNat 32 (0x0f + succ.toNat * 1048576 + pred.toNat * 16777216)

/-- Encode `FENCE.TSO` (`opcode = 0x0f`, `funct3 = 0`, `fm = 0b1000`, `pred = 0b0011`,
    `succ = 0b0011`, `rd = 0`, `rs1 = 0`, exact 32-bit word `0x8330000f`). -/
def encFenceTso : InstWord := 0x8330000f#32

/-- Encode Zkr `SEED` as `csrrw rd, seed, x0` (`opcode = 0x73`, `funct3 = 1`, `csr = 0x015`, `rs1 = x0`). -/
def encSeed (rd : Reg) : InstWord :=
  encI 0x015#12 .x0 0x1#3 rd 0x73#7

/-- Encode an `AInstr` into its standard 32-bit RISC-V machine word. -/
def encodeA : AInstr → InstWord
  | .lr_d      rd rs1     aq rl => encAmo 0x02#5 aq rl .x0 rs1 rd
  | .sc_d      rd rs1 rs2 aq rl => encAmo 0x03#5 aq rl rs2 rs1 rd
  | .amoswap_d rd rs1 rs2 aq rl => encAmo 0x01#5 aq rl rs2 rs1 rd
  | .amoadd_d  rd rs1 rs2 aq rl => encAmo 0x00#5 aq rl rs2 rs1 rd
  | .amoand_d  rd rs1 rs2 aq rl => encAmo 0x0c#5 aq rl rs2 rs1 rd
  | .amoor_d   rd rs1 rs2 aq rl => encAmo 0x08#5 aq rl rs2 rs1 rd
  | .amoxor_d  rd rs1 rs2 aq rl => encAmo 0x04#5 aq rl rs2 rs1 rd
  | .amominu_d rd rs1 rs2 aq rl => encAmo 0x18#5 aq rl rs2 rs1 rd
  | .amomaxu_d rd rs1 rs2 aq rl => encAmo 0x1c#5 aq rl rs2 rs1 rd
  | .fence     pred succ        => encFence pred succ
  | .fence_tso                  => encFenceTso
  | .seed      rd               => encSeed rd

private def decodeOp2f (w : InstWord) : Option AInstr :=
  if (w.extractLsb' 12 3).toNat == 0x3 then
    let rd := Reg.ofBitVec5 (w.extractLsb' 7 5)
    let rs1 := Reg.ofBitVec5 (w.extractLsb' 15 5)
    let rs2Bits := w.extractLsb' 20 5
    let rs2 := Reg.ofBitVec5 rs2Bits
    let rl := (w.extractLsb' 25 1).toNat == 1
    let aq := (w.extractLsb' 26 1).toNat == 1
    let f5 := (w.extractLsb' 27 5).toNat
    if f5 == 0x02 then
      if rs2Bits.toNat == 0 then some (.lr_d rd rs1 aq rl) else none
    else if f5 == 0x03 then some (.sc_d rd rs1 rs2 aq rl)
    else if f5 == 0x01 then some (.amoswap_d rd rs1 rs2 aq rl)
    else if f5 == 0x00 then some (.amoadd_d rd rs1 rs2 aq rl)
    else if f5 == 0x0c then some (.amoand_d rd rs1 rs2 aq rl)
    else if f5 == 0x08 then some (.amoor_d rd rs1 rs2 aq rl)
    else if f5 == 0x04 then some (.amoxor_d rd rs1 rs2 aq rl)
    else if f5 == 0x18 then some (.amominu_d rd rs1 rs2 aq rl)
    else if f5 == 0x1c then some (.amomaxu_d rd rs1 rs2 aq rl)
    else none
  else none

/-- Decode a raw 32-bit machine word into an `AInstr`, or `none`. -/
def decodeA (w : InstWord) : Option AInstr :=
  let op := (w.extractLsb' 0 7).toNat
  if op == 0x2f then
    decodeOp2f w
  else if op == 0x0f then
    if (w.extractLsb' 7 5).toNat == 0 then
      if (w.extractLsb' 12 3).toNat == 0 then
        if (w.extractLsb' 15 5).toNat == 0 then
          let fm := (w.extractLsb' 28 4).toNat
          if fm == 0 then
            some (.fence (w.extractLsb' 24 4) (w.extractLsb' 20 4))
          else if fm == 0x8 then
            if (w.extractLsb' 24 4).toNat == 0x3 then
              if (w.extractLsb' 20 4).toNat == 0x3 then
                some .fence_tso
              else none
            else none
          else none
        else none
      else none
    else none
  else if op == 0x73 then
    if (w.extractLsb' 12 3).toNat == 0x1 then
      if (w.extractLsb' 15 5).toNat == 0 then
        if (w.extractLsb' 20 12).toNat == 0x015 then
          some (.seed (Reg.ofBitVec5 (w.extractLsb' 7 5)))
        else none
      else none
    else none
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

private theorem of_ite_nat {a b : Nat} {t e : Option AInstr} {w : InstWord} {i : AInstr}
    (ht : a = b → t = some i → encodeA i = w) (he : e = some i → encodeA i = w)
    (h : (if (a == b) = true then t else e) = some i) : encodeA i = w := by
  cases hc : (a == b) with
  | true =>
    simp only [hc, ↓reduceIte] at h
    exact ht (beq_iff_eq.mp hc) h
  | false =>
    simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
    exact he h

private theorem of_ite_nat_none {a b : Nat} {t e : Option AInstr} {w : InstWord} {i : AInstr}
    (ht : a = b → t = some i → Rv64.decode w = none) (he : e = some i → Rv64.decode w = none)
    (h : (if (a == b) = true then t else e) = some i) : Rv64.decode w = none := by
  cases hc : (a == b) with
  | true =>
    simp only [hc, ↓reduceIte] at h
    exact ht (beq_iff_eq.mp hc) h
  | false =>
    simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
    exact he h

private theorem bool_toNat_beq_one (b : Bool) : ((if b then 1 else 0) == 1) = b := by
  cases b <;> rfl

private theorem bit1_nat_eq_ite {n : Nat} (hlt : n < 2) :
    (if (n == 1) = true then 1 else 0) = n := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | _ + 2 => omega

private theorem bit1_nat_eq_ite2 {n : Nat} (hlt : n < 2) :
    (if (n == 1) = true then 2 else 0) = n * 2 := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | _ + 2 => omega

private theorem packAmoF7_toNat (f5 : BitVec 5) (aq rl : Bool) :
    (packAmoF7 f5 aq rl).toNat = (if rl then 1 else 0) + (if aq then 2 else 0) + f5.toNat * 4 := by
  unfold packAmoF7
  rw [BitVec.toNat_ofNat]
  have hf5 := f5.isLt
  have hrl : (if rl then 1 else 0) < 2 := by cases rl <;> simp
  have haq : (if aq then 2 else 0) ≤ 2 := by cases aq <;> simp
  exact Nat.mod_eq_of_lt (by omega)

private theorem extract_encAmo (f5 : BitVec 5) (aq rl : Bool) (rs2 rs1 rd : Reg) :
    let w := encAmo f5 aq rl rs2 rs1 rd
    w.extractLsb' 0 7 = 0x2f#7 ∧
    w.extractLsb' 7 5 = Reg.toBitVec5 rd ∧
    w.extractLsb' 12 3 = 0x3#3 ∧
    w.extractLsb' 15 5 = Reg.toBitVec5 rs1 ∧
    w.extractLsb' 20 5 = Reg.toBitVec5 rs2 ∧
    (w.extractLsb' 25 1).toNat = (if rl then 1 else 0) ∧
    (w.extractLsb' 26 1).toNat = (if aq then 1 else 0) ∧
    w.extractLsb' 27 5 = f5 := by
  have h1 := (Reg.toBitVec5 rd).isLt
  have h2 := (Reg.toBitVec5 rs1).isLt
  have h3 := (Reg.toBitVec5 rs2).isLt
  have h4 := f5.isLt
  have hrl : (if rl then 1 else 0) < 2 := by cases rl <;> simp
  have haq : (if aq then 1 else 0) < 2 := by cases aq <;> simp
  have haq2 : (if aq then 2 else 0) = (if aq then 1 else 0) * 2 := by cases aq <;> rfl
  have hf7 := packAmoF7_toNat f5 aq rl
  rw [haq2] at hf7
  have hop2f : (0x2f#7 : BitVec 7).toNat = 0x2f := rfl
  have hf3_3 : (0x3#3 : BitVec 3).toNat = 0x3 := rfl
  unfold encAmo encR
  rw [hf7, hop2f, hf3_3]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _ 0 0x2f
      ((Reg.toBitVec5 rd).toNat + 0x3 * 32 + (Reg.toBitVec5 rs1).toNat * 256 +
       (Reg.toBitVec5 rs2).toNat * 8192 +
       ((if rl then 1 else 0) + (if aq then 1 else 0) * 2 + f5.toNat * 4) * 262144)
      0 7 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _ 0x2f (Reg.toBitVec5 rd).toNat
      (0x3 + (Reg.toBitVec5 rs1).toNat * 8 + (Reg.toBitVec5 rs2).toNat * 256 +
       ((if rl then 1 else 0) + (if aq then 1 else 0) * 2 + f5.toNat * 4) * 8192)
      7 5 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _ (0x2f + (Reg.toBitVec5 rd).toNat * 128) 0x3
      ((Reg.toBitVec5 rs1).toNat + (Reg.toBitVec5 rs2).toNat * 32 +
       ((if rl then 1 else 0) + (if aq then 1 else 0) * 2 + f5.toNat * 4) * 1024)
      12 3 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _ (0x2f + (Reg.toBitVec5 rd).toNat * 128 + 0x3 * 4096)
      (Reg.toBitVec5 rs1).toNat
      ((Reg.toBitVec5 rs2).toNat +
       ((if rl then 1 else 0) + (if aq then 1 else 0) * 2 + f5.toNat * 4) * 32)
      15 5 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _
      (0x2f + (Reg.toBitVec5 rd).toNat * 128 + 0x3 * 4096 + (Reg.toBitVec5 rs1).toNat * 32768)
      (Reg.toBitVec5 rs2).toNat
      ((if rl then 1 else 0) + (if aq then 1 else 0) * 2 + f5.toNat * 4)
      20 5 (by omega) (by omega) (by omega) (by omega)
  · exact bitvec_extract_pack _
      (0x2f + (Reg.toBitVec5 rd).toNat * 128 + 0x3 * 4096 +
       (Reg.toBitVec5 rs1).toNat * 32768 + (Reg.toBitVec5 rs2).toNat * 1048576)
      (if rl then 1 else 0)
      ((if aq then 1 else 0) + f5.toNat * 2)
      25 1 (by omega) (by omega) (by omega) (by omega)
  · exact bitvec_extract_pack _
      (0x2f + (Reg.toBitVec5 rd).toNat * 128 + 0x3 * 4096 +
       (Reg.toBitVec5 rs1).toNat * 32768 + (Reg.toBitVec5 rs2).toNat * 1048576 +
       (if rl then 1 else 0) * 33554432)
      (if aq then 1 else 0) f5.toNat
      26 1 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _
      (0x2f + (Reg.toBitVec5 rd).toNat * 128 + 0x3 * 4096 +
       (Reg.toBitVec5 rs1).toNat * 32768 + (Reg.toBitVec5 rs2).toNat * 1048576 +
       (if rl then 1 else 0) * 33554432 + (if aq then 1 else 0) * 67108864)
      f5.toNat 0
      27 5 (by omega) (by omega) (by omega) (by omega)

private theorem extract_encFence (pred succ : BitVec 4) :
    let w := encFence pred succ
    w.extractLsb' 0 7 = 0x0f#7 ∧
    w.extractLsb' 7 5 = 0#5 ∧
    w.extractLsb' 12 3 = 0#3 ∧
    w.extractLsb' 15 5 = 0#5 ∧
    w.extractLsb' 20 4 = succ ∧
    w.extractLsb' 24 4 = pred ∧
    w.extractLsb' 28 4 = 0#4 := by
  have hp := pred.isLt
  have hs := succ.isLt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _ 0 0x0f (succ.toNat * 8192 + pred.toNat * 131072)
      0 7 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _ 0x0f 0 (succ.toNat * 256 + pred.toNat * 4096)
      7 5 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _ 0x0f 0 (succ.toNat * 32 + pred.toNat * 512)
      12 3 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _ 0x0f 0 (succ.toNat + pred.toNat * 16)
      15 5 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _ 0x0f succ.toNat pred.toNat
      20 4 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _ (0x0f + succ.toNat * 1048576) pred.toNat 0
      24 4 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _ (0x0f + succ.toNat * 1048576 + pred.toNat * 16777216) 0 0
      28 4 (by omega) (by omega) (by omega) (by omega)

private theorem extract_encSeed (rd : Reg) :
    let w := encSeed rd
    w.extractLsb' 0 7 = 0x73#7 ∧
    w.extractLsb' 7 5 = Reg.toBitVec5 rd ∧
    w.extractLsb' 12 3 = 0x1#3 ∧
    w.extractLsb' 15 5 = 0#5 ∧
    w.extractLsb' 20 12 = 0x015#12 := by
  have h1 := (Reg.toBitVec5 rd).isLt
  have hop73 : (0x73#7 : BitVec 7).toNat = 0x73 := rfl
  have hf3_1 : (0x1#3 : BitVec 3).toNat = 0x1 := rfl
  have hx0_0 : (Reg.toBitVec5 .x0).toNat = 0 := rfl
  have hcsr15 : (0x015#12 : BitVec 12).toNat = 0x015 := rfl
  unfold encSeed encI
  rw [hop73, hf3_1, hx0_0, hcsr15]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _ 0 0x73
      ((Reg.toBitVec5 rd).toNat + 0x1 * 32 + 0x015 * 8192)
      0 7 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _ 0x73 (Reg.toBitVec5 rd).toNat
      (0x1 + 0x015 * 256)
      7 5 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _ (0x73 + (Reg.toBitVec5 rd).toNat * 128) 0x1
      (0x015 * 32)
      12 3 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _ (0x73 + (Reg.toBitVec5 rd).toNat * 128 + 0x1 * 4096) 0 0x015
      15 5 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _ (0x73 + (Reg.toBitVec5 rd).toNat * 128 + 0x1 * 4096 + 0 * 32768) 0x015 0
      20 12 (by omega) (by omega) (by omega) (by omega)

/-- Round-trip theorem: decoding the encoding of any `AInstr` recovers it verbatim. -/
theorem decodeA_encodeA (i : AInstr) : decodeA (encodeA i) = some i := by
  cases i with
  | lr_d rd rs1 aq rl =>
    have h := extract_encAmo 0x02#5 aq rl .x0 rs1 rd
    unfold encodeA decodeA decodeOp2f; dsimp only
    rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
        h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2,
        Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5,
        bool_toNat_beq_one, bool_toNat_beq_one]
    rfl
  | sc_d rd rs1 rs2 aq rl =>
    have h := extract_encAmo 0x03#5 aq rl rs2 rs1 rd
    unfold encodeA decodeA decodeOp2f; dsimp only
    rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
        h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2,
        Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5,
        bool_toNat_beq_one, bool_toNat_beq_one]
    rfl
  | amoswap_d rd rs1 rs2 aq rl =>
    have h := extract_encAmo 0x01#5 aq rl rs2 rs1 rd
    unfold encodeA decodeA decodeOp2f; dsimp only
    rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
        h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2,
        Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5,
        bool_toNat_beq_one, bool_toNat_beq_one]
    rfl
  | amoadd_d rd rs1 rs2 aq rl =>
    have h := extract_encAmo 0x00#5 aq rl rs2 rs1 rd
    unfold encodeA decodeA decodeOp2f; dsimp only
    rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
        h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2,
        Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5,
        bool_toNat_beq_one, bool_toNat_beq_one]
    rfl
  | amoand_d rd rs1 rs2 aq rl =>
    have h := extract_encAmo 0x0c#5 aq rl rs2 rs1 rd
    unfold encodeA decodeA decodeOp2f; dsimp only
    rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
        h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2,
        Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5,
        bool_toNat_beq_one, bool_toNat_beq_one]
    rfl
  | amoor_d rd rs1 rs2 aq rl =>
    have h := extract_encAmo 0x08#5 aq rl rs2 rs1 rd
    unfold encodeA decodeA decodeOp2f; dsimp only
    rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
        h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2,
        Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5,
        bool_toNat_beq_one, bool_toNat_beq_one]
    rfl
  | amoxor_d rd rs1 rs2 aq rl =>
    have h := extract_encAmo 0x04#5 aq rl rs2 rs1 rd
    unfold encodeA decodeA decodeOp2f; dsimp only
    rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
        h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2,
        Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5,
        bool_toNat_beq_one, bool_toNat_beq_one]
    rfl
  | amominu_d rd rs1 rs2 aq rl =>
    have h := extract_encAmo 0x18#5 aq rl rs2 rs1 rd
    unfold encodeA decodeA decodeOp2f; dsimp only
    rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
        h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2,
        Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5,
        bool_toNat_beq_one, bool_toNat_beq_one]
    rfl
  | amomaxu_d rd rs1 rs2 aq rl =>
    have h := extract_encAmo 0x1c#5 aq rl rs2 rs1 rd
    unfold encodeA decodeA decodeOp2f; dsimp only
    rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
        h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2,
        Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5,
        bool_toNat_beq_one, bool_toNat_beq_one]
    rfl
  | fence pred succ =>
    have h := extract_encFence pred succ
    unfold encodeA decodeA; dsimp only
    rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2]
    rfl
  | fence_tso =>
    rfl
  | seed rd =>
    have h := extract_encSeed rd
    unfold encodeA decodeA; dsimp only
    rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, Reg.ofBitVec5_toBitVec5]
    rfl

private theorem nat_reassemble_Amo (n : Nat) (h : n < 2 ^ 32) :
    (n / 1 % 128 +
     n / 128 % 32 * 128 +
     n / 4096 % 8 * 4096 +
     n / 32768 % 32 * 32768 +
     n / 1048576 % 32 * 1048576 +
     (n / 33554432 % 2 + n / 67108864 % 2 * 2 + n / 134217728 % 32 * 4) * 33554432) % 2 ^ 32 = n := by
  have s7 := nat_div_mod_lt n 134217728 32 (by omega)
  have s6 := nat_split_step n 67108864 2
  have s5 := nat_split_step n 33554432 2
  have s4 := nat_split_step n 1048576 32
  have s3 := nat_split_step n 32768 32
  have s2 := nat_split_step n 4096 8
  have s1 := nat_split_step n 128 32
  have s0 : n / 1 % 128 + n / 128 * 128 = n := by
    rw [Nat.div_one, Nat.mul_comm, Nat.add_comm]
    exact Nat.div_add_mod n 128
  have hsum :
      n / 1 % 128 + n / 128 % 32 * 128 + n / 4096 % 8 * 4096 +
      n / 32768 % 32 * 32768 + n / 1048576 % 32 * 1048576 +
      (n / 33554432 % 2 + n / 67108864 % 2 * 2 + n / 134217728 % 32 * 4) * 33554432 = n := by
    rw [s7]
    calc
      n / 1 % 128 + n / 128 % 32 * 128 + n / 4096 % 8 * 4096 +
          n / 32768 % 32 * 32768 + n / 1048576 % 32 * 1048576 +
          (n / 33554432 % 2 + n / 67108864 % 2 * 2 + n / 134217728 * 4) * 33554432
        = n / 1 % 128 + n / 128 % 32 * 128 + n / 4096 % 8 * 4096 +
          n / 32768 % 32 * 32768 + n / 1048576 % 32 * 1048576 +
          (n / 33554432 % 2 + (n / 67108864 % 2 + n / (67108864 * 2) * 2) * 2) * 33554432 := by omega
      _ = n / 1 % 128 + n / 128 % 32 * 128 + n / 4096 % 8 * 4096 +
          n / 32768 % 32 * 32768 + n / 1048576 % 32 * 1048576 +
          (n / 33554432 % 2 + n / (33554432 * 2) * 2) * 33554432 := by rw [s6]
      _ = n / 1 % 128 + n / 128 % 32 * 128 + n / 4096 % 8 * 4096 +
          n / 32768 % 32 * 32768 +
          (n / 1048576 % 32 + n / (1048576 * 32) * 32) * 1048576 := by rw [s5]; omega
      _ = n / 1 % 128 + n / 128 % 32 * 128 + n / 4096 % 8 * 4096 +
          (n / 32768 % 32 + n / (32768 * 32) * 32) * 32768 := by rw [s4]; omega
      _ = n / 1 % 128 + n / 128 % 32 * 128 +
          (n / 4096 % 8 + n / (4096 * 8) * 8) * 4096 := by rw [s3]; omega
      _ = n / 1 % 128 + (n / 128 % 32 + n / (128 * 32) * 32) * 128 := by rw [s2]; omega
      _ = n := by rw [s1]; exact s0
  rw [hsum, Nat.mod_eq_of_lt h]

private theorem reconstruct_encAmo (w : InstWord) (f5 : BitVec 5) (rs2 : Reg)
    (hop : (w.extractLsb' 0 7).toNat = 0x2f)
    (hf3 : (w.extractLsb' 12 3).toNat = 0x3)
    (hrs2 : (Reg.toBitVec5 rs2).toNat = (w.extractLsb' 20 5).toNat)
    (hf5 : (w.extractLsb' 27 5).toNat = f5.toNat) :
    encAmo f5 ((w.extractLsb' 26 1).toNat == 1) ((w.extractLsb' 25 1).toNat == 1)
      rs2 (Reg.ofBitVec5 (w.extractLsb' 15 5)) (Reg.ofBitVec5 (w.extractLsb' 7 5)) = w := by
  apply BitVec.eq_of_toNat_eq
  unfold encAmo encR
  have hop2f : (0x2f#7 : BitVec 7).toNat = 0x2f := rfl
  have hf3_3 : (0x3#3 : BitVec 3).toNat = 0x3 := rfl
  rw [BitVec.toNat_ofNat, packAmoF7_toNat, Reg.toBitVec5_ofBitVec5, Reg.toBitVec5_ofBitVec5,
      hrs2, hop2f, hf3_3,
      bit1_nat_eq_ite (w.extractLsb' 25 1).isLt,
      bit1_nat_eq_ite2 (w.extractLsb' 26 1).isLt]
  have hpad :
      0x2f + (w.extractLsb' 7 5).toNat * 128 + 0x3 * 4096 +
      (w.extractLsb' 15 5).toNat * 32768 + (w.extractLsb' 20 5).toNat * 1048576 +
      ((w.extractLsb' 25 1).toNat + (w.extractLsb' 26 1).toNat * 2 + f5.toNat * 4) * 33554432 =
      (w.extractLsb' 0 7).toNat + (w.extractLsb' 7 5).toNat * 128 +
      (w.extractLsb' 12 3).toNat * 4096 + (w.extractLsb' 15 5).toNat * 32768 +
      (w.extractLsb' 20 5).toNat * 1048576 +
      ((w.extractLsb' 25 1).toNat + (w.extractLsb' 26 1).toNat * 2 +
       (w.extractLsb' 27 5).toNat * 4) * 33554432 := by
    rw [hop, hf3, hf5]
  rw [hpad]
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  exact nat_reassemble_Amo w.toNat w.isLt

private theorem reconstruct_encFence (w : InstWord)
    (hop : (w.extractLsb' 0 7).toNat = 0x0f)
    (hrd : (w.extractLsb' 7 5).toNat = 0)
    (hf3 : (w.extractLsb' 12 3).toNat = 0)
    (hrs1 : (w.extractLsb' 15 5).toNat = 0)
    (hfm : (w.extractLsb' 28 4).toNat = 0) :
    encFence (w.extractLsb' 24 4) (w.extractLsb' 20 4) = w := by
  apply BitVec.eq_of_toNat_eq
  unfold encFence
  rw [BitVec.toNat_ofNat]
  have hpad :
      0x0f + (w.extractLsb' 20 4).toNat * 1048576 + (w.extractLsb' 24 4).toNat * 16777216 =
      (w.extractLsb' 0 7).toNat + (w.extractLsb' 7 5).toNat * 128 +
      (w.extractLsb' 12 3).toNat * 4096 + (w.extractLsb' 15 5).toNat * 32768 +
      (w.extractLsb' 20 4).toNat * 1048576 + (w.extractLsb' 24 4).toNat * 16777216 +
      (w.extractLsb' 28 4).toNat * 268435456 := by
    rw [hop, hrd, hf3, hrs1, hfm]; omega
  rw [hpad]
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have hw := w.isLt
  have s6 := nat_div_mod_lt w.toNat 268435456 16 (by omega)
  have s5 := nat_split_step w.toNat 16777216 16
  have s4 := nat_split_step w.toNat 1048576 16
  have s3 := nat_split_step w.toNat 32768 32
  have s2 := nat_split_step w.toNat 4096 8
  have s1 := nat_split_step w.toNat 128 32
  have s0 : w.toNat / 1 % 128 + w.toNat / 128 * 128 = w.toNat := by
    rw [Nat.div_one, Nat.mul_comm, Nat.add_comm]
    exact Nat.div_add_mod w.toNat 128
  have hsum :
      w.toNat / 1 % 128 + w.toNat / 128 % 32 * 128 + w.toNat / 4096 % 8 * 4096 +
      w.toNat / 32768 % 32 * 32768 + w.toNat / 1048576 % 16 * 1048576 +
      w.toNat / 16777216 % 16 * 16777216 + w.toNat / 268435456 % 16 * 268435456 = w.toNat := by
    rw [s6]
    calc
      w.toNat / 1 % 128 + w.toNat / 128 % 32 * 128 + w.toNat / 4096 % 8 * 4096 +
          w.toNat / 32768 % 32 * 32768 + w.toNat / 1048576 % 16 * 1048576 +
          w.toNat / 16777216 % 16 * 16777216 + w.toNat / 268435456 * 268435456
        = w.toNat / 1 % 128 + w.toNat / 128 % 32 * 128 + w.toNat / 4096 % 8 * 4096 +
          w.toNat / 32768 % 32 * 32768 + w.toNat / 1048576 % 16 * 1048576 +
          (w.toNat / 16777216 % 16 + w.toNat / (16777216 * 16) * 16) * 16777216 := by omega
      _ = w.toNat / 1 % 128 + w.toNat / 128 % 32 * 128 + w.toNat / 4096 % 8 * 4096 +
          w.toNat / 32768 % 32 * 32768 +
          (w.toNat / 1048576 % 16 + w.toNat / (1048576 * 16) * 16) * 1048576 := by rw [s5]; omega
      _ = w.toNat / 1 % 128 + w.toNat / 128 % 32 * 128 + w.toNat / 4096 % 8 * 4096 +
          (w.toNat / 32768 % 32 + w.toNat / (32768 * 32) * 32) * 32768 := by rw [s4]; omega
      _ = w.toNat / 1 % 128 + w.toNat / 128 % 32 * 128 +
          (w.toNat / 4096 % 8 + w.toNat / (4096 * 8) * 8) * 4096 := by rw [s3]; omega
      _ = w.toNat / 1 % 128 + (w.toNat / 128 % 32 + w.toNat / (128 * 32) * 32) * 128 := by
          rw [s2]; omega
      _ = w.toNat := by rw [s1]; exact s0
  rw [hsum, Nat.mod_eq_of_lt hw]

private theorem reconstruct_encFenceTso (w : InstWord)
    (hop : (w.extractLsb' 0 7).toNat = 0x0f)
    (hrd : (w.extractLsb' 7 5).toNat = 0)
    (hf3 : (w.extractLsb' 12 3).toNat = 0)
    (hrs1 : (w.extractLsb' 15 5).toNat = 0)
    (hpred : (w.extractLsb' 24 4).toNat = 0x3)
    (hsucc : (w.extractLsb' 20 4).toNat = 0x3)
    (hfm : (w.extractLsb' 28 4).toNat = 0x8) :
    encFenceTso = w := by
  apply BitVec.eq_of_toNat_eq
  have henc : encFenceTso.toNat =
      (0x0f + 0x3 * 1048576 + 0x3 * 16777216 + 0x8 * 268435456) % 2 ^ 32 := rfl
  rw [henc]
  have hpad :
      0x0f + 0x3 * 1048576 + 0x3 * 16777216 + 0x8 * 268435456 =
      (w.extractLsb' 0 7).toNat + (w.extractLsb' 7 5).toNat * 128 +
      (w.extractLsb' 12 3).toNat * 4096 + (w.extractLsb' 15 5).toNat * 32768 +
      (w.extractLsb' 20 4).toNat * 1048576 + (w.extractLsb' 24 4).toNat * 16777216 +
      (w.extractLsb' 28 4).toNat * 268435456 := by
    rw [hop, hrd, hf3, hrs1, hsucc, hpred, hfm]
  rw [hpad]
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have hw := w.isLt
  have s6 := nat_div_mod_lt w.toNat 268435456 16 (by omega)
  have s5 := nat_split_step w.toNat 16777216 16
  have s4 := nat_split_step w.toNat 1048576 16
  have s3 := nat_split_step w.toNat 32768 32
  have s2 := nat_split_step w.toNat 4096 8
  have s1 := nat_split_step w.toNat 128 32
  have s0 : w.toNat / 1 % 128 + w.toNat / 128 * 128 = w.toNat := by
    rw [Nat.div_one, Nat.mul_comm, Nat.add_comm]
    exact Nat.div_add_mod w.toNat 128
  have hsum :
      w.toNat / 1 % 128 + w.toNat / 128 % 32 * 128 + w.toNat / 4096 % 8 * 4096 +
      w.toNat / 32768 % 32 * 32768 + w.toNat / 1048576 % 16 * 1048576 +
      w.toNat / 16777216 % 16 * 16777216 + w.toNat / 268435456 % 16 * 268435456 = w.toNat := by
    rw [s6]
    calc
      w.toNat / 1 % 128 + w.toNat / 128 % 32 * 128 + w.toNat / 4096 % 8 * 4096 +
          w.toNat / 32768 % 32 * 32768 + w.toNat / 1048576 % 16 * 1048576 +
          w.toNat / 16777216 % 16 * 16777216 + w.toNat / 268435456 * 268435456
        = w.toNat / 1 % 128 + w.toNat / 128 % 32 * 128 + w.toNat / 4096 % 8 * 4096 +
          w.toNat / 32768 % 32 * 32768 + w.toNat / 1048576 % 16 * 1048576 +
          (w.toNat / 16777216 % 16 + w.toNat / (16777216 * 16) * 16) * 16777216 := by omega
      _ = w.toNat / 1 % 128 + w.toNat / 128 % 32 * 128 + w.toNat / 4096 % 8 * 4096 +
          w.toNat / 32768 % 32 * 32768 +
          (w.toNat / 1048576 % 16 + w.toNat / (1048576 * 16) * 16) * 1048576 := by rw [s5]; omega
      _ = w.toNat / 1 % 128 + w.toNat / 128 % 32 * 128 + w.toNat / 4096 % 8 * 4096 +
          (w.toNat / 32768 % 32 + w.toNat / (32768 * 32) * 32) * 32768 := by rw [s4]; omega
      _ = w.toNat / 1 % 128 + w.toNat / 128 % 32 * 128 +
          (w.toNat / 4096 % 8 + w.toNat / (4096 * 8) * 8) * 4096 := by rw [s3]; omega
      _ = w.toNat / 1 % 128 + (w.toNat / 128 % 32 + w.toNat / (128 * 32) * 32) * 128 := by
          rw [s2]; omega
      _ = w.toNat := by rw [s1]; exact s0
  rw [hsum, Nat.mod_eq_of_lt hw]

private theorem reconstruct_encSeed (w : InstWord)
    (hop : (w.extractLsb' 0 7).toNat = 0x73)
    (hf3 : (w.extractLsb' 12 3).toNat = 0x1)
    (hrs1 : (w.extractLsb' 15 5).toNat = 0)
    (hcsr : (w.extractLsb' 20 12).toNat = 0x015) :
    encSeed (Reg.ofBitVec5 (w.extractLsb' 7 5)) = w := by
  apply BitVec.eq_of_toNat_eq
  unfold encSeed encI
  have hop73 : (0x73#7 : BitVec 7).toNat = 0x73 := rfl
  have hf3_1 : (0x1#3 : BitVec 3).toNat = 0x1 := rfl
  have hx0_0 : (Reg.toBitVec5 .x0).toNat = 0 := rfl
  have hcsr15 : (0x015#12 : BitVec 12).toNat = 0x015 := rfl
  rw [BitVec.toNat_ofNat, Reg.toBitVec5_ofBitVec5, hop73, hf3_1, hx0_0, hcsr15]
  have hpad :
      0x73 + (w.extractLsb' 7 5).toNat * 128 +
      0x1 * 4096 + 0 * 32768 + 0x015 * 1048576 =
      (w.extractLsb' 0 7).toNat + (w.extractLsb' 7 5).toNat * 128 +
      (w.extractLsb' 12 3).toNat * 4096 + (w.extractLsb' 15 5).toNat * 32768 +
      (w.extractLsb' 20 12).toNat * 1048576 := by
    rw [hop, hf3, hrs1, hcsr]
  rw [hpad]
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

private theorem encodeA_decodeOp2f {w : InstWord} {i : AInstr}
    (hop : (w.extractLsb' 0 7).toNat = 0x2f) (h : decodeOp2f w = some i) :
    encodeA i = w := by
  revert h
  unfold decodeOp2f; dsimp only
  apply of_ite_nat (fun hf3 => by
    apply of_ite_nat (fun hf5 => by
      apply of_ite_nat (fun hrs2 h => by
        cases h
        exact reconstruct_encAmo w 0x02#5 .x0 hop hf3 (by change 0 = _; exact hrs2.symm) hf5)
      intro h; cases h)
    apply of_ite_nat (fun hf5 h => by
      cases h; exact reconstruct_encAmo w 0x03#5 _ hop hf3 (by rw [Reg.toBitVec5_ofBitVec5]) hf5)
    apply of_ite_nat (fun hf5 h => by
      cases h; exact reconstruct_encAmo w 0x01#5 _ hop hf3 (by rw [Reg.toBitVec5_ofBitVec5]) hf5)
    apply of_ite_nat (fun hf5 h => by
      cases h; exact reconstruct_encAmo w 0x00#5 _ hop hf3 (by rw [Reg.toBitVec5_ofBitVec5]) hf5)
    apply of_ite_nat (fun hf5 h => by
      cases h; exact reconstruct_encAmo w 0x0c#5 _ hop hf3 (by rw [Reg.toBitVec5_ofBitVec5]) hf5)
    apply of_ite_nat (fun hf5 h => by
      cases h; exact reconstruct_encAmo w 0x08#5 _ hop hf3 (by rw [Reg.toBitVec5_ofBitVec5]) hf5)
    apply of_ite_nat (fun hf5 h => by
      cases h; exact reconstruct_encAmo w 0x04#5 _ hop hf3 (by rw [Reg.toBitVec5_ofBitVec5]) hf5)
    apply of_ite_nat (fun hf5 h => by
      cases h; exact reconstruct_encAmo w 0x18#5 _ hop hf3 (by rw [Reg.toBitVec5_ofBitVec5]) hf5)
    apply of_ite_nat (fun hf5 h => by
      cases h; exact reconstruct_encAmo w 0x1c#5 _ hop hf3 (by rw [Reg.toBitVec5_ofBitVec5]) hf5)
    intro h; cases h)
  intro h; cases h

/-- Converse round-trip theorem: every 32-bit machine word accepted by `decodeA`
    re-encodes bit-for-bit identically, proving `decodeA` has zero reserved or
    ignored bit holes. -/
theorem encodeA_decodeA (w : InstWord) (i : AInstr) (h : decodeA w = some i) :
    encodeA i = w := by
  revert h
  unfold decodeA; dsimp only
  apply of_ite_nat (fun hop h => encodeA_decodeOp2f hop h)
  apply of_ite_nat (fun hop => by
    apply of_ite_nat (fun hrd => by
      apply of_ite_nat (fun hf3 => by
        apply of_ite_nat (fun hrs1 => by
          apply of_ite_nat (fun hfm h => by
            cases h; exact reconstruct_encFence w hop hrd hf3 hrs1 hfm)
          apply of_ite_nat (fun hfm => by
            apply of_ite_nat (fun hpred => by
              apply of_ite_nat (fun hsucc h => by
                cases h; exact reconstruct_encFenceTso w hop hrd hf3 hrs1 hpred hsucc hfm)
              intro h; cases h)
            intro h; cases h)
          intro h; cases h)
        intro h; cases h)
      intro h; cases h)
    intro h; cases h)
  apply of_ite_nat (fun hop => by
    apply of_ite_nat (fun hf3 => by
      apply of_ite_nat (fun hrs1 => by
        apply of_ite_nat (fun hcsr h => by
          cases h; exact reconstruct_encSeed w hop hf3 hrs1 hcsr)
        intro h; cases h)
      intro h; cases h)
    intro h; cases h)
  intro h; cases h

private theorem decode_none_of_op2f {w : InstWord} (hop : (w.extractLsb' 0 7).toNat = 0x2f) :
    Rv64.decode w = none := by
  unfold Rv64.decode; dsimp only; rw [hop]; rfl

private theorem decode_none_of_op0f {w : InstWord} (hop : (w.extractLsb' 0 7).toNat = 0x0f) :
    Rv64.decode w = none := by
  unfold Rv64.decode; dsimp only; rw [hop]; rfl

private theorem decode_none_of_op73 {w : InstWord} (hop : (w.extractLsb' 0 7).toNat = 0x73) :
    Rv64.decode w = none := by
  unfold Rv64.decode; dsimp only; rw [hop]; rfl

/-- Strict disjointness: any 32-bit machine word accepted by `decodeA` is rejected
    by base `Rv64.decode`. -/
theorem decode_none_of_decodeA_some {w : InstWord} {i : AInstr}
    (h : decodeA w = some i) : Rv64.decode w = none := by
  revert h
  unfold decodeA; dsimp only
  apply of_ite_nat_none (fun hop _ => decode_none_of_op2f hop)
  apply of_ite_nat_none (fun hop _ => decode_none_of_op0f hop)
  apply of_ite_nat_none (fun hop _ => decode_none_of_op73 hop)
  intro h; cases h

/-- Corollary: no encoded `AInstr` decodes as a base `Rv64.Instr`. -/
theorem decode_encodeA_none (i : AInstr) : Rv64.decode (encodeA i) = none :=
  decode_none_of_decodeA_some (decodeA_encodeA i)

/-- Symmetric disjointness: any 32-bit machine word accepted by base `Rv64.decode`
    is rejected by `decodeA`. -/
theorem decodeA_none_of_decode_some {w : InstWord} {i : Instr}
    (h : Rv64.decode w = some i) : decodeA w = none := by
  cases ha : decodeA w with
  | none => rfl
  | some ai =>
    have hnone := decode_none_of_decodeA_some ha
    rw [hnone] at h
    cases h

/-! ## Reservation-Set & Entropy-Tape Architectural State (`AState`) -/

/-- Architectural state for RV64IM + A + FENCE / FENCE.TSO + Zkr (`SEED`).
    `lrReservation` tracks the single-hart load-reserved doubleword address;
    `entropyTape`, `seedOpstTape`, and `entropyIdx` provide a pure deterministic
    entropy source with explicit Zkr `OPST` (`bist`/`wait`/`es16`/`dead`) status modeling. -/
structure AState where
  base          : MachineState
  lrReservation : Option Word    := none
  entropyTape   : Nat → Word     := fun _ => 0#64
  seedOpstTape  : Nat → SeedOpst := fun _ => .es16
  entropyIdx    : Nat            := 0

def AState.addCost (s : AState) (c : CostVec) : AState :=
  { s with base := s.base.addCost c }

@[simp] theorem AState.cost_addCost (s : AState) (c : CostVec) :
    (s.addCost c).base.cost = s.base.cost + c := rfl
@[simp] theorem AState.code_addCost (s : AState) (c : CostVec) :
    (s.addCost c).base.code = s.base.code := rfl

/-! ## Zkr `SEED` Word Formatting & `SeedOpst` Properties -/

/-- Format a raw entropy-tape word into an architectural RISC-V Zkr `seed` CSR result
    with `OPST = ES16 (0b10)` in bits `[31:30]` and 16 bits of entropy in bits `[15:0]`.
    Upper bits `[63:32]` honor bit 32 of `raw` (zero-extended per RV64 Zkr spec when
    `raw.getLsbD 32 = false`, sign-extended from bit 31 matching Debian `qemu-riscv64` 8.2.2
    when `raw.getLsbD 32 = true`), so proofs universally quantified over `entropyTape` are
    sound across both QEMU 8.2.2 and spec-compliant RV64 silicon without masking. -/
def formatSeedES16 (raw : Word) : Word :=
  formatSeedWord .es16 raw

private theorem formatSeedWord_lo32_bit (opst : SeedOpst) (raw : Word) (k : Nat) (hk : k < 32) :
    (formatSeedWord opst raw).getLsbD k =
      (match opst with
       | .bist => 0x00000000#32
       | .wait => 0x40000000#32
       | .es16 => 0x80000000#32 ||| BitVec.zeroExtend 32 (raw.extractLsb' 0 16)
       | .dead => 0xc0000000#32).getLsbD k := by
  unfold formatSeedWord
  cases raw.getLsbD 32 with
  | true =>
    simp only [↓reduceIte, BitVec.getLsbD_signExtend, hk, show k < 64 by omega, decide_true, Bool.true_and]
    rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
      show k < 64 by omega, decide_true, Bool.true_and]
    rfl

private theorem bitvec32_hi16_getLsbD_false (w : BitVec 32) (hlo : w.extractLsb' 0 16 = 0#16)
    (i : Nat) (hi : i < 16) : w.getLsbD i = false := by
  have hb := congrArg (fun x : BitVec 16 => x.getLsbD i) hlo
  simpa [BitVec.getLsbD_extractLsb', hi] using hb

/-- `formatSeedWord` always places `opst.toBitVec2` in bits `[31:30]`. -/
theorem formatSeedWord_opst (opst : SeedOpst) (raw : Word) :
    (formatSeedWord opst raw).extractLsb' 30 2 = opst.toBitVec2 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_extractLsb']
  simp only [hi, decide_true, Bool.true_and]
  rw [formatSeedWord_lo32_bit opst raw (30 + i) (by omega)]
  cases opst with
  | bist =>
    dsimp only; match i with | 0 => rfl | 1 => rfl | _ + 2 => omega
  | wait =>
    dsimp only; match i with | 0 => rfl | 1 => rfl | _ + 2 => omega
  | dead =>
    dsimp only; match i with | 0 => rfl | 1 => rfl | _ + 2 => omega
  | es16 =>
    dsimp only
    simp only [SeedOpst.toBitVec2, BitVec.getLsbD_or, BitVec.zeroExtend, BitVec.getLsbD_setWidth]
    match i with
    | 0 => simp
    | 1 => simp
    | _ + 2 => omega

/-- `formatSeedES16` always reports `OPST = 0b10` (`ES16`) in bits `[31:30]`. -/
theorem formatSeedES16_opst (raw : Word) :
    (formatSeedES16 raw).extractLsb' 30 2 = 2#2 :=
  formatSeedWord_opst .es16 raw

/-- Bits `[31:30] == 2#2` holds iff `opst = .es16`, forcing verified Zkr consumers
    quantified over arbitrary `seedOpstTape`s to check `OPST` before consuming entropy. -/
theorem formatSeedWord_opst_eq_es16_iff (opst : SeedOpst) (raw : Word) :
    (formatSeedWord opst raw).extractLsb' 30 2 = 2#2 ↔ opst = .es16 := by
  rw [formatSeedWord_opst]
  cases opst <;> decide

/-- Whenever `opst ≠ .es16` (`bist`, `wait`, or `dead`), bits `[15:0]` are strictly zero
    (no entropy is returned). -/
theorem formatSeedWord_non_es16_zero_entropy (opst : SeedOpst) (raw : Word)
    (hne : opst ≠ .es16) :
    (formatSeedWord opst raw).extractLsb' 0 16 = 0#16 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_extractLsb']
  simp only [hi, decide_true, Bool.true_and, Nat.zero_add]
  rw [formatSeedWord_lo32_bit opst raw i (by omega)]
  cases opst with
  | es16 => exact absurd rfl hne
  | bist => simp
  | wait =>
    dsimp only
    rw [bitvec32_hi16_getLsbD_false 0x40000000#32 rfl i hi]; simp
  | dead =>
    dsimp only
    rw [bitvec32_hi16_getLsbD_false 0xc0000000#32 rfl i hi]; simp

/-- `formatSeedES16` preserves the low 16 entropy bits verbatim regardless of whether
    bit 32 selects spec zero-extension or QEMU 8.2.2 sign-extension. -/
theorem formatSeedES16_entropy (raw : Word) :
    (formatSeedES16 raw).extractLsb' 0 16 = raw.extractLsb' 0 16 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
  simp only [hi, decide_true, Bool.true_and, Nat.zero_add]
  unfold formatSeedES16
  rw [formatSeedWord_lo32_bit .es16 raw i (by omega)]
  dsimp only
  simp only [BitVec.getLsbD_or, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb',
    hi, show i < 32 by omega, decide_true, Bool.true_and, Nat.zero_add]
  rw [bitvec32_hi16_getLsbD_false 0x80000000#32 rfl i hi]
  rfl

/-- When `raw.getLsbD 32 = false`, `formatSeedWord` zero-extends bits `[63:32]` per the
    official RV64 Zkr specification. -/
theorem formatSeedWord_upper32_spec (opst : SeedOpst) (raw : Word)
    (hspec : raw.getLsbD 32 = false) :
    (formatSeedWord opst raw).extractLsb' 32 32 = 0#32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [formatSeedWord, hspec, Bool.false_eq_true, ↓reduceIte,
    BitVec.getLsbD_extractLsb', BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_zero]
  have hlt64 : 32 + i < 64 := by omega
  simp only [hi, hlt64, decide_true, Bool.true_and]
  let lo32 : BitVec 32 :=
    match opst with
    | .bist => 0x00000000#32
    | .wait => 0x40000000#32
    | .es16 => 0x80000000#32 ||| BitVec.setWidth 32 (raw.extractLsb' 0 16)
    | .dead => 0xc0000000#32
  change lo32.toNat.testBit (32 + i) = false
  have hlt : lo32.toNat < 2 ^ (32 + i) :=
    Nat.lt_of_lt_of_le lo32.isLt (Nat.pow_le_pow_right (by decide) (by omega))
  exact Nat.testBit_lt_two_pow hlt

/-- When `raw.getLsbD 32 = true`, `formatSeedWord` sign-extends bit 31 into bits `[63:32]`
    (`0xffffffff` for `es16`/`dead`, `0x00000000` for `bist`/`wait`), matching Debian
    `qemu-riscv64` 8.2.2 bit-for-bit across all 64 bits. -/
theorem formatSeedWord_upper32_qemu_sext (opst : SeedOpst) (raw : Word)
    (hqemu : raw.getLsbD 32 = true) :
    (formatSeedWord opst raw).extractLsb' 32 32 =
      match opst with
      | .bist | .wait => 0x00000000#32
      | .es16 | .dead => 0xffffffff#32 := by
  have hallOnes : ∀ i : Nat, i < 32 → (0xffffffff#32 : BitVec 32).getLsbD i = true := by
    intro i hi
    have hEq : (0xffffffff#32 : BitVec 32) = BitVec.allOnes 32 := rfl
    rw [hEq, BitVec.getLsbD_allOnes, decide_eq_true hi]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [formatSeedWord, hqemu, ↓reduceIte,
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_signExtend, hi, decide_true, Bool.true_and]
  have hlt64 : 32 + i < 64 := by omega
  have hge32 : ¬ (32 + i < 32) := by omega
  simp only [hlt64, decide_true, hge32, ↓reduceIte, Bool.true_and]
  cases opst with
  | bist => simp
  | wait =>
    have hmsb : (0x40000000#32 : BitVec 32).msb = false := rfl
    simp [hmsb]
  | dead =>
    have hmsb : (0xc0000000#32 : BitVec 32).msb = true := rfl
    rw [hmsb, hallOnes i hi]
  | es16 =>
    have hmsb : (0x80000000#32 ||| BitVec.zeroExtend 32 (raw.extractLsb' 0 16)).msb = true := by
      simp [BitVec.msb_eq_getLsbD_last]
    rw [hmsb, hallOnes i hi]

/-! ## Execution Semantics & Conservative Extension Step -/

/-- Execute a single decoded `AInstr` (without modifying `cost`). -/
def execA (s : AState) (i : AInstr) : Option AState :=
  let pc4 := s.base.pc + 4#64
  match i with
  | .lr_d rd rs1 _aq _rl =>
    let addr := s.base.getReg rs1
    if isValidAlignedAddrIn s.base.ramEnd addr 8 then
      let val := readDword s.base.mem addr
      some { s with
        base := (s.base.setReg rd val).setPC pc4
        lrReservation := some addr }
    else none
  | .sc_d rd rs1 rs2 _aq _rl =>
    let addr := s.base.getReg rs1
    if isValidAlignedAddrIn s.base.ramEnd addr 8 then
      if s.lrReservation == some addr then
        let mem' := writeDword s.base.mem addr (s.base.getReg rs2)
        some { s with
          base := ((s.base.setMem mem').setReg rd 0#64).setPC pc4
          lrReservation := none }
      else
        some { s with
          base := (s.base.setReg rd 1#64).setPC pc4
          lrReservation := none }
    else none
  | .amoswap_d rd rs1 rs2 _aq _rl =>
    let addr := s.base.getReg rs1
    let src := s.base.getReg rs2
    if isValidAlignedAddrIn s.base.ramEnd addr 8 then
      let old := readDword s.base.mem addr
      let mem' := writeDword s.base.mem addr src
      some { s with
        base := ((s.base.setMem mem').setReg rd old).setPC pc4
        lrReservation := none }
    else none
  | .amoadd_d rd rs1 rs2 _aq _rl =>
    let addr := s.base.getReg rs1
    let src := s.base.getReg rs2
    if isValidAlignedAddrIn s.base.ramEnd addr 8 then
      let old := readDword s.base.mem addr
      let mem' := writeDword s.base.mem addr (old + src)
      some { s with
        base := ((s.base.setMem mem').setReg rd old).setPC pc4
        lrReservation := none }
    else none
  | .amoand_d rd rs1 rs2 _aq _rl =>
    let addr := s.base.getReg rs1
    let src := s.base.getReg rs2
    if isValidAlignedAddrIn s.base.ramEnd addr 8 then
      let old := readDword s.base.mem addr
      let mem' := writeDword s.base.mem addr (old &&& src)
      some { s with
        base := ((s.base.setMem mem').setReg rd old).setPC pc4
        lrReservation := none }
    else none
  | .amoor_d rd rs1 rs2 _aq _rl =>
    let addr := s.base.getReg rs1
    let src := s.base.getReg rs2
    if isValidAlignedAddrIn s.base.ramEnd addr 8 then
      let old := readDword s.base.mem addr
      let mem' := writeDword s.base.mem addr (old ||| src)
      some { s with
        base := ((s.base.setMem mem').setReg rd old).setPC pc4
        lrReservation := none }
    else none
  | .amoxor_d rd rs1 rs2 _aq _rl =>
    let addr := s.base.getReg rs1
    let src := s.base.getReg rs2
    if isValidAlignedAddrIn s.base.ramEnd addr 8 then
      let old := readDword s.base.mem addr
      let mem' := writeDword s.base.mem addr (old ^^^ src)
      some { s with
        base := ((s.base.setMem mem').setReg rd old).setPC pc4
        lrReservation := none }
    else none
  | .amominu_d rd rs1 rs2 _aq _rl =>
    let addr := s.base.getReg rs1
    let src := s.base.getReg rs2
    if isValidAlignedAddrIn s.base.ramEnd addr 8 then
      let old := readDword s.base.mem addr
      let nextVal := if BitVec.ult old src then old else src
      let mem' := writeDword s.base.mem addr nextVal
      some { s with
        base := ((s.base.setMem mem').setReg rd old).setPC pc4
        lrReservation := none }
    else none
  | .amomaxu_d rd rs1 rs2 _aq _rl =>
    let addr := s.base.getReg rs1
    let src := s.base.getReg rs2
    if isValidAlignedAddrIn s.base.ramEnd addr 8 then
      let old := readDword s.base.mem addr
      let nextVal := if BitVec.ult old src then src else old
      let mem' := writeDword s.base.mem addr nextVal
      some { s with
        base := ((s.base.setMem mem').setReg rd old).setPC pc4
        lrReservation := none }
    else none
  | .fence _pred _succ =>
    some { s with base := s.base.setPC pc4, lrReservation := none }
  | .fence_tso =>
    some { s with base := s.base.setPC pc4, lrReservation := none }
  | .seed rd =>
    -- Per RISC-V Zicsr §9.1: when `rd = x0`, CSR read side-effects are suppressed
    -- (`entropyIdx` MUST NOT increment); reservation is conservatively cleared per A §8.3.
    if rd == .x0 then
      some { s with
        base := s.base.setPC pc4
        lrReservation := none }
    else
      let val := formatSeedWord (s.seedOpstTape s.entropyIdx) (s.entropyTape s.entropyIdx)
      some { s with
        base := (s.base.setReg rd val).setPC pc4
        lrReservation := none
        entropyIdx := s.entropyIdx + 1 }

/-- Base RV64IM instructions that conservatively invalidate an active `LR.D`/`SC.D`
    reservation set per RISC-V A §8.3: all loads, stores, branches, jumps, AND all
    RV64M multiply/divide/remainder instructions (`MUL*`, `DIV*`, `REM*`). -/
def invalidatesLrReservation : Instr → Bool
  | .LB .. | .LH .. | .LW .. | .LD .. | .LBU .. | .LHU .. | .LWU .. => true
  | .SB .. | .SH .. | .SW .. | .SD .. => true
  | .BEQ .. | .BNE .. | .BLT .. | .BGE .. | .BLTU .. | .BGEU .. => true
  | .JAL .. | .JALR .. => true
  | .MUL .. | .MULH .. | .MULHSU .. | .MULHU .. => true
  | .DIV .. | .DIVU .. | .REM .. | .REMU .. => true
  | .MULW .. | .DIVW .. | .DIVUW .. | .REMW .. | .REMUW .. => true
  | _ => false

/-- Single architectural step over RV64IM + A + FENCE / FENCE.TSO + Zkr.
    All non-constrained base instructions (loads, stores, branches, jumps) as well as
    `FENCE`, `FENCE.TSO`, `SEED`, `SC.D`, and `AMO*.D` conservatively invalidate any
    active `lrReservation` per RISC-V A §8.3. -/
def stepWithA (s : AState) : Option AState :=
  match s.base.code s.base.pc with
  | none => none
  | some word =>
    match Rv64.decode word with
    | some instr =>
      match execInstr s.base instr with
      | none => none
      | some b' =>
        some { s with
          base := b'.addCost (instrCost instr)
          lrReservation := if invalidatesLrReservation instr then none else s.lrReservation }
    | none =>
      match decodeA word with
      | none => none
      | some ainstr =>
        match execA s ainstr with
        | none => none
        | some s' => some (s'.addCost (instrCostA ainstr))

/-- Execute `n` architectural steps over RV64IM + A + FENCE + Zkr. -/
def stepWithAN : Nat → AState → Option AState
  | 0, s => some s
  | n + 1, s =>
    match stepWithA s with
    | none => none
    | some s' => stepWithAN n s'

theorem execA_cost {s s' : AState} {i : AInstr} (h : execA s i = some s') :
    s'.base.cost = s.base.cost := by
  cases i with
  | lr_d rd rs1 aq rl =>
    simp only [execA] at h; split at h <;> cases h <;> simp
  | sc_d rd rs1 rs2 aq rl =>
    simp only [execA] at h
    split at h
    · split at h <;> cases h <;> simp
    · cases h
  | amoswap_d rd rs1 rs2 aq rl | amoadd_d rd rs1 rs2 aq rl | amoand_d rd rs1 rs2 aq rl
  | amoor_d rd rs1 rs2 aq rl | amoxor_d rd rs1 rs2 aq rl
  | amominu_d rd rs1 rs2 aq rl | amomaxu_d rd rs1 rs2 aq rl =>
    simp only [execA] at h; split at h <;> cases h <;> simp
  | fence pred succ | fence_tso =>
    simp only [execA] at h; cases h; simp
  | seed rd =>
    simp only [execA] at h; split at h <;> cases h <;> simp

theorem execA_code {s s' : AState} {i : AInstr} (h : execA s i = some s') :
    s'.base.code = s.base.code := by
  cases i with
  | lr_d rd rs1 aq rl =>
    simp only [execA] at h; split at h <;> cases h <;> simp
  | sc_d rd rs1 rs2 aq rl =>
    simp only [execA] at h
    split at h
    · split at h <;> cases h <;> simp
    · cases h
  | amoswap_d rd rs1 rs2 aq rl | amoadd_d rd rs1 rs2 aq rl | amoand_d rd rs1 rs2 aq rl
  | amoor_d rd rs1 rs2 aq rl | amoxor_d rd rs1 rs2 aq rl
  | amominu_d rd rs1 rs2 aq rl | amomaxu_d rd rs1 rs2 aq rl =>
    simp only [execA] at h; split at h <;> cases h <;> simp
  | fence pred succ | fence_tso =>
    simp only [execA] at h; cases h; simp
  | seed rd =>
    simp only [execA] at h; split at h <;> cases h <;> simp

theorem stepWithA_encodeA (s : AState) (i : AInstr)
    (hfetch : s.base.code s.base.pc = some (encodeA i)) :
    stepWithA s = (execA s i).map (fun s' => s'.addCost (instrCostA i)) := by
  unfold stepWithA
  rw [hfetch]
  dsimp only
  rw [decode_encodeA_none i]
  dsimp only
  rw [decodeA_encodeA i]
  dsimp only
  cases execA s i <;> rfl

theorem stepWithA_cost_total {s s' : AState} (h : stepWithA s = some s') :
    s'.base.cost.total = s.base.cost.total + 1 := by
  unfold stepWithA at h
  cases hw : s.base.code s.base.pc with
  | none => simp [hw] at h
  | some w =>
    simp only [hw] at h
    cases hd : Rv64.decode w with
    | some i =>
      simp only [hd] at h
      cases he : execInstr s.base i with
      | none => simp [he] at h
      | some b1 =>
        simp only [he, Option.some.injEq] at h
        subst h
        dsimp only
        rw [MachineState.cost_addCost, CostVec.total_add, execInstr_cost he, instrCost_total]
    | none =>
      simp only [hd] at h
      cases ha : decodeA w with
      | none => simp [ha] at h
      | some ai =>
        simp only [ha] at h
        cases he : execA s ai with
        | none => simp [he] at h
        | some s1 =>
          simp only [he, Option.some.injEq] at h
          subst h
          rw [AState.cost_addCost, CostVec.total_add, execA_cost he, instrCostA_total]

theorem stepWithA_cost_le {s s' : AState} (h : stepWithA s = some s') :
    s.base.cost.le s'.base.cost := by
  unfold stepWithA at h
  cases hw : s.base.code s.base.pc with
  | none => simp [hw] at h
  | some w =>
    simp only [hw] at h
    cases hd : Rv64.decode w with
    | some i =>
      simp only [hd] at h
      cases he : execInstr s.base i with
      | none => simp [he] at h
      | some b1 =>
        simp only [he, Option.some.injEq] at h
        subst h
        dsimp only
        rw [MachineState.cost_addCost, execInstr_cost he]
        exact CostVec.le_add_right _ _
    | none =>
      simp only [hd] at h
      cases ha : decodeA w with
      | none => simp [ha] at h
      | some ai =>
        simp only [ha] at h
        cases he : execA s ai with
        | none => simp [he] at h
        | some s1 =>
          simp only [he, Option.some.injEq] at h
          subst h
          rw [AState.cost_addCost, execA_cost he]
          exact CostVec.le_add_right _ _

theorem stepWithA_code {s s' : AState} (h : stepWithA s = some s') :
    s'.base.code = s.base.code := by
  unfold stepWithA at h
  cases hw : s.base.code s.base.pc with
  | none => simp [hw] at h
  | some w =>
    simp only [hw] at h
    cases hd : Rv64.decode w with
    | some i =>
      simp only [hd] at h
      cases he : execInstr s.base i with
      | none => simp [he] at h
      | some b1 =>
        simp only [he, Option.some.injEq] at h
        subst h
        simp [execInstr_code he]
    | none =>
      simp only [hd] at h
      cases ha : decodeA w with
      | none => simp [ha] at h
      | some ai =>
        simp only [ha] at h
        cases he : execA s ai with
        | none => simp [he] at h
        | some s1 =>
          simp only [he, Option.some.injEq] at h
          subst h
          simp [execA_code he]

/-! ## Per-Instruction Semantic Lemmas (`LR.D`/`SC.D`, `FENCE`, `SEED`) -/

theorem execA_lr_d_sets_reservation (s : AState) (rd rs1 : Reg) (aq rl : Bool)
    (haddr : isValidAlignedAddr (s.base.getReg rs1) 8 = true) :
    execA s (.lr_d rd rs1 aq rl) =
      some { s with
        base := (s.base.setReg rd (readDword s.base.mem (s.base.getReg rs1))).setPC (s.base.pc + 4#64)
        lrReservation := some (s.base.getReg rs1) } := by
  simp [execA, isValidAlignedAddr_implies_in haddr]

theorem execA_sc_d_success (s : AState) (rd rs1 rs2 : Reg) (aq rl : Bool)
    (haddr : isValidAlignedAddr (s.base.getReg rs1) 8 = true)
    (hres : s.lrReservation = some (s.base.getReg rs1)) :
    execA s (.sc_d rd rs1 rs2 aq rl) =
      some { s with
        base := ((s.base.setMem (writeDword s.base.mem (s.base.getReg rs1) (s.base.getReg rs2))).setReg rd 0#64).setPC (s.base.pc + 4#64)
        lrReservation := none } := by
  simp [execA, isValidAlignedAddr_implies_in haddr, hres]

theorem execA_sc_d_fail (s : AState) (rd rs1 rs2 : Reg) (aq rl : Bool)
    (haddr : isValidAlignedAddr (s.base.getReg rs1) 8 = true)
    (hres : s.lrReservation ≠ some (s.base.getReg rs1)) :
    execA s (.sc_d rd rs1 rs2 aq rl) =
      some { s with
        base := (s.base.setReg rd 1#64).setPC (s.base.pc + 4#64)
        lrReservation := none } := by
  have hbeq : (s.lrReservation == some (s.base.getReg rs1)) = false := by
    cases h : (s.lrReservation == some (s.base.getReg rs1))
    · rfl
    · exact absurd (beq_iff_eq.mp h) hres
  simp [execA, isValidAlignedAddr_implies_in haddr, hbeq]

theorem execA_fence_clears_reservation (s : AState) (pred succ : BitVec 4) :
    execA s (.fence pred succ) =
      some { s with base := s.base.setPC (s.base.pc + 4#64), lrReservation := none } := rfl

theorem execA_fence_tso_clears_reservation (s : AState) :
    execA s .fence_tso =
      some { s with base := s.base.setPC (s.base.pc + 4#64), lrReservation := none } := rfl

/-- Per RISC-V Zicsr §9.1: `seed x0` suppresses CSR read side-effects (`entropyIdx` is
    preserved unchanged) while advancing `pc` and conservatively clearing `lrReservation`. -/
theorem execA_seed_x0_no_side_effect (s : AState) :
    execA s (.seed .x0) =
      some { s with base := s.base.setPC (s.base.pc + 4#64), lrReservation := none } := rfl

theorem execA_seed_nonzero (s : AState) (rd : Reg) (hrd : rd ≠ .x0) :
    execA s (.seed rd) =
      some { s with
        base := (s.base.setReg rd (formatSeedWord (s.seedOpstTape s.entropyIdx) (s.entropyTape s.entropyIdx))).setPC (s.base.pc + 4#64)
        lrReservation := none
        entropyIdx := s.entropyIdx + 1 } := by
  have hne : (rd == .x0) = false := by cases rd <;> first | exact absurd rfl hrd | rfl
  simp [execA, hne]

/-! ## Relational Semantics `stepWithARel`: Spurious `SC.D` Failure & Memory-Ordering Trace -/

/-- Architectural memory-ordering operation class for RV64A atomics and `FENCE`/`FENCE.TSO`. -/
inductive MemOrderKind where
  | lr_d
  | sc_d_ok
  | sc_d_fail
  | amoswap_d
  | amoadd_d
  | amoand_d
  | amoor_d
  | amoxor_d
  | amominu_d
  | amomaxu_d
  | fence
  | fence_tso
  deriving DecidableEq, BEq, Repr

/-- Explicit memory-ordering trace event emitted by `stepWithARel`, recording
    `(aq, rl, fencePred, fenceSucc)` per RISC-V RVWMO / Chapter 8 & §2.7. -/
structure MemOrderEvent where
  kind      : MemOrderKind
  addr      : Option Word := none
  aq        : Bool        := false
  rl        : Bool        := false
  fencePred : BitVec 4    := 0#4
  fenceSucc : BitVec 4    := 0#4
  deriving DecidableEq, BEq, Repr

/-- Memory-ordering event emitted by deterministic execution of `i : AInstr` from state `s`. -/
def aInstrMemOrderEvent (s : AState) : AInstr → Option MemOrderEvent
  | .lr_d _ rs1 aq rl =>
    some { kind := .lr_d, addr := some (s.base.getReg rs1), aq := aq, rl := rl }
  | .sc_d _ rs1 _ aq rl =>
    let addr := s.base.getReg rs1
    let kind := if s.lrReservation == some addr then MemOrderKind.sc_d_ok else MemOrderKind.sc_d_fail
    some { kind := kind, addr := some addr, aq := aq, rl := rl }
  | .amoswap_d _ rs1 _ aq rl =>
    some { kind := .amoswap_d, addr := some (s.base.getReg rs1), aq := aq, rl := rl }
  | .amoadd_d _ rs1 _ aq rl =>
    some { kind := .amoadd_d, addr := some (s.base.getReg rs1), aq := aq, rl := rl }
  | .amoand_d _ rs1 _ aq rl =>
    some { kind := .amoand_d, addr := some (s.base.getReg rs1), aq := aq, rl := rl }
  | .amoor_d _ rs1 _ aq rl =>
    some { kind := .amoor_d, addr := some (s.base.getReg rs1), aq := aq, rl := rl }
  | .amoxor_d _ rs1 _ aq rl =>
    some { kind := .amoxor_d, addr := some (s.base.getReg rs1), aq := aq, rl := rl }
  | .amominu_d _ rs1 _ aq rl =>
    some { kind := .amominu_d, addr := some (s.base.getReg rs1), aq := aq, rl := rl }
  | .amomaxu_d _ rs1 _ aq rl =>
    some { kind := .amomaxu_d, addr := some (s.base.getReg rs1), aq := aq, rl := rl }
  | .fence pred succ =>
    some { kind := .fence, fencePred := pred, fenceSucc := succ }
  | .fence_tso =>
    some { kind := .fence_tso, fencePred := 0x3#4, fenceSucc := 0x3#4 }
  | .seed _ => none

/-- Relational single-step semantics for RV64IM + A + FENCE / FENCE.TSO + Zkr (closes Audit-B #4):
    - Models conservative `lrReservation := none` invalidation on non-constrained instructions;
    - Models spurious `SC.D` failure with ANY nonzero `Word` (`failCode ≠ 0#64`), even when
      a matching reservation is held, so verified `LR.D`/`SC.D` loops must branch on `rd != 0`
      and handle retries rather than assuming deterministic `SC.D` success or `rd == 1`;
    - Explicitly records `(aq, rl, fencePred, fenceSucc)` memory-ordering events (`MemOrderEvent`). -/
inductive stepWithARel : AState → AState → Option MemOrderEvent → Prop where
  | base_step {s : AState} {w : InstWord} {instr : Instr} {b' : MachineState}
      (hfetch : s.base.code s.base.pc = some w)
      (hdec : Rv64.decode w = some instr)
      (hexec : execInstr s.base instr = some b') :
      stepWithARel s
        { s with
          base := b'.addCost (instrCost instr)
          lrReservation := if invalidatesLrReservation instr then none else s.lrReservation }
        none
  | ext_step {s s1 : AState} {w : InstWord} {ai : AInstr}
      (hfetch : s.base.code s.base.pc = some w)
      (hbase : Rv64.decode w = none)
      (hdec : decodeA w = some ai)
      (hexec : execA s ai = some s1) :
      stepWithARel s (s1.addCost (instrCostA ai)) (aInstrMemOrderEvent s ai)
  | sc_d_spurious_or_nonzero_fail {s : AState} {w : InstWord} {rd rs1 rs2 : Reg} {aq rl : Bool}
      (failCode : Word)
      (hfetch : s.base.code s.base.pc = some w)
      (hbase : Rv64.decode w = none)
      (hdec : decodeA w = some (.sc_d rd rs1 rs2 aq rl))
      (haddr : isValidAlignedAddr (s.base.getReg rs1) 8 = true)
      (hnz : failCode ≠ 0#64) :
      stepWithARel s
        ({ s with
            base := (s.base.setReg rd failCode).setPC (s.base.pc + 4#64)
            lrReservation := none }.addCost (instrCostA (.sc_d rd rs1 rs2 aq rl)))
        (some { kind := .sc_d_fail, addr := some (s.base.getReg rs1), aq := aq, rl := rl })

/-- Multi-step relational execution collecting all emitted `MemOrderEvent`s in program order. -/
inductive stepWithARelN : Nat → AState → AState → List MemOrderEvent → Prop where
  | zero (s : AState) : stepWithARelN 0 s s []
  | succ {n : Nat} {s s1 s2 : AState} {ev : Option MemOrderEvent} {evs : List MemOrderEvent}
      (h1 : stepWithARel s s1 ev)
      (hrest : stepWithARelN n s1 s2 evs) :
      stepWithARelN (n + 1) s s2 (match ev with | some e => e :: evs | none => evs)

/-- Every deterministic `stepWithA` transition is a valid `stepWithARel` transition
    (refinement soundness: deterministic execution for QEMU oracle is a concrete trace
    inside the relational semantics). -/
theorem stepWithARel_of_stepWithA {s s' : AState} (h : stepWithA s = some s') :
    ∃ ev, stepWithARel s s' ev := by
  unfold stepWithA at h
  cases hw : s.base.code s.base.pc with
  | none => simp [hw] at h
  | some w =>
    simp only [hw] at h
    cases hd : Rv64.decode w with
    | some instr =>
      simp only [hd] at h
      cases he : execInstr s.base instr with
      | none => simp [he] at h
      | some b' =>
        simp only [he, Option.some.injEq] at h
        subst h
        exact ⟨none, stepWithARel.base_step hw hd he⟩
    | none =>
      simp only [hd] at h
      cases ha : decodeA w with
      | none => simp [ha] at h
      | some ai =>
        simp only [ha] at h
        cases he : execA s ai with
        | none => simp [he] at h
        | some s1 =>
          simp only [he, Option.some.injEq] at h
          subst h
          exact ⟨aInstrMemOrderEvent s ai, stepWithARel.ext_step hw hd ha he⟩

/-- Even when `s.lrReservation = some addr` matches, `stepWithARel` permits `SC.D` to fail
    spuriously with ANY nonzero `Word` `failCode`, leaving memory unchanged, clearing
    `lrReservation := none`, and emitting a `MemOrderEvent` recording `(aq, rl)`. -/
theorem stepWithARel_sc_d_spurious_fail (s : AState) (rd rs1 rs2 : Reg) (aq rl : Bool)
    (failCode : Word) (hnz : failCode ≠ 0#64)
    (hfetch : s.base.code s.base.pc = some (encodeA (.sc_d rd rs1 rs2 aq rl)))
    (haddr : isValidAlignedAddr (s.base.getReg rs1) 8 = true) :
    stepWithARel s
      ({ s with
          base := (s.base.setReg rd failCode).setPC (s.base.pc + 4#64)
          lrReservation := none }.addCost { mem := 1 })
      (some { kind := .sc_d_fail, addr := some (s.base.getReg rs1), aq := aq, rl := rl }) :=
  stepWithARel.sc_d_spurious_or_nonzero_fail failCode hfetch
    (decode_encodeA_none _) (decodeA_encodeA _) haddr hnz

/-- `FENCE pred, succ` in `stepWithARel` clears `lrReservation` and records exact
    `(fencePred := pred, fenceSucc := succ)`. -/
theorem stepWithARel_fence_records_order (s : AState) (pred succ : BitVec 4)
    (hfetch : s.base.code s.base.pc = some (encodeA (.fence pred succ))) :
    stepWithARel s
      ({ s with base := s.base.setPC (s.base.pc + 4#64), lrReservation := none }.addCost { mem := 1 })
      (some { kind := .fence, fencePred := pred, fenceSucc := succ }) :=
  stepWithARel.ext_step hfetch (decode_encodeA_none _) (decodeA_encodeA _) rfl

/-- `FENCE.TSO` in `stepWithARel` clears `lrReservation` and records
    `(kind := .fence_tso, fencePred := 0x3#4, fenceSucc := 0x3#4)`. -/
theorem stepWithARel_fence_tso_records_order (s : AState)
    (hfetch : s.base.code s.base.pc = some (encodeA .fence_tso)) :
    stepWithARel s
      ({ s with base := s.base.setPC (s.base.pc + 4#64), lrReservation := none }.addCost { mem := 1 })
      (some { kind := .fence_tso, fencePred := 0x3#4, fenceSucc := 0x3#4 }) :=
  stepWithARel.ext_step hfetch (decode_encodeA_none _) (decodeA_encodeA _) rfl

/-- Every `stepWithARel` transition adds exactly 1 to `base.cost.total`. -/
theorem stepWithARel_cost_total {s s' : AState} {ev : Option MemOrderEvent}
    (h : stepWithARel s s' ev) :
    s'.base.cost.total = s.base.cost.total + 1 := by
  cases h with
  | base_step _ _ he =>
    dsimp only
    rw [MachineState.cost_addCost, CostVec.total_add, execInstr_cost he, instrCost_total]
  | ext_step _ _ _ he =>
    rw [AState.cost_addCost, CostVec.total_add, execA_cost he, instrCostA_total]
  | sc_d_spurious_or_nonzero_fail _ _ _ _ _ _ =>
    rw [AState.cost_addCost, CostVec.total_add]
    simp [instrCostA, CostVec.total]

/-- Single-step rewrite for base RV64IM instructions under `stepWithA`. -/
theorem stepWithA_of_decode (s : AState) (w : InstWord) (instr : Instr)
    (hfetch : s.base.code s.base.pc = some w) (hdec : Rv64.decode w = some instr) :
    stepWithA s = (execInstr s.base instr).map (fun b' =>
      { s with
        base := b'.addCost (instrCost instr)
        lrReservation := if invalidatesLrReservation instr then none else s.lrReservation }) := by
  unfold stepWithA
  rw [hfetch]; dsimp only
  rw [hdec]; dsimp only
  cases execInstr s.base instr <;> rfl

/-- Conservative reservation invalidation: base loads (`LD`) clear `lrReservation := none`. -/
theorem stepWithA_load_clears_reservation (s : AState) (rd rs1 : Reg) (imm : BitVec 12)
    (hfetch : s.base.code s.base.pc = some (encode (.LD rd rs1 imm)))
    (haddr : isValidAlignedAddr (s.base.getReg rs1 + BitVec.signExtend 64 imm) 8 = true) :
    ∃ s', stepWithA s = some s' ∧ s'.lrReservation = none := by
  rw [stepWithA_of_decode s _ _ hfetch (decode_encode (.LD rd rs1 imm) trivial)]
  have haddrIn := isValidAlignedAddr_implies_in (ramEnd := s.base.ramEnd) haddr
  simp only [execInstr, haddrIn, ↓reduceIte, Option.map_some, invalidatesLrReservation]
  exact ⟨_, rfl, rfl⟩

/-- Conservative reservation invalidation: RV64M `MUL` clears `lrReservation := none` per A §8.3. -/
theorem stepWithA_mul_clears_reservation (s : AState) (rd rs1 rs2 : Reg)
    (hfetch : s.base.code s.base.pc = some (encode (.MUL rd rs1 rs2))) :
    ∃ s', stepWithA s = some s' ∧ s'.lrReservation = none := by
  rw [stepWithA_of_decode s _ _ hfetch (decode_encode (.MUL rd rs1 rs2) trivial)]
  simp only [execInstr, Option.map_some, invalidatesLrReservation, ↓reduceIte]
  exact ⟨_, rfl, rfl⟩

/-- Conservative reservation invalidation: RV64M `DIVU` clears `lrReservation := none` per A §8.3. -/
theorem stepWithA_divu_clears_reservation (s : AState) (rd rs1 rs2 : Reg)
    (hfetch : s.base.code s.base.pc = some (encode (.DIVU rd rs1 rs2))) :
    ∃ s', stepWithA s = some s' ∧ s'.lrReservation = none := by
  rw [stepWithA_of_decode s _ _ hfetch (decode_encode (.DIVU rd rs1 rs2) trivial)]
  simp only [execInstr, Option.map_some, invalidatesLrReservation, ↓reduceIte]
  exact ⟨_, rfl, rfl⟩

/-- Conservative reservation invalidation: base branches (`BEQ`) clear `lrReservation := none`. -/
theorem stepWithA_branch_clears_reservation (s : AState) (rs1 rs2 : Reg) (imm : BitVec 13)
    (hfetch : s.base.code s.base.pc = some (encode (.BEQ rs1 rs2 imm)))
    (hv : imm.toNat % 2 = 0)
    (halign : (s.base.getReg rs1 == s.base.getReg rs2) = true →
      isAlignedPC (s.base.pc + BitVec.signExtend 64 imm) = true) :
    ∃ s', stepWithA s = some s' ∧ s'.lrReservation = none := by
  rw [stepWithA_of_decode s _ _ hfetch (decode_encode (.BEQ rs1 rs2 imm) hv)]
  simp only [execInstr, invalidatesLrReservation, ↓reduceIte]
  split
  · next hcond => simp only [halign hcond, ↓reduceIte, Option.map_some]; exact ⟨_, rfl, rfl⟩
  · simp only [Option.map_some]; exact ⟨_, rfl, rfl⟩

/-! ## Equivalence with Unified `Wrela.Isa.Rv64.step` -/

/-- Embed an `AInstr` into the unified `Rv64.ExtInstr` type. -/
def AInstr.toExt : AInstr → ExtInstr
  | .lr_d      rd rs1     aq rl => .lr_d rd rs1 aq rl
  | .sc_d      rd rs1 rs2 aq rl => .sc_d rd rs1 rs2 aq rl
  | .amoswap_d rd rs1 rs2 aq rl => .amoswap_d rd rs1 rs2 aq rl
  | .amoadd_d  rd rs1 rs2 aq rl => .amoadd_d rd rs1 rs2 aq rl
  | .amoand_d  rd rs1 rs2 aq rl => .amoand_d rd rs1 rs2 aq rl
  | .amoor_d   rd rs1 rs2 aq rl => .amoor_d rd rs1 rs2 aq rl
  | .amoxor_d  rd rs1 rs2 aq rl => .amoxor_d rd rs1 rs2 aq rl
  | .amominu_d rd rs1 rs2 aq rl => .amominu_d rd rs1 rs2 aq rl
  | .amomaxu_d rd rs1 rs2 aq rl => .amomaxu_d rd rs1 rs2 aq rl
  | .fence     pred succ        => .fence pred succ
  | .fence_tso                  => .fence_tso
  | .seed      rd               => .seed rd

theorem encodeExt_toExt (i : AInstr) : encodeExt i.toExt = encodeA i := by
  cases i <;> rfl

theorem instrCostExt_toExt (i : AInstr) : instrCostExt i.toExt = instrCostA i := by
  cases i <;> rfl

/-- Project the base RV64IM architectural fields (including `ramEnd`) of a unified `MachineState`. -/
def stripABase (s : MachineState) : MachineState :=
  { regs := s.regs, mem := s.mem, code := s.code, pc := s.pc, cost := s.cost, ramEnd := s.ramEnd }

/-- Project a unified `MachineState` into a standalone `AState`. -/
def toAState (s : MachineState) : AState :=
  { base          := stripABase s
    lrReservation := s.lrReservation
    entropyTape   := s.entropyTape
    seedOpstTape  := s.seedOpstTape
    entropyIdx    := s.entropyIdx }

private theorem stripABase_setReg (s : MachineState) (r : Reg) (v : Word) :
    stripABase (s.setReg r v) = (stripABase s).setReg r v := by
  unfold stripABase MachineState.setReg
  split <;> rfl

private theorem stripABase_setPC (s : MachineState) (p : Word) :
    stripABase (s.setPC p) = (stripABase s).setPC p := rfl

private theorem stripABase_setMem (s : MachineState) (m : Word → BitVec 8) :
    stripABase (s.setMem m) = (stripABase s).setMem m := rfl

private theorem stripABase_addCost (s : MachineState) (c : CostVec) :
    stripABase (s.addCost c) = (stripABase s).addCost c := by
  simp [stripABase, MachineState.addCost]

private theorem stripABase_clearLrReservation (s : MachineState) :
    stripABase s.clearLrReservation = stripABase s := rfl

private theorem toAState_addCost_of_eq (s : MachineState) (c : CostVec)
    (h : (s.addCost c).lrReservation = s.lrReservation) :
    toAState (s.addCost c) = (toAState s).addCost c := by
  unfold toAState AState.addCost
  simp only [stripABase_addCost, h, MachineState.entropyTape_addCost,
    MachineState.seedOpstTape_addCost, MachineState.entropyIdx_addCost]

private theorem execExt_toExt_lrReservation_addCost {s st : MachineState} {i : AInstr}
    (he : execExt s i.toExt = some st) :
    (st.addCost (instrCostExt i.toExt)).lrReservation = st.lrReservation := by
  cases i with
  | lr_d rd rs1 aq rl =>
    simp only [AInstr.toExt, execExt, instrCostExt] at he ⊢
    split at he
    · cases he; rfl
    · cases he
  | sc_d rd rs1 rs2 aq rl =>
    simp only [AInstr.toExt, execExt, instrCostExt] at he ⊢
    split at he
    · split at he <;> cases he <;> simp [MachineState.addCost]
    · cases he
  | amoswap_d rd rs1 rs2 aq rl | amoadd_d rd rs1 rs2 aq rl | amoand_d rd rs1 rs2 aq rl
  | amoor_d rd rs1 rs2 aq rl | amoxor_d rd rs1 rs2 aq rl
  | amominu_d rd rs1 rs2 aq rl | amomaxu_d rd rs1 rs2 aq rl =>
    simp only [AInstr.toExt, execExt, instrCostExt] at he ⊢
    split at he <;> cases he <;> simp [MachineState.addCost]
  | fence pred succ | fence_tso =>
    simp only [AInstr.toExt, execExt, instrCostExt] at he ⊢
    cases he; rfl
  | seed rd =>
    simp only [AInstr.toExt, execExt, instrCostExt] at he ⊢
    split at he <;> cases he <;> rfl

/-- Exact single-instruction semantic equivalence between unified `Rv64.execExt`
    and `Rv64A.execA`. -/
theorem execExt_toExt_toAState (s : MachineState) (i : AInstr) :
    (execExt s i.toExt).map toAState = execA (toAState s) i := by
  have hgetReg : ∀ r, (toAState s).base.getReg r = s.getReg r := fun r => by
    unfold toAState stripABase MachineState.getReg; rfl
  cases i with
  | lr_d rd rs1 aq rl =>
    unfold AInstr.toExt execExt execA
    dsimp only
    rw [hgetReg]
    have hram : (toAState s).base.ramEnd = s.ramEnd := rfl
    rw [hram]
    cases h1 : isValidAlignedAddrIn s.ramEnd (s.getReg rs1) 8 with
    | false => rfl
    | true =>
      simp only [↓reduceIte, Option.map_some]
      congr 1
      unfold toAState
      simp only [MachineState.entropyTape_setPC, MachineState.entropyTape_setReg,
        MachineState.seedOpstTape_setPC, MachineState.seedOpstTape_setReg,
        MachineState.entropyIdx_setPC, MachineState.entropyIdx_setReg]
      congr 1
      change stripABase ((s.setReg rd (readDword s.mem (s.getReg rs1))).setPC (s.pc + 4#64)) = _
      rw [stripABase_setPC, stripABase_setReg]
      rfl
  | sc_d rd rs1 rs2 aq rl =>
    unfold AInstr.toExt execExt execA
    dsimp only
    rw [hgetReg, hgetReg]
    have hram : (toAState s).base.ramEnd = s.ramEnd := rfl
    rw [hram]
    cases h1 : isValidAlignedAddrIn s.ramEnd (s.getReg rs1) 8 with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      have hresEq : (toAState s).lrReservation = s.lrReservation := rfl
      rw [hresEq]
      cases h2 : (s.lrReservation == some (s.getReg rs1)) with
      | true =>
        simp only [↓reduceIte, Option.map_some]
        unfold toAState
        simp only [stripABase_setPC, stripABase_setReg, stripABase_setMem,
          MachineState.lrReservation_setPC, MachineState.lrReservation_setReg, MachineState.lrReservation_setMem,
          MachineState.entropyTape_setPC, MachineState.entropyTape_setReg, MachineState.entropyTape_setMem,
          MachineState.seedOpstTape_setPC, MachineState.seedOpstTape_setReg, MachineState.seedOpstTape_setMem,
          MachineState.entropyIdx_setPC, MachineState.entropyIdx_setReg, MachineState.entropyIdx_setMem]
        rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some]
        congr 1
        unfold toAState
        simp only [MachineState.entropyTape_setPC, MachineState.entropyTape_setReg,
          MachineState.seedOpstTape_setPC, MachineState.seedOpstTape_setReg,
          MachineState.entropyIdx_setPC, MachineState.entropyIdx_setReg]
        congr 1
        change stripABase ((s.setReg rd 1#64).setPC (s.pc + 4#64)) = _
        rw [stripABase_setPC, stripABase_setReg]
        rfl
  | amoswap_d rd rs1 rs2 aq rl | amoadd_d rd rs1 rs2 aq rl | amoand_d rd rs1 rs2 aq rl
  | amoor_d rd rs1 rs2 aq rl | amoxor_d rd rs1 rs2 aq rl
  | amominu_d rd rs1 rs2 aq rl | amomaxu_d rd rs1 rs2 aq rl =>
    unfold AInstr.toExt execExt execA
    dsimp only
    rw [hgetReg, hgetReg]
    have hram : (toAState s).base.ramEnd = s.ramEnd := rfl
    rw [hram]
    cases h1 : isValidAlignedAddrIn s.ramEnd (s.getReg rs1) 8 with
    | false => rfl
    | true =>
      simp only [↓reduceIte, Option.map_some]
      unfold toAState
      simp only [stripABase_setPC, stripABase_setReg, stripABase_setMem,
        MachineState.lrReservation_setPC, MachineState.lrReservation_setReg, MachineState.lrReservation_setMem,
        MachineState.entropyTape_setPC, MachineState.entropyTape_setReg, MachineState.entropyTape_setMem,
        MachineState.seedOpstTape_setPC, MachineState.seedOpstTape_setReg, MachineState.seedOpstTape_setMem,
        MachineState.entropyIdx_setPC, MachineState.entropyIdx_setReg, MachineState.entropyIdx_setMem]
      rfl
  | fence pred succ =>
    rfl
  | fence_tso =>
    rfl
  | seed rd =>
    unfold AInstr.toExt execExt execA
    dsimp only
    cases h0 : (rd == .x0) with
    | true =>
      simp only [↓reduceIte, Option.map_some]
      rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some]
      congr 1
      unfold toAState
      simp only [MachineState.lrReservation_clearLrReservation,
        MachineState.entropyTape_clearLrReservation, MachineState.entropyTape_setPC, MachineState.entropyTape_setReg,
        MachineState.seedOpstTape_clearLrReservation, MachineState.seedOpstTape_setPC, MachineState.seedOpstTape_setReg]
      congr 1
      change stripABase (((s.setReg rd (formatSeedWord (s.seedOpstTape s.entropyIdx) (s.entropyTape s.entropyIdx))).setPC (s.pc + 4#64)).clearLrReservation) = _
      rw [stripABase_clearLrReservation, stripABase_setPC, stripABase_setReg]
      rfl

/-- Exact single-step equivalence between unified `Rv64.step` and `Rv64A.stepWithA`
    on every encoded `AInstr` (`LR.D`, `SC.D`, `AMO*.D`, `FENCE`, `FENCE.TSO`, `SEED`). -/
theorem step_toAState_of_encodeA (s : MachineState) (i : AInstr)
    (hfetch : s.code s.pc = some (encodeA i)) :
    (Rv64.step s).map toAState = stepWithA (toAState s) := by
  have hfetchExt : s.code s.pc = some (encodeExt i.toExt) := by rw [encodeExt_toExt]; exact hfetch
  have hfetchA : (toAState s).base.code (toAState s).base.pc = some (encodeA i) := hfetch
  rw [step_encodeExt s i.toExt hfetchExt, stepWithA_encodeA (toAState s) i hfetchA]
  rw [← execExt_toExt_toAState s i]
  cases he : execExt s i.toExt with
  | none => rfl
  | some st =>
    simp only [Option.map_some]
    rw [← instrCostExt_toExt i]
    exact congrArg some (toAState_addCost_of_eq st (instrCostExt i.toExt) (execExt_toExt_lrReservation_addCost he))

end Wrela.Isa.Rv64A
