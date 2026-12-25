/-
  Wrela.Isa.Rv64V: Audited RV64 integer RVV 1.0 vector extension subset
  (`VLEN = 128`, 2×64-bit lanes per vector register `v0..v31`, `SEW = 64`,
  `LMUL = 1`) over raw 32-bit machine words, with proved `decodeV_encodeV` /
  `encodeV_decodeV` round-trip theorems, strict disjointness from base
  `Wrela.Isa.Rv64.decode`, deterministic `VState` execution semantics, and
  vector `CostVec` accounting (demonstrating strict dominance over scalar
  RV64IM loops on `dot_product`).
-/

import Wrela.Isa.Rv64

namespace Wrela.Isa.Rv64V

open Wrela.Isa.Rv64

/-! ## Architectural Vector Parameters (`VLEN = 128`, `SEW = 64`, `LMUL = 1`) -/

/-- Architectural vector register length in bits (`VLEN = 128`). -/
def VLEN : Nat := 128

/-- Supported selected element width in bits (`SEW = 64`). -/
def SEW64 : Nat := 64

/-- Maximum vector length for `VLEN = 128`, `SEW = 64`, `LMUL = 1` (`VLMAX = 2`). -/
def VLMAX_E64_M1 : Nat := 2

/-- Standard `vtypei` encoding for `e64, m1, tu, mu` (`vsew = 3`, `vlmul = 0`, `vta = 0`, `vma = 0`). -/
def VTYPEI_E64_M1_TUMU : BitVec 11 := 0x018#11

/-- Standard `vtypei` encoding for `e64, m1, ta, ma` (`vsew = 3`, `vlmul = 0`, `vta = 1`, `vma = 1`). -/
def VTYPEI_E64_M1_TAMA : BitVec 11 := 0x0d8#11

/-- Check whether `vtypei` configures the supported `SEW = 64, LMUL = 1` mode
    with zero reserved upper bits `[10:8]`. -/
def isValidVTypeE64M1 (vtypei : BitVec 11) : Bool :=
  (vtypei.extractLsb' 0 3 == 0#3) &&
  (vtypei.extractLsb' 3 3 == 3#3) &&
  (vtypei.extractLsb' 8 3 == 0#3)

/-! ## Architectural Vector Registers (`v0`..`v31`) -/

/-- The 32 RVV architectural vector registers `v0`..`v31`. `v0` is also the mask register. -/
inductive VReg where
  | v0  | v1  | v2  | v3  | v4  | v5  | v6  | v7
  | v8  | v9  | v10 | v11 | v12 | v13 | v14 | v15
  | v16 | v17 | v18 | v19 | v20 | v21 | v22 | v23
  | v24 | v25 | v26 | v27 | v28 | v29 | v30 | v31
  deriving DecidableEq, BEq, Repr

/-- Encode a vector register as its 5-bit architectural index. -/
def VReg.toBitVec5 : VReg → BitVec 5
  | .v0  => 0#5  | .v1  => 1#5  | .v2  => 2#5  | .v3  => 3#5
  | .v4  => 4#5  | .v5  => 5#5  | .v6  => 6#5  | .v7  => 7#5
  | .v8  => 8#5  | .v9  => 9#5  | .v10 => 10#5 | .v11 => 11#5
  | .v12 => 12#5 | .v13 => 13#5 | .v14 => 14#5 | .v15 => 15#5
  | .v16 => 16#5 | .v17 => 17#5 | .v18 => 18#5 | .v19 => 19#5
  | .v20 => 20#5 | .v21 => 21#5 | .v22 => 22#5 | .v23 => 23#5
  | .v24 => 24#5 | .v25 => 25#5 | .v26 => 26#5 | .v27 => 27#5
  | .v28 => 28#5 | .v29 => 29#5 | .v30 => 30#5 | .v31 => 31#5

/-- Decode a 5-bit architectural index into a `VReg`. -/
def VReg.ofBitVec5 (b : BitVec 5) : VReg :=
  match b.toNat with
  | 0  => .v0  | 1  => .v1  | 2  => .v2  | 3  => .v3
  | 4  => .v4  | 5  => .v5  | 6  => .v6  | 7  => .v7
  | 8  => .v8  | 9  => .v9  | 10 => .v10 | 11 => .v11
  | 12 => .v12 | 13 => .v13 | 14 => .v14 | 15 => .v15
  | 16 => .v16 | 17 => .v17 | 18 => .v18 | 19 => .v19
  | 20 => .v20 | 21 => .v21 | 22 => .v22 | 23 => .v23
  | 24 => .v24 | 25 => .v25 | 26 => .v26 | 27 => .v27
  | 28 => .v28 | 29 => .v29 | 30 => .v30 | 31 => .v31
  | _  => .v0

@[simp]
theorem VReg.ofBitVec5_toBitVec5 (v : VReg) : VReg.ofBitVec5 (VReg.toBitVec5 v) = v := by
  cases v <;> rfl

@[simp]
theorem VReg.toBitVec5_ofBitVec5 (b : BitVec 5) : VReg.toBitVec5 (VReg.ofBitVec5 b) = b := by
  apply BitVec.eq_of_toNat_eq
  have hlt : b.toNat < 32 := b.isLt
  unfold VReg.ofBitVec5
  generalize b.toNat = n at hlt ⊢
  match n with
  | 0  => rfl | 1  => rfl | 2  => rfl | 3  => rfl
  | 4  => rfl | 5  => rfl | 6  => rfl | 7  => rfl
  | 8  => rfl | 9  => rfl | 10 => rfl | 11 => rfl
  | 12 => rfl | 13 => rfl | 14 => rfl | 15 => rfl
  | 16 => rfl | 17 => rfl | 18 => rfl | 19 => rfl
  | 20 => rfl | 21 => rfl | 22 => rfl | 23 => rfl
  | 24 => rfl | 25 => rfl | 26 => rfl | 27 => rfl
  | 28 => rfl | 29 => rfl | 30 => rfl | 31 => rfl
  | n + 32 => omega

/-- A 128-bit vector register represented as two 64-bit (`SEW = 64`) lanes. -/
structure VRegVal where
  lane0 : Word := 0#64
  lane1 : Word := 0#64
  deriving DecidableEq, BEq, Repr

/-- Zero 128-bit vector value. -/
def VRegVal.zero : VRegVal := {}

/-- Read element `idx` (`0` or `1`) of a `VRegVal`. -/
def VRegVal.getLane (v : VRegVal) : Nat → Word
  | 0 => v.lane0
  | 1 => v.lane1
  | _ => 0#64

/-- Read mask bit `idx` from vector mask register `v0` (RVV 1.0 Section 5.3:
    mask bit `i` is bit `i` of `v0`, so bits `0` and `1` live in `v0.lane0`). -/
def VRegVal.maskBit (v0 : VRegVal) (idx : Nat) : Bool :=
  v0.lane0.getLsbD idx

/-! ## RVV 1.0 Integer Subset (10 Instructions) -/

/-- Exact integer RVV 1.0 subset for 64-bit SIMD vector arithmetic, loads/stores,
    reductions, and scalar-vector moves. -/
inductive VInstr where
  | vsetvli    (rd rs1 : Reg) (vtypei : BitVec 11)
  | vle64      (vd : VReg) (rs1 : Reg) (vm : Bool)
  | vse64      (vs3 : VReg) (rs1 : Reg) (vm : Bool)
  | vadd_vv    (vd vs2 vs1 : VReg) (vm : Bool)
  | vsub_vv    (vd vs2 vs1 : VReg) (vm : Bool)
  | vmul_vv    (vd vs2 vs1 : VReg) (vm : Bool)
  | vredsum_vs (vd vs2 vs1 : VReg) (vm : Bool)
  | vmv_x_s    (rd : Reg) (vs2 : VReg)
  | vmv_v_x    (vd : VReg) (rs1 : Reg)
  | vmv_v_i    (vd : VReg) (simm5 : BitVec 5)
  deriving DecidableEq, BEq, Repr

/-- Vector instruction cost classification: each vector instruction counts as 1
    instruction on its architectural axis while processing up to `vl` lanes at once. -/
def instrCostV : VInstr → CostVec
  | .vsetvli ..    => { alu := 1 }
  | .vle64 ..      => { mem := 1 }
  | .vse64 ..      => { mem := 1 }
  | .vadd_vv ..    => { alu := 1 }
  | .vsub_vv ..    => { alu := 1 }
  | .vmul_vv ..    => { mulDiv := 1 }
  | .vredsum_vs .. => { alu := 1 }
  | .vmv_x_s ..    => { alu := 1 }
  | .vmv_v_x ..    => { alu := 1 }
  | .vmv_v_i ..    => { alu := 1 }

@[simp]
theorem instrCostV_total (i : VInstr) : (instrCostV i).total = 1 := by
  cases i <;> rfl

/-! ## Bit-Exact RVV 1.0 Encoding & Decoding -/

/-- Encode `vsetvli rd, rs1, vtypei` (opcode `0x57`, `funct3 = 7`, bit 31 = `0`). -/
def encVSetvli (vtypei : BitVec 11) (rs1 rd : Reg) : InstWord :=
  BitVec.ofNat 32
    (0x57 +
     (Reg.toBitVec5 rd).toNat * 128 +
     0x7 * 4096 +
     (Reg.toBitVec5 rs1).toNat * 32768 +
     vtypei.toNat * 1048576)

/-- Encode unit-stride 64-bit vector load/store (`vle64` = `0x07`, `vse64` = `0x27`,
    `width = 7`, `lumop/sumop = 0`, `mop = 0`, `mew = 0`, `nf = 0`). -/
def encVMem (vm : Bool) (rs1 : Reg) (vreg : VReg) (opcode : BitVec 7) : InstWord :=
  BitVec.ofNat 32
    (opcode.toNat +
     (VReg.toBitVec5 vreg).toNat * 128 +
     0x7 * 4096 +
     (Reg.toBitVec5 rs1).toNat * 32768 +
     (if vm then 1 else 0) * 33554432)

/-- Encode an `OP-V` (`0x57`) vector arithmetic / move / reduction instruction. -/
def encOPV (funct6 : BitVec 6) (vm : Bool) (vs2Bits vs1Bits : BitVec 5)
    (funct3 : BitVec 3) (vdBits : BitVec 5) : InstWord :=
  BitVec.ofNat 32
    (0x57 +
     vdBits.toNat * 128 +
     funct3.toNat * 4096 +
     vs1Bits.toNat * 32768 +
     vs2Bits.toNat * 1048576 +
     (if vm then 1 else 0) * 33554432 +
     funct6.toNat * 67108864)

/-- Encode an RVV 1.0 instruction into its exact 32-bit machine word. -/
def encodeV : VInstr → InstWord
  | .vsetvli rd rs1 vtypei =>
    encVSetvli vtypei rs1 rd
  | .vle64 vd rs1 vm =>
    encVMem vm rs1 vd 0x07#7
  | .vse64 vs3 rs1 vm =>
    encVMem vm rs1 vs3 0x27#7
  | .vadd_vv vd vs2 vs1 vm =>
    encOPV 0x00#6 vm (VReg.toBitVec5 vs2) (VReg.toBitVec5 vs1) 0x0#3 (VReg.toBitVec5 vd)
  | .vsub_vv vd vs2 vs1 vm =>
    encOPV 0x02#6 vm (VReg.toBitVec5 vs2) (VReg.toBitVec5 vs1) 0x0#3 (VReg.toBitVec5 vd)
  | .vmul_vv vd vs2 vs1 vm =>
    encOPV 0x25#6 vm (VReg.toBitVec5 vs2) (VReg.toBitVec5 vs1) 0x2#3 (VReg.toBitVec5 vd)
  | .vredsum_vs vd vs2 vs1 vm =>
    encOPV 0x00#6 vm (VReg.toBitVec5 vs2) (VReg.toBitVec5 vs1) 0x2#3 (VReg.toBitVec5 vd)
  | .vmv_x_s rd vs2 =>
    encOPV 0x10#6 true (VReg.toBitVec5 vs2) 0x00#5 0x2#3 (Reg.toBitVec5 rd)
  | .vmv_v_x vd rs1 =>
    encOPV 0x17#6 true 0x00#5 (Reg.toBitVec5 rs1) 0x4#3 (VReg.toBitVec5 vd)
  | .vmv_v_i vd simm5 =>
    encOPV 0x17#6 true 0x00#5 simm5 0x3#3 (VReg.toBitVec5 vd)

private def decodeOp57 (w : InstWord) : Option VInstr :=
  let f3 := (w.extractLsb' 12 3).toNat
  let vdBits := w.extractLsb' 7 5
  let vs1Bits := w.extractLsb' 15 5
  let vs2Bits := w.extractLsb' 20 5
  let vmBit := (w.extractLsb' 25 1).toNat
  let f6 := (w.extractLsb' 26 6).toNat
  if f3 == 0x7 then
    if (w.extractLsb' 31 1).toNat == 0 then
      some (.vsetvli (Reg.ofBitVec5 vdBits) (Reg.ofBitVec5 vs1Bits) (w.extractLsb' 20 11))
    else none
  else if f3 == 0x0 then
    let vm := vmBit == 1
    if f6 == 0x00 then
      some (.vadd_vv (VReg.ofBitVec5 vdBits) (VReg.ofBitVec5 vs2Bits) (VReg.ofBitVec5 vs1Bits) vm)
    else if f6 == 0x02 then
      some (.vsub_vv (VReg.ofBitVec5 vdBits) (VReg.ofBitVec5 vs2Bits) (VReg.ofBitVec5 vs1Bits) vm)
    else none
  else if f3 == 0x2 then
    let vm := vmBit == 1
    if f6 == 0x25 then
      some (.vmul_vv (VReg.ofBitVec5 vdBits) (VReg.ofBitVec5 vs2Bits) (VReg.ofBitVec5 vs1Bits) vm)
    else if f6 == 0x00 then
      some (.vredsum_vs (VReg.ofBitVec5 vdBits) (VReg.ofBitVec5 vs2Bits) (VReg.ofBitVec5 vs1Bits) vm)
    else if f6 == 0x10 then
      if vmBit == 1 then
        if vs1Bits.toNat == 0 then
          some (.vmv_x_s (Reg.ofBitVec5 vdBits) (VReg.ofBitVec5 vs2Bits))
        else none
      else none
    else none
  else if f3 == 0x4 then
    if f6 == 0x17 then
      if vmBit == 1 then
        if vs2Bits.toNat == 0 then
          some (.vmv_v_x (VReg.ofBitVec5 vdBits) (Reg.ofBitVec5 vs1Bits))
        else none
      else none
    else none
  else if f3 == 0x3 then
    if f6 == 0x17 then
      if vmBit == 1 then
        if vs2Bits.toNat == 0 then
          some (.vmv_v_i (VReg.ofBitVec5 vdBits) vs1Bits)
        else none
      else none
    else none
  else none

/-- Decode a raw 32-bit machine word into a supported RVV 1.0 `VInstr`, or `none`. -/
def decodeV (w : InstWord) : Option VInstr :=
  let op := (w.extractLsb' 0 7).toNat
  if op == 0x57 then
    decodeOp57 w
  else if op == 0x07 then
    if (w.extractLsb' 12 3).toNat == 0x7 then
      if (w.extractLsb' 20 5).toNat == 0 then
        if (w.extractLsb' 26 6).toNat == 0 then
          some (.vle64 (VReg.ofBitVec5 (w.extractLsb' 7 5))
                       (Reg.ofBitVec5 (w.extractLsb' 15 5))
                       ((w.extractLsb' 25 1).toNat == 1))
        else none
      else none
    else none
  else if op == 0x27 then
    if (w.extractLsb' 12 3).toNat == 0x7 then
      if (w.extractLsb' 20 5).toNat == 0 then
        if (w.extractLsb' 26 6).toNat == 0 then
          some (.vse64 (VReg.ofBitVec5 (w.extractLsb' 7 5))
                       (Reg.ofBitVec5 (w.extractLsb' 15 5))
                       ((w.extractLsb' 25 1).toNat == 1))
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

private theorem of_ite_nat {a b : Nat} {t e : Option VInstr} {w : InstWord} {i : VInstr}
    (ht : a = b → t = some i → encodeV i = w) (he : e = some i → encodeV i = w)
    (h : (if (a == b) = true then t else e) = some i) : encodeV i = w := by
  cases hc : (a == b) with
  | true =>
    simp only [hc, ↓reduceIte] at h
    exact ht (beq_iff_eq.mp hc) h
  | false =>
    simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
    exact he h

private theorem of_ite_nat_none {a b : Nat} {t e : Option VInstr} {w : InstWord} {i : VInstr}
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

private theorem extract_encVSetvli (vtypei : BitVec 11) (rs1 rd : Reg) :
    let w := encVSetvli vtypei rs1 rd
    w.extractLsb' 0 7 = 0x57#7 ∧
    w.extractLsb' 7 5 = Reg.toBitVec5 rd ∧
    w.extractLsb' 12 3 = 0x7#3 ∧
    w.extractLsb' 15 5 = Reg.toBitVec5 rs1 ∧
    w.extractLsb' 20 11 = vtypei ∧
    w.extractLsb' 31 1 = 0#1 := by
  have h1 := (Reg.toBitVec5 rd).isLt
  have h2 := (Reg.toBitVec5 rs1).isLt
  have h3 := vtypei.isLt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _ 0 0x57
      ((Reg.toBitVec5 rd).toNat + 0x7 * 32 + (Reg.toBitVec5 rs1).toNat * 256 + vtypei.toNat * 8192)
      0 7 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _ 0x57 (Reg.toBitVec5 rd).toNat
      (0x7 + (Reg.toBitVec5 rs1).toNat * 8 + vtypei.toNat * 256)
      7 5 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _ (0x57 + (Reg.toBitVec5 rd).toNat * 128) 0x7
      ((Reg.toBitVec5 rs1).toNat + vtypei.toNat * 32)
      12 3 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _ (0x57 + (Reg.toBitVec5 rd).toNat * 128 + 0x7 * 4096)
      (Reg.toBitVec5 rs1).toNat vtypei.toNat
      15 5 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _
      (0x57 + (Reg.toBitVec5 rd).toNat * 128 + 0x7 * 4096 + (Reg.toBitVec5 rs1).toNat * 32768)
      vtypei.toNat 0
      20 11 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _
      (0x57 + (Reg.toBitVec5 rd).toNat * 128 + 0x7 * 4096 +
       (Reg.toBitVec5 rs1).toNat * 32768 + vtypei.toNat * 1048576)
      0 0
      31 1 (by omega) (by omega) (by omega) (by omega)

private theorem extract_encVMem (vm : Bool) (rs1 : Reg) (vreg : VReg) (opcode : BitVec 7) :
    let w := encVMem vm rs1 vreg opcode
    w.extractLsb' 0 7 = opcode ∧
    w.extractLsb' 7 5 = VReg.toBitVec5 vreg ∧
    w.extractLsb' 12 3 = 0x7#3 ∧
    w.extractLsb' 15 5 = Reg.toBitVec5 rs1 ∧
    w.extractLsb' 20 5 = 0#5 ∧
    (w.extractLsb' 25 1).toNat = (if vm then 1 else 0) ∧
    w.extractLsb' 26 6 = 0#6 := by
  have h1 := opcode.isLt
  have h2 := (VReg.toBitVec5 vreg).isLt
  have h3 := (Reg.toBitVec5 rs1).isLt
  have hvm : (if vm then 1 else 0) < 2 := by cases vm <;> simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _ 0 opcode.toNat
      ((VReg.toBitVec5 vreg).toNat + 0x7 * 32 + (Reg.toBitVec5 rs1).toNat * 256 +
       (if vm then 1 else 0) * 262144)
      0 7 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _ opcode.toNat (VReg.toBitVec5 vreg).toNat
      (0x7 + (Reg.toBitVec5 rs1).toNat * 8 + (if vm then 1 else 0) * 8192)
      7 5 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _ (opcode.toNat + (VReg.toBitVec5 vreg).toNat * 128) 0x7
      ((Reg.toBitVec5 rs1).toNat + (if vm then 1 else 0) * 1024)
      12 3 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _ (opcode.toNat + (VReg.toBitVec5 vreg).toNat * 128 + 0x7 * 4096)
      (Reg.toBitVec5 rs1).toNat ((if vm then 1 else 0) * 32)
      15 5 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _
      (opcode.toNat + (VReg.toBitVec5 vreg).toNat * 128 + 0x7 * 4096 + (Reg.toBitVec5 rs1).toNat * 32768)
      0 (if vm then 1 else 0)
      20 5 (by omega) (by omega) (by omega) (by omega)
  · exact bitvec_extract_pack _
      (opcode.toNat + (VReg.toBitVec5 vreg).toNat * 128 + 0x7 * 4096 + (Reg.toBitVec5 rs1).toNat * 32768)
      (if vm then 1 else 0) 0
      25 1 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _
      (opcode.toNat + (VReg.toBitVec5 vreg).toNat * 128 + 0x7 * 4096 +
       (Reg.toBitVec5 rs1).toNat * 32768 + (if vm then 1 else 0) * 33554432)
      0 0
      26 6 (by omega) (by omega) (by omega) (by omega)

private theorem extract_encOPV (funct6 : BitVec 6) (vm : Bool) (vs2Bits vs1Bits : BitVec 5)
    (funct3 : BitVec 3) (vdBits : BitVec 5) :
    let w := encOPV funct6 vm vs2Bits vs1Bits funct3 vdBits
    w.extractLsb' 0 7 = 0x57#7 ∧
    w.extractLsb' 7 5 = vdBits ∧
    w.extractLsb' 12 3 = funct3 ∧
    w.extractLsb' 15 5 = vs1Bits ∧
    w.extractLsb' 20 5 = vs2Bits ∧
    (w.extractLsb' 25 1).toNat = (if vm then 1 else 0) ∧
    w.extractLsb' 26 6 = funct6 := by
  have h1 := vdBits.isLt
  have h2 := funct3.isLt
  have h3 := vs1Bits.isLt
  have h4 := vs2Bits.isLt
  have h5 := funct6.isLt
  have hvm : (if vm then 1 else 0) < 2 := by cases vm <;> simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _ 0 0x57
      (vdBits.toNat + funct3.toNat * 32 + vs1Bits.toNat * 256 + vs2Bits.toNat * 8192 +
       (if vm then 1 else 0) * 262144 + funct6.toNat * 524288)
      0 7 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _ 0x57 vdBits.toNat
      (funct3.toNat + vs1Bits.toNat * 8 + vs2Bits.toNat * 256 +
       (if vm then 1 else 0) * 8192 + funct6.toNat * 16384)
      7 5 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _ (0x57 + vdBits.toNat * 128) funct3.toNat
      (vs1Bits.toNat + vs2Bits.toNat * 32 + (if vm then 1 else 0) * 1024 + funct6.toNat * 2048)
      12 3 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _ (0x57 + vdBits.toNat * 128 + funct3.toNat * 4096) vs1Bits.toNat
      (vs2Bits.toNat + (if vm then 1 else 0) * 32 + funct6.toNat * 64)
      15 5 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _
      (0x57 + vdBits.toNat * 128 + funct3.toNat * 4096 + vs1Bits.toNat * 32768)
      vs2Bits.toNat ((if vm then 1 else 0) + funct6.toNat * 2)
      20 5 (by omega) (by omega) (by omega) (by omega)
  · exact bitvec_extract_pack _
      (0x57 + vdBits.toNat * 128 + funct3.toNat * 4096 + vs1Bits.toNat * 32768 +
       vs2Bits.toNat * 1048576)
      (if vm then 1 else 0) funct6.toNat
      25 1 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _
      (0x57 + vdBits.toNat * 128 + funct3.toNat * 4096 + vs1Bits.toNat * 32768 +
       vs2Bits.toNat * 1048576 + (if vm then 1 else 0) * 33554432)
      funct6.toNat 0
      26 6 (by omega) (by omega) (by omega) (by omega)

/-- Round-trip theorem: decoding the encoding of any `VInstr` recovers it verbatim. -/
theorem decodeV_encodeV (i : VInstr) : decodeV (encodeV i) = some i := by
  cases i with
  | vsetvli rd rs1 vtypei =>
    have h := extract_encVSetvli vtypei rs1 rd
    unfold encodeV decodeV decodeOp57; dsimp only
    rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2,
        Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5]
    rfl
  | vle64 vd rs1 vm =>
    have h := extract_encVMem vm rs1 vd 0x07#7
    unfold encodeV decodeV; dsimp only
    rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2,
        VReg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5, bool_toNat_beq_one]
    rfl
  | vse64 vs3 rs1 vm =>
    have h := extract_encVMem vm rs1 vs3 0x27#7
    unfold encodeV decodeV; dsimp only
    rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2,
        VReg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5, bool_toNat_beq_one]
    rfl
  | vadd_vv vd vs2 vs1 vm =>
    have h := extract_encOPV 0x00#6 vm (VReg.toBitVec5 vs2) (VReg.toBitVec5 vs1) 0x0#3 (VReg.toBitVec5 vd)
    unfold encodeV decodeV decodeOp57; dsimp only
    rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2,
        VReg.ofBitVec5_toBitVec5, VReg.ofBitVec5_toBitVec5, VReg.ofBitVec5_toBitVec5, bool_toNat_beq_one]
    rfl
  | vsub_vv vd vs2 vs1 vm =>
    have h := extract_encOPV 0x02#6 vm (VReg.toBitVec5 vs2) (VReg.toBitVec5 vs1) 0x0#3 (VReg.toBitVec5 vd)
    unfold encodeV decodeV decodeOp57; dsimp only
    rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2,
        VReg.ofBitVec5_toBitVec5, VReg.ofBitVec5_toBitVec5, VReg.ofBitVec5_toBitVec5, bool_toNat_beq_one]
    rfl
  | vmul_vv vd vs2 vs1 vm =>
    have h := extract_encOPV 0x25#6 vm (VReg.toBitVec5 vs2) (VReg.toBitVec5 vs1) 0x2#3 (VReg.toBitVec5 vd)
    unfold encodeV decodeV decodeOp57; dsimp only
    rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2,
        VReg.ofBitVec5_toBitVec5, VReg.ofBitVec5_toBitVec5, VReg.ofBitVec5_toBitVec5, bool_toNat_beq_one]
    rfl
  | vredsum_vs vd vs2 vs1 vm =>
    have h := extract_encOPV 0x00#6 vm (VReg.toBitVec5 vs2) (VReg.toBitVec5 vs1) 0x2#3 (VReg.toBitVec5 vd)
    unfold encodeV decodeV decodeOp57; dsimp only
    rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2,
        VReg.ofBitVec5_toBitVec5, VReg.ofBitVec5_toBitVec5, VReg.ofBitVec5_toBitVec5, bool_toNat_beq_one]
    rfl
  | vmv_x_s rd vs2 =>
    have h := extract_encOPV 0x10#6 true (VReg.toBitVec5 vs2) 0x00#5 0x2#3 (Reg.toBitVec5 rd)
    unfold encodeV decodeV decodeOp57; dsimp only
    rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2,
        Reg.ofBitVec5_toBitVec5, VReg.ofBitVec5_toBitVec5]
    rfl
  | vmv_v_x vd rs1 =>
    have h := extract_encOPV 0x17#6 true 0x00#5 (Reg.toBitVec5 rs1) 0x4#3 (VReg.toBitVec5 vd)
    unfold encodeV decodeV decodeOp57; dsimp only
    rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2,
        VReg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5]
    rfl
  | vmv_v_i vd simm5 =>
    have h := extract_encOPV 0x17#6 true 0x00#5 simm5 0x3#3 (VReg.toBitVec5 vd)
    unfold encodeV decodeV decodeOp57; dsimp only
    rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2,
        VReg.ofBitVec5_toBitVec5]
    rfl

private theorem nat_reassemble_OPV (n : Nat) (h : n < 2 ^ 32) :
    (n / 1 % 128 +
     n / 128 % 32 * 128 +
     n / 4096 % 8 * 4096 +
     n / 32768 % 32 * 32768 +
     n / 1048576 % 32 * 1048576 +
     n / 33554432 % 2 * 33554432 +
     n / 67108864 % 64 * 67108864) % 2 ^ 32 = n := by
  have s6 := nat_div_mod_lt n 67108864 64 (by omega)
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
      n / 33554432 % 2 * 33554432 + n / 67108864 % 64 * 67108864 = n := by
    rw [s6]
    calc
      n / 1 % 128 + n / 128 % 32 * 128 + n / 4096 % 8 * 4096 +
          n / 32768 % 32 * 32768 + n / 1048576 % 32 * 1048576 +
          n / 33554432 % 2 * 33554432 + n / 67108864 * 67108864
        = n / 1 % 128 + n / 128 % 32 * 128 + n / 4096 % 8 * 4096 +
          n / 32768 % 32 * 32768 + n / 1048576 % 32 * 1048576 +
          (n / 33554432 % 2 + n / (33554432 * 2) * 2) * 33554432 := by omega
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

private theorem reconstruct_encVSetvli (w : InstWord)
    (hop : (w.extractLsb' 0 7).toNat = 0x57)
    (hf3 : (w.extractLsb' 12 3).toNat = 0x7)
    (hb31 : (w.extractLsb' 31 1).toNat = 0) :
    encVSetvli (w.extractLsb' 20 11)
      (Reg.ofBitVec5 (w.extractLsb' 15 5))
      (Reg.ofBitVec5 (w.extractLsb' 7 5)) = w := by
  apply BitVec.eq_of_toNat_eq
  unfold encVSetvli
  rw [BitVec.toNat_ofNat, Reg.toBitVec5_ofBitVec5, Reg.toBitVec5_ofBitVec5]
  have hpad :
      0x57 + (w.extractLsb' 7 5).toNat * 128 + 0x7 * 4096 +
      (w.extractLsb' 15 5).toNat * 32768 + (w.extractLsb' 20 11).toNat * 1048576 =
      (w.extractLsb' 0 7).toNat + (w.extractLsb' 7 5).toNat * 128 +
      (w.extractLsb' 12 3).toNat * 4096 + (w.extractLsb' 15 5).toNat * 32768 +
      (w.extractLsb' 20 11).toNat * 1048576 := by
    rw [hop, hf3]
  rw [hpad]
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow] at hb31 ⊢
  have hw := w.isLt
  have hlt31 : w.toNat < 2147483648 := by
    have hmod : w.toNat / 2147483648 % 2 = w.toNat / 2147483648 :=
      nat_div_mod_lt w.toNat 2147483648 2 (by omega)
    have hdiv0 : w.toNat / 2147483648 = 0 := by omega
    have := Nat.div_add_mod w.toNat 2147483648
    omega
  have s4 := nat_div_mod_lt w.toNat 1048576 2048 (by omega)
  have s3 := nat_split_step w.toNat 32768 32
  have s2 := nat_split_step w.toNat 4096 8
  have s1 := nat_split_step w.toNat 128 32
  have s0 : w.toNat / 1 % 128 + w.toNat / 128 * 128 = w.toNat := by
    rw [Nat.div_one, Nat.mul_comm, Nat.add_comm]
    exact Nat.div_add_mod w.toNat 128
  have hsum :
      w.toNat / 1 % 128 + w.toNat / 128 % 32 * 128 + w.toNat / 4096 % 8 * 4096 +
      w.toNat / 32768 % 32 * 32768 + w.toNat / 1048576 % 2048 * 1048576 = w.toNat := by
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

private theorem reconstruct_encVMem (w : InstWord) (op : BitVec 7)
    (hop : (w.extractLsb' 0 7).toNat = op.toNat)
    (hf3 : (w.extractLsb' 12 3).toNat = 0x7)
    (hlumop : (w.extractLsb' 20 5).toNat = 0)
    (hhi6 : (w.extractLsb' 26 6).toNat = 0) :
    encVMem ((w.extractLsb' 25 1).toNat == 1)
      (Reg.ofBitVec5 (w.extractLsb' 15 5))
      (VReg.ofBitVec5 (w.extractLsb' 7 5)) op = w := by
  apply BitVec.eq_of_toNat_eq
  unfold encVMem
  rw [BitVec.toNat_ofNat, VReg.toBitVec5_ofBitVec5, Reg.toBitVec5_ofBitVec5,
      bit1_nat_eq_ite (w.extractLsb' 25 1).isLt]
  have hzero :
      op.toNat + (w.extractLsb' 7 5).toNat * 128 +
      0x7 * 4096 + (w.extractLsb' 15 5).toNat * 32768 +
      (w.extractLsb' 25 1).toNat * 33554432 =
      (w.extractLsb' 0 7).toNat + (w.extractLsb' 7 5).toNat * 128 +
      (w.extractLsb' 12 3).toNat * 4096 + (w.extractLsb' 15 5).toNat * 32768 +
      (w.extractLsb' 20 5).toNat * 1048576 + (w.extractLsb' 25 1).toNat * 33554432 +
      (w.extractLsb' 26 6).toNat * 67108864 := by
    rw [hop, hf3, hlumop, hhi6]; omega
  rw [hzero]
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  exact nat_reassemble_OPV w.toNat w.isLt

private theorem reconstruct_encOPV (w : InstWord) (f6 : BitVec 6) (vm : Bool)
    (vs2Bits vs1Bits : BitVec 5) (f3 : BitVec 3) (vdBits : BitVec 5)
    (hop : (w.extractLsb' 0 7).toNat = 0x57)
    (hvd : vdBits.toNat = (w.extractLsb' 7 5).toNat)
    (hf3 : (w.extractLsb' 12 3).toNat = f3.toNat)
    (hvs1 : vs1Bits.toNat = (w.extractLsb' 15 5).toNat)
    (hvs2 : vs2Bits.toNat = (w.extractLsb' 20 5).toNat)
    (hvm : (if vm then 1 else 0) = (w.extractLsb' 25 1).toNat)
    (hf6 : (w.extractLsb' 26 6).toNat = f6.toNat) :
    encOPV f6 vm vs2Bits vs1Bits f3 vdBits = w := by
  apply BitVec.eq_of_toNat_eq
  unfold encOPV
  rw [BitVec.toNat_ofNat]
  have hpad :
      0x57 + vdBits.toNat * 128 + f3.toNat * 4096 + vs1Bits.toNat * 32768 +
      vs2Bits.toNat * 1048576 + (if vm then 1 else 0) * 33554432 + f6.toNat * 67108864 =
      (w.extractLsb' 0 7).toNat + (w.extractLsb' 7 5).toNat * 128 +
      (w.extractLsb' 12 3).toNat * 4096 + (w.extractLsb' 15 5).toNat * 32768 +
      (w.extractLsb' 20 5).toNat * 1048576 + (w.extractLsb' 25 1).toNat * 33554432 +
      (w.extractLsb' 26 6).toNat * 67108864 := by
    rw [hop, hvd, hf3, hvs1, hvs2, hvm, hf6]
  rw [hpad]
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  exact nat_reassemble_OPV w.toNat w.isLt

private theorem encodeV_decodeOp57 {w : InstWord} {i : VInstr}
    (hop : (w.extractLsb' 0 7).toNat = 0x57) (h : decodeOp57 w = some i) :
    encodeV i = w := by
  revert h
  unfold decodeOp57; dsimp only
  apply of_ite_nat (fun hf3 => by
    apply of_ite_nat (fun hb31 h => by
      cases h; exact reconstruct_encVSetvli w hop hf3 hb31)
    intro h; cases h)
  apply of_ite_nat (fun hf3 => by
    apply of_ite_nat (fun hf6 h => by
      cases h
      exact reconstruct_encOPV w 0x00#6 _ _ _ 0x0#3 _ hop
        (by rw [VReg.toBitVec5_ofBitVec5]) hf3
        (by rw [VReg.toBitVec5_ofBitVec5]) (by rw [VReg.toBitVec5_ofBitVec5])
        (bit1_nat_eq_ite (w.extractLsb' 25 1).isLt) hf6)
    apply of_ite_nat (fun hf6 h => by
      cases h
      exact reconstruct_encOPV w 0x02#6 _ _ _ 0x0#3 _ hop
        (by rw [VReg.toBitVec5_ofBitVec5]) hf3
        (by rw [VReg.toBitVec5_ofBitVec5]) (by rw [VReg.toBitVec5_ofBitVec5])
        (bit1_nat_eq_ite (w.extractLsb' 25 1).isLt) hf6)
    intro h; cases h)
  apply of_ite_nat (fun hf3 => by
    apply of_ite_nat (fun hf6 h => by
      cases h
      exact reconstruct_encOPV w 0x25#6 _ _ _ 0x2#3 _ hop
        (by rw [VReg.toBitVec5_ofBitVec5]) hf3
        (by rw [VReg.toBitVec5_ofBitVec5]) (by rw [VReg.toBitVec5_ofBitVec5])
        (bit1_nat_eq_ite (w.extractLsb' 25 1).isLt) hf6)
    apply of_ite_nat (fun hf6 h => by
      cases h
      exact reconstruct_encOPV w 0x00#6 _ _ _ 0x2#3 _ hop
        (by rw [VReg.toBitVec5_ofBitVec5]) hf3
        (by rw [VReg.toBitVec5_ofBitVec5]) (by rw [VReg.toBitVec5_ofBitVec5])
        (bit1_nat_eq_ite (w.extractLsb' 25 1).isLt) hf6)
    apply of_ite_nat (fun hf6 => by
      apply of_ite_nat (fun hvm => by
        apply of_ite_nat (fun hvs1 h => by
          cases h
          exact reconstruct_encOPV w 0x10#6 true _ 0x00#5 0x2#3 _ hop
            (by rw [Reg.toBitVec5_ofBitVec5]) hf3
            (by simpa using hvs1.symm) (by rw [VReg.toBitVec5_ofBitVec5])
            (by simpa using hvm.symm) hf6)
        intro h; cases h)
      intro h; cases h)
    intro h; cases h)
  apply of_ite_nat (fun hf3 => by
    apply of_ite_nat (fun hf6 => by
      apply of_ite_nat (fun hvm => by
        apply of_ite_nat (fun hvs2 h => by
          cases h
          exact reconstruct_encOPV w 0x17#6 true 0x00#5 _ 0x4#3 _ hop
            (by rw [VReg.toBitVec5_ofBitVec5]) hf3
            (by rw [Reg.toBitVec5_ofBitVec5]) (by simpa using hvs2.symm)
            (by simpa using hvm.symm) hf6)
        intro h; cases h)
      intro h; cases h)
    intro h; cases h)
  apply of_ite_nat (fun hf3 => by
    apply of_ite_nat (fun hf6 => by
      apply of_ite_nat (fun hvm => by
        apply of_ite_nat (fun hvs2 h => by
          cases h
          exact reconstruct_encOPV w 0x17#6 true 0x00#5 _ 0x3#3 _ hop
            (by rw [VReg.toBitVec5_ofBitVec5]) hf3
            rfl (by simpa using hvs2.symm)
            (by simpa using hvm.symm) hf6)
        intro h; cases h)
      intro h; cases h)
    intro h; cases h)
  intro h; cases h

/-- Converse round-trip theorem: every 32-bit machine word accepted by `decodeV`
    re-encodes bit-for-bit identically, proving `decodeV` has zero reserved or
    ignored bit holes. -/
theorem encodeV_decodeV (w : InstWord) (i : VInstr) (h : decodeV w = some i) :
    encodeV i = w := by
  revert h
  unfold decodeV; dsimp only
  apply of_ite_nat (fun hop h => encodeV_decodeOp57 hop h)
  apply of_ite_nat (fun hop => by
    apply of_ite_nat (fun hf3 => by
      apply of_ite_nat (fun hlumop => by
        apply of_ite_nat (fun hhi6 h => by
          cases h; exact reconstruct_encVMem w 0x07#7 hop hf3 hlumop hhi6)
        intro h; cases h)
      intro h; cases h)
    intro h; cases h)
  apply of_ite_nat (fun hop => by
    apply of_ite_nat (fun hf3 => by
      apply of_ite_nat (fun hsumop => by
        apply of_ite_nat (fun hhi6 h => by
          cases h; exact reconstruct_encVMem w 0x27#7 hop hf3 hsumop hhi6)
        intro h; cases h)
      intro h; cases h)
    intro h; cases h)
  intro h; cases h

private theorem decode_none_of_op57 {w : InstWord} (hop : (w.extractLsb' 0 7).toNat = 0x57) :
    Rv64.decode w = none := by
  unfold Rv64.decode; dsimp only; rw [hop]; rfl

private theorem decode_none_of_op07 {w : InstWord} (hop : (w.extractLsb' 0 7).toNat = 0x07) :
    Rv64.decode w = none := by
  unfold Rv64.decode; dsimp only; rw [hop]; rfl

private theorem decode_none_of_op27 {w : InstWord} (hop : (w.extractLsb' 0 7).toNat = 0x27) :
    Rv64.decode w = none := by
  unfold Rv64.decode; dsimp only; rw [hop]; rfl

/-- Strict disjointness: any 32-bit machine word accepted by `decodeV` is rejected
    by base `Rv64.decode`. -/
theorem decode_none_of_decodeV_some {w : InstWord} {i : VInstr}
    (h : decodeV w = some i) : Rv64.decode w = none := by
  revert h
  unfold decodeV; dsimp only
  apply of_ite_nat_none (fun hop _ => decode_none_of_op57 hop)
  apply of_ite_nat_none (fun hop _ => decode_none_of_op07 hop)
  apply of_ite_nat_none (fun hop _ => decode_none_of_op27 hop)
  intro h; cases h

/-- Corollary: no encoded `VInstr` decodes as a base `Rv64.Instr`. -/
theorem decode_encodeV_none (i : VInstr) : Rv64.decode (encodeV i) = none :=
  decode_none_of_decodeV_some (decodeV_encodeV i)

/-- Symmetric disjointness: any 32-bit machine word accepted by base `Rv64.decode`
    is rejected by `decodeV`. -/
theorem decodeV_none_of_decode_some {w : InstWord} {i : Instr}
    (h : Rv64.decode w = some i) : decodeV w = none := by
  cases hv : decodeV w with
  | none => rfl
  | some vi =>
    have hnone := decode_none_of_decodeV_some hv
    rw [hnone] at h
    cases h

/-! ## Vector Architectural Machine State (`VState`) -/

/-- Complete RV64IM + RVV 1.0 (`VLEN = 128`, `SEW = 64`, `LMUL = 1`) architectural state. -/
structure VState where
  base  : MachineState
  vregs : VReg → VRegVal := fun _ => VRegVal.zero
  vtype : BitVec 11      := 0#11
  vl    : Nat            := 0
  vill  : Bool           := true

/-- Read vector register `v`. -/
def VState.getVReg (s : VState) (v : VReg) : VRegVal :=
  s.vregs v

/-- Write vector register `v`. -/
def VState.setVReg (s : VState) (v : VReg) (val : VRegVal) : VState :=
  { s with vregs := fun v' => if v' = v then val else s.vregs v' }

/-- Read mask bit `idx` from `v0`. -/
def VState.maskBit (s : VState) (idx : Nat) : Bool :=
  (s.getVReg .v0).maskBit idx

/-- Check whether lane `idx` is active under current `vl`, mask flag `vm`, and `v0`. -/
def VState.laneActive (s : VState) (vm : Bool) (idx : Nat) : Bool :=
  decide (idx < s.vl) && (vm || s.maskBit idx)

/-- Check that vector unit configuration is valid for our `SEW = 64, LMUL = 1` subset. -/
def VState.isConfiguredE64M1 (s : VState) : Bool :=
  (!s.vill) && isValidVTypeE64M1 s.vtype && decide (s.vl ≤ VLMAX_E64_M1)

def VState.setBase (s : VState) (b : MachineState) : VState :=
  { s with base := b }

def VState.setPC (s : VState) (pc' : Word) : VState :=
  { s with base := s.base.setPC pc' }

def VState.addCost (s : VState) (c : CostVec) : VState :=
  { s with base := s.base.addCost c }

@[simp]
theorem VState.getVReg_setVReg_same (s : VState) (v : VReg) (val : VRegVal) :
    (s.setVReg v val).getVReg v = val := by
  simp [VState.setVReg, VState.getVReg]

@[simp]
theorem VState.getVReg_setVReg_ne (s : VState) (v v' : VReg) (val : VRegVal) (hne : v' ≠ v) :
    (s.setVReg v val).getVReg v' = s.getVReg v' := by
  simp [VState.setVReg, VState.getVReg, hne]

@[simp] theorem VState.base_setVReg (s : VState) (v : VReg) (val : VRegVal) :
    (s.setVReg v val).base = s.base := rfl
@[simp] theorem VState.cost_addCost (s : VState) (c : CostVec) :
    (s.addCost c).base.cost = s.base.cost + c := rfl
@[simp] theorem VState.code_addCost (s : VState) (c : CostVec) :
    (s.addCost c).base.code = s.base.code := rfl

/-! ## RVV 1.0 Execution Semantics -/

/-- Execute a single decoded RVV 1.0 instruction (without modifying `cost`).

    Notes on exact RVV 1.0 architectural rules modeled here:
    - For `VLEN = 128`, `SEW = 64`, `LMUL = 1`, `VLMAX = 2` so `vl = min AVL 2` is
      uniquely determined by RVV 1.0 Section 6.2 (even for `AVL = 3`, `ceil(3/2) = 2 = VLMAX`).
    - Tail and inactive elements remain undisturbed (exact for `tu`/`mu` and a valid
      compliant implementation of `ta`/`ma`, matching `qemu-riscv64` 8.2.2).
    - Masked destination overlap `vd == v0` when `vm = false` faults (`none`) for
      `vle64`, `vadd_vv`, `vsub_vv`, `vmul_vv` (RVV 1.0 Section 5.3), while `vredsum_vs`
      and `vse64` permit `v0`.
    - `vredsum_vs` with `vl == 0` performs no update to `vd` per RVV 1.0 Section 14.1
      (note: Debian QEMU 8.2.2 has an upstream erratum on `vl == 0` reductions; both
      agree identically for all `vl ∈ {1, 2}`).
    - `vmv_x_s` copies `vs2[0]` into `rd` regardless of `vl` (RVV 1.0 Section 16.1). -/
def execV (s : VState) (i : VInstr) : Option VState :=
  let pc4 := s.base.pc + 4#64
  match i with
  | .vsetvli rd rs1 vtypei =>
    if !isValidVTypeE64M1 vtypei then
      none
    else
      let newVl? : Option Nat :=
        if rs1 ≠ .x0 then
          some (min (s.base.getReg rs1).toNat VLMAX_E64_M1)
        else if rd ≠ .x0 then
          some VLMAX_E64_M1
        else if s.isConfiguredE64M1 then
          some s.vl
        else
          none
      match newVl? with
      | none => none
      | some newVl =>
        some { s with
          base  := (s.base.setReg rd (BitVec.ofNat 64 newVl)).setPC pc4
          vtype := vtypei
          vl    := newVl
          vill  := false }
  | .vle64 vd rs1 vm =>
    if !s.isConfiguredE64M1 then none
    else if !vm && vd == .v0 then none
    else
      let act0 := s.laneActive vm 0
      let act1 := s.laneActive vm 1
      let addr0 := s.base.getReg rs1
      let addr1 := addr0 + 8#64
      if (act0 && !isValidAlignedAddr addr0 8) || (act1 && !isValidAlignedAddr addr1 8) then
        none
      else
        let old := s.getVReg vd
        let l0 := if act0 then readDword s.base.mem addr0 else old.lane0
        let l1 := if act1 then readDword s.base.mem addr1 else old.lane1
        some ((s.setVReg vd ⟨l0, l1⟩).setPC pc4)
  | .vse64 vs3 rs1 vm =>
    if !s.isConfiguredE64M1 then none
    else
      let act0 := s.laneActive vm 0
      let act1 := s.laneActive vm 1
      let addr0 := s.base.getReg rs1
      let addr1 := addr0 + 8#64
      if (act0 && !isValidAlignedAddr addr0 8) || (act1 && !isValidAlignedAddr addr1 8) then
        none
      else
        let src := s.getVReg vs3
        let m1 := if act0 then writeDword s.base.mem addr0 src.lane0 else s.base.mem
        let m2 := if act1 then writeDword m1 addr1 src.lane1 else m1
        some { s with base := (s.base.setMem m2).setPC pc4 }
  | .vadd_vv vd vs2 vs1 vm =>
    if !s.isConfiguredE64M1 then none
    else if !vm && vd == .v0 then none
    else
      let a := s.getVReg vs2
      let b := s.getVReg vs1
      let old := s.getVReg vd
      let l0 := if s.laneActive vm 0 then a.lane0 + b.lane0 else old.lane0
      let l1 := if s.laneActive vm 1 then a.lane1 + b.lane1 else old.lane1
      some ((s.setVReg vd ⟨l0, l1⟩).setPC pc4)
  | .vsub_vv vd vs2 vs1 vm =>
    if !s.isConfiguredE64M1 then none
    else if !vm && vd == .v0 then none
    else
      let a := s.getVReg vs2
      let b := s.getVReg vs1
      let old := s.getVReg vd
      let l0 := if s.laneActive vm 0 then a.lane0 - b.lane0 else old.lane0
      let l1 := if s.laneActive vm 1 then a.lane1 - b.lane1 else old.lane1
      some ((s.setVReg vd ⟨l0, l1⟩).setPC pc4)
  | .vmul_vv vd vs2 vs1 vm =>
    if !s.isConfiguredE64M1 then none
    else if !vm && vd == .v0 then none
    else
      let a := s.getVReg vs2
      let b := s.getVReg vs1
      let old := s.getVReg vd
      let l0 := if s.laneActive vm 0 then a.lane0 * b.lane0 else old.lane0
      let l1 := if s.laneActive vm 1 then a.lane1 * b.lane1 else old.lane1
      some ((s.setVReg vd ⟨l0, l1⟩).setPC pc4)
  | .vredsum_vs vd vs2 vs1 vm =>
    if !s.isConfiguredE64M1 then none
    else if s.vl == 0 then
      some (s.setPC pc4)
    else
      let init := (s.getVReg vs1).lane0
      let src := s.getVReg vs2
      let old := s.getVReg vd
      let add0 := if s.laneActive vm 0 then src.lane0 else 0#64
      let add1 := if s.laneActive vm 1 then src.lane1 else 0#64
      some ((s.setVReg vd ⟨init + add0 + add1, old.lane1⟩).setPC pc4)
  | .vmv_x_s rd vs2 =>
    if !s.isConfiguredE64M1 then none
    else
      let val := (s.getVReg vs2).lane0
      some { s with base := (s.base.setReg rd val).setPC pc4 }
  | .vmv_v_x vd rs1 =>
    if !s.isConfiguredE64M1 then none
    else
      let val := s.base.getReg rs1
      let old := s.getVReg vd
      let l0 := if 0 < s.vl then val else old.lane0
      let l1 := if 1 < s.vl then val else old.lane1
      some ((s.setVReg vd ⟨l0, l1⟩).setPC pc4)
  | .vmv_v_i vd simm5 =>
    if !s.isConfiguredE64M1 then none
    else
      let val := BitVec.signExtend 64 simm5
      let old := s.getVReg vd
      let l0 := if 0 < s.vl then val else old.lane0
      let l1 := if 1 < s.vl then val else old.lane1
      some ((s.setVReg vd ⟨l0, l1⟩).setPC pc4)

/-- Single architectural step over RV64IM + RVV 1.0. Because `Rv64.decode` and
    `decodeV` are proved strictly disjoint, dispatch is unambiguous. -/
def stepWithV (s : VState) : Option VState :=
  match s.base.code s.base.pc with
  | none => none
  | some word =>
    match Rv64.decode word with
    | some instr =>
      match execInstr s.base instr with
      | none => none
      | some b' => some { s with base := b'.addCost (instrCost instr) }
    | none =>
      match decodeV word with
      | none => none
      | some vinstr =>
        match execV s vinstr with
        | none => none
        | some s' => some (s'.addCost (instrCostV vinstr))

/-- Execute `n` architectural steps over RV64IM + RVV 1.0. -/
def stepWithVN : Nat → VState → Option VState
  | 0, s => some s
  | n + 1, s =>
    match stepWithV s with
    | none => none
    | some s' => stepWithVN n s'

theorem execV_cost {s s' : VState} {i : VInstr} (h : execV s i = some s') :
    s'.base.cost = s.base.cost := by
  cases i <;> simp only [execV] at h
  · split at h
    · cases h
    · split at h
      · cases h
      · cases h; simp
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · cases h; simp [VState.setPC, VState.setVReg]
  · split at h
    · cases h
    · split at h
      · cases h
      · cases h; simp
  · split at h
    · cases h
    · split at h
      · cases h
      · cases h; simp [VState.setPC, VState.setVReg]
  · split at h
    · cases h
    · split at h
      · cases h
      · cases h; simp [VState.setPC, VState.setVReg]
  · split at h
    · cases h
    · split at h
      · cases h
      · cases h; simp [VState.setPC, VState.setVReg]
  · split at h
    · cases h
    · split at h
      · cases h; simp [VState.setPC]
      · cases h; simp [VState.setPC, VState.setVReg]
  · split at h
    · cases h
    · cases h; simp
  · split at h
    · cases h
    · cases h; simp [VState.setPC, VState.setVReg]
  · split at h
    · cases h
    · cases h; simp [VState.setPC, VState.setVReg]

theorem execV_code {s s' : VState} {i : VInstr} (h : execV s i = some s') :
    s'.base.code = s.base.code := by
  cases i <;> simp only [execV] at h
  · split at h
    · cases h
    · split at h
      · cases h
      · cases h; simp
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · cases h; simp [VState.setPC, VState.setVReg]
  · split at h
    · cases h
    · split at h
      · cases h
      · cases h; simp
  · split at h
    · cases h
    · split at h
      · cases h
      · cases h; simp [VState.setPC, VState.setVReg]
  · split at h
    · cases h
    · split at h
      · cases h
      · cases h; simp [VState.setPC, VState.setVReg]
  · split at h
    · cases h
    · split at h
      · cases h
      · cases h; simp [VState.setPC, VState.setVReg]
  · split at h
    · cases h
    · split at h
      · cases h; simp [VState.setPC]
      · cases h; simp [VState.setPC, VState.setVReg]
  · split at h
    · cases h
    · cases h; simp
  · split at h
    · cases h
    · cases h; simp [VState.setPC, VState.setVReg]
  · split at h
    · cases h
    · cases h; simp [VState.setPC, VState.setVReg]

theorem stepWithV_encodeV (s : VState) (i : VInstr)
    (hfetch : s.base.code s.base.pc = some (encodeV i)) :
    stepWithV s = (execV s i).map (fun s' => s'.addCost (instrCostV i)) := by
  unfold stepWithV
  rw [hfetch]
  dsimp only
  rw [decode_encodeV_none i]
  dsimp only
  rw [decodeV_encodeV i]
  dsimp only
  cases execV s i <;> rfl

theorem stepWithV_cost_total {s s' : VState} (h : stepWithV s = some s') :
    s'.base.cost.total = s.base.cost.total + 1 := by
  unfold stepWithV at h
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
      cases hv : decodeV w with
      | none => simp [hv] at h
      | some vi =>
        simp only [hv] at h
        cases he : execV s vi with
        | none => simp [he] at h
        | some s1 =>
          simp only [he, Option.some.injEq] at h
          subst h
          rw [VState.cost_addCost, CostVec.total_add, execV_cost he, instrCostV_total]

theorem stepWithV_cost_le {s s' : VState} (h : stepWithV s = some s') :
    s.base.cost.le s'.base.cost := by
  unfold stepWithV at h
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
      cases hv : decodeV w with
      | none => simp [hv] at h
      | some vi =>
        simp only [hv] at h
        cases he : execV s vi with
        | none => simp [he] at h
        | some s1 =>
          simp only [he, Option.some.injEq] at h
          subst h
          rw [VState.cost_addCost, execV_cost he]
          exact CostVec.le_add_right _ _

theorem stepWithV_code {s s' : VState} (h : stepWithV s = some s') :
    s'.base.code = s.base.code := by
  unfold stepWithV at h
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
      cases hv : decodeV w with
      | none => simp [hv] at h
      | some vi =>
        simp only [hv] at h
        cases he : execV s vi with
        | none => simp [he] at h
        | some s1 =>
          simp only [he, Option.some.injEq] at h
          subst h
          simp [execV_code he]

/-! ## CostVec Dominance for 2-Lane `dot_product` Kernel -/

/-- One 2-element RVV 1.0 `dot_product` inner body (`vle64` a, `vle64` b, `vmul_vv`,
    `vadd_vv`) costs `{ alu := 1, mem := 2, branch := 0, mulDiv := 1 }` (`total = 4`). -/
def vecDotPairCost : CostVec :=
  instrCostV (.vle64 .v1 .x10 true) +
  instrCostV (.vle64 .v2 .x11 true) +
  instrCostV (.vmul_vv .v3 .v1 .v2 true) +
  instrCostV (.vadd_vv .v4 .v4 .v3 true)

/-- Two scalar RV64IM `dot_product` iterations (`LD` a, `LD` b, `MUL`, `ADD` × 2) cost
    `{ alu := 2, mem := 4, branch := 0, mulDiv := 2 }` (`total = 8`). -/
def scalarDotPairCost : CostVec :=
  instrCost (.LD .x5 .x10 0#12) +
  instrCost (.LD .x6 .x11 0#12) +
  instrCost (.MUL .x7 .x5 .x6) +
  instrCost (.ADD .x12 .x12 .x7) +
  instrCost (.LD .x5 .x10 8#12) +
  instrCost (.LD .x6 .x11 8#12) +
  instrCost (.MUL .x7 .x5 .x6) +
  instrCost (.ADD .x12 .x12 .x7)

/-- RVV 1.0 strictly dominates scalar RV64IM on every 2-element `dot_product` chunk:
    component-wise `≤` on all 4 axes and strictly half the total instruction count (`4 < 8`). -/
theorem vecDotPairCost_dominates_scalar :
    vecDotPairCost.le scalarDotPairCost ∧ vecDotPairCost.total < scalarDotPairCost.total := by
  refine ⟨?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide⟩
  · decide

/-! ## Equivalence with Unified `Wrela.Isa.Rv64.step` -/

/-- Embed a `VInstr` into the unified `Rv64.ExtInstr` type. -/
def VInstr.toExt : VInstr → ExtInstr
  | .vsetvli rd rs1 vtypei      => .vsetvli rd rs1 vtypei
  | .vle64 vd rs1 vm            => .vle64 vd.toBitVec5 rs1 vm
  | .vse64 vs3 rs1 vm           => .vse64 vs3.toBitVec5 rs1 vm
  | .vadd_vv vd vs2 vs1 vm      => .vadd_vv vd.toBitVec5 vs2.toBitVec5 vs1.toBitVec5 vm
  | .vsub_vv vd vs2 vs1 vm      => .vsub_vv vd.toBitVec5 vs2.toBitVec5 vs1.toBitVec5 vm
  | .vmul_vv vd vs2 vs1 vm      => .vmul_vv vd.toBitVec5 vs2.toBitVec5 vs1.toBitVec5 vm
  | .vredsum_vs vd vs2 vs1 vm   => .vredsum_vs vd.toBitVec5 vs2.toBitVec5 vs1.toBitVec5 vm
  | .vmv_x_s rd vs2             => .vmv_x_s rd vs2.toBitVec5
  | .vmv_v_x vd rs1             => .vmv_v_x vd.toBitVec5 rs1
  | .vmv_v_i vd simm5           => .vmv_v_i vd.toBitVec5 simm5

theorem encodeExt_toExt (i : VInstr) : encodeExt i.toExt = encodeV i := by
  cases i <;> rfl

theorem instrCostExt_toExt (i : VInstr) : instrCostExt i.toExt = instrCostV i := by
  cases i <;> rfl

/-- Project the base RV64IM architectural fields of a unified `MachineState`. -/
def stripVBase (s : MachineState) : MachineState :=
  { regs := s.regs, mem := s.mem, code := s.code, pc := s.pc, cost := s.cost }

/-- Project a unified `MachineState` into a standalone `VState`. -/
def toVState (s : MachineState) : VState :=
  { base  := stripVBase s
    vregs := fun vr => let p := s.vregs vr.toBitVec5.toNat; ⟨p.1, p.2⟩
    vtype := s.vtype
    vl    := s.vl
    vill  := s.vill }

private theorem stripVBase_setReg (s : MachineState) (r : Reg) (v : Word) :
    stripVBase (s.setReg r v) = (stripVBase s).setReg r v := by
  unfold stripVBase MachineState.setReg
  split <;> rfl

private theorem stripVBase_setPC (s : MachineState) (p : Word) :
    stripVBase (s.setPC p) = (stripVBase s).setPC p := rfl

private theorem stripVBase_setMem (s : MachineState) (m : Word → BitVec 8) :
    stripVBase (s.setMem m) = (stripVBase s).setMem m := rfl

private theorem stripVBase_addCost (s : MachineState) (c : CostVec) :
    stripVBase (s.addCost c) = (stripVBase s).addCost c := rfl

private theorem stripVBase_setVReg (s : MachineState) (idx : BitVec 5) (val : Word × Word) :
    stripVBase (s.setVReg idx val) = stripVBase s := rfl

private theorem stripVBase_setVConfig (s : MachineState) (vt : BitVec 11) (vl : Nat) (vill : Bool) :
    stripVBase (s.setVConfig vt vl vill) = stripVBase s := rfl

private theorem toVState_setVReg (s : MachineState) (v : VReg) (l0 l1 : Word) :
    toVState (s.setVReg v.toBitVec5 (l0, l1)) = (toVState s).setVReg v ⟨l0, l1⟩ := by
  unfold toVState VState.setVReg MachineState.setVReg stripVBase
  dsimp only
  congr 1
  funext vr
  by_cases h : vr = v
  · subst h; simp
  · have hne : vr.toBitVec5.toNat ≠ v.toBitVec5.toNat := fun heq =>
      h (by rw [← VReg.ofBitVec5_toBitVec5 vr, ← VReg.ofBitVec5_toBitVec5 v, BitVec.eq_of_toNat_eq heq])
    simp [h, hne]

private theorem toVState_setPC (s : MachineState) (p : Word) :
    toVState (s.setPC p) = (toVState s).setPC p := rfl

private theorem toVState_addCost (s : MachineState) (c : CostVec) :
    toVState (s.addCost c) = (toVState s).addCost c := rfl

private theorem extIsConfigured_eq (s : MachineState) :
    extIsConfiguredE64M1 s = (toVState s).isConfiguredE64M1 := rfl

private theorem extLaneActive_eq (s : MachineState) (vm : Bool) (idx : Nat) :
    extLaneActive s vm idx = (toVState s).laneActive vm idx := rfl

/-- Exact single-instruction semantic equivalence between unified `Rv64.execExt`
    and `Rv64V.execV`. -/
theorem execExt_toExt_toVState (s : MachineState) (i : VInstr) :
    (execExt s i.toExt).map toVState = execV (toVState s) i := by
  have hgetReg : ∀ r, (toVState s).base.getReg r = s.getReg r := fun r => by
    unfold toVState stripVBase MachineState.getReg; rfl
  cases i with
  | vsetvli rd rs1 vtypei =>
    unfold VInstr.toExt execExt execV
    dsimp only
    change (if !isValidVTypeE64M1 vtypei then none else _).map toVState = _
    cases hv : isValidVTypeE64M1 vtypei with
    | false => rfl
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hbody : ∀ newVl : Nat,
          toVState (((s.setReg rd (BitVec.ofNat 64 newVl)).setVConfig vtypei newVl false).setPC (s.pc + 4#64)) =
          { toVState s with
            base  := ((toVState s).base.setReg rd (BitVec.ofNat 64 newVl)).setPC ((toVState s).base.pc + 4#64)
            vtype := vtypei
            vl    := newVl
            vill  := false } := fun newVl => by
        unfold toVState
        simp only [stripVBase_setPC, stripVBase_setVConfig, stripVBase_setReg,
          MachineState.vregs_setPC, MachineState.vregs_setVConfig, MachineState.vregs_setReg,
          MachineState.vtype_setPC, MachineState.vtype_setVConfig,
          MachineState.vl_setPC, MachineState.vl_setVConfig,
          MachineState.vill_setPC, MachineState.vill_setVConfig]
        rfl
      have hopt :
          (if rs1 ≠ .x0 then some (min (s.getReg rs1).toNat 2)
           else if rd ≠ .x0 then some 2
           else if extIsConfiguredE64M1 s = true then some s.vl else none) =
          (if rs1 ≠ .x0 then some (min ((toVState s).base.getReg rs1).toNat VLMAX_E64_M1)
           else if rd ≠ .x0 then some VLMAX_E64_M1
           else if (toVState s).isConfiguredE64M1 = true then some (toVState s).vl else none) := by
        rw [hgetReg, extIsConfigured_eq]; rfl
      rw [hopt]
      cases (if rs1 ≠ .x0 then some (min ((toVState s).base.getReg rs1).toNat VLMAX_E64_M1)
             else if rd ≠ .x0 then some VLMAX_E64_M1
             else if (toVState s).isConfiguredE64M1 = true then some (toVState s).vl else none) with
      | none => rfl
      | some newVl => exact congrArg some (hbody newVl)
  | vle64 vd rs1 vm =>
    have hvd0 : (vd.toBitVec5 == 0#5) = (vd == .v0) := by cases vd <;> rfl
    unfold VInstr.toExt execExt execV
    dsimp only
    rw [extIsConfigured_eq, hvd0, extLaneActive_eq, extLaneActive_eq, hgetReg]
    cases h1 : (toVState s).isConfiguredE64M1 with
    | false => rfl
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases h2 : (!vm && vd == .v0) with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases h3 : ((toVState s).laneActive vm 0 && !isValidAlignedAddr (s.getReg rs1) 8 ||
            (toVState s).laneActive vm 1 && !isValidAlignedAddr (s.getReg rs1 + 8#64) 8) with
        | true => rfl
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, toVState_setPC, toVState_setVReg]
          rfl
  | vse64 vs3 rs1 vm =>
    unfold VInstr.toExt execExt execV
    dsimp only
    rw [extIsConfigured_eq, extLaneActive_eq, extLaneActive_eq, hgetReg]
    cases h1 : (toVState s).isConfiguredE64M1 with
    | false => rfl
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases h3 : ((toVState s).laneActive vm 0 && !isValidAlignedAddr (s.getReg rs1) 8 ||
          (toVState s).laneActive vm 1 && !isValidAlignedAddr (s.getReg rs1 + 8#64) 8) with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some]
        unfold toVState stripVBase MachineState.setMem MachineState.setPC MachineState.getVReg VState.getVReg
        rfl
  | vadd_vv vd vs2 vs1 vm =>
    have hvd0 : (vd.toBitVec5 == 0#5) = (vd == .v0) := by cases vd <;> rfl
    unfold VInstr.toExt execExt execV
    dsimp only
    rw [extIsConfigured_eq, hvd0, extLaneActive_eq, extLaneActive_eq]
    cases h1 : (toVState s).isConfiguredE64M1 with
    | false => rfl
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases h2 : (!vm && vd == .v0) with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, toVState_setPC, toVState_setVReg]; rfl
  | vsub_vv vd vs2 vs1 vm =>
    have hvd0 : (vd.toBitVec5 == 0#5) = (vd == .v0) := by cases vd <;> rfl
    unfold VInstr.toExt execExt execV
    dsimp only
    rw [extIsConfigured_eq, hvd0, extLaneActive_eq, extLaneActive_eq]
    cases h1 : (toVState s).isConfiguredE64M1 with
    | false => rfl
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases h2 : (!vm && vd == .v0) with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, toVState_setPC, toVState_setVReg]; rfl
  | vmul_vv vd vs2 vs1 vm =>
    have hvd0 : (vd.toBitVec5 == 0#5) = (vd == .v0) := by cases vd <;> rfl
    unfold VInstr.toExt execExt execV
    dsimp only
    rw [extIsConfigured_eq, hvd0, extLaneActive_eq, extLaneActive_eq]
    cases h1 : (toVState s).isConfiguredE64M1 with
    | false => rfl
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases h2 : (!vm && vd == .v0) with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, toVState_setPC, toVState_setVReg]; rfl
  | vredsum_vs vd vs2 vs1 vm =>
    unfold VInstr.toExt execExt execV
    dsimp only
    rw [extIsConfigured_eq, extLaneActive_eq, extLaneActive_eq]
    cases h1 : (toVState s).isConfiguredE64M1 with
    | false => rfl
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hvl : (toVState s).vl = s.vl := rfl
      rw [hvl]
      cases h2 : (s.vl == 0) with
      | true =>
        simp only [↓reduceIte, Option.map_some]
        exact congrArg some (toVState_setPC s (s.pc + 4#64))
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, toVState_setPC, toVState_setVReg]; rfl
  | vmv_x_s rd vs2 =>
    unfold VInstr.toExt execExt execV
    dsimp only
    rw [extIsConfigured_eq]
    cases h1 : (toVState s).isConfiguredE64M1 with
    | false => rfl
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.map_some]
      unfold toVState
      simp only [stripVBase_setPC, stripVBase_setReg, MachineState.vregs_setPC, MachineState.vregs_setReg,
        MachineState.vtype_setPC, MachineState.vtype_setReg, MachineState.vl_setPC, MachineState.vl_setReg,
        MachineState.vill_setPC, MachineState.vill_setReg]
      rfl
  | vmv_v_x vd rs1 =>
    unfold VInstr.toExt execExt execV
    dsimp only
    rw [extIsConfigured_eq, hgetReg]
    cases h1 : (toVState s).isConfiguredE64M1 with
    | false => rfl
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.map_some, toVState_setPC, toVState_setVReg]; rfl
  | vmv_v_i vd simm5 =>
    unfold VInstr.toExt execExt execV
    dsimp only
    rw [extIsConfigured_eq]
    cases h1 : (toVState s).isConfiguredE64M1 with
    | false => rfl
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.map_some, toVState_setPC, toVState_setVReg]; rfl

/-- Exact single-step equivalence between unified `Rv64.step` and `Rv64V.stepWithV`
    on every encoded RVV 1.0 instruction. -/
theorem step_toVState_of_encodeV (s : MachineState) (i : VInstr)
    (hfetch : s.code s.pc = some (encodeV i)) :
    (Rv64.step s).map toVState = stepWithV (toVState s) := by
  have hfetchExt : s.code s.pc = some (encodeExt i.toExt) := by rw [encodeExt_toExt]; exact hfetch
  have hfetchV : (toVState s).base.code (toVState s).base.pc = some (encodeV i) := hfetch
  rw [step_encodeExt s i.toExt hfetchExt, stepWithV_encodeV (toVState s) i hfetchV]
  rw [Option.map_map]
  have hcomp : toVState ∘ (fun s' => s'.addCost (instrCostExt i.toExt)) =
      (fun vs' => vs'.addCost (instrCostV i)) ∘ toVState := by
    funext st; simp [toVState_addCost, instrCostExt_toExt]
  rw [hcomp, ← Option.map_map, execExt_toExt_toVState]

end Wrela.Isa.Rv64V
