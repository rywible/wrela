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

/-- Standard `vtypei` encoding for `e64, m1, ta, mu` (`vsew = 3`, `vlmul = 0`, `vta = 1`, `vma = 0`). -/
def VTYPEI_E64_M1_TAMU : BitVec 11 := 0x058#11

/-- Standard `vtypei` encoding for `e64, m1, tu, ma` (`vsew = 3`, `vlmul = 0`, `vta = 0`, `vma = 1`). -/
def VTYPEI_E64_M1_TUMA : BitVec 11 := 0x098#11

/-- Standard `vtypei` encoding for `e64, m1, ta, ma` (`vsew = 3`, `vlmul = 0`, `vta = 1`, `vma = 1`). -/
def VTYPEI_E64_M1_TAMA : BitVec 11 := 0x0d8#11

/-- Check whether `vtypei` configures a legal RVV 1.0 `SEW = 64, LMUL = 1` mode
    (`vlmul = 0`, `vsew = 3`, reserved bits `[10:8] = 0`).
    Accepts all 4 legal `vta`/`vma` policy combinations (`0x018` `tu,mu`, `0x058` `ta,mu`,
    `0x098` `tu,ma`, `0x0d8` `ta,ma`), matching RVV 1.0 §3.4 & `qemu-riscv64` verbatim
    (leaving inactive tail/masked lanes undisturbed, which is a legal RVV 1.0 §3.4.3
    implementation of both undisturbed and agnostic policies), while setting `vill = true`
    on any reserved bit (`[10:8] ≠ 0`) or unsupported `SEW`/`LMUL`. -/
def isValidVTypeE64M1 (vtypei : BitVec 11) : Bool :=
  (vtypei.extractLsb' 0 3 == 0#3) &&
  (vtypei.extractLsb' 3 3 == 3#3) &&
  (vtypei.extractLsb' 8 3 == 0#3)

theorem isValidVTypeE64M1_tumu : isValidVTypeE64M1 VTYPEI_E64_M1_TUMU = true := rfl
theorem isValidVTypeE64M1_tamu : isValidVTypeE64M1 VTYPEI_E64_M1_TAMU = true := rfl
theorem isValidVTypeE64M1_tuma : isValidVTypeE64M1 VTYPEI_E64_M1_TUMA = true := rfl
theorem isValidVTypeE64M1_tama : isValidVTypeE64M1 VTYPEI_E64_M1_TAMA = true := rfl

theorem isValidVTypeE64M1_reserved_false : isValidVTypeE64M1 0x118#11 = false := rfl
theorem isValidVTypeE64M1_bad_sew_false  : isValidVTypeE64M1 0x020#11 = false := rfl
theorem isValidVTypeE64M1_bad_lmul_false : isValidVTypeE64M1 0x019#11 = false := rfl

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
    - Supported configurations accept all 4 legal `e64, m1` `vta`/`vma` policy combinations
      (`0x018` `tu,mu`, `0x058` `ta,mu`, `0x098` `tu,ma`, `0x0d8` `ta,ma`), matching
      RVV 1.0 §3.4 & `qemu-riscv64` verbatim. Inactive tail and masked-off elements are
      left undisturbed, which is an architecturally permitted RVV 1.0 §3.4.3 behavior for
      both undisturbed and agnostic policies and matches `qemu-riscv64`.
    - Per RVV 1.0 Section 6.1 & 3.4.3, `vsetvli` on any truly reserved or unsupported
      `vtypei` (nonzero reserved bits `[10:8]` or unsupported SEW/LMUL) or
      `vsetvli x0, x0, vtypei` when `!isConfiguredE64M1` does NOT trap: it advances
      `pc := pc + 4` and sets `vill := true, vtype := 0#11, vl := 0, rd := 0#64`.
      Subsequent vector instructions trap (`none`) while `vill = true` until a valid
      `vsetvli` re-configures `vtype`.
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
      some { s with
        base  := (s.base.setReg rd 0#64).setPC pc4
        vtype := 0#11
        vl    := 0
        vill  := true }
    else if rs1 ≠ .x0 then
      let newVl := min (s.base.getReg rs1).toNat VLMAX_E64_M1
      some { s with
        base  := (s.base.setReg rd (BitVec.ofNat 64 newVl)).setPC pc4
        vtype := vtypei
        vl    := newVl
        vill  := false }
    else if rd ≠ .x0 then
      some { s with
        base  := (s.base.setReg rd (BitVec.ofNat 64 VLMAX_E64_M1)).setPC pc4
        vtype := vtypei
        vl    := VLMAX_E64_M1
        vill  := false }
    else if s.isConfiguredE64M1 then
      some { s with
        base  := (s.base.setReg rd (BitVec.ofNat 64 s.vl)).setPC pc4
        vtype := vtypei
        vl    := s.vl
        vill  := false }
    else
      some { s with
        base  := (s.base.setReg rd 0#64).setPC pc4
        vtype := 0#11
        vl    := 0
        vill  := true }
  | .vle64 vd rs1 vm =>
    if !s.isConfiguredE64M1 then none
    else if !vm && vd == .v0 then none
    else
      let act0 := s.laneActive vm 0
      let act1 := s.laneActive vm 1
      let addr0 := s.base.getReg rs1
      let addr1 := addr0 + 8#64
      if (act0 && !isValidAlignedAddrIn s.base.ramEnd addr0 8) || (act1 && !isValidAlignedAddrIn s.base.ramEnd addr1 8) then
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
      if (act0 && !isValidAlignedAddrIn s.base.ramEnd addr0 8) || (act1 && !isValidAlignedAddrIn s.base.ramEnd addr1 8) then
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
  all_goals
    repeat (any_goals split at h)
    all_goals
      cases h <;> simp [VState.setPC, VState.setVReg]

theorem execV_code {s s' : VState} {i : VInstr} (h : execV s i = some s') :
    s'.base.code = s.base.code := by
  cases i <;> simp only [execV] at h
  all_goals
    repeat (any_goals split at h)
    all_goals
      cases h <;> simp [VState.setPC, VState.setVReg]

/-- Per RVV 1.0 §6.1 & §3.4.3: `vsetvli` with any unsupported `vtypei` does NOT trap —
    it advances `pc := pc + 4` and sets `vill := true, vtype := 0#11, vl := 0, rd := 0#64`. -/
theorem execV_vsetvli_invalid_sets_vill (s : VState) (rd rs1 : Reg) (vtypei : BitVec 11)
    (hbad : isValidVTypeE64M1 vtypei = false) :
    execV s (.vsetvli rd rs1 vtypei) =
      some { s with
        base  := (s.base.setReg rd 0#64).setPC (s.base.pc + 4#64)
        vtype := 0#11
        vl    := 0
        vill  := true } := by
  simp [execV, hbad]

/-- Per RVV 1.0 §6.2: `vsetvli x0, x0, vtypei` when unconfigured (`!isConfiguredE64M1`)
    does NOT trap — it advances `pc := pc + 4` and sets `vill := true, vtype := 0#11, vl := 0`. -/
theorem execV_vsetvli_x0_x0_unconfigured_sets_vill (s : VState) (vtypei : BitVec 11)
    (hcfg : s.isConfiguredE64M1 = false) :
    execV s (.vsetvli .x0 .x0 vtypei) =
      some { s with
        base  := (s.base.setReg .x0 0#64).setPC (s.base.pc + 4#64)
        vtype := 0#11
        vl    := 0
        vill  := true } := by
  cases hvt : isValidVTypeE64M1 vtypei <;> simp [execV, hvt, hcfg]

/-- Any subsequent vector arithmetic instruction traps (`none`) while `vill = true`. -/
theorem execV_vadd_traps_when_vill (s : VState) (vd vs2 vs1 : VReg) (vm : Bool)
    (hvill : s.vill = true) :
    execV s (.vadd_vv vd vs2 vs1 vm) = none := by
  simp [execV, VState.isConfiguredE64M1, hvill]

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

/-! ## Real Encoded-Kernel `stepN` Dominance: RVV 1.0 vs Scalar RV64IM `dot_product` (Audit-B #16) -/

/-- Pure specification of 64-bit wrapping dot product over two word lists. -/
def dotProductList : List Word → List Word → Word
  | x :: xs, y :: ys => x * y + dotProductList xs ys
  | _, _ => 0#64

/-- Indexed tail-recursive dot product over slices starting at index `k` of length `rem`. -/
def dotProductAux (a b : List Word) : Nat → Nat → Word → Word
  | 0, _, acc => acc
  | rem + 1, k, acc => dotProductAux a b rem (k + 1) (acc + a.getD k 0#64 * b.getD k 0#64)

private theorem dotProductAux_add_acc (a b : List Word) (rem k : Nat) (acc1 acc2 : Word) :
    dotProductAux a b rem k (acc1 + acc2) = acc1 + dotProductAux a b rem k acc2 := by
  induction rem generalizing k acc2 with
  | zero => rfl
  | succ rem' ih =>
    simp only [dotProductAux]
    rw [BitVec.add_assoc acc1 acc2 _, ih]

private theorem dotProductAux_eq_dotProductList_drop (a b : List Word) (k : Nat)
    (hlen : a.length = b.length) (hk : k ≤ a.length) :
    dotProductAux a b (a.length - k) k 0#64 = dotProductList (a.drop k) (b.drop k) := by
  have hgen : ∀ rem, k + rem = a.length →
      dotProductAux a b rem k 0#64 = dotProductList (a.drop k) (b.drop k) := by
    intro rem
    induction rem generalizing k with
    | zero =>
      intro hsum
      have hka : k = a.length := by omega
      have hkb : k = b.length := by omega
      simp [dotProductAux, List.drop_eq_nil_of_le (Nat.le_of_eq hka.symm),
            List.drop_eq_nil_of_le (Nat.le_of_eq hkb.symm), dotProductList]
    | succ rem' ih =>
      intro hsum
      have hk_a : k < a.length := by omega
      have hk_b : k < b.length := by omega
      rw [List.drop_eq_getElem_cons hk_a, List.drop_eq_getElem_cons hk_b]
      simp only [dotProductAux, dotProductList, BitVec.zero_add]
      have hgeta : a.getD k 0#64 = a[k]'hk_a := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_a]
      have hgetb : b.getD k 0#64 = b[k]'hk_b := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_b]
      rw [hgeta, hgetb]
      conv => lhs; rw [← BitVec.add_zero (a[k]'hk_a * b[k]'hk_b)]
      rw [dotProductAux_add_acc, ih (k + 1) (by omega) (by omega)]
  exact hgen (a.length - k) (by omega)

private theorem dotProductAux_eq_dotProductList (a b : List Word) (hlen : a.length = b.length) :
    dotProductAux a b a.length 0 0#64 = dotProductList a b := by
  have h := dotProductAux_eq_dotProductList_drop a b 0 hlen (Nat.zero_le _)
  simpa using h

/-- Encoded 13-word scalar RV64IM `dot_product` binary:
    prologue (`SLLI`, `ADD`, `ADDI`), scalar loop (`LD`, `LD`, `MUL`, `ADD`,
    pointer increments `ADDI +8`, counter `ADDI -1`, `BNE`), and epilogue (`ADDI`, `JALR`). -/
def scalarDotProg : List InstWord :=
  [ encode (.SLLI .x6  .x11 3#6)
  , encode (.ADD  .x7  .x10 .x6)
  , encode (.ADDI .x12 .x0  0#12)
  , encode (.LD   .x5  .x10 0#12)
  , encode (.LD   .x6  .x7  0#12)
  , encode (.MUL  .x5  .x5  .x6)
  , encode (.ADD  .x12 .x12 .x5)
  , encode (.ADDI .x10 .x10 8#12)
  , encode (.ADDI .x7  .x7  8#12)
  , encode (.ADDI .x11 .x11 0xfff#12)
  , encode (.BNE  .x11 .x0  (BitVec.ofNat 13 (8192 - 28)))
  , encode (.ADDI .x10 .x12 0#12)
  , encode (.JALR .x0  .x1  0#12) ]

/-- Encoded 22-word RVV 1.0 (`VLEN=128, SEW=64, LMUL=1, tu, mu`) `dot_product` binary:
    prologue + first 2-lane chunk (`SLLI`, `ADD`, `vsetvli`, `vle64` × 2, `vmul.vv`, `SUB`, `BEQ`),
    vector loop (`ADDI +16` × 2, `vsetvli`, `vle64` × 2, `vmul.vv`, `vadd.vv`, `SUB`, `BNE`),
    VLMAX restore (`vsetvli x5, x0, 0x018`), horizontal reduction (`vmv.v.i`, `vredsum.vs`,
    `vmv.x.s`), and return (`JALR`). -/
def rvvDotProg : List InstWord :=
  [ encode    (.SLLI .x6  .x11 3#6)
  , encode    (.ADD  .x7  .x10 .x6)
  , encodeExt (.vsetvli .x5 .x11 VTYPEI_E64_M1_TUMU)
  , encodeExt (.vle64 1#5 .x10 true)
  , encodeExt (.vle64 2#5 .x7  true)
  , encodeExt (.vmul_vv 4#5 1#5 2#5 true)
  , encode    (.SUB  .x11 .x11 .x5)
  , encode    (.BEQ  .x11 .x0  44#13)
  , encode    (.ADDI .x10 .x10 16#12)
  , encode    (.ADDI .x7  .x7  16#12)
  , encodeExt (.vsetvli .x5 .x11 VTYPEI_E64_M1_TUMU)
  , encodeExt (.vle64 1#5 .x10 true)
  , encodeExt (.vle64 2#5 .x7  true)
  , encodeExt (.vmul_vv 3#5 1#5 2#5 true)
  , encodeExt (.vadd_vv 4#5 4#5 3#5 true)
  , encode    (.SUB  .x11 .x11 .x5)
  , encode    (.BNE  .x11 .x0  (BitVec.ofNat 13 (8192 - 32)))
  , encodeExt (.vsetvli .x5 .x0 VTYPEI_E64_M1_TUMU)
  , encodeExt (.vmv_v_i 5#5 0#5)
  , encodeExt (.vredsum_vs 4#5 4#5 5#5 true)
  , encodeExt (.vmv_x_s .x10 4#5)
  , encode    (.JALR .x0  .x1  0#12) ]

/-- Standard flat-memory ABI initial state for running an encoded `dot_product` binary on
    arrays `a, b` stored contiguously at `IN_BASE`: `x1 = HALT_ADDR`, `x10 = IN_BASE`,
    `x11 = a.length`. -/
def initDotKernelState (prog : List InstWord) (a b : List Word) : MachineState :=
  { regs := fun
      | .x1  => HALT_ADDR
      | .x10 => IN_BASE
      | .x11 => BitVec.ofNat 64 a.length
      | _    => 0#64
    mem  := initMemWords IN_BASE (a ++ b)
    code := loadWords CODE_BASE prog
    pc   := CODE_BASE
    cost := CostVec.zero }

private theorem dot_mk_reg {s : MachineState} {rd : Reg} {v pc' : Word} {c : CostVec}
    (hrd : rd ≠ .x0)
    (hstep : step s = some (((s.setReg rd v).setPC pc').addCost c)) :
    ∃ s', step s = some s' ∧ s'.pc = pc' ∧ s'.code = s.code ∧ s'.mem = s.mem ∧
      s'.cost = s.cost + c ∧ (∀ r, s'.getReg r = if r = rd then v else s.getReg r) ∧
      (∀ idx, s'.getVReg idx = s.getVReg idx) ∧
      s'.vl = s.vl ∧ s'.vtype = s.vtype ∧ s'.vill = s.vill :=
  ⟨_, hstep, rfl, by simp, by simp, by simp,
   fun r => by by_cases h : r = rd <;> simp [h, hrd],
   fun idx => by simp, by simp, by simp, by simp⟩

private theorem dot_mk_pc {s : MachineState} {pc' : Word} {c : CostVec}
    (hstep : step s = some ((s.setPC pc').addCost c)) :
    ∃ s', step s = some s' ∧ s'.pc = pc' ∧ s'.code = s.code ∧ s'.mem = s.mem ∧
      s'.cost = s.cost + c ∧ (∀ r, s'.getReg r = s.getReg r) ∧
      (∀ idx, s'.getVReg idx = s.getVReg idx) ∧
      s'.vl = s.vl ∧ s'.vtype = s.vtype ∧ s'.vill = s.vill :=
  ⟨_, hstep, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, rfl, rfl, rfl⟩

private theorem dot_mk_reg_clearLr {s : MachineState} {rd : Reg} {v pc' : Word} {c : CostVec}
    (hrd : rd ≠ .x0)
    (hstep : step s = some ((((s.setReg rd v).setPC pc').clearLrReservation).addCost c)) :
    ∃ s', step s = some s' ∧ s'.pc = pc' ∧ s'.code = s.code ∧ s'.mem = s.mem ∧
      s'.cost = s.cost + c ∧ (∀ r, s'.getReg r = if r = rd then v else s.getReg r) ∧
      (∀ idx, s'.getVReg idx = s.getVReg idx) ∧
      s'.vl = s.vl ∧ s'.vtype = s.vtype ∧ s'.vill = s.vill :=
  ⟨_, hstep, rfl, by simp, by simp, by simp,
   fun r => by by_cases h : r = rd <;> simp [h, hrd],
   fun idx => by simp, by simp, by simp, by simp⟩

private theorem dot_mk_vsetvli {s : MachineState} {rd : Reg} {v pc' : Word}
    {vt : BitVec 11} {newVl : Nat} {c : CostVec}
    (hrd : rd ≠ .x0)
    (hstep : step s = some (((((s.setReg rd v).setVConfig vt newVl false).setPC pc').clearLrReservation).addCost c)) :
    ∃ s', step s = some s' ∧ s'.pc = pc' ∧ s'.code = s.code ∧ s'.mem = s.mem ∧
      s'.cost = s.cost + c ∧ (∀ r, s'.getReg r = if r = rd then v else s.getReg r) ∧
      (∀ idx, s'.getVReg idx = s.getVReg idx) ∧
      s'.vl = newVl ∧ s'.vtype = vt ∧ s'.vill = false :=
  ⟨_, hstep, rfl, by simp, by simp, by simp,
   fun r => by by_cases h : r = rd <;> simp [h, hrd],
   fun idx => by simp, by simp, by simp, by simp⟩

private theorem dot_mk_vreg {s : MachineState} {vd : BitVec 5} {val : Word × Word}
    {pc' : Word} {c : CostVec}
    (hstep : step s = some ((((s.setVReg vd val).setPC pc').clearLrReservation).addCost c)) :
    ∃ s', step s = some s' ∧ s'.pc = pc' ∧ s'.code = s.code ∧ s'.mem = s.mem ∧
      s'.cost = s.cost + c ∧ (∀ r, s'.getReg r = s.getReg r) ∧
      (∀ idx, s'.getVReg idx = if idx = vd then val else s.getVReg idx) ∧
      s'.vl = s.vl ∧ s'.vtype = s.vtype ∧ s'.vill = s.vill :=
  ⟨_, hstep, rfl, rfl, rfl, rfl, fun _ => rfl,
   fun idx => by by_cases h : idx = vd <;> simp [h], rfl, rfl, rfl⟩

private theorem dot_ptr_toNat (k : Nat) (hk : k ≤ 1024) :
    (IN_BASE + BitVec.ofNat 64 (8 * k)).toNat = IN_BASE.toNat + 8 * k := by
  have hb : IN_BASE.toNat = 0x40000000 := rfl
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem dot_ptr_valid (k : Nat) (hk : k < 1024) :
    isValidAlignedAddr (IN_BASE + BitVec.ofNat 64 (8 * k)) 8 = true := by
  rw [isValidAlignedAddr_eq_true, dot_ptr_toNat k (by omega)]
  have hb : IN_BASE.toNat = 0x40000000 := rfl
  have hr : RAM_BASE.toNat = 0x40000000 := rfl
  have he : RAM_END.toNat = 0x40010000 := rfl
  omega

private theorem dot_ptr_add8 (k : Nat) (hk : k < 1024) :
    (IN_BASE + BitVec.ofNat 64 (8 * k)) + 8#64 = IN_BASE + BitVec.ofNat 64 (8 * (k + 1)) := by
  apply BitVec.eq_of_toNat_eq
  have hb : IN_BASE.toNat = 0x40000000 := rfl
  have h8 : (8#64 : Word).toNat = 8 := rfl
  rw [BitVec.toNat_add, dot_ptr_toNat k (by omega), h8, dot_ptr_toNat (k + 1) hk,
      Nat.mod_eq_of_lt (by omega)]
  omega

private theorem dot_ptr_add8_imm (k : Nat) (hk : k < 1024) :
    (IN_BASE + BitVec.ofNat 64 (8 * k)) + BitVec.signExtend 64 8#12 =
      IN_BASE + BitVec.ofNat 64 (8 * (k + 1)) := by
  have h8 : BitVec.signExtend 64 8#12 = 8#64 := rfl
  rw [h8]; exact dot_ptr_add8 k hk

private theorem dot_ptr_add16_imm (k : Nat) (hk : k + 2 ≤ 1024) :
    (IN_BASE + BitVec.ofNat 64 (8 * k)) + BitVec.signExtend 64 16#12 =
      IN_BASE + BitVec.ofNat 64 (8 * (k + 2)) := by
  apply BitVec.eq_of_toNat_eq
  have hb : IN_BASE.toNat = 0x40000000 := rfl
  have h16 : (BitVec.signExtend 64 16#12).toNat = 16 := rfl
  rw [BitVec.toNat_add, dot_ptr_toNat k (by omega), h16, dot_ptr_toNat (k + 2) hk,
      Nat.mod_eq_of_lt (by omega)]
  omega

private theorem dot_sll3_mul8 (n : Nat) (hn : n ≤ 1024) :
    BitVec.ofNat 64 n <<< 3 = BitVec.ofNat 64 (8 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem dot_bv64_toNat_lt (k : Nat) (hk : k ≤ 1024) :
    (BitVec.ofNat 64 k).toNat = k := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem dot_bv64_sub (a b : Nat) (hba : b ≤ a) (ha : a ≤ 1024) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, dot_bv64_toNat_lt a ha, dot_bv64_toNat_lt b (by omega),
      dot_bv64_toNat_lt (a - b) (by omega)]
  omega

private theorem dot_bv64_add_neg1 (k : Nat) (h1 : 1 ≤ k) (hk : k ≤ 1024) :
    BitVec.ofNat 64 k + BitVec.signExtend 64 0xfff#12 = BitVec.ofNat 64 (k - 1) := by
  apply BitVec.eq_of_toNat_eq
  have hm1 : (BitVec.signExtend 64 0xfff#12).toNat = 2 ^ 64 - 1 := rfl
  rw [BitVec.toNat_add, dot_bv64_toNat_lt k hk, hm1, dot_bv64_toNat_lt (k - 1) (by omega)]
  omega

private theorem dot_read_a (a b : List Word) (k : Nat) (hk : k < a.length)
    (hsum : a.length + b.length ≤ 1024) :
    readDword (initMemWords IN_BASE (a ++ b)) (IN_BASE + BitVec.ofNat 64 (8 * k)) =
      a.getD k 0#64 := by
  rw [readDword_initMemWords IN_BASE (a ++ b) k (by simp; omega) (by simp; omega),
      List.getElem_append_left hk]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]

private theorem dot_read_b (a b : List Word) (k : Nat) (hlen : a.length = b.length)
    (hk : k < a.length) (hsum : a.length + b.length ≤ 1024) :
    readDword (initMemWords IN_BASE (a ++ b)) (IN_BASE + BitVec.ofNat 64 (8 * (a.length + k))) =
      b.getD k 0#64 := by
  have hbk : k < b.length := by omega
  rw [readDword_initMemWords IN_BASE (a ++ b) (a.length + k) (by simp; omega) (by simp; omega),
      List.getElem_append_right (Nat.le_add_right _ _)]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hbk]

private theorem dot_bv_add3 (a b c : Word) : (a + c) + b = (a + b) + c := by
  rw [BitVec.add_assoc, BitVec.add_comm c b, ← BitVec.add_assoc]

private theorem dot_bv_add4 (a b c d : Word) : (a + c) + (b + d) = ((a + b) + c) + d := by
  rw [← BitVec.add_assoc, dot_bv_add3 a b c, BitVec.add_assoc, BitVec.add_assoc]

private theorem dot_costVec_add_mk (a1 m1 b1 d1 a2 m2 b2 d2 : Nat) :
    ({ alu := a1, mem := m1, branch := b1, mulDiv := d1 } : CostVec) +
      { alu := a2, mem := m2, branch := b2, mulDiv := d2 } =
    { alu := a1 + a2, mem := m1 + m2, branch := b1 + b2, mulDiv := d1 + d2 } := rfl

private theorem dot_isCfg (s : MachineState)
    (hvill : s.vill = false) (hvt : s.vtype = VTYPEI_E64_M1_TUMU) (hvl : s.vl ≤ 2) :
    extIsConfiguredE64M1 s = true := by
  unfold extIsConfiguredE64M1
  rw [hvill, hvt]
  have hv : extIsValidVTypeE64M1 VTYPEI_E64_M1_TUMU = true := rfl
  simp [hv, hvl]

/-- Exact multi-step `stepN` execution theorem for the encoded scalar RV64IM `scalarDotProg`
    binary: halts at `HALT_ADDR` in `8*n + 5` steps with `x10 = dotProductList a b` and exact
    4-axis cost `{ alu := 4*n + 4, mem := 2*n, branch := n + 1, mulDiv := n }`. -/
theorem scalarDotProg_exec (a b : List Word)
    (hlen : a.length = b.length) (hpos : 1 ≤ a.length) (hbound : a.length + b.length ≤ 1024) :
    ∃ sScal,
      stepN (8 * a.length + 5) (initDotKernelState scalarDotProg a b) = some sScal ∧
      sScal.pc = HALT_ADDR ∧
      sScal.getReg .x10 = dotProductList a b ∧
      sScal.cost = { alu := 4 * a.length + 4, mem := 2 * a.length, branch := a.length + 1, mulDiv := a.length } := by
  have hc0  : loadWords CODE_BASE scalarDotProg (CODE_BASE + BitVec.ofNat 64 (4 * 0))  = some (encode (.SLLI .x6 .x11 3#6)) := by rw [loadWords_at _ _ 0 (by decide)]; rfl
  have hc1  : loadWords CODE_BASE scalarDotProg (CODE_BASE + BitVec.ofNat 64 (4 * 1))  = some (encode (.ADD .x7 .x10 .x6)) := by rw [loadWords_at _ _ 1 (by decide)]; rfl
  have hc2  : loadWords CODE_BASE scalarDotProg (CODE_BASE + BitVec.ofNat 64 (4 * 2))  = some (encode (.ADDI .x12 .x0 0#12)) := by rw [loadWords_at _ _ 2 (by decide)]; rfl
  have hc3  : loadWords CODE_BASE scalarDotProg (CODE_BASE + BitVec.ofNat 64 (4 * 3))  = some (encode (.LD .x5 .x10 0#12)) := by rw [loadWords_at _ _ 3 (by decide)]; rfl
  have hc4  : loadWords CODE_BASE scalarDotProg (CODE_BASE + BitVec.ofNat 64 (4 * 4))  = some (encode (.LD .x6 .x7 0#12)) := by rw [loadWords_at _ _ 4 (by decide)]; rfl
  have hc5  : loadWords CODE_BASE scalarDotProg (CODE_BASE + BitVec.ofNat 64 (4 * 5))  = some (encode (.MUL .x5 .x5 .x6)) := by rw [loadWords_at _ _ 5 (by decide)]; rfl
  have hc6  : loadWords CODE_BASE scalarDotProg (CODE_BASE + BitVec.ofNat 64 (4 * 6))  = some (encode (.ADD .x12 .x12 .x5)) := by rw [loadWords_at _ _ 6 (by decide)]; rfl
  have hc7  : loadWords CODE_BASE scalarDotProg (CODE_BASE + BitVec.ofNat 64 (4 * 7))  = some (encode (.ADDI .x10 .x10 8#12)) := by rw [loadWords_at _ _ 7 (by decide)]; rfl
  have hc8  : loadWords CODE_BASE scalarDotProg (CODE_BASE + BitVec.ofNat 64 (4 * 8))  = some (encode (.ADDI .x7 .x7 8#12)) := by rw [loadWords_at _ _ 8 (by decide)]; rfl
  have hc9  : loadWords CODE_BASE scalarDotProg (CODE_BASE + BitVec.ofNat 64 (4 * 9))  = some (encode (.ADDI .x11 .x11 0xfff#12)) := by rw [loadWords_at _ _ 9 (by decide)]; rfl
  have hc10 : loadWords CODE_BASE scalarDotProg (CODE_BASE + BitVec.ofNat 64 (4 * 10)) = some (encode (.BNE .x11 .x0 (BitVec.ofNat 13 (8192 - 28)))) := by rw [loadWords_at _ _ 10 (by decide)]; rfl
  have hc11 : loadWords CODE_BASE scalarDotProg (CODE_BASE + BitVec.ofNat 64 (4 * 11)) = some (encode (.ADDI .x10 .x12 0#12)) := by rw [loadWords_at _ _ 11 (by decide)]; rfl
  have hc12 : loadWords CODE_BASE scalarDotProg (CODE_BASE + BitVec.ofNat 64 (4 * 12)) = some (encode (.JALR .x0 .x1 0#12)) := by rw [loadWords_at _ _ 12 (by decide)]; rfl
  -- Scalar loop induction on `rem >= 1`
  have hloop : ∀ (rem : Nat) (s : MachineState) (k : Nat) (acc : Word),
      1 ≤ rem → k + rem = a.length →
      s.code = loadWords CODE_BASE scalarDotProg →
      s.mem = initMemWords IN_BASE (a ++ b) →
      s.pc = CODE_BASE + 12#64 →
      s.getReg .x1 = HALT_ADDR →
      s.getReg .x10 = IN_BASE + BitVec.ofNat 64 (8 * k) →
      s.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * (a.length + k)) →
      s.getReg .x11 = BitVec.ofNat 64 rem →
      s.getReg .x12 = acc →
      ∃ s', stepN (8 * rem) s = some s' ∧
        s'.pc = CODE_BASE + 44#64 ∧
        s'.code = loadWords CODE_BASE scalarDotProg ∧
        s'.getReg .x1 = HALT_ADDR ∧
        s'.getReg .x12 = dotProductAux a b rem k acc ∧
        s'.cost = s.cost + { alu := 4 * rem, mem := 2 * rem, branch := rem, mulDiv := rem } := by
    intro rem
    induction rem with
    | zero => intro _ _ _ h1; omega
    | succ rem' ih =>
      intro s k acc _ hsum hsc hsm hpc hx1 hx10 hx7 hx11 hx12
      have hk_lt : k < a.length := by omega
      have hadd0 : ∀ x : Word, x + BitVec.signExtend 64 0#12 = x := fun x => by
        change x + 0#64 = x; exact BitVec.add_zero x
      obtain ⟨s1, hs1, hp1', hcd1', hm1', hco1, hr1, _, _, _, _⟩ :=
        dot_mk_reg (by decide)
          (step_LD s .x5 .x10 0#12 (by rw [hsc, hpc]; exact hc3)
            (by rw [hx10, hadd0]; exact dot_ptr_valid k (by omega)))
      have hp1 : s1.pc = CODE_BASE + 16#64 := by rw [hp1', hpc]; rfl
      have hcd1 : s1.code = loadWords CODE_BASE scalarDotProg := by rw [hcd1', hsc]
      have hx7_1 : s1.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * (a.length + k)) := by simp [hr1, hx7]
      have hx5_1 : s1.getReg .x5 = a.getD k 0#64 := by
        rw [hr1]; simp only [↓reduceIte, hx10, hadd0, hsm]; exact dot_read_a a b k hk_lt hbound
      obtain ⟨s2, hs2, hp2', hcd2', hm2', hco2, hr2, _, _, _, _⟩ :=
        dot_mk_reg (by decide)
          (step_LD s1 .x6 .x7 0#12 (by rw [hcd1, hp1]; exact hc4)
            (by rw [hx7_1, hadd0]; exact dot_ptr_valid (a.length + k) (by omega)))
      have hp2 : s2.pc = CODE_BASE + 20#64 := by rw [hp2', hp1]; rfl
      have hcd2 : s2.code = loadWords CODE_BASE scalarDotProg := by rw [hcd2', hcd1]
      have hx6_2 : s2.getReg .x6 = b.getD k 0#64 := by
        rw [hr2]; simp only [↓reduceIte, hx7_1, hadd0, hm1', hsm]; exact dot_read_b a b k hlen hk_lt hbound
      obtain ⟨s3, hs3, hp3', hcd3', hm3', hco3, hr3, _, _, _, _⟩ :=
        dot_mk_reg (by decide) (step_MUL s2 .x5 .x5 .x6 (by rw [hcd2, hp2]; exact hc5))
      have hp3 : s3.pc = CODE_BASE + 24#64 := by rw [hp3', hp2]; rfl
      have hcd3 : s3.code = loadWords CODE_BASE scalarDotProg := by rw [hcd3', hcd2]
      have hx5_3 : s3.getReg .x5 = a.getD k 0#64 * b.getD k 0#64 := by
        rw [hr3]; simp only [↓reduceIte]; rw [hx6_2, hr2]
        simp only [show Reg.x5 ≠ Reg.x6 by decide, ↓reduceIte, hx5_1]
      obtain ⟨s4, hs4, hp4', hcd4', hm4', hco4, hr4, _, _, _, _⟩ :=
        dot_mk_reg (by decide) (step_ADD s3 .x12 .x12 .x5 (by rw [hcd3, hp3]; exact hc6))
      have hp4 : s4.pc = CODE_BASE + 28#64 := by rw [hp4', hp3]; rfl
      have hcd4 : s4.code = loadWords CODE_BASE scalarDotProg := by rw [hcd4', hcd3]
      have hx12_4 : s4.getReg .x12 = acc + a.getD k 0#64 * b.getD k 0#64 := by
        rw [hr4]; simp only [↓reduceIte]; rw [hx5_3]
        rw [hr3]; simp only [show Reg.x12 ≠ Reg.x5 by decide, ↓reduceIte]
        rw [hr2]; simp only [show Reg.x12 ≠ Reg.x6 by decide, ↓reduceIte]
        rw [hr1]; simp only [show Reg.x12 ≠ Reg.x5 by decide, ↓reduceIte, hx12]
      obtain ⟨s5, hs5, hp5', hcd5', hm5', hco5, hr5, _, _, _, _⟩ :=
        dot_mk_reg (by decide) (step_ADDI s4 .x10 .x10 8#12 (by rw [hcd4, hp4]; exact hc7))
      have hp5 : s5.pc = CODE_BASE + 32#64 := by rw [hp5', hp4]; rfl
      have hcd5 : s5.code = loadWords CODE_BASE scalarDotProg := by rw [hcd5', hcd4]
      have hx10_5 : s5.getReg .x10 = IN_BASE + BitVec.ofNat 64 (8 * (k + 1)) := by
        rw [hr5]; simp only [↓reduceIte, hr4, hr3, hr2, hr1, reduceCtorEq, hx10]
        exact dot_ptr_add8_imm k (by omega)
      obtain ⟨s6, hs6, hp6', hcd6', hm6', hco6, hr6, _, _, _, _⟩ :=
        dot_mk_reg (by decide) (step_ADDI s5 .x7 .x7 8#12 (by rw [hcd5, hp5]; exact hc8))
      have hp6 : s6.pc = CODE_BASE + 36#64 := by rw [hp6', hp5]; rfl
      have hcd6 : s6.code = loadWords CODE_BASE scalarDotProg := by rw [hcd6', hcd5]
      have hx7_6 : s6.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * (a.length + (k + 1))) := by
        rw [hr6]; simp only [↓reduceIte, hr5, hr4, hr3, hr2, hr1, reduceCtorEq, hx7]
        have h := dot_ptr_add8_imm (a.length + k) (by omega)
        rw [show a.length + k + 1 = a.length + (k + 1) by omega] at h; exact h
      obtain ⟨s7, hs7, hp7', hcd7', hm7', hco7, hr7, _, _, _, _⟩ :=
        dot_mk_reg (by decide) (step_ADDI s6 .x11 .x11 0xfff#12 (by rw [hcd6, hp6]; exact hc9))
      have hp7 : s7.pc = CODE_BASE + 40#64 := by rw [hp7', hp6]; rfl
      have hcd7 : s7.code = loadWords CODE_BASE scalarDotProg := by rw [hcd7', hcd6]
      have hx11_7 : s7.getReg .x11 = BitVec.ofNat 64 rem' := by
        rw [hr7]; simp only [↓reduceIte, hr6, hr5, hr4, hr3, hr2, hr1, reduceCtorEq, hx11]
        exact dot_bv64_add_neg1 (rem' + 1) (by omega) (by omega)
      obtain ⟨s8, hs8, hp8', hcd8', hm8', hco8, hr8, _, _, _, _⟩ :=
        dot_mk_pc
          (step_BNE s7 .x11 .x0 (BitVec.ofNat 13 (8192 - 28)) (by rw [hcd7, hp7]; exact hc10)
            (by decide) (fun _ => by rw [hp7]; rfl))
      have hrun8 : stepN 8 s = some s8 := by
        rw [stepN_cons 7 s s1 hs1, stepN_cons 6 s1 s2 hs2, stepN_cons 5 s2 s3 hs3,
            stepN_cons 4 s3 s4 hs4, stepN_cons 3 s4 s5 hs5, stepN_cons 2 s5 s6 hs6,
            stepN_cons 1 s6 s7 hs7, stepN_cons 0 s7 s8 hs8, stepN_zero]
      have hcost8 : s8.cost = s.cost + { alu := 4, mem := 2, branch := 1, mulDiv := 1 } := by
        rw [hco8, hco7, hco6, hco5, hco4, hco3, hco2, hco1]
        simp only [CostVec.add_assoc]; rfl
      cases rem' with
      | zero =>
        have hne_f : (s7.getReg .x11 != s7.getReg .x0) = false := by rw [hx11_7]; rfl
        have hpc_exit : s8.pc = CODE_BASE + 44#64 := by
          rw [hp8', hne_f]; simp only [Bool.false_eq_true, ↓reduceIte, hp7]; rfl
        refine ⟨s8, hrun8, hpc_exit, by rw [hcd8', hcd7],
          by simp [hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx1],
          by simp only [dotProductAux, hr8, hr7, hr6, hr5, reduceCtorEq, ↓reduceIte, hx12_4],
          hcost8⟩
      | succ rem'' =>
        have hne_t : (s7.getReg .x11 != s7.getReg .x0) = true := by
          rw [hx11_7, MachineState.getReg_x0, bne_iff_ne]
          intro hz
          have hn := congrArg BitVec.toNat hz
          rw [dot_bv64_toNat_lt (rem'' + 1) (by omega)] at hn
          have h0 : (0#64 : Word).toNat = 0 := rfl
          omega
        have hpc_back : s8.pc = CODE_BASE + 12#64 := by
          rw [hp8', hne_t]; simp only [↓reduceIte, hp7]; rfl
        obtain ⟨sf, hrf, hpf, hcdf, hx1f, hx12f, hcostf⟩ :=
          ih s8 (k + 1) (acc + a.getD k 0#64 * b.getD k 0#64) (by omega) (by omega)
            (by rw [hcd8', hcd7])
            (by rw [hm8', hm7', hm6', hm5', hm4', hm3', hm2', hm1', hsm])
            hpc_back
            (by simp [hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx1])
            (by simp [hr8, hr7, hr6, hx10_5])
            (by simp [hr8, hr7, hx7_6])
            (by rw [hr8, hx11_7])
            (by simp [hr8, hr7, hr6, hr5, hx12_4])
        refine ⟨sf, ?_, hpf, hcdf, hx1f, hx12f, ?_⟩
        · have hsteps : 8 * (rem'' + 2) = 8 + 8 * (rem'' + 1) := by omega
          rw [hsteps]; exact stepN_trans hrun8 hrf
        · rw [hcostf, hcost8, CostVec.add_assoc]
          congr 1; simp only [dot_costVec_add_mk]; congr 1 <;> omega
  -- Prologue (3 steps) + Loop (8*n steps) + Epilogue (2 steps)
  let s0 := initDotKernelState scalarDotProg a b
  have hs0_fetch : s0.code s0.pc = some (encode (.SLLI .x6 .x11 3#6)) := by
    simpa [s0, initDotKernelState] using hc0
  obtain ⟨p1, hp0, hp1', hcd1', hm1', hco1, hr1, _, _, _, _⟩ :=
    dot_mk_reg (by decide) (step_SLLI s0 .x6 .x11 3#6 hs0_fetch)
  have hp1 : p1.pc = CODE_BASE + 4#64 := by rw [hp1']; rfl
  have hcd1 : p1.code = loadWords CODE_BASE scalarDotProg := by rw [hcd1']; rfl
  obtain ⟨p2, hp1s, hp2', hcd2', hm2', hco2, hr2, _, _, _, _⟩ :=
    dot_mk_reg (by decide) (step_ADD p1 .x7 .x10 .x6 (by rw [hcd1, hp1]; exact hc1))
  have hp2 : p2.pc = CODE_BASE + 8#64 := by rw [hp2', hp1]; rfl
  have hcd2 : p2.code = loadWords CODE_BASE scalarDotProg := by rw [hcd2', hcd1]
  obtain ⟨p3, hp2s, hp3', hcd3', hm3', hco3, hr3, _, _, _, _⟩ :=
    dot_mk_reg (by decide) (step_ADDI p2 .x12 .x0 0#12 (by rw [hcd2, hp2]; exact hc2))
  have hp3 : p3.pc = CODE_BASE + 12#64 := by rw [hp3', hp2]; rfl
  have hcd3 : p3.code = loadWords CODE_BASE scalarDotProg := by rw [hcd3', hcd2]
  have hp3_x7 : p3.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * (a.length + 0)) := by
    simp only [hr3, hr2, hr1, reduceCtorEq, ↓reduceIte, Nat.add_zero]
    change IN_BASE + BitVec.ofNat 64 a.length <<< 3 = IN_BASE + BitVec.ofNat 64 (8 * a.length)
    exact congrArg (IN_BASE + ·) (dot_sll3_mul8 a.length (by omega))
  obtain ⟨sl, hrl, hpl, hcdl, hx1l, hx12l, hcostl⟩ :=
    hloop a.length p3 0 0#64 hpos (by omega) hcd3
      (by rw [hm3', hm2', hm1']; rfl) hp3
      (by simp only [hr3, hr2, hr1, reduceCtorEq, ↓reduceIte]; rfl)
      (by simp only [hr3, hr2, hr1, reduceCtorEq, ↓reduceIte]; rfl)
      hp3_x7
      (by simp only [hr3, hr2, hr1, reduceCtorEq, ↓reduceIte]; rfl)
      (by rw [hr3]; rfl)
  obtain ⟨e1, he1, he1_pc', he1_cd', _, he1_co, he1_r, _, _, _, _⟩ :=
    dot_mk_reg (by decide) (step_ADDI sl .x10 .x12 0#12 (by rw [hcdl, hpl]; exact hc11))
  have he1_pc : e1.pc = CODE_BASE + 48#64 := by rw [he1_pc', hpl]; rfl
  have he1_x1 : e1.getReg .x1 = HALT_ADDR := by simp [he1_r, hx1l]
  have he2_raw := step_JALR e1 .x0 .x1 0#12 (by rw [he1_cd', hcdl, he1_pc]; exact hc12) (by rw [he1_x1]; rfl)
  simp only [MachineState.setReg_x0] at he2_raw
  obtain ⟨e2, he2, he2_pc', _, _, he2_co, he2_r, _, _, _, _⟩ := dot_mk_pc he2_raw
  have hrun_pro : stepN 3 s0 = some p3 := by
    rw [stepN_cons 2 s0 p1 hp0, stepN_cons 1 p1 p2 hp1s, stepN_cons 0 p2 p3 hp2s, stepN_zero]
  have hrun_epi : stepN 2 sl = some e2 := by
    rw [stepN_cons 1 sl e1 he1, stepN_cons 0 e1 e2 he2, stepN_zero]
  refine ⟨e2, ?_, by rw [he2_pc', he1_x1]; rfl, ?_, ?_⟩
  · have hsteps : 8 * a.length + 5 = (3 + 8 * a.length) + 2 := by omega
    rw [hsteps]
    exact stepN_trans (stepN_trans hrun_pro hrl) hrun_epi
  · rw [he2_r, he1_r]; simp only [↓reduceIte, hx12l]
    have h0 : BitVec.signExtend 64 0#12 = 0#64 := rfl
    rw [h0, BitVec.add_zero, dotProductAux_eq_dotProductList a b hlen]
  · rw [he2_co, he1_co, hcostl, hco3, hco2, hco1]
    have hs0c : s0.cost = { alu := 0, mem := 0, branch := 0, mulDiv := 0 } := rfl
    rw [hs0c]
    simp only [dot_costVec_add_mk]
    congr 1 <;> omega

/-- Exact multi-step `stepN` execution theorem for the encoded RVV 1.0 `rvvDotProg` binary
    (including `vsetvli`, `vle64`, `vmul.vv`, `vadd.vv`, pointer increments, loop branches,
    `vmv.v.i`, `vredsum.vs`, `vmv.x.s`, and `JALR`): halts at `HALT_ADDR` with
    `x10 = dotProductList a b` and proved 4-axis hardware cost bound. -/
theorem rvvDotProg_exec (a b : List Word)
    (hlen : a.length = b.length) (hpos : 1 ≤ a.length) (hbound : a.length + b.length ≤ 1024) :
    ∃ stepsVec sVec,
      stepN stepsVec (initDotKernelState rvvDotProg a b) = some sVec ∧
      sVec.pc = HALT_ADDR ∧
      sVec.getReg .x10 = dotProductList a b ∧
      sVec.cost.le
        { alu    := if a.length ≤ 2 then 7 else 8 + 5 * ((a.length - 1) / 2)
          mem    := 2 * ((a.length + 1) / 2)
          branch := (a.length + 1) / 2 + 1
          mulDiv := (a.length + 1) / 2 } := by
  have hc0  : loadWords CODE_BASE rvvDotProg (CODE_BASE + BitVec.ofNat 64 (4 * 0))  = some (encode (.SLLI .x6 .x11 3#6)) := by rw [loadWords_at _ _ 0 (by decide)]; rfl
  have hc1  : loadWords CODE_BASE rvvDotProg (CODE_BASE + BitVec.ofNat 64 (4 * 1))  = some (encode (.ADD .x7 .x10 .x6)) := by rw [loadWords_at _ _ 1 (by decide)]; rfl
  have hc2  : loadWords CODE_BASE rvvDotProg (CODE_BASE + BitVec.ofNat 64 (4 * 2))  = some (encodeExt (.vsetvli .x5 .x11 VTYPEI_E64_M1_TUMU)) := by rw [loadWords_at _ _ 2 (by decide)]; rfl
  have hc3  : loadWords CODE_BASE rvvDotProg (CODE_BASE + BitVec.ofNat 64 (4 * 3))  = some (encodeExt (.vle64 1#5 .x10 true)) := by rw [loadWords_at _ _ 3 (by decide)]; rfl
  have hc4  : loadWords CODE_BASE rvvDotProg (CODE_BASE + BitVec.ofNat 64 (4 * 4))  = some (encodeExt (.vle64 2#5 .x7 true)) := by rw [loadWords_at _ _ 4 (by decide)]; rfl
  have hc5  : loadWords CODE_BASE rvvDotProg (CODE_BASE + BitVec.ofNat 64 (4 * 5))  = some (encodeExt (.vmul_vv 4#5 1#5 2#5 true)) := by rw [loadWords_at _ _ 5 (by decide)]; rfl
  have hc6  : loadWords CODE_BASE rvvDotProg (CODE_BASE + BitVec.ofNat 64 (4 * 6))  = some (encode (.SUB .x11 .x11 .x5)) := by rw [loadWords_at _ _ 6 (by decide)]; rfl
  have hc7  : loadWords CODE_BASE rvvDotProg (CODE_BASE + BitVec.ofNat 64 (4 * 7))  = some (encode (.BEQ .x11 .x0 44#13)) := by rw [loadWords_at _ _ 7 (by decide)]; rfl
  have hc8  : loadWords CODE_BASE rvvDotProg (CODE_BASE + BitVec.ofNat 64 (4 * 8))  = some (encode (.ADDI .x10 .x10 16#12)) := by rw [loadWords_at _ _ 8 (by decide)]; rfl
  have hc9  : loadWords CODE_BASE rvvDotProg (CODE_BASE + BitVec.ofNat 64 (4 * 9))  = some (encode (.ADDI .x7 .x7 16#12)) := by rw [loadWords_at _ _ 9 (by decide)]; rfl
  have hc10 : loadWords CODE_BASE rvvDotProg (CODE_BASE + BitVec.ofNat 64 (4 * 10)) = some (encodeExt (.vsetvli .x5 .x11 VTYPEI_E64_M1_TUMU)) := by rw [loadWords_at _ _ 10 (by decide)]; rfl
  have hc11 : loadWords CODE_BASE rvvDotProg (CODE_BASE + BitVec.ofNat 64 (4 * 11)) = some (encodeExt (.vle64 1#5 .x10 true)) := by rw [loadWords_at _ _ 11 (by decide)]; rfl
  have hc12 : loadWords CODE_BASE rvvDotProg (CODE_BASE + BitVec.ofNat 64 (4 * 12)) = some (encodeExt (.vle64 2#5 .x7 true)) := by rw [loadWords_at _ _ 12 (by decide)]; rfl
  have hc13 : loadWords CODE_BASE rvvDotProg (CODE_BASE + BitVec.ofNat 64 (4 * 13)) = some (encodeExt (.vmul_vv 3#5 1#5 2#5 true)) := by rw [loadWords_at _ _ 13 (by decide)]; rfl
  have hc14 : loadWords CODE_BASE rvvDotProg (CODE_BASE + BitVec.ofNat 64 (4 * 14)) = some (encodeExt (.vadd_vv 4#5 4#5 3#5 true)) := by rw [loadWords_at _ _ 14 (by decide)]; rfl
  have hc15 : loadWords CODE_BASE rvvDotProg (CODE_BASE + BitVec.ofNat 64 (4 * 15)) = some (encode (.SUB .x11 .x11 .x5)) := by rw [loadWords_at _ _ 15 (by decide)]; rfl
  have hc16 : loadWords CODE_BASE rvvDotProg (CODE_BASE + BitVec.ofNat 64 (4 * 16)) = some (encode (.BNE .x11 .x0 (BitVec.ofNat 13 (8192 - 32)))) := by rw [loadWords_at _ _ 16 (by decide)]; rfl
  have hc17 : loadWords CODE_BASE rvvDotProg (CODE_BASE + BitVec.ofNat 64 (4 * 17)) = some (encodeExt (.vsetvli .x5 .x0 VTYPEI_E64_M1_TUMU)) := by rw [loadWords_at _ _ 17 (by decide)]; rfl
  have hc18 : loadWords CODE_BASE rvvDotProg (CODE_BASE + BitVec.ofNat 64 (4 * 18)) = some (encodeExt (.vmv_v_i 5#5 0#5)) := by rw [loadWords_at _ _ 18 (by decide)]; rfl
  have hc19 : loadWords CODE_BASE rvvDotProg (CODE_BASE + BitVec.ofNat 64 (4 * 19)) = some (encodeExt (.vredsum_vs 4#5 4#5 5#5 true)) := by rw [loadWords_at _ _ 19 (by decide)]; rfl
  have hc20 : loadWords CODE_BASE rvvDotProg (CODE_BASE + BitVec.ofNat 64 (4 * 20)) = some (encodeExt (.vmv_x_s .x10 4#5)) := by rw [loadWords_at _ _ 20 (by decide)]; rfl
  have hc21 : loadWords CODE_BASE rvvDotProg (CODE_BASE + BitVec.ofNat 64 (4 * 21)) = some (encode (.JALR .x0 .x1 0#12)) := by rw [loadWords_at _ _ 21 (by decide)]; rfl
  -- Epilogue helper (w18..w21: vmv.v.i, vredsum.vs, vmv.x.s, jalr)
  have hepi : ∀ (s : MachineState) (r0 r1 : Word),
      s.code = loadWords CODE_BASE rvvDotProg →
      s.pc = CODE_BASE + 72#64 →
      s.getReg .x1 = HALT_ADDR →
      s.vill = false → s.vtype = VTYPEI_E64_M1_TUMU → 1 ≤ s.vl → s.vl ≤ 2 →
      s.getVReg 4#5 = (r0, r1) →
      ∃ sf, stepN 4 s = some sf ∧ sf.pc = HALT_ADDR ∧
        sf.getReg .x10 = (if s.vl = 1 then r0 else r0 + r1) ∧
        sf.cost = s.cost + { alu := 3, mem := 0, branch := 1, mulDiv := 0 } := by
    intro s r0 r1 hsc hpc hx1 hvill hvt hvl1 hvl2 hv4
    have hcfg : extIsConfiguredE64M1 s = true := dot_isCfg s hvill hvt hvl2
    obtain ⟨e1, he1, he1_pc', he1_cd', _, he1_c, he1_r, he1_v, he1_vl, he1_vt, he1_vill⟩ :=
      dot_mk_vreg (step_VMV_V_I s 5#5 0#5 (by rw [hsc, hpc]; exact hc18) hcfg)
    have he1_pc : e1.pc = CODE_BASE + 76#64 := by rw [he1_pc', hpc]; rfl
    have he1_cd : e1.code = loadWords CODE_BASE rvvDotProg := by rw [he1_cd', hsc]
    have he1_cfg : extIsConfiguredE64M1 e1 = true := dot_isCfg e1 (by rw [he1_vill, hvill]) (by rw [he1_vt, hvt]) (by rw [he1_vl]; exact hvl2)
    have he1_v5_1 : (e1.getVReg 5#5).1 = 0#64 := by
      rw [he1_v 5#5]; have h0 : 0 < s.vl := by omega
      simp only [↓reduceIte, h0]; rfl
    have he1_v4 : e1.getVReg 4#5 = (r0, r1) := by rw [he1_v 4#5]; simp [hv4]
    obtain ⟨e2, he2, he2_pc', he2_cd', _, he2_c, he2_r, he2_v, he2_vl, he2_vt, he2_vill⟩ :=
      dot_mk_vreg (step_VREDSUM_VS_unmasked e1 4#5 4#5 5#5 (by rw [he1_cd, he1_pc]; exact hc19) he1_cfg (by rw [he1_vl]; omega))
    have he2_pc : e2.pc = CODE_BASE + 80#64 := by rw [he2_pc', he1_pc]; rfl
    have he2_cd : e2.code = loadWords CODE_BASE rvvDotProg := by rw [he2_cd', he1_cd]
    have he2_cfg : extIsConfiguredE64M1 e2 = true := dot_isCfg e2 (by rw [he2_vill, he1_vill, hvill]) (by rw [he2_vt, he1_vt, hvt]) (by rw [he2_vl, he1_vl]; exact hvl2)
    have he2_v4_1 : (e2.getVReg 4#5).1 = (if s.vl = 1 then r0 else r0 + r1) := by
      rw [he2_v 4#5]; simp only [↓reduceIte, he1_v5_1, he1_v4, he1_vl]
      have h0 : 0 < s.vl := by omega
      by_cases h1 : s.vl = 1
      · simp [h1]
      · have h2 : 1 < s.vl := by omega
        simp [h1, h0, h2]
    obtain ⟨e3, he3, he3_pc', he3_cd', _, he3_c, he3_r, _, _, _, _⟩ :=
      dot_mk_reg_clearLr (by decide) (step_VMV_X_S e2 .x10 4#5 (by rw [he2_cd, he2_pc]; exact hc20) he2_cfg)
    have he3_pc : e3.pc = CODE_BASE + 84#64 := by rw [he3_pc', he2_pc]; rfl
    have he3_x1 : e3.getReg .x1 = HALT_ADDR := by simp [he3_r, he2_r, he1_r, hx1]
    have he4_raw := step_JALR e3 .x0 .x1 0#12 (by rw [he3_cd', he2_cd, he3_pc]; exact hc21) (by rw [he3_x1]; rfl)
    simp only [MachineState.setReg_x0] at he4_raw
    obtain ⟨e4, he4, he4_pc', _, _, he4_c, he4_r, _, _, _, _⟩ := dot_mk_pc he4_raw
    refine ⟨e4,
      by rw [stepN_cons 3 s e1 he1, stepN_cons 2 e1 e2 he2, stepN_cons 1 e2 e3 he3, stepN_cons 0 e3 e4 he4, stepN_zero],
      by rw [he4_pc', he3_x1]; rfl,
      by simp only [he4_r, he3_r, ↓reduceIte, he2_v4_1],
      by rw [he4_c, he3_c, he2_c, he1_c, CostVec.add_assoc, CostVec.add_assoc, CostVec.add_assoc]; rfl⟩
  -- Vector loop (w8..w16) by induction on `chunks = (rem + 1) / 2`
  have hloop : ∀ (chunks : Nat) (s : MachineState) (k rem : Nat) (acc0 acc1 : Word),
      2 ≤ k → k + rem = a.length → 1 ≤ rem → chunks = (rem + 1) / 2 →
      s.code = loadWords CODE_BASE rvvDotProg →
      s.mem = initMemWords IN_BASE (a ++ b) →
      s.pc = CODE_BASE + 32#64 →
      s.getReg .x1 = HALT_ADDR →
      s.getReg .x10 = IN_BASE + BitVec.ofNat 64 (8 * (k - 2)) →
      s.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * (a.length + (k - 2))) →
      s.getReg .x11 = BitVec.ofNat 64 rem →
      s.getVReg 4#5 = (acc0, acc1) →
      ∃ steps s' r0 r1,
        stepN steps s = some s' ∧
        s'.pc = CODE_BASE + 68#64 ∧
        s'.code = loadWords CODE_BASE rvvDotProg ∧
        s'.getReg .x1 = HALT_ADDR ∧
        s'.getVReg 4#5 = (r0, r1) ∧
        r0 + r1 = dotProductAux a b rem k (acc0 + acc1) ∧
        s'.cost.le (s.cost + { alu := 5 * chunks, mem := 2 * chunks, branch := chunks, mulDiv := chunks }) := by
    intro chunks
    induction chunks with
    | zero => intro _ _ rem _ _ _ _ hrem1 hch; omega
    | succ chunks' ih =>
      intro s k rem acc0 acc1 hk2 hsum hrem1 hch hsc hsm hpc hx1 hx10 hx7 hx11 hv4
      have hk_lt : k < a.length := by omega
      have hkm2 : k - 2 + 2 = k := by omega
      obtain ⟨s1, hs1, hp1', hcd1', hm1', hco1, hr1, hv1, _, _, _⟩ :=
        dot_mk_reg (by decide) (step_ADDI s .x10 .x10 16#12 (by rw [hsc, hpc]; exact hc8))
      have hp1 : s1.pc = CODE_BASE + 36#64 := by rw [hp1', hpc]; rfl
      have hcd1 : s1.code = loadWords CODE_BASE rvvDotProg := by rw [hcd1', hsc]
      have hx10_1 : s1.getReg .x10 = IN_BASE + BitVec.ofNat 64 (8 * k) := by
        rw [hr1]; simp only [↓reduceIte, hx10]
        have h := dot_ptr_add16_imm (k - 2) (by omega)
        rw [hkm2] at h; exact h
      obtain ⟨s2, hs2, hp2', hcd2', hm2', hco2, hr2, hv2, _, _, _⟩ :=
        dot_mk_reg (by decide) (step_ADDI s1 .x7 .x7 16#12 (by rw [hcd1, hp1]; exact hc9))
      have hp2 : s2.pc = CODE_BASE + 40#64 := by rw [hp2', hp1]; rfl
      have hcd2 : s2.code = loadWords CODE_BASE rvvDotProg := by rw [hcd2', hcd1]
      have hx7_2 : s2.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * (a.length + k)) := by
        rw [hr2]; simp only [↓reduceIte, hr1, reduceCtorEq, hx7]
        have h := dot_ptr_add16_imm (a.length + (k - 2)) (by omega)
        rw [show a.length + (k - 2) + 2 = a.length + k by omega] at h; exact h
      have hx11_2 : s2.getReg .x11 = BitVec.ofNat 64 rem := by simp [hr2, hr1, hx11]
      let vlNow : Nat := min rem 2
      have hvlNow_eq : min (s2.getReg .x11).toNat 2 = vlNow := by
        rw [hx11_2, dot_bv64_toNat_lt rem (by omega)]
      obtain ⟨s3, hs3, hp3', hcd3', hm3', hco3, hr3, hv3, hvl3, hvt3, hvill3⟩ :=
        dot_mk_vsetvli (by decide)
          (step_VSETVLI_rs1 s2 .x5 .x11 VTYPEI_E64_M1_TUMU (by rw [hcd2, hp2]; exact hc10) rfl (by decide))
      have hp3 : s3.pc = CODE_BASE + 44#64 := by rw [hp3', hp2]; rfl
      have hcd3 : s3.code = loadWords CODE_BASE rvvDotProg := by rw [hcd3', hcd2]
      have hvl3' : s3.vl = vlNow := by rw [hvl3, hvlNow_eq]
      have hcfg3 : extIsConfiguredE64M1 s3 = true := dot_isCfg s3 hvill3 hvt3 (by rw [hvl3']; omega)
      have hx10_3 : s3.getReg .x10 = IN_BASE + BitVec.ofNat 64 (8 * k) := by simp [hr3, hr2, hx10_1]
      have hx7_3 : s3.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * (a.length + k)) := by simp [hr3, hx7_2]
      have hsm3 : s3.mem = initMemWords IN_BASE (a ++ b) := by rw [hm3', hm2', hm1', hsm]
      obtain ⟨s4, hs4, hp4', hcd4', hm4', hco4, hr4, hv4s, hvl4, hvt4, hvill4⟩ :=
        dot_mk_vreg (step_VLE64_unmasked s3 1#5 .x10 (by rw [hcd3, hp3]; exact hc11) hcfg3
          (fun _ => by rw [hx10_3]; exact dot_ptr_valid k (by omega))
          (fun h1lt => by
            rw [hvl3'] at h1lt
            rw [hx10_3, dot_ptr_add8 k (by omega)]
            exact dot_ptr_valid (k + 1) (by omega)))
      have hp4 : s4.pc = CODE_BASE + 48#64 := by rw [hp4', hp3]; rfl
      have hcd4 : s4.code = loadWords CODE_BASE rvvDotProg := by rw [hcd4', hcd3]
      have hcfg4 : extIsConfiguredE64M1 s4 = true := dot_isCfg s4 (by rw [hvill4, hvill3]) (by rw [hvt4, hvt3]) (by rw [hvl4, hvl3']; omega)
      have hx7_4 : s4.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * (a.length + k)) := by rw [hr4, hx7_3]
      obtain ⟨s5, hs5, hp5', hcd5', hm5', hco5, hr5, hv5s, hvl5, hvt5, hvill5⟩ :=
        dot_mk_vreg (step_VLE64_unmasked s4 2#5 .x7 (by rw [hcd4, hp4]; exact hc12) hcfg4
          (fun _ => by rw [hx7_4]; exact dot_ptr_valid (a.length + k) (by omega))
          (fun h1lt => by
            rw [hvl4, hvl3'] at h1lt
            rw [hx7_4, dot_ptr_add8 (a.length + k) (by omega), show a.length + k + 1 = a.length + (k + 1) by omega]
            exact dot_ptr_valid (a.length + (k + 1)) (by omega)))
      have hp5 : s5.pc = CODE_BASE + 52#64 := by rw [hp5', hp4]; rfl
      have hcd5 : s5.code = loadWords CODE_BASE rvvDotProg := by rw [hcd5', hcd4]
      have hcfg5 : extIsConfiguredE64M1 s5 = true := dot_isCfg s5 (by rw [hvill5, hvill4, hvill3]) (by rw [hvt5, hvt4, hvt3]) (by rw [hvl5, hvl4, hvl3']; omega)
      obtain ⟨s6, hs6, hp6', hcd6', hm6', hco6, hr6, hv6s, hvl6, hvt6, hvill6⟩ :=
        dot_mk_vreg (step_VMUL_VV_unmasked s5 3#5 1#5 2#5 (by rw [hcd5, hp5]; exact hc13) hcfg5)
      have hp6 : s6.pc = CODE_BASE + 56#64 := by rw [hp6', hp5]; rfl
      have hcd6 : s6.code = loadWords CODE_BASE rvvDotProg := by rw [hcd6', hcd5]
      have hcfg6 : extIsConfiguredE64M1 s6 = true := dot_isCfg s6 (by rw [hvill6, hvill5, hvill4, hvill3]) (by rw [hvt6, hvt5, hvt4, hvt3]) (by rw [hvl6, hvl5, hvl4, hvl3']; omega)
      obtain ⟨s7, hs7, hp7', hcd7', hm7', hco7, hr7, hv7s, _, _, _⟩ :=
        dot_mk_vreg (step_VADD_VV_unmasked s6 4#5 4#5 3#5 (by rw [hcd6, hp6]; exact hc14) hcfg6)
      have hp7 : s7.pc = CODE_BASE + 60#64 := by rw [hp7', hp6]; rfl
      have hcd7 : s7.code = loadWords CODE_BASE rvvDotProg := by rw [hcd7', hcd6]
      have hs7_x11 : s7.getReg .x11 = BitVec.ofNat 64 rem := by simp [hr7, hr6, hr5, hr4, hr3, hx11_2]
      have hs7_x5 : s7.getReg .x5 = BitVec.ofNat 64 vlNow := by simp [hr7, hr6, hr5, hr4, hr3, hvlNow_eq]
      obtain ⟨s8, hs8, hp8', hcd8', hm8', hco8, hr8, hv8s, _, _, _⟩ :=
        dot_mk_reg (by decide) (step_SUB s7 .x11 .x11 .x5 (by rw [hcd7, hp7]; exact hc15))
      have hp8 : s8.pc = CODE_BASE + 64#64 := by rw [hp8', hp7]; rfl
      have hcd8 : s8.code = loadWords CODE_BASE rvvDotProg := by rw [hcd8', hcd7]
      have hs8_x11 : s8.getReg .x11 = BitVec.ofNat 64 (rem - vlNow) := by
        rw [hr8]; simp only [↓reduceIte, hs7_x11, hs7_x5]
        exact dot_bv64_sub rem vlNow (Nat.min_le_left _ _) (by omega)
      obtain ⟨s9, hs9, hp9', hcd9', hm9', hco9, hr9, hv9s, _, _, _⟩ :=
        dot_mk_pc (step_BNE s8 .x11 .x0 (BitVec.ofNat 13 (8192 - 32)) (by rw [hcd8, hp8]; exact hc16)
          (by decide) (fun _ => by rw [hp8]; rfl))
      have hrun9 : stepN 9 s = some s9 := by
        rw [stepN_cons 8 s s1 hs1, stepN_cons 7 s1 s2 hs2, stepN_cons 6 s2 s3 hs3,
            stepN_cons 5 s3 s4 hs4, stepN_cons 4 s4 s5 hs5, stepN_cons 3 s5 s6 hs6,
            stepN_cons 2 s6 s7 hs7, stepN_cons 1 s7 s8 hs8, stepN_cons 0 s8 s9 hs9, stepN_zero]
      have hcost9 : s9.cost = s.cost + { alu := 5, mem := 2, branch := 1, mulDiv := 1 } := by
        rw [hco9, hco8, hco7, hco6, hco5, hco4, hco3, hco2, hco1]
        simp only [CostVec.add_assoc]; rfl
      have hs6_v4 : s6.getVReg 4#5 = (acc0, acc1) := by
        rw [hv6s 4#5]; simp only [show (4#5 : BitVec 5) ≠ 3#5 by decide, ↓reduceIte]
        rw [hv5s 4#5]; simp only [show (4#5 : BitVec 5) ≠ 2#5 by decide, ↓reduceIte]
        rw [hv4s 4#5]; simp only [show (4#5 : BitVec 5) ≠ 1#5 by decide, ↓reduceIte]
        rw [hv3 4#5, hv2 4#5, hv1 4#5, hv4]
      have hv1_0 : (s5.getVReg 1#5).1 = a.getD k 0#64 := by
        rw [hv5s 1#5]; simp only [show (1#5 : BitVec 5) ≠ 2#5 by decide, ↓reduceIte]
        rw [hv4s 1#5]; simp only [↓reduceIte, hvl3', show 0 < vlNow by omega, hsm3, hx10_3]
        exact dot_read_a a b k hk_lt hbound
      have hv2_0 : (s5.getVReg 2#5).1 = b.getD k 0#64 := by
        rw [hv5s 2#5]; simp only [↓reduceIte, hvl4, hvl3', show 0 < vlNow by omega, hm4', hsm3, hx7_4]
        exact dot_read_b a b k hlen hk_lt hbound
      have hv3_0 : (s6.getVReg 3#5).1 = a.getD k 0#64 * b.getD k 0#64 := by
        rw [hv6s 3#5]; simp only [↓reduceIte, hvl5, hvl4, hvl3', show 0 < vlNow by omega, hv1_0, hv2_0]
      have hv4_lane0 : (s9.getVReg 4#5).1 = acc0 + a.getD k 0#64 * b.getD k 0#64 := by
        rw [hv9s 4#5, hv8s 4#5, hv7s 4#5]
        simp only [↓reduceIte, hvl6, hvl5, hvl4, hvl3', show 0 < vlNow by omega, hs6_v4, hv3_0]
      cases chunks' with
      | zero =>
        have hrem_sub : rem - vlNow = 0 := by omega
        have hne_f : (s8.getReg .x11 != s8.getReg .x0) = false := by rw [hs8_x11, hrem_sub]; rfl
        have hpc_exit : s9.pc = CODE_BASE + 68#64 := by
          rw [hp9', hne_f]; simp only [Bool.false_eq_true, ↓reduceIte, hp8]; rfl
        by_cases hrem1_eq : rem = 1
        · have hvl_eq1 : vlNow = 1 := by omega
          have hv4_lane1 : (s9.getVReg 4#5).2 = acc1 := by
            rw [hv9s 4#5, hv8s 4#5, hv7s 4#5]
            simp only [↓reduceIte, hvl6, hvl5, hvl4, hvl3', hvl_eq1, Nat.lt_irrefl, hs6_v4]
          refine ⟨9, s9, acc0 + a.getD k 0#64 * b.getD k 0#64, acc1, hrun9, hpc_exit,
            by rw [hcd9', hcd8],
            by simp [hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx1],
            Prod.ext hv4_lane0 hv4_lane1, ?_, by rw [hcost9]; exact CostVec.le_refl _⟩
          rw [hrem1_eq]; simp only [dotProductAux]; exact dot_bv_add3 acc0 acc1 _
        · have hrem_eq2 : rem = 2 := by omega
          have hvl_eq2 : vlNow = 2 := by omega
          have hk1_lt : k + 1 < a.length := by omega
          have hv1_1 : (s5.getVReg 1#5).2 = a.getD (k + 1) 0#64 := by
            rw [hv5s 1#5]; simp only [show (1#5 : BitVec 5) ≠ 2#5 by decide, ↓reduceIte]
            rw [hv4s 1#5]; simp only [↓reduceIte, hvl3', hvl_eq2, show 1 < 2 by decide, hsm3, hx10_3]
            rw [dot_ptr_add8 k (by omega)]; exact dot_read_a a b (k + 1) hk1_lt hbound
          have hv2_1 : (s5.getVReg 2#5).2 = b.getD (k + 1) 0#64 := by
            rw [hv5s 2#5]; simp only [↓reduceIte, hvl4, hvl3', hvl_eq2, show 1 < 2 by decide, hm4', hsm3, hx7_4]
            rw [dot_ptr_add8 (a.length + k) (by omega), show a.length + k + 1 = a.length + (k + 1) by omega]
            exact dot_read_b a b (k + 1) hlen hk1_lt hbound
          have hv3_1 : (s6.getVReg 3#5).2 = a.getD (k + 1) 0#64 * b.getD (k + 1) 0#64 := by
            rw [hv6s 3#5]; simp only [↓reduceIte, hvl5, hvl4, hvl3', hvl_eq2, show 1 < 2 by decide, hv1_1, hv2_1]
          have hv4_lane1 : (s9.getVReg 4#5).2 = acc1 + a.getD (k + 1) 0#64 * b.getD (k + 1) 0#64 := by
            rw [hv9s 4#5, hv8s 4#5, hv7s 4#5]
            simp only [↓reduceIte, hvl6, hvl5, hvl4, hvl3', hvl_eq2, show 1 < 2 by decide, hs6_v4, hv3_1]
          refine ⟨9, s9, acc0 + a.getD k 0#64 * b.getD k 0#64, acc1 + a.getD (k + 1) 0#64 * b.getD (k + 1) 0#64,
            hrun9, hpc_exit, by rw [hcd9', hcd8],
            by simp [hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx1],
            Prod.ext hv4_lane0 hv4_lane1, ?_, by rw [hcost9]; exact CostVec.le_refl _⟩
          rw [hrem_eq2]; simp only [dotProductAux]; exact dot_bv_add4 acc0 acc1 _ _
      | succ chunks'' =>
        have hvl_eq2 : vlNow = 2 := by omega
        have hk1_lt : k + 1 < a.length := by omega
        have hv1_1 : (s5.getVReg 1#5).2 = a.getD (k + 1) 0#64 := by
          rw [hv5s 1#5]; simp only [show (1#5 : BitVec 5) ≠ 2#5 by decide, ↓reduceIte]
          rw [hv4s 1#5]; simp only [↓reduceIte, hvl3', hvl_eq2, show 1 < 2 by decide, hsm3, hx10_3]
          rw [dot_ptr_add8 k (by omega)]; exact dot_read_a a b (k + 1) hk1_lt hbound
        have hv2_1 : (s5.getVReg 2#5).2 = b.getD (k + 1) 0#64 := by
          rw [hv5s 2#5]; simp only [↓reduceIte, hvl4, hvl3', hvl_eq2, show 1 < 2 by decide, hm4', hsm3, hx7_4]
          rw [dot_ptr_add8 (a.length + k) (by omega), show a.length + k + 1 = a.length + (k + 1) by omega]
          exact dot_read_b a b (k + 1) hlen hk1_lt hbound
        have hv3_1 : (s6.getVReg 3#5).2 = a.getD (k + 1) 0#64 * b.getD (k + 1) 0#64 := by
          rw [hv6s 3#5]; simp only [↓reduceIte, hvl5, hvl4, hvl3', hvl_eq2, show 1 < 2 by decide, hv1_1, hv2_1]
        have hv4_lane1 : (s9.getVReg 4#5).2 = acc1 + a.getD (k + 1) 0#64 * b.getD (k + 1) 0#64 := by
          rw [hv9s 4#5, hv8s 4#5, hv7s 4#5]
          simp only [↓reduceIte, hvl6, hvl5, hvl4, hvl3', hvl_eq2, show 1 < 2 by decide, hs6_v4, hv3_1]
        have hne_t : (s8.getReg .x11 != s8.getReg .x0) = true := by
          rw [hs8_x11, MachineState.getReg_x0, bne_iff_ne]
          intro hz
          have hn := congrArg BitVec.toNat hz
          rw [dot_bv64_toNat_lt (rem - vlNow) (by omega)] at hn
          have h0 : (0#64 : Word).toNat = 0 := rfl
          omega
        have hpc_loop : s9.pc = CODE_BASE + 32#64 := by
          rw [hp9', hne_t]; simp only [↓reduceIte, hp8]; rfl
        obtain ⟨str, se, r0, r1, hrr, hpe, hce, hx1e, hv4e, hsum_e, hcoe⟩ :=
          ih s9 (k + 2) (rem - 2) (acc0 + a.getD k 0#64 * b.getD k 0#64) (acc1 + a.getD (k + 1) 0#64 * b.getD (k + 1) 0#64)
            (by omega) (by omega) (by omega) (by omega)
            (by rw [hcd9', hcd8])
            (by rw [hm9', hm8', hm7', hm6', hm5', hm4', hsm3])
            hpc_loop
            (by simp [hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx1])
            (by simp only [hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, reduceCtorEq, ↓reduceIte, hx10_1, Nat.add_sub_cancel])
            (by simp only [hr9, hr8, hr7, hr6, hr5, hr4, hr3, reduceCtorEq, ↓reduceIte, hx7_2, Nat.add_sub_cancel])
            (by rw [hr9, hs8_x11, hvl_eq2])
            (Prod.ext hv4_lane0 hv4_lane1)
        refine ⟨9 + str, se, r0, r1, stepN_trans hrun9 hrr, hpe, hce, hx1e, hv4e, ?_, ?_⟩
        · rw [hsum_e, dot_bv_add4 acc0 acc1 _ _]
          have hrem_split : rem = (rem - 2) + 2 := by omega
          conv => rhs; rw [hrem_split]
          rfl
        · rw [hcost9] at hcoe
          obtain ⟨ha, hm, hb, hd⟩ := hcoe
          refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha hm hb hd ⊢ <;> omega
  -- Prologue & first chunk (w0..w7)
  let s0 := initDotKernelState rvvDotProg a b
  have hs0_fetch : s0.code s0.pc = some (encode (.SLLI .x6 .x11 3#6)) := by
    simpa [s0, initDotKernelState] using hc0
  obtain ⟨p1, hp0, hp1', hcd1', hm1', hco1, hr1, _, _, _, _⟩ :=
    dot_mk_reg (by decide) (step_SLLI s0 .x6 .x11 3#6 hs0_fetch)
  have hp1 : p1.pc = CODE_BASE + 4#64 := by rw [hp1']; rfl
  have hcd1 : p1.code = loadWords CODE_BASE rvvDotProg := by rw [hcd1']; rfl
  obtain ⟨p2, hp1s, hp2', hcd2', hm2', hco2, hr2, _, _, _, _⟩ :=
    dot_mk_reg (by decide) (step_ADD p1 .x7 .x10 .x6 (by rw [hcd1, hp1]; exact hc1))
  have hp2 : p2.pc = CODE_BASE + 8#64 := by rw [hp2', hp1]; rfl
  have hcd2 : p2.code = loadWords CODE_BASE rvvDotProg := by rw [hcd2', hcd1]
  have hp2_x11 : p2.getReg .x11 = BitVec.ofNat 64 a.length := by
    simp only [hr2, hr1, reduceCtorEq, ↓reduceIte]; rfl
  have hp2_x10 : p2.getReg .x10 = IN_BASE + BitVec.ofNat 64 (8 * 0) := by
    simp only [hr2, hr1, reduceCtorEq, ↓reduceIte]; rfl
  have hp2_x7 : p2.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * (a.length + 0)) := by
    simp only [hr2, hr1, reduceCtorEq, ↓reduceIte, Nat.add_zero]
    change IN_BASE + BitVec.ofNat 64 a.length <<< 3 = IN_BASE + BitVec.ofNat 64 (8 * a.length)
    exact congrArg (IN_BASE + ·) (dot_sll3_mul8 a.length (by omega))
  let vl0 : Nat := min a.length 2
  have hvl0_eq : min (p2.getReg .x11).toNat 2 = vl0 := by
    rw [hp2_x11, dot_bv64_toNat_lt a.length (by omega)]
  obtain ⟨p3, hp2s, hp3', hcd3', hm3', hco3, hr3, _, hvl3, hvt3, hvill3⟩ :=
    dot_mk_vsetvli (by decide)
      (step_VSETVLI_rs1 p2 .x5 .x11 VTYPEI_E64_M1_TUMU (by rw [hcd2, hp2]; exact hc2) rfl (by decide))
  have hp3 : p3.pc = CODE_BASE + 12#64 := by rw [hp3', hp2]; rfl
  have hcd3 : p3.code = loadWords CODE_BASE rvvDotProg := by rw [hcd3', hcd2]
  have hvl3' : p3.vl = vl0 := by rw [hvl3, hvl0_eq]
  have hcfg3 : extIsConfiguredE64M1 p3 = true := dot_isCfg p3 hvill3 hvt3 (by rw [hvl3']; omega)
  have hp3_x10 : p3.getReg .x10 = IN_BASE + BitVec.ofNat 64 (8 * 0) := by simp [hr3, hp2_x10]
  have hp3_x7 : p3.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * (a.length + 0)) := by simp [hr3, hp2_x7]
  have hsm3 : p3.mem = initMemWords IN_BASE (a ++ b) := by rw [hm3', hm2', hm1']; rfl
  obtain ⟨p4, hp3s, hp4', hcd4', hm4', hco4, hr4, hv4, hvl4, hvt4, hvill4⟩ :=
    dot_mk_vreg (step_VLE64_unmasked p3 1#5 .x10 (by rw [hcd3, hp3]; exact hc3) hcfg3
      (fun _ => by rw [hp3_x10]; exact dot_ptr_valid 0 (by omega))
      (fun h1lt => by rw [hvl3'] at h1lt; rw [hp3_x10, dot_ptr_add8 0 (by omega)]; exact dot_ptr_valid 1 (by omega)))
  have hp4 : p4.pc = CODE_BASE + 16#64 := by rw [hp4', hp3]; rfl
  have hcd4 : p4.code = loadWords CODE_BASE rvvDotProg := by rw [hcd4', hcd3]
  have hcfg4 : extIsConfiguredE64M1 p4 = true := dot_isCfg p4 (by rw [hvill4, hvill3]) (by rw [hvt4, hvt3]) (by rw [hvl4, hvl3']; omega)
  have hp4_x7 : p4.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * (a.length + 0)) := by rw [hr4, hp3_x7]
  obtain ⟨p5, hp4s, hp5', hcd5', hm5', hco5, hr5, hv5, hvl5, hvt5, hvill5⟩ :=
    dot_mk_vreg (step_VLE64_unmasked p4 2#5 .x7 (by rw [hcd4, hp4]; exact hc4) hcfg4
      (fun _ => by rw [hp4_x7]; exact dot_ptr_valid (a.length + 0) (by omega))
      (fun h1lt => by rw [hvl4, hvl3'] at h1lt; rw [hp4_x7, dot_ptr_add8 (a.length + 0) (by omega)]; exact dot_ptr_valid (a.length + 1) (by omega)))
  have hp5 : p5.pc = CODE_BASE + 20#64 := by rw [hp5', hp4]; rfl
  have hcd5 : p5.code = loadWords CODE_BASE rvvDotProg := by rw [hcd5', hcd4]
  have hcfg5 : extIsConfiguredE64M1 p5 = true := dot_isCfg p5 (by rw [hvill5, hvill4, hvill3]) (by rw [hvt5, hvt4, hvt3]) (by rw [hvl5, hvl4, hvl3']; omega)
  obtain ⟨p6, hp5s, hp6', hcd6', hm6', hco6, hr6, hv6, hvl6, hvt6, hvill6⟩ :=
    dot_mk_vreg (step_VMUL_VV_unmasked p5 4#5 1#5 2#5 (by rw [hcd5, hp5]; exact hc5) hcfg5)
  have hp6 : p6.pc = CODE_BASE + 24#64 := by rw [hp6', hp5]; rfl
  have hcd6 : p6.code = loadWords CODE_BASE rvvDotProg := by rw [hcd6', hcd5]
  have hp6_x11 : p6.getReg .x11 = BitVec.ofNat 64 a.length := by simp [hr6, hr5, hr4, hr3, hp2_x11]
  have hp6_x5 : p6.getReg .x5 = BitVec.ofNat 64 vl0 := by simp [hr6, hr5, hr4, hr3, hvl0_eq]
  obtain ⟨p7, hp6s, hp7', hcd7', hm7', hco7, hr7, hv7, hvl7, hvt7, hvill7⟩ :=
    dot_mk_reg (by decide) (step_SUB p6 .x11 .x11 .x5 (by rw [hcd6, hp6]; exact hc6))
  have hp7 : p7.pc = CODE_BASE + 28#64 := by rw [hp7', hp6]; rfl
  have hcd7 : p7.code = loadWords CODE_BASE rvvDotProg := by rw [hcd7', hcd6]
  have hp7_x11 : p7.getReg .x11 = BitVec.ofNat 64 (a.length - vl0) := by
    rw [hr7]; simp only [↓reduceIte, hp6_x11, hp6_x5]
    exact dot_bv64_sub a.length vl0 (Nat.min_le_left _ _) (by omega)
  obtain ⟨p8, hp7s, hp8', hcd8', hm8', hco8, hr8, hv8, hvl8, hvt8, hvill8⟩ :=
    dot_mk_pc (step_BEQ p7 .x11 .x0 44#13 (by rw [hcd7, hp7]; exact hc7) (by decide) (fun _ => by rw [hp7]; rfl))
  have hrun_pro : stepN 8 s0 = some p8 := by
    rw [stepN_cons 7 s0 p1 hp0, stepN_cons 6 p1 p2 hp1s, stepN_cons 5 p2 p3 hp2s,
        stepN_cons 4 p3 p4 hp3s, stepN_cons 3 p4 p5 hp4s, stepN_cons 2 p5 p6 hp5s,
        stepN_cons 1 p6 p7 hp6s, stepN_cons 0 p7 p8 hp7s, stepN_zero]
  have hp8_cost : p8.cost = { alu := 4, mem := 2, branch := 1, mulDiv := 1 } := by
    rw [hco8, hco7, hco6, hco5, hco4, hco3, hco2, hco1]; rfl
  have hp8_x1 : p8.getReg .x1 = HALT_ADDR := by
    simp only [hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, reduceCtorEq, ↓reduceIte]; rfl
  have hp5_v1_0 : (p5.getVReg 1#5).1 = a.getD 0 0#64 := by
    rw [hv5 1#5]; simp only [show (1#5 : BitVec 5) ≠ 2#5 by decide, ↓reduceIte]
    rw [hv4 1#5]; simp only [↓reduceIte, hvl3', show 0 < vl0 by omega, hsm3, hp3_x10]
    exact dot_read_a a b 0 (by omega) hbound
  have hp5_v2_0 : (p5.getVReg 2#5).1 = b.getD 0 0#64 := by
    rw [hv5 2#5]; simp only [↓reduceIte, hvl4, hvl3', show 0 < vl0 by omega, hm4', hsm3, hp4_x7]
    exact dot_read_b a b 0 hlen (by omega) hbound
  have hp8_v4_0 : (p8.getVReg 4#5).1 = a.getD 0 0#64 * b.getD 0 0#64 := by
    rw [hv8 4#5, hv7 4#5, hv6 4#5]
    simp only [↓reduceIte, hvl5, hvl4, hvl3', show 0 < vl0 by omega, hp5_v1_0, hp5_v2_0]
  by_cases hle2 : a.length ≤ 2
  · have hsub0 : a.length - vl0 = 0 := by omega
    have heq0 : (p7.getReg .x11 == p7.getReg .x0) = true := by rw [hp7_x11, hsub0]; rfl
    have hp8_pc : p8.pc = CODE_BASE + 72#64 := by rw [hp8', heq0]; simp only [↓reduceIte, hp7]; rfl
    have hp8_vl : p8.vl = vl0 := by rw [hvl8, hvl7, hvl6, hvl5, hvl4, hvl3']
    obtain ⟨sf, hre, hpf, hx10f, hcf⟩ := hepi p8 (p8.getVReg 4#5).1 (p8.getVReg 4#5).2
      (by rw [hcd8', hcd7]) hp8_pc hp8_x1
      (by rw [hvill8, hvill7, hvill6, hvill5, hvill4, hvill3])
      (by rw [hvt8, hvt7, hvt6, hvt5, hvt4, hvt3])
      (by rw [hp8_vl]; omega) (by rw [hp8_vl]; omega) rfl
    refine ⟨8 + 4, sf, stepN_trans hrun_pro hre, hpf, ?_, ?_⟩
    · rw [hx10f, hp8_vl, hp8_v4_0, ← dotProductAux_eq_dotProductList a b hlen]
      by_cases h1 : a.length = 1
      · have hvl1 : vl0 = 1 := by omega
        simp only [hvl1, ↓reduceIte, h1, dotProductAux, BitVec.zero_add]
      · have h2 : a.length = 2 := by omega
        have hvl2 : vl0 = 2 := by omega
        have hp5_v1_1 : (p5.getVReg 1#5).2 = a.getD 1 0#64 := by
          rw [hv5 1#5]; simp only [show (1#5 : BitVec 5) ≠ 2#5 by decide, ↓reduceIte]
          rw [hv4 1#5]; simp only [↓reduceIte, hvl3', hvl2, show 1 < 2 by decide, hsm3, hp3_x10]
          rw [dot_ptr_add8 0 (by omega)]; exact dot_read_a a b 1 (by omega) hbound
        have hp5_v2_1 : (p5.getVReg 2#5).2 = b.getD 1 0#64 := by
          rw [hv5 2#5]; simp only [↓reduceIte, hvl4, hvl3', hvl2, show 1 < 2 by decide, hm4', hsm3, hp4_x7]
          rw [dot_ptr_add8 (a.length + 0) (by omega), Nat.add_zero]
          exact dot_read_b a b 1 hlen (by omega) hbound
        have hp8_v4_1 : (p8.getVReg 4#5).2 = a.getD 1 0#64 * b.getD 1 0#64 := by
          rw [hv8 4#5, hv7 4#5, hv6 4#5]
          simp only [↓reduceIte, hvl5, hvl4, hvl3', hvl2, show 1 < 2 by decide, hp5_v1_1, hp5_v2_1]
        simp only [hvl2, show (2 : Nat) ≠ 1 by decide, ↓reduceIte, hp8_v4_1, h2, dotProductAux, BitVec.zero_add]
    · rw [hcf, hp8_cost]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [hle2] <;> omega
  · have hvl2 : vl0 = 2 := by omega
    have hp5_v1_1 : (p5.getVReg 1#5).2 = a.getD 1 0#64 := by
      rw [hv5 1#5]; simp only [show (1#5 : BitVec 5) ≠ 2#5 by decide, ↓reduceIte]
      rw [hv4 1#5]; simp only [↓reduceIte, hvl3', hvl2, show 1 < 2 by decide, hsm3, hp3_x10]
      rw [dot_ptr_add8 0 (by omega)]; exact dot_read_a a b 1 (by omega) hbound
    have hp5_v2_1 : (p5.getVReg 2#5).2 = b.getD 1 0#64 := by
      rw [hv5 2#5]; simp only [↓reduceIte, hvl4, hvl3', hvl2, show 1 < 2 by decide, hm4', hsm3, hp4_x7]
      rw [dot_ptr_add8 (a.length + 0) (by omega), Nat.add_zero]
      exact dot_read_b a b 1 hlen (by omega) hbound
    have hp8_v4_1 : (p8.getVReg 4#5).2 = a.getD 1 0#64 * b.getD 1 0#64 := by
      rw [hv8 4#5, hv7 4#5, hv6 4#5]
      simp only [↓reduceIte, hvl5, hvl4, hvl3', hvl2, show 1 < 2 by decide, hp5_v1_1, hp5_v2_1]
    have heq_f : (p7.getReg .x11 == p7.getReg .x0) = false := by
      rw [hp7_x11, hvl2, MachineState.getReg_x0]
      apply beq_false_of_ne; intro hz
      have hn := congrArg BitVec.toNat hz
      rw [dot_bv64_toNat_lt (a.length - 2) (by omega)] at hn
      have h0 : (0#64 : Word).toNat = 0 := rfl
      omega
    have hp8_pc : p8.pc = CODE_BASE + 32#64 := by rw [hp8', heq_f]; simp only [Bool.false_eq_true, ↓reduceIte, hp7]; rfl
    let chunks := (a.length - 2 + 1) / 2
    obtain ⟨stl, sd, r0, r1, hrl, hpd, hcd, hx1d, hv4d, hsum_d, hcod⟩ :=
      hloop chunks p8 2 (a.length - 2) (a.getD 0 0#64 * b.getD 0 0#64) (a.getD 1 0#64 * b.getD 1 0#64)
        (Nat.le_refl 2) (by omega) (by omega) rfl
        (by rw [hcd8', hcd7])
        (by rw [hm8', hm7', hm6', hm5', hm4', hsm3])
        hp8_pc hp8_x1
        (by simp only [hr8, hr7, hr6, hr5, hr4, hr3, reduceCtorEq, ↓reduceIte, hp2_x10])
        (by simp only [hr8, hr7, hr6, hr5, hr4, hr3, reduceCtorEq, ↓reduceIte, hp2_x7])
        (by rw [hr8, hp7_x11, hvl2])
        (Prod.ext hp8_v4_0 hp8_v4_1)
    obtain ⟨sv, hsv, hsv_pc', hsv_cd', _, hsv_c, hsv_r, hsv_v, hsv_vl, hsv_vt, hsv_vill⟩ :=
      dot_mk_vsetvli (by decide)
        (step_VSETVLI_vlmax sd .x5 VTYPEI_E64_M1_TUMU (by rw [hcd, hpd]; exact hc17) rfl (by decide))
    have hsv_pc : sv.pc = CODE_BASE + 72#64 := by rw [hsv_pc', hpd]; rfl
    obtain ⟨sf, hre, hpf, hx10f, hcf⟩ := hepi sv r0 r1
      (by rw [hsv_cd', hcd]) hsv_pc (by simp [hsv_r, hx1d]) hsv_vill hsv_vt
      (by rw [hsv_vl]; decide) (by rw [hsv_vl]; decide) (by rw [hsv_v 4#5, hv4d])
    refine ⟨(8 + stl) + 1 + 4, sf,
      stepN_trans (stepN_trans (stepN_trans hrun_pro hrl) (by rw [stepN_cons 0 sd sv hsv, stepN_zero])) hre,
      hpf, ?_, ?_⟩
    · rw [hx10f, hsv_vl]; simp only [show (2 : Nat) ≠ 1 by decide, ↓reduceIte, hsum_d]
      rw [← dotProductAux_eq_dotProductList a b hlen]
      have hlen_split : a.length = (a.length - 2) + 2 := by omega
      conv => rhs; rw [hlen_split]
      simp only [dotProductAux, BitVec.zero_add]
    · rw [hcf, hsv_c]; rw [hp8_cost] at hcod; obtain ⟨ha, hm, hb, hd⟩ := hcod
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [hle2, chunks] at ha hm hb hd ⊢ <;> omega

/-- Flagship real encoded-kernel dominance theorem (closes Audit-B #16):
    Comparing actual `Wrela.Isa.Rv64.stepN` execution of the encoded RVV 1.0 `dot_product`
    binary (`rvvDotProg`, including `vsetvli`, pointer increments, loop branches, `vredsum.vs`,
    and `vmv.x.s`) against the encoded scalar RV64IM `dot_product` binary (`scalarDotProg`) on
    ANY equal-length input arrays `a, b` (`1 ≤ n ≤ 512`):
    1. Both binaries halt at `HALT_ADDR` and compute the exact same `dotProductList a b` in `x10`.
    2. The RVV 1.0 binary strictly dominates the scalar RV64IM binary on ALL 4 hardware cost axes
       (`sVec.cost.le sScal.cost ∧ sVec.cost.total < sScal.cost.total`). -/
theorem rvvDotProg_dominates_scalarDotProg
    (a b : List Word)
    (hlen : a.length = b.length)
    (hpos : 1 ≤ a.length)
    (hbound : a.length + b.length ≤ 1024) :
    ∃ (stepsVec stepsScal : Nat) (sVec sScal : MachineState),
      stepN stepsVec (initDotKernelState rvvDotProg a b) = some sVec ∧
      stepN stepsScal (initDotKernelState scalarDotProg a b) = some sScal ∧
      sVec.pc = HALT_ADDR ∧
      sScal.pc = HALT_ADDR ∧
      sVec.getReg .x10 = dotProductList a b ∧
      sScal.getReg .x10 = dotProductList a b ∧
      sVec.cost.le sScal.cost ∧
      sVec.cost.total < sScal.cost.total := by
  obtain ⟨stepsVec, sVec, hrunV, hpcV, hx10V, hcostV⟩ := rvvDotProg_exec a b hlen hpos hbound
  obtain ⟨sScal, hrunS, hpcS, hx10S, hcostS⟩ := scalarDotProg_exec a b hlen hpos hbound
  obtain ⟨haV, hmV, hbV, hdV⟩ := hcostV
  refine ⟨stepsVec, 8 * a.length + 5, sVec, sScal, hrunV, hrunS, hpcV, hpcS, hx10V, hx10S, ?_, ?_⟩
  · rw [hcostS]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only at haV hmV hbV hdV ⊢ <;> split at haV <;> omega
  · rw [hcostS]
    simp only [CostVec.total]
    dsimp only at haV hmV hbV hdV
    split at haV <;> omega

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

/-- Project the base RV64IM architectural fields (including `ramEnd`) of a unified `MachineState`. -/
def stripVBase (s : MachineState) : MachineState :=
  { regs := s.regs, mem := s.mem, code := s.code, pc := s.pc, cost := s.cost, ramEnd := s.ramEnd }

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
    stripVBase (s.addCost c) = (stripVBase s).addCost c := by
  simp [stripVBase, MachineState.addCost]

private theorem stripVBase_setVReg (s : MachineState) (idx : BitVec 5) (val : Word × Word) :
    stripVBase (s.setVReg idx val) = stripVBase s := rfl

private theorem stripVBase_setVConfig (s : MachineState) (vt : BitVec 11) (vl : Nat) (vill : Bool) :
    stripVBase (s.setVConfig vt vl vill) = stripVBase s := rfl

private theorem stripVBase_clearLrReservation (s : MachineState) :
    stripVBase s.clearLrReservation = stripVBase s := rfl

private theorem toVState_clearLrReservation (s : MachineState) :
    toVState s.clearLrReservation = toVState s := rfl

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
    toVState (s.addCost c) = (toVState s).addCost c := by
  unfold toVState VState.addCost
  simp [stripVBase_addCost]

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
    have hbody : ∀ (v : Word) (vt : BitVec 11) (newVl : Nat) (vill : Bool),
        toVState ((((s.setReg rd v).setVConfig vt newVl vill).setPC (s.pc + 4#64)).clearLrReservation) =
        { toVState s with
          base  := ((toVState s).base.setReg rd v).setPC ((toVState s).base.pc + 4#64)
          vtype := vt
          vl    := newVl
          vill  := vill } := fun v vt newVl vill => by
      rw [toVState_clearLrReservation]
      unfold toVState
      simp only [stripVBase_setPC, stripVBase_setVConfig, stripVBase_setReg,
        MachineState.vregs_setPC, MachineState.vregs_setVConfig, MachineState.vregs_setReg,
        MachineState.vtype_setPC, MachineState.vtype_setVConfig,
        MachineState.vl_setPC, MachineState.vl_setVConfig,
        MachineState.vill_setPC, MachineState.vill_setVConfig]
      rfl
    have hvt_eq : extIsValidVTypeE64M1 vtypei = isValidVTypeE64M1 vtypei := rfl
    rw [hvt_eq]
    cases hv : isValidVTypeE64M1 vtypei with
    | false =>
      simp only [Bool.not_false, ↓reduceIte, Option.map_some]
      exact congrArg some (hbody 0#64 0#11 0 true)
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases hrs1 : rs1 = .x0
      · subst hrs1
        simp only [ne_eq, not_true_eq_false, ↓reduceIte]
        by_cases hrd : rd = .x0
        · subst hrd
          simp only [not_true_eq_false, ↓reduceIte, extIsConfigured_eq]
          by_cases hcfg : (toVState s).isConfiguredE64M1 = true
          · simp only [hcfg, ↓reduceIte, Option.map_some]
            exact congrArg some (hbody _ vtypei s.vl false)
          · simp only [hcfg]
            exact congrArg some (hbody 0#64 0#11 0 true)
        · simp only [hrd, not_false_eq_true, ↓reduceIte, Option.map_some]
          exact congrArg some (hbody 2#64 vtypei 2 false)
      · simp only [ne_eq, hrs1, not_false_eq_true, ↓reduceIte, Option.map_some, hgetReg]
        exact congrArg some (hbody _ vtypei (min (s.getReg rs1).toNat VLMAX_E64_M1) false)
  | vle64 vd rs1 vm =>
    have hvd0 : (vd.toBitVec5 == 0#5) = (vd == .v0) := by cases vd <;> rfl
    unfold VInstr.toExt execExt execV
    dsimp only
    rw [extIsConfigured_eq, hvd0, extLaneActive_eq, extLaneActive_eq, hgetReg]
    have hram : (toVState s).base.ramEnd = s.ramEnd := rfl
    rw [hram]
    cases h1 : (toVState s).isConfiguredE64M1 with
    | false => rfl
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases h2 : (!vm && vd == .v0) with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases h3 : ((toVState s).laneActive vm 0 && !isValidAlignedAddrIn s.ramEnd (s.getReg rs1) 8 ||
            (toVState s).laneActive vm 1 && !isValidAlignedAddrIn s.ramEnd (s.getReg rs1 + 8#64) 8) with
        | true => rfl
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some,
            toVState_clearLrReservation, toVState_setPC, toVState_setVReg]
          rfl
  | vse64 vs3 rs1 vm =>
    unfold VInstr.toExt execExt execV
    dsimp only
    rw [extIsConfigured_eq, extLaneActive_eq, extLaneActive_eq, hgetReg]
    have hram : (toVState s).base.ramEnd = s.ramEnd := rfl
    rw [hram]
    cases h1 : (toVState s).isConfiguredE64M1 with
    | false => rfl
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases h3 : ((toVState s).laneActive vm 0 && !isValidAlignedAddrIn s.ramEnd (s.getReg rs1) 8 ||
          (toVState s).laneActive vm 1 && !isValidAlignedAddrIn s.ramEnd (s.getReg rs1 + 8#64) 8) with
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
        simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some,
          toVState_clearLrReservation, toVState_setPC, toVState_setVReg]; rfl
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
        simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some,
          toVState_clearLrReservation, toVState_setPC, toVState_setVReg]; rfl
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
        simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some,
          toVState_clearLrReservation, toVState_setPC, toVState_setVReg]; rfl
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
        simp only [↓reduceIte, Option.map_some, toVState_clearLrReservation]
        exact congrArg some (toVState_setPC s (s.pc + 4#64))
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some,
          toVState_clearLrReservation, toVState_setPC, toVState_setVReg]; rfl
  | vmv_x_s rd vs2 =>
    unfold VInstr.toExt execExt execV
    dsimp only
    rw [extIsConfigured_eq]
    cases h1 : (toVState s).isConfiguredE64M1 with
    | false => rfl
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.map_some,
        toVState_clearLrReservation]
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
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.map_some,
        toVState_clearLrReservation, toVState_setPC, toVState_setVReg]; rfl
  | vmv_v_i vd simm5 =>
    unfold VInstr.toExt execExt execV
    dsimp only
    rw [extIsConfigured_eq]
    cases h1 : (toVState s).isConfiguredE64M1 with
    | false => rfl
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.map_some,
        toVState_clearLrReservation, toVState_setPC, toVState_setVReg]; rfl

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
