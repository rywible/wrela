/-
  BytesFilterProof: 6-kernel-verified RV64IM proof for `specs/v3/bytes_filter.wrela`.

  Proves that the real 15-instruction RV64IM binary `ExtendedBinWords.bytesFilterWords`:
  1. Filters any packed `Bytes` buffer (`len ≤ 1024`) keeping every byte `≥ threshold`
     in exact original order into a dynamic length-prefixed buffer at `OUT_BASE`.
  2. Executes within `≤ 16 * len(data) + 32` RV64IM steps (`deploy bytes_filter`).
  3. Produces exact `packBytesToU64 (filterBytes data thresh)` in `OUT_BASE`, so
     `WrelaCore.Core.DataAndStreams.unpackU64ToBytes` recovers the filtered `Bytes` bit-for-bit
     via `unpackU64ToBytes_packBytesToU64`.
  4. Satisfies all three ensures of `specs/v3/bytes_filter.wrela`.

  ZERO `sorry`, ZERO custom axioms, ZERO `native_decide`/`bv_decide`, ZERO floats.
-/
import WrelaCore.Isa.Rv64
import WrelaCore.Semantics
import WrelaCore.Constitution.Bridge
import WrelaCore.Core.DataAndStreams
import ExtendedBinWords
import ExtendedCommon

namespace ExtendedProofs.BytesFilter

open WrelaCore.Isa.Rv64
open WrelaCore.Semantics
open WrelaCore.Constitution
open WrelaCore.Core.DataAndStreams
open ExtendedBinWords
open ExtendedCommon

/-- Reference byte-filter semantics matching `specs/v3/bytes_filter.wrela`. -/
def filterBytes (bs : Bytes) (thresh : UInt8) : Bytes :=
  bs.filter (fun b => decide (thresh.toNat ≤ b.toNat))

private theorem filterBytes_length_le (bs : Bytes) (thresh : UInt8) :
    (filterBytes bs thresh).length ≤ bs.length := by
  unfold filterBytes
  exact List.length_filter_le _ bs

private theorem filterBytes_take_succ (bs : Bytes) (thresh : UInt8) (k : Nat) (hk : k < bs.length) :
    filterBytes (bs.take (k + 1)) thresh =
      if thresh.toNat ≤ (bs[k]'hk).toNat then
        filterBytes (bs.take k) thresh ++ [bs[k]'hk]
      else
        filterBytes (bs.take k) thresh := by
  unfold filterBytes
  rw [List.take_succ_eq_append_getElem hk, List.filter_append]
  by_cases h : thresh.toNat ≤ (bs[k]'hk).toNat <;> simp [h]

private theorem packChunksLE_getElem_eq_packWordLE_drop (bs : Bytes) (c : Nat)
    (hc : c < (packChunksLE bs).length) :
    (packChunksLE bs)[c]'hc = packWordLE (bs.drop (8 * c)) := by
  match bs with
  | [] => simp [packChunksLE] at hc
  | [b0] =>
    have hc0 : c = 0 := by simp [packChunksLE] at hc; omega
    subst hc0; rfl
  | [b0, b1] =>
    have hc0 : c = 0 := by simp [packChunksLE] at hc; omega
    subst hc0; rfl
  | [b0, b1, b2] =>
    have hc0 : c = 0 := by simp [packChunksLE] at hc; omega
    subst hc0; rfl
  | [b0, b1, b2, b3] =>
    have hc0 : c = 0 := by simp [packChunksLE] at hc; omega
    subst hc0; rfl
  | [b0, b1, b2, b3, b4] =>
    have hc0 : c = 0 := by simp [packChunksLE] at hc; omega
    subst hc0; rfl
  | [b0, b1, b2, b3, b4, b5] =>
    have hc0 : c = 0 := by simp [packChunksLE] at hc; omega
    subst hc0; rfl
  | [b0, b1, b2, b3, b4, b5, b6] =>
    have hc0 : c = 0 := by simp [packChunksLE] at hc; omega
    subst hc0; rfl
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
    cases c with
    | zero =>
      simp only [Nat.mul_zero, List.drop_zero, packChunksLE, List.getElem_cons_zero]
      unfold packWordLE pack8Nat byteNatAt
      rfl
    | succ c' =>
      have hc' : c' < (packChunksLE rest).length := by
        simp only [packChunksLE, List.length_cons] at hc; omega
      have ih := packChunksLE_getElem_eq_packWordLE_drop rest c' hc'
      have hdrop : (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest).drop (8 * (c' + 1)) =
          rest.drop (8 * c') := by
        have h1 : 8 * (c' + 1) = 8 + 8 * c' := by omega
        rw [h1, ← List.drop_drop]
        rfl
      rw [hdrop, ← ih]
      rfl

private theorem byteNatAt_drop (bs : Bytes) (off r : Nat) :
    byteNatAt (bs.drop off) r =
      if h : off + r < bs.length then (bs[off + r]'h).toNat else 0 := by
  unfold byteNatAt
  rw [List.getD_eq_getElem?_getD, List.getElem?_drop]
  by_cases h : off + r < bs.length
  · simp [h]
  · simp [h]

private theorem outBase_add_8_add (off r : Nat) (h : off + r < 0xC000) :
    (OUT_BASE + BitVec.ofNat 64 (8 * (off / 8 + 1))) + BitVec.ofNat 64 r =
      OUT_BASE + BitVec.ofNat 64 (8 + (8 * (off / 8) + r)) := by
  apply BitVec.eq_of_toNat_eq
  have hb : OUT_BASE.toNat = 0x40004000 := rfl
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  omega

private theorem readDword_outBase_chunk_eq_packWordLE (m : Word → BitVec 8) (out : Bytes)
    (hlen : out.length ≤ 1024)
    (hbytes : ∀ j (hj : j < out.length), m (OUT_BASE + BitVec.ofNat 64 (8 + j)) = (out[j]'hj).toBitVec)
    (hpad : ∀ j, out.length ≤ j → j < 1032 → m (OUT_BASE + BitVec.ofNat 64 (8 + j)) = 0#8)
    (c : Nat) (hc : c < (packChunksLE out).length) :
    readDword m (OUT_BASE + BitVec.ofNat 64 (8 * (c + 1))) = (packChunksLE out)[c]'hc := by
  rw [packChunksLE_getElem_eq_packWordLE_drop out c hc]
  have hclen : (packChunksLE out).length = (out.length + 7) / 8 := packChunksLE_length out
  have hcBound : 8 * c + 8 ≤ 1032 := by omega
  have hslot : ∀ r : Nat, r < 8 →
      (m (OUT_BASE + BitVec.ofNat 64 (8 * (c + 1)) + BitVec.ofNat 64 r)).toNat =
        byteNatAt (out.drop (8 * c)) r := by
    intro r hr
    have haddr : OUT_BASE + BitVec.ofNat 64 (8 * (c + 1)) + BitVec.ofNat 64 r =
        OUT_BASE + BitVec.ofNat 64 (8 + (8 * c + r)) := by
      apply BitVec.eq_of_toNat_eq
      have hb : OUT_BASE.toNat = 0x40004000 := rfl
      rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
          BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    rw [haddr, byteNatAt_drop]
    by_cases hlt : 8 * c + r < out.length
    · simp only [hlt, ↓reduceDIte, hbytes (8 * c + r) hlt]; rfl
    · simp only [hlt, ↓reduceDIte, hpad (8 * c + r) (by omega) (by omega)]; rfl
  have s0 : (m (OUT_BASE + BitVec.ofNat 64 (8 * (c + 1)))).toNat = byteNatAt (out.drop (8 * c)) 0 := by
    have h := hslot 0 (by decide); simpa using h
  have s1 := hslot 1 (by decide)
  have s2 := hslot 2 (by decide)
  have s3 := hslot 3 (by decide)
  have s4 := hslot 4 (by decide)
  have s5 := hslot 5 (by decide)
  have s6 := hslot 6 (by decide)
  have s7 := hslot 7 (by decide)
  unfold readDword packWordLE pack8Nat
  rw [s0, s1, s2, s3, s4, s5, s6, s7]
  congr 1
  omega

private theorem readOutWords_eq_packBytesToU64 (m : Word → BitVec 8) (out : Bytes)
    (hlen : out.length ≤ 1024)
    (hlenW : readDword m OUT_BASE = BitVec.ofNat 64 out.length)
    (hbytes : ∀ j (hj : j < out.length), m (OUT_BASE + BitVec.ofNat 64 (8 + j)) = (out[j]'hj).toBitVec)
    (hpad : ∀ j, out.length ≤ j → j < 1032 → m (OUT_BASE + BitVec.ofNat 64 (8 + j)) = 0#8) :
    readOutWords m (1 + (out.length + 7) / 8) = packBytesToU64 out := by
  apply List.ext_getElem
  · simp [readOutWords, readOutWordsAt, packBytesToU64, packChunksLE_length]; omega
  · intro idx h1 h2
    have h1' : idx < 1 + (out.length + 7) / 8 := by simpa [readOutWords_length] using h1
    rw [readOutWords_getElem m _ idx h1']
    cases idx with
    | zero =>
      simp only [Nat.mul_zero, BitVec.add_zero, packBytesToU64,
                 List.getElem_cons_zero]
      exact hlenW
    | succ c =>
      have hc : c < (packChunksLE out).length := by
        simp only [packBytesToU64, List.length_cons] at h2; omega
      simp only [packBytesToU64, List.getElem_cons_succ]
      exact readDword_outBase_chunk_eq_packWordLE m out hlen hbytes hpad c hc

private theorem in_out_byte_ne (i j : Nat) (hi : i < 1024) (hj : j < 1032) :
    IN_BASE + BitVec.ofNat 64 (8 + i) ≠ OUT_BASE + BitVec.ofNat 64 (8 + j) := by
  intro heq
  have hnat := congrArg BitVec.toNat heq
  rw [inBase_add_toNat (8 + i) (by omega), outBase_add_toNat (8 + j) (by omega)] at hnat
  have h1 : IN_BASE.toNat = 0x40000000 := rfl
  have h2 : OUT_BASE.toNat = 0x40004000 := rfl
  omega

private theorem out_byte_ne_of_ne (j1 j2 : Nat) (h1 : j1 < 1032) (h2 : j2 < 1032) (hne : j1 ≠ j2) :
    OUT_BASE + BitVec.ofNat 64 (8 + j1) ≠ OUT_BASE + BitVec.ofNat 64 (8 + j2) := by
  intro heq
  have hnat := congrArg BitVec.toNat heq
  rw [outBase_add_toNat (8 + j1) (by omega), outBase_add_toNat (8 + j2) (by omega)] at hnat
  omega

private theorem out_byte_ge8_ne_hdr (j k : Nat) (hj : j < 1032) (hk : k < 8) :
    OUT_BASE + BitVec.ofNat 64 (8 + j) ≠ OUT_BASE + BitVec.ofNat 64 k := by
  intro heq
  have hnat := congrArg BitVec.toNat heq
  rw [outBase_add_toNat (8 + j) (by omega), outBase_add_toNat k (by omega)] at hnat
  omega

private theorem zext_byte_ult_iff (b thresh : UInt8) :
    BitVec.ult (BitVec.zeroExtend 64 b.toBitVec) (BitVec.ofNat 64 thresh.toNat) =
      decide (b.toNat < thresh.toNat) := by
  unfold BitVec.ult
  have hb : (BitVec.zeroExtend 64 b.toBitVec).toNat = b.toNat := by
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, UInt8.toNat_toBitVec]
    have hlt := b.toNat_lt
    omega
  have ht : (BitVec.ofNat 64 thresh.toNat).toNat = thresh.toNat := by
    have hlt := thresh.toNat_lt
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  rw [hb, ht]

/-- End-to-end 6-kernel-verified RV64IM theorem for `bytes_filter`:
    for EVERY `data : Bytes` (`data.length ≤ 1024`) and EVERY `thresh : UInt8`,
    executing `ExtendedBinWords.bytesFilterWords` halts at `HALT_ADDR` within
    `16 * data.length + 32` steps, returns `(filterBytes data thresh).length` in `x10`,
    and populates `OUT_BASE` with exact `packBytesToU64 (filterBytes data thresh)`! -/
theorem bytesFilter_rv64_correct (data : Bytes) (hlen : data.length ≤ 1024) (thresh : UInt8) :
    let inp : PureInput :=
      { arrays := [packBytesToU64 data], scalars := [BitVec.ofNat 64 thresh.toNat] }
    let expected := filterBytes data thresh
    ∃ steps s',
      stepN steps (initPureState bytesFilterWords inp) = some s' ∧
      s'.pc = HALT_ADDR ∧
      s'.cost.total ≤ 16 * data.length + 32 ∧
      s'.getReg .x10 = BitVec.ofNat 64 expected.length ∧
      readOutWords s'.mem (1 + (expected.length + 7) / 8) = packBytesToU64 expected := by
  intro inp expected
  have hcode0  := fetch_at bytesFilterWords 0  (.LD   .x5  .x10 0#12)  (by decide) (by decide)
  have hcode1  := fetch_at bytesFilterWords 1  (.ADDI .x6  .x10 8#12)  (by decide) (by decide)
  have hcode2  := fetch_at bytesFilterWords 2  (.ADD  .x7  .x6  .x5)   (by decide) (by decide)
  have hcode3  := fetch_at bytesFilterWords 3  (.ADDI .x28 .x16 8#12)  (by decide) (by decide)
  have hcode4  := fetch_at bytesFilterWords 4  (.BGEU .x6  .x7  28#13) (by decide) (by decide)
  have hcode5  := fetch_at bytesFilterWords 5  (.LBU  .x29 .x6  0#12)  (by decide) (by decide)
  have hcode6  := fetch_at bytesFilterWords 6  (.BLTU .x29 .x12 12#13) (by decide) (by decide)
  have hcode7  := fetch_at bytesFilterWords 7  (.SB   .x28 .x29 0#12)  (by decide) (by decide)
  have hcode8  := fetch_at bytesFilterWords 8  (.ADDI .x28 .x28 1#12)  (by decide) (by decide)
  have hcode9  := fetch_at bytesFilterWords 9  (.ADDI .x6  .x6  1#12)  (by decide) (by decide)
  have hcode10 := fetch_at bytesFilterWords 10 (.BLTU .x6  .x7  (BitVec.ofNat 13 (8192 - 20))) (by decide) (by decide)
  have hcode11 := fetch_at bytesFilterWords 11 (.ADDI .x30 .x16 8#12)  (by decide) (by decide)
  have hcode12 := fetch_at bytesFilterWords 12 (.SUB  .x10 .x28 .x30)  (by decide) (by decide)
  have hcode13 := fetch_at bytesFilterWords 13 (.SD   .x16 .x10 0#12)  (by decide) (by decide)
  have hcode14 := fetch_at bytesFilterWords 14 (.JALR .x0  .x1  0#12)  (by decide) (by decide)
  -- Epilogue at idx 11 (PC = CODE_BASE + 44)
  have hepi : ∀ (s : MachineState),
      s.code = loadWords CODE_BASE bytesFilterWords →
      s.pc = CODE_BASE + 44#64 →
      s.getReg .x1 = HALT_ADDR →
      s.getReg .x16 = OUT_BASE →
      s.getReg .x28 = OUT_BASE + BitVec.ofNat 64 (8 + expected.length) →
      (∀ j (hj : j < expected.length), s.mem (OUT_BASE + BitVec.ofNat 64 (8 + j)) = (expected[j]'hj).toBitVec) →
      (∀ j, expected.length ≤ j → j < 1032 → s.mem (OUT_BASE + BitVec.ofNat 64 (8 + j)) = 0#8) →
      ∃ s', stepN 4 s = some s' ∧ s'.pc = HALT_ADDR ∧
        s'.cost = s.cost + { alu := 2, mem := 1, branch := 1, mulDiv := 0 } ∧
        s'.getReg .x10 = BitVec.ofNat 64 expected.length ∧
        readOutWords s'.mem (1 + (expected.length + 7) / 8) = packBytesToU64 expected := by
    intro s hsc hpc hx1 hx16 hx28 hbytes hpad
    have hexpLe : expected.length ≤ 1024 := Nat.le_trans (filterBytes_length_le data thresh) hlen
    obtain ⟨s1, hs1, hp1', hc1', hm1', hco1, hr1⟩ :=
      mk_step_reg (by decide) (step_ADDI s .x30 .x16 8#12 (by rw [hsc, hpc]; exact hcode11))
    have hp1 : s1.pc = CODE_BASE + 48#64 := by rw [hp1', hpc]; rfl
    have hc1 : s1.code = loadWords CODE_BASE bytesFilterWords := by rw [hc1', hsc]
    obtain ⟨s2, hs2, hp2', hc2', hm2', hco2, hr2⟩ :=
      mk_step_reg (by decide) (step_SUB s1 .x10 .x28 .x30 (by rw [hc1, hp1]; exact hcode12))
    have hp2 : s2.pc = CODE_BASE + 52#64 := by rw [hp2', hp1]; rfl
    have hc2 : s2.code = loadWords CODE_BASE bytesFilterWords := by rw [hc2', hc1]
    have hx10_2 : s2.getReg .x10 = BitVec.ofNat 64 expected.length := by
      rw [hr2]; simp only [↓reduceIte]
      rw [hr1]; simp only [reduceCtorEq, ↓reduceIte, hx28]
      rw [hr1]; simp only [↓reduceIte, hx16]
      have h1 : (OUT_BASE + BitVec.signExtend 64 8#12).toNat = OUT_BASE.toNat + 8 := by
        have h8 : (BitVec.signExtend 64 8#12).toNat = 8 := rfl
        have hb : OUT_BASE.toNat = 0x40004000 := rfl
        rw [BitVec.toNat_add, h8, Nat.mod_eq_of_lt (by omega)]
      apply BitVec.eq_of_toNat_eq
      have hb : OUT_BASE.toNat = 0x40004000 := rfl
      rw [BitVec.toNat_sub, outBase_add_toNat (8 + expected.length) (by omega), h1, BitVec.toNat_ofNat]
      omega
    have hx16_2 : s2.getReg .x16 = OUT_BASE := by simp [hr2, hr1, hx16]
    have hsdAddr : isValidAlignedAddr (s2.getReg .x16 + BitVec.signExtend 64 0#12) 8 = true := by
      rw [hx16_2, add_zero_imm]; exact outBase_valid_dword 0 (by unfold MAX_ARRAY_LEN; decide)
    obtain ⟨s3, hs3, hp3', hc3', hm3', hco3, hr3⟩ :=
      mk_step_mem (step_SD s2 .x16 .x10 0#12 (by rw [hc2, hp2]; exact hcode13) hsdAddr)
    have hp3 : s3.pc = CODE_BASE + 56#64 := by rw [hp3', hp2]; rfl
    have hc3 : s3.code = loadWords CODE_BASE bytesFilterWords := by rw [hc3', hc2]
    have hx1_3 : s3.getReg .x1 = HALT_ADDR := by simp [hr3, hr2, hr1, hx1]
    have hs4r := step_JALR s3 .x0 .x1 0#12 (by rw [hc3, hp3]; exact hcode14) (by rw [hx1_3]; rfl)
    simp only [MachineState.setReg_x0] at hs4r
    obtain ⟨s4, hs4, hp4', _, hm4', hco4, hr4⟩ := mk_step_pc hs4r
    have hmEq : s4.mem = writeDword s.mem OUT_BASE (BitVec.ofNat 64 expected.length) := by
      rw [hm4', hm3', hm2', hm1', hx16_2, add_zero_imm, hx10_2]
    refine ⟨s4,
      by rw [stepN_cons 3 s s1 hs1, stepN_cons 2 s1 s2 hs2, stepN_cons 1 s2 s3 hs3, stepN_cons 0 s3 s4 hs4, stepN_zero],
      by rw [hp4', hx1_3]; rfl,
      by rw [hco4, hco3, hco2, hco1, CostVec.add_assoc, CostVec.add_assoc, CostVec.add_assoc]; rfl,
      by rw [hr4, hr3, hx10_2], ?_⟩
    rw [hmEq]
    apply readOutWords_eq_packBytesToU64 _ expected hexpLe
    · exact readDword_writeDword_same s.mem OUT_BASE _
    · intro j hj
      rw [writeDword_byte_ne s.mem OUT_BASE (OUT_BASE + BitVec.ofNat 64 (8 + j)) _
            (fun k hk => out_byte_ge8_ne_hdr j k (by omega) hk)]
      exact hbytes j hj
    · intro j hge hlt
      rw [writeDword_byte_ne s.mem OUT_BASE (OUT_BASE + BitVec.ofNat 64 (8 + j)) _
            (fun k hk => out_byte_ge8_ne_hdr j k hlt hk)]
      exact hpad j hge hlt
  -- Loop induction over remaining input bytes `rem = data.length - k`
  have hloop : ∀ (rem : Nat) (s : MachineState) (k : Nat),
      k + rem = data.length →
      1 ≤ rem →
      s.code = loadWords CODE_BASE bytesFilterWords →
      s.pc = CODE_BASE + 20#64 →
      s.getReg .x1 = HALT_ADDR →
      s.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 + k) →
      s.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 + data.length) →
      s.getReg .x12 = BitVec.ofNat 64 thresh.toNat →
      s.getReg .x16 = OUT_BASE →
      s.getReg .x28 = OUT_BASE + BitVec.ofNat 64 (8 + (filterBytes (data.take k) thresh).length) →
      (∀ i (hi : i < data.length), s.mem (IN_BASE + BitVec.ofNat 64 (8 + i)) = (data[i]'hi).toBitVec) →
      (∀ j (hj : j < (filterBytes (data.take k) thresh).length),
        s.mem (OUT_BASE + BitVec.ofNat 64 (8 + j)) = ((filterBytes (data.take k) thresh)[j]'hj).toBitVec) →
      (∀ j, (filterBytes (data.take k) thresh).length ≤ j → j < 1032 →
        s.mem (OUT_BASE + BitVec.ofNat 64 (8 + j)) = 0#8) →
      ∃ steps s', stepN steps s = some s' ∧
        s'.pc = CODE_BASE + 44#64 ∧
        s'.code = loadWords CODE_BASE bytesFilterWords ∧
        s'.getReg .x1 = HALT_ADDR ∧
        s'.getReg .x16 = OUT_BASE ∧
        s'.getReg .x28 = OUT_BASE + BitVec.ofNat 64 (8 + expected.length) ∧
        s'.cost.le (s.cost + { alu := 2 * rem, mem := 2 * rem, branch := 2 * rem, mulDiv := 0 }) ∧
        (∀ j (hj : j < expected.length), s'.mem (OUT_BASE + BitVec.ofNat 64 (8 + j)) = (expected[j]'hj).toBitVec) ∧
        (∀ j, expected.length ≤ j → j < 1032 → s'.mem (OUT_BASE + BitVec.ofNat 64 (8 + j)) = 0#8) := by
    intro rem
    induction rem with
    | zero => intro _ _ _ h1; omega
    | succ rem' ih =>
      intro s k hsum _ hsc hpc hx1 hx6 hx7 hx12 hx16 hx28 hin hout hpad
      have hkLt : k < data.length := by omega
      let curOut := filterBytes (data.take k) thresh
      have hcurLe : curOut.length ≤ k := by
        dsimp only [curOut]
        have h1 := filterBytes_length_le (data.take k) thresh
        have h2 : (data.take k).length = k := List.length_take_of_le (by omega)
        omega
      -- idx 5: LBU x29, 0(x6)
      have hlbuAddr : isValidAlignedAddr (s.getReg .x6 + BitVec.signExtend 64 0#12) 1 = true := by
        rw [hx6, add_zero_imm]; exact inBase_valid_byte (8 + k) (by omega)
      obtain ⟨s1, hs1, hp1', hc1', hm1', hco1, hr1⟩ :=
        mk_step_reg (by decide) (step_LBU s .x29 .x6 0#12 (by rw [hsc, hpc]; exact hcode5) hlbuAddr)
      have hp1 : s1.pc = CODE_BASE + 24#64 := by rw [hp1', hpc]; rfl
      have hc1 : s1.code = loadWords CODE_BASE bytesFilterWords := by rw [hc1', hsc]
      have hx29 : s1.getReg .x29 = BitVec.zeroExtend 64 (data[k]'hkLt).toBitVec := by
        rw [hr1]; simp only [↓reduceIte, hx6, add_zero_imm, readByte]
        exact congrArg (BitVec.zeroExtend 64) (hin k hkLt)
      have hx12_1 : s1.getReg .x12 = BitVec.ofNat 64 thresh.toNat := by simp [hr1, hx12]
      -- idx 6: BLTU x29, x12, +12
      have hs2raw := step_BLTU s1 .x29 .x12 12#13 (by rw [hc1, hp1]; exact hcode6) (by decide)
        (fun _ => by rw [hp1]; rfl)
      have hult : BitVec.ult (s1.getReg .x29) (s1.getReg .x12) =
          decide ((data[k]'hkLt).toNat < thresh.toNat) := by
        rw [hx29, hx12_1]; exact zext_byte_ult_iff (data[k]'hkLt) thresh
      have hnextOut : filterBytes (data.take (k + 1)) thresh =
          if thresh.toNat ≤ (data[k]'hkLt).toNat then curOut ++ [data[k]'hkLt] else curOut :=
        filterBytes_take_succ data thresh k hkLt
      -- Join at idx 9 (PC = CODE_BASE + 36)
      have hjoin : ∃ stM sM,
          stepN stM s = some sM ∧
          sM.pc = CODE_BASE + 36#64 ∧
          sM.code = loadWords CODE_BASE bytesFilterWords ∧
          sM.getReg .x1 = HALT_ADDR ∧
          sM.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 + k) ∧
          sM.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 + data.length) ∧
          sM.getReg .x12 = BitVec.ofNat 64 thresh.toNat ∧
          sM.getReg .x16 = OUT_BASE ∧
          sM.getReg .x28 = OUT_BASE + BitVec.ofNat 64 (8 + (filterBytes (data.take (k + 1)) thresh).length) ∧
          sM.cost.le (s.cost + { alu := 1, mem := 2, branch := 1, mulDiv := 0 }) ∧
          (∀ i (hi : i < data.length), sM.mem (IN_BASE + BitVec.ofNat 64 (8 + i)) = (data[i]'hi).toBitVec) ∧
          (∀ j (hj : j < (filterBytes (data.take (k + 1)) thresh).length),
            sM.mem (OUT_BASE + BitVec.ofNat 64 (8 + j)) = ((filterBytes (data.take (k + 1)) thresh)[j]'hj).toBitVec) ∧
          (∀ j, (filterBytes (data.take (k + 1)) thresh).length ≤ j → j < 1032 →
            sM.mem (OUT_BASE + BitVec.ofNat 64 (8 + j)) = 0#8) := by
        by_cases hltB : (data[k]'hkLt).toNat < thresh.toNat
        · -- Taken branch: skip write
          have hnotge : ¬ (thresh.toNat ≤ (data[k]'hkLt).toNat) := by omega
          rw [hnextOut]; simp only [hnotge, ↓reduceIte]
          rw [hult, decide_eq_true hltB] at hs2raw
          simp only [↓reduceIte] at hs2raw
          obtain ⟨s2, hs2, hp2', hc2', hm2', hco2, hr2⟩ := mk_step_pc hs2raw
          refine ⟨2, s2, by rw [stepN_cons 1 s s1 hs1, stepN_cons 0 s1 s2 hs2, stepN_zero],
            by rw [hp2', hp1]; rfl, by rw [hc2', hc1],
            by simp [hr2, hr1, hx1], by simp [hr2, hr1, hx6], by simp [hr2, hr1, hx7],
            by simp [hr2, hr1, hx12], by simp [hr2, hr1, hx16], by simp [hr2, hr1, hx28, curOut],
            by rw [hco2, hco1]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
            by rw [hm2', hm1']; exact hin, by rw [hm2', hm1']; exact hout, by rw [hm2', hm1']; exact hpad⟩
        · -- Fallthrough: SB + ADDI x28
          have hge : thresh.toNat ≤ (data[k]'hkLt).toNat := by omega
          rw [hnextOut]; simp only [hge, ↓reduceIte]
          rw [hult, decide_eq_false hltB] at hs2raw
          simp only [Bool.false_eq_true, ↓reduceIte] at hs2raw
          obtain ⟨s2, hs2, hp2', hc2', hm2', hco2, hr2⟩ := mk_step_pc hs2raw
          have hp2 : s2.pc = CODE_BASE + 28#64 := by rw [hp2', hp1]; rfl
          have hc2 : s2.code = loadWords CODE_BASE bytesFilterWords := by rw [hc2', hc1]
          have hx28_2 : s2.getReg .x28 = OUT_BASE + BitVec.ofNat 64 (8 + curOut.length) := by
            simp [hr2, hr1, hx28, curOut]
          have hx29_2 : s2.getReg .x29 = BitVec.zeroExtend 64 (data[k]'hkLt).toBitVec := by
            rw [hr2, hx29]
          have hsbAddr : isValidAlignedAddr (s2.getReg .x28 + BitVec.signExtend 64 0#12) 1 = true := by
            rw [hx28_2, add_zero_imm]; exact outBase_valid_byte (8 + curOut.length) (by omega)
          obtain ⟨s3, hs3, hp3', hc3', hm3', hco3, hr3⟩ :=
            mk_step_mem (step_SB s2 .x28 .x29 0#12 (by rw [hc2, hp2]; exact hcode7) hsbAddr)
          have hp3 : s3.pc = CODE_BASE + 32#64 := by rw [hp3', hp2]; rfl
          have hc3 : s3.code = loadWords CODE_BASE bytesFilterWords := by rw [hc3', hc2]
          obtain ⟨s4, hs4, hp4', hc4', hm4', hco4, hr4⟩ :=
            mk_step_reg (by decide) (step_ADDI s3 .x28 .x28 1#12 (by rw [hc3, hp3]; exact hcode8))
          have hbyteVal : BitVec.setWidth 8 (s2.getReg .x29) = (data[k]'hkLt).toBitVec := by
            rw [hx29_2]
            apply BitVec.eq_of_toNat_eq
            have hlt := (data[k]'hkLt).toNat_lt
            simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, UInt8.toNat_toBitVec]
            omega
          have hm4Eq : s4.mem = writeByte s.mem (OUT_BASE + BitVec.ofNat 64 (8 + curOut.length)) (data[k]'hkLt).toBitVec := by
            rw [hm4', hm3', hm2', hm1', hx28_2, add_zero_imm, hbyteVal]
          have hx28_4 : s4.getReg .x28 = OUT_BASE + BitVec.ofNat 64 (8 + (curOut ++ [data[k]'hkLt]).length) := by
            rw [hr4]; simp only [↓reduceIte, hr3, hx28_2]
            have h1 : 8 + (curOut ++ [data[k]'hkLt]).length = (8 + curOut.length) + 1 := by simp; omega
            rw [h1]
            exact addr_add_1 OUT_BASE (8 + curOut.length) (by have : OUT_BASE.toNat = 0x40004000 := rfl; omega)
          refine ⟨4, s4,
            by rw [stepN_cons 3 s s1 hs1, stepN_cons 2 s1 s2 hs2, stepN_cons 1 s2 s3 hs3, stepN_cons 0 s3 s4 hs4, stepN_zero],
            by rw [hp4', hp3]; rfl, by rw [hc4', hc3],
            by simp [hr4, hr3, hr2, hr1, hx1], by simp [hr4, hr3, hr2, hr1, hx6],
            by simp [hr4, hr3, hr2, hr1, hx7], by simp [hr4, hr3, hr2, hr1, hx12],
            by simp [hr4, hr3, hr2, hr1, hx16], hx28_4,
            by rw [hco4, hco3, hco2, hco1]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
            ?_, ?_, ?_⟩
          · intro i hi
            rw [hm4Eq, writeByte_ne _ _ _ _ (in_out_byte_ne i curOut.length (by omega) (by omega))]
            exact hin i hi
          · intro j hj
            rw [hm4Eq]
            by_cases hjlt : j < curOut.length
            · rw [writeByte_ne _ _ _ _ (out_byte_ne_of_ne j curOut.length (by omega) (by omega) (by omega))]
              rw [hout j hjlt, List.getElem_append_left hjlt]
            · have hjeq : j = curOut.length := by simp at hj; omega
              subst hjeq
              rw [writeByte_same]
              simp
          · intro j hgeJ hltJ
            rw [hm4Eq]
            have hne : j ≠ curOut.length := by simp at hgeJ; omega
            rw [writeByte_ne _ _ _ _ (out_byte_ne_of_ne j curOut.length hltJ (by omega) hne)]
            exact hpad j (by dsimp only [curOut] at hgeJ; simp at hgeJ; omega) hltJ
      obtain ⟨stM, sM, hrM, hpM, hcM, hx1M, hx6M, hx7M, hx12M, hx16M, hx28M, hcoM, hinM, houtM, hpadM⟩ := hjoin
      -- idx 9: ADDI x6, x6, 1
      obtain ⟨sInc, hsInc, hpInc', hcInc', hmInc', hcoInc, hrInc⟩ :=
        mk_step_reg (by decide) (step_ADDI sM .x6 .x6 1#12 (by rw [hcM, hpM]; exact hcode9))
      have hpInc : sInc.pc = CODE_BASE + 40#64 := by rw [hpInc', hpM]; rfl
      have hcInc : sInc.code = loadWords CODE_BASE bytesFilterWords := by rw [hcInc', hcM]
      have hx6Inc : sInc.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 + (k + 1)) := by
        rw [hrInc]; simp only [↓reduceIte, hx6M]
        have h1 : 8 + (k + 1) = (8 + k) + 1 := by omega
        rw [h1]; exact addr_add_1 IN_BASE (8 + k) (by have : IN_BASE.toNat = 0x40000000 := rfl; omega)
      have hx7Inc : sInc.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 + data.length) := by simp [hrInc, hx7M]
      -- idx 10: BLTU x6, x7, -20
      obtain ⟨sBr, hsBr, hpBr', hcBr', hmBr', hcoBr, hrBr⟩ := mk_step_pc
        (step_BLTU sInc .x6 .x7 (BitVec.ofNat 13 (8192 - 20)) (by rw [hcInc, hpInc]; exact hcode10)
          (by decide) (fun _ => by rw [hpInc]; rfl))
      have hbrUlt : BitVec.ult (sInc.getReg .x6) (sInc.getReg .x7) = decide (k + 1 < data.length) := by
        rw [hx6Inc, hx7Inc]
        have h := byte_ptr_ult_iff IN_BASE (8 + (k + 1)) (8 + data.length)
          (by have : IN_BASE.toNat = 0x40000000 := rfl; omega)
        rw [h]; by_cases hlt : k + 1 < data.length <;> simp [hlt] <;> omega
      have hrunIter : stepN (stM + 2) s = some sBr :=
        stepN_trans hrM (by rw [stepN_cons 1 sM sInc hsInc, stepN_cons 0 sInc sBr hsBr, stepN_zero])
      have hcostIter : sBr.cost.le (s.cost + { alu := 2, mem := 2, branch := 2, mulDiv := 0 }) := by
        rw [hcoBr, hcoInc]; obtain ⟨ha, hm, hb, hd⟩ := hcoM
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha hm hb hd ⊢ <;> omega
      cases rem' with
      | zero =>
        have hkEnd : k + 1 = data.length := by omega
        have htakeAll : data.take (k + 1) = data := by rw [hkEnd, List.take_length]
        have hnotlt : ¬ (k + 1 < data.length) := by omega
        refine ⟨stM + 2, sBr, hrunIter,
          by rw [hpBr', hbrUlt, decide_eq_false hnotlt]; simp only [Bool.false_eq_true, ↓reduceIte, hpInc]; rfl,
          by rw [hcBr', hcInc], by simp [hrBr, hrInc, hx1M], by simp [hrBr, hrInc, hx16M],
          by simp only [hrBr, hrInc, hx28M, htakeAll]; rfl,
          by obtain ⟨ha, hm, hb, hd⟩ := hcostIter; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha hm hb hd ⊢ <;> omega,
          by rw [hmBr', hmInc']; simpa [htakeAll, expected] using houtM,
          by rw [hmBr', hmInc']; simpa [htakeAll, expected] using hpadM⟩
      | succ rem'' =>
        have hltNext : k + 1 < data.length := by omega
        obtain ⟨stRest, sEnd, hrRest, hpEnd, hcEnd, hx1End, hx16End, hx28End, hcoEnd, houtEnd, hpadEnd⟩ :=
          ih sBr (k + 1) (by omega) (by omega)
            (by rw [hcBr', hcInc])
            (by rw [hpBr', hbrUlt, decide_eq_true hltNext]; simp only [↓reduceIte, hpInc]; rfl)
            (by simp [hrBr, hrInc, hx1M])
            (by rw [hrBr, hx6Inc])
            (by rw [hrBr, hx7Inc])
            (by simp [hrBr, hrInc, hx12M])
            (by simp [hrBr, hrInc, hx16M])
            (by simp [hrBr, hrInc, hx28M])
            (by rw [hmBr', hmInc']; exact hinM)
            (by rw [hmBr', hmInc']; exact houtM)
            (by rw [hmBr', hmInc']; exact hpadM)
        refine ⟨(stM + 2) + stRest, sEnd, stepN_trans hrunIter hrRest,
          hpEnd, hcEnd, hx1End, hx16End, hx28End, ?_, houtEnd, hpadEnd⟩
        obtain ⟨ha1, hm1, hb1, hd1⟩ := hcostIter
        obtain ⟨ha2, hm2, hb2, hd2⟩ := hcoEnd
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
          simp only [CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv,
                     Nat.mul_add, Nat.mul_one] at ha1 hm1 hb1 hd1 ha2 hm2 hb2 hd2 ⊢ <;> omega
  -- Prologue (idx 0..4)
  let s0 := initPureState bytesFilterWords inp
  have hpackLen : (packBytesToU64 data).length ≤ MAX_ARRAY_LEN := by
    unfold packBytesToU64 MAX_ARRAY_LEN; simp [packChunksLE_length]; omega
  obtain ⟨p1, hp0, hp1', hc1', hm1', hco1, hr1⟩ := mk_step_reg (by decide)
    (step_LD s0 .x5 .x10 0#12 (by simp only [s0, initPureState_code, initPureState_pc]; exact hcode0)
      (by simp only [s0, initPureState_x10, add_zero_imm]; exact inBase_valid_dword 0 (by unfold MAX_ARRAY_LEN; decide)))
  have hp1 : p1.pc = CODE_BASE + 4#64 := by rw [hp1']; rfl
  have hc1 : p1.code = loadWords CODE_BASE bytesFilterWords := by rw [hc1']; rfl
  have hx5_1 : p1.getReg .x5 = BitVec.ofNat 64 data.length := by
    rw [hr1]; simp only [↓reduceIte, s0, initPureState_x10, add_zero_imm, initPureState_mem, inp]
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
    have hr := readDword_initPureMem (packBytesToU64 data) 0 (by unfold packBytesToU64; simp) hpackLen
    simpa [packBytesToU64] using hr
  obtain ⟨p2, hp1s, hp2', hc2', hm2', hco2, hr2⟩ :=
    mk_step_reg (by decide) (step_ADDI p1 .x6 .x10 8#12 (by rw [hc1, hp1]; exact hcode1))
  have hp2 : p2.pc = CODE_BASE + 8#64 := by rw [hp2', hp1]; rfl
  have hc2 : p2.code = loadWords CODE_BASE bytesFilterWords := by rw [hc2', hc1]
  have hx6_2 : p2.getReg .x6 = IN_BASE + BitVec.ofNat 64 8 := by
    rw [hr2]; simp only [↓reduceIte, hr1, s0, initPureState_x10]; rfl
  obtain ⟨p3, hp2s, hp3', hc3', hm3', hco3, hr3⟩ :=
    mk_step_reg (by decide) (step_ADD p2 .x7 .x6 .x5 (by rw [hc2, hp2]; exact hcode2))
  have hp3 : p3.pc = CODE_BASE + 12#64 := by rw [hp3', hp2]; rfl
  have hc3 : p3.code = loadWords CODE_BASE bytesFilterWords := by rw [hc3', hc2]
  have hx7_3 : p3.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 + data.length) := by
    rw [hr3]; simp only [↓reduceIte, hx6_2]
    rw [hr2]; simp only [reduceCtorEq, ↓reduceIte, hx5_1]
    apply BitVec.eq_of_toNat_eq
    have hb : IN_BASE.toNat = 0x40000000 := rfl
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
    omega
  obtain ⟨p4, hp3s, hp4', hc4', hm4', hco4, hr4⟩ :=
    mk_step_reg (by decide) (step_ADDI p3 .x28 .x16 8#12 (by rw [hc3, hp3]; exact hcode3))
  have hp4 : p4.pc = CODE_BASE + 16#64 := by rw [hp4', hp3]; rfl
  have hc4 : p4.code = loadWords CODE_BASE bytesFilterWords := by rw [hc4', hc3]
  have hx28_4 : p4.getReg .x28 = OUT_BASE + BitVec.ofNat 64 8 := by
    rw [hr4]; simp only [↓reduceIte, hr3, hr2, hr1, s0, initPureState_x16]; rfl
  obtain ⟨p5, hp4s, hp5', hc5', hm5', hco5, hr5⟩ := mk_step_pc
    (step_BGEU p4 .x6 .x7 28#13 (by rw [hc4, hp4]; exact hcode4) (by decide) (fun _ => by rw [hp4]; rfl))
  have hproRun : stepN 5 s0 = some p5 := by
    rw [stepN_cons 4 s0 p1 hp0, stepN_cons 3 p1 p2 hp1s, stepN_cons 2 p2 p3 hp2s,
        stepN_cons 1 p3 p4 hp3s, stepN_cons 0 p4 p5 hp4s, stepN_zero]
  have hproMem : p5.mem = initMemWords IN_BASE (packBytesToU64 data) := by
    rw [hm5', hm4', hm3', hm2', hm1']; simp [s0, inp]
  have hproCost : p5.cost = { alu := 3, mem := 1, branch := 1, mulDiv := 0 } := by
    rw [hco5, hco4, hco3, hco2, hco1]; rfl
  have hproUlt : BitVec.ult (p4.getReg .x6) (p4.getReg .x7) = decide (0 < data.length) := by
    have h6 : p4.getReg .x6 = IN_BASE + BitVec.ofNat 64 8 := by simp [hr4, hr3, hx6_2]
    have h7 : p4.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 + data.length) := by simp [hr4, hx7_3]
    rw [h6, h7]
    have h := byte_ptr_ult_iff IN_BASE 8 (8 + data.length) (by have : IN_BASE.toNat = 0x40000000 := rfl; omega)
    rw [h]; by_cases hz : 0 < data.length <;> simp [hz] <;> omega
  cases hlen0 : data.length with
  | zero =>
    have hnil : data = [] := List.eq_nil_of_length_eq_zero hlen0
    subst hnil
    have hpc5 : p5.pc = CODE_BASE + 44#64 := by
      rw [hp5', hproUlt]; simp [hp4]; rfl
    obtain ⟨sFin, hrEpi, hpFin, hcoFin, hx10Fin, houtFin⟩ := hepi p5
      (by rw [hc5', hc4]) hpc5
      (by simp [hr5, hr4, hr3, hr2, hr1, s0])
      (by simp [hr5, hr4, hr3, hr2, hr1, s0])
      (by simp [hr5, hx28_4, expected, filterBytes])
      (fun j hj => by simp [expected, filterBytes] at hj)
      (fun j _ hlt => by rw [hproMem]; exact initMemWords_packBytesToU64_outBase_zero [] hlen (8 + j) (by omega))
    refine ⟨9, sFin, stepN_trans hproRun hrEpi, hpFin, ?_, hx10Fin, houtFin⟩
    rw [hcoFin, hproCost]; decide
  | succ n' =>
    have hpos : 0 < data.length := by omega
    have hpc5 : p5.pc = CODE_BASE + 20#64 := by
      rw [hp5', hproUlt, decide_eq_true hpos]; simp [hp4]; rfl
    have hx12_5 : p5.getReg .x12 = BitVec.ofNat 64 thresh.toNat := by
      simp [hr5, hr4, hr3, hr2, hr1, s0, initPureState_x12, pureMetaArgs, inp]
    obtain ⟨stL, sMid, hrL, hpMid, hcMid, hx1Mid, hx16Mid, hx28Mid, hcoMid, houtMid, hpadMid⟩ :=
      hloop data.length p5 0 (by omega) (by omega)
        (by rw [hc5', hc4]) hpc5
        (by simp [hr5, hr4, hr3, hr2, hr1, s0])
        (by simp [hr5, hr4, hr3, hx6_2])
        (by simp [hr5, hr4, hx7_3])
        hx12_5
        (by simp [hr5, hr4, hr3, hr2, hr1, s0])
        (by simp [hr5, hx28_4, filterBytes])
        (fun i hi => by rw [hproMem]; exact readByte_initMemWords_packBytesToU64 data hlen i hi)
        (fun j hj => by simp [filterBytes] at hj)
        (fun j _ hlt => by rw [hproMem]; exact initMemWords_packBytesToU64_outBase_zero data hlen (8 + j) (by omega))
    obtain ⟨sFin, hrEpi, hpFin, hcoFin, hx10Fin, houtFin⟩ :=
      hepi sMid hcMid hpMid hx1Mid hx16Mid hx28Mid houtMid hpadMid
    refine ⟨(5 + stL) + 4, sFin, stepN_trans (stepN_trans hproRun hrL) hrEpi, hpFin, ?_, hx10Fin, houtFin⟩
    rw [hcoFin]
    obtain ⟨ha, hm, hb, hd⟩ := hcoMid
    rw [hproCost] at ha hm hb hd
    simp only [CostVec.total, CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv] at ha hm hb hd ⊢
    omega

/-- Round-trip theorem binding the RV64IM output directly to `WrelaCore.Core.DataAndStreams.unpackU64ToBytes_packBytesToU64`:
    unpacking the RV64IM dynamic output buffer recovers `filterBytes data thresh` bit-for-bit! -/
theorem bytesFilter_unpack_roundtrip (data : Bytes) (hlen : data.length ≤ 1024) (thresh : UInt8) :
    let inp : PureInput :=
      { arrays := [packBytesToU64 data], scalars := [BitVec.ofNat 64 thresh.toNat] }
    let expected := filterBytes data thresh
    ∃ steps s',
      stepN steps (initPureState bytesFilterWords inp) = some s' ∧
      s'.pc = HALT_ADDR ∧
      unpackU64ToBytes (readOutWords s'.mem (1 + (expected.length + 7) / 8)) = expected := by
  intro inp expected
  obtain ⟨steps, s', hrun, hpc, _, _, hout⟩ := bytesFilter_rv64_correct data hlen thresh
  refine ⟨steps, s', hrun, hpc, ?_⟩
  rw [hout]
  have hlt64 : expected.length < 2 ^ 64 := by
    dsimp only [expected]
    have := filterBytes_length_le data thresh; omega
  exact unpackU64ToBytes_packBytesToU64 expected hlt64

private theorem filterBytes_index_witness (bs : Bytes) (thresh : UInt8) :
    ∀ k (hk : k < (filterBytes bs thresh).length),
      ∃ i, ∃ hi : i < bs.length,
        thresh.toNat ≤ (bs[i]'hi).toNat ∧
        (filterBytes bs thresh)[k]'hk = bs[i]'hi ∧
        (filterBytes (bs.take i) thresh).length = k := by
  induction bs with
  | nil => intro k hk; simp [filterBytes] at hk
  | cons b rest ih =>
    intro k hk
    by_cases hb : thresh.toNat ≤ b.toNat
    · have hcons : filterBytes (b :: rest) thresh = b :: filterBytes rest thresh := by
        simp [filterBytes, hb]
      cases k with
      | zero =>
        refine ⟨0, by simp, hb, ?_, by simp [filterBytes]⟩
        simp [hcons]
      | succ k' =>
        have hk' : k' < (filterBytes rest thresh).length := by
          rw [hcons] at hk; simp at hk; omega
        obtain ⟨i, hi, hge, heq, hpref⟩ := ih k' hk'
        refine ⟨i + 1, by simp; omega, hge, ?_, ?_⟩
        · simp [hcons, heq]
        · simp [filterBytes, hb] at hpref ⊢
          exact hpref
    · have hskip : filterBytes (b :: rest) thresh = filterBytes rest thresh := by
        simp [filterBytes, hb]
      have hk' : k < (filterBytes rest thresh).length := by rw [← hskip]; exact hk
      obtain ⟨i, hi, hge, heq, hpref⟩ := ih k hk'
      refine ⟨i + 1, by simp; omega, hge, ?_, ?_⟩
      · simp [hskip, heq]
      · simp [filterBytes, hb] at hpref ⊢
        exact hpref

/-- Proves all three `ensure` clauses of `specs/v3/bytes_filter.wrela`:
    exact count length, pointwise `≥ threshold`, and order-preserving index witness. -/
theorem bytesFilter_spec_ensures (data : Bytes) (thresh : UInt8) :
    let out := filterBytes data thresh
    out.length = (data.filter (fun b => decide (thresh.toNat ≤ b.toNat))).length ∧
    (∀ k (hk : k < out.length), thresh.toNat ≤ (out[k]'hk).toNat) ∧
    (∀ k (hk : k < out.length),
      ∃ i, ∃ hi : i < data.length,
        thresh.toNat ≤ (data[i]'hi).toNat ∧
        out[k]'hk = data[i]'hi ∧
        (filterBytes (data.take i) thresh).length = k) := by
  refine ⟨rfl, ?_, filterBytes_index_witness data thresh⟩
  intro k hk
  obtain ⟨_, _, hge, heq, _⟩ := filterBytes_index_witness data thresh k hk
  rw [heq]; exact hge

end ExtendedProofs.BytesFilter
