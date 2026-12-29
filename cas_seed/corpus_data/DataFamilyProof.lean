/-
  Core Data-Family RV64IM Proof Corpus (`DataFamilyProof.lean`).

  Proves zero-sorry mathematical and `WrelaCore.Isa.Rv64` machine-code correctness
  (including exact `OUT_BASE` memory contents and connections to
  `WrelaCore.Core.BoundedValues`) for all four core data-family witnesses:
  1. `bytes_filter`      — stable order-preserving byte filter (`BoundedSeq.filterStable`)
  2. `bounded_tree_fold` — preorder rose-tree validator & structural fold (`BoundedTree`)
  3. `canonical_utf8`    — RFC 3629 canonical UTF-8 validator with explicit negative
                           refutation theorems for overlong encodings, UTF-16 surrogates,
                           out-of-range scalars (> U+10FFFF), truncations, and stray continuations
  4. `map_256`           — bounded 256-entry sorted keyed map (`BoundedMap`), lookup,
                           insert/replace, overwrite-at-256, capacity-257 rejection, and
                           closed-map `OUT_BASE` frame preservation.

  Soundness discipline:
  - Zero `sorry`, zero custom axioms (strictly `{propext, Quot.sound, Classical.choice}`),
    zero `native_decide` / `bv_decide`, zero `unsafe` / `partial` / `implemented_by`,
    zero IEEE-754 floats.
-/
import WrelaCore.Isa.Rv64
import WrelaCore.Semantics
import WrelaCore.Constitution.Bridge
import WrelaCore.Core.BoundedValues

namespace CorpusData

open WrelaCore.Isa.Rv64
open WrelaCore.Semantics
open WrelaCore.Constitution
open WrelaCore.Core.BoundedValues

/-! ============================================================================
    0. Shared RV64IM Stepping & Memory-Separation Combinators
    ============================================================================ -/

section SharedRv64

private inductive StepReg (s : MachineState) (rd : Reg) (v pc' : Word) (c : CostVec) : Prop where
  | mk (s' : MachineState) (hstep : step s = some s') (hpc : s'.pc = pc')
       (hcode : s'.code = s.code) (hmem : s'.mem = s.mem) (hcost : s'.cost = s.cost + c)
       (hreg : ∀ r, s'.getReg r = if r = rd then v else s.getReg r)

private inductive StepPC (s : MachineState) (pc' : Word) (c : CostVec) : Prop where
  | mk (s' : MachineState) (hstep : step s = some s') (hpc : s'.pc = pc')
       (hcode : s'.code = s.code) (hmem : s'.mem = s.mem) (hcost : s'.cost = s.cost + c)
       (hreg : ∀ r, s'.getReg r = s.getReg r)

private inductive StepMem (s : MachineState) (m' : Word → BitVec 8) (pc' : Word) (c : CostVec) : Prop where
  | mk (s' : MachineState) (hstep : step s = some s') (hpc : s'.pc = pc')
       (hcode : s'.code = s.code) (hmem : s'.mem = m') (hcost : s'.cost = s.cost + c)
       (hreg : ∀ r, s'.getReg r = s.getReg r)

private theorem mk_step_reg {s : MachineState} {rd : Reg} {v pc' : Word} {c : CostVec}
    (hstep : step s = some (((s.setReg rd v).setPC pc').addCost c)) (hrd : rd ≠ .x0) :
    StepReg s rd v pc' c :=
  ⟨_, hstep, rfl, by simp, by simp, by simp, fun r => by by_cases h : r = rd <;> simp [h, hrd]⟩

private theorem mk_step_pc {s : MachineState} {pc' : Word} {c : CostVec}
    (hstep : step s = some ((s.setPC pc').addCost c)) : StepPC s pc' c :=
  ⟨_, hstep, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem mk_step_mem {s : MachineState} {m' : Word → BitVec 8} {pc' : Word} {c : CostVec}
    (hstep : step s = some (((s.setMem m').setPC pc').addCost c)) : StepMem s m' pc' c :=
  ⟨_, hstep, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem mk_step_ret {s : MachineState} {pc' : Word}
    (hstep : step s = some (((s.setReg .x0 (s.pc + 4#64)).setPC pc').addCost { branch := 1 })) :
    StepPC s pc' { branch := 1 } :=
  ⟨_, hstep, rfl, by simp, by simp, by simp, fun r => by simp⟩

private theorem fetch_word (words : List (BitVec 32)) (k : Nat) (i : Instr)
    (hk : words[k]? = some (encode i)) (hb : 4 * k < 2 ^ 64) :
    loadWords CODE_BASE words (CODE_BASE + BitVec.ofNat 64 (4 * k)) = some (encode i) := by
  rw [loadWords_at CODE_BASE words k hb, hk]

private theorem add_zero_imm (x : Word) : x + BitVec.signExtend 64 0#12 = x := by
  have h : BitVec.signExtend 64 0#12 = 0#64 := rfl
  rw [h]; simp

private theorem inBase_add_toNat (off : Nat) (h : off < 0x4000) :
    (IN_BASE + BitVec.ofNat 64 off).toNat = IN_BASE.toNat + off := by
  have hb : IN_BASE.toNat = 0x40000000 := rfl
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem outBase_add_toNat (off : Nat) (h : off < 0xC000) :
    (OUT_BASE + BitVec.ofNat 64 off).toNat = OUT_BASE.toNat + off := by
  have hb : OUT_BASE.toNat = 0x40004000 := rfl
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem inBase_valid_dword (i : Nat) (hi : i < 1024) :
    isValidAlignedAddr (IN_BASE + BitVec.ofNat 64 (8 * i)) 8 = true := by
  unfold isValidAlignedAddr
  rw [inBase_add_toNat (8 * i) (by omega)]
  have h1 : RAM_BASE.toNat = 0x40000000 := rfl
  have h2 : RAM_END.toNat = 0x40010000 := rfl
  have h3 : IN_BASE.toNat = 0x40000000 := rfl
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  omega

private theorem outBase_valid_dword (off : Nat) (hoff : off < 0xB000) (halign : off % 8 = 0) :
    isValidAlignedAddr (OUT_BASE + BitVec.ofNat 64 off) 8 = true := by
  unfold isValidAlignedAddr
  rw [outBase_add_toNat off (by omega)]
  have h1 : RAM_BASE.toNat = 0x40000000 := rfl
  have h2 : RAM_END.toNat = 0x40010000 := rfl
  have h3 : OUT_BASE.toNat = 0x40004000 := rfl
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  omega

private theorem writeDword_byte_ne (m : Word → BitVec 8) (base addr v : Word)
    (h : ∀ r : Nat, r < 8 → addr ≠ base + BitVec.ofNat 64 r) :
    writeDword m base v addr = m addr := by
  have h0 : addr ≠ base := by simpa using h 0 (by decide)
  have h1 : addr ≠ base + 1#64 := h 1 (by decide)
  have h2 : addr ≠ base + 2#64 := h 2 (by decide)
  have h3 : addr ≠ base + 3#64 := h 3 (by decide)
  have h4 : addr ≠ base + 4#64 := h 4 (by decide)
  have h5 : addr ≠ base + 5#64 := h 5 (by decide)
  have h6 : addr ≠ base + 6#64 := h 6 (by decide)
  have h7 : addr ≠ base + 7#64 := h 7 (by decide)
  unfold writeDword writeByte
  simp [h0, h1, h2, h3, h4, h5, h6, h7]

private theorem readDword_inBase_after_write_outBase (m : Word → BitVec 8) (i outOff : Nat) (v : Word)
    (hi : i < 1024) (hout : outOff < 0xB000) :
    readDword (writeDword m (OUT_BASE + BitVec.ofNat 64 outOff) v) (IN_BASE + BitVec.ofNat 64 (8 * i)) =
      readDword m (IN_BASE + BitVec.ofNat 64 (8 * i)) := by
  have hbyte : ∀ k : Nat, k < 8 →
      writeDword m (OUT_BASE + BitVec.ofNat 64 outOff) v ((IN_BASE + BitVec.ofNat 64 (8 * i)) + BitVec.ofNat 64 k) =
        m ((IN_BASE + BitVec.ofNat 64 (8 * i)) + BitVec.ofNat 64 k) := by
    intro k hk
    apply writeDword_byte_ne
    intro r hr heq
    have htn := congrArg BitVec.toNat heq
    have h1 : ((IN_BASE + BitVec.ofNat 64 (8 * i)) + BitVec.ofNat 64 k).toNat = IN_BASE.toNat + (8 * i + k) := by
      rw [BitVec.add_assoc, show BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 k = BitVec.ofNat 64 (8 * i + k) by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]]
      exact inBase_add_toNat (8 * i + k) (by omega)
    have h2 : ((OUT_BASE + BitVec.ofNat 64 outOff) + BitVec.ofNat 64 r).toNat = OUT_BASE.toNat + (outOff + r) := by
      rw [BitVec.add_assoc, show BitVec.ofNat 64 outOff + BitVec.ofNat 64 r = BitVec.ofNat 64 (outOff + r) by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]]
      exact outBase_add_toNat (outOff + r) (by omega)
    have hI : IN_BASE.toNat = 0x40000000 := rfl
    have hO : OUT_BASE.toNat = 0x40004000 := rfl
    omega
  unfold readDword
  have h0 : writeDword m (OUT_BASE + BitVec.ofNat 64 outOff) v (IN_BASE + BitVec.ofNat 64 (8 * i)) =
      m (IN_BASE + BitVec.ofNat 64 (8 * i)) := by simpa using hbyte 0 (by decide)
  rw [h0, hbyte 1 (by decide), hbyte 2 (by decide), hbyte 3 (by decide),
      hbyte 4 (by decide), hbyte 5 (by decide), hbyte 6 (by decide), hbyte 7 (by decide)]

private theorem readDword_outBase_after_write_outBase_ne (m : Word → BitVec 8)
    (off1 off2 : Nat) (v : Word)
    (h1 : off1 < 0xB000) (h2 : off2 < 0xB000) (ha1 : off1 % 8 = 0) (ha2 : off2 % 8 = 0)
    (hne : off1 ≠ off2) :
    readDword (writeDword m (OUT_BASE + BitVec.ofNat 64 off2) v) (OUT_BASE + BitVec.ofNat 64 off1) =
      readDword m (OUT_BASE + BitVec.ofNat 64 off1) := by
  have hbyte : ∀ k : Nat, k < 8 →
      writeDword m (OUT_BASE + BitVec.ofNat 64 off2) v ((OUT_BASE + BitVec.ofNat 64 off1) + BitVec.ofNat 64 k) =
        m ((OUT_BASE + BitVec.ofNat 64 off1) + BitVec.ofNat 64 k) := by
    intro k hk
    apply writeDword_byte_ne
    intro r hr heq
    have htn := congrArg BitVec.toNat heq
    have ht1 : ((OUT_BASE + BitVec.ofNat 64 off1) + BitVec.ofNat 64 k).toNat = OUT_BASE.toNat + (off1 + k) := by
      rw [BitVec.add_assoc, show BitVec.ofNat 64 off1 + BitVec.ofNat 64 k = BitVec.ofNat 64 (off1 + k) by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]]
      exact outBase_add_toNat (off1 + k) (by omega)
    have ht2 : ((OUT_BASE + BitVec.ofNat 64 off2) + BitVec.ofNat 64 r).toNat = OUT_BASE.toNat + (off2 + r) := by
      rw [BitVec.add_assoc, show BitVec.ofNat 64 off2 + BitVec.ofNat 64 r = BitVec.ofNat 64 (off2 + r) by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]]
      exact outBase_add_toNat (off2 + r) (by omega)
    omega
  unfold readDword
  have h0 : writeDword m (OUT_BASE + BitVec.ofNat 64 off2) v (OUT_BASE + BitVec.ofNat 64 off1) =
      m (OUT_BASE + BitVec.ofNat 64 off1) := by simpa using hbyte 0 (by decide)
  rw [h0, hbyte 1 (by decide), hbyte 2 (by decide), hbyte 3 (by decide),
      hbyte 4 (by decide), hbyte 5 (by decide), hbyte 6 (by decide), hbyte 7 (by decide)]

private theorem addr_add_imm (base : Word) (off d : Nat) (imm : BitVec 12)
    (himm : BitVec.signExtend 64 imm = BitVec.ofNat 64 d) (h : off + d < 2 ^ 64) :
    (base + BitVec.ofNat 64 off) + BitVec.signExtend 64 imm = base + BitVec.ofNat 64 (off + d) := by
  rw [himm, BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem addr_add_ofNat (base : Word) (a b : Nat) (h : a + b < 2 ^ 64) :
    (base + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem ofNat_add_imm (k d : Nat) (imm : BitVec 12)
    (himm : BitVec.signExtend 64 imm = BitVec.ofNat 64 d) (h : k + d < 2 ^ 64) :
    BitVec.ofNat 64 k + BitVec.signExtend 64 imm = BitVec.ofNat 64 (k + d) := by
  rw [himm]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem shl3_ofNat (k : Nat) (hk : 8 * k < 2 ^ 64) :
    BitVec.ofNat 64 k <<< (3#6).toNat = BitVec.ofNat 64 (8 * k) := by
  apply BitVec.eq_of_toNat_eq
  have h3 : (3#6).toNat = 3 := rfl
  rw [h3, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq]
  simp only [Nat.pow_succ, Nat.pow_zero]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

private theorem ult_ofNat (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ult (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  unfold BitVec.ult
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

private theorem ult_inBase (a b : Nat) (ha : a < 0x4000) (hb : b < 0x4000) :
    BitVec.ult (IN_BASE + BitVec.ofNat 64 a) (IN_BASE + BitVec.ofNat 64 b) = decide (a < b) := by
  unfold BitVec.ult
  rw [inBase_add_toNat a ha, inBase_add_toNat b hb]
  by_cases h : a < b <;> simp [h] <;> omega

private theorem ofNat_sub_1 (k : Nat) (hk1 : 1 ≤ k) (hk2 : k < 2 ^ 64) :
    BitVec.ofNat 64 k + BitVec.signExtend 64 (BitVec.ofNat 12 (4096 - 1)) = BitVec.ofNat 64 (k - 1) := by
  apply BitVec.eq_of_toNat_eq
  have hse : (BitVec.signExtend 64 (BitVec.ofNat 12 (4096 - 1))).toNat = 2 ^ 64 - 1 := by decide
  have hkMod : k % 2 ^ 64 = k := Nat.mod_eq_of_lt hk2
  have hsum : k + (2 ^ 64 - 1) = (k - 1) + 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hse, hkMod,
      hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-! ============================================================================
    1. Stable Order-Preserving Byte Filter (`bytes_filter`, 16 RV64IM words)
    ============================================================================ -/

/-- Exact 16-word RV64IM machine code for `bytes_filter`. -/
def bytesFilterWords : List (BitVec 32) :=
  [0x00050293#32, 0x00359313#32, 0x00650333#32, 0x00080393#32,
   0x00000e13#32, 0x0262f063#32, 0x0002be83#32, 0x00cee863#32,
   0x01d3b023#32, 0x00838393#32, 0x001e0e13#32, 0x00828293#32,
   0xfe62e4e3#32, 0x000e0513#32, 0x00000593#32, 0x00008067#32]

/-- Reference filter predicate matching the RV64IM threshold comparison `w ≥ thresh`. -/
def byteFilterPred (thresh : Word) (w : Word) : Bool :=
  decide (w.toNat ≥ thresh.toNat)

/-- Stable order-preserving filtered sequence via `WrelaCore.Core.BoundedValues.BoundedSeq`. -/
def filterBytesRef (xs : List Word) (thresh : Word) : List Word :=
  BoundedSeq.filterStableList (byteFilterPred thresh) xs

private theorem filterBytesRef_append_singleton (xs : List Word) (w thresh : Word) :
    filterBytesRef (xs ++ [w]) thresh =
      if w.toNat ≥ thresh.toNat then filterBytesRef xs thresh ++ [w]
      else filterBytesRef xs thresh := by
  unfold filterBytesRef BoundedSeq.filterStableList byteFilterPred
  rw [List.filter_append]
  by_cases h : w.toNat ≥ thresh.toNat <;> simp [h]

private theorem filterBytesRef_take_succ (xs : List Word) (k : Nat) (hk : k < xs.length) (thresh : Word) :
    filterBytesRef (xs.take (k + 1)) thresh =
      if (xs[k]'hk).toNat ≥ thresh.toNat then filterBytesRef (xs.take k) thresh ++ [xs[k]'hk]
      else filterBytesRef (xs.take k) thresh := by
  rw [List.take_succ_eq_append_getElem hk]
  exact filterBytesRef_append_singleton (xs.take k) (xs[k]'hk) thresh

private theorem filterBytesRef_length_le (xs : List Word) (thresh : Word) :
    (filterBytesRef xs thresh).length ≤ xs.length :=
  List.length_filter_le _ xs

/-- Full `WrelaCore.Isa.Rv64` `OUT_BASE` correctness theorem for `bytes_filter`:
    for every bounded byte sequence `xs` (`≤ 1024` bytes) and `thresh`, `bytesFilterWords`
    halts with `x11 = 0`, `x10 = (filterBytesRef xs thresh).length`, and writes the exact
    order-preserving filtered sequence to `OUT_BASE[0 .. 8 * kept.length)`. -/
theorem bytes_filter_rv64_correct (xs : List Word) (thresh : Word)
    (hLen : xs.length ≤ 1024)
    (entropyTape : Nat → Word) (seedOpstTape : Nat → SeedOpst) :
    let s0 := initPureStateAtFrame standardFrame bytesFilterWords
      { arrays := [xs], scalars := [thresh] } entropyTape seedOpstTape
    let kept := filterBytesRef xs thresh
    ∃ st s', stepN st s0 = some s' ∧
      s'.pc = HALT_ADDR ∧
      s'.getReg .x11 = 0#64 ∧
      s'.getReg .x10 = BitVec.ofNat 64 kept.length ∧
      ∀ j (hj : j < kept.length),
        readDword s'.mem (OUT_BASE + BitVec.ofNat 64 (8 * j)) = kept[j]'hj := by
  intro s0 kept
  have hcode0 : s0.code = loadWords CODE_BASE bytesFilterWords := rfl
  have hpc0 : s0.pc = CODE_BASE := rfl
  have hmem0Eq : s0.mem = initMemWords IN_BASE xs := by
    simp [s0, initPureStateAtFrame, standardFrame]
  have hmemIn0 : ∀ i (hi : i < xs.length),
      readDword s0.mem (IN_BASE + BitVec.ofNat 64 (8 * i)) = xs[i]'hi := by
    intro i hi
    rw [hmem0Eq, readDword_initMemWords IN_BASE xs i hi (by omega)]
  -- Prologue: idx 0..4
  obtain ⟨s1, hs1, hp1, hc1, hm1, _, hr1⟩ := mk_step_reg (by
    have hf : s0.code s0.pc = some (encode (.ADDI .x5 .x10 0#12)) := by
      rw [hcode0, hpc0]; exact fetch_word bytesFilterWords 0 (.ADDI .x5 .x10 0#12) rfl (by decide)
    have hst := step_ADDI s0 .x5 .x10 0#12 hf
    rw [hpc0, add_zero_imm] at hst
    simpa [show CODE_BASE + 4#64 = CODE_BASE + 4#64 by rfl] using hst) (by decide)
  rw [hcode0] at hc1
  obtain ⟨s2, hs2, hp2, hc2, hm2, _, hr2⟩ := mk_step_reg (by
    have hf : s1.code s1.pc = some (encode (.SLLI .x6 .x11 3#6)) := by
      rw [hc1, hp1]; exact fetch_word bytesFilterWords 1 (.SLLI .x6 .x11 3#6) rfl (by decide)
    have hx11 : s1.getReg .x11 = BitVec.ofNat 64 xs.length := by rw [hr1]; rfl
    have hst := step_SLLI s1 .x6 .x11 3#6 hf
    rw [hp1, hx11, shl3_ofNat xs.length (by omega)] at hst
    simpa [show (CODE_BASE + 4#64) + 4#64 = CODE_BASE + 8#64 by decide] using hst) (by decide)
  rw [hc1] at hc2
  obtain ⟨s3, hs3, hp3, hc3, hm3, _, hr3⟩ := mk_step_reg (by
    have hf : s2.code s2.pc = some (encode (.ADD .x6 .x10 .x6)) := by
      rw [hc2, hp2]; exact fetch_word bytesFilterWords 2 (.ADD .x6 .x10 .x6) rfl (by decide)
    have hx10 : s2.getReg .x10 = IN_BASE := by rw [hr2, hr1]; rfl
    have hx6 : s2.getReg .x6 = BitVec.ofNat 64 (8 * xs.length) := by rw [hr2]; rfl
    have hst := step_ADD s2 .x6 .x10 .x6 hf
    rw [hp2, hx10, hx6] at hst
    simpa [show (CODE_BASE + 8#64) + 4#64 = CODE_BASE + 12#64 by decide] using hst) (by decide)
  rw [hc2] at hc3
  obtain ⟨s4, hs4, hp4, hc4, hm4, _, hr4⟩ := mk_step_reg (by
    have hf : s3.code s3.pc = some (encode (.ADDI .x7 .x16 0#12)) := by
      rw [hc3, hp3]; exact fetch_word bytesFilterWords 3 (.ADDI .x7 .x16 0#12) rfl (by decide)
    have hx16 : s3.getReg .x16 = OUT_BASE := by rw [hr3, hr2, hr1]; rfl
    have hst := step_ADDI s3 .x7 .x16 0#12 hf
    rw [hp3, hx16, add_zero_imm] at hst
    simpa [show (CODE_BASE + 12#64) + 4#64 = CODE_BASE + 16#64 by decide] using hst) (by decide)
  rw [hc3] at hc4
  obtain ⟨s5, hs5, hp5, hc5, hm5, _, hr5⟩ := mk_step_reg (by
    have hf : s4.code s4.pc = some (encode (.ADDI .x28 .x0 0#12)) := by
      rw [hc4, hp4]; exact fetch_word bytesFilterWords 4 (.ADDI .x28 .x0 0#12) rfl (by decide)
    have hst := step_ADDI s4 .x28 .x0 0#12 hf
    rw [hp4] at hst
    simpa [show (CODE_BASE + 16#64) + 4#64 = CODE_BASE + 20#64 by decide,
           show s4.getReg .x0 + BitVec.signExtend 64 0#12 = 0#64 by simp] using hst) (by decide)
  rw [hc4] at hc5
  have hst5 : stepN 5 s0 = some s5 := by
    rw [stepN_cons 4 s0 s1 hs1, stepN_cons 3 s1 s2 hs2, stepN_cons 2 s2 s3 hs3,
        stepN_cons 1 s3 s4 hs4, stepN_cons 0 s4 s5 hs5]; rfl
  have hm5Eq : s5.mem = s0.mem := by rw [hm5, hm4, hm3, hm2, hm1]
  have hx1_5 : s5.getReg .x1 = HALT_ADDR := by simp [hr5, hr4, hr3, hr2, hr1]; rfl
  have hx5_5 : s5.getReg .x5 = IN_BASE + BitVec.ofNat 64 0 := by
    have : s1.getReg .x5 = IN_BASE := by rw [hr1]; rfl
    simp [hr5, hr4, hr3, hr2, this]
  have hx6_5 : s5.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) := by simp [hr5, hr4, hr3]
  have hx7_5 : s5.getReg .x7 = OUT_BASE + BitVec.ofNat 64 0 := by simp [hr5, hr4]
  have hx12_5 : s5.getReg .x12 = thresh := by simp [hr5, hr4, hr3, hr2, hr1]; rfl
  have hx28_5 : s5.getReg .x28 = 0#64 := by rw [hr5]; rfl
  -- Branch at idx 5 -> either idx 13 (empty) or loop idx 6..12
  have hreach13 : ∃ stL sL, stepN stL s5 = some sL ∧
      sL.code = loadWords CODE_BASE bytesFilterWords ∧ sL.pc = CODE_BASE + 52#64 ∧
      sL.getReg .x1 = HALT_ADDR ∧
      sL.getReg .x28 = BitVec.ofNat 64 kept.length ∧
      ∀ j (hj : j < kept.length),
        readDword sL.mem (OUT_BASE + BitVec.ofNat 64 (8 * j)) = kept[j]'hj := by
    by_cases hEmpty : xs.length = 0
    · have hxsNil : xs = [] := List.eq_nil_of_length_eq_zero hEmpty
      have hult5 : BitVec.ult (s5.getReg .x5) (s5.getReg .x6) = false := by
        rw [hx5_5, hx6_5, hEmpty]; rfl
      obtain ⟨s6, hs6, hp6, hc6, hm6, _, hr6⟩ := mk_step_pc (by
        have hf : s5.code s5.pc = some (encode (.BGEU .x5 .x6 32#13)) := by
          rw [hc5, hp5]; exact fetch_word bytesFilterWords 5 (.BGEU .x5 .x6 32#13) rfl (by decide)
        have hst := step_BGEU s5 .x5 .x6 32#13 hf rfl (fun _ => by rw [hp5]; decide)
        rw [hult5, hp5] at hst
        simpa [show (CODE_BASE + 20#64) + BitVec.signExtend 64 32#13 = CODE_BASE + 52#64 by decide] using hst)
      rw [hc5] at hc6
      refine ⟨1, s6, by rw [stepN_cons 0 s5 s6 hs6]; rfl, hc6, hp6,
        by rw [hr6]; exact hx1_5,
        by rw [hr6, hx28_5]; simp [kept, hxsNil, filterBytesRef, BoundedSeq.filterStableList],
        fun j hj => by simp [kept, hxsNil, filterBytesRef, BoundedSeq.filterStableList] at hj⟩
    · have hult5 : BitVec.ult (s5.getReg .x5) (s5.getReg .x6) = true := by
        rw [hx5_5, hx6_5, ult_inBase 0 (8 * xs.length) (by decide) (by omega)]
        exact decide_eq_true (by omega)
      obtain ⟨s6, hs6, hp6, hc6, hm6, _, hr6⟩ := mk_step_pc (by
        have hf : s5.code s5.pc = some (encode (.BGEU .x5 .x6 32#13)) := by
          rw [hc5, hp5]; exact fetch_word bytesFilterWords 5 (.BGEU .x5 .x6 32#13) rfl (by decide)
        have hst := step_BGEU s5 .x5 .x6 32#13 hf rfl (fun _ => by rw [hp5]; decide)
        rw [hult5, hp5] at hst
        simpa [show (CODE_BASE + 20#64) + 4#64 = CODE_BASE + 24#64 by decide] using hst)
      rw [hc5] at hc6
      have hloop : ∀ (rem : Nat) (s : MachineState) (k : Nat),
          k + rem = xs.length → 1 ≤ rem →
          s.code = loadWords CODE_BASE bytesFilterWords → s.pc = CODE_BASE + 24#64 →
          s.getReg .x1 = HALT_ADDR →
          s.getReg .x5 = IN_BASE + BitVec.ofNat 64 (8 * k) →
          s.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) →
          s.getReg .x7 = OUT_BASE + BitVec.ofNat 64 (8 * (filterBytesRef (xs.take k) thresh).length) →
          s.getReg .x12 = thresh →
          s.getReg .x28 = BitVec.ofNat 64 (filterBytesRef (xs.take k) thresh).length →
          (∀ i (hi : i < xs.length), readDword s.mem (IN_BASE + BitVec.ofNat 64 (8 * i)) = xs[i]'hi) →
          (∀ j (hj : j < (filterBytesRef (xs.take k) thresh).length),
            readDword s.mem (OUT_BASE + BitVec.ofNat 64 (8 * j)) = (filterBytesRef (xs.take k) thresh)[j]'hj) →
          ∃ st s', stepN st s = some s' ∧
            s'.code = loadWords CODE_BASE bytesFilterWords ∧ s'.pc = CODE_BASE + 52#64 ∧
            s'.getReg .x1 = HALT_ADDR ∧
            s'.getReg .x28 = BitVec.ofNat 64 kept.length ∧
            ∀ j (hj : j < kept.length),
              readDword s'.mem (OUT_BASE + BitVec.ofNat 64 (8 * j)) = kept[j]'hj := by
        intro rem
        induction rem with
        | zero => intro _ _ _ h; omega
        | succ rem' ih =>
          intro s k hsum _ hcode hpc hx1 hx5 hx6 hx7 hx12 hx28 hmemIn hmemOut
          have hkLt : k < xs.length := by omega
          let pfx := filterBytesRef (xs.take k) thresh
          have hpfxLe : pfx.length ≤ k := by
            have h1 := filterBytesRef_length_le (xs.take k) thresh
            have h2 : (xs.take k).length ≤ k := by rw [List.length_take]; exact Nat.min_le_left k xs.length
            show (filterBytesRef (xs.take k) thresh).length ≤ k
            omega
          -- Inst 6: LD x29, 0(x5)
          obtain ⟨t1, ht1, hp1, hc1, hm1, _, hr1⟩ := mk_step_reg (by
            have hf : s.code s.pc = some (encode (.LD .x29 .x5 0#12)) := by
              rw [hcode, hpc]; exact fetch_word bytesFilterWords 6 (.LD .x29 .x5 0#12) rfl (by decide)
            have hv : isValidAlignedAddr (s.getReg .x5 + BitVec.signExtend 64 0#12) 8 = true := by
              rw [hx5, add_zero_imm]; exact inBase_valid_dword k (by omega)
            have hst := step_LD s .x29 .x5 0#12 hf hv
            rw [hpc, hx5, add_zero_imm, hmemIn k hkLt] at hst
            simpa [show (CODE_BASE + 24#64) + 4#64 = CODE_BASE + 28#64 by decide] using hst) (by decide)
          rw [hcode] at hc1
          -- Inst 7..10 -> idx 11 (PC+44)
          have hbranch : ∃ stB sB, stepN stB t1 = some sB ∧
              sB.code = loadWords CODE_BASE bytesFilterWords ∧ sB.pc = CODE_BASE + 44#64 ∧
              sB.getReg .x1 = HALT_ADDR ∧
              sB.getReg .x5 = IN_BASE + BitVec.ofNat 64 (8 * k) ∧
              sB.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) ∧
              sB.getReg .x7 = OUT_BASE + BitVec.ofNat 64 (8 * (filterBytesRef (xs.take (k + 1)) thresh).length) ∧
              sB.getReg .x12 = thresh ∧
              sB.getReg .x28 = BitVec.ofNat 64 (filterBytesRef (xs.take (k + 1)) thresh).length ∧
              (∀ i (hi : i < xs.length), readDword sB.mem (IN_BASE + BitVec.ofNat 64 (8 * i)) = xs[i]'hi) ∧
              (∀ j (hj : j < (filterBytesRef (xs.take (k + 1)) thresh).length),
                readDword sB.mem (OUT_BASE + BitVec.ofNat 64 (8 * j)) = (filterBytesRef (xs.take (k + 1)) thresh)[j]'hj) := by
            have hult7 : BitVec.ult (t1.getReg .x29) (t1.getReg .x12) = decide ((xs[k]'hkLt).toNat < thresh.toNat) := by
              rw [hr1 .x29, hr1 .x12]; simp only [↓reduceIte, reduceCtorEq, hx12]; rfl
            by_cases hkeep : (xs[k]'hkLt).toNat ≥ thresh.toNat
            · have hnotlt : ¬ ((xs[k]'hkLt).toNat < thresh.toNat) := by omega
              have htakeEq : filterBytesRef (xs.take (k + 1)) thresh = pfx ++ [xs[k]'hkLt] := by
                rw [filterBytesRef_take_succ xs k hkLt thresh]; simp [hkeep, pfx]
              obtain ⟨b1, hb1, hpb1, hcb1, hmb1, _, hrb1⟩ := mk_step_pc (by
                have hf : t1.code t1.pc = some (encode (.BLTU .x29 .x12 16#13)) := by
                  rw [hc1, hp1]; exact fetch_word bytesFilterWords 7 (.BLTU .x29 .x12 16#13) rfl (by decide)
                have hst := step_BLTU t1 .x29 .x12 16#13 hf rfl (fun _ => by rw [hp1]; decide)
                rw [hult7, hp1] at hst; simp [hnotlt] at hst
                simpa [show (CODE_BASE + 28#64) + 4#64 = CODE_BASE + 32#64 by decide] using hst)
              rw [hc1] at hcb1
              obtain ⟨b2, hb2, hpb2, hcb2, hmb2, _, hrb2⟩ := mk_step_mem (by
                have hf : b1.code b1.pc = some (encode (.SD .x7 .x29 0#12)) := by
                  rw [hcb1, hpb1]; exact fetch_word bytesFilterWords 8 (.SD .x7 .x29 0#12) rfl (by decide)
                have hx7b : b1.getReg .x7 = OUT_BASE + BitVec.ofNat 64 (8 * pfx.length) := by rw [hrb1, hr1]; simp [hx7, pfx]
                have hx29b : b1.getReg .x29 = xs[k]'hkLt := by rw [hrb1, hr1]; rfl
                have hv : isValidAlignedAddr (b1.getReg .x7 + BitVec.signExtend 64 0#12) 8 = true := by
                  rw [hx7b, add_zero_imm]; exact outBase_valid_dword (8 * pfx.length) (by omega) (by omega)
                have hst := step_SD b1 .x7 .x29 0#12 hf hv
                rw [hpb1, hx7b, hx29b, add_zero_imm] at hst
                simpa [show (CODE_BASE + 32#64) + 4#64 = CODE_BASE + 36#64 by decide] using hst)
              rw [hcb1] at hcb2
              obtain ⟨b3, hb3, hpb3, hcb3, hmb3, _, hrb3⟩ := mk_step_reg (by
                have hf : b2.code b2.pc = some (encode (.ADDI .x7 .x7 8#12)) := by
                  rw [hcb2, hpb2]; exact fetch_word bytesFilterWords 9 (.ADDI .x7 .x7 8#12) rfl (by decide)
                have hx7b : b2.getReg .x7 = OUT_BASE + BitVec.ofNat 64 (8 * pfx.length) := by rw [hrb2, hrb1, hr1]; simp [hx7, pfx]
                have hst := step_ADDI b2 .x7 .x7 8#12 hf
                rw [hpb2, hx7b, addr_add_imm OUT_BASE (8 * pfx.length) 8 8#12 rfl (by omega),
                    show 8 * pfx.length + 8 = 8 * (pfx.length + 1) by omega] at hst
                simpa [show (CODE_BASE + 36#64) + 4#64 = CODE_BASE + 40#64 by decide] using hst) (by decide)
              rw [hcb2] at hcb3
              obtain ⟨b4, hb4, hpb4, hcb4, hmb4, _, hrb4⟩ := mk_step_reg (by
                have hf : b3.code b3.pc = some (encode (.ADDI .x28 .x28 1#12)) := by
                  rw [hcb3, hpb3]; exact fetch_word bytesFilterWords 10 (.ADDI .x28 .x28 1#12) rfl (by decide)
                have hx28b : b3.getReg .x28 = BitVec.ofNat 64 pfx.length := by rw [hrb3, hrb2, hrb1, hr1]; simp [hx28, pfx]
                have hst := step_ADDI b3 .x28 .x28 1#12 hf
                rw [hpb3, hx28b, ofNat_add_imm pfx.length 1 1#12 rfl (by omega)] at hst
                simpa [show (CODE_BASE + 40#64) + 4#64 = CODE_BASE + 44#64 by decide] using hst) (by decide)
              rw [hcb3] at hcb4
              have hlenSucc : (filterBytesRef (xs.take (k + 1)) thresh).length = pfx.length + 1 := by
                rw [htakeEq, List.length_append]; simp
              refine ⟨4, b4, by rw [stepN_cons 3 t1 b1 hb1, stepN_cons 2 b1 b2 hb2, stepN_cons 1 b2 b3 hb3, stepN_cons 0 b3 b4 hb4]; rfl,
                hcb4, hpb4,
                by simp [hrb4, hrb3, hrb2, hrb1, hr1, hx1],
                by simp [hrb4, hrb3, hrb2, hrb1, hr1, hx5],
                by simp [hrb4, hrb3, hrb2, hrb1, hr1, hx6],
                by rw [hlenSucc]; simp [hrb4, hrb3],
                by simp [hrb4, hrb3, hrb2, hrb1, hr1, hx12],
                by rw [hlenSucc]; simp [hrb4],
                by intro i hi; rw [hmb4, hmb3, hmb2, readDword_inBase_after_write_outBase _ i (8 * pfx.length) _ (by omega) (by omega), hmb1, hm1]; exact hmemIn i hi,
                by intro j hj
                   rw [hmb4, hmb3, hmb2]
                   by_cases hje : j = pfx.length
                   · subst hje
                     rw [readDword_writeDword_same]
                     simp only [htakeEq, List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
                   · have hjLt : j < pfx.length := by omega
                     rw [readDword_outBase_after_write_outBase_ne _ (8 * j) (8 * pfx.length) _ (by omega) (by omega) (by omega) (by omega) (by omega),
                         hmb1, hm1, hmemOut j hjLt]
                     simp only [htakeEq, List.getElem_append_left hjLt, pfx]⟩
            · have hlt : (xs[k]'hkLt).toNat < thresh.toNat := by omega
              have htakeEq : filterBytesRef (xs.take (k + 1)) thresh = pfx := by
                rw [filterBytesRef_take_succ xs k hkLt thresh]; simp [hkeep, pfx]
              obtain ⟨b1, hb1, hpb1, hcb1, hmb1, _, hrb1⟩ := mk_step_pc (by
                have hf : t1.code t1.pc = some (encode (.BLTU .x29 .x12 16#13)) := by
                  rw [hc1, hp1]; exact fetch_word bytesFilterWords 7 (.BLTU .x29 .x12 16#13) rfl (by decide)
                have hst := step_BLTU t1 .x29 .x12 16#13 hf rfl (fun _ => by rw [hp1]; decide)
                rw [hult7, hp1] at hst; simp [hlt] at hst
                simpa [show (CODE_BASE + 28#64) + BitVec.signExtend 64 16#13 = CODE_BASE + 44#64 by decide] using hst)
              rw [hc1] at hcb1
              refine ⟨1, b1, by rw [stepN_cons 0 t1 b1 hb1]; rfl, hcb1, hpb1,
                by simp [hrb1, hr1, hx1], by simp [hrb1, hr1, hx5], by simp [hrb1, hr1, hx6],
                by rw [htakeEq]; simp [hrb1, hr1, hx7, pfx],
                by simp [hrb1, hr1, hx12],
                by rw [htakeEq]; simp [hrb1, hr1, hx28, pfx],
                by intro i hi; rw [hmb1, hm1]; exact hmemIn i hi,
                by intro j hj
                   rw [hmb1, hm1]
                   have hj' : j < pfx.length := by rw [← htakeEq]; exact hj
                   simpa only [htakeEq] using hmemOut j hj'⟩
          obtain ⟨stB, sB, hsB, hcB, hpB, hx1B, hx5B, hx6B, hx7B, hx12B, hx28B, hmemInB, hmemOutB⟩ := hbranch
          -- Inst 11: ADDI x5, x5, 8
          obtain ⟨t2, ht2, hp2, hc2, hm2, _, hr2⟩ := mk_step_reg (by
            have hf : sB.code sB.pc = some (encode (.ADDI .x5 .x5 8#12)) := by
              rw [hcB, hpB]; exact fetch_word bytesFilterWords 11 (.ADDI .x5 .x5 8#12) rfl (by decide)
            have hst := step_ADDI sB .x5 .x5 8#12 hf
            rw [hpB, hx5B, addr_add_imm IN_BASE (8 * k) 8 8#12 rfl (by omega),
                show 8 * k + 8 = 8 * (k + 1) by omega] at hst
            simpa [show (CODE_BASE + 44#64) + 4#64 = CODE_BASE + 48#64 by decide] using hst) (by decide)
          rw [hcB] at hc2
          have hult12 : BitVec.ult (t2.getReg .x5) (t2.getReg .x6) = decide (k + 1 < xs.length) := by
            rw [hr2 .x5, hr2 .x6]; simp only [↓reduceIte, reduceCtorEq, hx6B]
            rw [ult_inBase (8 * (k + 1)) (8 * xs.length) (by omega) (by omega)]
            by_cases h : k + 1 < xs.length <;> simp [h] <;> omega
          cases rem' with
          | zero =>
            have hEqLen : k + 1 = xs.length := by omega
            have hnotlt : ¬ (k + 1 < xs.length) := by omega
            obtain ⟨t3, ht3, hp3, hc3, hm3, _, hr3⟩ := mk_step_pc (by
              have hf : t2.code t2.pc = some (encode (.BLTU .x5 .x6 (BitVec.ofNat 13 (8192 - 24)))) := by
                rw [hc2, hp2]; exact fetch_word bytesFilterWords 12 (.BLTU .x5 .x6 (BitVec.ofNat 13 (8192 - 24))) rfl (by decide)
              have hst := step_BLTU t2 .x5 .x6 (BitVec.ofNat 13 (8192 - 24)) hf rfl (fun _ => by rw [hp2]; decide)
              rw [hult12, hp2] at hst; simp [hnotlt] at hst
              simpa [show (CODE_BASE + 48#64) + 4#64 = CODE_BASE + 52#64 by decide] using hst)
            rw [hc2] at hc3
            have htakeAll : xs.take (k + 1) = xs := by rw [hEqLen, List.take_length]
            refine ⟨1 + stB + 2, t3,
              stepN_trans (stepN_trans (by rw [stepN_cons 0 s t1 ht1]; rfl) hsB)
                (by rw [stepN_cons 1 sB t2 ht2, stepN_cons 0 t2 t3 ht3]; rfl),
              hc3, hp3, by simp [hr3, hr2, hx1B],
              by simp [hr3, hr2, hx28B, htakeAll, kept],
              by intro j hj; rw [hm3, hm2]; simpa [htakeAll, kept] using hmemOutB j (by simpa [htakeAll, kept] using hj)⟩
          | succ rem'' =>
            have hltLen : k + 1 < xs.length := by omega
            obtain ⟨t3, ht3, hp3, hc3, hm3, _, hr3⟩ := mk_step_pc (by
              have hf : t2.code t2.pc = some (encode (.BLTU .x5 .x6 (BitVec.ofNat 13 (8192 - 24)))) := by
                rw [hc2, hp2]; exact fetch_word bytesFilterWords 12 (.BLTU .x5 .x6 (BitVec.ofNat 13 (8192 - 24))) rfl (by decide)
              have hst := step_BLTU t2 .x5 .x6 (BitVec.ofNat 13 (8192 - 24)) hf rfl (fun _ => by rw [hp2]; decide)
              rw [hult12, hp2] at hst; simp [hltLen] at hst
              simpa [show (CODE_BASE + 48#64) + BitVec.signExtend 64 (BitVec.ofNat 13 (8192 - 24)) = CODE_BASE + 24#64 by decide] using hst)
            rw [hc2] at hc3
            obtain ⟨stR, sR, hsR, hcR, hpR, hx1R, hx28R, hmemR⟩ :=
              ih t3 (k + 1) (by omega) (by omega) hc3 hp3
                (by simp [hr3, hr2, hx1B]) (by simp [hr3, hr2]) (by simp [hr3, hr2, hx6B])
                (by simp [hr3, hr2, hx7B]) (by simp [hr3, hr2, hx12B]) (by simp [hr3, hr2, hx28B])
                (by intro i hi; rw [hm3, hm2]; exact hmemInB i hi)
                (by intro j hj; rw [hm3, hm2]; exact hmemOutB j hj)
            exact ⟨1 + stB + 2 + stR, sR,
              stepN_trans (stepN_trans (stepN_trans (by rw [stepN_cons 0 s t1 ht1]; rfl) hsB)
                (by rw [stepN_cons 1 sB t2 ht2, stepN_cons 0 t2 t3 ht3]; rfl)) hsR,
              hcR, hpR, hx1R, hx28R, hmemR⟩
      obtain ⟨stR, sR, hsR, hcR, hpR, hx1R, hx28R, hmemR⟩ :=
        hloop xs.length s6 0 (by omega) (by omega) hc6 hp6
          (by rw [hr6]; exact hx1_5) (by rw [hr6]; exact hx5_5) (by rw [hr6]; exact hx6_5)
          (by rw [hr6, hx7_5]; rfl) (by rw [hr6]; exact hx12_5) (by rw [hr6, hx28_5]; rfl)
          (by rw [hm6, hm5Eq]; exact hmemIn0) (fun j hj => by simp [filterBytesRef, BoundedSeq.filterStableList] at hj)
      exact ⟨1 + stR, sR, stepN_trans (by rw [stepN_cons 0 s5 s6 hs6]; rfl) hsR, hcR, hpR, hx1R, hx28R, hmemR⟩
  obtain ⟨stL, sL, hsL, hcL, hpL, hx1L, hx28L, hmemL⟩ := hreach13
  -- Epilogue idx 13..15: ADDI x10 x28 0; ADDI x11 x0 0; ret
  obtain ⟨e1, he1, hpe1, hce1, hme1, _, hre1⟩ := mk_step_reg (by
    have hf : sL.code sL.pc = some (encode (.ADDI .x10 .x28 0#12)) := by
      rw [hcL, hpL]; exact fetch_word bytesFilterWords 13 (.ADDI .x10 .x28 0#12) rfl (by decide)
    have hst := step_ADDI sL .x10 .x28 0#12 hf
    rw [hpL, hx28L, add_zero_imm] at hst
    simpa [show (CODE_BASE + 52#64) + 4#64 = CODE_BASE + 56#64 by decide] using hst) (by decide)
  rw [hcL] at hce1
  obtain ⟨e2, he2, hpe2, hce2, hme2, _, hre2⟩ := mk_step_reg (by
    have hf : e1.code e1.pc = some (encode (.ADDI .x11 .x0 0#12)) := by
      rw [hce1, hpe1]; exact fetch_word bytesFilterWords 14 (.ADDI .x11 .x0 0#12) rfl (by decide)
    have hst := step_ADDI e1 .x11 .x0 0#12 hf
    rw [hpe1] at hst
    simpa [show (CODE_BASE + 56#64) + 4#64 = CODE_BASE + 60#64 by decide,
           show e1.getReg .x0 + BitVec.signExtend 64 0#12 = 0#64 by simp] using hst) (by decide)
  rw [hce1] at hce2
  obtain ⟨e3, he3, hpe3, _, hme3, _, hre3⟩ := mk_step_ret (by
    have hf : e2.code e2.pc = some (encode (.JALR .x0 .x1 0#12)) := by
      rw [hce2, hpe2]; exact fetch_word bytesFilterWords 15 (.JALR .x0 .x1 0#12) rfl (by decide)
    have hx1e : e2.getReg .x1 = HALT_ADDR := by simp [hre2, hre1, hx1L]
    have hst := step_JALR e2 .x0 .x1 0#12 hf (by rw [hx1e]; decide)
    rw [hx1e] at hst
    simpa [show (HALT_ADDR + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64 = HALT_ADDR by decide] using hst)
  refine ⟨5 + stL + 3, e3,
    stepN_trans (stepN_trans hst5 hsL) (by rw [stepN_cons 2 sL e1 he1, stepN_cons 1 e1 e2 he2, stepN_cons 0 e2 e3 he3]; rfl),
    hpe3, by rw [hre3, hre2]; rfl, by rw [hre3, hre2]; simp [hre1],
    by intro j hj; rw [hme3, hme2, hme1]; exact hmemL j hj⟩

/-- Stable relative-order preservation: the RV64IM `OUT_BASE` sequence is a `Sublist` of `xs`. -/
theorem bytes_filter_stable_sublist (xs : List Word) (thresh : Word) :
    (filterBytesRef xs thresh).Sublist xs :=
  BoundedSeq.filterStableList_sublist (byteFilterPred thresh) xs

/-- Every kept byte satisfies the filter predicate `w ≥ thresh`. -/
theorem bytes_filter_all_satisfy (xs : List Word) (thresh : Word) :
    ∀ w ∈ filterBytesRef xs thresh, w.toNat ≥ thresh.toNat := by
  intro w hw
  have hmem := List.mem_filter.mp hw
  exact of_decide_eq_true hmem.2

/-- Exact multiplicity preservation for every byte satisfying the filter predicate. -/
theorem bytes_filter_count_preserved (xs : List Word) (thresh w : Word)
    (hp : w.toNat ≥ thresh.toNat) :
    (filterBytesRef xs thresh).count w = xs.count w :=
  BoundedSeq.filterStableList_count_of_true (byteFilterPred thresh) xs w (decide_eq_true hp)

/-- Boundary theorem: empty input yields empty output. -/
theorem bytes_filter_empty (thresh : Word) :
    filterBytesRef [] thresh = [] := rfl

/-- Boundary theorem: all-dropped input yields empty output. -/
theorem bytes_filter_all_dropped :
    filterBytesRef [0#64, 10#64, 200#64] 255#64 = [] := rfl

/-- Boundary theorem: all-kept input preserves exact order and length. -/
theorem bytes_filter_all_kept :
    filterBytesRef [200#64, 0#64, 42#64, 255#64] 0#64 = [200#64, 0#64, 42#64, 255#64] := rfl

/-! ============================================================================
    2. Bounded Preorder Rose-Tree Structural Fold (`bounded_tree_fold`, 29 words)
    ============================================================================ -/

/-- Exact 29-word RV64IM machine code for `bounded_tree_fold`. -/
def boundedTreeFoldWords : List (BitVec 32) :=
  [0x00050293#32, 0x00359313#32, 0x00650333#32, 0x00030393#32,
   0x00100e13#32, 0x00000e93#32, 0x04058463#32, 0x020e0e63#32,
   0x0002bf03#32, 0x0003bf83#32, 0xfffe0e13#32, 0x01ee0e33#32,
   0x01fe8eb3#32, 0x00828293#32, 0x00838393#32, 0xfe62e0e3#32,
   0x020e1063#32, 0x00083023#32, 0x01d83423#32, 0x000e8513#32,
   0x00000593#32, 0x00008067#32, 0x00100513#32, 0x0080006f#32,
   0x00200513#32, 0x00100593#32, 0x00b83023#32, 0x00a83423#32,
   0x00008067#32]

/-- Extract the arity list of a `TreeTok` preorder stream. -/
def toksToArities : List (TreeTok Nat) → List Nat
  | [] => []
  | .leafTok _ :: rest => 0 :: toksToArities rest
  | .nodeTok _ a :: rest => a :: toksToArities rest

/-- Extract the value list of a `TreeTok` preorder stream. -/
def toksToVals : List (TreeTok Nat) → List Nat
  | [] => []
  | .leafTok v :: rest => v :: toksToVals rest
  | .nodeTok v _ :: rest => v :: toksToVals rest

/-- Convert `(arities, vals)` preorder arrays into `TreeTok Nat` tokens for `BoundedTree.decodeTree`. -/
def pairsToToks : List Nat → List Nat → List (TreeTok Nat)
  | [], _ => []
  | _, [] => []
  | a :: ar, v :: vr =>
    (if a = 0 then .leafTok v else .nodeTok v a) :: pairsToToks ar vr

/-- Exact deterministic structural sum fold via `WrelaCore.Core.BoundedValues.RawTree.fold`. -/
def treeSumFold (t : RawTree Nat) : Nat :=
  t.fold (fun a => a) (fun a cs => a + cs.foldl (· + ·) 0)

private def listSumNat : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSumNat xs

private theorem listSumNat_append (a b : List Nat) :
    listSumNat (a ++ b) = listSumNat a + listSumNat b := by
  induction a with
  | nil => simp [listSumNat]
  | cons x xs ih => simp [listSumNat, ih]; omega

private theorem foldl_add_eq_acc_plus_sum (xs : List Nat) (acc : Nat) :
    xs.foldl (· + ·) acc = acc + listSumNat xs := by
  induction xs generalizing acc with
  | nil => simp [listSumNat]
  | cons x xs ih =>
    simp only [List.foldl_cons, listSumNat, ih]
    omega

private theorem toksToArities_append (a b : List (TreeTok Nat)) :
    toksToArities (a ++ b) = toksToArities a ++ toksToArities b := by
  induction a with
  | nil => rfl
  | cons t ts ih => cases t <;> simp [toksToArities, ih]

private theorem toksToVals_append (a b : List (TreeTok Nat)) :
    toksToVals (a ++ b) = toksToVals a ++ toksToVals b := by
  induction a with
  | nil => rfl
  | cons t ts ih => cases t <;> simp [toksToVals, ih]

private theorem toksToArities_length (ts : List (TreeTok Nat)) :
    (toksToArities ts).length = ts.length := by
  induction ts with
  | nil => rfl
  | cons t rest ih => cases t <;> simp [toksToArities, ih]

private theorem toksToVals_length (ts : List (TreeTok Nat)) :
    (toksToVals ts).length = ts.length := by
  induction ts with
  | nil => rfl
  | cons t rest ih => cases t <;> simp [toksToVals, ih]

/-- Structural equivalence: `RawTree.fold` sum over ANY `RawTree Nat` equals the flat sum
    of its preorder `encodePreorder` value sequence. -/
theorem rawTree_fold_sum_eq_preorder_sum :
    (∀ t : RawTree Nat, treeSumFold t = listSumNat (toksToVals t.encodePreorder)) ∧
    (∀ ts : List (RawTree Nat),
      listSumNat (RawTree.foldForest (fun a => a) (fun a cs => a + cs.foldl (· + ·) 0) ts) =
        listSumNat (toksToVals (RawTree.encodeForest ts))) := by
  suffices h : ∀ (n : Nat),
      (∀ t : RawTree Nat, t.nodeCount ≤ n → treeSumFold t = listSumNat (toksToVals t.encodePreorder)) ∧
      (∀ ts : List (RawTree Nat), RawTree.forestNodeCount ts ≤ n →
        listSumNat (RawTree.foldForest (fun a => a) (fun a cs => a + cs.foldl (· + ·) 0) ts) =
          listSumNat (toksToVals (RawTree.encodeForest ts))) by
    exact ⟨fun t => (h t.nodeCount).1 t (Nat.le_refl _),
           fun ts => (h (RawTree.forestNodeCount ts)).2 ts (Nat.le_refl _)⟩
  intro n
  induction n with
  | zero =>
    refine ⟨fun t ht => by have := RawTree.nodeCount_pos t; omega,
            fun ts hts => by cases ts with | nil => rfl | cons t _ => simp [RawTree.forestNodeCount] at hts; have := RawTree.nodeCount_pos t; omega⟩
  | succ m ih =>
    refine ⟨?_, ?_⟩
    · intro t ht
      cases t with
      | leaf a => simp [treeSumFold, RawTree.fold, RawTree.encodePreorder, toksToVals, listSumNat]
      | node a cs =>
        simp only [RawTree.nodeCount] at ht
        simp only [treeSumFold, RawTree.fold, RawTree.encodePreorder, toksToVals, listSumNat]
        rw [foldl_add_eq_acc_plus_sum, Nat.zero_add, ih.2 cs (by omega)]
    · intro ts hts
      cases ts with
      | nil => rfl
      | cons t rest =>
        simp only [RawTree.forestNodeCount] at hts
        simp only [RawTree.foldForest, listSumNat, RawTree.encodeForest, toksToVals_append, listSumNat_append]
        have hposT := RawTree.nodeCount_pos t
        have h1 : treeSumFold t = listSumNat (toksToVals t.encodePreorder) := by
          cases t with
          | leaf a => simp [treeSumFold, RawTree.fold, RawTree.encodePreorder, toksToVals, listSumNat]
          | node a cs =>
            simp only [RawTree.nodeCount] at hts
            simp only [treeSumFold, RawTree.fold, RawTree.encodePreorder, toksToVals, listSumNat]
            rw [foldl_add_eq_acc_plus_sum, Nat.zero_add, ih.2 cs (by omega)]
        rw [← h1, ih.2 rest (by omega)]
        rfl

/-- Dyck-stack step matching the RV64IM `open_slots` register (`x28`). -/
def treeScanSlots : Nat → List Nat → Option Nat
  | slots, [] => some slots
  | 0, _ :: _ => none
  | slots + 1, a :: rest => treeScanSlots (slots + a) rest

/-- Every well-formed `RawTree`'s preorder arities consume exactly 1 open slot without
    ever dropping to 0 early (`treeScanSlots (k + 1) arities = some k`). -/
theorem rawTree_preorder_scan_exact :
    (∀ (t : RawTree Nat) (k : Nat) (tail : List Nat),
      treeScanSlots (k + 1) (toksToArities t.encodePreorder ++ tail) = treeScanSlots k tail) ∧
    (∀ (ts : List (RawTree Nat)) (k : Nat) (tail : List Nat),
      treeScanSlots (k + ts.length) (toksToArities (RawTree.encodeForest ts) ++ tail) = treeScanSlots k tail) := by
  suffices h : ∀ (n : Nat),
      (∀ (t : RawTree Nat) (k : Nat) (tail : List Nat), t.nodeCount ≤ n →
        treeScanSlots (k + 1) (toksToArities t.encodePreorder ++ tail) = treeScanSlots k tail) ∧
      (∀ (ts : List (RawTree Nat)) (k : Nat) (tail : List Nat), RawTree.forestNodeCount ts ≤ n →
        treeScanSlots (k + ts.length) (toksToArities (RawTree.encodeForest ts) ++ tail) = treeScanSlots k tail) by
    exact ⟨fun t k tail => (h t.nodeCount).1 t k tail (Nat.le_refl _),
           fun ts k tail => (h (RawTree.forestNodeCount ts)).2 ts k tail (Nat.le_refl _)⟩
  intro n
  induction n with
  | zero =>
    refine ⟨fun t _ _ ht => by have := RawTree.nodeCount_pos t; omega,
            fun ts _ _ hts => by cases ts with | nil => rfl | cons t _ => simp [RawTree.forestNodeCount] at hts; have := RawTree.nodeCount_pos t; omega⟩
  | succ m ih =>
    refine ⟨?_, ?_⟩
    · intro t k tail ht
      cases t with
      | leaf a => simp [RawTree.encodePreorder, toksToArities, treeScanSlots]
      | node a cs =>
        simp only [RawTree.nodeCount] at ht
        simp only [RawTree.encodePreorder, toksToArities, List.cons_append, treeScanSlots]
        exact ih.2 cs k tail (by omega)
    · intro ts k tail hts
      cases ts with
      | nil => simp [RawTree.encodeForest, toksToArities]
      | cons t rest =>
        simp only [RawTree.forestNodeCount] at hts
        simp only [RawTree.encodeForest, toksToArities_append, List.append_assoc, List.length_cons]
        have hposT := RawTree.nodeCount_pos t
        have hstepT : treeScanSlots ((k + rest.length) + 1)
            (toksToArities t.encodePreorder ++ (toksToArities (RawTree.encodeForest rest) ++ tail)) =
            treeScanSlots (k + rest.length) (toksToArities (RawTree.encodeForest rest) ++ tail) := by
          cases t with
          | leaf a => simp [RawTree.encodePreorder, toksToArities, treeScanSlots]
          | node a cs =>
            simp only [RawTree.nodeCount] at hts
            simp only [RawTree.encodePreorder, toksToArities, List.cons_append, treeScanSlots]
            exact ih.2 cs (k + rest.length) _ (by omega)
        rw [show k + (rest.length + 1) = (k + rest.length) + 1 by omega, hstepT]
        exact ih.2 rest k tail (by omega)

/-- Full `WrelaCore.Isa.Rv64` `OUT_BASE` correctness theorem for `bounded_tree_fold`:
    for any bounded `(arities, vals)` (`1 ≤ len ≤ 64`, `arities[i] ≤ 64`, `vals[i] ≤ 1000000`),
    `boundedTreeFoldWords` accepts iff `treeScanSlots 1 (arities.map toNat) = some 0`,
    writing `(0, sum vals)` to `OUT_BASE[0..16)` on acceptance and `(1, errCode)` on rejection. -/
theorem bounded_tree_fold_rv64_correct (arities vals : List Word)
    (hEq : arities.length = vals.length) (hPos : 1 ≤ arities.length) (hMax : arities.length ≤ 64)
    (hAr : ∀ i (hi : i < arities.length), (arities[i]'hi).toNat ≤ 64)
    (hVl : ∀ i (hi : i < vals.length), (vals[i]'hi).toNat ≤ 1000000)
    (entropyTape : Nat → Word) (seedOpstTape : Nat → SeedOpst) :
    let s0 := initPureStateAtFrame standardFrame boundedTreeFoldWords
      { arrays := [arities, vals], scalars := [] } entropyTape seedOpstTape
    let total := listSumNat (vals.map BitVec.toNat)
    ∃ st s', stepN st s0 = some s' ∧ s'.pc = HALT_ADDR ∧
      (treeScanSlots 1 (arities.map BitVec.toNat) = some 0 →
        s'.getReg .x11 = 0#64 ∧ s'.getReg .x10 = BitVec.ofNat 64 total ∧
        readDword s'.mem OUT_BASE = 0#64 ∧
        readDword s'.mem (OUT_BASE + 8#64) = BitVec.ofNat 64 total) ∧
      (treeScanSlots 1 (arities.map BitVec.toNat) ≠ some 0 →
        s'.getReg .x11 = 1#64 ∧ readDword s'.mem OUT_BASE = 1#64) := by
  intro s0 total
  have hcode0 : s0.code = loadWords CODE_BASE boundedTreeFoldWords := rfl
  have hpc0 : s0.pc = CODE_BASE := rfl
  have hmem0Eq : s0.mem = initMemWords IN_BASE (arities ++ vals) := by
    simp [s0, initPureStateAtFrame, standardFrame]
  have hmemA : ∀ i (hi : i < arities.length),
      readDword s0.mem (IN_BASE + BitVec.ofNat 64 (8 * i)) = arities[i]'hi := by
    intro i hi
    rw [hmem0Eq, readDword_initMemWords IN_BASE (arities ++ vals) i (by simp; omega) (by simp; omega)]
    simp [List.getElem_append_left hi]
  have hmemV : ∀ i (hi : i < vals.length),
      readDword s0.mem (IN_BASE + BitVec.ofNat 64 (8 * (arities.length + i))) = vals[i]'hi := by
    intro i hi
    rw [hmem0Eq, readDword_initMemWords IN_BASE (arities ++ vals) (arities.length + i) (by simp; omega) (by simp; omega)]
    simp [List.getElem_append_right (Nat.le_add_right _ _)]
  -- Prologue idx 0..5 -> idx 6 (PC+24)
  obtain ⟨s1, hs1, hp1, hc1, hm1, _, hr1⟩ := mk_step_reg (by
    have hf : s0.code s0.pc = some (encode (.ADDI .x5 .x10 0#12)) := by
      rw [hcode0, hpc0]; exact fetch_word boundedTreeFoldWords 0 (.ADDI .x5 .x10 0#12) rfl (by decide)
    have hst := step_ADDI s0 .x5 .x10 0#12 hf
    rw [hpc0, add_zero_imm] at hst; exact hst) (by decide)
  rw [hcode0] at hc1
  obtain ⟨s2, hs2, hp2, hc2, hm2, _, hr2⟩ := mk_step_reg (by
    have hf : s1.code s1.pc = some (encode (.SLLI .x6 .x11 3#6)) := by
      rw [hc1, hp1]; exact fetch_word boundedTreeFoldWords 1 (.SLLI .x6 .x11 3#6) rfl (by decide)
    have hx11 : s1.getReg .x11 = BitVec.ofNat 64 arities.length := by rw [hr1]; rfl
    have hst := step_SLLI s1 .x6 .x11 3#6 hf
    rw [hp1, hx11, shl3_ofNat arities.length (by omega)] at hst
    simpa [show (CODE_BASE + 4#64) + 4#64 = CODE_BASE + 8#64 by decide] using hst) (by decide)
  rw [hc1] at hc2
  obtain ⟨s3, hs3, hp3, hc3, hm3, _, hr3⟩ := mk_step_reg (by
    have hf : s2.code s2.pc = some (encode (.ADD .x6 .x10 .x6)) := by
      rw [hc2, hp2]; exact fetch_word boundedTreeFoldWords 2 (.ADD .x6 .x10 .x6) rfl (by decide)
    have hx10 : s2.getReg .x10 = IN_BASE := by rw [hr2, hr1]; rfl
    have hx6 : s2.getReg .x6 = BitVec.ofNat 64 (8 * arities.length) := by rw [hr2]; rfl
    have hst := step_ADD s2 .x6 .x10 .x6 hf
    rw [hp2, hx10, hx6] at hst
    simpa [show (CODE_BASE + 8#64) + 4#64 = CODE_BASE + 12#64 by decide] using hst) (by decide)
  rw [hc2] at hc3
  obtain ⟨s4, hs4, hp4, hc4, hm4, _, hr4⟩ := mk_step_reg (by
    have hf : s3.code s3.pc = some (encode (.ADDI .x7 .x6 0#12)) := by
      rw [hc3, hp3]; exact fetch_word boundedTreeFoldWords 3 (.ADDI .x7 .x6 0#12) rfl (by decide)
    have hx6 : s3.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * arities.length) := by rw [hr3]; rfl
    have hst := step_ADDI s3 .x7 .x6 0#12 hf
    rw [hp3, hx6, add_zero_imm] at hst
    simpa [show (CODE_BASE + 12#64) + 4#64 = CODE_BASE + 16#64 by decide] using hst) (by decide)
  rw [hc3] at hc4
  obtain ⟨s5, hs5, hp5, hc5, hm5, _, hr5⟩ := mk_step_reg (by
    have hf : s4.code s4.pc = some (encode (.ADDI .x28 .x0 1#12)) := by
      rw [hc4, hp4]; exact fetch_word boundedTreeFoldWords 4 (.ADDI .x28 .x0 1#12) rfl (by decide)
    have hst := step_ADDI s4 .x28 .x0 1#12 hf
    rw [hp4] at hst
    simpa [show (CODE_BASE + 16#64) + 4#64 = CODE_BASE + 20#64 by decide,
           show s4.getReg .x0 + BitVec.signExtend 64 1#12 = 1#64 by simp] using hst) (by decide)
  rw [hc4] at hc5
  obtain ⟨s6, hs6, hp6, hc6, hm6, _, hr6⟩ := mk_step_reg (by
    have hf : s5.code s5.pc = some (encode (.ADDI .x29 .x0 0#12)) := by
      rw [hc5, hp5]; exact fetch_word boundedTreeFoldWords 5 (.ADDI .x29 .x0 0#12) rfl (by decide)
    have hst := step_ADDI s5 .x29 .x0 0#12 hf
    rw [hp5] at hst
    simpa [show (CODE_BASE + 20#64) + 4#64 = CODE_BASE + 24#64 by decide,
           show s5.getReg .x0 + BitVec.signExtend 64 0#12 = 0#64 by simp] using hst) (by decide)
  rw [hc5] at hc6
  have hst6 : stepN 6 s0 = some s6 := by
    rw [stepN_cons 5 s0 s1 hs1, stepN_cons 4 s1 s2 hs2, stepN_cons 3 s2 s3 hs3,
        stepN_cons 2 s3 s4 hs4, stepN_cons 1 s4 s5 hs5, stepN_cons 0 s5 s6 hs6]; rfl
  have hm6Eq : s6.mem = s0.mem := by rw [hm6, hm5, hm4, hm3, hm2, hm1]
  -- Inst 6: BEQ x11, x0, +72 (not taken since 1 ≤ arities.length)
  have hx11_6 : s6.getReg .x11 = BitVec.ofNat 64 arities.length := by
    simp [hr6, hr5, hr4, hr3, hr2, hr1]; rfl
  have hbeq6F : (s6.getReg .x11 == s6.getReg .x0) = false := by
    rw [hx11_6]; simp only [MachineState.getReg_x0, beq_eq_false_iff_ne]
    intro heq; have htn := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show arities.length < 2 ^ 64 by omega)] at htn
    have h0 : (0#64).toNat = 0 := rfl; omega
  obtain ⟨s7, hs7, hp7, hc7, hm7, _, hr7⟩ := mk_step_pc (by
    have hf : s6.code s6.pc = some (encode (.BEQ .x11 .x0 72#13)) := by
      rw [hc6, hp6]; exact fetch_word boundedTreeFoldWords 6 (.BEQ .x11 .x0 72#13) rfl (by decide)
    have hst := step_BEQ s6 .x11 .x0 72#13 hf rfl (fun _ => by rw [hp6]; decide)
    rw [hbeq6F, hp6] at hst
    simpa [show (CODE_BASE + 24#64) + 4#64 = CODE_BASE + 28#64 by decide] using hst)
  rw [hc6] at hc7
  have hst7 : stepN 7 s0 = some s7 := stepN_trans hst6 (by rw [stepN_cons 0 s6 s7 hs7]; rfl)
  have hm7Eq : s7.mem = s0.mem := by rw [hm7, hm6Eq]
  -- Epilogue helpers: accept (idx 17..21), shared reject (idx 25..28), reject trailing (idx 22..23), reject truncated (idx 24)
  have hepiAcc : ∀ (s : MachineState) (v : Word),
      s.code = loadWords CODE_BASE boundedTreeFoldWords → s.pc = CODE_BASE + 68#64 →
      s.getReg .x1 = HALT_ADDR → s.getReg .x16 = OUT_BASE → s.getReg .x29 = v →
      ∃ s', stepN 5 s = some s' ∧ s'.pc = HALT_ADDR ∧ s'.getReg .x11 = 0#64 ∧
        s'.getReg .x10 = v ∧ readDword s'.mem OUT_BASE = 0#64 ∧ readDword s'.mem (OUT_BASE + 8#64) = v := by
    intro s v hcode hpc hx1 hx16 hx29
    obtain ⟨a1, ha1, hpa1, hca1, hma1, _, hra1⟩ := mk_step_mem (by
      have hf : s.code s.pc = some (encode (.SD .x16 .x0 0#12)) := by
        rw [hcode, hpc]; exact fetch_word boundedTreeFoldWords 17 (.SD .x16 .x0 0#12) rfl (by decide)
      have hv : isValidAlignedAddr (s.getReg .x16 + BitVec.signExtend 64 0#12) 8 = true := by
        rw [hx16, add_zero_imm]; exact outBase_valid_dword 0 (by decide) (by decide)
      have hst := step_SD s .x16 .x0 0#12 hf hv
      rw [hpc, hx16, add_zero_imm] at hst
      simpa [show (CODE_BASE + 68#64) + 4#64 = CODE_BASE + 72#64 by decide] using hst)
    rw [hcode] at hca1
    obtain ⟨a2, ha2, hpa2, hca2, hma2, _, hra2⟩ := mk_step_mem (by
      have hf : a1.code a1.pc = some (encode (.SD .x16 .x29 8#12)) := by
        rw [hca1, hpa1]; exact fetch_word boundedTreeFoldWords 18 (.SD .x16 .x29 8#12) rfl (by decide)
      have hv : isValidAlignedAddr (a1.getReg .x16 + BitVec.signExtend 64 8#12) 8 = true := by
        rw [hra1, hx16]; exact outBase_valid_dword 8 (by decide) (by decide)
      have hst := step_SD a1 .x16 .x29 8#12 hf hv
      rw [hpa1, hra1, hra1, hx16, hx29] at hst
      simpa [show (CODE_BASE + 72#64) + 4#64 = CODE_BASE + 76#64 by decide] using hst)
    rw [hca1] at hca2
    obtain ⟨a3, ha3, hpa3, hca3, hma3, _, hra3⟩ := mk_step_reg (by
      have hf : a2.code a2.pc = some (encode (.ADDI .x10 .x29 0#12)) := by
        rw [hca2, hpa2]; exact fetch_word boundedTreeFoldWords 19 (.ADDI .x10 .x29 0#12) rfl (by decide)
      have hst := step_ADDI a2 .x10 .x29 0#12 hf
      rw [hpa2, hra2, hra1, hx29, add_zero_imm] at hst
      simpa [show (CODE_BASE + 76#64) + 4#64 = CODE_BASE + 80#64 by decide] using hst) (by decide)
    rw [hca2] at hca3
    obtain ⟨a4, ha4, hpa4, hca4, hma4, _, hra4⟩ := mk_step_reg (by
      have hf : a3.code a3.pc = some (encode (.ADDI .x11 .x0 0#12)) := by
        rw [hca3, hpa3]; exact fetch_word boundedTreeFoldWords 20 (.ADDI .x11 .x0 0#12) rfl (by decide)
      have hst := step_ADDI a3 .x11 .x0 0#12 hf
      rw [hpa3] at hst
      simpa [show (CODE_BASE + 80#64) + 4#64 = CODE_BASE + 84#64 by decide,
             show a3.getReg .x0 + BitVec.signExtend 64 0#12 = 0#64 by simp] using hst) (by decide)
    rw [hca3] at hca4
    obtain ⟨a5, ha5, hpa5, _, hma5, _, hra5⟩ := mk_step_ret (by
      have hf : a4.code a4.pc = some (encode (.JALR .x0 .x1 0#12)) := by
        rw [hca4, hpa4]; exact fetch_word boundedTreeFoldWords 21 (.JALR .x0 .x1 0#12) rfl (by decide)
      have hx1a : a4.getReg .x1 = HALT_ADDR := by simp [hra4, hra3, hra2, hra1, hx1]
      have hst := step_JALR a4 .x0 .x1 0#12 hf (by rw [hx1a]; decide)
      rw [hx1a] at hst
      simpa [show (HALT_ADDR + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64 = HALT_ADDR by decide] using hst)
    refine ⟨a5, by rw [stepN_cons 4 s a1 ha1, stepN_cons 3 a1 a2 ha2, stepN_cons 2 a2 a3 ha3, stepN_cons 1 a3 a4 ha4, stepN_cons 0 a4 a5 ha5]; rfl,
      hpa5, by rw [hra5, hra4]; rfl, by rw [hra5, hra4]; simp [hra3],
      by rw [hma5, hma4, hma3, hma2]
         have h0 := readDword_outBase_after_write_outBase_ne a1.mem 0 8 v (by decide) (by decide) (by decide) (by decide) (by decide)
         simp only [BitVec.add_zero] at h0
         rw [h0, hma1, readDword_writeDword_same],
      by rw [hma5, hma4, hma3, hma2, readDword_writeDword_same]⟩
  have hepiRejShared : ∀ (s : MachineState) (errW : Word),
      s.code = loadWords CODE_BASE boundedTreeFoldWords → s.pc = CODE_BASE + 100#64 →
      s.getReg .x1 = HALT_ADDR → s.getReg .x10 = errW → s.getReg .x16 = OUT_BASE →
      ∃ s', stepN 4 s = some s' ∧ s'.pc = HALT_ADDR ∧ s'.getReg .x11 = 1#64 ∧
        s'.getReg .x10 = errW ∧ readDword s'.mem OUT_BASE = 1#64 ∧ readDword s'.mem (OUT_BASE + 8#64) = errW := by
    intro s errW hcode hpc hx1 hx10 hx16
    obtain ⟨r1, hr1s, hpr1, hcr1, _, _, hrr1⟩ := mk_step_reg (by
      have hf' : s.code s.pc = some (encode (.ADDI .x11 .x0 1#12)) := by
        rw [hcode, hpc]; exact fetch_word boundedTreeFoldWords 25 (.ADDI .x11 .x0 1#12) rfl (by decide)
      have hst := step_ADDI s .x11 .x0 1#12 hf'
      rw [hpc] at hst
      simpa [show (CODE_BASE + 100#64) + 4#64 = CODE_BASE + 104#64 by decide,
             show s.getReg .x0 + BitVec.signExtend 64 1#12 = 1#64 by simp] using hst) (by decide)
    rw [hcode] at hcr1
    obtain ⟨r2, hr2s, hpr2, hcr2, hmr2, _, hrr2⟩ := mk_step_mem (by
      have hf' : r1.code r1.pc = some (encode (.SD .x16 .x11 0#12)) := by
        rw [hcr1, hpr1]; exact fetch_word boundedTreeFoldWords 26 (.SD .x16 .x11 0#12) rfl (by decide)
      have hx16r : r1.getReg .x16 = OUT_BASE := by simp [hrr1, hx16]
      have hx11r : r1.getReg .x11 = 1#64 := by rw [hrr1]; rfl
      have hv : isValidAlignedAddr (r1.getReg .x16 + BitVec.signExtend 64 0#12) 8 = true := by
        rw [hx16r, add_zero_imm]; exact outBase_valid_dword 0 (by decide) (by decide)
      have hst := step_SD r1 .x16 .x11 0#12 hf' hv
      rw [hpr1, hx16r, hx11r, add_zero_imm] at hst
      simpa [show (CODE_BASE + 104#64) + 4#64 = CODE_BASE + 108#64 by decide] using hst)
    rw [hcr1] at hcr2
    obtain ⟨r3, hr3s, hpr3, hcr3, hmr3, _, hrr3⟩ := mk_step_mem (by
      have hf' : r2.code r2.pc = some (encode (.SD .x16 .x10 8#12)) := by
        rw [hcr2, hpr2]; exact fetch_word boundedTreeFoldWords 27 (.SD .x16 .x10 8#12) rfl (by decide)
      have hx16r : r2.getReg .x16 = OUT_BASE := by simp [hrr2, hrr1, hx16]
      have hx10r : r2.getReg .x10 = errW := by simp [hrr2, hrr1, hx10]
      have hv : isValidAlignedAddr (r2.getReg .x16 + BitVec.signExtend 64 8#12) 8 = true := by
        rw [hx16r]; exact outBase_valid_dword 8 (by decide) (by decide)
      have hst := step_SD r2 .x16 .x10 8#12 hf' hv
      rw [hpr2, hx16r, hx10r] at hst
      simpa [show (CODE_BASE + 108#64) + 4#64 = CODE_BASE + 112#64 by decide] using hst)
    rw [hcr2] at hcr3
    obtain ⟨r4, hr4s, hpr4, _, hmr4, _, hrr4⟩ := mk_step_ret (by
      have hf' : r3.code r3.pc = some (encode (.JALR .x0 .x1 0#12)) := by
        rw [hcr3, hpr3]; exact fetch_word boundedTreeFoldWords 28 (.JALR .x0 .x1 0#12) rfl (by decide)
      have hx1r : r3.getReg .x1 = HALT_ADDR := by simp [hrr3, hrr2, hrr1, hx1]
      have hst := step_JALR r3 .x0 .x1 0#12 hf' (by rw [hx1r]; decide)
      rw [hx1r] at hst
      simpa [show (HALT_ADDR + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64 = HALT_ADDR by decide] using hst)
    refine ⟨r4, by rw [stepN_cons 3 s r1 hr1s, stepN_cons 2 r1 r2 hr2s, stepN_cons 1 r2 r3 hr3s, stepN_cons 0 r3 r4 hr4s]; rfl,
      hpr4, by simp [hrr4, hrr3, hrr2, hrr1], by simp [hrr4, hrr3, hrr2, hrr1, hx10],
      by rw [hmr4, hmr3]
         have h0 := readDword_outBase_after_write_outBase_ne r2.mem 0 8 errW (by decide) (by decide) (by decide) (by decide) (by decide)
         simp only [BitVec.add_zero] at h0
         rw [h0, hmr2, readDword_writeDword_same],
      by rw [hmr4, hmr3, readDword_writeDword_same]⟩
  have hepiRejTrail : ∀ (s : MachineState),
      s.code = loadWords CODE_BASE boundedTreeFoldWords → s.pc = CODE_BASE + 88#64 →
      s.getReg .x1 = HALT_ADDR → s.getReg .x16 = OUT_BASE →
      ∃ s', stepN 6 s = some s' ∧ s'.pc = HALT_ADDR ∧ s'.getReg .x11 = 1#64 ∧ readDword s'.mem OUT_BASE = 1#64 := by
    intro s hcode hpc hx1 hx16
    obtain ⟨r1, hr1s, hpr1, hcr1, _, _, hrr1⟩ := mk_step_reg (by
      have hf' : s.code s.pc = some (encode (.ADDI .x10 .x0 1#12)) := by
        rw [hcode, hpc]; exact fetch_word boundedTreeFoldWords 22 (.ADDI .x10 .x0 1#12) rfl (by decide)
      have hst := step_ADDI s .x10 .x0 1#12 hf'
      rw [hpc] at hst
      simpa [show (CODE_BASE + 88#64) + 4#64 = CODE_BASE + 92#64 by decide,
             show s.getReg .x0 + BitVec.signExtend 64 1#12 = 1#64 by simp] using hst) (by decide)
    rw [hcode] at hcr1
    obtain ⟨r2, hr2s, hpr2, hcr2, _, _, hrr2⟩ := mk_step_pc (by
      have hf' : r1.code r1.pc = some (encode (.JAL .x0 8#21)) := by
        rw [hcr1, hpr1]; exact fetch_word boundedTreeFoldWords 23 (.JAL .x0 8#21) rfl (by decide)
      have hst := step_JAL r1 .x0 8#21 hf' rfl (by rw [hpr1]; decide)
      simp only [MachineState.setReg_x0] at hst
      rw [hpr1] at hst
      simpa [show (CODE_BASE + 92#64) + BitVec.signExtend 64 8#21 = CODE_BASE + 100#64 by decide] using hst)
    rw [hcr1] at hcr2
    obtain ⟨sE, hsE, hpE, hx11E, _, hm0E, _⟩ := hepiRejShared r2 1#64 hcr2 hpr2
      (by simp [hrr2, hrr1, hx1]) (by simp [hrr2, hrr1]) (by simp [hrr2, hrr1, hx16])
    exact ⟨sE, stepN_trans (by rw [stepN_cons 1 s r1 hr1s, stepN_cons 0 r1 r2 hr2s]; rfl) hsE, hpE, hx11E, hm0E⟩
  have hepiRejTrunc : ∀ (s : MachineState),
      s.code = loadWords CODE_BASE boundedTreeFoldWords → s.pc = CODE_BASE + 96#64 →
      s.getReg .x1 = HALT_ADDR → s.getReg .x16 = OUT_BASE →
      ∃ s', stepN 5 s = some s' ∧ s'.pc = HALT_ADDR ∧ s'.getReg .x11 = 1#64 ∧ readDword s'.mem OUT_BASE = 1#64 := by
    intro s hcode hpc hx1 hx16
    obtain ⟨r1, hr1s, hpr1, hcr1, _, _, hrr1⟩ := mk_step_reg (by
      have hf' : s.code s.pc = some (encode (.ADDI .x10 .x0 2#12)) := by
        rw [hcode, hpc]; exact fetch_word boundedTreeFoldWords 24 (.ADDI .x10 .x0 2#12) rfl (by decide)
      have hst := step_ADDI s .x10 .x0 2#12 hf'
      rw [hpc] at hst
      simpa [show (CODE_BASE + 96#64) + 4#64 = CODE_BASE + 100#64 by decide,
             show s.getReg .x0 + BitVec.signExtend 64 2#12 = 2#64 by simp] using hst) (by decide)
    rw [hcode] at hcr1
    obtain ⟨sE, hsE, hpE, hx11E, _, hm0E, _⟩ := hepiRejShared r1 2#64 hcr1 hpr1
      (by simp [hrr1, hx1]) (by simp [hrr1]) (by simp [hrr1, hx16])
    exact ⟨sE, stepN_trans (by rw [stepN_cons 0 s r1 hr1s]; rfl) hsE, hpE, hx11E, hm0E⟩
  -- Main loop idx 7..15
  have hloop : ∀ (rem : Nat) (s : MachineState) (k slots acc : Nat),
      k + rem = arities.length → 1 ≤ rem → slots ≤ 1 + 64 * k →
      acc = listSumNat ((vals.take k).map BitVec.toNat) →
      s.code = loadWords CODE_BASE boundedTreeFoldWords → s.pc = CODE_BASE + 28#64 → s.mem = s0.mem →
      s.getReg .x1 = HALT_ADDR → s.getReg .x16 = OUT_BASE →
      s.getReg .x5 = IN_BASE + BitVec.ofNat 64 (8 * k) →
      s.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * arities.length) →
      s.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * (arities.length + k)) →
      s.getReg .x28 = BitVec.ofNat 64 slots →
      s.getReg .x29 = BitVec.ofNat 64 acc →
      ∃ st s', stepN st s = some s' ∧ s'.pc = HALT_ADDR ∧
        (treeScanSlots slots ((arities.drop k).map BitVec.toNat) = some 0 →
          s'.getReg .x11 = 0#64 ∧ s'.getReg .x10 = BitVec.ofNat 64 total ∧
          readDword s'.mem OUT_BASE = 0#64 ∧ readDword s'.mem (OUT_BASE + 8#64) = BitVec.ofNat 64 total) ∧
        (treeScanSlots slots ((arities.drop k).map BitVec.toNat) ≠ some 0 →
          s'.getReg .x11 = 1#64 ∧ readDword s'.mem OUT_BASE = 1#64) := by
    intro rem
    induction rem with
    | zero => intro _ _ _ _ _ h; omega
    | succ rem' ih =>
      intro s k slots acc hsum _ hsl hacc hcode hpc hmem hx1 hx16 hx5 hx6 hx7 hx28 hx29
      have hkLt : k < arities.length := by omega
      have hdrop : (arities.drop k).map BitVec.toNat = (arities[k]'hkLt).toNat :: (arities.drop (k + 1)).map BitVec.toNat := by
        rw [List.drop_eq_getElem_cons hkLt]; rfl
      have haccLe : acc ≤ k * 1000000 := by
        rw [hacc]
        suffices ∀ (m : Nat) (hm : m ≤ vals.length), listSumNat ((vals.take m).map BitVec.toNat) ≤ m * 1000000 from this k (by omega)
        intro m
        induction m with
        | zero => intro _; simp [listSumNat]
        | succ m' ihm =>
          intro hm
          rw [List.take_succ_eq_append_getElem (by omega), List.map_append, listSumNat_append]
          have hv := hVl m' (by omega)
          have hp := ihm (by omega)
          simp only [List.map_cons, List.map_nil, listSumNat, Nat.add_zero]
          have : (m' + 1) * 1000000 = m' * 1000000 + 1000000 := by omega
          omega
      by_cases hsl0 : slots = 0
      · -- Trailing token: BEQ x28, x0, 60 -> idx 22 (PC+88)
        obtain ⟨t1, ht1, hp1, hc1, _, _, hr1⟩ := mk_step_pc (by
          have hf : s.code s.pc = some (encode (.BEQ .x28 .x0 60#13)) := by
            rw [hcode, hpc]; exact fetch_word boundedTreeFoldWords 7 (.BEQ .x28 .x0 60#13) rfl (by decide)
          have hst := step_BEQ s .x28 .x0 60#13 hf rfl (fun _ => by rw [hpc]; decide)
          rw [hpc, hx28, hsl0] at hst
          simpa [show (CODE_BASE + 28#64) + BitVec.signExtend 64 60#13 = CODE_BASE + 88#64 by decide] using hst)
        rw [hcode] at hc1
        obtain ⟨sE, hsE, hpE, hx11E, hmE⟩ := hepiRejTrail t1 hc1 hp1 (by rw [hr1]; exact hx1) (by rw [hr1]; exact hx16)
        refine ⟨1 + 6, sE, stepN_trans (by rw [stepN_cons 0 s t1 ht1]; rfl) hsE, hpE,
          fun hok => by rw [hdrop, hsl0] at hok; simp [treeScanSlots] at hok,
          fun _ => ⟨hx11E, hmE⟩⟩
      · have hslPos : 1 ≤ slots := by omega
        have hbeqF : (s.getReg .x28 == s.getReg .x0) = false := by
          rw [hx28]; simp only [MachineState.getReg_x0, beq_eq_false_iff_ne]
          intro heq
          have htn := congrArg BitVec.toNat heq
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show slots < 2 ^ 64 by omega)] at htn
          have h0 : (0#64).toNat = 0 := rfl
          omega
        obtain ⟨t1, ht1, hp1, hc1, hm1, _, hr1⟩ := mk_step_pc (by
          have hf : s.code s.pc = some (encode (.BEQ .x28 .x0 60#13)) := by
            rw [hcode, hpc]; exact fetch_word boundedTreeFoldWords 7 (.BEQ .x28 .x0 60#13) rfl (by decide)
          have hst := step_BEQ s .x28 .x0 60#13 hf rfl (fun _ => by rw [hpc]; decide)
          rw [hbeqF, hpc] at hst
          simpa [show (CODE_BASE + 28#64) + 4#64 = CODE_BASE + 32#64 by decide] using hst)
        rw [hcode] at hc1; rw [hmem] at hm1
        obtain ⟨t2, ht2, hp2, hc2, hm2, _, hr2⟩ := mk_step_reg (by
          have hf : t1.code t1.pc = some (encode (.LD .x30 .x5 0#12)) := by
            rw [hc1, hp1]; exact fetch_word boundedTreeFoldWords 8 (.LD .x30 .x5 0#12) rfl (by decide)
          have hv : isValidAlignedAddr (t1.getReg .x5 + BitVec.signExtend 64 0#12) 8 = true := by
            rw [hr1, hx5, add_zero_imm]; exact inBase_valid_dword k (by omega)
          have hst := step_LD t1 .x30 .x5 0#12 hf hv
          rw [hp1, hr1, hx5, add_zero_imm, hm1, hmemA k hkLt] at hst
          simpa [show (CODE_BASE + 32#64) + 4#64 = CODE_BASE + 36#64 by decide] using hst) (by decide)
        rw [hc1] at hc2; rw [hm1] at hm2
        obtain ⟨t3, ht3, hp3, hc3, hm3, _, hr3⟩ := mk_step_reg (by
          have hf : t2.code t2.pc = some (encode (.LD .x31 .x7 0#12)) := by
            rw [hc2, hp2]; exact fetch_word boundedTreeFoldWords 9 (.LD .x31 .x7 0#12) rfl (by decide)
          have hx7_2 : t2.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * (arities.length + k)) := by simp [hr2, hr1, hx7]
          have hv : isValidAlignedAddr (t2.getReg .x7 + BitVec.signExtend 64 0#12) 8 = true := by
            rw [hx7_2, add_zero_imm]; exact inBase_valid_dword (arities.length + k) (by omega)
          have hst := step_LD t2 .x31 .x7 0#12 hf hv
          rw [hp2, hx7_2, add_zero_imm, hm2, hmemV k (by omega)] at hst
          simpa [show (CODE_BASE + 36#64) + 4#64 = CODE_BASE + 40#64 by decide] using hst) (by decide)
        rw [hc2] at hc3; rw [hm2] at hm3
        obtain ⟨t4, ht4, hp4, hc4, hm4, _, hr4⟩ := mk_step_reg (by
          have hf : t3.code t3.pc = some (encode (.ADDI .x28 .x28 (BitVec.ofNat 12 (4096 - 1)))) := by
            rw [hc3, hp3]; exact fetch_word boundedTreeFoldWords 10 (.ADDI .x28 .x28 (BitVec.ofNat 12 (4096 - 1))) rfl (by decide)
          have hx28_3 : t3.getReg .x28 = BitVec.ofNat 64 slots := by simp [hr3, hr2, hr1, hx28]
          have hst := step_ADDI t3 .x28 .x28 (BitVec.ofNat 12 (4096 - 1)) hf
          rw [hp3, hx28_3, ofNat_sub_1 slots hslPos (by omega)] at hst
          simpa [show (CODE_BASE + 40#64) + 4#64 = CODE_BASE + 44#64 by decide] using hst) (by decide)
        rw [hc3] at hc4; rw [hm3] at hm4
        have harK := hAr k hkLt
        have hvlK := hVl k (by omega)
        obtain ⟨t5, ht5, hp5, hc5, hm5, _, hr5⟩ := mk_step_reg (by
          have hf : t4.code t4.pc = some (encode (.ADD .x28 .x28 .x30)) := by
            rw [hc4, hp4]; exact fetch_word boundedTreeFoldWords 11 (.ADD .x28 .x28 .x30) rfl (by decide)
          have hx28_4 : t4.getReg .x28 = BitVec.ofNat 64 (slots - 1) := by rw [hr4]; rfl
          have hx30_4 : t4.getReg .x30 = arities[k]'hkLt := by simp [hr4, hr3, hr2]
          have hst := step_ADD t4 .x28 .x28 .x30 hf
          rw [hp4, hx28_4, hx30_4] at hst
          have hadd : BitVec.ofNat 64 (slots - 1) + arities[k]'hkLt = BitVec.ofNat 64 (slots - 1 + (arities[k]'hkLt).toNat) := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hadd] at hst
          simpa [show (CODE_BASE + 44#64) + 4#64 = CODE_BASE + 48#64 by decide] using hst) (by decide)
        rw [hc4] at hc5; rw [hm4] at hm5
        obtain ⟨t6, ht6, hp6, hc6, hm6, _, hr6⟩ := mk_step_reg (by
          have hf : t5.code t5.pc = some (encode (.ADD .x29 .x29 .x31)) := by
            rw [hc5, hp5]; exact fetch_word boundedTreeFoldWords 12 (.ADD .x29 .x29 .x31) rfl (by decide)
          have hx29_5 : t5.getReg .x29 = BitVec.ofNat 64 acc := by simp [hr5, hr4, hr3, hr2, hr1, hx29]
          have hx31_5 : t5.getReg .x31 = vals[k]'(by omega) := by simp [hr5, hr4, hr3]
          have hst := step_ADD t5 .x29 .x29 .x31 hf
          rw [hp5, hx29_5, hx31_5] at hst
          have hadd : BitVec.ofNat 64 acc + vals[k]'(by omega) = BitVec.ofNat 64 (acc + (vals[k]'(by omega)).toNat) := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hadd] at hst
          simpa [show (CODE_BASE + 48#64) + 4#64 = CODE_BASE + 52#64 by decide] using hst) (by decide)
        rw [hc5] at hc6; rw [hm5] at hm6
        obtain ⟨t7, ht7, hp7, hc7, hm7, _, hr7⟩ := mk_step_reg (by
          have hf : t6.code t6.pc = some (encode (.ADDI .x5 .x5 8#12)) := by
            rw [hc6, hp6]; exact fetch_word boundedTreeFoldWords 13 (.ADDI .x5 .x5 8#12) rfl (by decide)
          have hx5_6 : t6.getReg .x5 = IN_BASE + BitVec.ofNat 64 (8 * k) := by simp [hr6, hr5, hr4, hr3, hr2, hr1, hx5]
          have hst := step_ADDI t6 .x5 .x5 8#12 hf
          rw [hp6, hx5_6, addr_add_imm IN_BASE (8 * k) 8 8#12 rfl (by omega),
              show 8 * k + 8 = 8 * (k + 1) by omega] at hst
          simpa [show (CODE_BASE + 52#64) + 4#64 = CODE_BASE + 56#64 by decide] using hst) (by decide)
        rw [hc6] at hc7; rw [hm6] at hm7
        obtain ⟨t8, ht8, hp8, hc8, hm8, _, hr8⟩ := mk_step_reg (by
          have hf : t7.code t7.pc = some (encode (.ADDI .x7 .x7 8#12)) := by
            rw [hc7, hp7]; exact fetch_word boundedTreeFoldWords 14 (.ADDI .x7 .x7 8#12) rfl (by decide)
          have hx7_7 : t7.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * (arities.length + k)) := by simp [hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx7]
          have hst := step_ADDI t7 .x7 .x7 8#12 hf
          rw [hp7, hx7_7, addr_add_imm IN_BASE (8 * (arities.length + k)) 8 8#12 rfl (by omega),
              show 8 * (arities.length + k) + 8 = 8 * (arities.length + (k + 1)) by omega] at hst
          simpa [show (CODE_BASE + 56#64) + 4#64 = CODE_BASE + 60#64 by decide] using hst) (by decide)
        rw [hc7] at hc8; rw [hm7] at hm8
        have hst8 : stepN 8 s = some t8 := by
          rw [stepN_cons 7 s t1 ht1, stepN_cons 6 t1 t2 ht2, stepN_cons 5 t2 t3 ht3, stepN_cons 4 t3 t4 ht4,
              stepN_cons 3 t4 t5 ht5, stepN_cons 2 t5 t6 ht6, stepN_cons 1 t6 t7 ht7, stepN_cons 0 t7 t8 ht8]; rfl
        have hult15 : BitVec.ult (t8.getReg .x5) (t8.getReg .x6) = decide (k + 1 < arities.length) := by
          have hx5_8 : t8.getReg .x5 = IN_BASE + BitVec.ofNat 64 (8 * (k + 1)) := by simp [hr8, hr7]
          have hx6_8 : t8.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * arities.length) := by simp [hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx6]
          rw [hx5_8, hx6_8, ult_inBase (8 * (k + 1)) (8 * arities.length) (by omega) (by omega)]
          by_cases h : k + 1 < arities.length <;> simp [h] <;> omega
        have hscanStep : treeScanSlots slots ((arities.drop k).map BitVec.toNat) =
            treeScanSlots (slots - 1 + (arities[k]'hkLt).toNat) ((arities.drop (k + 1)).map BitVec.toNat) := by
          rw [hdrop]
          obtain ⟨p, hp⟩ : ∃ p, slots = p + 1 := ⟨slots - 1, by omega⟩
          rw [hp]; simp [treeScanSlots]
        have haccNext : acc + (vals[k]'(by omega)).toNat = listSumNat ((vals.take (k + 1)).map BitVec.toNat) := by
          rw [hacc, List.take_succ_eq_append_getElem (by omega), List.map_append, listSumNat_append]
          simp [listSumNat]
        cases rem' with
        | zero =>
          have hEqEnd : k + 1 = arities.length := by omega
          have hnotlt : ¬ (k + 1 < arities.length) := by omega
          obtain ⟨t9, ht9, hp9, hc9, _, _, hr9⟩ := mk_step_pc (by
            have hf : t8.code t8.pc = some (encode (.BLTU .x5 .x6 (BitVec.ofNat 13 (8192 - 32)))) := by
              rw [hc8, hp8]; exact fetch_word boundedTreeFoldWords 15 (.BLTU .x5 .x6 (BitVec.ofNat 13 (8192 - 32))) rfl (by decide)
            have hst := step_BLTU t8 .x5 .x6 (BitVec.ofNat 13 (8192 - 32)) hf rfl (fun _ => by rw [hp8]; decide)
            rw [hult15, hp8] at hst; simp [hnotlt] at hst
            simpa [show (CODE_BASE + 60#64) + 4#64 = CODE_BASE + 64#64 by decide] using hst)
          rw [hc8] at hc9
          have hdropNil : (arities.drop (k + 1)).map BitVec.toNat = [] := by
            rw [hEqEnd, List.drop_length]; rfl
          have hscanEnd : treeScanSlots slots ((arities.drop k).map BitVec.toNat) = some (slots - 1 + (arities[k]'hkLt).toNat) := by
            rw [hscanStep, hdropNil]; rfl
          have htotEq : acc + (vals[k]'(by omega)).toNat = total := by
            rw [haccNext, hEqEnd, hEq, List.take_length]
          let finalSlots := slots - 1 + (arities[k]'hkLt).toNat
          have hx28_9 : t9.getReg .x28 = BitVec.ofNat 64 finalSlots := by simp [hr9, hr8, hr7, hr6, hr5, finalSlots]
          by_cases hfin0 : finalSlots = 0
          · obtain ⟨t10, ht10, hp10, hc10, _, _, hr10⟩ := mk_step_pc (by
              have hf : t9.code t9.pc = some (encode (.BNE .x28 .x0 32#13)) := by
                rw [hc9, hp9]; exact fetch_word boundedTreeFoldWords 16 (.BNE .x28 .x0 32#13) rfl (by decide)
              have hst := step_BNE t9 .x28 .x0 32#13 hf rfl (fun _ => by rw [hp9]; decide)
              rw [hp9, hx28_9, hfin0] at hst
              simpa [show (CODE_BASE + 64#64) + 4#64 = CODE_BASE + 68#64 by decide] using hst)
            rw [hc9] at hc10
            obtain ⟨sE, hsE, hpE, hx11E, hx10E, hm0E, hm8E⟩ :=
              hepiAcc t10 (BitVec.ofNat 64 total) hc10 hp10
                (by simp [hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx1])
                (by simp [hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx16])
                (by simp [hr10, hr9, hr8, hr7, hr6, htotEq])
            refine ⟨8 + 2 + 5, sE,
              stepN_trans (stepN_trans hst8 (by rw [stepN_cons 1 t8 t9 ht9, stepN_cons 0 t9 t10 ht10]; rfl)) hsE,
              hpE, fun _ => ⟨hx11E, hx10E, hm0E, hm8E⟩,
              fun hne => by rw [hscanEnd, show slots - 1 + (arities[k]'hkLt).toNat = 0 from hfin0] at hne; exact absurd rfl hne⟩
          · have hbneT : (t9.getReg .x28 != t9.getReg .x0) = true := by
              rw [hx28_9]; simp only [MachineState.getReg_x0, bne_iff_ne]
              intro heq
              have htn := congrArg BitVec.toNat heq
              simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show finalSlots < 2 ^ 64 by omega)] at htn
              have h0 : (0#64).toNat = 0 := rfl
              omega
            obtain ⟨t10, ht10, hp10, hc10, _, _, hr10⟩ := mk_step_pc (by
              have hf : t9.code t9.pc = some (encode (.BNE .x28 .x0 32#13)) := by
                rw [hc9, hp9]; exact fetch_word boundedTreeFoldWords 16 (.BNE .x28 .x0 32#13) rfl (by decide)
              have hst := step_BNE t9 .x28 .x0 32#13 hf rfl (fun _ => by rw [hp9]; decide)
              rw [hbneT, hp9] at hst
              simpa [show (CODE_BASE + 64#64) + BitVec.signExtend 64 32#13 = CODE_BASE + 96#64 by decide] using hst)
            rw [hc9] at hc10
            obtain ⟨sE, hsE, hpE, hx11E, hm0E⟩ :=
              hepiRejTrunc t10 hc10 hp10
                (by simp [hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx1])
                (by simp [hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx16])
            refine ⟨8 + 2 + 5, sE,
              stepN_trans (stepN_trans hst8 (by rw [stepN_cons 1 t8 t9 ht9, stepN_cons 0 t9 t10 ht10]; rfl)) hsE,
              hpE, fun hok => by rw [hscanEnd] at hok; exact absurd (Option.some.inj hok) hfin0,
              fun _ => ⟨hx11E, hm0E⟩⟩
        | succ rem'' =>
          have hltEnd : k + 1 < arities.length := by omega
          obtain ⟨t9, ht9, hp9, hc9, hm9, _, hr9⟩ := mk_step_pc (by
            have hf : t8.code t8.pc = some (encode (.BLTU .x5 .x6 (BitVec.ofNat 13 (8192 - 32)))) := by
              rw [hc8, hp8]; exact fetch_word boundedTreeFoldWords 15 (.BLTU .x5 .x6 (BitVec.ofNat 13 (8192 - 32))) rfl (by decide)
            have hst := step_BLTU t8 .x5 .x6 (BitVec.ofNat 13 (8192 - 32)) hf rfl (fun _ => by rw [hp8]; decide)
            rw [hult15, hp8] at hst; simp [hltEnd] at hst
            simpa [show (CODE_BASE + 60#64) + BitVec.signExtend 64 (BitVec.ofNat 13 (8192 - 32)) = CODE_BASE + 28#64 by decide] using hst)
          rw [hc8] at hc9; rw [hm8] at hm9
          obtain ⟨stR, sR, hsR, hpR, hokR, hneR⟩ :=
            ih t9 (k + 1) (slots - 1 + (arities[k]'hkLt).toNat) (acc + (vals[k]'(by omega)).toNat)
              (by omega) (by omega) (by omega) haccNext hc9 hp9 hm9
              (by simp [hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx1])
              (by simp [hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx16])
              (by simp [hr9, hr8, hr7])
              (by simp [hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx6])
              (by simp [hr9, hr8])
              (by simp [hr9, hr8, hr7, hr6, hr5])
              (by simp [hr9, hr8, hr7, hr6])
          refine ⟨8 + 1 + stR, sR,
            stepN_trans (stepN_trans hst8 (by rw [stepN_cons 0 t8 t9 ht9]; rfl)) hsR, hpR,
            fun hok => hokR (by rw [← hscanStep]; exact hok),
            fun hne => hneR (by rw [← hscanStep]; exact hne)⟩
  obtain ⟨stR, sR, hsR, hpR, hokR, hneR⟩ :=
    hloop arities.length s7 0 1 0 (by omega) hPos (by decide) rfl hc7 hp7 hm7Eq
      (by simp [hr7, hr6, hr5, hr4, hr3, hr2, hr1]; rfl)
      (by simp [hr7, hr6, hr5, hr4, hr3, hr2, hr1]; rfl)
      (by have hx5_1 : s1.getReg .x5 = IN_BASE := by rw [hr1]; rfl
          simp [hr7, hr6, hr5, hr4, hr3, hr2, hx5_1])
      (by simp [hr7, hr6, hr5, hr4, hr3])
      (by simp [hr7, hr6, hr5, hr4])
      (by simp [hr7, hr6, hr5])
      (by simp [hr7, hr6])
  exact ⟨7 + stR, sR, stepN_trans hst7 hsR, hpR,
    fun h => hokR (by simpa using h), fun h => hneR (by simpa using h)⟩

/-- Explicit negative theorem: `boundedTreeFoldWords` rejects empty (`len = 0`) input
    without entering the loop or performing any out-of-bounds read, writing `[1, 2]` to `OUT_BASE`. -/
theorem bounded_tree_fold_rv64_rejects_empty
    (entropyTape : Nat → Word) (seedOpstTape : Nat → SeedOpst) :
    BoundedTree.decodeTree 64 64 (pairsToToks [] []) = .error .truncated ∧
    ∃ st s', stepN st (initPureStateAtFrame standardFrame boundedTreeFoldWords
      { arrays := [[], []], scalars := [] } entropyTape seedOpstTape) = some s' ∧
      s'.pc = HALT_ADDR ∧ s'.getReg .x11 = 1#64 ∧ s'.getReg .x10 = 2#64 ∧
      readDword s'.mem OUT_BASE = 1#64 ∧ readDword s'.mem (OUT_BASE + 8#64) = 2#64 := by
  refine ⟨by simp [BoundedTree.decodeTree, pairsToToks, RawTree.decodePreorderFuel], ?_⟩
  let s0 := initPureStateAtFrame standardFrame boundedTreeFoldWords
    { arrays := [[], []], scalars := [] } entropyTape seedOpstTape
  have hcode0 : s0.code = loadWords CODE_BASE boundedTreeFoldWords := rfl
  have hpc0 : s0.pc = CODE_BASE := rfl
  obtain ⟨s1, hs1, hp1, hc1, _, _, hr1⟩ := mk_step_reg (by
    have hf : s0.code s0.pc = some (encode (.ADDI .x5 .x10 0#12)) := by
      rw [hcode0, hpc0]; exact fetch_word boundedTreeFoldWords 0 (.ADDI .x5 .x10 0#12) rfl (by decide)
    have hst := step_ADDI s0 .x5 .x10 0#12 hf
    rw [hpc0, add_zero_imm] at hst; exact hst) (by decide)
  rw [hcode0] at hc1
  obtain ⟨s2, hs2, hp2, hc2, _, _, hr2⟩ := mk_step_reg (by
    have hf : s1.code s1.pc = some (encode (.SLLI .x6 .x11 3#6)) := by
      rw [hc1, hp1]; exact fetch_word boundedTreeFoldWords 1 (.SLLI .x6 .x11 3#6) rfl (by decide)
    have hst := step_SLLI s1 .x6 .x11 3#6 hf
    rw [hp1] at hst; simpa [show (CODE_BASE + 4#64) + 4#64 = CODE_BASE + 8#64 by decide] using hst) (by decide)
  rw [hc1] at hc2
  obtain ⟨s3, hs3, hp3, hc3, _, _, hr3⟩ := mk_step_reg (by
    have hf : s2.code s2.pc = some (encode (.ADD .x6 .x10 .x6)) := by
      rw [hc2, hp2]; exact fetch_word boundedTreeFoldWords 2 (.ADD .x6 .x10 .x6) rfl (by decide)
    have hst := step_ADD s2 .x6 .x10 .x6 hf
    rw [hp2] at hst; simpa [show (CODE_BASE + 8#64) + 4#64 = CODE_BASE + 12#64 by decide] using hst) (by decide)
  rw [hc2] at hc3
  obtain ⟨s4, hs4, hp4, hc4, _, _, hr4⟩ := mk_step_reg (by
    have hf : s3.code s3.pc = some (encode (.ADDI .x7 .x6 0#12)) := by
      rw [hc3, hp3]; exact fetch_word boundedTreeFoldWords 3 (.ADDI .x7 .x6 0#12) rfl (by decide)
    have hst := step_ADDI s3 .x7 .x6 0#12 hf
    rw [hp3] at hst; simpa [show (CODE_BASE + 12#64) + 4#64 = CODE_BASE + 16#64 by decide] using hst) (by decide)
  rw [hc3] at hc4
  obtain ⟨s5, hs5, hp5, hc5, _, _, hr5⟩ := mk_step_reg (by
    have hf : s4.code s4.pc = some (encode (.ADDI .x28 .x0 1#12)) := by
      rw [hc4, hp4]; exact fetch_word boundedTreeFoldWords 4 (.ADDI .x28 .x0 1#12) rfl (by decide)
    have hst := step_ADDI s4 .x28 .x0 1#12 hf
    rw [hp4] at hst; simpa [show (CODE_BASE + 16#64) + 4#64 = CODE_BASE + 20#64 by decide] using hst) (by decide)
  rw [hc4] at hc5
  obtain ⟨s6, hs6, hp6, hc6, _, _, hr6⟩ := mk_step_reg (by
    have hf : s5.code s5.pc = some (encode (.ADDI .x29 .x0 0#12)) := by
      rw [hc5, hp5]; exact fetch_word boundedTreeFoldWords 5 (.ADDI .x29 .x0 0#12) rfl (by decide)
    have hst := step_ADDI s5 .x29 .x0 0#12 hf
    rw [hp5] at hst; simpa [show (CODE_BASE + 20#64) + 4#64 = CODE_BASE + 24#64 by decide] using hst) (by decide)
  rw [hc5] at hc6
  have hx11_6 : s6.getReg .x11 = 0#64 := by simp [hr6, hr5, hr4, hr3, hr2, hr1]; rfl
  obtain ⟨s7, hs7, hp7, hc7, _, _, hr7⟩ := mk_step_pc (by
    have hf : s6.code s6.pc = some (encode (.BEQ .x11 .x0 72#13)) := by
      rw [hc6, hp6]; exact fetch_word boundedTreeFoldWords 6 (.BEQ .x11 .x0 72#13) rfl (by decide)
    have hst := step_BEQ s6 .x11 .x0 72#13 hf rfl (fun _ => by rw [hp6]; decide)
    rw [hx11_6, hp6] at hst
    simpa [show (CODE_BASE + 24#64) + BitVec.signExtend 64 72#13 = CODE_BASE + 96#64 by decide] using hst)
  rw [hc6] at hc7
  obtain ⟨s8, hs8, hp8, hc8, _, _, hr8⟩ := mk_step_reg (by
    have hf : s7.code s7.pc = some (encode (.ADDI .x10 .x0 2#12)) := by
      rw [hc7, hp7]; exact fetch_word boundedTreeFoldWords 24 (.ADDI .x10 .x0 2#12) rfl (by decide)
    have hst := step_ADDI s7 .x10 .x0 2#12 hf
    rw [hp7] at hst
    simpa [show (CODE_BASE + 96#64) + 4#64 = CODE_BASE + 100#64 by decide,
           show s7.getReg .x0 + BitVec.signExtend 64 2#12 = 2#64 by simp] using hst) (by decide)
  rw [hc7] at hc8
  obtain ⟨s9, hs9, hp9, hc9, _, _, hr9⟩ := mk_step_reg (by
    have hf : s8.code s8.pc = some (encode (.ADDI .x11 .x0 1#12)) := by
      rw [hc8, hp8]; exact fetch_word boundedTreeFoldWords 25 (.ADDI .x11 .x0 1#12) rfl (by decide)
    have hst := step_ADDI s8 .x11 .x0 1#12 hf
    rw [hp8] at hst
    simpa [show (CODE_BASE + 100#64) + 4#64 = CODE_BASE + 104#64 by decide,
           show s8.getReg .x0 + BitVec.signExtend 64 1#12 = 1#64 by simp] using hst) (by decide)
  rw [hc8] at hc9
  obtain ⟨s10, hs10, hp10, hc10, hm10, _, hr10⟩ := mk_step_mem (by
    have hf : s9.code s9.pc = some (encode (.SD .x16 .x11 0#12)) := by
      rw [hc9, hp9]; exact fetch_word boundedTreeFoldWords 26 (.SD .x16 .x11 0#12) rfl (by decide)
    have hx16 : s9.getReg .x16 = OUT_BASE := by simp [hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1]; rfl
    have hx11 : s9.getReg .x11 = 1#64 := by rw [hr9]; rfl
    have hv : isValidAlignedAddr (s9.getReg .x16 + BitVec.signExtend 64 0#12) 8 = true := by
      rw [hx16, add_zero_imm]; exact outBase_valid_dword 0 (by decide) (by decide)
    have hst := step_SD s9 .x16 .x11 0#12 hf hv
    rw [hp9, hx16, hx11, add_zero_imm] at hst
    simpa [show (CODE_BASE + 104#64) + 4#64 = CODE_BASE + 108#64 by decide] using hst)
  rw [hc9] at hc10
  obtain ⟨s11, hs11, hp11, hc11, hm11, _, hr11⟩ := mk_step_mem (by
    have hf : s10.code s10.pc = some (encode (.SD .x16 .x10 8#12)) := by
      rw [hc10, hp10]; exact fetch_word boundedTreeFoldWords 27 (.SD .x16 .x10 8#12) rfl (by decide)
    have hx16 : s10.getReg .x16 = OUT_BASE := by simp [hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1]; rfl
    have hx10 : s10.getReg .x10 = 2#64 := by simp [hr10, hr9, hr8]
    have hv : isValidAlignedAddr (s10.getReg .x16 + BitVec.signExtend 64 8#12) 8 = true := by
      rw [hx16]; exact outBase_valid_dword 8 (by decide) (by decide)
    have hst := step_SD s10 .x16 .x10 8#12 hf hv
    rw [hp10, hx16, hx10] at hst
    simpa [show (CODE_BASE + 108#64) + 4#64 = CODE_BASE + 112#64 by decide] using hst)
  rw [hc10] at hc11
  obtain ⟨s12, hs12, hp12, _, hm12, _, hr12⟩ := mk_step_ret (by
    have hf : s11.code s11.pc = some (encode (.JALR .x0 .x1 0#12)) := by
      rw [hc11, hp11]; exact fetch_word boundedTreeFoldWords 28 (.JALR .x0 .x1 0#12) rfl (by decide)
    have hx1 : s11.getReg .x1 = HALT_ADDR := by simp [hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1]; rfl
    have hst := step_JALR s11 .x0 .x1 0#12 hf (by rw [hx1]; decide)
    rw [hx1] at hst
    simpa [show (HALT_ADDR + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64 = HALT_ADDR by decide] using hst)
  refine ⟨12, s12,
    by rw [stepN_cons 11 s0 s1 hs1, stepN_cons 10 s1 s2 hs2, stepN_cons 9 s2 s3 hs3, stepN_cons 8 s3 s4 hs4,
           stepN_cons 7 s4 s5 hs5, stepN_cons 6 s5 s6 hs6, stepN_cons 5 s6 s7 hs7, stepN_cons 4 s7 s8 hs8,
           stepN_cons 3 s8 s9 hs9, stepN_cons 2 s9 s10 hs10, stepN_cons 1 s10 s11 hs11, stepN_cons 0 s11 s12 hs12]; rfl,
    hp12, by simp [hr12, hr11, hr10, hr9], by simp [hr12, hr11, hr10, hr9, hr8],
    by rw [hm12, hm11]
       have h0 := readDword_outBase_after_write_outBase_ne s10.mem 0 8 2#64 (by decide) (by decide) (by decide) (by decide) (by decide)
       simp only [BitVec.add_zero] at h0
       rw [h0, hm10, readDword_writeDword_same],
    by rw [hm12, hm11, readDword_writeDword_same]⟩

/-- End-to-end `BoundedTree` bridge theorem: for ANY `bt : BoundedTree Nat 64 64` whose node
    values satisfy `≤ 1000000`, `boundedTreeFoldWords` accepts its preorder encoding and outputs
    the exact `RawTree.fold` structural sum `treeSumFold bt.tree` in both `x10` and `OUT_BASE[8]`. -/
theorem bounded_tree_fold_rv64_matches_boundedTree (bt : BoundedTree Nat 64 64)
    (hAr : ∀ a ∈ toksToArities (bt.encodeTree), a ≤ 64)
    (hVl : ∀ v ∈ toksToVals (bt.encodeTree), v ≤ 1000000)
    (entropyTape : Nat → Word) (seedOpstTape : Nat → SeedOpst) :
    let arW := (toksToArities bt.encodeTree).map (BitVec.ofNat 64)
    let vlW := (toksToVals bt.encodeTree).map (BitVec.ofNat 64)
    let s0 := initPureStateAtFrame standardFrame boundedTreeFoldWords
      { arrays := [arW, vlW], scalars := [] } entropyTape seedOpstTape
    ∃ st s', stepN st s0 = some s' ∧ s'.pc = HALT_ADDR ∧
      s'.getReg .x11 = 0#64 ∧
      s'.getReg .x10 = BitVec.ofNat 64 (treeSumFold bt.tree) ∧
      readDword s'.mem OUT_BASE = 0#64 ∧
      readDword s'.mem (OUT_BASE + 8#64) = BitVec.ofNat 64 (treeSumFold bt.tree) := by
  intro arW vlW s0
  have hlenA : arW.length = bt.tree.nodeCount := by
    simp [arW, toksToArities_length, BoundedTree.encodeTree, RawTree.encodePreorder_length]
  have hlenV : vlW.length = bt.tree.nodeCount := by
    simp [vlW, toksToVals_length, BoundedTree.encodeTree, RawTree.encodePreorder_length]
  have hPos : 1 ≤ arW.length := by rw [hlenA]; exact RawTree.nodeCount_pos bt.tree
  have hMax : arW.length ≤ 64 := by rw [hlenA]; exact bt.nodesOk
  have hArMap : arW.map BitVec.toNat = toksToArities bt.encodeTree := by
    simp only [arW, List.map_map]
    suffices ∀ (l : List Nat), (∀ a ∈ l, a ≤ 64) → l.map (BitVec.toNat ∘ BitVec.ofNat 64) = l from
      this (toksToArities bt.encodeTree) hAr
    intro l
    induction l with
    | nil => intro _; rfl
    | cons a rest ih =>
      intro hl
      simp only [List.map_cons]
      have ha : a ≤ 64 := hl a (List.Mem.head _)
      rw [ih (fun x hx => hl x (List.Mem.tail _ hx))]
      simp only [Function.comp_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega)]
  have hVlMap : vlW.map BitVec.toNat = toksToVals bt.encodeTree := by
    simp only [vlW, List.map_map]
    suffices ∀ (l : List Nat), (∀ v ∈ l, v ≤ 1000000) → l.map (BitVec.toNat ∘ BitVec.ofNat 64) = l from
      this (toksToVals bt.encodeTree) hVl
    intro l
    induction l with
    | nil => intro _; rfl
    | cons v rest ih =>
      intro hl
      simp only [List.map_cons]
      have hv : v ≤ 1000000 := hl v (List.Mem.head _)
      rw [ih (fun x hx => hl x (List.Mem.tail _ hx))]
      simp only [Function.comp_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show v < 2 ^ 64 by omega)]
  have hArW : ∀ i (hi : i < arW.length), (arW[i]'hi).toNat ≤ 64 := by
    intro i hi
    have hmem : (arW[i]'hi).toNat ∈ toksToArities bt.encodeTree := by
      rw [← hArMap]; exact List.mem_map.mpr ⟨arW[i]'hi, List.getElem_mem hi, rfl⟩
    exact hAr _ hmem
  have hVlW : ∀ i (hi : i < vlW.length), (vlW[i]'hi).toNat ≤ 1000000 := by
    intro i hi
    have hmem : (vlW[i]'hi).toNat ∈ toksToVals bt.encodeTree := by
      rw [← hVlMap]; exact List.mem_map.mpr ⟨vlW[i]'hi, List.getElem_mem hi, rfl⟩
    exact hVl _ hmem
  obtain ⟨st, s', hs', hp', hok, _⟩ :=
    bounded_tree_fold_rv64_correct arW vlW (by omega) hPos hMax hArW hVlW entropyTape seedOpstTape
  have hscan : treeScanSlots 1 (arW.map BitVec.toNat) = some 0 := by
    rw [hArMap]
    have h := rawTree_preorder_scan_exact.1 bt.tree 0 []
    simpa [BoundedTree.encodeTree, treeScanSlots] using h
  have hsum : listSumNat (vlW.map BitVec.toNat) = treeSumFold bt.tree := by
    rw [hVlMap]
    exact (rawTree_fold_sum_eq_preorder_sum.1 bt.tree).symm
  obtain ⟨hx11, hx10, hm0, hm8⟩ := hok hscan
  rw [hsum] at hx10 hm8
  exact ⟨st, s', hs', hp', hx11, hx10, hm0, hm8⟩

/-- Concrete malformed-tree rejection: truncated tree (`[1], [10]`) fails both `BoundedTree.decodeTree`
    and RV64IM `boundedTreeFoldWords`. -/
theorem bounded_tree_rejects_truncated (entropyTape : Nat → Word) (seedOpstTape : Nat → SeedOpst) :
    BoundedTree.decodeTree 64 64 (pairsToToks [1] [10]) = .error .truncated ∧
    ∃ st s', stepN st (initPureStateAtFrame standardFrame boundedTreeFoldWords
      { arrays := [[1#64], [10#64]], scalars := [] } entropyTape seedOpstTape) = some s' ∧
      s'.pc = HALT_ADDR ∧ s'.getReg .x11 = 1#64 ∧ readDword s'.mem OUT_BASE = 1#64 := by
  refine ⟨by simp [BoundedTree.decodeTree, pairsToToks, RawTree.decodePreorderFuel, RawTree.decodePreorderFuel.decodeForestFuel], ?_⟩
  obtain ⟨st, s', hs', hp', _, hrej⟩ :=
    bounded_tree_fold_rv64_correct [1#64] [10#64] rfl (by decide) (by decide)
      (by intro i hi; match i, hi with | 0, _ => simp)
      (by intro i hi; match i, hi with | 0, _ => simp) entropyTape seedOpstTape
  obtain ⟨hx11, hm0⟩ := hrej (by decide)
  exact ⟨st, s', hs', hp', hx11, hm0⟩

/-- Concrete malformed-tree rejection: trailing tokens (`[0, 0], [1, 2]`) fail both
    `BoundedTree.decodeTree` and RV64IM `boundedTreeFoldWords`. -/
theorem bounded_tree_rejects_trailing (entropyTape : Nat → Word) (seedOpstTape : Nat → SeedOpst) :
    BoundedTree.decodeTree 64 64 (pairsToToks [0, 0] [1, 2]) = .error .trailingTokens ∧
    ∃ st s', stepN st (initPureStateAtFrame standardFrame boundedTreeFoldWords
      { arrays := [[0#64, 0#64], [1#64, 2#64]], scalars := [] } entropyTape seedOpstTape) = some s' ∧
      s'.pc = HALT_ADDR ∧ s'.getReg .x11 = 1#64 ∧ readDword s'.mem OUT_BASE = 1#64 := by
  refine ⟨by simp [BoundedTree.decodeTree, pairsToToks, RawTree.decodePreorderFuel], ?_⟩
  obtain ⟨st, s', hs', hp', _, hrej⟩ :=
    bounded_tree_fold_rv64_correct [0#64, 0#64] [1#64, 2#64] rfl (by decide) (by decide)
      (by intro i hi; match i, hi with | 0, _ => simp | 1, _ => simp)
      (by intro i hi; match i, hi with | 0, _ => simp | 1, _ => simp) entropyTape seedOpstTape
  obtain ⟨hx11, hm0⟩ := hrej (by decide)
  exact ⟨st, s', hs', hp', hx11, hm0⟩

/-! ============================================================================
    3. Canonical RFC 3629 UTF-8 Validator (`canonical_utf8`, 82 RV64IM words)
    ============================================================================ -/

/-- Exact 82-word RV64IM machine code for `canonical_utf8`. -/
def canonicalUtf8Words : List (BitVec 32) :=
  [0x00000293#32, 0x00050313#32, 0x00000393#32, 0x04000793#32, 0x08000e13#32, 0x10b2f663#32, 0x00033403#32, 0x01c47a63#32, 0x00128293#32, 0x00830313#32, 0x00138393#32, 0xfe9ff06f#32, 0x0c200f13#32, 0x11e46063#32, 0x0e000f13#32, 0x03e47463#32, 0x00128f93#32, 0x0ebff863#32, 0x00833483#32, 0xf8048f13#32, 0x0eff7263#32, 0x00228293#32, 0x01030313#32, 0x00138393#32, 0xfb5ff06f#32, 0x0f000f13#32, 0x05e47a63#32, 0x00228f93#32, 0x0cbff263#32, 0x00833483#32, 0x01033603#32, 0xf8048f13#32, 0x0aff7a63#32, 0xf8060f13#32, 0x0aff7663#32, 0x0e000f13#32, 0x01e41663#32, 0x0a000f13#32, 0x09e4ee63#32, 0x0ed00f13#32, 0x01e41663#32, 0x0a000f13#32, 0x09e4f663#32, 0x00328293#32, 0x01830313#32, 0x00138393#32, 0xf5dff06f#32, 0x0f500f13#32, 0x07e47a63#32, 0x00328f93#32, 0x06bff663#32, 0x00833483#32, 0x01033603#32, 0x01833683#32, 0xf8048f13#32, 0x04ff7c63#32, 0xf8060f13#32, 0x04ff7863#32, 0xf8068f13#32, 0x04ff7463#32, 0x0f000f13#32, 0x01e41663#32, 0x09000f13#32, 0x03e4ec63#32, 0x0f400f13#32, 0x01e41663#32, 0x09000f13#32, 0x03e4f463#32, 0x00428293#32, 0x02030313#32, 0x00138393#32, 0xef9ff06f#32, 0x00083023#32, 0x00783423#32, 0x00038513#32, 0x00000593#32, 0x00008067#32, 0x00100513#32, 0x00100593#32, 0x00b83023#32, 0x00a83423#32, 0x00008067#32]

private theorem fetch_utf8 (k : Nat) (i : Instr)
    (hk : canonicalUtf8Words[k]? = some (encode i)) (hb : 4 * k < 2 ^ 64) :
    loadWords CODE_BASE canonicalUtf8Words (CODE_BASE + BitVec.ofNat 64 (4 * k)) = some (encode i) :=
  fetch_word canonicalUtf8Words k i hk hb

private theorem ult_word_imm (w : Word) (c : Nat) (hc : c < 2 ^ 64) :
    BitVec.ult w (BitVec.ofNat 64 c) = decide (w.toNat < c) := by
  unfold BitVec.ult
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]

private theorem word_beq_ofNat (w : Word) (c : Nat) (hc : c < 2 ^ 64) :
    (w == BitVec.ofNat 64 c) = decide (w.toNat = c) := by
  by_cases h : w.toNat = c
  · have hw : w = BitVec.ofNat 64 c := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc, h]
    rw [hw, beq_self_eq_true, decide_eq_true (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc])]
  · have hw : w ≠ BitVec.ofNat 64 c := by
      intro heq; apply h; rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]
    simp [hw, h]

private theorem cont_check_ult (w : Word) (hw : w.toNat ≤ 255) :
    BitVec.ult (w + BitVec.signExtend 64 0xf80#12) 64#64 = decide (128 ≤ w.toNat ∧ w.toNat ≤ 191) := by
  have hm : (BitVec.signExtend 64 0xf80#12).toNat = 2 ^ 64 - 128 := rfl
  have h64 : (64#64 : Word).toNat = 64 := rfl
  unfold BitVec.ult
  rw [BitVec.toNat_add, hm, h64]
  by_cases hlo : w.toNat < 128
  · have hlt : w.toNat + (2 ^ 64 - 128) < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have h1 : ¬ (w.toNat + (2 ^ 64 - 128) < 64) := by omega
    have h2 : ¬ (128 ≤ w.toNat ∧ w.toNat ≤ 191) := by omega
    simp [h1, h2]
  · have hrew : w.toNat + (2 ^ 64 - 128) = (w.toNat - 128) + 2 ^ 64 := by omega
    rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    by_cases hhi : w.toNat ≤ 191
    · have h1 : w.toNat - 128 < 64 := by omega
      have h2 : 128 ≤ w.toNat ∧ w.toNat ≤ 191 := by omega
      simp [h1, h2]
    · have h1 : ¬ (w.toNat - 128 < 64) := by omega
      have h2 : ¬ (128 ≤ w.toNat ∧ w.toNat ≤ 191) := by omega
      simp [h1, h2]

-- Pure RFC 3629 UTF-8 predicates & equivalence between local spec and sequential scanner
private def isContNat (b : Nat) : Bool := decide (128 ≤ b ∧ b ≤ 191)

private def isLeadOrAscii (b : Nat) : Bool := decide (b < 128 ∨ b ≥ 192)

private def getByte (xs : List Word) (i : Nat) : Nat :=
  match xs[i]? with | some w => w.toNat | none => 0

private def utf8ScanAux (xs : List Word) : Nat → Nat → Option Nat
  | 0, _ => some 0
  | rem + 1, i =>
    if i ≥ xs.length then some 0
    else
      let b0 := getByte xs i
      if b0 ≤ 127 then (utf8ScanAux xs rem (i + 1)).map (· + 1)
      else if b0 ≤ 193 then none
      else if b0 ≤ 223 then
        if i + 1 < xs.length ∧ 128 ≤ getByte xs (i + 1) ∧ getByte xs (i + 1) ≤ 191 then
          (utf8ScanAux xs (rem - 1) (i + 2)).map (· + 1)
        else none
      else if b0 ≤ 239 then
        if i + 2 < xs.length ∧
           128 ≤ getByte xs (i + 1) ∧ getByte xs (i + 1) ≤ 191 ∧
           128 ≤ getByte xs (i + 2) ∧ getByte xs (i + 2) ≤ 191 ∧
           (b0 = 224 → getByte xs (i + 1) ≥ 160) ∧
           (b0 = 237 → getByte xs (i + 1) ≤ 159) then
          (utf8ScanAux xs (rem - 2) (i + 3)).map (· + 1)
        else none
      else if b0 ≤ 244 then
        if i + 3 < xs.length ∧
           128 ≤ getByte xs (i + 1) ∧ getByte xs (i + 1) ≤ 191 ∧
           128 ≤ getByte xs (i + 2) ∧ getByte xs (i + 2) ≤ 191 ∧
           128 ≤ getByte xs (i + 3) ∧ getByte xs (i + 3) ≤ 191 ∧
           (b0 = 240 → getByte xs (i + 1) ≥ 144) ∧
           (b0 = 244 → getByte xs (i + 1) ≤ 143) then
          (utf8ScanAux xs (rem - 3) (i + 4)).map (· + 1)
        else none
      else none

/-- Canonical RFC 3629 UTF-8 validator over a byte-word sequence returning `some scalarCount`
    iff the entire sequence decomposes into valid non-overlong, non-surrogate, `≤ U+10FFFF`
    1-, 2-, 3-, or 4-byte UTF-8 sequences. -/
def utf8ValidWords (xs : List Word) : Option Nat :=
  utf8ScanAux xs xs.length 0

/-- Universal RFC 3629 soundness: every valid 1-byte ASCII scalar (`0x00..0x7F`) validates with count 1. -/
theorem utf8_valid_1byte (cp : Nat) (h : cp ≤ 0x7F) :
    utf8ValidWords [BitVec.ofNat 64 cp] = some 1 := by
  unfold utf8ValidWords utf8ScanAux
  have hb0 : getByte [BitVec.ofNat 64 cp] 0 = cp := by
    simp [getByte, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show cp < 2 ^ 64 by omega)]
  simp [hb0, h, utf8ScanAux]

/-- Universal RFC 3629 soundness: every valid 2-byte scalar (`0x80..0x7FF`) validates with count 1. -/
theorem utf8_valid_2byte (cp : Nat) (hlo : 0x80 ≤ cp) (hhi : cp ≤ 0x7FF) :
    utf8ValidWords [BitVec.ofNat 64 (0xC0 + cp / 64), BitVec.ofNat 64 (0x80 + cp % 64)] = some 1 := by
  unfold utf8ValidWords utf8ScanAux
  have hb0 : getByte [BitVec.ofNat 64 (0xC0 + cp / 64), BitVec.ofNat 64 (0x80 + cp % 64)] 0 = 0xC0 + cp / 64 := by
    simp [getByte, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 0xC0 + cp / 64 < 2 ^ 64 by omega)]
  have hb1 : getByte [BitVec.ofNat 64 (0xC0 + cp / 64), BitVec.ofNat 64 (0x80 + cp % 64)] 1 = 0x80 + cp % 64 := by
    simp [getByte, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 0x80 + cp % 64 < 2 ^ 64 by omega)]
  have h1 : ¬ (0xC0 + cp / 64 ≤ 127) := by omega
  have h2 : ¬ (0xC0 + cp / 64 ≤ 193) := by omega
  have h3 : 0xC0 + cp / 64 ≤ 223 := by omega
  have hc1 : 128 ≤ 0x80 + cp % 64 ∧ 0x80 + cp % 64 ≤ 191 := by omega
  simp [hb0, hb1, h1, h2, h3, hc1, utf8ScanAux]

/-- Universal RFC 3629 soundness: every valid 3-byte non-surrogate scalar (`0x800..0xD7FF` or `0xE000..0xFFFF`) validates with count 1. -/
theorem utf8_valid_3byte (cp : Nat) (hlo : 0x800 ≤ cp) (hhi : cp ≤ 0xFFFF)
    (hnsur : ¬ (0xD800 ≤ cp ∧ cp ≤ 0xDFFF)) :
    utf8ValidWords [BitVec.ofNat 64 (0xE0 + cp / 4096),
                    BitVec.ofNat 64 (0x80 + (cp / 64) % 64),
                    BitVec.ofNat 64 (0x80 + cp % 64)] = some 1 := by
  let xs := [BitVec.ofNat 64 (0xE0 + cp / 4096),
             BitVec.ofNat 64 (0x80 + (cp / 64) % 64),
             BitVec.ofNat 64 (0x80 + cp % 64)]
  have hb0 : getByte xs 0 = 0xE0 + cp / 4096 := by
    simp [xs, getByte, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 0xE0 + cp / 4096 < 2 ^ 64 by omega)]
  have hb1 : getByte xs 1 = 0x80 + (cp / 64) % 64 := by
    simp [xs, getByte, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 0x80 + (cp / 64) % 64 < 2 ^ 64 by omega)]
  have hb2 : getByte xs 2 = 0x80 + cp % 64 := by
    simp [xs, getByte, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 0x80 + cp % 64 < 2 ^ 64 by omega)]
  have h1 : ¬ (0xE0 + cp / 4096 ≤ 127) := by omega
  have h2 : ¬ (0xE0 + cp / 4096 ≤ 193) := by omega
  have h3 : ¬ (0xE0 + cp / 4096 ≤ 223) := by omega
  have h4 : 0xE0 + cp / 4096 ≤ 239 := by omega
  have hok : 128 ≤ 0x80 + (cp / 64) % 64 ∧ 0x80 + (cp / 64) % 64 ≤ 191 ∧
             128 ≤ 0x80 + cp % 64 ∧ 0x80 + cp % 64 ≤ 191 ∧
             (0xE0 + cp / 4096 = 224 → 0x80 + (cp / 64) % 64 ≥ 160) ∧
             (0xE0 + cp / 4096 = 237 → 0x80 + (cp / 64) % 64 ≤ 159) := by omega
  change utf8ScanAux xs 3 0 = some 1
  unfold utf8ScanAux
  simp [xs, hb0, hb1, hb2, h1, h2, h3, h4, hok, utf8ScanAux]; omega

/-- Universal RFC 3629 soundness: every valid 4-byte scalar (`0x10000..0x10FFFF`) validates with count 1. -/
theorem utf8_valid_4byte (cp : Nat) (hlo : 0x10000 ≤ cp) (hhi : cp ≤ 0x10FFFF) :
    utf8ValidWords [BitVec.ofNat 64 (0xF0 + cp / 262144),
                    BitVec.ofNat 64 (0x80 + (cp / 4096) % 64),
                    BitVec.ofNat 64 (0x80 + (cp / 64) % 64),
                    BitVec.ofNat 64 (0x80 + cp % 64)] = some 1 := by
  let xs := [BitVec.ofNat 64 (0xF0 + cp / 262144),
             BitVec.ofNat 64 (0x80 + (cp / 4096) % 64),
             BitVec.ofNat 64 (0x80 + (cp / 64) % 64),
             BitVec.ofNat 64 (0x80 + cp % 64)]
  have hb0 : getByte xs 0 = 0xF0 + cp / 262144 := by
    simp [xs, getByte, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 0xF0 + cp / 262144 < 2 ^ 64 by omega)]
  have hb1 : getByte xs 1 = 0x80 + (cp / 4096) % 64 := by
    simp [xs, getByte, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 0x80 + (cp / 4096) % 64 < 2 ^ 64 by omega)]
  have hb2 : getByte xs 2 = 0x80 + (cp / 64) % 64 := by
    simp [xs, getByte, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 0x80 + (cp / 64) % 64 < 2 ^ 64 by omega)]
  have hb3 : getByte xs 3 = 0x80 + cp % 64 := by
    simp [xs, getByte, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 0x80 + cp % 64 < 2 ^ 64 by omega)]
  have h1 : ¬ (0xF0 + cp / 262144 ≤ 127) := by omega
  have h2 : ¬ (0xF0 + cp / 262144 ≤ 193) := by omega
  have h3 : ¬ (0xF0 + cp / 262144 ≤ 223) := by omega
  have h4 : ¬ (0xF0 + cp / 262144 ≤ 239) := by omega
  have h5 : 0xF0 + cp / 262144 ≤ 244 := by omega
  have hok : 128 ≤ 0x80 + (cp / 4096) % 64 ∧ 0x80 + (cp / 4096) % 64 ≤ 191 ∧
             128 ≤ 0x80 + (cp / 64) % 64 ∧ 0x80 + (cp / 64) % 64 ≤ 191 ∧
             128 ≤ 0x80 + cp % 64 ∧ 0x80 + cp % 64 ≤ 191 ∧
             (0xF0 + cp / 262144 = 240 → 0x80 + (cp / 4096) % 64 ≥ 144) ∧
             (0xF0 + cp / 262144 = 244 → 0x80 + (cp / 4096) % 64 ≤ 143) := by omega
  change utf8ScanAux xs 4 0 = some 1
  unfold utf8ScanAux
  simp [xs, hb0, hb1, hb2, hb3, h1, h2, h3, h4, h5, hok, utf8ScanAux]; omega

/-- Universal rejection: ANY leading byte in `0x80..0xC1` (stray continuations AND all
    2-byte overlong prefixes `0xC0`/`0xC1`) is rejected regardless of trailing bytes. -/
theorem utf8_rejects_all_stray_and_overlong2 (b0 : Word) (rest : List Word)
    (hlo : 0x80 ≤ b0.toNat) (hhi : b0.toNat ≤ 0xC1) :
    utf8ValidWords (b0 :: rest) = none := by
  unfold utf8ValidWords
  simp only [List.length_cons]
  unfold utf8ScanAux
  have hb0 : getByte (b0 :: rest) 0 = b0.toNat := rfl
  have h1 : ¬ (b0.toNat ≤ 127) := by omega
  have h2 : b0.toNat ≤ 193 := by omega
  simp [hb0, h1, h2]

/-- Universal rejection: ANY 3-byte overlong sequence (`0xE0` followed by `b1 < 0xA0`) is rejected. -/
theorem utf8_rejects_all_overlong3 (b1 : Word) (rest : List Word) (hov : b1.toNat < 0xA0) :
    utf8ValidWords (0xE0#64 :: b1 :: rest) = none := by
  unfold utf8ValidWords
  simp only [List.length_cons]
  unfold utf8ScanAux
  have hb0 : getByte (0xE0#64 :: b1 :: rest) 0 = 224 := rfl
  have hb1 : getByte (0xE0#64 :: b1 :: rest) 1 = b1.toNat := rfl
  simp [hb0, hb1]; intro _ _ _ _ _ h160; omega

/-- Universal rejection: ALL UTF-16 surrogates (`U+D800..U+DFFF`, `0xED` with `0xA0 ≤ b1`) are rejected. -/
theorem utf8_rejects_all_surrogates (b1 : Word) (rest : List Word) (hsur : 0xA0 ≤ b1.toNat) :
    utf8ValidWords (0xED#64 :: b1 :: rest) = none := by
  unfold utf8ValidWords
  simp only [List.length_cons]
  unfold utf8ScanAux
  have hb0 : getByte (0xED#64 :: b1 :: rest) 0 = 237 := rfl
  have hb1 : getByte (0xED#64 :: b1 :: rest) 1 = b1.toNat := rfl
  simp [hb0, hb1]; intro _ _ _ _ _ h159; omega

/-- Universal rejection: ANY 4-byte overlong sequence (`0xF0` followed by `b1 < 0x90`) is rejected. -/
theorem utf8_rejects_all_overlong4 (b1 : Word) (rest : List Word) (hov : b1.toNat < 0x90) :
    utf8ValidWords (0xF0#64 :: b1 :: rest) = none := by
  unfold utf8ValidWords
  simp only [List.length_cons]
  unfold utf8ScanAux
  have hb0 : getByte (0xF0#64 :: b1 :: rest) 0 = 240 := rfl
  have hb1 : getByte (0xF0#64 :: b1 :: rest) 1 = b1.toNat := rfl
  simp [hb0, hb1]; intro _ _ _ _ _ _ _ h144; omega

/-- Universal rejection: ALL out-of-range scalars `> U+10FFFF` (`0xF4` with `b1 ≥ 0x90`, or ANY
    leading byte `0xF5..0xFF`) are rejected. -/
theorem utf8_rejects_all_out_of_range_f4 (b1 : Word) (rest : List Word) (hoor : 0x90 ≤ b1.toNat) :
    utf8ValidWords (0xF4#64 :: b1 :: rest) = none := by
  unfold utf8ValidWords
  simp only [List.length_cons]
  unfold utf8ScanAux
  have hb0 : getByte (0xF4#64 :: b1 :: rest) 0 = 244 := rfl
  have hb1 : getByte (0xF4#64 :: b1 :: rest) 1 = b1.toNat := rfl
  simp [hb0, hb1]; intro _ _ _ _ _ _ _ h143; omega

theorem utf8_rejects_all_f5_to_ff (b0 : Word) (rest : List Word) (hhi : 0xF5 ≤ b0.toNat) :
    utf8ValidWords (b0 :: rest) = none := by
  unfold utf8ValidWords
  simp only [List.length_cons]
  unfold utf8ScanAux
  have hb0 : getByte (b0 :: rest) 0 = b0.toNat := rfl
  have h1 : ¬ (b0.toNat ≤ 127) := by omega
  have h2 : ¬ (b0.toNat ≤ 193) := by omega
  have h3 : ¬ (b0.toNat ≤ 223) := by omega
  have h4 : ¬ (b0.toNat ≤ 239) := by omega
  have h5 : ¬ (b0.toNat ≤ 244) := by omega
  simp [hb0, h1, h2, h3, h4, h5]

private theorem cont_step (s : MachineState) (idx : Nat) (src : Reg) (off : BitVec 13) (w : Word)
    (hsc : s.code = loadWords CODE_BASE canonicalUtf8Words)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * idx))
    (hsrc : s.getReg src = w) (hw : w.toNat ≤ 255) (hx15 : s.getReg .x15 = 64#64)
    (hfetch1 : canonicalUtf8Words[idx]? = some (encode (.ADDI .x30 src 0xf80#12)))
    (hfetch2 : canonicalUtf8Words[idx + 1]? = some (encode (.BGEU .x30 .x15 off)))
    (hidx : 4 * (idx + 2) < 2 ^ 64)
    (hpc1 : (CODE_BASE + BitVec.ofNat 64 (4 * idx)) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 1)))
    (hpc2 : (CODE_BASE + BitVec.ofNat 64 (4 * (idx + 1))) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 2)))
    (hrej : (CODE_BASE + BitVec.ofNat 64 (4 * (idx + 1))) + BitVec.signExtend 64 off = CODE_BASE + 308#64)
    (heven : off.toNat % 2 = 0)
    (halignT : isAlignedPC ((CODE_BASE + BitVec.ofNat 64 (4 * (idx + 1))) + BitVec.signExtend 64 off) = true) :
    ∃ s', stepN 2 s = some s' ∧ s'.code = loadWords CODE_BASE canonicalUtf8Words ∧ s'.mem = s.mem ∧
      s'.cost = s.cost + { alu := 1, mem := 0, branch := 1, mulDiv := 0 } ∧
      (∀ r, r ≠ .x30 → s'.getReg r = s.getReg r) ∧
      ((128 ≤ w.toNat ∧ w.toNat ≤ 191 ∧ s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 2))) ∨
       (¬ (128 ≤ w.toNat ∧ w.toNat ≤ 191) ∧ s'.pc = CODE_BASE + 308#64)) := by
  obtain ⟨s1, hs1, hp1, hc1, hm1, hco1, hr1⟩ := mk_step_reg (by
    have hf : s.code s.pc = some (encode (.ADDI .x30 src 0xf80#12)) := by
      rw [hsc, hpc]; exact fetch_utf8 idx (.ADDI .x30 src 0xf80#12) hfetch1 (by omega)
    have hst := step_ADDI s .x30 src 0xf80#12 hf
    rw [hpc, hpc1, hsrc] at hst; exact hst) (by decide)
  rw [hsc] at hc1
  have hult : BitVec.ult (s1.getReg .x30) (s1.getReg .x15) = decide (128 ≤ w.toNat ∧ w.toNat ≤ 191) := by
    rw [hr1 .x30, hr1 .x15]; simp only [↓reduceIte, reduceCtorEq, hx15]
    exact cont_check_ult w hw
  by_cases hc : 128 ≤ w.toNat ∧ w.toNat ≤ 191
  · obtain ⟨s2, hs2, hp2, hc2, hm2, hco2, hr2⟩ := mk_step_pc (by
      have hf : s1.code s1.pc = some (encode (.BGEU .x30 .x15 off)) := by
        rw [hc1, hp1]; exact fetch_utf8 (idx + 1) (.BGEU .x30 .x15 off) hfetch2 (by omega)
      have hst := step_BGEU s1 .x30 .x15 off hf heven (fun _ => by rw [hp1]; exact halignT)
      rw [hult, hp1, hpc2] at hst; simp [hc] at hst; exact hst)
    rw [hc1] at hc2; rw [hm1] at hm2; rw [hco1] at hco2
    refine ⟨s2, by rw [stepN_cons 1 s s1 hs1, stepN_cons 0 s1 s2 hs2]; rfl,
      hc2, hm2, by rw [hco2]; cases s.cost; rfl,
      fun r hr => by rw [hr2 r, hr1 r]; simp [hr], Or.inl ⟨hc.1, hc.2, hp2⟩⟩
  · obtain ⟨s2, hs2, hp2, hc2, hm2, hco2, hr2⟩ := mk_step_pc (by
      have hf : s1.code s1.pc = some (encode (.BGEU .x30 .x15 off)) := by
        rw [hc1, hp1]; exact fetch_utf8 (idx + 1) (.BGEU .x30 .x15 off) hfetch2 (by omega)
      have hst := step_BGEU s1 .x30 .x15 off hf heven (fun _ => by rw [hp1]; exact halignT)
      rw [hult, hp1, hrej] at hst; simp [hc] at hst; exact hst)
    rw [hc1] at hc2; rw [hm1] at hm2; rw [hco1] at hco2
    refine ⟨s2, by rw [stepN_cons 1 s s1 hs1, stepN_cons 0 s1 s2 hs2]; rfl,
      hc2, hm2, by rw [hco2]; cases s.cost; rfl,
      fun r hr => by rw [hr2 r, hr1 r]; simp [hr], Or.inr ⟨hc, hp2⟩⟩

private theorem advance_step (s : MachineState) (baseIdx k : Nat) (kImm ptrImm : BitVec 12) (jOff : BitVec 21)
    (i sc : Nat) (hi : i + k < 2 ^ 64) (hptr : 8 * (i + k) < 2 ^ 64) (hscB : sc + 1 < 2 ^ 64)
    (hsc : s.code = loadWords CODE_BASE canonicalUtf8Words)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * baseIdx))
    (hx5 : s.getReg .x5 = BitVec.ofNat 64 i)
    (hx6 : s.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * i))
    (hx7 : s.getReg .x7 = BitVec.ofNat 64 sc)
    (hcase : (baseIdx = 8 ∧ k = 1 ∧ kImm = 1#12 ∧ ptrImm = 8#12 ∧ jOff = BitVec.ofNat 21 (2097152 - 24)) ∨
             (baseIdx = 21 ∧ k = 2 ∧ kImm = 2#12 ∧ ptrImm = 16#12 ∧ jOff = BitVec.ofNat 21 (2097152 - 76)) ∨
             (baseIdx = 43 ∧ k = 3 ∧ kImm = 3#12 ∧ ptrImm = 24#12 ∧ jOff = BitVec.ofNat 21 (2097152 - 164)) ∨
             (baseIdx = 68 ∧ k = 4 ∧ kImm = 4#12 ∧ ptrImm = 32#12 ∧ jOff = BitVec.ofNat 21 (2097152 - 264))) :
    ∃ s', stepN 4 s = some s' ∧ s'.pc = CODE_BASE + 20#64 ∧ s'.code = loadWords CODE_BASE canonicalUtf8Words ∧
      s'.mem = s.mem ∧ s'.cost = s.cost + { alu := 3, mem := 0, branch := 1, mulDiv := 0 } ∧
      s'.getReg .x5 = BitVec.ofNat 64 (i + k) ∧
      s'.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * (i + k)) ∧
      s'.getReg .x7 = BitVec.ofNat 64 (sc + 1) ∧
      (∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → s'.getReg r = s.getReg r) := by
  have hdata :
      canonicalUtf8Words[baseIdx]? = some (encode (.ADDI .x5 .x5 kImm)) ∧
      canonicalUtf8Words[baseIdx + 1]? = some (encode (.ADDI .x6 .x6 ptrImm)) ∧
      canonicalUtf8Words[baseIdx + 2]? = some (encode (.ADDI .x7 .x7 1#12)) ∧
      canonicalUtf8Words[baseIdx + 3]? = some (encode (.JAL .x0 jOff)) ∧
      BitVec.signExtend 64 kImm = BitVec.ofNat 64 k ∧
      BitVec.signExtend 64 ptrImm = BitVec.ofNat 64 (8 * k) ∧
      (CODE_BASE + BitVec.ofNat 64 (4 * baseIdx)) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (baseIdx + 1)) ∧
      (CODE_BASE + BitVec.ofNat 64 (4 * (baseIdx + 1))) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (baseIdx + 2)) ∧
      (CODE_BASE + BitVec.ofNat 64 (4 * (baseIdx + 2))) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (baseIdx + 3)) ∧
      (CODE_BASE + BitVec.ofNat 64 (4 * (baseIdx + 3))) + BitVec.signExtend 64 jOff = CODE_BASE + 20#64 ∧
      jOff.toNat % 2 = 0 ∧
      4 * (baseIdx + 3) < 2 ^ 64 := by
    rcases hcase with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
                      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;>
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide, by decide, by decide, by decide, by omega⟩
  obtain ⟨hf0, hf1, hf2, hf3, hkE, hpE, hp01, hp12, hp23, hjT, hjE, hbLt⟩ := hdata
  obtain ⟨s1, hs1, hp1, hc1, hm1, hco1, hr1⟩ := mk_step_reg (by
    have hf : s.code s.pc = some (encode (.ADDI .x5 .x5 kImm)) := by
      rw [hsc, hpc]; exact fetch_utf8 baseIdx (.ADDI .x5 .x5 kImm) hf0 (by omega)
    have hst := step_ADDI s .x5 .x5 kImm hf
    rw [hpc, hp01, hx5, ofNat_add_imm i k kImm hkE hi] at hst; exact hst) (by decide)
  rw [hsc] at hc1
  obtain ⟨s2, hs2, hp2, hc2, hm2, hco2, hr2⟩ := mk_step_reg (by
    have hf : s1.code s1.pc = some (encode (.ADDI .x6 .x6 ptrImm)) := by
      rw [hc1, hp1]; exact fetch_utf8 (baseIdx + 1) (.ADDI .x6 .x6 ptrImm) hf1 (by omega)
    have hx6_1 : s1.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * i) := by rw [hr1 .x6]; simp [hx6]
    have hst := step_ADDI s1 .x6 .x6 ptrImm hf
    rw [hp1, hp12, hx6_1, addr_add_imm IN_BASE (8 * i) (8 * k) ptrImm hpE (by omega),
        show 8 * i + 8 * k = 8 * (i + k) by omega] at hst
    exact hst) (by decide)
  rw [hc1] at hc2; rw [hm1] at hm2; rw [hco1] at hco2
  obtain ⟨s3, hs3, hp3, hc3, hm3, hco3, hr3⟩ := mk_step_reg (by
    have hf : s2.code s2.pc = some (encode (.ADDI .x7 .x7 1#12)) := by
      rw [hc2, hp2]; exact fetch_utf8 (baseIdx + 2) (.ADDI .x7 .x7 1#12) hf2 (by omega)
    have hx7_2 : s2.getReg .x7 = BitVec.ofNat 64 sc := by rw [hr2 .x7, hr1 .x7]; simp [hx7]
    have hst := step_ADDI s2 .x7 .x7 1#12 hf
    rw [hp2, hp23, hx7_2, ofNat_add_imm sc 1 1#12 rfl hscB] at hst; exact hst) (by decide)
  rw [hc2] at hc3; rw [hm2] at hm3; rw [hco2] at hco3
  obtain ⟨s4, hs4, hp4, hc4, hm4, hco4, hr4⟩ := mk_step_pc (by
    have hf : s3.code s3.pc = some (encode (.JAL .x0 jOff)) := by
      rw [hc3, hp3]; exact fetch_utf8 (baseIdx + 3) (.JAL .x0 jOff) hf3 (by omega)
    have hst := step_JAL s3 .x0 jOff hf hjE (by rw [hp3, hjT]; decide)
    simp only [MachineState.setReg_x0] at hst
    rw [hp3, hjT] at hst; exact hst)
  rw [hc3] at hc4; rw [hm3] at hm4; rw [hco3] at hco4
  refine ⟨s4,
    by rw [stepN_cons 3 s s1 hs1, stepN_cons 2 s1 s2 hs2, stepN_cons 1 s2 s3 hs3, stepN_cons 0 s3 s4 hs4]; rfl,
    hp4, hc4, hm4, by rw [hco4]; cases s.cost; rfl,
    by simp [hr4, hr3, hr2, hr1],
    by simp [hr4, hr3, hr2],
    by rw [hr4, hr3]; rfl,
    fun r h5 h6 h7 => by rw [hr4 r, hr3 r, hr2 r, hr1 r]; simp [h5, h6, h7]⟩


/-- Full `WrelaCore.Isa.Rv64` `OUT_BASE` correctness theorem for `canonical_utf8` (82 words):
    accepts iff `utf8ValidWords xs = some cnt`, writing `(0, cnt)` to `OUT_BASE[0..16)` and
    `(x10 = cnt, x11 = 0)`; rejects iff `utf8ValidWords xs = none`, writing `(1, 1)` to
    `OUT_BASE[0..16)` and `(x10 = 1, x11 = 1)`. -/
theorem canonical_utf8_rv64_correct (xs : List Word)
    (hLen : xs.length ≤ 1024) (hBytes : ∀ i (hi : i < xs.length), (xs[i]'hi).toNat ≤ 255)
    (entropyTape : Nat → Word) (seedOpstTape : Nat → SeedOpst) :
    let s0 := initPureStateAtFrame standardFrame canonicalUtf8Words
      { arrays := [xs], scalars := [] } entropyTape seedOpstTape
    ∃ st s', stepN st s0 = some s' ∧ s'.pc = HALT_ADDR ∧
      (∀ c, utf8ValidWords xs = some c →
        s'.getReg .x11 = 0#64 ∧ s'.getReg .x10 = BitVec.ofNat 64 c ∧
        readDword s'.mem OUT_BASE = 0#64 ∧
        readDword s'.mem (OUT_BASE + 8#64) = BitVec.ofNat 64 c) ∧
      (utf8ValidWords xs = none →
        s'.getReg .x11 = 1#64 ∧ s'.getReg .x10 = 1#64 ∧
        readDword s'.mem OUT_BASE = 1#64 ∧
        readDword s'.mem (OUT_BASE + 8#64) = 1#64) := by
  intro s0
  have hcode0 : s0.code = loadWords CODE_BASE canonicalUtf8Words := rfl
  have hpc0 : s0.pc = CODE_BASE := rfl
  have hcost0 : s0.cost = CostVec.zero := rfl
  have hmem0Eq : s0.mem = initMemWords IN_BASE xs := by
    simp [s0, initPureStateAtFrame, standardFrame]
  have hmem0 : ∀ i (hi : i < xs.length),
      readDword s0.mem (IN_BASE + BitVec.ofNat 64 (8 * i)) = xs[i]'hi := by
    intro i hi; rw [hmem0Eq]; exact readDword_initMemWords IN_BASE xs i hi (by omega)
  -- Prologue: 5 instructions (idx 0..4) -> loop at idx 5 (PC = CODE_BASE + 20)
  obtain ⟨s1, hs1, hp1, hc1, hm1, hco1, hr1⟩ := mk_step_reg (by
    have hf : s0.code s0.pc = some (encode (.ADDI .x5 .x0 0#12)) := by
      rw [hcode0, hpc0]; simpa using fetch_utf8 0 (.ADDI .x5 .x0 0#12) rfl (by decide)
    have hst := step_ADDI s0 .x5 .x0 0#12 hf
    rw [hpc0] at hst
    simpa [show s0.getReg .x0 + BitVec.signExtend 64 0#12 = 0#64 by simp] using hst) (by decide)
  rw [hcode0] at hc1; rw [hcost0] at hco1
  obtain ⟨s2, hs2, hp2, hc2, hm2, hco2, hr2⟩ := mk_step_reg (by
    have hf : s1.code s1.pc = some (encode (.ADDI .x6 .x10 0#12)) := by
      rw [hc1, hp1]; exact fetch_utf8 1 (.ADDI .x6 .x10 0#12) rfl (by decide)
    have hx10 : s1.getReg .x10 = IN_BASE := by simp [hr1]; rfl
    have hst := step_ADDI s1 .x6 .x10 0#12 hf
    rw [hp1, hx10, add_zero_imm] at hst
    simpa [show (CODE_BASE + 4#64) + 4#64 = CODE_BASE + 8#64 by decide] using hst) (by decide)
  rw [hc1] at hc2; rw [hm1] at hm2; rw [hco1] at hco2
  obtain ⟨s3, hs3, hp3, hc3, hm3, hco3, hr3⟩ := mk_step_reg (by
    have hf : s2.code s2.pc = some (encode (.ADDI .x7 .x0 0#12)) := by
      rw [hc2, hp2]; exact fetch_utf8 2 (.ADDI .x7 .x0 0#12) rfl (by decide)
    have hst := step_ADDI s2 .x7 .x0 0#12 hf
    rw [hp2] at hst
    simpa [show (CODE_BASE + 8#64) + 4#64 = CODE_BASE + 12#64 by decide,
           show s2.getReg .x0 + BitVec.signExtend 64 0#12 = 0#64 by simp] using hst) (by decide)
  rw [hc2] at hc3; rw [hm2] at hm3; rw [hco2] at hco3
  obtain ⟨s4, hs4, hp4, hc4, hm4, hco4, hr4⟩ := mk_step_reg (by
    have hf : s3.code s3.pc = some (encode (.ADDI .x15 .x0 64#12)) := by
      rw [hc3, hp3]; exact fetch_utf8 3 (.ADDI .x15 .x0 64#12) rfl (by decide)
    have hst := step_ADDI s3 .x15 .x0 64#12 hf
    rw [hp3] at hst
    simpa [show (CODE_BASE + 12#64) + 4#64 = CODE_BASE + 16#64 by decide,
           show s3.getReg .x0 + BitVec.signExtend 64 64#12 = 64#64 by simp] using hst) (by decide)
  rw [hc3] at hc4; rw [hm3] at hm4; rw [hco3] at hco4
  obtain ⟨s5, hs5, hp5, hc5, hm5, hco5, hr5⟩ := mk_step_reg (by
    have hf : s4.code s4.pc = some (encode (.ADDI .x28 .x0 128#12)) := by
      rw [hc4, hp4]; exact fetch_utf8 4 (.ADDI .x28 .x0 128#12) rfl (by decide)
    have hst := step_ADDI s4 .x28 .x0 128#12 hf
    rw [hp4] at hst
    simpa [show (CODE_BASE + 16#64) + 4#64 = CODE_BASE + 20#64 by decide,
           show s4.getReg .x0 + BitVec.signExtend 64 128#12 = 128#64 by simp] using hst) (by decide)
  rw [hc4] at hc5; rw [hm4] at hm5; rw [hco4] at hco5
  have hpro5 : stepN 5 s0 = some s5 := by
    rw [stepN_cons 4 s0 s1 hs1, stepN_cons 3 s1 s2 hs2, stepN_cons 2 s2 s3 hs3,
        stepN_cons 1 s3 s4 hs4, stepN_cons 0 s4 s5 hs5]; rfl
  have hc5eq : s5.cost = { alu := 5, mem := 0, branch := 0, mulDiv := 0 } := by rw [hco5]; rfl
  -- Two epilogues: accept (idx 72..76) and reject (idx 77..81)
  have hepiAcc : ∀ (s : MachineState) (sc : Nat),
      s.code = loadWords CODE_BASE canonicalUtf8Words → s.pc = CODE_BASE + 288#64 →
      s.getReg .x1 = HALT_ADDR → s.getReg .x16 = OUT_BASE → s.getReg .x7 = BitVec.ofNat 64 sc →
      ∃ s', stepN 5 s = some s' ∧ s'.pc = HALT_ADDR ∧
        s'.getReg .x10 = BitVec.ofNat 64 sc ∧ s'.getReg .x11 = 0#64 ∧
        readDword s'.mem OUT_BASE = 0#64 ∧ readDword s'.mem (OUT_BASE + 8#64) = BitVec.ofNat 64 sc := by
    intro s sc hsc hpc hx1 hx16 hx7
    obtain ⟨t1, ht1, hp1, hc1, hm1, _, hr1⟩ := mk_step_mem (by
      have hf : s.code s.pc = some (encode (.SD .x16 .x0 0#12)) := by
        rw [hsc, hpc]; exact fetch_utf8 72 (.SD .x16 .x0 0#12) rfl (by decide)
      have hv : isValidAlignedAddr (s.getReg .x16 + BitVec.signExtend 64 0#12) 8 = true := by
        rw [hx16, add_zero_imm]; exact outBase_valid_dword 0 (by decide) (by decide)
      have hst := step_SD s .x16 .x0 0#12 hf hv
      rw [hpc, hx16, add_zero_imm] at hst; simpa [show (CODE_BASE + 288#64) + 4#64 = CODE_BASE + 292#64 by decide] using hst)
    rw [hsc] at hc1
    obtain ⟨t2, ht2, hp2, hc2, hm2, _, hr2⟩ := mk_step_mem (by
      have hf : t1.code t1.pc = some (encode (.SD .x16 .x7 8#12)) := by
        rw [hc1, hp1]; exact fetch_utf8 73 (.SD .x16 .x7 8#12) rfl (by decide)
      have hv : isValidAlignedAddr (t1.getReg .x16 + BitVec.signExtend 64 8#12) 8 = true := by
        rw [hr1, hx16]; exact outBase_valid_dword 8 (by decide) (by decide)
      have hst := step_SD t1 .x16 .x7 8#12 hf hv
      rw [hp1, hr1, hr1, hx16, hx7] at hst; simpa [show (CODE_BASE + 292#64) + 4#64 = CODE_BASE + 296#64 by decide] using hst)
    rw [hc1] at hc2
    obtain ⟨t3, ht3, hp3, hc3, hm3, _, hr3⟩ := mk_step_reg (by
      have hf : t2.code t2.pc = some (encode (.ADDI .x10 .x7 0#12)) := by
        rw [hc2, hp2]; exact fetch_utf8 74 (.ADDI .x10 .x7 0#12) rfl (by decide)
      have hst := step_ADDI t2 .x10 .x7 0#12 hf
      rw [hp2, hr2, hr1, hx7, add_zero_imm] at hst
      simpa [show (CODE_BASE + 296#64) + 4#64 = CODE_BASE + 300#64 by decide] using hst) (by decide)
    rw [hc2] at hc3
    obtain ⟨t4, ht4, hp4, hc4, hm4, _, hr4⟩ := mk_step_reg (by
      have hf : t3.code t3.pc = some (encode (.ADDI .x11 .x0 0#12)) := by
        rw [hc3, hp3]; exact fetch_utf8 75 (.ADDI .x11 .x0 0#12) rfl (by decide)
      have hst := step_ADDI t3 .x11 .x0 0#12 hf
      rw [hp3] at hst
      simpa [show (CODE_BASE + 300#64) + 4#64 = CODE_BASE + 304#64 by decide,
             show t3.getReg .x0 + BitVec.signExtend 64 0#12 = 0#64 by simp] using hst) (by decide)
    rw [hc3] at hc4
    obtain ⟨t5, ht5, hp5, _, hm5, _, hr5⟩ := mk_step_ret (by
      have hf : t4.code t4.pc = some (encode (.JALR .x0 .x1 0#12)) := by
        rw [hc4, hp4]; exact fetch_utf8 76 (.JALR .x0 .x1 0#12) rfl (by decide)
      have hx1_4 : t4.getReg .x1 = HALT_ADDR := by simp [hr4, hr3, hr2, hr1, hx1]
      have hst := step_JALR t4 .x0 .x1 0#12 hf (by rw [hx1_4]; decide)
      rw [hx1_4] at hst
      simpa [show (HALT_ADDR + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64 = HALT_ADDR by decide] using hst)
    refine ⟨t5,
      by rw [stepN_cons 4 s t1 ht1, stepN_cons 3 t1 t2 ht2, stepN_cons 2 t2 t3 ht3,
             stepN_cons 1 t3 t4 ht4, stepN_cons 0 t4 t5 ht5]; rfl,
      hp5, by rw [hr5, hr4]; simp [hr3], by rw [hr5, hr4]; rfl,
      by rw [hm5, hm4, hm3, hm2]
         have h0 := readDword_outBase_after_write_outBase_ne t1.mem 0 8 (BitVec.ofNat 64 sc) (by decide) (by decide) (by decide) (by decide) (by decide)
         simp only [BitVec.add_zero] at h0
         rw [h0, hm1, readDword_writeDword_same],
      by rw [hm5, hm4, hm3, hm2, readDword_writeDword_same]⟩
  have hepiRej : ∀ (s : MachineState),
      s.code = loadWords CODE_BASE canonicalUtf8Words → s.pc = CODE_BASE + 308#64 →
      s.getReg .x1 = HALT_ADDR → s.getReg .x16 = OUT_BASE →
      ∃ s', stepN 5 s = some s' ∧ s'.pc = HALT_ADDR ∧
        s'.getReg .x10 = 1#64 ∧ s'.getReg .x11 = 1#64 ∧
        readDword s'.mem OUT_BASE = 1#64 ∧ readDword s'.mem (OUT_BASE + 8#64) = 1#64 := by
    intro s hsc hpc hx1 hx16
    obtain ⟨t1, ht1, hp1, hc1, _, _, hr1⟩ := mk_step_reg (by
      have hf : s.code s.pc = some (encode (.ADDI .x10 .x0 1#12)) := by
        rw [hsc, hpc]; exact fetch_utf8 77 (.ADDI .x10 .x0 1#12) rfl (by decide)
      have hst := step_ADDI s .x10 .x0 1#12 hf
      rw [hpc] at hst
      simpa [show (CODE_BASE + 308#64) + 4#64 = CODE_BASE + 312#64 by decide,
             show s.getReg .x0 + BitVec.signExtend 64 1#12 = 1#64 by simp] using hst) (by decide)
    rw [hsc] at hc1
    obtain ⟨t2, ht2, hp2, hc2, _, _, hr2⟩ := mk_step_reg (by
      have hf : t1.code t1.pc = some (encode (.ADDI .x11 .x0 1#12)) := by
        rw [hc1, hp1]; exact fetch_utf8 78 (.ADDI .x11 .x0 1#12) rfl (by decide)
      have hst := step_ADDI t1 .x11 .x0 1#12 hf
      rw [hp1] at hst
      simpa [show (CODE_BASE + 312#64) + 4#64 = CODE_BASE + 316#64 by decide,
             show t1.getReg .x0 + BitVec.signExtend 64 1#12 = 1#64 by simp] using hst) (by decide)
    rw [hc1] at hc2
    obtain ⟨t3, ht3, hp3, hc3, hm3, _, hr3⟩ := mk_step_mem (by
      have hf : t2.code t2.pc = some (encode (.SD .x16 .x11 0#12)) := by
        rw [hc2, hp2]; exact fetch_utf8 79 (.SD .x16 .x11 0#12) rfl (by decide)
      have hx16_2 : t2.getReg .x16 = OUT_BASE := by simp [hr2, hr1, hx16]
      have hx11_2 : t2.getReg .x11 = 1#64 := by rw [hr2]; rfl
      have hv : isValidAlignedAddr (t2.getReg .x16 + BitVec.signExtend 64 0#12) 8 = true := by
        rw [hx16_2, add_zero_imm]; exact outBase_valid_dword 0 (by decide) (by decide)
      have hst := step_SD t2 .x16 .x11 0#12 hf hv
      rw [hp2, hx16_2, hx11_2, add_zero_imm] at hst; simpa [show (CODE_BASE + 316#64) + 4#64 = CODE_BASE + 320#64 by decide] using hst)
    rw [hc2] at hc3
    obtain ⟨t4, ht4, hp4, hc4, hm4, _, hr4⟩ := mk_step_mem (by
      have hf : t3.code t3.pc = some (encode (.SD .x16 .x10 8#12)) := by
        rw [hc3, hp3]; exact fetch_utf8 80 (.SD .x16 .x10 8#12) rfl (by decide)
      have hx16_3 : t3.getReg .x16 = OUT_BASE := by simp [hr3, hr2, hr1, hx16]
      have hx10_3 : t3.getReg .x10 = 1#64 := by simp [hr3, hr2, hr1]
      have hv : isValidAlignedAddr (t3.getReg .x16 + BitVec.signExtend 64 8#12) 8 = true := by
        rw [hx16_3]; exact outBase_valid_dword 8 (by decide) (by decide)
      have hst := step_SD t3 .x16 .x10 8#12 hf hv
      rw [hp3, hx16_3, hx10_3] at hst; simpa [show (CODE_BASE + 320#64) + 4#64 = CODE_BASE + 324#64 by decide] using hst)
    rw [hc3] at hc4
    obtain ⟨t5, ht5, hp5, _, hm5, _, hr5⟩ := mk_step_ret (by
      have hf : t4.code t4.pc = some (encode (.JALR .x0 .x1 0#12)) := by
        rw [hc4, hp4]; exact fetch_utf8 81 (.JALR .x0 .x1 0#12) rfl (by decide)
      have hx1_4 : t4.getReg .x1 = HALT_ADDR := by simp [hr4, hr3, hr2, hr1, hx1]
      have hst := step_JALR t4 .x0 .x1 0#12 hf (by rw [hx1_4]; decide)
      rw [hx1_4] at hst
      simpa [show (HALT_ADDR + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64 = HALT_ADDR by decide] using hst)
    refine ⟨t5,
      by rw [stepN_cons 4 s t1 ht1, stepN_cons 3 t1 t2 ht2, stepN_cons 2 t2 t3 ht3,
             stepN_cons 1 t3 t4 ht4, stepN_cons 0 t4 t5 ht5]; rfl,
      hp5, by simp [hr5, hr4, hr3, hr2, hr1], by simp [hr5, hr4, hr3, hr2],
      by rw [hm5, hm4]
         have h0 := readDword_outBase_after_write_outBase_ne t3.mem 0 8 1#64 (by decide) (by decide) (by decide) (by decide) (by decide)
         simp only [BitVec.add_zero] at h0
         rw [h0, hm3, readDword_writeDword_same],
      by rw [hm5, hm4, readDword_writeDword_same]⟩
  have hloop : ∀ (rem : Nat) (s : MachineState) (i sc : Nat),
      i + rem = xs.length → sc ≤ i →
      s.code = loadWords CODE_BASE canonicalUtf8Words →
      s.pc = CODE_BASE + 20#64 →
      s.getReg .x1 = HALT_ADDR →
      s.getReg .x5 = BitVec.ofNat 64 i →
      s.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * i) →
      s.getReg .x7 = BitVec.ofNat 64 sc →
      s.getReg .x11 = BitVec.ofNat 64 xs.length →
      s.getReg .x15 = 64#64 →
      s.getReg .x16 = OUT_BASE →
      s.getReg .x28 = 128#64 →
      s.mem = s0.mem →
      ∃ steps s', stepN steps s = some s' ∧
        s'.code = loadWords CODE_BASE canonicalUtf8Words ∧
        s'.getReg .x1 = HALT_ADDR ∧ s'.getReg .x16 = OUT_BASE ∧
        s'.cost.le (s.cost + { alu := 12 * rem + 14, mem := rem, branch := 10 * rem + 14, mulDiv := 0 }) ∧
        ((∃ c, utf8ScanAux xs rem i = some c ∧ s'.pc = CODE_BASE + 288#64 ∧
               s'.getReg .x7 = BitVec.ofNat 64 (sc + c)) ∨
         (utf8ScanAux xs rem i = none ∧ s'.pc = CODE_BASE + 308#64)) := by
    intro rem
    induction rem using Nat.strongRecOn with
    | ind rem ih =>
      intro s i sc hsum hscLe hcode hpc hx1 hx5 hx6 hx7 hx11 hx15 hx16 hx28 hmem
      cases rem with
      | zero =>
        have hiEq : i = xs.length := by omega
        have hultF : BitVec.ult (s.getReg .x5) (s.getReg .x11) = false := by
          rw [hx5, hx11, hiEq]; simp [BitVec.ult]
        obtain ⟨t1, ht1, hp1, hc1, _, hco1, hr1⟩ := mk_step_pc (by
          have hf : s.code s.pc = some (encode (.BGEU .x5 .x11 268#13)) := by
            rw [hcode, hpc]; exact fetch_utf8 5 (.BGEU .x5 .x11 268#13) rfl (by decide)
          have hst := step_BGEU s .x5 .x11 268#13 hf rfl (fun _ => by rw [hpc]; decide)
          rw [hultF, hpc] at hst
          simpa [show (CODE_BASE + 20#64) + BitVec.signExtend 64 268#13 = CODE_BASE + 288#64 by decide] using hst)
        rw [hcode] at hc1
        refine ⟨1, t1, by rw [stepN_cons 0 s t1 ht1]; rfl, hc1,
          by rw [hr1]; exact hx1, by rw [hr1]; exact hx16,
          by rw [hco1]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
          Or.inl ⟨0, by simp [utf8ScanAux], hp1, by rw [hr1, hx7]; simp⟩⟩
      | succ rem' =>
        have hiLt : i < xs.length := by omega
        have hb0Le : (xs[i]'hiLt).toNat ≤ 255 := hBytes i hiLt
        have hb0Eq : getByte xs i = (xs[i]'hiLt).toNat := by simp [getByte, List.getElem?_eq_getElem hiLt]
        -- Inst 5: BGEU x5 x11 268 NOT taken
        have hult5 : BitVec.ult (s.getReg .x5) (s.getReg .x11) = true := by
          rw [hx5, hx11, ult_ofNat i xs.length (by omega) (by omega)]
          exact decide_eq_true hiLt
        obtain ⟨t1, ht1, hp1, hc1, hm1, hco1, hr1⟩ := mk_step_pc (by
          have hf : s.code s.pc = some (encode (.BGEU .x5 .x11 268#13)) := by
            rw [hcode, hpc]; exact fetch_utf8 5 (.BGEU .x5 .x11 268#13) rfl (by decide)
          have hst := step_BGEU s .x5 .x11 268#13 hf rfl (fun _ => by rw [hpc]; decide)
          rw [hult5, hpc] at hst
          simpa [show (CODE_BASE + 20#64) + 4#64 = CODE_BASE + 24#64 by decide] using hst)
        rw [hcode] at hc1; rw [hmem] at hm1
        -- Inst 6: LD x8, 0(x6)
        obtain ⟨t2, ht2, hp2, hc2, hm2, hco2, hr2⟩ := mk_step_reg (by
          have hf : t1.code t1.pc = some (encode (.LD .x8 .x6 0#12)) := by
            rw [hc1, hp1]; exact fetch_utf8 6 (.LD .x8 .x6 0#12) rfl (by decide)
          have hx6_1 : t1.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * i) := by rw [hr1]; exact hx6
          have hv : isValidAlignedAddr (t1.getReg .x6 + BitVec.signExtend 64 0#12) 8 = true := by
            rw [hx6_1, add_zero_imm]; exact inBase_valid_dword i (by omega)
          have hst := step_LD t1 .x8 .x6 0#12 hf hv
          rw [hp1, hx6_1, add_zero_imm, hm1, hmem0 i hiLt] at hst
          simpa [show (CODE_BASE + 24#64) + 4#64 = CODE_BASE + 28#64 by decide] using hst) (by decide)
        rw [hc1] at hc2; rw [hm1] at hm2; rw [hco1] at hco2
        -- Inst 7: BGEU x8 x28 20 (-> idx 12 if b0 >= 128)
        have hult7 : BitVec.ult (t2.getReg .x8) (t2.getReg .x28) = decide (getByte xs i ≤ 127) := by
          rw [hr2 .x8, hr2 .x28]; simp only [↓reduceIte, reduceCtorEq, hr1, hx28]
          have h128 : (128#64 : Word) = BitVec.ofNat 64 128 := rfl
          rw [h128, ult_word_imm _ 128 (by decide), hb0Eq]
          by_cases h : (xs[i]'hiLt).toNat ≤ 127 <;> simp [h] <;> omega
        by_cases h1 : getByte xs i ≤ 127
        · -- 1-byte ASCII path (idx 7 -> 8..11 -> loop)
          obtain ⟨t3, ht3, hp3, hc3, hm3, hco3, hr3⟩ := mk_step_pc (by
            have hf : t2.code t2.pc = some (encode (.BGEU .x8 .x28 20#13)) := by
              rw [hc2, hp2]; exact fetch_utf8 7 (.BGEU .x8 .x28 20#13) rfl (by decide)
            have hst := step_BGEU t2 .x8 .x28 20#13 hf rfl (fun _ => by rw [hp2]; decide)
            rw [hult7, hp2] at hst; simp [h1] at hst
            simpa [show (CODE_BASE + 28#64) + 4#64 = CODE_BASE + 32#64 by decide] using hst)
          rw [hc2] at hc3; rw [hm2] at hm3; rw [hco2] at hco3
          obtain ⟨tA, htA, hpA, hcA, hmA, hcoA, hx5A, hx6A, hx7A, hrA⟩ :=
            advance_step t3 8 1 1#12 8#12 (BitVec.ofNat 21 (2097152 - 24)) i sc (by omega) (by omega) (by omega)
              hc3 hp3 (by simp [hr3, hr2, hr1, hx5]) (by simp [hr3, hr2, hr1, hx6])
              (by simp [hr3, hr2, hr1, hx7]) (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩)
          obtain ⟨stR, sR, hsR, hcR, hx1R, hx16R, hcoR, hresR⟩ :=
            ih rem' (by omega) tA (i + 1) (sc + 1) (by omega) (by omega) hcA hpA
              (by rw [hrA .x1 (by decide) (by decide) (by decide)]; simp [hr3, hr2, hr1, hx1])
              hx5A hx6A hx7A
              (by rw [hrA .x11 (by decide) (by decide) (by decide)]; simp [hr3, hr2, hr1, hx11])
              (by rw [hrA .x15 (by decide) (by decide) (by decide)]; simp [hr3, hr2, hr1, hx15])
              (by rw [hrA .x16 (by decide) (by decide) (by decide)]; simp [hr3, hr2, hr1, hx16])
              (by rw [hrA .x28 (by decide) (by decide) (by decide)]; simp [hr3, hr2, hr1, hx28])
              (by rw [hmA]; exact hm3)
          refine ⟨3 + 4 + stR, sR,
            stepN_trans (stepN_trans (by rw [stepN_cons 2 s t1 ht1, stepN_cons 1 t1 t2 ht2, stepN_cons 0 t2 t3 ht3]; rfl) htA) hsR,
            hcR, hx1R, hx16R, ?_, ?_⟩
          · refine ⟨?_, ?_, ?_, ?_⟩
            · have := hcoR.1; rw [hcoA, hco3] at this; simp at this ⊢; omega
            · have := hcoR.2.1; rw [hcoA, hco3] at this; simp at this ⊢; omega
            · have := hcoR.2.2.1; rw [hcoA, hco3] at this; simp at this ⊢; omega
            · have := hcoR.2.2.2; rw [hcoA, hco3] at this; simp at this ⊢; omega
          · unfold utf8ScanAux
            have hng : ¬ (i ≥ xs.length) := by omega
            simp only [hng, h1, ↓reduceIte]
            rcases hresR with ⟨c', hc', hpR, hx7R⟩ | ⟨hnone, hpR⟩
            · left; refine ⟨c' + 1, by rw [hc']; rfl, hpR, ?_⟩
              rw [hx7R]; congr 1; omega
            · right; exact ⟨by rw [hnone]; rfl, hpR⟩
        · -- Non-ASCII: BGEU idx 7 TAKEN -> idx 12 (PC = CODE_BASE + 48)
          obtain ⟨t3, ht3, hp3, hc3, hm3, hco3, hr3⟩ := mk_step_pc (by
            have hf : t2.code t2.pc = some (encode (.BGEU .x8 .x28 20#13)) := by
              rw [hc2, hp2]; exact fetch_utf8 7 (.BGEU .x8 .x28 20#13) rfl (by decide)
            have hst := step_BGEU t2 .x8 .x28 20#13 hf rfl (fun _ => by rw [hp2]; decide)
            rw [hult7, hp2] at hst; simp [h1] at hst
            simpa [show (CODE_BASE + 28#64) + BitVec.signExtend 64 20#13 = CODE_BASE + 48#64 by decide] using hst)
          rw [hc2] at hc3; rw [hm2] at hm3; rw [hco2] at hco3
          -- Inst 12: ADDI x30, x0, 194
          obtain ⟨t4, ht4, hp4, hc4, hm4, hco4, hr4⟩ := mk_step_reg (by
            have hf : t3.code t3.pc = some (encode (.ADDI .x30 .x0 194#12)) := by
              rw [hc3, hp3]; exact fetch_utf8 12 (.ADDI .x30 .x0 194#12) rfl (by decide)
            have hst := step_ADDI t3 .x30 .x0 194#12 hf
            rw [hp3] at hst
            simpa [show (CODE_BASE + 48#64) + 4#64 = CODE_BASE + 52#64 by decide,
                   show t3.getReg .x0 + BitVec.signExtend 64 194#12 = 194#64 by simp] using hst) (by decide)
          rw [hc3] at hc4; rw [hm3] at hm4; rw [hco3] at hco4
          -- Inst 13: BLTU x8, x30, 256 (-> idx 77 reject if b0 <= 193)
          have hult13 : BitVec.ult (t4.getReg .x8) (t4.getReg .x30) = decide (getByte xs i ≤ 193) := by
            rw [hr4 .x8, hr4 .x30]; simp only [reduceCtorEq, ↓reduceIte, hr3, hr2]
            have h194 : (194#64 : Word) = BitVec.ofNat 64 194 := rfl
            rw [h194, ult_word_imm _ 194 (by decide), hb0Eq]
            by_cases h : (xs[i]'hiLt).toNat ≤ 193 <;> simp [h] <;> omega
          by_cases h2 : getByte xs i ≤ 193
          · obtain ⟨t5, ht5, hp5, hc5, _, hco5, hr5⟩ := mk_step_pc (by
              have hf : t4.code t4.pc = some (encode (.BLTU .x8 .x30 256#13)) := by
                rw [hc4, hp4]; exact fetch_utf8 13 (.BLTU .x8 .x30 256#13) rfl (by decide)
              have hst := step_BLTU t4 .x8 .x30 256#13 hf rfl (fun _ => by rw [hp4]; decide)
              rw [hult13, hp4] at hst; simp [h2] at hst
              simpa [show (CODE_BASE + 52#64) + BitVec.signExtend 64 256#13 = CODE_BASE + 308#64 by decide] using hst)
            rw [hc4] at hc5; rw [hco4] at hco5
            refine ⟨5, t5,
              by rw [stepN_cons 4 s t1 ht1, stepN_cons 3 t1 t2 ht2, stepN_cons 2 t2 t3 ht3,
                     stepN_cons 1 t3 t4 ht4, stepN_cons 0 t4 t5 ht5]; rfl,
              hc5, by simp [hr5, hr4, hr3, hr2, hr1, hx1], by simp [hr5, hr4, hr3, hr2, hr1, hx16],
              by rw [hco5]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
              Or.inr ⟨by unfold utf8ScanAux; (have hng : ¬ (i ≥ xs.length) := by omega); simp [hng, h1, h2], hp5⟩⟩
          · obtain ⟨t5, ht5, hp5, hc5, hm5, hco5, hr5⟩ := mk_step_pc (by
              have hf : t4.code t4.pc = some (encode (.BLTU .x8 .x30 256#13)) := by
                rw [hc4, hp4]; exact fetch_utf8 13 (.BLTU .x8 .x30 256#13) rfl (by decide)
              have hst := step_BLTU t4 .x8 .x30 256#13 hf rfl (fun _ => by rw [hp4]; decide)
              rw [hult13, hp4] at hst; simp [h2] at hst
              simpa [show (CODE_BASE + 52#64) + 4#64 = CODE_BASE + 56#64 by decide] using hst)
            rw [hc4] at hc5; rw [hm4] at hm5; rw [hco4] at hco5
            -- Inst 14: ADDI x30, x0, 224
            obtain ⟨t6, ht6, hp6, hc6, hm6, hco6, hr6⟩ := mk_step_reg (by
              have hf : t5.code t5.pc = some (encode (.ADDI .x30 .x0 224#12)) := by
                rw [hc5, hp5]; exact fetch_utf8 14 (.ADDI .x30 .x0 224#12) rfl (by decide)
              have hst := step_ADDI t5 .x30 .x0 224#12 hf
              rw [hp5] at hst
              simpa [show (CODE_BASE + 56#64) + 4#64 = CODE_BASE + 60#64 by decide,
                     show t5.getReg .x0 + BitVec.signExtend 64 224#12 = 224#64 by simp] using hst) (by decide)
            rw [hc5] at hc6; rw [hm5] at hm6; rw [hco5] at hco6
            have hst6 : stepN 6 s = some t6 := by
              rw [stepN_cons 5 s t1 ht1, stepN_cons 4 t1 t2 ht2, stepN_cons 3 t2 t3 ht3,
                  stepN_cons 2 t3 t4 ht4, stepN_cons 1 t4 t5 ht5, stepN_cons 0 t5 t6 ht6]; rfl
            -- Inst 15: BGEU x8, x30, 40 (-> idx 25 if b0 >= 224)
            have hult15 : BitVec.ult (t6.getReg .x8) (t6.getReg .x30) = decide (getByte xs i ≤ 223) := by
              rw [hr6 .x8, hr6 .x30]; simp only [reduceCtorEq, ↓reduceIte, hr5, hr4, hr3, hr2]
              have h224 : (224#64 : Word) = BitVec.ofNat 64 224 := rfl
              rw [h224, ult_word_imm _ 224 (by decide), hb0Eq]
              by_cases h : (xs[i]'hiLt).toNat ≤ 223 <;> simp [h] <;> omega
            by_cases h3 : getByte xs i ≤ 223
            · -- 2-byte path (idx 15 -> 16..24)
              obtain ⟨t7, ht7, hp7, hc7, hm7, hco7, hr7⟩ := mk_step_pc (by
                have hf : t6.code t6.pc = some (encode (.BGEU .x8 .x30 40#13)) := by
                  rw [hc6, hp6]; exact fetch_utf8 15 (.BGEU .x8 .x30 40#13) rfl (by decide)
                have hst := step_BGEU t6 .x8 .x30 40#13 hf rfl (fun _ => by rw [hp6]; decide)
                rw [hult15, hp6] at hst; simp [h3] at hst
                simpa [show (CODE_BASE + 60#64) + 4#64 = CODE_BASE + 64#64 by decide] using hst)
              rw [hc6] at hc7; rw [hm6] at hm7; rw [hco6] at hco7
              -- Inst 16: ADDI x31, x5, 1
              obtain ⟨t8, ht8, hp8, hc8, hm8, hco8, hr8⟩ := mk_step_reg (by
                have hf : t7.code t7.pc = some (encode (.ADDI .x31 .x5 1#12)) := by
                  rw [hc7, hp7]; exact fetch_utf8 16 (.ADDI .x31 .x5 1#12) rfl (by decide)
                have hx5_7 : t7.getReg .x5 = BitVec.ofNat 64 i := by simp [hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx5]
                have hst := step_ADDI t7 .x31 .x5 1#12 hf
                rw [hp7, hx5_7, ofNat_add_imm i 1 1#12 rfl (by omega)] at hst
                simpa [show (CODE_BASE + 64#64) + 4#64 = CODE_BASE + 68#64 by decide] using hst) (by decide)
              rw [hc7] at hc8; rw [hm7] at hm8; rw [hco7] at hco8
              have hult17 : BitVec.ult (t8.getReg .x31) (t8.getReg .x11) = decide (i + 1 < xs.length) := by
                rw [hr8 .x31, hr8 .x11]; simp only [↓reduceIte, reduceCtorEq, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx11]
                exact ult_ofNat (i + 1) xs.length (by omega) (by omega)
              by_cases hlt1 : i + 1 < xs.length
              · obtain ⟨t9, ht9, hp9, hc9, hm9, hco9, hr9⟩ := mk_step_pc (by
                  have hf : t8.code t8.pc = some (encode (.BGEU .x31 .x11 240#13)) := by
                    rw [hc8, hp8]; exact fetch_utf8 17 (.BGEU .x31 .x11 240#13) rfl (by decide)
                  have hst := step_BGEU t8 .x31 .x11 240#13 hf rfl (fun _ => by rw [hp8]; decide)
                  rw [hult17, hp8] at hst; simp [hlt1] at hst
                  simpa [show (CODE_BASE + 68#64) + 4#64 = CODE_BASE + 72#64 by decide] using hst)
                rw [hc8] at hc9; rw [hm8] at hm9; rw [hco8] at hco9
                -- Inst 18: LD x9, 8(x6)
                obtain ⟨t10, ht10, hp10, hc10, hm10, hco10, hr10⟩ := mk_step_reg (by
                  have hf : t9.code t9.pc = some (encode (.LD .x9 .x6 8#12)) := by
                    rw [hc9, hp9]; exact fetch_utf8 18 (.LD .x9 .x6 8#12) rfl (by decide)
                  have hx6_9 : t9.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * i) := by
                    simp [hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx6]
                  have had : t9.getReg .x6 + BitVec.signExtend 64 8#12 = IN_BASE + BitVec.ofNat 64 (8 * (i + 1)) := by
                    rw [hx6_9, addr_add_imm IN_BASE (8 * i) 8 8#12 rfl (by omega), show 8 * i + 8 = 8 * (i + 1) by omega]
                  have hv : isValidAlignedAddr (t9.getReg .x6 + BitVec.signExtend 64 8#12) 8 = true := by
                    rw [had]; exact inBase_valid_dword (i + 1) (by omega)
                  have hst := step_LD t9 .x9 .x6 8#12 hf hv
                  rw [hp9, had, hm9, hmem0 (i + 1) hlt1] at hst
                  simpa [show (CODE_BASE + 72#64) + 4#64 = CODE_BASE + 76#64 by decide] using hst) (by decide)
                rw [hc9] at hc10; rw [hm9] at hm10; rw [hco9] at hco10
                have hst10 : stepN 10 s = some t10 :=
                  stepN_trans hst6 (by rw [stepN_cons 3 t6 t7 ht7, stepN_cons 2 t7 t8 ht8, stepN_cons 1 t8 t9 ht9, stepN_cons 0 t9 t10 ht10]; rfl)
                -- Inst 19..20: cont check on x9
                have hb1Eq : getByte xs (i + 1) = (xs[i + 1]'hlt1).toNat := by simp [getByte, List.getElem?_eq_getElem hlt1]
                obtain ⟨tC, htC, hcC, hmC, hcoC, hrC, hresC⟩ :=
                  cont_step t10 19 .x9 228#13 (xs[i + 1]'hlt1) hc10 hp10
                    (by rw [hr10 .x9]; rfl) (hBytes (i + 1) hlt1)
                    (by simp [hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx15])
                    rfl rfl (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
                rcases hresC with ⟨hc1lo, hc1hi, hpC⟩ | ⟨hnc1, hpC⟩
                · -- Valid 2-byte sequence! Advance by 2
                  obtain ⟨tA, htA, hpA, hcA, hmA, hcoA, hx5A, hx6A, hx7A, hrA⟩ :=
                    advance_step tC 21 2 2#12 16#12 (BitVec.ofNat 21 (2097152 - 76)) i sc (by omega) (by omega) (by omega)
                      hcC hpC
                      (by rw [hrC .x5 (by decide)]; simp [hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx5])
                      (by rw [hrC .x6 (by decide)]; simp [hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx6])
                      (by rw [hrC .x7 (by decide)]; simp [hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx7])
                      (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩))
                  obtain ⟨stR, sR, hsR, hcR, hx1R, hx16R, hcoR, hresR⟩ :=
                    ih (rem' - 1) (by omega) tA (i + 2) (sc + 1) (by omega) (by omega) hcA hpA
                      (by rw [hrA .x1 (by decide) (by decide) (by decide), hrC .x1 (by decide)]; simp [hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx1])
                      hx5A hx6A hx7A
                      (by rw [hrA .x11 (by decide) (by decide) (by decide), hrC .x11 (by decide)]; simp [hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx11])
                      (by rw [hrA .x15 (by decide) (by decide) (by decide), hrC .x15 (by decide)]; simp [hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx15])
                      (by rw [hrA .x16 (by decide) (by decide) (by decide), hrC .x16 (by decide)]; simp [hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx16])
                      (by rw [hrA .x28 (by decide) (by decide) (by decide), hrC .x28 (by decide)]; simp [hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx28])
                      (by rw [hmA, hmC]; exact hm10)
                  refine ⟨10 + 2 + 4 + stR, sR, stepN_trans (stepN_trans (stepN_trans hst10 htC) htA) hsR,
                    hcR, hx1R, hx16R, ?_, ?_⟩
                  · refine ⟨?_, ?_, ?_, ?_⟩
                    · have := hcoR.1; rw [hcoA, hcoC, hco10] at this; simp at this ⊢; omega
                    · have := hcoR.2.1; rw [hcoA, hcoC, hco10] at this; simp at this ⊢; omega
                    · have := hcoR.2.2.1; rw [hcoA, hcoC, hco10] at this; simp at this ⊢; omega
                    · have := hcoR.2.2.2; rw [hcoA, hcoC, hco10] at this; simp at this ⊢; omega
                  · unfold utf8ScanAux
                    have hng : ¬ (i ≥ xs.length) := by omega
                    have hok : i + 1 < xs.length ∧ 128 ≤ getByte xs (i + 1) ∧ getByte xs (i + 1) ≤ 191 := by
                      rw [hb1Eq]; exact ⟨hlt1, hc1lo, hc1hi⟩
                    simp only [hng, h1, h2, h3, hok, ↓reduceIte]
                    rcases hresR with ⟨c', hc', hpR, hx7R⟩ | ⟨hnone, hpR⟩
                    · left; refine ⟨c' + 1, by rw [hc']; rfl, hpR, ?_⟩
                      rw [hx7R]; congr 1; omega
                    · right; exact ⟨by rw [hnone]; rfl, hpR⟩
                · -- Invalid continuation in 2-byte -> reject
                  refine ⟨10 + 2, tC, stepN_trans hst10 htC, hcC,
                    by rw [hrC .x1 (by decide)]; simp [hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx1],
                    by rw [hrC .x16 (by decide)]; simp [hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx16],
                    by rw [hcoC, hco10]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
                    Or.inr ⟨by
                      unfold utf8ScanAux
                      have hng : ¬ (i ≥ xs.length) := by omega
                      have hbad : ¬ (i + 1 < xs.length ∧ 128 ≤ getByte xs (i + 1) ∧ getByte xs (i + 1) ≤ 191) := by
                        rw [hb1Eq]; intro ⟨_, a, b⟩; exact hnc1 ⟨a, b⟩
                      simp [hng, h1, h2, h3, hbad], hpC⟩⟩
              · -- Truncated 2-byte -> reject
                obtain ⟨t9, ht9, hp9, hc9, _, hco9, hr9⟩ := mk_step_pc (by
                  have hf : t8.code t8.pc = some (encode (.BGEU .x31 .x11 240#13)) := by
                    rw [hc8, hp8]; exact fetch_utf8 17 (.BGEU .x31 .x11 240#13) rfl (by decide)
                  have hst := step_BGEU t8 .x31 .x11 240#13 hf rfl (fun _ => by rw [hp8]; decide)
                  rw [hult17, hp8] at hst; simp [hlt1] at hst
                  simpa [show (CODE_BASE + 68#64) + BitVec.signExtend 64 240#13 = CODE_BASE + 308#64 by decide] using hst)
                rw [hc8] at hc9; rw [hco8] at hco9
                refine ⟨6 + 3, t9,
                  stepN_trans hst6 (by rw [stepN_cons 2 t6 t7 ht7, stepN_cons 1 t7 t8 ht8, stepN_cons 0 t8 t9 ht9]; rfl),
                  hc9, by simp [hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx1],
                  by simp [hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx16],
                  by rw [hco9]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
                  Or.inr ⟨by unfold utf8ScanAux; (have hng : ¬ (i ≥ xs.length) := by omega); simp [hng, h1, h2, h3, hlt1], hp9⟩⟩
            · -- b0 >= 224: BGEU idx 15 TAKEN -> idx 25 (PC = CODE_BASE + 100)
              obtain ⟨t7, ht7, hp7, hc7, hm7, hco7, hr7⟩ := mk_step_pc (by
                have hf : t6.code t6.pc = some (encode (.BGEU .x8 .x30 40#13)) := by
                  rw [hc6, hp6]; exact fetch_utf8 15 (.BGEU .x8 .x30 40#13) rfl (by decide)
                have hst := step_BGEU t6 .x8 .x30 40#13 hf rfl (fun _ => by rw [hp6]; decide)
                rw [hult15, hp6] at hst; simp [h3] at hst
                simpa [show (CODE_BASE + 60#64) + BitVec.signExtend 64 40#13 = CODE_BASE + 100#64 by decide] using hst)
              rw [hc6] at hc7; rw [hm6] at hm7; rw [hco6] at hco7
              -- Inst 25: ADDI x30, x0, 240
              obtain ⟨t8, ht8, hp8, hc8, hm8, hco8, hr8⟩ := mk_step_reg (by
                have hf : t7.code t7.pc = some (encode (.ADDI .x30 .x0 240#12)) := by
                  rw [hc7, hp7]; exact fetch_utf8 25 (.ADDI .x30 .x0 240#12) rfl (by decide)
                have hst := step_ADDI t7 .x30 .x0 240#12 hf
                rw [hp7] at hst
                simpa [show (CODE_BASE + 100#64) + 4#64 = CODE_BASE + 104#64 by decide,
                       show t7.getReg .x0 + BitVec.signExtend 64 240#12 = 240#64 by simp] using hst) (by decide)
              rw [hc7] at hc8; rw [hm7] at hm8; rw [hco7] at hco8
              have hst8 : stepN 8 s = some t8 :=
                stepN_trans hst6 (by rw [stepN_cons 1 t6 t7 ht7, stepN_cons 0 t7 t8 ht8]; rfl)
              have hult26 : BitVec.ult (t8.getReg .x8) (t8.getReg .x30) = decide (getByte xs i ≤ 239) := by
                rw [hr8 .x8, hr8 .x30]; simp only [reduceCtorEq, ↓reduceIte, hr7, hr6, hr5, hr4, hr3, hr2]
                have h240 : (240#64 : Word) = BitVec.ofNat 64 240 := rfl
                rw [h240, ult_word_imm _ 240 (by decide), hb0Eq]
                by_cases h : (xs[i]'hiLt).toNat ≤ 239 <;> simp [h] <;> omega
              by_cases h4 : getByte xs i ≤ 239
              · -- 3-byte path (idx 26 -> 27..46)
                obtain ⟨t9, ht9, hp9, hc9, hm9, hco9, hr9⟩ := mk_step_pc (by
                  have hf : t8.code t8.pc = some (encode (.BGEU .x8 .x30 84#13)) := by
                    rw [hc8, hp8]; exact fetch_utf8 26 (.BGEU .x8 .x30 84#13) rfl (by decide)
                  have hst := step_BGEU t8 .x8 .x30 84#13 hf rfl (fun _ => by rw [hp8]; decide)
                  rw [hult26, hp8] at hst; simp [h4] at hst
                  simpa [show (CODE_BASE + 104#64) + 4#64 = CODE_BASE + 108#64 by decide] using hst)
                rw [hc8] at hc9; rw [hm8] at hm9; rw [hco8] at hco9
                obtain ⟨t10, ht10, hp10, hc10, hm10, hco10, hr10⟩ := mk_step_reg (by
                  have hf : t9.code t9.pc = some (encode (.ADDI .x31 .x5 2#12)) := by
                    rw [hc9, hp9]; exact fetch_utf8 27 (.ADDI .x31 .x5 2#12) rfl (by decide)
                  have hx5_9 : t9.getReg .x5 = BitVec.ofNat 64 i := by
                    simp [hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx5]
                  have hst := step_ADDI t9 .x31 .x5 2#12 hf
                  rw [hp9, hx5_9, ofNat_add_imm i 2 2#12 rfl (by omega)] at hst
                  simpa [show (CODE_BASE + 108#64) + 4#64 = CODE_BASE + 112#64 by decide] using hst) (by decide)
                rw [hc9] at hc10; rw [hm9] at hm10; rw [hco9] at hco10
                have hult28 : BitVec.ult (t10.getReg .x31) (t10.getReg .x11) = decide (i + 2 < xs.length) := by
                  rw [hr10 .x31, hr10 .x11]; simp only [↓reduceIte, reduceCtorEq, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx11]
                  exact ult_ofNat (i + 2) xs.length (by omega) (by omega)
                by_cases hlt2 : i + 2 < xs.length
                · obtain ⟨t11, ht11, hp11, hc11, hm11, hco11, hr11⟩ := mk_step_pc (by
                    have hf : t10.code t10.pc = some (encode (.BGEU .x31 .x11 196#13)) := by
                      rw [hc10, hp10]; exact fetch_utf8 28 (.BGEU .x31 .x11 196#13) rfl (by decide)
                    have hst := step_BGEU t10 .x31 .x11 196#13 hf rfl (fun _ => by rw [hp10]; decide)
                    rw [hult28, hp10] at hst; simp [hlt2] at hst
                    simpa [show (CODE_BASE + 112#64) + 4#64 = CODE_BASE + 116#64 by decide] using hst)
                  rw [hc10] at hc11; rw [hm10] at hm11; rw [hco10] at hco11
                  -- Inst 29: LD x9, 8(x6)
                  obtain ⟨t12, ht12, hp12, hc12, hm12, hco12, hr12⟩ := mk_step_reg (by
                    have hf : t11.code t11.pc = some (encode (.LD .x9 .x6 8#12)) := by
                      rw [hc11, hp11]; exact fetch_utf8 29 (.LD .x9 .x6 8#12) rfl (by decide)
                    have hx6_11 : t11.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * i) := by
                      simp [hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx6]
                    have had : t11.getReg .x6 + BitVec.signExtend 64 8#12 = IN_BASE + BitVec.ofNat 64 (8 * (i + 1)) := by
                      rw [hx6_11, addr_add_imm IN_BASE (8 * i) 8 8#12 rfl (by omega), show 8 * i + 8 = 8 * (i + 1) by omega]
                    have hv : isValidAlignedAddr (t11.getReg .x6 + BitVec.signExtend 64 8#12) 8 = true := by
                      rw [had]; exact inBase_valid_dword (i + 1) (by omega)
                    have hst := step_LD t11 .x9 .x6 8#12 hf hv
                    rw [hp11, had, hm11, hmem0 (i + 1) (by omega)] at hst
                    simpa [show (CODE_BASE + 116#64) + 4#64 = CODE_BASE + 120#64 by decide] using hst) (by decide)
                  rw [hc11] at hc12; rw [hm11] at hm12; rw [hco11] at hco12
                  -- Inst 30: LD x12, 16(x6)
                  obtain ⟨t13, ht13, hp13, hc13, hm13, hco13, hr13⟩ := mk_step_reg (by
                    have hf : t12.code t12.pc = some (encode (.LD .x12 .x6 16#12)) := by
                      rw [hc12, hp12]; exact fetch_utf8 30 (.LD .x12 .x6 16#12) rfl (by decide)
                    have hx6_12 : t12.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * i) := by
                      simp [hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx6]
                    have had : t12.getReg .x6 + BitVec.signExtend 64 16#12 = IN_BASE + BitVec.ofNat 64 (8 * (i + 2)) := by
                      rw [hx6_12, addr_add_imm IN_BASE (8 * i) 16 16#12 rfl (by omega), show 8 * i + 16 = 8 * (i + 2) by omega]
                    have hv : isValidAlignedAddr (t12.getReg .x6 + BitVec.signExtend 64 16#12) 8 = true := by
                      rw [had]; exact inBase_valid_dword (i + 2) (by omega)
                    have hst := step_LD t12 .x12 .x6 16#12 hf hv
                    rw [hp12, had, hm12, hmem0 (i + 2) hlt2] at hst
                    simpa [show (CODE_BASE + 120#64) + 4#64 = CODE_BASE + 124#64 by decide] using hst) (by decide)
                  rw [hc12] at hc13; rw [hm12] at hm13; rw [hco12] at hco13
                  have hst13 : stepN 13 s = some t13 :=
                    stepN_trans hst8 (by rw [stepN_cons 4 t8 t9 ht9, stepN_cons 3 t9 t10 ht10, stepN_cons 2 t10 t11 ht11, stepN_cons 1 t11 t12 ht12, stepN_cons 0 t12 t13 ht13]; rfl)
                  have hb1Eq : getByte xs (i + 1) = (xs[i + 1]'(by omega)).toNat := by simp [getByte, List.getElem?_eq_getElem (show i + 1 < xs.length by omega)]
                  have hb2Eq : getByte xs (i + 2) = (xs[i + 2]'hlt2).toNat := by simp [getByte, List.getElem?_eq_getElem hlt2]
                  -- Inst 31..32: cont check b1
                  obtain ⟨tC1, htC1, hcC1, hmC1, hcoC1, hrC1, hresC1⟩ :=
                    cont_step t13 31 .x9 180#13 (xs[i + 1]'(by omega)) hc13 hp13
                      (by simp [hr13, hr12]) (hBytes (i + 1) (by omega))
                      (by simp [hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx15])
                      rfl rfl (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
                  rcases hresC1 with ⟨hc1lo, hc1hi, hpC1⟩ | ⟨hnc1, hpC1⟩
                  · -- Inst 33..34: cont check b2
                    obtain ⟨tC2, htC2, hcC2, hmC2, hcoC2, hrC2, hresC2⟩ :=
                      cont_step tC1 33 .x12 172#13 (xs[i + 2]'hlt2) hcC1 hpC1
                        (by rw [hrC1 .x12 (by decide)]; simp [hr13]) (hBytes (i + 2) hlt2)
                        (by rw [hrC1 .x15 (by decide)]; simp [hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx15])
                        rfl rfl (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
                    rcases hresC2 with ⟨hc2lo, hc2hi, hpC2⟩ | ⟨hnc2, hpC2⟩
                    · -- Overlong (b0 == 224 => b1 >= 160) & surrogate (b0 == 237 => b1 < 160) checks (idx 35..42)
                      have hst17 : stepN 17 s = some tC2 := stepN_trans (stepN_trans hst13 htC1) htC2
                      have hx8C2 : tC2.getReg .x8 = xs[i]'hiLt := by
                        rw [hrC2 .x8 (by decide), hrC1 .x8 (by decide)]
                        simp [hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2]
                      have hx9C2 : tC2.getReg .x9 = xs[i + 1]'(by omega) := by
                        rw [hrC2 .x9 (by decide), hrC1 .x9 (by decide)]; simp [hr13, hr12]
                      -- Helper from idx 35 to either idx 39 (chk_surr) or idx 77 (reject)
                      have hchkOv : ∃ stOv sOv, stepN stOv tC2 = some sOv ∧
                          sOv.code = loadWords CODE_BASE canonicalUtf8Words ∧ sOv.mem = tC2.mem ∧
                          (∀ r, r ≠ .x30 → sOv.getReg r = tC2.getReg r) ∧
                          sOv.cost.le (tC2.cost + { alu := 2, mem := 0, branch := 2, mulDiv := 0 }) ∧
                          (((getByte xs i = 224 → getByte xs (i + 1) ≥ 160) ∧ sOv.pc = CODE_BASE + 156#64) ∨
                           (getByte xs i = 224 ∧ getByte xs (i + 1) < 160 ∧ sOv.pc = CODE_BASE + 308#64)) := by
                        obtain ⟨u1, hu1, hpu1, hcu1, hmu1, hcou1, hru1⟩ := mk_step_reg (by
                          have hf : tC2.code tC2.pc = some (encode (.ADDI .x30 .x0 224#12)) := by
                            rw [hcC2, hpC2]; exact fetch_utf8 35 (.ADDI .x30 .x0 224#12) rfl (by decide)
                          have hst := step_ADDI tC2 .x30 .x0 224#12 hf
                          rw [hpC2] at hst
                          simpa [show (CODE_BASE + 140#64) + 4#64 = CODE_BASE + 144#64 by decide,
                                 show tC2.getReg .x0 + BitVec.signExtend 64 224#12 = 224#64 by simp] using hst) (by decide)
                        rw [hcC2] at hcu1
                        have hne36 : (u1.getReg .x8 != u1.getReg .x30) = decide (getByte xs i ≠ 224) := by
                          rw [hru1 .x8, hru1 .x30]; simp only [reduceCtorEq, ↓reduceIte, hx8C2]
                          have h224 : (224#64 : Word) = BitVec.ofNat 64 224 := rfl
                          rw [bne, h224, word_beq_ofNat _ 224 (by decide), hb0Eq]
                          by_cases h : (xs[i]'hiLt).toNat = 224 <;> simp [h]
                        by_cases h224 : getByte xs i = 224
                        · obtain ⟨u2, hu2, hpu2, hcu2, hmu2, hcou2, hru2⟩ := mk_step_pc (by
                            have hf : u1.code u1.pc = some (encode (.BNE .x8 .x30 12#13)) := by
                              rw [hcu1, hpu1]; exact fetch_utf8 36 (.BNE .x8 .x30 12#13) rfl (by decide)
                            have hst := step_BNE u1 .x8 .x30 12#13 hf rfl (fun _ => by rw [hpu1]; decide)
                            rw [hne36, hpu1] at hst; simp [h224] at hst
                            simpa [show (CODE_BASE + 144#64) + 4#64 = CODE_BASE + 148#64 by decide] using hst)
                          rw [hcu1] at hcu2; rw [hmu1] at hmu2; rw [hcou1] at hcou2
                          obtain ⟨u3, hu3, hpu3, hcu3, hmu3, hcou3, hru3⟩ := mk_step_reg (by
                            have hf : u2.code u2.pc = some (encode (.ADDI .x30 .x0 160#12)) := by
                              rw [hcu2, hpu2]; exact fetch_utf8 37 (.ADDI .x30 .x0 160#12) rfl (by decide)
                            have hst := step_ADDI u2 .x30 .x0 160#12 hf
                            rw [hpu2] at hst
                            simpa [show (CODE_BASE + 148#64) + 4#64 = CODE_BASE + 152#64 by decide,
                                   show u2.getReg .x0 + BitVec.signExtend 64 160#12 = 160#64 by simp] using hst) (by decide)
                          rw [hcu2] at hcu3; rw [hmu2] at hmu3; rw [hcou2] at hcou3
                          have hult38 : BitVec.ult (u3.getReg .x9) (u3.getReg .x30) = decide (getByte xs (i + 1) < 160) := by
                            rw [hru3 .x9, hru3 .x30]; simp only [reduceCtorEq, ↓reduceIte, hru2, hru1, hx9C2]
                            have h160 : (160#64 : Word) = BitVec.ofNat 64 160 := rfl
                            rw [h160, ult_word_imm _ 160 (by decide), hb1Eq]
                          by_cases hlt160 : getByte xs (i + 1) < 160
                          · obtain ⟨u4, hu4, hpu4, hcu4, hmu4, hcou4, hru4⟩ := mk_step_pc (by
                              have hf : u3.code u3.pc = some (encode (.BLTU .x9 .x30 156#13)) := by
                                rw [hcu3, hpu3]; exact fetch_utf8 38 (.BLTU .x9 .x30 156#13) rfl (by decide)
                              have hst := step_BLTU u3 .x9 .x30 156#13 hf rfl (fun _ => by rw [hpu3]; decide)
                              rw [hult38, hpu3] at hst; simp [hlt160] at hst
                              simpa [show (CODE_BASE + 152#64) + BitVec.signExtend 64 156#13 = CODE_BASE + 308#64 by decide] using hst)
                            rw [hcu3] at hcu4; rw [hmu3] at hmu4; rw [hcou3] at hcou4
                            refine ⟨4, u4,
                              by rw [stepN_cons 3 tC2 u1 hu1, stepN_cons 2 u1 u2 hu2, stepN_cons 1 u2 u3 hu3, stepN_cons 0 u3 u4 hu4]; rfl,
                              hcu4, hmu4, fun r hr => by rw [hru4 r, hru3 r, hru2 r, hru1 r]; simp [hr],
                              by rw [hcou4]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
                              Or.inr ⟨h224, hlt160, hpu4⟩⟩
                          · obtain ⟨u4, hu4, hpu4, hcu4, hmu4, hcou4, hru4⟩ := mk_step_pc (by
                              have hf : u3.code u3.pc = some (encode (.BLTU .x9 .x30 156#13)) := by
                                rw [hcu3, hpu3]; exact fetch_utf8 38 (.BLTU .x9 .x30 156#13) rfl (by decide)
                              have hst := step_BLTU u3 .x9 .x30 156#13 hf rfl (fun _ => by rw [hpu3]; decide)
                              rw [hult38, hpu3] at hst; simp [hlt160] at hst
                              simpa [show (CODE_BASE + 152#64) + 4#64 = CODE_BASE + 156#64 by decide] using hst)
                            rw [hcu3] at hcu4; rw [hmu3] at hmu4; rw [hcou3] at hcou4
                            refine ⟨4, u4,
                              by rw [stepN_cons 3 tC2 u1 hu1, stepN_cons 2 u1 u2 hu2, stepN_cons 1 u2 u3 hu3, stepN_cons 0 u3 u4 hu4]; rfl,
                              hcu4, hmu4, fun r hr => by rw [hru4 r, hru3 r, hru2 r, hru1 r]; simp [hr],
                              by rw [hcou4]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
                              Or.inl ⟨fun _ => by omega, hpu4⟩⟩
                        · obtain ⟨u2, hu2, hpu2, hcu2, hmu2, hcou2, hru2⟩ := mk_step_pc (by
                            have hf : u1.code u1.pc = some (encode (.BNE .x8 .x30 12#13)) := by
                              rw [hcu1, hpu1]; exact fetch_utf8 36 (.BNE .x8 .x30 12#13) rfl (by decide)
                            have hst := step_BNE u1 .x8 .x30 12#13 hf rfl (fun _ => by rw [hpu1]; decide)
                            rw [hne36, hpu1] at hst; simp [h224] at hst
                            simpa [show (CODE_BASE + 144#64) + BitVec.signExtend 64 12#13 = CODE_BASE + 156#64 by decide] using hst)
                          rw [hcu1] at hcu2; rw [hmu1] at hmu2; rw [hcou1] at hcou2
                          refine ⟨2, u2,
                            by rw [stepN_cons 1 tC2 u1 hu1, stepN_cons 0 u1 u2 hu2]; rfl,
                            hcu2, hmu2, fun r hr => by rw [hru2 r, hru1 r]; simp [hr],
                            by rw [hcou2]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
                            Or.inl ⟨fun h => absurd h h224, hpu2⟩⟩
                      obtain ⟨stOv, sOv, hsOv, hcOv, hmOv, hrOv, hcoOv, hresOv⟩ := hchkOv
                      rcases hresOv with ⟨hOvOk, hpOv⟩ | ⟨h224, hlt160, hpOv⟩
                      · -- Surrogate check (idx 39..42 -> idx 43 ok_3byte or idx 77 reject)
                        have hx8Ov : sOv.getReg .x8 = xs[i]'hiLt := by rw [hrOv .x8 (by decide)]; exact hx8C2
                        have hx9Ov : sOv.getReg .x9 = xs[i + 1]'(by omega) := by rw [hrOv .x9 (by decide)]; exact hx9C2
                        have hchkSur : ∃ stSr sSr, stepN stSr sOv = some sSr ∧
                            sSr.code = loadWords CODE_BASE canonicalUtf8Words ∧ sSr.mem = sOv.mem ∧
                            (∀ r, r ≠ .x30 → sSr.getReg r = sOv.getReg r) ∧
                            sSr.cost.le (sOv.cost + { alu := 2, mem := 0, branch := 2, mulDiv := 0 }) ∧
                            (((getByte xs i = 237 → getByte xs (i + 1) ≤ 159) ∧ sSr.pc = CODE_BASE + 172#64) ∨
                             (getByte xs i = 237 ∧ getByte xs (i + 1) ≥ 160 ∧ sSr.pc = CODE_BASE + 308#64)) := by
                          obtain ⟨u1, hu1, hpu1, hcu1, hmu1, hcou1, hru1⟩ := mk_step_reg (by
                            have hf : sOv.code sOv.pc = some (encode (.ADDI .x30 .x0 237#12)) := by
                              rw [hcOv, hpOv]; exact fetch_utf8 39 (.ADDI .x30 .x0 237#12) rfl (by decide)
                            have hst := step_ADDI sOv .x30 .x0 237#12 hf
                            rw [hpOv] at hst
                            simpa [show (CODE_BASE + 156#64) + 4#64 = CODE_BASE + 160#64 by decide,
                                   show sOv.getReg .x0 + BitVec.signExtend 64 237#12 = 237#64 by simp] using hst) (by decide)
                          rw [hcOv] at hcu1
                          have hne40 : (u1.getReg .x8 != u1.getReg .x30) = decide (getByte xs i ≠ 237) := by
                            rw [hru1 .x8, hru1 .x30]; simp only [reduceCtorEq, ↓reduceIte, hx8Ov]
                            have h237 : (237#64 : Word) = BitVec.ofNat 64 237 := rfl
                            rw [bne, h237, word_beq_ofNat _ 237 (by decide), hb0Eq]
                            by_cases h : (xs[i]'hiLt).toNat = 237 <;> simp [h]
                          by_cases h237 : getByte xs i = 237
                          · obtain ⟨u2, hu2, hpu2, hcu2, hmu2, hcou2, hru2⟩ := mk_step_pc (by
                              have hf : u1.code u1.pc = some (encode (.BNE .x8 .x30 12#13)) := by
                                rw [hcu1, hpu1]; exact fetch_utf8 40 (.BNE .x8 .x30 12#13) rfl (by decide)
                              have hst := step_BNE u1 .x8 .x30 12#13 hf rfl (fun _ => by rw [hpu1]; decide)
                              rw [hne40, hpu1] at hst; simp [h237] at hst
                              simpa [show (CODE_BASE + 160#64) + 4#64 = CODE_BASE + 164#64 by decide] using hst)
                            rw [hcu1] at hcu2; rw [hmu1] at hmu2; rw [hcou1] at hcou2
                            obtain ⟨u3, hu3, hpu3, hcu3, hmu3, hcou3, hru3⟩ := mk_step_reg (by
                              have hf : u2.code u2.pc = some (encode (.ADDI .x30 .x0 160#12)) := by
                                rw [hcu2, hpu2]; exact fetch_utf8 41 (.ADDI .x30 .x0 160#12) rfl (by decide)
                              have hst := step_ADDI u2 .x30 .x0 160#12 hf
                              rw [hpu2] at hst
                              simpa [show (CODE_BASE + 164#64) + 4#64 = CODE_BASE + 168#64 by decide,
                                     show u2.getReg .x0 + BitVec.signExtend 64 160#12 = 160#64 by simp] using hst) (by decide)
                            rw [hcu2] at hcu3; rw [hmu2] at hmu3; rw [hcou2] at hcou3
                            have hult42 : BitVec.ult (u3.getReg .x9) (u3.getReg .x30) = decide (getByte xs (i + 1) ≤ 159) := by
                              rw [hru3 .x9, hru3 .x30]; simp only [reduceCtorEq, ↓reduceIte, hru2, hru1, hx9Ov]
                              have h160 : (160#64 : Word) = BitVec.ofNat 64 160 := rfl
                              rw [h160, ult_word_imm _ 160 (by decide), hb1Eq]
                              by_cases h : (xs[i + 1]'(by omega)).toNat ≤ 159 <;> simp [h] <;> omega
                            by_cases hle159 : getByte xs (i + 1) ≤ 159
                            · obtain ⟨u4, hu4, hpu4, hcu4, hmu4, hcou4, hru4⟩ := mk_step_pc (by
                                have hf : u3.code u3.pc = some (encode (.BGEU .x9 .x30 140#13)) := by
                                  rw [hcu3, hpu3]; exact fetch_utf8 42 (.BGEU .x9 .x30 140#13) rfl (by decide)
                                have hst := step_BGEU u3 .x9 .x30 140#13 hf rfl (fun _ => by rw [hpu3]; decide)
                                rw [hult42, hpu3] at hst; simp [hle159] at hst
                                simpa [show (CODE_BASE + 168#64) + 4#64 = CODE_BASE + 172#64 by decide] using hst)
                              rw [hcu3] at hcu4; rw [hmu3] at hmu4; rw [hcou3] at hcou4
                              refine ⟨4, u4,
                                by rw [stepN_cons 3 sOv u1 hu1, stepN_cons 2 u1 u2 hu2, stepN_cons 1 u2 u3 hu3, stepN_cons 0 u3 u4 hu4]; rfl,
                                hcu4, hmu4, fun r hr => by rw [hru4 r, hru3 r, hru2 r, hru1 r]; simp [hr],
                                by rw [hcou4]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
                                Or.inl ⟨fun _ => hle159, hpu4⟩⟩
                            · obtain ⟨u4, hu4, hpu4, hcu4, hmu4, hcou4, hru4⟩ := mk_step_pc (by
                                have hf : u3.code u3.pc = some (encode (.BGEU .x9 .x30 140#13)) := by
                                  rw [hcu3, hpu3]; exact fetch_utf8 42 (.BGEU .x9 .x30 140#13) rfl (by decide)
                                have hst := step_BGEU u3 .x9 .x30 140#13 hf rfl (fun _ => by rw [hpu3]; decide)
                                rw [hult42, hpu3] at hst; simp [hle159] at hst
                                simpa [show (CODE_BASE + 168#64) + BitVec.signExtend 64 140#13 = CODE_BASE + 308#64 by decide] using hst)
                              rw [hcu3] at hcu4; rw [hmu3] at hmu4; rw [hcou3] at hcou4
                              refine ⟨4, u4,
                                by rw [stepN_cons 3 sOv u1 hu1, stepN_cons 2 u1 u2 hu2, stepN_cons 1 u2 u3 hu3, stepN_cons 0 u3 u4 hu4]; rfl,
                                hcu4, hmu4, fun r hr => by rw [hru4 r, hru3 r, hru2 r, hru1 r]; simp [hr],
                                by rw [hcou4]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
                                Or.inr ⟨h237, by omega, hpu4⟩⟩
                          · obtain ⟨u2, hu2, hpu2, hcu2, hmu2, hcou2, hru2⟩ := mk_step_pc (by
                              have hf : u1.code u1.pc = some (encode (.BNE .x8 .x30 12#13)) := by
                                rw [hcu1, hpu1]; exact fetch_utf8 40 (.BNE .x8 .x30 12#13) rfl (by decide)
                              have hst := step_BNE u1 .x8 .x30 12#13 hf rfl (fun _ => by rw [hpu1]; decide)
                              rw [hne40, hpu1] at hst; simp [h237] at hst
                              simpa [show (CODE_BASE + 160#64) + BitVec.signExtend 64 12#13 = CODE_BASE + 172#64 by decide] using hst)
                            rw [hcu1] at hcu2; rw [hmu1] at hmu2; rw [hcou1] at hcou2
                            refine ⟨2, u2,
                              by rw [stepN_cons 1 sOv u1 hu1, stepN_cons 0 u1 u2 hu2]; rfl,
                              hcu2, hmu2, fun r hr => by rw [hru2 r, hru1 r]; simp [hr],
                              by rw [hcou2]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
                              Or.inl ⟨fun h => absurd h h237, hpu2⟩⟩
                        obtain ⟨stSr, sSr, hsSr, hcSr, hmSr, hrSr, hcoSr, hresSr⟩ := hchkSur
                        have hregSr : ∀ r, r ≠ .x30 → sSr.getReg r = tC2.getReg r := fun r hr => by
                          rw [hrSr r hr, hrOv r hr]
                        rcases hresSr with ⟨hSurOk, hpSr⟩ | ⟨h237, hge160, hpSr⟩
                        · -- Valid 3-byte sequence! Advance by 3
                          obtain ⟨tA, htA, hpA, hcA, hmA, hcoA, hx5A, hx6A, hx7A, hrA⟩ :=
                            advance_step sSr 43 3 3#12 24#12 (BitVec.ofNat 21 (2097152 - 164)) i sc (by omega) (by omega) (by omega)
                              hcSr hpSr
                              (by rw [hregSr .x5 (by decide), hrC2 .x5 (by decide), hrC1 .x5 (by decide)]; simp [hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx5])
                              (by rw [hregSr .x6 (by decide), hrC2 .x6 (by decide), hrC1 .x6 (by decide)]; simp [hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx6])
                              (by rw [hregSr .x7 (by decide), hrC2 .x7 (by decide), hrC1 .x7 (by decide)]; simp [hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx7])
                              (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩)))
                          obtain ⟨stR, sR, hsR, hcR, hx1R, hx16R, hcoR, hresR⟩ :=
                            ih (rem' - 2) (by omega) tA (i + 3) (sc + 1) (by omega) (by omega) hcA hpA
                              (by rw [hrA .x1 (by decide) (by decide) (by decide), hregSr .x1 (by decide), hrC2 .x1 (by decide), hrC1 .x1 (by decide)]; simp [hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx1])
                              hx5A hx6A hx7A
                              (by rw [hrA .x11 (by decide) (by decide) (by decide), hregSr .x11 (by decide), hrC2 .x11 (by decide), hrC1 .x11 (by decide)]; simp [hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx11])
                              (by rw [hrA .x15 (by decide) (by decide) (by decide), hregSr .x15 (by decide), hrC2 .x15 (by decide), hrC1 .x15 (by decide)]; simp [hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx15])
                              (by rw [hrA .x16 (by decide) (by decide) (by decide), hregSr .x16 (by decide), hrC2 .x16 (by decide), hrC1 .x16 (by decide)]; simp [hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx16])
                              (by rw [hrA .x28 (by decide) (by decide) (by decide), hregSr .x28 (by decide), hrC2 .x28 (by decide), hrC1 .x28 (by decide)]; simp [hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx28])
                              (by rw [hmA, hmSr, hmOv, hmC2, hmC1]; exact hm13)
                          refine ⟨17 + stOv + stSr + 4 + stR, sR,
                            stepN_trans (stepN_trans (stepN_trans (stepN_trans hst17 hsOv) hsSr) htA) hsR,
                            hcR, hx1R, hx16R, ?_, ?_⟩
                          · have h1 := hcoR.1; have h2 := hcoR.2.1; have h3 := hcoR.2.2.1; have h4 := hcoR.2.2.2
                            have h5 := hcoSr.1; have h6 := hcoSr.2.1; have h7 := hcoSr.2.2.1; have h8 := hcoSr.2.2.2
                            have h9 := hcoOv.1; have h10 := hcoOv.2.1; have h11 := hcoOv.2.2.1; have h12 := hcoOv.2.2.2
                            rw [hcoA] at h1 h2 h3 h4
                            rw [hcoC2, hcoC1, hco13] at h9 h10 h11 h12
                            refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 ⊢ <;> omega
                          · unfold utf8ScanAux
                            dsimp only
                            have hng : ¬ (i ≥ xs.length) := by omega
                            have hok : i + 2 < xs.length ∧
                                128 ≤ getByte xs (i + 1) ∧ getByte xs (i + 1) ≤ 191 ∧
                                128 ≤ getByte xs (i + 2) ∧ getByte xs (i + 2) ≤ 191 ∧
                                (getByte xs i = 224 → getByte xs (i + 1) ≥ 160) ∧
                                (getByte xs i = 237 → getByte xs (i + 1) ≤ 159) := by
                              refine ⟨hlt2, ?_, ?_, ?_, ?_, hOvOk, hSurOk⟩
                              · rw [hb1Eq]; exact hc1lo
                              · rw [hb1Eq]; exact hc1hi
                              · rw [hb2Eq]; exact hc2lo
                              · rw [hb2Eq]; exact hc2hi
                            simp only [hng, h1, h2, h3, h4, ↓reduceIte]
                            rw [ite_eq_left_iff.mpr (fun hn => absurd hok hn)]
                            rcases hresR with ⟨c', hc', hpR, hx7R⟩ | ⟨hnone, hpR⟩
                            · left; refine ⟨c' + 1, by rw [hc']; rfl, hpR, ?_⟩
                              rw [hx7R]; congr 1; omega
                            · right; exact ⟨by rw [hnone]; rfl, hpR⟩
                        · -- Surrogate rejected -> idx 77
                          refine ⟨17 + stOv + stSr, sSr, stepN_trans (stepN_trans hst17 hsOv) hsSr, hcSr,
                            by rw [hregSr .x1 (by decide), hrC2 .x1 (by decide), hrC1 .x1 (by decide)]; simp [hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx1],
                            by rw [hregSr .x16 (by decide), hrC2 .x16 (by decide), hrC1 .x16 (by decide)]; simp [hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx16],
                            ?_, Or.inr ⟨by
                              unfold utf8ScanAux
                              have hng : ¬ (i ≥ xs.length) := by omega
                              have hbad : ¬ (i + 2 < xs.length ∧ 128 ≤ getByte xs (i + 1) ∧ getByte xs (i + 1) ≤ 191 ∧
                                  128 ≤ getByte xs (i + 2) ∧ getByte xs (i + 2) ≤ 191 ∧
                                  (getByte xs i = 224 → getByte xs (i + 1) ≥ 160) ∧
                                  (getByte xs i = 237 → getByte xs (i + 1) ≤ 159)) := by
                                intro ⟨_, _, _, _, _, _, hsr⟩; have := hsr h237; omega
                              simp [hng, h1, h2, h3, h4, hbad], hpSr⟩⟩
                          have h5 := hcoSr.1; have h6 := hcoSr.2.1; have h7 := hcoSr.2.2.1; have h8 := hcoSr.2.2.2
                          have h9 := hcoOv.1; have h10 := hcoOv.2.1; have h11 := hcoOv.2.2.1; have h12 := hcoOv.2.2.2
                          rw [hcoC2, hcoC1, hco13] at h9 h10 h11 h12
                          refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at h5 h6 h7 h8 h9 h10 h11 h12 ⊢ <;> omega
                      · -- Overlong 3-byte rejected -> idx 77
                        refine ⟨17 + stOv, sOv, stepN_trans hst17 hsOv, hcOv,
                          by rw [hrOv .x1 (by decide), hrC2 .x1 (by decide), hrC1 .x1 (by decide)]; simp [hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx1],
                          by rw [hrOv .x16 (by decide), hrC2 .x16 (by decide), hrC1 .x16 (by decide)]; simp [hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx16],
                          ?_, Or.inr ⟨by
                            unfold utf8ScanAux
                            have hng : ¬ (i ≥ xs.length) := by omega
                            have hbad : ¬ (i + 2 < xs.length ∧ 128 ≤ getByte xs (i + 1) ∧ getByte xs (i + 1) ≤ 191 ∧
                                128 ≤ getByte xs (i + 2) ∧ getByte xs (i + 2) ≤ 191 ∧
                                (getByte xs i = 224 → getByte xs (i + 1) ≥ 160) ∧
                                (getByte xs i = 237 → getByte xs (i + 1) ≤ 159)) := by
                              intro ⟨_, _, _, _, _, hov, _⟩; have := hov h224; omega
                            simp [hng, h1, h2, h3, h4, hbad], hpOv⟩⟩
                        have h9 := hcoOv.1; have h10 := hcoOv.2.1; have h11 := hcoOv.2.2.1; have h12 := hcoOv.2.2.2
                        rw [hcoC2, hcoC1, hco13] at h9 h10 h11 h12
                        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at h9 h10 h11 h12 ⊢ <;> omega
                    · -- Invalid b2 -> reject
                      refine ⟨13 + 2 + 2, tC2, stepN_trans (stepN_trans hst13 htC1) htC2, hcC2,
                        by rw [hrC2 .x1 (by decide), hrC1 .x1 (by decide)]; simp [hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx1],
                        by rw [hrC2 .x16 (by decide), hrC1 .x16 (by decide)]; simp [hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx16],
                        by rw [hcoC2, hcoC1, hco13]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
                        Or.inr ⟨by
                          unfold utf8ScanAux
                          have hng : ¬ (i ≥ xs.length) := by omega
                          have hbad : ¬ (i + 2 < xs.length ∧ 128 ≤ getByte xs (i + 1) ∧ getByte xs (i + 1) ≤ 191 ∧
                              128 ≤ getByte xs (i + 2) ∧ getByte xs (i + 2) ≤ 191 ∧
                              (getByte xs i = 224 → getByte xs (i + 1) ≥ 160) ∧
                              (getByte xs i = 237 → getByte xs (i + 1) ≤ 159)) := by
                            rw [hb2Eq]; intro ⟨_, _, _, a, b, _, _⟩; exact hnc2 ⟨a, b⟩
                          simp [hng, h1, h2, h3, h4, hbad], hpC2⟩⟩
                  · -- Invalid b1 -> reject
                    refine ⟨13 + 2, tC1, stepN_trans hst13 htC1, hcC1,
                      by rw [hrC1 .x1 (by decide)]; simp [hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx1],
                      by rw [hrC1 .x16 (by decide)]; simp [hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx16],
                      by rw [hcoC1, hco13]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
                      Or.inr ⟨by
                        unfold utf8ScanAux
                        have hng : ¬ (i ≥ xs.length) := by omega
                        have hbad : ¬ (i + 2 < xs.length ∧ 128 ≤ getByte xs (i + 1) ∧ getByte xs (i + 1) ≤ 191 ∧
                            128 ≤ getByte xs (i + 2) ∧ getByte xs (i + 2) ≤ 191 ∧
                            (getByte xs i = 224 → getByte xs (i + 1) ≥ 160) ∧
                            (getByte xs i = 237 → getByte xs (i + 1) ≤ 159)) := by
                          rw [hb1Eq]; intro ⟨_, a, b, _, _, _, _⟩; exact hnc1 ⟨a, b⟩
                        simp [hng, h1, h2, h3, h4, hbad], hpC1⟩⟩
                · -- Truncated 3-byte -> reject
                  obtain ⟨t11, ht11, hp11, hc11, _, hco11, hr11⟩ := mk_step_pc (by
                    have hf : t10.code t10.pc = some (encode (.BGEU .x31 .x11 196#13)) := by
                      rw [hc10, hp10]; exact fetch_utf8 28 (.BGEU .x31 .x11 196#13) rfl (by decide)
                    have hst := step_BGEU t10 .x31 .x11 196#13 hf rfl (fun _ => by rw [hp10]; decide)
                    rw [hult28, hp10] at hst; simp [hlt2] at hst
                    simpa [show (CODE_BASE + 112#64) + BitVec.signExtend 64 196#13 = CODE_BASE + 308#64 by decide] using hst)
                  rw [hc10] at hc11; rw [hco10] at hco11
                  refine ⟨8 + 3, t11,
                    stepN_trans hst8 (by rw [stepN_cons 2 t8 t9 ht9, stepN_cons 1 t9 t10 ht10, stepN_cons 0 t10 t11 ht11]; rfl),
                    hc11, by simp [hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx1],
                    by simp [hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx16],
                    by rw [hco11]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
                    Or.inr ⟨by unfold utf8ScanAux; (have hng : ¬ (i ≥ xs.length) := by omega); simp [hng, h1, h2, h3, h4, hlt2], hp11⟩⟩
              · -- b0 >= 240: BGEU idx 26 TAKEN -> idx 47 (PC = CODE_BASE + 188)
                obtain ⟨t9, ht9, hp9, hc9, hm9, hco9, hr9⟩ := mk_step_pc (by
                  have hf : t8.code t8.pc = some (encode (.BGEU .x8 .x30 84#13)) := by
                    rw [hc8, hp8]; exact fetch_utf8 26 (.BGEU .x8 .x30 84#13) rfl (by decide)
                  have hst := step_BGEU t8 .x8 .x30 84#13 hf rfl (fun _ => by rw [hp8]; decide)
                  rw [hult26, hp8] at hst; simp [h4] at hst
                  simpa [show (CODE_BASE + 104#64) + BitVec.signExtend 64 84#13 = CODE_BASE + 188#64 by decide] using hst)
                rw [hc8] at hc9; rw [hm8] at hm9; rw [hco8] at hco9
                -- Inst 47: ADDI x30, x0, 245
                obtain ⟨t10, ht10, hp10, hc10, hm10, hco10, hr10⟩ := mk_step_reg (by
                  have hf : t9.code t9.pc = some (encode (.ADDI .x30 .x0 245#12)) := by
                    rw [hc9, hp9]; exact fetch_utf8 47 (.ADDI .x30 .x0 245#12) rfl (by decide)
                  have hst := step_ADDI t9 .x30 .x0 245#12 hf
                  rw [hp9] at hst
                  simpa [show (CODE_BASE + 188#64) + 4#64 = CODE_BASE + 192#64 by decide,
                         show t9.getReg .x0 + BitVec.signExtend 64 245#12 = 245#64 by simp] using hst) (by decide)
                rw [hc9] at hc10; rw [hm9] at hm10; rw [hco9] at hco10
                have hst10 : stepN 10 s = some t10 :=
                  stepN_trans hst8 (by rw [stepN_cons 1 t8 t9 ht9, stepN_cons 0 t9 t10 ht10]; rfl)
                have hult48 : BitVec.ult (t10.getReg .x8) (t10.getReg .x30) = decide (getByte xs i ≤ 244) := by
                  rw [hr10 .x8, hr10 .x30]; simp only [reduceCtorEq, ↓reduceIte, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2]
                  have h245 : (245#64 : Word) = BitVec.ofNat 64 245 := rfl
                  rw [h245, ult_word_imm _ 245 (by decide), hb0Eq]
                  by_cases h : (xs[i]'hiLt).toNat ≤ 244 <;> simp [h] <;> omega
                by_cases h5 : getByte xs i ≤ 244
                · -- 4-byte path (idx 48 -> 49..71)
                  obtain ⟨t11, ht11, hp11, hc11, hm11, hco11, hr11⟩ := mk_step_pc (by
                    have hf : t10.code t10.pc = some (encode (.BGEU .x8 .x30 116#13)) := by
                      rw [hc10, hp10]; exact fetch_utf8 48 (.BGEU .x8 .x30 116#13) rfl (by decide)
                    have hst := step_BGEU t10 .x8 .x30 116#13 hf rfl (fun _ => by rw [hp10]; decide)
                    rw [hult48, hp10] at hst; simp [h5] at hst
                    simpa [show (CODE_BASE + 192#64) + 4#64 = CODE_BASE + 196#64 by decide] using hst)
                  rw [hc10] at hc11; rw [hm10] at hm11; rw [hco10] at hco11
                  obtain ⟨t12, ht12, hp12, hc12, hm12, hco12, hr12⟩ := mk_step_reg (by
                    have hf : t11.code t11.pc = some (encode (.ADDI .x31 .x5 3#12)) := by
                      rw [hc11, hp11]; exact fetch_utf8 49 (.ADDI .x31 .x5 3#12) rfl (by decide)
                    have hx5_11 : t11.getReg .x5 = BitVec.ofNat 64 i := by
                      simp [hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx5]
                    have hst := step_ADDI t11 .x31 .x5 3#12 hf
                    rw [hp11, hx5_11, ofNat_add_imm i 3 3#12 rfl (by omega)] at hst
                    simpa [show (CODE_BASE + 196#64) + 4#64 = CODE_BASE + 200#64 by decide] using hst) (by decide)
                  rw [hc11] at hc12; rw [hm11] at hm12; rw [hco11] at hco12
                  have hult50 : BitVec.ult (t12.getReg .x31) (t12.getReg .x11) = decide (i + 3 < xs.length) := by
                    rw [hr12 .x31, hr12 .x11]; simp only [↓reduceIte, reduceCtorEq, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx11]
                    exact ult_ofNat (i + 3) xs.length (by omega) (by omega)
                  by_cases hlt3 : i + 3 < xs.length
                  · obtain ⟨t13, ht13, hp13, hc13, hm13, hco13, hr13⟩ := mk_step_pc (by
                      have hf : t12.code t12.pc = some (encode (.BGEU .x31 .x11 108#13)) := by
                        rw [hc12, hp12]; exact fetch_utf8 50 (.BGEU .x31 .x11 108#13) rfl (by decide)
                      have hst := step_BGEU t12 .x31 .x11 108#13 hf rfl (fun _ => by rw [hp12]; decide)
                      rw [hult50, hp12] at hst; simp [hlt3] at hst
                      simpa [show (CODE_BASE + 200#64) + 4#64 = CODE_BASE + 204#64 by decide] using hst)
                    rw [hc12] at hc13; rw [hm12] at hm13; rw [hco12] at hco13
                    -- Inst 51: LD x9, 8(x6)
                    obtain ⟨t14, ht14, hp14, hc14, hm14, hco14, hr14⟩ := mk_step_reg (by
                      have hf : t13.code t13.pc = some (encode (.LD .x9 .x6 8#12)) := by
                        rw [hc13, hp13]; exact fetch_utf8 51 (.LD .x9 .x6 8#12) rfl (by decide)
                      have hx6_13 : t13.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * i) := by
                        simp [hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx6]
                      have had : t13.getReg .x6 + BitVec.signExtend 64 8#12 = IN_BASE + BitVec.ofNat 64 (8 * (i + 1)) := by
                        rw [hx6_13, addr_add_imm IN_BASE (8 * i) 8 8#12 rfl (by omega), show 8 * i + 8 = 8 * (i + 1) by omega]
                      have hv : isValidAlignedAddr (t13.getReg .x6 + BitVec.signExtend 64 8#12) 8 = true := by
                        rw [had]; exact inBase_valid_dword (i + 1) (by omega)
                      have hst := step_LD t13 .x9 .x6 8#12 hf hv
                      rw [hp13, had, hm13, hmem0 (i + 1) (by omega)] at hst
                      simpa [show (CODE_BASE + 204#64) + 4#64 = CODE_BASE + 208#64 by decide] using hst) (by decide)
                    rw [hc13] at hc14; rw [hm13] at hm14; rw [hco13] at hco14
                    -- Inst 52: LD x12, 16(x6)
                    obtain ⟨t15, ht15, hp15, hc15, hm15, hco15, hr15⟩ := mk_step_reg (by
                      have hf : t14.code t14.pc = some (encode (.LD .x12 .x6 16#12)) := by
                        rw [hc14, hp14]; exact fetch_utf8 52 (.LD .x12 .x6 16#12) rfl (by decide)
                      have hx6_14 : t14.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * i) := by
                        simp [hr14, hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx6]
                      have had : t14.getReg .x6 + BitVec.signExtend 64 16#12 = IN_BASE + BitVec.ofNat 64 (8 * (i + 2)) := by
                        rw [hx6_14, addr_add_imm IN_BASE (8 * i) 16 16#12 rfl (by omega), show 8 * i + 16 = 8 * (i + 2) by omega]
                      have hv : isValidAlignedAddr (t14.getReg .x6 + BitVec.signExtend 64 16#12) 8 = true := by
                        rw [had]; exact inBase_valid_dword (i + 2) (by omega)
                      have hst := step_LD t14 .x12 .x6 16#12 hf hv
                      rw [hp14, had, hm14, hmem0 (i + 2) (by omega)] at hst
                      simpa [show (CODE_BASE + 208#64) + 4#64 = CODE_BASE + 212#64 by decide] using hst) (by decide)
                    rw [hc14] at hc15; rw [hm14] at hm15; rw [hco14] at hco15
                    -- Inst 53: LD x13, 24(x6)
                    obtain ⟨t16, ht16, hp16, hc16, hm16, hco16, hr16⟩ := mk_step_reg (by
                      have hf : t15.code t15.pc = some (encode (.LD .x13 .x6 24#12)) := by
                        rw [hc15, hp15]; exact fetch_utf8 53 (.LD .x13 .x6 24#12) rfl (by decide)
                      have hx6_15 : t15.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * i) := by
                        simp [hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx6]
                      have had : t15.getReg .x6 + BitVec.signExtend 64 24#12 = IN_BASE + BitVec.ofNat 64 (8 * (i + 3)) := by
                        rw [hx6_15, addr_add_imm IN_BASE (8 * i) 24 24#12 rfl (by omega), show 8 * i + 24 = 8 * (i + 3) by omega]
                      have hv : isValidAlignedAddr (t15.getReg .x6 + BitVec.signExtend 64 24#12) 8 = true := by
                        rw [had]; exact inBase_valid_dword (i + 3) (by omega)
                      have hst := step_LD t15 .x13 .x6 24#12 hf hv
                      rw [hp15, had, hm15, hmem0 (i + 3) hlt3] at hst
                      simpa [show (CODE_BASE + 212#64) + 4#64 = CODE_BASE + 216#64 by decide] using hst) (by decide)
                    rw [hc15] at hc16; rw [hm15] at hm16; rw [hco15] at hco16
                    have hst16 : stepN 16 s = some t16 :=
                      stepN_trans hst10 (by rw [stepN_cons 5 t10 t11 ht11, stepN_cons 4 t11 t12 ht12, stepN_cons 3 t12 t13 ht13, stepN_cons 2 t13 t14 ht14, stepN_cons 1 t14 t15 ht15, stepN_cons 0 t15 t16 ht16]; rfl)
                    have hb1Eq : getByte xs (i + 1) = (xs[i + 1]'(by omega)).toNat := by simp [getByte, List.getElem?_eq_getElem (show i + 1 < xs.length by omega)]
                    have hb2Eq : getByte xs (i + 2) = (xs[i + 2]'(by omega)).toNat := by simp [getByte, List.getElem?_eq_getElem (show i + 2 < xs.length by omega)]
                    have hb3Eq : getByte xs (i + 3) = (xs[i + 3]'hlt3).toNat := by simp [getByte, List.getElem?_eq_getElem hlt3]
                    -- Inst 54..59: 3 continuation checks
                    obtain ⟨tC1, htC1, hcC1, hmC1, hcoC1, hrC1, hresC1⟩ :=
                      cont_step t16 54 .x9 88#13 (xs[i + 1]'(by omega)) hc16 hp16
                        (by simp [hr16, hr15, hr14]) (hBytes (i + 1) (by omega))
                        (by simp [hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx15])
                        rfl rfl (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
                    rcases hresC1 with ⟨hc1lo, hc1hi, hpC1⟩ | ⟨hnc1, hpC1⟩
                    · obtain ⟨tC2, htC2, hcC2, hmC2, hcoC2, hrC2, hresC2⟩ :=
                        cont_step tC1 56 .x12 80#13 (xs[i + 2]'(by omega)) hcC1 hpC1
                          (by rw [hrC1 .x12 (by decide)]; simp [hr16, hr15]) (hBytes (i + 2) (by omega))
                          (by rw [hrC1 .x15 (by decide)]; simp [hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx15])
                          rfl rfl (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
                      rcases hresC2 with ⟨hc2lo, hc2hi, hpC2⟩ | ⟨hnc2, hpC2⟩
                      · obtain ⟨tC3, htC3, hcC3, hmC3, hcoC3, hrC3, hresC3⟩ :=
                          cont_step tC2 58 .x13 72#13 (xs[i + 3]'hlt3) hcC2 hpC2
                            (by rw [hrC2 .x13 (by decide), hrC1 .x13 (by decide)]; simp [hr16]) (hBytes (i + 3) hlt3)
                            (by rw [hrC2 .x15 (by decide), hrC1 .x15 (by decide)]; simp [hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx15])
                            rfl rfl (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
                        rcases hresC3 with ⟨hc3lo, hc3hi, hpC3⟩ | ⟨hnc3, hpC3⟩
                        · -- Overlong (b0 == 240 => b1 >= 144) & max-scalar (b0 == 244 => b1 <= 143) checks (idx 60..67)
                          have hst22 : stepN 22 s = some tC3 := stepN_trans (stepN_trans (stepN_trans hst16 htC1) htC2) htC3
                          have hregC3 : ∀ r, r ≠ .x30 → tC3.getReg r = t16.getReg r := fun r hr => by
                            rw [hrC3 r hr, hrC2 r hr, hrC1 r hr]
                          have hx8C3 : tC3.getReg .x8 = xs[i]'hiLt := by
                            rw [hregC3 .x8 (by decide)]
                            simp [hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2]
                          have hx9C3 : tC3.getReg .x9 = xs[i + 1]'(by omega) := by
                            rw [hregC3 .x9 (by decide)]; simp [hr16, hr15, hr14]
                          have hchkOv4 : ∃ stOv sOv, stepN stOv tC3 = some sOv ∧
                              sOv.code = loadWords CODE_BASE canonicalUtf8Words ∧ sOv.mem = tC3.mem ∧
                              (∀ r, r ≠ .x30 → sOv.getReg r = tC3.getReg r) ∧
                              sOv.cost.le (tC3.cost + { alu := 2, mem := 0, branch := 2, mulDiv := 0 }) ∧
                              (((getByte xs i = 240 → getByte xs (i + 1) ≥ 144) ∧ sOv.pc = CODE_BASE + 256#64) ∨
                               (getByte xs i = 240 ∧ getByte xs (i + 1) < 144 ∧ sOv.pc = CODE_BASE + 308#64)) := by
                            obtain ⟨u1, hu1, hpu1, hcu1, hmu1, hcou1, hru1⟩ := mk_step_reg (by
                              have hf : tC3.code tC3.pc = some (encode (.ADDI .x30 .x0 240#12)) := by
                                rw [hcC3, hpC3]; exact fetch_utf8 60 (.ADDI .x30 .x0 240#12) rfl (by decide)
                              have hst := step_ADDI tC3 .x30 .x0 240#12 hf
                              rw [hpC3] at hst
                              simpa [show (CODE_BASE + 240#64) + 4#64 = CODE_BASE + 244#64 by decide,
                                     show tC3.getReg .x0 + BitVec.signExtend 64 240#12 = 240#64 by simp] using hst) (by decide)
                            rw [hcC3] at hcu1
                            have hne61 : (u1.getReg .x8 != u1.getReg .x30) = decide (getByte xs i ≠ 240) := by
                              rw [hru1 .x8, hru1 .x30]; simp only [reduceCtorEq, ↓reduceIte, hx8C3]
                              have h240 : (240#64 : Word) = BitVec.ofNat 64 240 := rfl
                              rw [bne, h240, word_beq_ofNat _ 240 (by decide), hb0Eq]
                              by_cases h : (xs[i]'hiLt).toNat = 240 <;> simp [h]
                            by_cases h240 : getByte xs i = 240
                            · obtain ⟨u2, hu2, hpu2, hcu2, hmu2, hcou2, hru2⟩ := mk_step_pc (by
                                have hf : u1.code u1.pc = some (encode (.BNE .x8 .x30 12#13)) := by
                                  rw [hcu1, hpu1]; exact fetch_utf8 61 (.BNE .x8 .x30 12#13) rfl (by decide)
                                have hst := step_BNE u1 .x8 .x30 12#13 hf rfl (fun _ => by rw [hpu1]; decide)
                                rw [hne61, hpu1] at hst; simp [h240] at hst
                                simpa [show (CODE_BASE + 244#64) + 4#64 = CODE_BASE + 248#64 by decide] using hst)
                              rw [hcu1] at hcu2; rw [hmu1] at hmu2; rw [hcou1] at hcou2
                              obtain ⟨u3, hu3, hpu3, hcu3, hmu3, hcou3, hru3⟩ := mk_step_reg (by
                                have hf : u2.code u2.pc = some (encode (.ADDI .x30 .x0 144#12)) := by
                                  rw [hcu2, hpu2]; exact fetch_utf8 62 (.ADDI .x30 .x0 144#12) rfl (by decide)
                                have hst := step_ADDI u2 .x30 .x0 144#12 hf
                                rw [hpu2] at hst
                                simpa [show (CODE_BASE + 248#64) + 4#64 = CODE_BASE + 252#64 by decide,
                                       show u2.getReg .x0 + BitVec.signExtend 64 144#12 = 144#64 by simp] using hst) (by decide)
                              rw [hcu2] at hcu3; rw [hmu2] at hmu3; rw [hcou2] at hcou3
                              have hult63 : BitVec.ult (u3.getReg .x9) (u3.getReg .x30) = decide (getByte xs (i + 1) < 144) := by
                                rw [hru3 .x9, hru3 .x30]; simp only [reduceCtorEq, ↓reduceIte, hru2, hru1, hx9C3]
                                have h144 : (144#64 : Word) = BitVec.ofNat 64 144 := rfl
                                rw [h144, ult_word_imm _ 144 (by decide), hb1Eq]
                              by_cases hlt144 : getByte xs (i + 1) < 144
                              · obtain ⟨u4, hu4, hpu4, hcu4, hmu4, hcou4, hru4⟩ := mk_step_pc (by
                                  have hf : u3.code u3.pc = some (encode (.BLTU .x9 .x30 56#13)) := by
                                    rw [hcu3, hpu3]; exact fetch_utf8 63 (.BLTU .x9 .x30 56#13) rfl (by decide)
                                  have hst := step_BLTU u3 .x9 .x30 56#13 hf rfl (fun _ => by rw [hpu3]; decide)
                                  rw [hult63, hpu3] at hst; simp [hlt144] at hst
                                  simpa [show (CODE_BASE + 252#64) + BitVec.signExtend 64 56#13 = CODE_BASE + 308#64 by decide] using hst)
                                rw [hcu3] at hcu4; rw [hmu3] at hmu4; rw [hcou3] at hcou4
                                refine ⟨4, u4,
                                  by rw [stepN_cons 3 tC3 u1 hu1, stepN_cons 2 u1 u2 hu2, stepN_cons 1 u2 u3 hu3, stepN_cons 0 u3 u4 hu4]; rfl,
                                  hcu4, hmu4, fun r hr => by rw [hru4 r, hru3 r, hru2 r, hru1 r]; simp [hr],
                                  by rw [hcou4]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
                                  Or.inr ⟨h240, hlt144, hpu4⟩⟩
                              · obtain ⟨u4, hu4, hpu4, hcu4, hmu4, hcou4, hru4⟩ := mk_step_pc (by
                                  have hf : u3.code u3.pc = some (encode (.BLTU .x9 .x30 56#13)) := by
                                    rw [hcu3, hpu3]; exact fetch_utf8 63 (.BLTU .x9 .x30 56#13) rfl (by decide)
                                  have hst := step_BLTU u3 .x9 .x30 56#13 hf rfl (fun _ => by rw [hpu3]; decide)
                                  rw [hult63, hpu3] at hst; simp [hlt144] at hst
                                  simpa [show (CODE_BASE + 252#64) + 4#64 = CODE_BASE + 256#64 by decide] using hst)
                                rw [hcu3] at hcu4; rw [hmu3] at hmu4; rw [hcou3] at hcou4
                                refine ⟨4, u4,
                                  by rw [stepN_cons 3 tC3 u1 hu1, stepN_cons 2 u1 u2 hu2, stepN_cons 1 u2 u3 hu3, stepN_cons 0 u3 u4 hu4]; rfl,
                                  hcu4, hmu4, fun r hr => by rw [hru4 r, hru3 r, hru2 r, hru1 r]; simp [hr],
                                  by rw [hcou4]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
                                  Or.inl ⟨fun _ => by omega, hpu4⟩⟩
                            · obtain ⟨u2, hu2, hpu2, hcu2, hmu2, hcou2, hru2⟩ := mk_step_pc (by
                                have hf : u1.code u1.pc = some (encode (.BNE .x8 .x30 12#13)) := by
                                  rw [hcu1, hpu1]; exact fetch_utf8 61 (.BNE .x8 .x30 12#13) rfl (by decide)
                                have hst := step_BNE u1 .x8 .x30 12#13 hf rfl (fun _ => by rw [hpu1]; decide)
                                rw [hne61, hpu1] at hst; simp [h240] at hst
                                simpa [show (CODE_BASE + 244#64) + BitVec.signExtend 64 12#13 = CODE_BASE + 256#64 by decide] using hst)
                              rw [hcu1] at hcu2; rw [hmu1] at hmu2; rw [hcou1] at hcou2
                              refine ⟨2, u2,
                                by rw [stepN_cons 1 tC3 u1 hu1, stepN_cons 0 u1 u2 hu2]; rfl,
                                hcu2, hmu2, fun r hr => by rw [hru2 r, hru1 r]; simp [hr],
                                by rw [hcou2]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
                                Or.inl ⟨fun h => absurd h h240, hpu2⟩⟩
                          obtain ⟨stOv, sOv, hsOv, hcOv, hmOv, hrOv, hcoOv, hresOv⟩ := hchkOv4
                          rcases hresOv with ⟨hOv4Ok, hpOv⟩ | ⟨h240, hlt144, hpOv⟩
                          · have hx8Ov : sOv.getReg .x8 = xs[i]'hiLt := by rw [hrOv .x8 (by decide)]; exact hx8C3
                            have hx9Ov : sOv.getReg .x9 = xs[i + 1]'(by omega) := by rw [hrOv .x9 (by decide)]; exact hx9C3
                            have hchkMax : ∃ stMx sMx, stepN stMx sOv = some sMx ∧
                                sMx.code = loadWords CODE_BASE canonicalUtf8Words ∧ sMx.mem = sOv.mem ∧
                                (∀ r, r ≠ .x30 → sMx.getReg r = sOv.getReg r) ∧
                                sMx.cost.le (sOv.cost + { alu := 2, mem := 0, branch := 2, mulDiv := 0 }) ∧
                                (((getByte xs i = 244 → getByte xs (i + 1) ≤ 143) ∧ sMx.pc = CODE_BASE + 272#64) ∨
                                 (getByte xs i = 244 ∧ getByte xs (i + 1) ≥ 144 ∧ sMx.pc = CODE_BASE + 308#64)) := by
                              obtain ⟨u1, hu1, hpu1, hcu1, hmu1, hcou1, hru1⟩ := mk_step_reg (by
                                have hf : sOv.code sOv.pc = some (encode (.ADDI .x30 .x0 244#12)) := by
                                  rw [hcOv, hpOv]; exact fetch_utf8 64 (.ADDI .x30 .x0 244#12) rfl (by decide)
                                have hst := step_ADDI sOv .x30 .x0 244#12 hf
                                rw [hpOv] at hst
                                simpa [show (CODE_BASE + 256#64) + 4#64 = CODE_BASE + 260#64 by decide,
                                       show sOv.getReg .x0 + BitVec.signExtend 64 244#12 = 244#64 by simp] using hst) (by decide)
                              rw [hcOv] at hcu1
                              have hne65 : (u1.getReg .x8 != u1.getReg .x30) = decide (getByte xs i ≠ 244) := by
                                rw [hru1 .x8, hru1 .x30]; simp only [reduceCtorEq, ↓reduceIte, hx8Ov]
                                have h244 : (244#64 : Word) = BitVec.ofNat 64 244 := rfl
                                rw [bne, h244, word_beq_ofNat _ 244 (by decide), hb0Eq]
                                by_cases h : (xs[i]'hiLt).toNat = 244 <;> simp [h]
                              by_cases h244 : getByte xs i = 244
                              · obtain ⟨u2, hu2, hpu2, hcu2, hmu2, hcou2, hru2⟩ := mk_step_pc (by
                                  have hf : u1.code u1.pc = some (encode (.BNE .x8 .x30 12#13)) := by
                                    rw [hcu1, hpu1]; exact fetch_utf8 65 (.BNE .x8 .x30 12#13) rfl (by decide)
                                  have hst := step_BNE u1 .x8 .x30 12#13 hf rfl (fun _ => by rw [hpu1]; decide)
                                  rw [hne65, hpu1] at hst; simp [h244] at hst
                                  simpa [show (CODE_BASE + 260#64) + 4#64 = CODE_BASE + 264#64 by decide] using hst)
                                rw [hcu1] at hcu2; rw [hmu1] at hmu2; rw [hcou1] at hcou2
                                obtain ⟨u3, hu3, hpu3, hcu3, hmu3, hcou3, hru3⟩ := mk_step_reg (by
                                  have hf : u2.code u2.pc = some (encode (.ADDI .x30 .x0 144#12)) := by
                                    rw [hcu2, hpu2]; exact fetch_utf8 66 (.ADDI .x30 .x0 144#12) rfl (by decide)
                                  have hst := step_ADDI u2 .x30 .x0 144#12 hf
                                  rw [hpu2] at hst
                                  simpa [show (CODE_BASE + 264#64) + 4#64 = CODE_BASE + 268#64 by decide,
                                         show u2.getReg .x0 + BitVec.signExtend 64 144#12 = 144#64 by simp] using hst) (by decide)
                                rw [hcu2] at hcu3; rw [hmu2] at hmu3; rw [hcou2] at hcou3
                                have hult67 : BitVec.ult (u3.getReg .x9) (u3.getReg .x30) = decide (getByte xs (i + 1) ≤ 143) := by
                                  rw [hru3 .x9, hru3 .x30]; simp only [reduceCtorEq, ↓reduceIte, hru2, hru1, hx9Ov]
                                  have h144 : (144#64 : Word) = BitVec.ofNat 64 144 := rfl
                                  rw [h144, ult_word_imm _ 144 (by decide), hb1Eq]
                                  by_cases h : (xs[i + 1]'(by omega)).toNat ≤ 143 <;> simp [h] <;> omega
                                by_cases hle143 : getByte xs (i + 1) ≤ 143
                                · obtain ⟨u4, hu4, hpu4, hcu4, hmu4, hcou4, hru4⟩ := mk_step_pc (by
                                    have hf : u3.code u3.pc = some (encode (.BGEU .x9 .x30 40#13)) := by
                                      rw [hcu3, hpu3]; exact fetch_utf8 67 (.BGEU .x9 .x30 40#13) rfl (by decide)
                                    have hst := step_BGEU u3 .x9 .x30 40#13 hf rfl (fun _ => by rw [hpu3]; decide)
                                    rw [hult67, hpu3] at hst; simp [hle143] at hst
                                    simpa [show (CODE_BASE + 268#64) + 4#64 = CODE_BASE + 272#64 by decide] using hst)
                                  rw [hcu3] at hcu4; rw [hmu3] at hmu4; rw [hcou3] at hcou4
                                  refine ⟨4, u4,
                                    by rw [stepN_cons 3 sOv u1 hu1, stepN_cons 2 u1 u2 hu2, stepN_cons 1 u2 u3 hu3, stepN_cons 0 u3 u4 hu4]; rfl,
                                    hcu4, hmu4, fun r hr => by rw [hru4 r, hru3 r, hru2 r, hru1 r]; simp [hr],
                                    by rw [hcou4]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
                                    Or.inl ⟨fun _ => hle143, hpu4⟩⟩
                                · obtain ⟨u4, hu4, hpu4, hcu4, hmu4, hcou4, hru4⟩ := mk_step_pc (by
                                    have hf : u3.code u3.pc = some (encode (.BGEU .x9 .x30 40#13)) := by
                                      rw [hcu3, hpu3]; exact fetch_utf8 67 (.BGEU .x9 .x30 40#13) rfl (by decide)
                                    have hst := step_BGEU u3 .x9 .x30 40#13 hf rfl (fun _ => by rw [hpu3]; decide)
                                    rw [hult67, hpu3] at hst; simp [hle143] at hst
                                    simpa [show (CODE_BASE + 268#64) + BitVec.signExtend 64 40#13 = CODE_BASE + 308#64 by decide] using hst)
                                  rw [hcu3] at hcu4; rw [hmu3] at hmu4; rw [hcou3] at hcou4
                                  refine ⟨4, u4,
                                    by rw [stepN_cons 3 sOv u1 hu1, stepN_cons 2 u1 u2 hu2, stepN_cons 1 u2 u3 hu3, stepN_cons 0 u3 u4 hu4]; rfl,
                                    hcu4, hmu4, fun r hr => by rw [hru4 r, hru3 r, hru2 r, hru1 r]; simp [hr],
                                    by rw [hcou4]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
                                    Or.inr ⟨h244, by omega, hpu4⟩⟩
                              · obtain ⟨u2, hu2, hpu2, hcu2, hmu2, hcou2, hru2⟩ := mk_step_pc (by
                                  have hf : u1.code u1.pc = some (encode (.BNE .x8 .x30 12#13)) := by
                                    rw [hcu1, hpu1]; exact fetch_utf8 65 (.BNE .x8 .x30 12#13) rfl (by decide)
                                  have hst := step_BNE u1 .x8 .x30 12#13 hf rfl (fun _ => by rw [hpu1]; decide)
                                  rw [hne65, hpu1] at hst; simp [h244] at hst
                                  simpa [show (CODE_BASE + 260#64) + BitVec.signExtend 64 12#13 = CODE_BASE + 272#64 by decide] using hst)
                                rw [hcu1] at hcu2; rw [hmu1] at hmu2; rw [hcou1] at hcou2
                                refine ⟨2, u2,
                                  by rw [stepN_cons 1 sOv u1 hu1, stepN_cons 0 u1 u2 hu2]; rfl,
                                  hcu2, hmu2, fun r hr => by rw [hru2 r, hru1 r]; simp [hr],
                                  by rw [hcou2]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
                                  Or.inl ⟨fun h => absurd h h244, hpu2⟩⟩
                            obtain ⟨stMx, sMx, hsMx, hcMx, hmMx, hrMx, hcoMx, hresMx⟩ := hchkMax
                            have hregMx : ∀ r, r ≠ .x30 → sMx.getReg r = t16.getReg r := fun r hr => by
                              rw [hrMx r hr, hrOv r hr, hregC3 r hr]
                            rcases hresMx with ⟨hMaxOk, hpMx⟩ | ⟨h244, hge144, hpMx⟩
                            · -- Valid 4-byte sequence! Advance by 4
                              obtain ⟨tA, htA, hpA, hcA, hmA, hcoA, hx5A, hx6A, hx7A, hrA⟩ :=
                                advance_step sMx 68 4 4#12 32#12 (BitVec.ofNat 21 (2097152 - 264)) i sc (by omega) (by omega) (by omega)
                                  hcMx hpMx
                                  (by rw [hregMx .x5 (by decide)]; simp [hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx5])
                                  (by rw [hregMx .x6 (by decide)]; simp [hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx6])
                                  (by rw [hregMx .x7 (by decide)]; simp [hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx7])
                                  (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, rfl⟩)))
                              obtain ⟨stR, sR, hsR, hcR, hx1R, hx16R, hcoR, hresR⟩ :=
                                ih (rem' - 3) (by omega) tA (i + 4) (sc + 1) (by omega) (by omega) hcA hpA
                                  (by rw [hrA .x1 (by decide) (by decide) (by decide), hregMx .x1 (by decide)]; simp [hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx1])
                                  hx5A hx6A hx7A
                                  (by rw [hrA .x11 (by decide) (by decide) (by decide), hregMx .x11 (by decide)]; simp [hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx11])
                                  (by rw [hrA .x15 (by decide) (by decide) (by decide), hregMx .x15 (by decide)]; simp [hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx15])
                                  (by rw [hrA .x16 (by decide) (by decide) (by decide), hregMx .x16 (by decide)]; simp [hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx16])
                                  (by rw [hrA .x28 (by decide) (by decide) (by decide), hregMx .x28 (by decide)]; simp [hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx28])
                                  (by rw [hmA, hmMx, hmOv, hmC3, hmC2, hmC1]; exact hm16)
                              refine ⟨22 + stOv + stMx + 4 + stR, sR,
                                stepN_trans (stepN_trans (stepN_trans (stepN_trans hst22 hsOv) hsMx) htA) hsR,
                                hcR, hx1R, hx16R, ?_, ?_⟩
                              · have h1 := hcoR.1; have h2 := hcoR.2.1; have h3 := hcoR.2.2.1; have h4 := hcoR.2.2.2
                                have h5 := hcoMx.1; have h6 := hcoMx.2.1; have h7 := hcoMx.2.2.1; have h8 := hcoMx.2.2.2
                                have h9 := hcoOv.1; have h10 := hcoOv.2.1; have h11 := hcoOv.2.2.1; have h12 := hcoOv.2.2.2
                                rw [hcoA] at h1 h2 h3 h4
                                rw [hcoC3, hcoC2, hcoC1, hco16] at h9 h10 h11 h12
                                refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 ⊢ <;> omega
                              · unfold utf8ScanAux
                                dsimp only
                                have hng : ¬ (i ≥ xs.length) := by omega
                                have hok : i + 3 < xs.length ∧
                                    128 ≤ getByte xs (i + 1) ∧ getByte xs (i + 1) ≤ 191 ∧
                                    128 ≤ getByte xs (i + 2) ∧ getByte xs (i + 2) ≤ 191 ∧
                                    128 ≤ getByte xs (i + 3) ∧ getByte xs (i + 3) ≤ 191 ∧
                                    (getByte xs i = 240 → getByte xs (i + 1) ≥ 144) ∧
                                    (getByte xs i = 244 → getByte xs (i + 1) ≤ 143) := by
                                  refine ⟨hlt3, ?_, ?_, ?_, ?_, ?_, ?_, hOv4Ok, hMaxOk⟩
                                  · rw [hb1Eq]; exact hc1lo
                                  · rw [hb1Eq]; exact hc1hi
                                  · rw [hb2Eq]; exact hc2lo
                                  · rw [hb2Eq]; exact hc2hi
                                  · rw [hb3Eq]; exact hc3lo
                                  · rw [hb3Eq]; exact hc3hi
                                simp only [hng, h1, h2, h3, h4, h5, ↓reduceIte]
                                rw [ite_eq_left_iff.mpr (fun hn => absurd hok hn)]
                                rcases hresR with ⟨c', hc', hpR, hx7R⟩ | ⟨hnone, hpR⟩
                                · left; refine ⟨c' + 1, by rw [hc']; rfl, hpR, ?_⟩
                                  rw [hx7R]; congr 1; omega
                                · right; exact ⟨by rw [hnone]; rfl, hpR⟩
                            · -- OOR > U+10FFFF rejected -> idx 77
                              refine ⟨22 + stOv + stMx, sMx, stepN_trans (stepN_trans hst22 hsOv) hsMx, hcMx,
                                by rw [hregMx .x1 (by decide)]; simp [hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx1],
                                by rw [hregMx .x16 (by decide)]; simp [hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx16],
                                ?_, Or.inr ⟨by
                                  unfold utf8ScanAux
                                  have hng : ¬ (i ≥ xs.length) := by omega
                                  have hbad : ¬ (i + 3 < xs.length ∧ 128 ≤ getByte xs (i + 1) ∧ getByte xs (i + 1) ≤ 191 ∧
                                      128 ≤ getByte xs (i + 2) ∧ getByte xs (i + 2) ≤ 191 ∧
                                      128 ≤ getByte xs (i + 3) ∧ getByte xs (i + 3) ≤ 191 ∧
                                      (getByte xs i = 240 → getByte xs (i + 1) ≥ 144) ∧
                                      (getByte xs i = 244 → getByte xs (i + 1) ≤ 143)) := by
                                    intro ⟨_, _, _, _, _, _, _, _, hmx⟩; have := hmx h244; omega
                                  simp [hng, h1, h2, h3, h4, h5, hbad], hpMx⟩⟩
                              have h5 := hcoMx.1; have h6 := hcoMx.2.1; have h7 := hcoMx.2.2.1; have h8 := hcoMx.2.2.2
                              have h9 := hcoOv.1; have h10 := hcoOv.2.1; have h11 := hcoOv.2.2.1; have h12 := hcoOv.2.2.2
                              rw [hcoC3, hcoC2, hcoC1, hco16] at h9 h10 h11 h12
                              refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at h5 h6 h7 h8 h9 h10 h11 h12 ⊢ <;> omega
                          · -- Overlong 4-byte rejected -> idx 77
                            refine ⟨22 + stOv, sOv, stepN_trans hst22 hsOv, hcOv,
                              by rw [hrOv .x1 (by decide), hregC3 .x1 (by decide)]; simp [hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx1],
                              by rw [hrOv .x16 (by decide), hregC3 .x16 (by decide)]; simp [hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx16],
                              ?_, Or.inr ⟨by
                                unfold utf8ScanAux
                                have hng : ¬ (i ≥ xs.length) := by omega
                                have hbad : ¬ (i + 3 < xs.length ∧ 128 ≤ getByte xs (i + 1) ∧ getByte xs (i + 1) ≤ 191 ∧
                                    128 ≤ getByte xs (i + 2) ∧ getByte xs (i + 2) ≤ 191 ∧
                                    128 ≤ getByte xs (i + 3) ∧ getByte xs (i + 3) ≤ 191 ∧
                                    (getByte xs i = 240 → getByte xs (i + 1) ≥ 144) ∧
                                    (getByte xs i = 244 → getByte xs (i + 1) ≤ 143)) := by
                                  intro ⟨_, _, _, _, _, _, _, hov, _⟩; have := hov h240; omega
                                simp [hng, h1, h2, h3, h4, h5, hbad], hpOv⟩⟩
                            have h9 := hcoOv.1; have h10 := hcoOv.2.1; have h11 := hcoOv.2.2.1; have h12 := hcoOv.2.2.2
                            rw [hcoC3, hcoC2, hcoC1, hco16] at h9 h10 h11 h12
                            refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at h9 h10 h11 h12 ⊢ <;> omega
                        · -- Invalid b3 -> reject
                          refine ⟨16 + 2 + 2 + 2, tC3, stepN_trans (stepN_trans (stepN_trans hst16 htC1) htC2) htC3, hcC3,
                            by rw [hrC3 .x1 (by decide), hrC2 .x1 (by decide), hrC1 .x1 (by decide)]; simp [hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx1],
                            by rw [hrC3 .x16 (by decide), hrC2 .x16 (by decide), hrC1 .x16 (by decide)]; simp [hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx16],
                            by rw [hcoC3, hcoC2, hcoC1, hco16]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
                            Or.inr ⟨by
                              unfold utf8ScanAux
                              have hng : ¬ (i ≥ xs.length) := by omega
                              have hbad : ¬ (i + 3 < xs.length ∧ 128 ≤ getByte xs (i + 1) ∧ getByte xs (i + 1) ≤ 191 ∧
                                  128 ≤ getByte xs (i + 2) ∧ getByte xs (i + 2) ≤ 191 ∧
                                  128 ≤ getByte xs (i + 3) ∧ getByte xs (i + 3) ≤ 191 ∧
                                  (getByte xs i = 240 → getByte xs (i + 1) ≥ 144) ∧
                                  (getByte xs i = 244 → getByte xs (i + 1) ≤ 143)) := by
                                rw [hb3Eq]; intro ⟨_, _, _, _, _, a, b, _, _⟩; exact hnc3 ⟨a, b⟩
                              simp [hng, h1, h2, h3, h4, h5, hbad], hpC3⟩⟩
                      · -- Invalid b2 -> reject
                        refine ⟨16 + 2 + 2, tC2, stepN_trans (stepN_trans hst16 htC1) htC2, hcC2,
                          by rw [hrC2 .x1 (by decide), hrC1 .x1 (by decide)]; simp [hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx1],
                          by rw [hrC2 .x16 (by decide), hrC1 .x16 (by decide)]; simp [hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx16],
                          by rw [hcoC2, hcoC1, hco16]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
                          Or.inr ⟨by
                            unfold utf8ScanAux
                            have hng : ¬ (i ≥ xs.length) := by omega
                            have hbad : ¬ (i + 3 < xs.length ∧ 128 ≤ getByte xs (i + 1) ∧ getByte xs (i + 1) ≤ 191 ∧
                                128 ≤ getByte xs (i + 2) ∧ getByte xs (i + 2) ≤ 191 ∧
                                128 ≤ getByte xs (i + 3) ∧ getByte xs (i + 3) ≤ 191 ∧
                                (getByte xs i = 240 → getByte xs (i + 1) ≥ 144) ∧
                                (getByte xs i = 244 → getByte xs (i + 1) ≤ 143)) := by
                              rw [hb2Eq]; intro ⟨_, _, _, a, b, _, _, _, _⟩; exact hnc2 ⟨a, b⟩
                            simp [hng, h1, h2, h3, h4, h5, hbad], hpC2⟩⟩
                    · -- Invalid b1 -> reject
                      refine ⟨16 + 2, tC1, stepN_trans hst16 htC1, hcC1,
                        by rw [hrC1 .x1 (by decide)]; simp [hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx1],
                        by rw [hrC1 .x16 (by decide)]; simp [hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx16],
                        by rw [hcoC1, hco16]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
                        Or.inr ⟨by
                          unfold utf8ScanAux
                          have hng : ¬ (i ≥ xs.length) := by omega
                          have hbad : ¬ (i + 3 < xs.length ∧ 128 ≤ getByte xs (i + 1) ∧ getByte xs (i + 1) ≤ 191 ∧
                              128 ≤ getByte xs (i + 2) ∧ getByte xs (i + 2) ≤ 191 ∧
                              128 ≤ getByte xs (i + 3) ∧ getByte xs (i + 3) ≤ 191 ∧
                              (getByte xs i = 240 → getByte xs (i + 1) ≥ 144) ∧
                              (getByte xs i = 244 → getByte xs (i + 1) ≤ 143)) := by
                            rw [hb1Eq]; intro ⟨_, a, b, _, _, _, _, _, _⟩; exact hnc1 ⟨a, b⟩
                          simp [hng, h1, h2, h3, h4, h5, hbad], hpC1⟩⟩
                  · -- Truncated 4-byte -> reject
                    obtain ⟨t13, ht13, hp13, hc13, _, hco13, hr13⟩ := mk_step_pc (by
                      have hf : t12.code t12.pc = some (encode (.BGEU .x31 .x11 108#13)) := by
                        rw [hc12, hp12]; exact fetch_utf8 50 (.BGEU .x31 .x11 108#13) rfl (by decide)
                      have hst := step_BGEU t12 .x31 .x11 108#13 hf rfl (fun _ => by rw [hp12]; decide)
                      rw [hult50, hp12] at hst; simp [hlt3] at hst
                      simpa [show (CODE_BASE + 200#64) + BitVec.signExtend 64 108#13 = CODE_BASE + 308#64 by decide] using hst)
                    rw [hc12] at hc13; rw [hco12] at hco13
                    refine ⟨10 + 3, t13,
                      stepN_trans hst10 (by rw [stepN_cons 2 t10 t11 ht11, stepN_cons 1 t11 t12 ht12, stepN_cons 0 t12 t13 ht13]; rfl),
                      hc13, by simp [hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx1],
                      by simp [hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx16],
                      by rw [hco13]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
                      Or.inr ⟨by unfold utf8ScanAux; (have hng : ¬ (i ≥ xs.length) := by omega); simp [hng, h1, h2, h3, h4, h5, hlt3], hp13⟩⟩
                · -- b0 >= 245 (0xF5..0xFF) -> reject
                  obtain ⟨t11, ht11, hp11, hc11, _, hco11, hr11⟩ := mk_step_pc (by
                    have hf : t10.code t10.pc = some (encode (.BGEU .x8 .x30 116#13)) := by
                      rw [hc10, hp10]; exact fetch_utf8 48 (.BGEU .x8 .x30 116#13) rfl (by decide)
                    have hst := step_BGEU t10 .x8 .x30 116#13 hf rfl (fun _ => by rw [hp10]; decide)
                    rw [hult48, hp10] at hst; simp [h5] at hst
                    simpa [show (CODE_BASE + 192#64) + BitVec.signExtend 64 116#13 = CODE_BASE + 308#64 by decide] using hst)
                  rw [hc10] at hc11; rw [hco10] at hco11
                  refine ⟨10 + 1, t11, stepN_trans hst10 (by rw [stepN_cons 0 t10 t11 ht11]; rfl),
                    hc11, by simp [hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx1],
                    by simp [hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx16],
                    by rw [hco11]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
                    Or.inr ⟨by unfold utf8ScanAux; (have hng : ¬ (i ≥ xs.length) := by omega); simp [hng, h1, h2, h3, h4, h5], hp11⟩⟩
  obtain ⟨stL, sL, hsL, hcL, hx1L, hx16L, hcoL, hresL⟩ :=
    hloop xs.length s5 0 0 (by omega) (by omega) hc5 hp5
      (by simp [hr5, hr4, hr3, hr2, hr1]; rfl)
      (by simp [hr5, hr4, hr3, hr2, hr1])
      (by simp [hr5, hr4, hr3, hr2])
      (by simp [hr5, hr4, hr3])
      (by simp [hr5, hr4, hr3, hr2, hr1]; rfl)
      (by simp [hr5, hr4])
      (by simp [hr5, hr4, hr3, hr2, hr1]; rfl)
      (by rw [hr5]; rfl) hm5
  rcases hresL with ⟨c, hscan, hpL, hx7L⟩ | ⟨hnone, hpL⟩
  · obtain ⟨sF, hsF, hpF, hx10F, hx11F, hm0F, hm8F⟩ :=
      hepiAcc sL c hcL hpL hx1L hx16L (by simpa using hx7L)
    refine ⟨5 + stL + 5, sF, stepN_trans (stepN_trans hpro5 hsL) hsF, hpF,
      (fun c' hc' => by
        unfold utf8ValidWords at hc'
        have hEq : c = c' := Option.some.inj (hscan.symm.trans hc')
        subst hEq; exact ⟨hx11F, hx10F, hm0F, hm8F⟩),
      (fun hno => by unfold utf8ValidWords at hno; rw [hno] at hscan; cases hscan)⟩
  · obtain ⟨sF, hsF, hpF, hx10F, hx11F, hm0F, hm8F⟩ := hepiRej sL hcL hpL hx1L hx16L
    refine ⟨5 + stL + 5, sF, stepN_trans (stepN_trans hpro5 hsL) hsF, hpF,
      (fun c' hc' => by unfold utf8ValidWords at hc'; rw [hnone] at hc'; cases hc'),
      (fun _ => ⟨hx11F, hx10F, hm0F, hm8F⟩)⟩

private theorem canonical_utf8_rv64_rejects_concrete (xs : List Word)
    (hLen : xs.length ≤ 1024) (hBytes : ∀ i (hi : i < xs.length), (xs[i]'hi).toNat ≤ 255)
    (hInv : utf8ValidWords xs = none)
    (entropyTape : Nat → Word) (seedOpstTape : Nat → SeedOpst) :
    ∃ st s', stepN st (initPureStateAtFrame standardFrame canonicalUtf8Words
      { arrays := [xs], scalars := [] } entropyTape seedOpstTape) = some s' ∧
      s'.pc = HALT_ADDR ∧ s'.getReg .x11 = 1#64 ∧ readDword s'.mem OUT_BASE = 1#64 := by
  obtain ⟨st, s', hs', hp', _, hrej⟩ :=
    canonical_utf8_rv64_correct xs hLen hBytes entropyTape seedOpstTape
  obtain ⟨hx11, _, hm0, _⟩ := hrej hInv
  exact ⟨st, s', hs', hp', hx11, hm0⟩

/-- Concrete RV64IM negative refutations: overlong 2-byte (`0xC0 0x80`, `0xC1 0xBF`),
    3-byte (`0xE0 0x80 0x80`, `0xE0 0x9F 0xBF`), and 4-byte (`0xF0 0x80 0x80 0x80`, `0xF0 0x8F 0xBF 0xBF`). -/
theorem canonical_utf8_rv64_rejects_overlong_witnesses
    (entropyTape : Nat → Word) (seedOpstTape : Nat → SeedOpst) :
    utf8ValidWords [0xC0#64, 0x80#64] = none ∧
    utf8ValidWords [0xC1#64, 0xBF#64] = none ∧
    utf8ValidWords [0xE0#64, 0x80#64, 0x80#64] = none ∧
    utf8ValidWords [0xE0#64, 0x9F#64, 0xBF#64] = none ∧
    utf8ValidWords [0xF0#64, 0x80#64, 0x80#64, 0x80#64] = none ∧
    utf8ValidWords [0xF0#64, 0x8F#64, 0xBF#64, 0xBF#64] = none ∧
    (∃ st s', stepN st (initPureStateAtFrame standardFrame canonicalUtf8Words
      { arrays := [[0xC0#64, 0x80#64]], scalars := [] } entropyTape seedOpstTape) = some s' ∧
      s'.pc = HALT_ADDR ∧ s'.getReg .x11 = 1#64 ∧ readDword s'.mem OUT_BASE = 1#64) ∧
    (∃ st s', stepN st (initPureStateAtFrame standardFrame canonicalUtf8Words
      { arrays := [[0xE0#64, 0x80#64, 0x80#64]], scalars := [] } entropyTape seedOpstTape) = some s' ∧
      s'.pc = HALT_ADDR ∧ s'.getReg .x11 = 1#64 ∧ readDword s'.mem OUT_BASE = 1#64) ∧
    (∃ st s', stepN st (initPureStateAtFrame standardFrame canonicalUtf8Words
      { arrays := [[0xF0#64, 0x80#64, 0x80#64, 0x80#64]], scalars := [] } entropyTape seedOpstTape) = some s' ∧
      s'.pc = HALT_ADDR ∧ s'.getReg .x11 = 1#64 ∧ readDword s'.mem OUT_BASE = 1#64) := by
  refine ⟨by simp [utf8ValidWords, utf8ScanAux, getByte], by simp [utf8ValidWords, utf8ScanAux, getByte],
          by simp [utf8ValidWords, utf8ScanAux, getByte], by simp [utf8ValidWords, utf8ScanAux, getByte],
          by simp [utf8ValidWords, utf8ScanAux, getByte], by simp [utf8ValidWords, utf8ScanAux, getByte], ?_, ?_, ?_⟩
  · exact canonical_utf8_rv64_rejects_concrete [0xC0#64, 0x80#64] (by decide)
      (by intro i hi; match i, hi with | 0, _ => simp | 1, _ => simp) (by simp [utf8ValidWords, utf8ScanAux, getByte]) entropyTape seedOpstTape
  · exact canonical_utf8_rv64_rejects_concrete [0xE0#64, 0x80#64, 0x80#64] (by decide)
      (by intro i hi; match i, hi with | 0, _ => simp | 1, _ => simp | 2, _ => simp) (by simp [utf8ValidWords, utf8ScanAux, getByte]) entropyTape seedOpstTape
  · exact canonical_utf8_rv64_rejects_concrete [0xF0#64, 0x80#64, 0x80#64, 0x80#64] (by decide)
      (by intro i hi; match i, hi with | 0, _ => simp | 1, _ => simp | 2, _ => simp | 3, _ => simp) (by simp [utf8ValidWords, utf8ScanAux, getByte]) entropyTape seedOpstTape

/-- Concrete RV64IM negative refutations: UTF-16 surrogates `U+D800` (`0xED 0xA0 0x80`) and
    `U+DFFF` (`0xED 0xBF 0xBF`). -/
theorem canonical_utf8_rv64_rejects_surrogate_witnesses
    (entropyTape : Nat → Word) (seedOpstTape : Nat → SeedOpst) :
    utf8ValidWords [0xED#64, 0xA0#64, 0x80#64] = none ∧
    utf8ValidWords [0xED#64, 0xBF#64, 0xBF#64] = none ∧
    (∃ st s', stepN st (initPureStateAtFrame standardFrame canonicalUtf8Words
      { arrays := [[0xED#64, 0xA0#64, 0x80#64]], scalars := [] } entropyTape seedOpstTape) = some s' ∧
      s'.pc = HALT_ADDR ∧ s'.getReg .x11 = 1#64 ∧ readDword s'.mem OUT_BASE = 1#64) ∧
    (∃ st s', stepN st (initPureStateAtFrame standardFrame canonicalUtf8Words
      { arrays := [[0xED#64, 0xBF#64, 0xBF#64]], scalars := [] } entropyTape seedOpstTape) = some s' ∧
      s'.pc = HALT_ADDR ∧ s'.getReg .x11 = 1#64 ∧ readDword s'.mem OUT_BASE = 1#64) := by
  refine ⟨by simp [utf8ValidWords, utf8ScanAux, getByte], by simp [utf8ValidWords, utf8ScanAux, getByte], ?_, ?_⟩
  · exact canonical_utf8_rv64_rejects_concrete [0xED#64, 0xA0#64, 0x80#64] (by decide)
      (by intro i hi; match i, hi with | 0, _ => simp | 1, _ => simp | 2, _ => simp) (by simp [utf8ValidWords, utf8ScanAux, getByte]) entropyTape seedOpstTape
  · exact canonical_utf8_rv64_rejects_concrete [0xED#64, 0xBF#64, 0xBF#64] (by decide)
      (by intro i hi; match i, hi with | 0, _ => simp | 1, _ => simp | 2, _ => simp) (by simp [utf8ValidWords, utf8ScanAux, getByte]) entropyTape seedOpstTape

/-- Concrete RV64IM negative refutations: out-of-range scalars `> U+10FFFF` (`0xF4 0x90 0x80 0x80`,
    `0xF5 0x80 0x80 0x80`, `0xFF`), truncated sequences, and stray continuations. -/
theorem canonical_utf8_rv64_rejects_oor_truncated_stray
    (entropyTape : Nat → Word) (seedOpstTape : Nat → SeedOpst) :
    utf8ValidWords [0xF4#64, 0x90#64, 0x80#64, 0x80#64] = none ∧
    utf8ValidWords [0xF5#64, 0x80#64, 0x80#64, 0x80#64] = none ∧
    utf8ValidWords [0xFF#64] = none ∧
    utf8ValidWords [0xC2#64] = none ∧
    utf8ValidWords [0xE2#64, 0x82#64] = none ∧
    utf8ValidWords [0xF0#64, 0x9F#64, 0x98#64] = none ∧
    utf8ValidWords [0x80#64] = none ∧
    utf8ValidWords [0x41#64, 0x80#64] = none ∧
    (∃ st s', stepN st (initPureStateAtFrame standardFrame canonicalUtf8Words
      { arrays := [[0xF4#64, 0x90#64, 0x80#64, 0x80#64]], scalars := [] } entropyTape seedOpstTape) = some s' ∧
      s'.pc = HALT_ADDR ∧ s'.getReg .x11 = 1#64 ∧ readDword s'.mem OUT_BASE = 1#64) ∧
    (∃ st s', stepN st (initPureStateAtFrame standardFrame canonicalUtf8Words
      { arrays := [[0xE2#64, 0x82#64]], scalars := [] } entropyTape seedOpstTape) = some s' ∧
      s'.pc = HALT_ADDR ∧ s'.getReg .x11 = 1#64 ∧ readDword s'.mem OUT_BASE = 1#64) ∧
    (∃ st s', stepN st (initPureStateAtFrame standardFrame canonicalUtf8Words
      { arrays := [[0x41#64, 0x80#64]], scalars := [] } entropyTape seedOpstTape) = some s' ∧
      s'.pc = HALT_ADDR ∧ s'.getReg .x11 = 1#64 ∧ readDword s'.mem OUT_BASE = 1#64) := by
  refine ⟨by simp [utf8ValidWords, utf8ScanAux, getByte], by simp [utf8ValidWords, utf8ScanAux, getByte],
          by simp [utf8ValidWords, utf8ScanAux, getByte], by simp [utf8ValidWords, utf8ScanAux, getByte],
          by simp [utf8ValidWords, utf8ScanAux, getByte], by simp [utf8ValidWords, utf8ScanAux, getByte],
          by simp [utf8ValidWords, utf8ScanAux, getByte], by simp [utf8ValidWords, utf8ScanAux, getByte], ?_, ?_, ?_⟩
  · exact canonical_utf8_rv64_rejects_concrete [0xF4#64, 0x90#64, 0x80#64, 0x80#64] (by decide)
      (by intro i hi; match i, hi with | 0, _ => simp | 1, _ => simp | 2, _ => simp | 3, _ => simp) (by simp [utf8ValidWords, utf8ScanAux, getByte]) entropyTape seedOpstTape
  · exact canonical_utf8_rv64_rejects_concrete [0xE2#64, 0x82#64] (by decide)
      (by intro i hi; match i, hi with | 0, _ => simp | 1, _ => simp) (by simp [utf8ValidWords, utf8ScanAux, getByte]) entropyTape seedOpstTape
  · exact canonical_utf8_rv64_rejects_concrete [0x41#64, 0x80#64] (by decide)
      (by intro i hi; match i, hi with | 0, _ => simp | 1, _ => simp) (by simp [utf8ValidWords, utf8ScanAux, getByte]) entropyTape seedOpstTape

/-- Concrete RV64IM positive witness: 1-, 2-, 3- (around surrogate boundary `U+D7FF`/`U+E000`),
    and 4-byte (`U+10000` and `U+10FFFF`) valid UTF-8 scalars validate with count 7. -/
theorem canonical_utf8_rv64_accepts_all_widths
    (entropyTape : Nat → Word) (seedOpstTape : Nat → SeedOpst) :
    let xs : List Word :=
      [0x7F#64,
       0xC2#64, 0x80#64,
       0xE0#64, 0xA0#64, 0x80#64,
       0xED#64, 0x9F#64, 0xBF#64,
       0xEE#64, 0x80#64, 0x80#64,
       0xF0#64, 0x90#64, 0x80#64, 0x80#64,
       0xF4#64, 0x8F#64, 0xBF#64, 0xBF#64]
    ∃ st s', stepN st (initPureStateAtFrame standardFrame canonicalUtf8Words
      { arrays := [xs], scalars := [] } entropyTape seedOpstTape) = some s' ∧
      s'.pc = HALT_ADDR ∧ s'.getReg .x11 = 0#64 ∧ s'.getReg .x10 = 7#64 ∧
      readDword s'.mem OUT_BASE = 0#64 ∧ readDword s'.mem (OUT_BASE + 8#64) = 7#64 := by
  intro xs
  obtain ⟨st, s', hs', hp', hacc, _⟩ :=
    canonical_utf8_rv64_correct xs (by decide)
      (by intro i hi
          have h20 : xs.length = 20 := rfl
          rw [h20] at hi
          match i, hi with
          | 0, _ => simp [xs] | 1, _ => simp [xs] | 2, _ => simp [xs] | 3, _ => simp [xs] | 4, _ => simp [xs]
          | 5, _ => simp [xs] | 6, _ => simp [xs] | 7, _ => simp [xs] | 8, _ => simp [xs] | 9, _ => simp [xs]
          | 10, _ => simp [xs] | 11, _ => simp [xs] | 12, _ => simp [xs] | 13, _ => simp [xs] | 14, _ => simp [xs]
          | 15, _ => simp [xs] | 16, _ => simp [xs] | 17, _ => simp [xs] | 18, _ => simp [xs] | 19, _ => simp [xs]
          | _ + 20, h => omega)
      entropyTape seedOpstTape
  obtain ⟨hx11, hx10, hm0, hm8⟩ := hacc 7 (by simp [xs, utf8ValidWords, utf8ScanAux, getByte])
  exact ⟨st, s', hs', hp', hx11, hx10, hm0, hm8⟩

/-! ============================================================================
    4. Bounded 256-Entry Keyed Map (`map_256`, 94 RV64IM words)
    ============================================================================ -/

/-- Exact 94-word RV64IM machine code for `map_256`. -/
def map256Words : List (BitVec 32) :=
  [0x00359293#32, 0x00550333#32, 0x00000393#32, 0x00050e13#32, 0x00b3fe63#32, 0x000e3e83#32, 0x0eee8463#32, 0x01d76863#32, 0x00138393#32, 0x008e0e13#32, 0xfeb3e6e3#32, 0x00069c63#32, 0x00000513#32, 0x00100593#32, 0x00b83023#32, 0x00a83423#32, 0x00008067#32, 0x10000f13#32, 0x0be5f263#32, 0x00158413#32, 0x00083023#32, 0x00883423#32, 0x01080493#32, 0x00341f13#32, 0x01e48fb3#32, 0x00000e13#32, 0x027e7863#32, 0x003e1f13#32, 0x01e50633#32, 0x00063e83#32, 0x01e48633#32, 0x01d63023#32, 0x01e30633#32, 0x00063e83#32, 0x01ef8633#32, 0x01d63023#32, 0x001e0e13#32, 0xfc7e6ce3#32, 0x00339f13#32, 0x01e48633#32, 0x00e63023#32, 0x01ef8633#32, 0x00f63023#32, 0x00038e13#32, 0x02be7863#32, 0x003e1f13#32, 0x01e50633#32, 0x00063e83#32, 0x01e48633#32, 0x01d63423#32, 0x01e30633#32, 0x00063e83#32, 0x01ef8633#32, 0x01d63423#32, 0x001e0e13#32, 0xfcbe6ce3#32, 0x00040513#32, 0x00000593#32, 0x00008067#32, 0x10000513#32, 0x00100593#32, 0x00b83023#32, 0x00a83423#32, 0x00008067#32, 0x02069263#32, 0x00339f13#32, 0x01e30633#32, 0x00063e83#32, 0x00083023#32, 0x01d83423#32, 0x000e8513#32, 0x00000593#32, 0x00008067#32, 0x00083023#32, 0x00b83423#32, 0x01080493#32, 0x00548fb3#32, 0x00000e13#32, 0x003e1f13#32, 0x01e50633#32, 0x00063e83#32, 0x01e48633#32, 0x01d63023#32, 0x01e30633#32, 0x00063e83#32, 0x007e1463#32, 0x00078e93#32, 0x01ef8633#32, 0x01d63023#32, 0x001e0e13#32, 0xfcbe68e3#32, 0x00058513#32, 0x00000593#32, 0x00008067#32]

private theorem fetch_map (k : Nat) (i : Instr)
    (hk : map256Words[k]? = some (encode i)) (hb : 4 * k < 2 ^ 64) :
    loadWords CODE_BASE map256Words (CODE_BASE + BitVec.ofNat 64 (4 * k)) = some (encode i) :=
  fetch_word map256Words k i hk hb

private theorem ofNat_add_1_map (k : Nat) (hk : k + 1 < 2 ^ 64) :
    BitVec.ofNat 64 k + BitVec.signExtend 64 1#12 = BitVec.ofNat 64 (k + 1) :=
  ofNat_add_imm k 1 1#12 rfl hk

/-- Canonical strict unsigned order on 64-bit keys (`Word`) for `BoundedMap`. -/
def wordStrictOrder : DecStrictOrder Word where
  lt a b := decide (a.toNat < b.toNat)
  irrefl a := by simp
  trans a b c hab hbc := by
    simp only [decide_eq_true_eq] at hab hbc ⊢; omega
  trichotomy a b := by
    by_cases h1 : a.toNat < b.toNat
    · exact Or.inl (decide_eq_true h1)
    · by_cases h2 : b.toNat < a.toNat
      · exact Or.inr (Or.inr (decide_eq_true h2))
      · exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq (by omega)))

/-- 256-entry bounded canonical sorted map over 64-bit keys and values (`BoundedMap`). -/
abbrev Map256 := BoundedMap Word Word wordStrictOrder 256

/-- Direct `BoundedMap` closed-map frame preservation: inserting `(k, v)` preserves all other keys. -/
theorem map256_insert_preserves_frame (m m' : Map256) (k v : Word)
    (h : m.insert k v = .ok m') :
    m'.lookup k = some v ∧ ∀ k', k' ≠ k → m'.lookup k' = m.lookup k' :=
  ⟨m.insert_lookup_self h, fun _ hne => m.insert_lookup_other h hne⟩

/-- Direct `BoundedMap` capacity-257 rejection: inserting a fresh key at size 256 returns `MapErr.full`. -/
theorem map256_rejects_entry_257 (m : Map256) (k v : Word)
    (hfull : m.size = 256) (hfresh : m.lookup k = none) :
    m.insert k v = .error .full :=
  m.insert_full_rejects k v hfull hfresh

/-- Direct `BoundedMap` overwrite-at-256: updating an existing key at size 256 succeeds and preserves size. -/
theorem map256_overwrite_at_full (m : Map256) (k v0 v : Word)
    (hfull : m.size = 256) (hex : m.lookup k = some v0) :
    ∃ m', m.insert k v = .ok m' ∧ m'.size = 256 ∧ m'.lookup k = some v := by
  obtain ⟨m', hins, hsz, hself⟩ := m.insert_overwrite_at_cap k v0 v hex
  exact ⟨m', hins, hsz.trans hfull, hself⟩

private theorem strictlySorted_idx_lt : ∀ (xs : List (Word × Word)),
    StrictlySorted wordStrictOrder.lt xs →
    ∀ i (hi : i + 1 < xs.length), (xs[i]'(by omega)).1.toNat < (xs[i + 1]'hi).1.toNat
  | [], _, _, hi => by simp at hi
  | [_], _, _, hi => by simp at hi
  | (k1, v1) :: (k2, v2) :: rest, hsort, i, hi => by
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, List.getElem_cons_succ]
      have h12 : wordStrictOrder.lt k1 k2 = true := hsort.1
      simpa [wordStrictOrder] using h12
    | succ i' =>
      simp only [List.getElem_cons_succ]
      exact strictlySorted_idx_lt ((k2, v2) :: rest) hsort.2 i' (by simp at hi ⊢; omega)

private theorem map256_keys_sorted (m : Map256) :
    ∀ i (hi : i + 1 < m.keys.length), (m.keys[i]'(by omega)).toNat < (m.keys[i + 1]'hi).toNat := by
  intro i hi
  simp only [BoundedMap.keys, List.length_map] at hi
  simp only [BoundedMap.keys, List.getElem_map]
  exact strictlySorted_idx_lt m.entries m.sorted i hi

private theorem map256_lookup_some_iff_idx (m : Map256) (k v : Word) :
    m.lookup k = some v ↔ ∃ (i : Nat) (hi : i < m.keys.length), m.keys[i]'hi = k ∧ m.values[i]'(by simpa [BoundedMap.keys, BoundedMap.values] using hi) = v := by
  rw [m.lookup_some_iff_mem]
  constructor
  · intro hmem
    obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hmem
    refine ⟨i, by simp [BoundedMap.keys]; exact hi, ?_, ?_⟩
    · simp [BoundedMap.keys, heq]
    · simp [BoundedMap.values, heq]
  · rintro ⟨i, hi, hk, hv⟩
    have hi' : i < m.entries.length := by simpa [BoundedMap.keys] using hi
    have hpair : m.entries[i]'hi' = (k, v) := by
      apply Prod.ext
      · simpa [BoundedMap.keys] using hk
      · simpa [BoundedMap.values] using hv
    rw [← hpair]
    exact List.getElem_mem hi'

private theorem map256_lookup_none_iff_not_mem (m : Map256) (k : Word) :
    m.lookup k = none ↔ ¬ ∃ (i : Nat) (hi : i < m.keys.length), m.keys[i]'hi = k := by
  constructor
  · rintro hno ⟨i, hi, hk⟩
    have hsome := (map256_lookup_some_iff_idx m k (m.values[i]'(by simpa [BoundedMap.keys, BoundedMap.values] using hi))).mpr ⟨i, hi, hk, rfl⟩
    rw [hno] at hsome; cases hsome
  · intro hno
    cases hlu : m.lookup k with
    | none => rfl
    | some v =>
      obtain ⟨i, hi, hk, _⟩ := (map256_lookup_some_iff_idx m k v).mp hlu
      exact absurd ⟨i, hi, hk⟩ hno

private theorem map256_insert_fresh_ok (m : Map256) (k v : Word)
    (hlt : m.size < 256) (hfresh : m.lookup k = none) :
    ∃ m', m.insert k v = .ok m' ∧ m'.size = m.size + 1 := by
  unfold BoundedMap.insert
  have hrep : ¬ (BoundedMap.insertEntries wordStrictOrder k v m.entries).2 = true := by
    intro ht
    have hsome : (m.lookup k).isSome = true := by
      cases hlu : m.lookup k with
      | none =>
        exfalso
        -- insertEntries replaced = true implies key was already in entries
        have : (BoundedMap.insertEntries wordStrictOrder k v m.entries).2 = false := by
          clear ht
          suffices ∀ (xs : List (Word × Word)), BoundedMap.lookupEntries wordStrictOrder k xs = none →
              (BoundedMap.insertEntries wordStrictOrder k v xs).2 = false from this m.entries hlu
          intro xs
          induction xs with
          | nil => intro _; rfl
          | cons hd tl ih =>
            rcases hd with ⟨k1, v1⟩
            intro hnone
            unfold BoundedMap.lookupEntries at hnone
            unfold BoundedMap.insertEntries
            cases h1 : wordStrictOrder.lt k k1 with
            | true => simp
            | false =>
              simp only [h1, Bool.false_eq_true, ↓reduceIte] at hnone ⊢
              cases h2 : wordStrictOrder.lt k1 k with
              | true => simp only [h2, ↓reduceIte] at hnone ⊢; exact ih hnone
              | false => simp [h2] at hnone
        rw [this] at ht; cases ht
      | some _ => rfl
    rw [hfresh] at hsome; cases hsome
  have hltE : m.entries.length < 256 := hlt
  simp only [hrep, hltE, ↓reduceDIte]
  refine ⟨_, rfl, ?_⟩
  unfold BoundedMap.size
  suffices ∀ (xs : List (Word × Word)), (BoundedMap.insertEntries wordStrictOrder k v xs).2 = false →
      (BoundedMap.insertEntries wordStrictOrder k v xs).1.length = xs.length + 1 from
    this m.entries (Bool.eq_false_iff.mpr hrep)
  intro xs
  induction xs with
  | nil => intro _; rfl
  | cons hd tl ih =>
    rcases hd with ⟨k1, v1⟩
    unfold BoundedMap.insertEntries
    cases wordStrictOrder.lt k k1 with
    | true => intro _; rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases wordStrictOrder.lt k1 k with
      | true => simp only [↓reduceIte, List.length_cons]; intro hf; exact congrArg Nat.succ (ih hf)
      | false => intro hf; cases hf

private theorem strictlySorted_lt (ks : List Word)
    (hSort : ∀ i (hi : i + 1 < ks.length), (ks[i]'(by omega)).toNat < (ks[i + 1]'hi).toNat) :
    ∀ i j (hi : i < ks.length) (hj : j < ks.length), i < j → (ks[i]'hi).toNat < (ks[j]'hj).toNat := by
  intro i j hi hj hlt
  induction j with
  | zero => omega
  | succ j' ih =>
    by_cases heq : i = j'
    · subst heq; exact hSort i hj
    · have h1 := ih (by omega) (by omega)
      have h2 := hSort j' hj
      omega

-- 1-step evaluator helpers

private theorem costVec_ext (a b : CostVec)
    (h1 : a.alu = b.alu) (h2 : a.mem = b.mem) (h3 : a.branch = b.branch) (h4 : a.mulDiv = b.mulDiv) :
    a = b := by cases a; cases b; simp_all

private theorem cost_add_alu (a b : CostVec) : (a + b).alu = a.alu + b.alu := rfl
private theorem cost_add_mem (a b : CostVec) : (a + b).mem = a.mem + b.mem := rfl
private theorem cost_add_branch (a b : CostVec) : (a + b).branch = a.branch + b.branch := rfl
private theorem cost_add_mulDiv (a b : CostVec) : (a + b).mulDiv = a.mulDiv + b.mulDiv := rfl

private theorem outBase_16_add_8mul (k : Nat) (hk : 16 + 8 * k < 2 ^ 64) :
    OUT_BASE + 16#64 + 8#64 * BitVec.ofNat 64 k = OUT_BASE + BitVec.ofNat 64 (16 + 8 * k) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  have h16 : (16#64 : Word).toNat = 16 := rfl
  have h8 : (8#64 : Word).toNat = 8 := rfl
  rw [BitVec.toNat_add, BitVec.toNat_mul, h16, h8, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem insertEntries_overwrite_eq (xs : List (Word × Word)) (k v : Word) :
    ∀ (pos : Nat) (hpos : pos < xs.length),
      StrictlySorted wordStrictOrder.lt xs →
      (xs[pos]'hpos).1 = k →
      (BoundedMap.insertEntries wordStrictOrder k v xs).1 =
        xs.take pos ++ [(k, v)] ++ xs.drop (pos + 1) ∧
      (BoundedMap.insertEntries wordStrictOrder k v xs).2 = true := by
  induction xs with
  | nil => intro _ hpos; cases hpos
  | cons hd tl ih =>
    rcases hd with ⟨k1, v1⟩
    intro pos hpos hsort hhit
    cases pos with
    | zero =>
      simp only [List.getElem_cons_zero] at hhit
      subst hhit
      simp [BoundedMap.insertEntries, wordStrictOrder]
    | succ pos' =>
      have hpos' : pos' < tl.length := by simp at hpos; omega
      have hhit' : (tl[pos']'hpos').1 = k := by simpa using hhit
      have htailSort : StrictlySorted wordStrictOrder.lt tl := by
        cases tl with | nil => trivial | cons _ _ => exact hsort.2
      have hlt : k1.toNat < k.toNat := by
        have hksSort : ∀ i (hi : i + 1 < (((k1, v1) :: tl).map Prod.fst).length),
            ((((k1, v1) :: tl).map Prod.fst)[i]'(by omega)).toNat < ((((k1, v1) :: tl).map Prod.fst)[i + 1]'hi).toNat := by
          intro i hi
          simp only [List.length_map] at hi
          simp only [List.getElem_map]
          exact strictlySorted_idx_lt ((k1, v1) :: tl) hsort i hi
        have h := strictlySorted_lt (((k1, v1) :: tl).map Prod.fst) hksSort 0 (pos' + 1)
          (by simp) (by simp; omega) (by omega)
        simpa [hhit'] using h
      have hkk1 : wordStrictOrder.lt k k1 = false := by simp [wordStrictOrder]; omega
      have hk1k : wordStrictOrder.lt k1 k = true := by simp [wordStrictOrder]; omega
      obtain ⟨h1, h2⟩ := ih pos' hpos' htailSort hhit'
      unfold BoundedMap.insertEntries
      simp only [hkk1, Bool.false_eq_true, ↓reduceIte, hk1k, h1, h2, List.take_succ_cons,
        List.drop_succ_cons, List.cons_append, and_self]

private theorem insertEntries_fresh_eq (xs : List (Word × Word)) (k v : Word) :
    ∀ (pos : Nat) (hpos : pos ≤ xs.length),
      (∀ i (hi : i < pos), (xs[i]'(by omega)).1.toNat < k.toNat) →
      (∀ i (hi : i < xs.length), pos ≤ i → k.toNat < (xs[i]'hi).1.toNat) →
      (BoundedMap.insertEntries wordStrictOrder k v xs).1 =
        xs.take pos ++ [(k, v)] ++ xs.drop pos ∧
      (BoundedMap.insertEntries wordStrictOrder k v xs).2 = false := by
  induction xs with
  | nil =>
    intro pos hpos _ _
    have hp0 : pos = 0 := by simp at hpos; omega
    subst hp0
    simp [BoundedMap.insertEntries]
  | cons hd tl ih =>
    rcases hd with ⟨k1, v1⟩
    intro pos hpos hbef haft
    cases pos with
    | zero =>
      have hlt : k.toNat < k1.toNat := haft 0 (by simp) (by omega)
      have hkk1 : wordStrictOrder.lt k k1 = true := by simp [wordStrictOrder]; omega
      simp [BoundedMap.insertEntries, hkk1]
    | succ pos' =>
      have hpos' : pos' ≤ tl.length := by simp at hpos; omega
      have hlt : k1.toNat < k.toNat := hbef 0 (by omega)
      have hkk1 : wordStrictOrder.lt k k1 = false := by simp [wordStrictOrder]; omega
      have hk1k : wordStrictOrder.lt k1 k = true := by simp [wordStrictOrder]; omega
      have hbef' : ∀ i (hi : i < pos'), (tl[i]'(by omega)).1.toNat < k.toNat := fun i hi =>
        hbef (i + 1) (by omega)
      have haft' : ∀ i (hi : i < tl.length), pos' ≤ i → k.toNat < (tl[i]'hi).1.toNat := fun i hi hge =>
        haft (i + 1) (by simp; omega) (by omega)
      obtain ⟨h1, h2⟩ := ih pos' hpos' hbef' haft'
      unfold BoundedMap.insertEntries
      simp only [hkk1, Bool.false_eq_true, ↓reduceIte, hk1k, h1, h2, List.take_succ_cons,
        List.drop_succ_cons, List.cons_append, and_self]

private theorem map256_overwrite_kv (m m' : Map256) (keyW valW : Word) (pos : Nat)
    (hpos : pos < m.keys.length) (hHit : m.keys[pos]'hpos = keyW)
    (hins : m.insert keyW valW = .ok m') :
    ∀ j (hj : j < m'.keys.length),
      m'.keys[j]'hj = m.keys[j]'(by
        have hlen : m'.entries.length = m.entries.length := by
          unfold BoundedMap.insert at hins
          have hposE : pos < m.entries.length := by simpa [BoundedMap.keys] using hpos
          have hHitE : (m.entries[pos]'hposE).1 = keyW := by simpa [BoundedMap.keys] using hHit
          obtain ⟨h1, h2⟩ := insertEntries_overwrite_eq m.entries keyW valW pos hposE m.sorted hHitE
          simp only [h2, ↓reduceDIte, Except.ok.injEq] at hins
          subst hins; simp [h1]; omega
        simp [BoundedMap.keys] at hj ⊢; omega) ∧
      m'.values[j]'(by simpa [BoundedMap.keys, BoundedMap.values] using hj) =
        if j = pos then valW
        else m.values[j]'(by
          have hlen : m'.entries.length = m.entries.length := by
            unfold BoundedMap.insert at hins
            have hposE : pos < m.entries.length := by simpa [BoundedMap.keys] using hpos
            have hHitE : (m.entries[pos]'hposE).1 = keyW := by simpa [BoundedMap.keys] using hHit
            obtain ⟨h1, h2⟩ := insertEntries_overwrite_eq m.entries keyW valW pos hposE m.sorted hHitE
            simp only [h2, ↓reduceDIte, Except.ok.injEq] at hins
            subst hins; simp [h1]; omega
          simp [BoundedMap.keys, BoundedMap.values] at hj ⊢; omega) := by
  have hposE : pos < m.entries.length := by simpa [BoundedMap.keys] using hpos
  have hHitE : (m.entries[pos]'hposE).1 = keyW := by simpa [BoundedMap.keys] using hHit
  obtain ⟨h1, h2⟩ := insertEntries_overwrite_eq m.entries keyW valW pos hposE m.sorted hHitE
  unfold BoundedMap.insert at hins
  simp only [h2, ↓reduceDIte, Except.ok.injEq] at hins
  subst hins
  intro j hj
  have hjE : j < m.entries.length := by
    simp [BoundedMap.keys, h1] at hj; omega
  have htakeLen : (m.entries.take pos).length = pos := by simp; omega
  have hget : ((m.entries.take pos ++ [(keyW, valW)]) ++ m.entries.drop (pos + 1))[j]'(by simp; omega) =
      if j = pos then (keyW, valW) else m.entries[j]'hjE := by
    by_cases hlt : j < pos
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by omega), List.getElem_take]
      simp [show j ≠ pos by omega]
    · by_cases heq : j = pos
      · subst heq
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
        simp [htakeLen]
      · have hgt : pos < j := by omega
        rw [List.getElem_append_right (by simp; omega), List.getElem_drop]
        simp only [List.length_append, htakeLen, List.length_singleton, show j ≠ pos by omega, ↓reduceIte]
        congr 1; omega
  constructor
  · simp only [BoundedMap.keys, List.getElem_map]
    have hget' : (BoundedMap.insertEntries wordStrictOrder keyW valW m.entries).1[j]'(by simpa [BoundedMap.keys] using hj) =
        if j = pos then (keyW, valW) else m.entries[j]'hjE := by
      simp only [h1]; exact hget
    rw [hget']
    by_cases heq : j = pos
    · subst heq; simp [hHitE]
    · simp [heq]
  · simp only [BoundedMap.values, List.getElem_map]
    have hget' : (BoundedMap.insertEntries wordStrictOrder keyW valW m.entries).1[j]'(by simpa [BoundedMap.keys] using hj) =
        if j = pos then (keyW, valW) else m.entries[j]'hjE := by
      simp only [h1]; exact hget
    rw [hget']
    by_cases heq : j = pos <;> simp [heq]

private theorem map256_fresh_kv (m m' : Map256) (keyW valW : Word) (pos : Nat)
    (hpos : pos ≤ m.keys.length) (hLt256 : m.keys.length < 256)
    (hBefore : ∀ i (hi : i < pos), (m.keys[i]'(by omega)).toNat < keyW.toNat)
    (hAfter : ∀ i (hi : i < m.keys.length), pos ≤ i → keyW.toNat < (m.keys[i]'hi).toNat)
    (hins : m.insert keyW valW = .ok m') :
    ∀ j (hj : j < m'.keys.length),
      (∀ (hlt : j < pos),
        m'.keys[j]'hj = m.keys[j]'(by omega) ∧
        m'.values[j]'(by simpa [BoundedMap.keys, BoundedMap.values] using hj) = m.values[j]'(by simp [BoundedMap.keys, BoundedMap.values] at hpos ⊢; omega)) ∧
      (j = pos →
        m'.keys[j]'hj = keyW ∧
        m'.values[j]'(by simpa [BoundedMap.keys, BoundedMap.values] using hj) = valW) ∧
      (∀ (hgt : pos < j),
        m'.keys[j]'hj = m.keys[j - 1]'(by
          have hlen : m'.entries.length = m.entries.length + 1 := by
            unfold BoundedMap.insert at hins
            have hposE : pos ≤ m.entries.length := by simpa [BoundedMap.keys] using hpos
            obtain ⟨h1, h2⟩ := insertEntries_fresh_eq m.entries keyW valW pos hposE
              (fun i hi => by simpa [BoundedMap.keys] using hBefore i hi)
              (fun i hi hge => by simpa [BoundedMap.keys] using hAfter i (by simpa [BoundedMap.keys] using hi) hge)
            have hltE : m.entries.length < 256 := by simpa [BoundedMap.keys] using hLt256
            simp only [h2, Bool.false_eq_true, ↓reduceDIte, hltE, Except.ok.injEq] at hins
            subst hins; simp [h1]; omega
          simp [BoundedMap.keys] at hj ⊢; omega) ∧
        m'.values[j]'(by simpa [BoundedMap.keys, BoundedMap.values] using hj) = m.values[j - 1]'(by
          have hlen : m'.entries.length = m.entries.length + 1 := by
            unfold BoundedMap.insert at hins
            have hposE : pos ≤ m.entries.length := by simpa [BoundedMap.keys] using hpos
            obtain ⟨h1, h2⟩ := insertEntries_fresh_eq m.entries keyW valW pos hposE
              (fun i hi => by simpa [BoundedMap.keys] using hBefore i hi)
              (fun i hi hge => by simpa [BoundedMap.keys] using hAfter i (by simpa [BoundedMap.keys] using hi) hge)
            have hltE : m.entries.length < 256 := by simpa [BoundedMap.keys] using hLt256
            simp only [h2, Bool.false_eq_true, ↓reduceDIte, hltE, Except.ok.injEq] at hins
            subst hins; simp [h1]; omega
          simp [BoundedMap.keys, BoundedMap.values] at hj ⊢; omega)) := by
  have hposE : pos ≤ m.entries.length := by simpa [BoundedMap.keys] using hpos
  obtain ⟨h1, h2⟩ := insertEntries_fresh_eq m.entries keyW valW pos hposE
    (fun i hi => by simpa [BoundedMap.keys] using hBefore i hi)
    (fun i hi hge => by simpa [BoundedMap.keys] using hAfter i (by simpa [BoundedMap.keys] using hi) hge)
  have hltE : m.entries.length < 256 := by simpa [BoundedMap.keys] using hLt256
  unfold BoundedMap.insert at hins
  simp only [h2, Bool.false_eq_true, ↓reduceDIte, hltE, Except.ok.injEq] at hins
  subst hins
  intro j hj
  have hjE : j < m.entries.length + 1 := by simp [BoundedMap.keys, h1] at hj; omega
  have htakeLen : (m.entries.take pos).length = pos := by simp; omega
  refine ⟨?_, ?_, ?_⟩
  · intro hlt
    have hget : ((m.entries.take pos ++ [(keyW, valW)]) ++ m.entries.drop pos)[j]'(by simp; omega) =
        m.entries[j]'(by omega) := by
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by omega), List.getElem_take]
    constructor <;> (simp only [BoundedMap.keys, BoundedMap.values, List.getElem_map]; simp only [h1]; rw [hget])
  · intro heq
    have hget : ((m.entries.take pos ++ [(keyW, valW)]) ++ m.entries.drop pos)[j]'(by simp; omega) = (keyW, valW) := by
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
      simp [htakeLen, heq]
    constructor <;> (simp only [BoundedMap.keys, BoundedMap.values, List.getElem_map]; simp only [h1]; rw [hget])
  · intro hgt
    have hget : ((m.entries.take pos ++ [(keyW, valW)]) ++ m.entries.drop pos)[j]'(by simp; omega) =
        m.entries[j - 1]'(by omega) := by
      rw [List.getElem_append_right (by simp; omega), List.getElem_drop]
      simp only [List.length_append, htakeLen, List.length_singleton]
      congr 1; omega
    constructor <;> (simp only [BoundedMap.keys, BoundedMap.values, List.getElem_map]; simp only [h1]; rw [hget])

private theorem copy_loop_run (ks vs : List Word) (hEqLen : ks.length = vs.length) (hLenK : ks.length ≤ 256)
    (baseIdx : Nat) (sdImm : BitVec 12) (sdOff : Nat) (limReg : Reg) (lim : Nat)
    (hCase : (baseIdx = 27 ∧ sdImm = 0#12 ∧ sdOff = 0 ∧ limReg = .x7) ∨
             (baseIdx = 45 ∧ sdImm = 8#12 ∧ sdOff = 8 ∧ limReg = .x11))
    (hLimLe : lim ≤ ks.length) (outValsOff : Nat) (hOutOff : outValsOff = 16 + 8 * (ks.length + 1)) :
    ∀ (rem : Nat) (s : MachineState) (j : Nat),
      j + rem = lim → 1 ≤ rem →
      s.code = loadWords CODE_BASE map256Words →
      s.pc = CODE_BASE + BitVec.ofNat 64 (4 * baseIdx) →
      s.getReg .x1 = HALT_ADDR →
      s.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * ks.length) →
      s.getReg .x8 = BitVec.ofNat 64 (ks.length + 1) →
      s.getReg .x9 = OUT_BASE + BitVec.ofNat 64 16 →
      s.getReg .x10 = IN_BASE →
      s.getReg .x16 = OUT_BASE →
      s.getReg .x28 = BitVec.ofNat 64 j →
      s.getReg .x31 = OUT_BASE + BitVec.ofNat 64 outValsOff →
      s.getReg limReg = BitVec.ofNat 64 lim →
      (∀ i (hi : i < ks.length), readDword s.mem (IN_BASE + BitVec.ofNat 64 (8 * i)) = ks[i]'hi) →
      (∀ i (hi : i < ks.length), readDword s.mem (IN_BASE + BitVec.ofNat 64 (8 * (ks.length + i))) = vs[i]'(by omega)) →
      ∃ s', stepN (11 * rem) s = some s' ∧
        s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * (baseIdx + 11)) ∧
        s'.code = loadWords CODE_BASE map256Words ∧
        s'.cost = s.cost + { alu := 6 * rem, mem := 4 * rem, branch := rem, mulDiv := 0 } ∧
        (∀ r, r ≠ .x12 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → s'.getReg r = s.getReg r) ∧
        (∀ i (hi : i < ks.length), readDword s'.mem (IN_BASE + BitVec.ofNat 64 (8 * i)) = ks[i]'hi) ∧
        (∀ i (hi : i < ks.length), readDword s'.mem (IN_BASE + BitVec.ofNat 64 (8 * (ks.length + i))) = vs[i]'(by omega)) ∧
        (∀ off : Nat, off < 0xB000 → off % 8 = 0 →
          (∀ i, j ≤ i → i < lim → off ≠ 16 + 8 * i + sdOff ∧ off ≠ outValsOff + 8 * i + sdOff) →
          readDword s'.mem (OUT_BASE + BitVec.ofNat 64 off) = readDword s.mem (OUT_BASE + BitVec.ofNat 64 off)) ∧
        (∀ i (hi : j ≤ i ∧ i < lim),
          readDword s'.mem (OUT_BASE + BitVec.ofNat 64 (16 + 8 * i + sdOff)) = ks[i]'(by omega)) ∧
        (∀ i (hi : j ≤ i ∧ i < lim),
          readDword s'.mem (OUT_BASE + BitVec.ofNat 64 (outValsOff + 8 * i + sdOff)) = vs[i]'(by omega)) := by
  have hf :
      map256Words[baseIdx]? = some (encode (.SLLI .x30 .x28 3#6)) ∧
      map256Words[baseIdx + 1]? = some (encode (.ADD .x12 .x10 .x30)) ∧
      map256Words[baseIdx + 2]? = some (encode (.LD .x29 .x12 0#12)) ∧
      map256Words[baseIdx + 3]? = some (encode (.ADD .x12 .x9 .x30)) ∧
      map256Words[baseIdx + 4]? = some (encode (.SD .x12 .x29 sdImm)) ∧
      map256Words[baseIdx + 5]? = some (encode (.ADD .x12 .x6 .x30)) ∧
      map256Words[baseIdx + 6]? = some (encode (.LD .x29 .x12 0#12)) ∧
      map256Words[baseIdx + 7]? = some (encode (.ADD .x12 .x31 .x30)) ∧
      map256Words[baseIdx + 8]? = some (encode (.SD .x12 .x29 sdImm)) ∧
      map256Words[baseIdx + 9]? = some (encode (.ADDI .x28 .x28 1#12)) ∧
      map256Words[baseIdx + 10]? = some (encode (.BLTU .x28 limReg (BitVec.ofNat 13 (8192 - 40)))) ∧
      BitVec.signExtend 64 sdImm = BitVec.ofNat 64 sdOff ∧
      (∀ d : Nat, d < 11 → (CODE_BASE + BitVec.ofNat 64 (4 * (baseIdx + d))) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (baseIdx + (d + 1)))) ∧
      (CODE_BASE + BitVec.ofNat 64 (4 * (baseIdx + 10))) + BitVec.signExtend 64 (BitVec.ofNat 13 (8192 - 40)) = CODE_BASE + BitVec.ofNat 64 (4 * baseIdx) ∧
      isAlignedPC (CODE_BASE + BitVec.ofNat 64 (4 * baseIdx)) = true ∧
      limReg ≠ .x12 ∧ limReg ≠ .x28 ∧ limReg ≠ .x29 ∧ limReg ≠ .x30 ∧ 4 * (baseIdx + 11) < 2 ^ 64 := by
    rcases hCase with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, by decide, by decide, by decide, by decide, by decide, by decide, by omega⟩
    all_goals (intro d hd; match d, hd with
      | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide | 4, _ => decide
      | 5, _ => decide | 6, _ => decide | 7, _ => decide | 8, _ => decide | 9, _ => decide | 10, _ => decide)
  obtain ⟨hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9, hf10, hsdE, hpcS, hback, hal0, hl12, hl28, hl29, hl30, hbLt⟩ := hf
  intro rem
  induction rem with
  | zero => intro _ _ _ h; omega
  | succ rem' ih =>
    intro s j hsum _ hcode hpc hx1 hx6 hx8 hx9 hx10 hx16 hx28 hx31 hlim hmemK hmemV
    have hjLt : j < ks.length := by omega
    have hpc0' : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * (baseIdx + 0)) := hpc
    obtain ⟨t1, ht1, hp1, hc1, hm1, hco1, hr1⟩ := mk_step_reg (by
      have hf' : s.code s.pc = some (encode (.SLLI .x30 .x28 3#6)) := by
        rw [hcode, hpc]; exact fetch_map baseIdx (.SLLI .x30 .x28 3#6) hf0 (by omega)
      have hst := step_SLLI s .x30 .x28 3#6 hf'
      rw [hpc0', hpcS 0 (by decide), hx28, shl3_ofNat j (by omega)] at hst; exact hst) (by decide)
    rw [hcode] at hc1
    obtain ⟨t2, ht2, hp2, hc2, hm2, hco2, hr2⟩ := mk_step_reg (by
      have hf' : t1.code t1.pc = some (encode (.ADD .x12 .x10 .x30)) := by
        rw [hc1, hp1]; exact fetch_map (baseIdx + 1) (.ADD .x12 .x10 .x30) hf1 (by omega)
      have hst := step_ADD t1 .x12 .x10 .x30 hf'
      rw [hp1, hpcS 1 (by decide), hr1 .x10, hr1 .x30] at hst
      simp only [reduceCtorEq, ↓reduceIte, hx10] at hst; exact hst) (by decide)
    rw [hc1] at hc2; rw [hm1] at hm2; rw [hco1] at hco2
    obtain ⟨t3, ht3, hp3, hc3, hm3, hco3, hr3⟩ := mk_step_reg (by
      have hf' : t2.code t2.pc = some (encode (.LD .x29 .x12 0#12)) := by
        rw [hc2, hp2]; exact fetch_map (baseIdx + 2) (.LD .x29 .x12 0#12) hf2 (by omega)
      have hx12_2 : t2.getReg .x12 = IN_BASE + BitVec.ofNat 64 (8 * j) := by rw [hr2 .x12]; rfl
      have hv : isValidAlignedAddr (t2.getReg .x12 + BitVec.signExtend 64 0#12) 8 = true := by
        rw [hx12_2, add_zero_imm]; exact inBase_valid_dword j (by omega)
      have hst := step_LD t2 .x29 .x12 0#12 hf' hv
      rw [hp2, hpcS 2 (by decide), hx12_2, add_zero_imm, hm2, hmemK j hjLt] at hst; exact hst) (by decide)
    rw [hc2] at hc3; rw [hm2] at hm3; rw [hco2] at hco3
    obtain ⟨t4, ht4, hp4, hc4, hm4, hco4, hr4⟩ := mk_step_reg (by
      have hf' : t3.code t3.pc = some (encode (.ADD .x12 .x9 .x30)) := by
        rw [hc3, hp3]; exact fetch_map (baseIdx + 3) (.ADD .x12 .x9 .x30) hf3 (by omega)
      have hst := step_ADD t3 .x12 .x9 .x30 hf'
      rw [hp3, hpcS 3 (by decide), hr3 .x9, hr3 .x30, hr2 .x9, hr2 .x30, hr1 .x9, hr1 .x30] at hst
      simp only [reduceCtorEq, ↓reduceIte, hx9, addr_add_ofNat OUT_BASE 16 (8 * j) (by omega)] at hst; exact hst) (by decide)
    rw [hc3] at hc4; rw [hm3] at hm4; rw [hco3] at hco4
    obtain ⟨t5, ht5, hp5, hc5, hm5, hco5, hr5⟩ := mk_step_mem (by
      have hf' : t4.code t4.pc = some (encode (.SD .x12 .x29 sdImm)) := by
        rw [hc4, hp4]; exact fetch_map (baseIdx + 4) (.SD .x12 .x29 sdImm) hf4 (by omega)
      have had : t4.getReg .x12 + BitVec.signExtend 64 sdImm = OUT_BASE + BitVec.ofNat 64 (16 + 8 * j + sdOff) := by
        rw [hr4 .x12]; simp only [↓reduceIte]
        exact addr_add_imm OUT_BASE (16 + 8 * j) sdOff sdImm hsdE (by rcases hCase with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> omega)
      have hv : isValidAlignedAddr (t4.getReg .x12 + BitVec.signExtend 64 sdImm) 8 = true := by
        rw [had]; exact outBase_valid_dword (16 + 8 * j + sdOff)
          (by rcases hCase with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> omega)
          (by rcases hCase with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> omega)
      have hst := step_SD t4 .x12 .x29 sdImm hf' hv
      rw [hp4, hpcS 4 (by decide), had] at hst; exact hst)
    rw [hc4] at hc5; rw [hco4] at hco5
    have hmem5K : ∀ i (hi : i < ks.length), readDword t5.mem (IN_BASE + BitVec.ofNat 64 (8 * i)) = ks[i]'hi := by
      intro i hi; rw [hm5, readDword_inBase_after_write_outBase _ i (16 + 8 * j + sdOff) _ (by omega) (by rcases hCase with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> omega), hm4]; exact hmemK i hi
    have hmem5V : ∀ i (hi : i < ks.length), readDword t5.mem (IN_BASE + BitVec.ofNat 64 (8 * (ks.length + i))) = vs[i]'(by omega) := by
      intro i hi; rw [hm5, readDword_inBase_after_write_outBase _ (ks.length + i) (16 + 8 * j + sdOff) _ (by omega) (by rcases hCase with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> omega), hm4]; exact hmemV i hi
    obtain ⟨t6, ht6, hp6, hc6, hm6, hco6, hr6⟩ := mk_step_reg (by
      have hf' : t5.code t5.pc = some (encode (.ADD .x12 .x6 .x30)) := by
        rw [hc5, hp5]; exact fetch_map (baseIdx + 5) (.ADD .x12 .x6 .x30) hf5 (by omega)
      have hst := step_ADD t5 .x12 .x6 .x30 hf'
      rw [hp5, hpcS 5 (by decide), hr5 .x6, hr5 .x30, hr4 .x6, hr4 .x30, hr3 .x6, hr3 .x30, hr2 .x6, hr2 .x30, hr1 .x6, hr1 .x30] at hst
      simp only [reduceCtorEq, ↓reduceIte, hx6, addr_add_ofNat IN_BASE (8 * ks.length) (8 * j) (by omega),
        show 8 * ks.length + 8 * j = 8 * (ks.length + j) by omega] at hst; exact hst) (by decide)
    rw [hc5] at hc6; rw [hco5] at hco6
    obtain ⟨t7, ht7, hp7, hc7, hm7, hco7, hr7⟩ := mk_step_reg (by
      have hf' : t6.code t6.pc = some (encode (.LD .x29 .x12 0#12)) := by
        rw [hc6, hp6]; exact fetch_map (baseIdx + 6) (.LD .x29 .x12 0#12) hf6 (by omega)
      have hx12_6 : t6.getReg .x12 = IN_BASE + BitVec.ofNat 64 (8 * (ks.length + j)) := by rw [hr6 .x12]; rfl
      have hv : isValidAlignedAddr (t6.getReg .x12 + BitVec.signExtend 64 0#12) 8 = true := by
        rw [hx12_6, add_zero_imm]; exact inBase_valid_dword (ks.length + j) (by omega)
      have hst := step_LD t6 .x29 .x12 0#12 hf' hv
      rw [hp6, hpcS 6 (by decide), hx12_6, add_zero_imm, hm6, hmem5V j hjLt] at hst; exact hst) (by decide)
    rw [hc6] at hc7; rw [hm6] at hm7; rw [hco6] at hco7
    obtain ⟨t8, ht8, hp8, hc8, hm8, hco8, hr8⟩ := mk_step_reg (by
      have hf' : t7.code t7.pc = some (encode (.ADD .x12 .x31 .x30)) := by
        rw [hc7, hp7]; exact fetch_map (baseIdx + 7) (.ADD .x12 .x31 .x30) hf7 (by omega)
      have hst := step_ADD t7 .x12 .x31 .x30 hf'
      rw [hp7, hpcS 7 (by decide), hr7 .x31, hr7 .x30, hr6 .x31, hr6 .x30, hr5 .x31, hr5 .x30, hr4 .x31, hr4 .x30,
          hr3 .x31, hr3 .x30, hr2 .x31, hr2 .x30, hr1 .x31, hr1 .x30] at hst
      simp only [reduceCtorEq, ↓reduceIte, hx31, addr_add_ofNat OUT_BASE outValsOff (8 * j) (by omega)] at hst; exact hst) (by decide)
    rw [hc7] at hc8; rw [hm7] at hm8; rw [hco7] at hco8
    obtain ⟨t9, ht9, hp9, hc9, hm9, hco9, hr9⟩ := mk_step_mem (by
      have hf' : t8.code t8.pc = some (encode (.SD .x12 .x29 sdImm)) := by
        rw [hc8, hp8]; exact fetch_map (baseIdx + 8) (.SD .x12 .x29 sdImm) hf8 (by omega)
      have had : t8.getReg .x12 + BitVec.signExtend 64 sdImm = OUT_BASE + BitVec.ofNat 64 (outValsOff + 8 * j + sdOff) := by
        rw [hr8 .x12]; simp only [↓reduceIte]
        exact addr_add_imm OUT_BASE (outValsOff + 8 * j) sdOff sdImm hsdE (by rcases hCase with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> omega)
      have hv : isValidAlignedAddr (t8.getReg .x12 + BitVec.signExtend 64 sdImm) 8 = true := by
        rw [had]; exact outBase_valid_dword (outValsOff + 8 * j + sdOff)
          (by rcases hCase with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> omega)
          (by rcases hCase with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> omega)
      have hst := step_SD t8 .x12 .x29 sdImm hf' hv
      rw [hp8, hpcS 8 (by decide), had] at hst; exact hst)
    rw [hc8] at hc9; rw [hco8] at hco9
    have hmem9K : ∀ i (hi : i < ks.length), readDword t9.mem (IN_BASE + BitVec.ofNat 64 (8 * i)) = ks[i]'hi := by
      intro i hi; rw [hm9, readDword_inBase_after_write_outBase _ i (outValsOff + 8 * j + sdOff) _ (by omega) (by rcases hCase with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> omega), hm8]; exact hmem5K i hi
    have hmem9V : ∀ i (hi : i < ks.length), readDword t9.mem (IN_BASE + BitVec.ofNat 64 (8 * (ks.length + i))) = vs[i]'(by omega) := by
      intro i hi; rw [hm9, readDword_inBase_after_write_outBase _ (ks.length + i) (outValsOff + 8 * j + sdOff) _ (by omega) (by rcases hCase with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> omega), hm8]; exact hmem5V i hi
    have hmem9OutPres : ∀ off : Nat, off < 0xB000 → off % 8 = 0 →
        off ≠ 16 + 8 * j + sdOff → off ≠ outValsOff + 8 * j + sdOff →
        readDword t9.mem (OUT_BASE + BitVec.ofNat 64 off) = readDword s.mem (OUT_BASE + BitVec.ofNat 64 off) := by
      intro off hoff ha hne1 hne2
      have hsdBd : sdOff ≤ 8 ∧ sdOff % 8 = 0 := by rcases hCase with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> omega
      rw [hm9, readDword_outBase_after_write_outBase_ne _ off (outValsOff + 8 * j + sdOff) _ hoff (by omega) ha (by omega) hne2,
          hm8, hm5, readDword_outBase_after_write_outBase_ne _ off (16 + 8 * j + sdOff) _ hoff (by omega) ha (by omega) hne1,
          hm4]
    have hmem9OutK : readDword t9.mem (OUT_BASE + BitVec.ofNat 64 (16 + 8 * j + sdOff)) = ks[j]'hjLt := by
      have hsdBd : sdOff ≤ 8 ∧ sdOff % 8 = 0 := by rcases hCase with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> omega
      have hx29_4 : t4.getReg .x29 = ks[j]'hjLt := by simp [hr4, hr3]
      rw [hm9, readDword_outBase_after_write_outBase_ne _ (16 + 8 * j + sdOff) (outValsOff + 8 * j + sdOff) _
            (by omega) (by omega) (by omega) (by omega) (by omega),
          hm8, hm5, readDword_writeDword_same, hx29_4]
    have hmem9OutV : readDword t9.mem (OUT_BASE + BitVec.ofNat 64 (outValsOff + 8 * j + sdOff)) = vs[j]'(by omega) := by
      have hx29_8 : t8.getReg .x29 = vs[j]'(by omega) := by simp [hr8, hr7]
      rw [hm9, readDword_writeDword_same, hx29_8]
    obtain ⟨t10, ht10, hp10, hc10, hm10, hco10, hr10⟩ := mk_step_reg (by
      have hf' : t9.code t9.pc = some (encode (.ADDI .x28 .x28 1#12)) := by
        rw [hc9, hp9]; exact fetch_map (baseIdx + 9) (.ADDI .x28 .x28 1#12) hf9 (by omega)
      have hx28_9 : t9.getReg .x28 = BitVec.ofNat 64 j := by
        simp [hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx28]
      have hst := step_ADDI t9 .x28 .x28 1#12 hf'
      rw [hp9, hpcS 9 (by decide), hx28_9, ofNat_add_1_map j (by omega)] at hst; exact hst) (by decide)
    rw [hc9] at hc10; rw [hco9] at hco10
    have hst10 : stepN 10 s = some t10 := by
      rw [stepN_cons 9 s t1 ht1, stepN_cons 8 t1 t2 ht2, stepN_cons 7 t2 t3 ht3, stepN_cons 6 t3 t4 ht4,
          stepN_cons 5 t4 t5 ht5, stepN_cons 4 t5 t6 ht6, stepN_cons 3 t6 t7 ht7, stepN_cons 2 t7 t8 ht8,
          stepN_cons 1 t8 t9 ht9, stepN_cons 0 t9 t10 ht10]; rfl
    have hreg10 : ∀ r, r ≠ .x12 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → t10.getReg r = s.getReg r := by
      intro r h12 h28 h29 h30
      rw [hr10 r, hr9 r, hr8 r, hr7 r, hr6 r, hr5 r, hr4 r, hr3 r, hr2 r, hr1 r]
      simp [h12, h28, h29, h30]
    have hult10 : BitVec.ult (t10.getReg .x28) (t10.getReg limReg) = decide (j + 1 < lim) := by
      rw [hr10 .x28, hreg10 limReg hl12 hl28 hl29 hl30, hlim]; simp only [↓reduceIte]
      exact ult_ofNat (j + 1) lim (by omega) (by omega)
    cases rem' with
    | zero =>
      have hEqLim : ¬ (j + 1 < lim) := by omega
      obtain ⟨t11, ht11, hp11, hc11, hm11, hco11, hr11⟩ := mk_step_pc (by
        have hf' : t10.code t10.pc = some (encode (.BLTU .x28 limReg (BitVec.ofNat 13 (8192 - 40)))) := by
          rw [hc10, hp10]; exact fetch_map (baseIdx + 10) (.BLTU .x28 limReg (BitVec.ofNat 13 (8192 - 40))) hf10 (by omega)
        have hst := step_BLTU t10 .x28 limReg (BitVec.ofNat 13 (8192 - 40)) hf' rfl (fun _ => by rw [hp10, hback]; exact hal0)
        rw [hult10, hp10, hpcS 10 (by decide)] at hst; simp [hEqLim] at hst; exact hst)
      rw [hc10] at hc11; rw [hco10] at hco11
      refine ⟨t11, by have h11 : 11 * (0 + 1) = 10 + 1 := rfl; rw [h11]; exact stepN_trans hst10 (by rw [stepN_cons 0 t10 t11 ht11]; rfl),
        hp11, hc11, by rw [hco11]; apply costVec_ext <;> (simp only [cost_add_alu, cost_add_mem, cost_add_branch, cost_add_mulDiv]; try omega),
        fun r h12 h28 h29 h30 => by rw [hr11 r]; exact hreg10 r h12 h28 h29 h30,
        by intro i hi; rw [hm11, hm10]; exact hmem9K i hi,
        by intro i hi; rw [hm11, hm10]; exact hmem9V i hi,
        by intro off hoff ha hdisj
           rw [hm11, hm10]
           have hd := hdisj j (Nat.le_refl _) (by omega)
           exact hmem9OutPres off hoff ha hd.1 hd.2,
        by intro i hi
           have hij : i = j := by omega
           subst hij; rw [hm11, hm10]; exact hmem9OutK,
        by intro i hi
           have hij : i = j := by omega
           subst hij; rw [hm11, hm10]; exact hmem9OutV⟩
    | succ rem'' =>
      have hLtLim : j + 1 < lim := by omega
      obtain ⟨t11, ht11, hp11, hc11, hm11, hco11, hr11⟩ := mk_step_pc (by
        have hf' : t10.code t10.pc = some (encode (.BLTU .x28 limReg (BitVec.ofNat 13 (8192 - 40)))) := by
          rw [hc10, hp10]; exact fetch_map (baseIdx + 10) (.BLTU .x28 limReg (BitVec.ofNat 13 (8192 - 40))) hf10 (by omega)
        have hst := step_BLTU t10 .x28 limReg (BitVec.ofNat 13 (8192 - 40)) hf' rfl (fun _ => by rw [hp10, hback]; exact hal0)
        rw [hult10, hp10, hback] at hst; simp [hLtLim] at hst; exact hst)
      rw [hc10] at hc11; rw [hco10] at hco11
      have hreg11 : ∀ r, r ≠ .x12 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → t11.getReg r = s.getReg r := fun r a b c d => by
        rw [hr11 r]; exact hreg10 r a b c d
      obtain ⟨sR, hsR, hpR, hcR, hcoR, hrR, hmemRK, hmemRV, hFrameR, hOutKR, hOutVR⟩ :=
        ih t11 (j + 1) (by omega) (by omega) hc11 hp11
          (by rw [hreg11 .x1 (by decide) (by decide) (by decide) (by decide)]; exact hx1)
          (by rw [hreg11 .x6 (by decide) (by decide) (by decide) (by decide)]; exact hx6)
          (by rw [hreg11 .x8 (by decide) (by decide) (by decide) (by decide)]; exact hx8)
          (by rw [hreg11 .x9 (by decide) (by decide) (by decide) (by decide)]; exact hx9)
          (by rw [hreg11 .x10 (by decide) (by decide) (by decide) (by decide)]; exact hx10)
          (by rw [hreg11 .x16 (by decide) (by decide) (by decide) (by decide)]; exact hx16)
          (by rw [hr11 .x28, hr10 .x28]; rfl)
          (by rw [hreg11 .x31 (by decide) (by decide) (by decide) (by decide)]; exact hx31)
          (by rw [hreg11 limReg hl12 hl28 hl29 hl30]; exact hlim)
          (by intro i hi; rw [hm11, hm10]; exact hmem9K i hi)
          (by intro i hi; rw [hm11, hm10]; exact hmem9V i hi)
      have hsdBd : sdOff ≤ 8 ∧ sdOff % 8 = 0 := by rcases hCase with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> omega
      refine ⟨sR, ?_, hpR, hcR, ?_,
        fun r a b c d => by rw [hrR r a b c d, hreg11 r a b c d], hmemRK, hmemRV, ?_, ?_, ?_⟩
      · have hstEq : 11 * (rem'' + 1 + 1) = (10 + 1) + 11 * (rem'' + 1) := by omega
        rw [hstEq]
        exact stepN_trans (stepN_trans hst10 (by rw [stepN_cons 0 t10 t11 ht11]; rfl)) hsR
      · rw [hcoR, hco11]
        apply costVec_ext <;> (simp only [cost_add_alu, cost_add_mem, cost_add_branch, cost_add_mulDiv]; try omega)
      · intro off hoff ha hdisj
        rw [hFrameR off hoff ha (fun i hge hlt => hdisj i (by omega) hlt), hm11, hm10]
        have hd := hdisj j (Nat.le_refl _) (by omega)
        exact hmem9OutPres off hoff ha hd.1 hd.2
      · intro i hi
        by_cases hij : i = j
        · subst hij
          rw [hFrameR (16 + 8 * i + sdOff) (by omega) (by omega) (fun i' hge hlt => by constructor <;> omega),
              hm11, hm10]
          exact hmem9OutK
        · exact hOutKR i ⟨by omega, hi.2⟩
      · intro i hi
        by_cases hij : i = j
        · subst hij
          rw [hFrameR (outValsOff + 8 * i + sdOff) (by omega) (by omega) (fun i' hge hlt => by constructor <;> omega),
              hm11, hm10]
          exact hmem9OutV
        · exact hOutVR i ⟨by omega, hi.2⟩


/-- Full `WrelaCore.Isa.Rv64` `OUT_BASE` correctness theorem for `map_256` (94 words) directly over
    `WrelaCore.Core.BoundedValues.BoundedMap` (`Map256`):
    - Lookup (`op = 0`): returns `(x11 = 0, x10 = v)` and writes `[0, v]` to `OUT_BASE` iff
      `m.lookup key = some v`, and `(x11 = 1, x10 = 0)` with `[1, 0]` at `OUT_BASE` iff
      `m.lookup key = none`.
    - Insert/Replace (`op = 1`): when `m.insert key val = .ok m'`, returns `(x11 = 0, x10 = m'.size)`,
      writes the exact `[0, m'.size] ++ m'.keys ++ m'.values` frame verbatim to `OUT_BASE`,
      and satisfies `m'.lookup key = some val` plus closed-map frame preservation
      `∀ k' ≠ key, m'.lookup k' = m.lookup k'`; when `m.insert key val = .error .full`
      (capacity 257 rejection), returns `(x11 = 1, x10 = 256)` and writes `[1, 256]` to `OUT_BASE`. -/
theorem map256_rv64_correct (m : Map256) (opW keyW valW : Word) (hOpLe : opW.toNat ≤ 1)
    (entropyTape : Nat → Word) (seedOpstTape : Nat → SeedOpst) :
    let ks := m.keys
    let vs := m.values
    let s0 := initPureStateAtFrame standardFrame map256Words
      { arrays := [ks, vs], scalars := [opW, keyW, valW] } entropyTape seedOpstTape
    ∃ st s', stepN st s0 = some s' ∧ s'.pc = HALT_ADDR ∧
      (opW = 0#64 →
        (∀ v, m.lookup keyW = some v →
          s'.getReg .x11 = 0#64 ∧ s'.getReg .x10 = v ∧
          readDword s'.mem OUT_BASE = 0#64 ∧ readDword s'.mem (OUT_BASE + 8#64) = v) ∧
        (m.lookup keyW = none →
          s'.getReg .x11 = 1#64 ∧ s'.getReg .x10 = 0#64 ∧
          readDword s'.mem OUT_BASE = 1#64 ∧ readDword s'.mem (OUT_BASE + 8#64) = 0#64)) ∧
      (opW ≠ 0#64 →
        (∀ m', m.insert keyW valW = .ok m' →
          s'.getReg .x11 = 0#64 ∧ s'.getReg .x10 = BitVec.ofNat 64 m'.size ∧
          readDword s'.mem OUT_BASE = 0#64 ∧
          readDword s'.mem (OUT_BASE + 8#64) = BitVec.ofNat 64 m'.size ∧
          (∀ j (hj : j < m'.keys.length),
            readDword s'.mem (OUT_BASE + 16#64 + 8#64 * BitVec.ofNat 64 j) = m'.keys[j]'hj ∧
            readDword s'.mem (OUT_BASE + 16#64 + 8#64 * BitVec.ofNat 64 (m'.size + j)) =
              m'.values[j]'(by simpa [BoundedMap.keys, BoundedMap.values] using hj)) ∧
          m'.lookup keyW = some valW ∧ ∀ k', k' ≠ keyW → m'.lookup k' = m.lookup k') ∧
        (m.insert keyW valW = .error .full →
          s'.getReg .x11 = 1#64 ∧ s'.getReg .x10 = 256#64 ∧
          readDword s'.mem OUT_BASE = 1#64 ∧ readDword s'.mem (OUT_BASE + 8#64) = 256#64)) := by
  intro ks vs s0
  have hLenK : ks.length ≤ 256 := by simpa [ks, BoundedMap.keys] using m.capOk
  have hEqLen : ks.length = vs.length := by simp [ks, vs, BoundedMap.keys, BoundedMap.values]
  have hSort : ∀ i (hi : i + 1 < ks.length), (ks[i]'(by omega)).toNat < (ks[i + 1]'hi).toNat :=
    map256_keys_sorted m
  have hcode0 : s0.code = loadWords CODE_BASE map256Words := rfl
  have hpc0 : s0.pc = CODE_BASE := rfl
  have hcost0 : s0.cost = CostVec.zero := rfl
  have hmem0Eq : s0.mem = initMemWords IN_BASE (ks ++ vs) := by
    simp [s0, initPureStateAtFrame, standardFrame]
  have hmemK0 : ∀ i (hi : i < ks.length),
      readDword s0.mem (IN_BASE + BitVec.ofNat 64 (8 * i)) = ks[i]'hi := by
    intro i hi
    rw [hmem0Eq, readDword_initMemWords IN_BASE (ks ++ vs) i (by simp; omega) (by simp; omega)]
    simp [List.getElem_append_left hi]
  have hmemV0 : ∀ i (hi : i < ks.length),
      readDword s0.mem (IN_BASE + BitVec.ofNat 64 (8 * (ks.length + i))) = vs[i]'(by omega) := by
    intro i hi
    rw [hmem0Eq, readDword_initMemWords IN_BASE (ks ++ vs) (ks.length + i) (by simp; omega) (by simp; omega)]
    rw [List.getElem_append_right (Nat.le_add_right _ _)]
    simp [Nat.add_sub_cancel_left]
  -- Prologue: inst 0..3 -> inst 4 (PC = CODE_BASE + 16)
  obtain ⟨s1, hs1, hp1, hc1, hm1, hco1, hr1⟩ := mk_step_reg (by
    have hf : s0.code s0.pc = some (encode (.SLLI .x5 .x11 3#6)) := by
      rw [hcode0, hpc0]; simpa using fetch_map 0 (.SLLI .x5 .x11 3#6) rfl (by decide)
    have hx11 : s0.getReg .x11 = BitVec.ofNat 64 ks.length := rfl
    have hst := step_SLLI s0 .x5 .x11 3#6 hf
    rw [hpc0, hx11, shl3_ofNat ks.length (by omega)] at hst; exact hst) (by decide)
  rw [hcode0] at hc1; rw [hcost0] at hco1
  obtain ⟨s2, hs2, hp2, hc2, hm2, hco2, hr2⟩ := mk_step_reg (by
    have hf : s1.code s1.pc = some (encode (.ADD .x6 .x10 .x5)) := by
      rw [hc1, hp1]; exact fetch_map 1 (.ADD .x6 .x10 .x5) rfl (by decide)
    have hx10 : s1.getReg .x10 = IN_BASE := by simp [hr1]; rfl
    have hx5 : s1.getReg .x5 = BitVec.ofNat 64 (8 * ks.length) := by rw [hr1]; rfl
    have hst := step_ADD s1 .x6 .x10 .x5 hf
    rw [hp1, hx10, hx5] at hst
    simpa [show (CODE_BASE + 4#64) + 4#64 = CODE_BASE + 8#64 by decide] using hst) (by decide)
  rw [hc1] at hc2; rw [hm1] at hm2; rw [hco1] at hco2
  obtain ⟨s3, hs3, hp3, hc3, hm3, hco3, hr3⟩ := mk_step_reg (by
    have hf : s2.code s2.pc = some (encode (.ADDI .x7 .x0 0#12)) := by
      rw [hc2, hp2]; exact fetch_map 2 (.ADDI .x7 .x0 0#12) rfl (by decide)
    have hst := step_ADDI s2 .x7 .x0 0#12 hf
    rw [hp2] at hst
    simpa [show (CODE_BASE + 8#64) + 4#64 = CODE_BASE + 12#64 by decide,
           show s2.getReg .x0 + BitVec.signExtend 64 0#12 = 0#64 by simp] using hst) (by decide)
  rw [hc2] at hc3; rw [hm2] at hm3; rw [hco2] at hco3
  obtain ⟨s4, hs4, hp4, hc4, hm4, hco4, hr4⟩ := mk_step_reg (by
    have hf : s3.code s3.pc = some (encode (.ADDI .x28 .x10 0#12)) := by
      rw [hc3, hp3]; exact fetch_map 3 (.ADDI .x28 .x10 0#12) rfl (by decide)
    have hx10 : s3.getReg .x10 = IN_BASE := by simp [hr3, hr2, hr1]; rfl
    have hst := step_ADDI s3 .x28 .x10 0#12 hf
    rw [hp3, hx10, add_zero_imm] at hst
    simpa [show (CODE_BASE + 12#64) + 4#64 = CODE_BASE + 16#64 by decide] using hst) (by decide)
  rw [hc3] at hc4; rw [hm3] at hm4; rw [hco3] at hco4
  have hpro4 : stepN 4 s0 = some s4 := by
    rw [stepN_cons 3 s0 s1 hs1, stepN_cons 2 s1 s2 hs2, stepN_cons 1 s2 s3 hs3, stepN_cons 0 s3 s4 hs4]; rfl
  have hc4eq : s4.cost = { alu := 4, mem := 0, branch := 0, mulDiv := 0 } := by rw [hco4]; rfl
  -- Stage 1: find_loop (inst 4..10) -> either `found` (idx 64, PC+256) or `not_found` (idx 11, PC+44)
  have hfind : ∃ stF sF pos, stepN stF s4 = some sF ∧
      sF.code = loadWords CODE_BASE map256Words ∧ sF.mem = s0.mem ∧
      sF.getReg .x1 = HALT_ADDR ∧
      sF.getReg .x5 = BitVec.ofNat 64 (8 * ks.length) ∧
      sF.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * ks.length) ∧
      sF.getReg .x7 = BitVec.ofNat 64 pos ∧
      sF.getReg .x10 = IN_BASE ∧ sF.getReg .x11 = BitVec.ofNat 64 ks.length ∧
      sF.getReg .x13 = opW ∧ sF.getReg .x14 = keyW ∧ sF.getReg .x15 = valW ∧
      sF.getReg .x16 = OUT_BASE ∧
      sF.cost.le (s4.cost + { alu := 2 * ks.length, mem := ks.length, branch := 3 * ks.length + 1, mulDiv := 0 }) ∧
      ((∃ hpos : pos < ks.length, ks[pos]'hpos = keyW ∧ sF.pc = CODE_BASE + 256#64) ∨
       (∃ _ : pos ≤ ks.length, (¬ ∃ (i : Nat) (hi : i < ks.length), ks[i]'hi = keyW) ∧
        (∀ i (hi : i < pos), (ks[i]'(by omega)).toNat < keyW.toNat) ∧
        (∀ i (hi : i < ks.length), pos ≤ i → keyW.toNat < (ks[i]'hi).toNat) ∧
        sF.pc = CODE_BASE + 44#64)) := by
    have hx1_4 : s4.getReg .x1 = HALT_ADDR := by simp [hr4, hr3, hr2, hr1]; rfl
    have hx5_4 : s4.getReg .x5 = BitVec.ofNat 64 (8 * ks.length) := by simp [hr4, hr3, hr2, hr1]
    have hx6_4 : s4.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * ks.length) := by simp [hr4, hr3, hr2]
    have hx7_4 : s4.getReg .x7 = 0#64 := by simp [hr4, hr3]
    have hx10_4 : s4.getReg .x10 = IN_BASE := by simp [hr4, hr3, hr2, hr1]; rfl
    have hx11_4 : s4.getReg .x11 = BitVec.ofNat 64 ks.length := by simp [hr4, hr3, hr2, hr1]; rfl
    have hx13_4 : s4.getReg .x13 = opW := by simp [hr4, hr3, hr2, hr1]; rfl
    have hx14_4 : s4.getReg .x14 = keyW := by simp [hr4, hr3, hr2, hr1]; rfl
    have hx15_4 : s4.getReg .x15 = valW := by simp [hr4, hr3, hr2, hr1]; rfl
    have hx16_4 : s4.getReg .x16 = OUT_BASE := by simp [hr4, hr3, hr2, hr1]; rfl
    have hx28_4 : s4.getReg .x28 = IN_BASE + BitVec.ofNat 64 0 := by rw [hr4]; simp
    by_cases hEmpty : ks.length = 0
    · have hult4 : BitVec.ult (s4.getReg .x7) (s4.getReg .x11) = false := by
        rw [hx7_4, hx11_4, hEmpty]; rfl
      obtain ⟨s5, hs5, hp5, hc5, hm5, hco5, hr5⟩ := mk_step_pc (by
        have hf : s4.code s4.pc = some (encode (.BGEU .x7 .x11 28#13)) := by
          rw [hc4, hp4]; exact fetch_map 4 (.BGEU .x7 .x11 28#13) rfl (by decide)
        have hst := step_BGEU s4 .x7 .x11 28#13 hf rfl (fun _ => by rw [hp4]; decide)
        rw [hult4, hp4] at hst
        simpa [show (CODE_BASE + 16#64) + BitVec.signExtend 64 28#13 = CODE_BASE + 44#64 by decide] using hst)
      rw [hc4] at hc5; rw [hm4] at hm5
      refine ⟨1, s5, 0, by rw [stepN_cons 0 s4 s5 hs5]; rfl, hc5, hm5,
        by rw [hr5]; exact hx1_4, by rw [hr5]; exact hx5_4, by rw [hr5]; exact hx6_4,
        by rw [hr5]; exact hx7_4, by rw [hr5]; exact hx10_4, by rw [hr5]; exact hx11_4,
        by rw [hr5]; exact hx13_4, by rw [hr5]; exact hx14_4, by rw [hr5]; exact hx15_4,
        by rw [hr5]; exact hx16_4, by rw [hco5]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
        Or.inr ⟨by omega, fun ⟨i, hi, _⟩ => by omega, fun _ hi => by omega, fun _ hi _ => by omega, hp5⟩⟩
    · have hult4 : BitVec.ult (s4.getReg .x7) (s4.getReg .x11) = true := by
        rw [hx7_4, hx11_4, ult_ofNat 0 ks.length (by decide) (by omega)]
        exact decide_eq_true (by omega)
      obtain ⟨s5, hs5, hp5, hc5, hm5, hco5, hr5⟩ := mk_step_pc (by
        have hf : s4.code s4.pc = some (encode (.BGEU .x7 .x11 28#13)) := by
          rw [hc4, hp4]; exact fetch_map 4 (.BGEU .x7 .x11 28#13) rfl (by decide)
        have hst := step_BGEU s4 .x7 .x11 28#13 hf rfl (fun _ => by rw [hp4]; decide)
        rw [hult4, hp4] at hst
        simpa [show (CODE_BASE + 16#64) + 4#64 = CODE_BASE + 20#64 by decide] using hst)
      rw [hc4] at hc5; rw [hm4] at hm5
      have hloopF : ∀ (rem : Nat) (s : MachineState) (pos : Nat),
          (hsum : pos + rem = ks.length) → 1 ≤ rem →
          (∀ j (hj : j < pos), (ks[j]'(by omega)).toNat < keyW.toNat) →
          s.code = loadWords CODE_BASE map256Words → s.pc = CODE_BASE + 20#64 → s.mem = s0.mem →
          s.getReg .x1 = HALT_ADDR →
          s.getReg .x5 = BitVec.ofNat 64 (8 * ks.length) →
          s.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * ks.length) →
          s.getReg .x7 = BitVec.ofNat 64 pos →
          s.getReg .x10 = IN_BASE → s.getReg .x11 = BitVec.ofNat 64 ks.length →
          s.getReg .x13 = opW → s.getReg .x14 = keyW → s.getReg .x15 = valW →
          s.getReg .x16 = OUT_BASE →
          s.getReg .x28 = IN_BASE + BitVec.ofNat 64 (8 * pos) →
          ∃ st s' pos', stepN st s = some s' ∧
            s'.code = loadWords CODE_BASE map256Words ∧ s'.mem = s0.mem ∧
            s'.getReg .x1 = HALT_ADDR ∧
            s'.getReg .x5 = BitVec.ofNat 64 (8 * ks.length) ∧
            s'.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * ks.length) ∧
            s'.getReg .x7 = BitVec.ofNat 64 pos' ∧
            s'.getReg .x10 = IN_BASE ∧ s'.getReg .x11 = BitVec.ofNat 64 ks.length ∧
            s'.getReg .x13 = opW ∧ s'.getReg .x14 = keyW ∧ s'.getReg .x15 = valW ∧
            s'.getReg .x16 = OUT_BASE ∧
            s'.cost.le (s.cost + { alu := 2 * rem, mem := rem, branch := 3 * rem, mulDiv := 0 }) ∧
            ((∃ hpos' : pos' < ks.length, ks[pos']'hpos' = keyW ∧ s'.pc = CODE_BASE + 256#64) ∨
             (∃ _ : pos' ≤ ks.length, (¬ ∃ (i : Nat) (hi : i < ks.length), ks[i]'hi = keyW) ∧
              (∀ i (hi : i < pos'), (ks[i]'(by omega)).toNat < keyW.toNat) ∧
              (∀ i (hi : i < ks.length), pos' ≤ i → keyW.toNat < (ks[i]'hi).toNat) ∧
              s'.pc = CODE_BASE + 44#64)) := by
        intro rem
        induction rem with
        | zero => intro _ _ _ h; omega
        | succ rem' ih =>
          intro s pos hsum _ hltPrev hcode hpc hmem hx1 hx5 hx6 hx7 hx10 hx11 hx13 hx14 hx15 hx16 hx28
          have hposLt : pos < ks.length := by omega
          -- Inst 5: LD x29, 0(x28)
          obtain ⟨t1, ht1, hp1, hc1, hm1, hco1, hr1⟩ := mk_step_reg (by
            have hf : s.code s.pc = some (encode (.LD .x29 .x28 0#12)) := by
              rw [hcode, hpc]; exact fetch_map 5 (.LD .x29 .x28 0#12) rfl (by decide)
            have hv : isValidAlignedAddr (s.getReg .x28 + BitVec.signExtend 64 0#12) 8 = true := by
              rw [hx28, add_zero_imm]; exact inBase_valid_dword pos (by omega)
            have hst := step_LD s .x29 .x28 0#12 hf hv
            rw [hpc, hx28, add_zero_imm, hmem, hmemK0 pos hposLt] at hst
            simpa [show (CODE_BASE + 20#64) + 4#64 = CODE_BASE + 24#64 by decide] using hst) (by decide)
          rw [hcode] at hc1; rw [hmem] at hm1
          -- Inst 6: BEQ x29, x14, 232 (-> found idx 64)
          by_cases hEqK : ks[pos]'hposLt = keyW
          · have heqT : (t1.getReg .x29 == t1.getReg .x14) = true := by
              rw [hr1 .x29, hr1 .x14]; simp [hx14, hEqK]
            obtain ⟨t2, ht2, hp2, hc2, hm2, hco2, hr2⟩ := mk_step_pc (by
              have hf : t1.code t1.pc = some (encode (.BEQ .x29 .x14 232#13)) := by
                rw [hc1, hp1]; exact fetch_map 6 (.BEQ .x29 .x14 232#13) rfl (by decide)
              have hst := step_BEQ t1 .x29 .x14 232#13 hf rfl (fun _ => by rw [hp1]; decide)
              rw [heqT, hp1] at hst
              simpa [show (CODE_BASE + 24#64) + BitVec.signExtend 64 232#13 = CODE_BASE + 256#64 by decide] using hst)
            rw [hc1] at hc2; rw [hm1] at hm2; rw [hco1] at hco2
            refine ⟨2, t2, pos, by rw [stepN_cons 1 s t1 ht1, stepN_cons 0 t1 t2 ht2]; rfl,
              hc2, hm2, by simp [hr2, hr1, hx1], by simp [hr2, hr1, hx5], by simp [hr2, hr1, hx6],
              by simp [hr2, hr1, hx7], by simp [hr2, hr1, hx10], by simp [hr2, hr1, hx11],
              by simp [hr2, hr1, hx13], by simp [hr2, hr1, hx14], by simp [hr2, hr1, hx15],
              by simp [hr2, hr1, hx16], by rw [hco2]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
              Or.inl ⟨hposLt, hEqK, hp2⟩⟩
          · have heqF : (t1.getReg .x29 == t1.getReg .x14) = false := by
              rw [hr1 .x29, hr1 .x14]; simp [hx14, hEqK]
            obtain ⟨t2, ht2, hp2, hc2, hm2, hco2, hr2⟩ := mk_step_pc (by
              have hf : t1.code t1.pc = some (encode (.BEQ .x29 .x14 232#13)) := by
                rw [hc1, hp1]; exact fetch_map 6 (.BEQ .x29 .x14 232#13) rfl (by decide)
              have hst := step_BEQ t1 .x29 .x14 232#13 hf rfl (fun _ => by rw [hp1]; decide)
              rw [heqF, hp1] at hst
              simpa [show (CODE_BASE + 24#64) + 4#64 = CODE_BASE + 28#64 by decide] using hst)
            rw [hc1] at hc2; rw [hm1] at hm2; rw [hco1] at hco2
            -- Inst 7: BLTU x14, x29, 16 (-> not_found idx 11 if keyW < ks[pos])
            have hult7 : BitVec.ult (t2.getReg .x14) (t2.getReg .x29) = decide (keyW.toNat < (ks[pos]'hposLt).toNat) := by
              rw [hr2 .x14, hr2 .x29, hr1 .x14, hr1 .x29]; simp [hx14, BitVec.ult]
            by_cases hLtK : keyW.toNat < (ks[pos]'hposLt).toNat
            · obtain ⟨t3, ht3, hp3, hc3, hm3, hco3, hr3⟩ := mk_step_pc (by
                have hf : t2.code t2.pc = some (encode (.BLTU .x14 .x29 16#13)) := by
                  rw [hc2, hp2]; exact fetch_map 7 (.BLTU .x14 .x29 16#13) rfl (by decide)
                have hst := step_BLTU t2 .x14 .x29 16#13 hf rfl (fun _ => by rw [hp2]; decide)
                rw [hult7, hp2] at hst; simp [hLtK] at hst
                simpa [show (CODE_BASE + 28#64) + BitVec.signExtend 64 16#13 = CODE_BASE + 44#64 by decide] using hst)
              rw [hc2] at hc3; rw [hm2] at hm3; rw [hco2] at hco3
              have hNoMem : ¬ ∃ (i : Nat) (hi : i < ks.length), ks[i]'hi = keyW := by
                rintro ⟨i, hi, heqi⟩
                by_cases hip : i < pos
                · have := hltPrev i hip; rw [heqi] at this; omega
                · by_cases hieq : i = pos
                  · subst hieq; exact hEqK heqi
                  · have := strictlySorted_lt ks hSort pos i hposLt hi (by omega)
                    rw [heqi] at this; omega
              refine ⟨3, t3, pos, by rw [stepN_cons 2 s t1 ht1, stepN_cons 1 t1 t2 ht2, stepN_cons 0 t2 t3 ht3]; rfl,
                hc3, hm3, by simp [hr3, hr2, hr1, hx1], by simp [hr3, hr2, hr1, hx5], by simp [hr3, hr2, hr1, hx6],
                by simp [hr3, hr2, hr1, hx7], by simp [hr3, hr2, hr1, hx10], by simp [hr3, hr2, hr1, hx11],
                by simp [hr3, hr2, hr1, hx13], by simp [hr3, hr2, hr1, hx14], by simp [hr3, hr2, hr1, hx15],
                by simp [hr3, hr2, hr1, hx16], by rw [hco3]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
                Or.inr ⟨by omega, hNoMem, hltPrev, fun i hi hge => by
                  by_cases hieq : i = pos
                  · subst hieq; exact hLtK
                  · have := strictlySorted_lt ks hSort pos i hposLt hi (by omega); omega, hp3⟩⟩
            · obtain ⟨t3, ht3, hp3, hc3, hm3, hco3, hr3⟩ := mk_step_pc (by
                have hf : t2.code t2.pc = some (encode (.BLTU .x14 .x29 16#13)) := by
                  rw [hc2, hp2]; exact fetch_map 7 (.BLTU .x14 .x29 16#13) rfl (by decide)
                have hst := step_BLTU t2 .x14 .x29 16#13 hf rfl (fun _ => by rw [hp2]; decide)
                rw [hult7, hp2] at hst; simp [hLtK] at hst
                simpa [show (CODE_BASE + 28#64) + 4#64 = CODE_BASE + 32#64 by decide] using hst)
              rw [hc2] at hc3; rw [hm2] at hm3; rw [hco2] at hco3
              have hPosLtKey : (ks[pos]'hposLt).toNat < keyW.toNat := by
                have hne : (ks[pos]'hposLt).toNat ≠ keyW.toNat := fun h => hEqK (BitVec.eq_of_toNat_eq h)
                omega
              have hltNext : ∀ j (hj : j < pos + 1), (ks[j]'(by omega)).toNat < keyW.toNat := by
                intro j hj
                by_cases hjeq : j = pos
                · subst hjeq; exact hPosLtKey
                · exact hltPrev j (by omega)
              obtain ⟨t4, ht4, hp4, hc4, hm4, hco4, hr4⟩ := mk_step_reg (by
                have hf : t3.code t3.pc = some (encode (.ADDI .x7 .x7 1#12)) := by
                  rw [hc3, hp3]; exact fetch_map 8 (.ADDI .x7 .x7 1#12) rfl (by decide)
                have hx7_3 : t3.getReg .x7 = BitVec.ofNat 64 pos := by simp [hr3, hr2, hr1, hx7]
                have hst := step_ADDI t3 .x7 .x7 1#12 hf
                rw [hp3, hx7_3, ofNat_add_1_map pos (by omega)] at hst
                simpa [show (CODE_BASE + 32#64) + 4#64 = CODE_BASE + 36#64 by decide] using hst) (by decide)
              rw [hc3] at hc4; rw [hm3] at hm4; rw [hco3] at hco4
              obtain ⟨t5, ht5, hp5, hc5, hm5, hco5, hr5⟩ := mk_step_reg (by
                have hf : t4.code t4.pc = some (encode (.ADDI .x28 .x28 8#12)) := by
                  rw [hc4, hp4]; exact fetch_map 9 (.ADDI .x28 .x28 8#12) rfl (by decide)
                have hx28_4' : t4.getReg .x28 = IN_BASE + BitVec.ofNat 64 (8 * pos) := by simp [hr4, hr3, hr2, hr1, hx28]
                have hst := step_ADDI t4 .x28 .x28 8#12 hf
                rw [hp4, hx28_4', addr_add_imm IN_BASE (8 * pos) 8 8#12 rfl (by omega),
                    show 8 * pos + 8 = 8 * (pos + 1) by omega] at hst
                simpa [show (CODE_BASE + 36#64) + 4#64 = CODE_BASE + 40#64 by decide] using hst) (by decide)
              rw [hc4] at hc5; rw [hm4] at hm5; rw [hco4] at hco5
              have hult10 : BitVec.ult (t5.getReg .x7) (t5.getReg .x11) = decide (pos + 1 < ks.length) := by
                rw [hr5 .x7, hr5 .x11]; simp only [reduceCtorEq, ↓reduceIte, hr4, hr3, hr2, hr1, hx11]
                exact ult_ofNat (pos + 1) ks.length (by omega) (by omega)
              cases rem' with
              | zero =>
                have hEnd : ¬ (pos + 1 < ks.length) := by omega
                obtain ⟨t6, ht6, hp6, hc6, hm6, hco6, hr6⟩ := mk_step_pc (by
                  have hf : t5.code t5.pc = some (encode (.BLTU .x7 .x11 (BitVec.ofNat 13 (8192 - 20)))) := by
                    rw [hc5, hp5]; exact fetch_map 10 (.BLTU .x7 .x11 (BitVec.ofNat 13 (8192 - 20))) rfl (by decide)
                  have hst := step_BLTU t5 .x7 .x11 (BitVec.ofNat 13 (8192 - 20)) hf rfl (fun _ => by rw [hp5]; decide)
                  rw [hult10, hp5] at hst; simp [hEnd] at hst
                  simpa [show (CODE_BASE + 40#64) + 4#64 = CODE_BASE + 44#64 by decide] using hst)
                rw [hc5] at hc6; rw [hm5] at hm6; rw [hco5] at hco6
                have hNoMem : ¬ ∃ (i : Nat) (hi : i < ks.length), ks[i]'hi = keyW := by
                  rintro ⟨i, hi, heqi⟩
                  have := hltNext i (by omega); rw [heqi] at this; omega
                refine ⟨6, t6, pos + 1,
                  by rw [stepN_cons 5 s t1 ht1, stepN_cons 4 t1 t2 ht2, stepN_cons 3 t2 t3 ht3,
                         stepN_cons 2 t3 t4 ht4, stepN_cons 1 t4 t5 ht5, stepN_cons 0 t5 t6 ht6]; rfl,
                  hc6, hm6, by simp [hr6, hr5, hr4, hr3, hr2, hr1, hx1],
                  by simp [hr6, hr5, hr4, hr3, hr2, hr1, hx5], by simp [hr6, hr5, hr4, hr3, hr2, hr1, hx6],
                  by simp [hr6, hr5, hr4], by simp [hr6, hr5, hr4, hr3, hr2, hr1, hx10],
                  by simp [hr6, hr5, hr4, hr3, hr2, hr1, hx11], by simp [hr6, hr5, hr4, hr3, hr2, hr1, hx13],
                  by simp [hr6, hr5, hr4, hr3, hr2, hr1, hx14], by simp [hr6, hr5, hr4, hr3, hr2, hr1, hx15],
                  by simp [hr6, hr5, hr4, hr3, hr2, hr1, hx16],
                  by rw [hco6]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
                  Or.inr ⟨by omega, hNoMem, hltNext, fun _ hi hge => by omega, hp6⟩⟩
              | succ rem'' =>
                have hCont : pos + 1 < ks.length := by omega
                obtain ⟨t6, ht6, hp6, hc6, hm6, hco6, hr6⟩ := mk_step_pc (by
                  have hf : t5.code t5.pc = some (encode (.BLTU .x7 .x11 (BitVec.ofNat 13 (8192 - 20)))) := by
                    rw [hc5, hp5]; exact fetch_map 10 (.BLTU .x7 .x11 (BitVec.ofNat 13 (8192 - 20))) rfl (by decide)
                  have hst := step_BLTU t5 .x7 .x11 (BitVec.ofNat 13 (8192 - 20)) hf rfl (fun _ => by rw [hp5]; decide)
                  rw [hult10, hp5] at hst; simp [hCont] at hst
                  simpa [show (CODE_BASE + 40#64) + BitVec.signExtend 64 (BitVec.ofNat 13 (8192 - 20)) = CODE_BASE + 20#64 by decide] using hst)
                rw [hc5] at hc6; rw [hm5] at hm6; rw [hco5] at hco6
                obtain ⟨stR, sR, pos', hsR, hcR, hmR, hx1R, hx5R, hx6R, hx7R, hx10R, hx11R, hx13R, hx14R, hx15R, hx16R, hcoR, hresR⟩ :=
                  ih t6 (pos + 1) (by omega) (by omega) hltNext hc6 hp6 hm6
                    (by simp [hr6, hr5, hr4, hr3, hr2, hr1, hx1])
                    (by simp [hr6, hr5, hr4, hr3, hr2, hr1, hx5])
                    (by simp [hr6, hr5, hr4, hr3, hr2, hr1, hx6])
                    (by simp [hr6, hr5, hr4])
                    (by simp [hr6, hr5, hr4, hr3, hr2, hr1, hx10])
                    (by simp [hr6, hr5, hr4, hr3, hr2, hr1, hx11])
                    (by simp [hr6, hr5, hr4, hr3, hr2, hr1, hx13])
                    (by simp [hr6, hr5, hr4, hr3, hr2, hr1, hx14])
                    (by simp [hr6, hr5, hr4, hr3, hr2, hr1, hx15])
                    (by simp [hr6, hr5, hr4, hr3, hr2, hr1, hx16])
                    (by rw [hr6 .x28, hr5 .x28]; rfl)
                refine ⟨6 + stR, sR, pos',
                  stepN_trans (by rw [stepN_cons 5 s t1 ht1, stepN_cons 4 t1 t2 ht2, stepN_cons 3 t2 t3 ht3,
                                      stepN_cons 2 t3 t4 ht4, stepN_cons 1 t4 t5 ht5, stepN_cons 0 t5 t6 ht6]; rfl) hsR,
                  hcR, hmR, hx1R, hx5R, hx6R, hx7R, hx10R, hx11R, hx13R, hx14R, hx15R, hx16R, ?_, hresR⟩
                refine ⟨?_, ?_, ?_, ?_⟩
                · have := hcoR.1; rw [hco6] at this; simp at this ⊢; omega
                · have := hcoR.2.1; rw [hco6] at this; simp at this ⊢; omega
                · have := hcoR.2.2.1; rw [hco6] at this; simp at this ⊢; omega
                · have := hcoR.2.2.2; rw [hco6] at this; simp at this ⊢; omega
      obtain ⟨stL, sL, pos', hsL, hcL, hmL, hx1L, hx5L, hx6L, hx7L, hx10L, hx11L, hx13L, hx14L, hx15L, hx16L, hcoL, hresL⟩ :=
        hloopF ks.length s5 0 (by omega) (by omega) (fun _ h => by omega) hc5 hp5 hm5
          (by rw [hr5]; exact hx1_4) (by rw [hr5]; exact hx5_4) (by rw [hr5]; exact hx6_4)
          (by rw [hr5]; exact hx7_4) (by rw [hr5]; exact hx10_4) (by rw [hr5]; exact hx11_4)
          (by rw [hr5]; exact hx13_4) (by rw [hr5]; exact hx14_4) (by rw [hr5]; exact hx15_4)
          (by rw [hr5]; exact hx16_4) (by rw [hr5]; exact hx28_4)
      refine ⟨1 + stL, sL, pos', stepN_trans (by rw [stepN_cons 0 s4 s5 hs5]; rfl) hsL,
        hcL, hmL, hx1L, hx5L, hx6L, hx7L, hx10L, hx11L, hx13L, hx14L, hx15L, hx16L, ?_, hresL⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · have := hcoL.1; rw [hco5] at this; simp at this ⊢; omega
      · have := hcoL.2.1; rw [hco5] at this; simp at this ⊢; omega
      · have := hcoL.2.2.1; rw [hco5] at this; simp at this ⊢; omega
      · have := hcoL.2.2.2; rw [hco5] at this; simp at this ⊢; omega
  obtain ⟨stF, sF, pos, hsF, hcF, hmF, hx1F, hx5F, hx6F, hx7F, hx10F, hx11F, hx13F, hx14F, hx15F, hx16F, hcoF, hresF⟩ := hfind
  have hsz : pureInputSize [ks, vs] = ks.length := by simp [pureInputSize, hEqLen]
  have hproF : stepN (4 + stF) s0 = some sF := stepN_trans hpro4 hsF
  have hmemFK : ∀ i (hi : i < ks.length), readDword sF.mem (IN_BASE + BitVec.ofNat 64 (8 * i)) = ks[i]'hi := by
    rw [hmF]; exact hmemK0
  have hmemFV : ∀ i (hi : i < ks.length), readDword sF.mem (IN_BASE + BitVec.ofNat 64 (8 * (ks.length + i))) = vs[i]'(by omega) := by
    rw [hmF]; exact hmemV0
  -- Split on found (PC+256) vs not_found (PC+44), then op == 0 vs op == 1
  rcases hresF with ⟨hposLt, hHit, hpF⟩ | ⟨hposLe, hNoMem, hBefore, hAfter, hpF⟩
  · -- FOUND at pos (idx 64: BNE x13, x0, +36 -> overwrite idx 73)
    by_cases hop0 : opW = 0#64
    · -- Lookup HIT (idx 64 -> 65..72)
      have hne64 : (sF.getReg .x13 != sF.getReg .x0) = false := by rw [hx13F, hop0]; rfl
      obtain ⟨u1, hu1, hpu1, hcu1, hmu1, hcou1, hru1⟩ := mk_step_pc (by
        have hf : sF.code sF.pc = some (encode (.BNE .x13 .x0 36#13)) := by
          rw [hcF, hpF]; exact fetch_map 64 (.BNE .x13 .x0 36#13) rfl (by decide)
        have hst := step_BNE sF .x13 .x0 36#13 hf rfl (fun _ => by rw [hpF]; decide)
        rw [hne64, hpF] at hst
        simpa [show (CODE_BASE + 256#64) + 4#64 = CODE_BASE + 260#64 by decide] using hst)
      rw [hcF] at hcu1
      obtain ⟨u2, hu2, hpu2, hcu2, hmu2, hcou2, hru2⟩ := mk_step_reg (by
        have hf : u1.code u1.pc = some (encode (.SLLI .x30 .x7 3#6)) := by
          rw [hcu1, hpu1]; exact fetch_map 65 (.SLLI .x30 .x7 3#6) rfl (by decide)
        have hst := step_SLLI u1 .x30 .x7 3#6 hf
        rw [hpu1, hru1, hx7F, shl3_ofNat pos (by omega)] at hst
        simpa [show (CODE_BASE + 260#64) + 4#64 = CODE_BASE + 264#64 by decide] using hst) (by decide)
      rw [hcu1] at hcu2; rw [hmu1] at hmu2; rw [hcou1] at hcou2
      obtain ⟨u3, hu3, hpu3, hcu3, hmu3, hcou3, hru3⟩ := mk_step_reg (by
        have hf : u2.code u2.pc = some (encode (.ADD .x12 .x6 .x30)) := by
          rw [hcu2, hpu2]; exact fetch_map 66 (.ADD .x12 .x6 .x30) rfl (by decide)
        have hst := step_ADD u2 .x12 .x6 .x30 hf
        rw [hpu2, hru2 .x6, hru2 .x30] at hst
        simp only [reduceCtorEq, ↓reduceIte, hru1, hx6F, addr_add_ofNat IN_BASE (8 * ks.length) (8 * pos) (by omega),
          show 8 * ks.length + 8 * pos = 8 * (ks.length + pos) by omega] at hst
        simpa [show (CODE_BASE + 264#64) + 4#64 = CODE_BASE + 268#64 by decide] using hst) (by decide)
      rw [hcu2] at hcu3; rw [hmu2] at hmu3; rw [hcou2] at hcou3
      obtain ⟨u4, hu4, hpu4, hcu4, hmu4, hcou4, hru4⟩ := mk_step_reg (by
        have hf : u3.code u3.pc = some (encode (.LD .x29 .x12 0#12)) := by
          rw [hcu3, hpu3]; exact fetch_map 67 (.LD .x29 .x12 0#12) rfl (by decide)
        have hx12_3 : u3.getReg .x12 = IN_BASE + BitVec.ofNat 64 (8 * (ks.length + pos)) := by rw [hru3 .x12]; rfl
        have hv : isValidAlignedAddr (u3.getReg .x12 + BitVec.signExtend 64 0#12) 8 = true := by
          rw [hx12_3, add_zero_imm]; exact inBase_valid_dword (ks.length + pos) (by omega)
        have hst := step_LD u3 .x29 .x12 0#12 hf hv
        rw [hpu3, hx12_3, add_zero_imm, hmu3, hmemFV pos hposLt] at hst
        simpa [show (CODE_BASE + 268#64) + 4#64 = CODE_BASE + 272#64 by decide] using hst) (by decide)
      rw [hcu3] at hcu4; rw [hcou3] at hcou4
      obtain ⟨u5, hu5, hpu5, hcu5, hmu5, hcou5, hru5⟩ := mk_step_mem (by
        have hf : u4.code u4.pc = some (encode (.SD .x16 .x0 0#12)) := by
          rw [hcu4, hpu4]; exact fetch_map 68 (.SD .x16 .x0 0#12) rfl (by decide)
        have hx16_4 : u4.getReg .x16 = OUT_BASE := by simp [hru4, hru3, hru2, hru1, hx16F]
        have hv : isValidAlignedAddr (u4.getReg .x16 + BitVec.signExtend 64 0#12) 8 = true := by
          rw [hx16_4, add_zero_imm]; exact outBase_valid_dword 0 (by decide) (by decide)
        have hst := step_SD u4 .x16 .x0 0#12 hf hv
        rw [hpu4, hx16_4, add_zero_imm] at hst; simpa [show (CODE_BASE + 272#64) + 4#64 = CODE_BASE + 276#64 by decide] using hst)
      rw [hcu4] at hcu5; rw [hcou4] at hcou5
      obtain ⟨u6, hu6, hpu6, hcu6, hmu6, hcou6, hru6⟩ := mk_step_mem (by
        have hf : u5.code u5.pc = some (encode (.SD .x16 .x29 8#12)) := by
          rw [hcu5, hpu5]; exact fetch_map 69 (.SD .x16 .x29 8#12) rfl (by decide)
        have hx16_5 : u5.getReg .x16 = OUT_BASE := by simp [hru5, hru4, hru3, hru2, hru1, hx16F]
        have hx29_5 : u5.getReg .x29 = vs[pos]'(by omega) := by simp [hru5, hru4]
        have hv : isValidAlignedAddr (u5.getReg .x16 + BitVec.signExtend 64 8#12) 8 = true := by
          rw [hx16_5]; exact outBase_valid_dword 8 (by decide) (by decide)
        have hst := step_SD u5 .x16 .x29 8#12 hf hv
        rw [hpu5, hx16_5, hx29_5] at hst; simpa [show (CODE_BASE + 276#64) + 4#64 = CODE_BASE + 280#64 by decide] using hst)
      rw [hcu5] at hcu6; rw [hcou5] at hcou6
      obtain ⟨u7, hu7, hpu7, hcu7, hmu7, hcou7, hru7⟩ := mk_step_reg (by
        have hf : u6.code u6.pc = some (encode (.ADDI .x10 .x29 0#12)) := by
          rw [hcu6, hpu6]; exact fetch_map 70 (.ADDI .x10 .x29 0#12) rfl (by decide)
        have hx29_6 : u6.getReg .x29 = vs[pos]'(by omega) := by simp [hru6, hru5, hru4]
        have hst := step_ADDI u6 .x10 .x29 0#12 hf
        rw [hpu6, hx29_6, add_zero_imm] at hst
        simpa [show (CODE_BASE + 280#64) + 4#64 = CODE_BASE + 284#64 by decide] using hst) (by decide)
      rw [hcu6] at hcu7; rw [hcou6] at hcou7
      obtain ⟨u8, hu8, hpu8, hcu8, hmu8, hcou8, hru8⟩ := mk_step_reg (by
        have hf : u7.code u7.pc = some (encode (.ADDI .x11 .x0 0#12)) := by
          rw [hcu7, hpu7]; exact fetch_map 71 (.ADDI .x11 .x0 0#12) rfl (by decide)
        have hst := step_ADDI u7 .x11 .x0 0#12 hf
        rw [hpu7] at hst
        simpa [show (CODE_BASE + 284#64) + 4#64 = CODE_BASE + 288#64 by decide,
               show u7.getReg .x0 + BitVec.signExtend 64 0#12 = 0#64 by simp] using hst) (by decide)
      rw [hcu7] at hcu8; rw [hcou7] at hcou8
      obtain ⟨u9, hu9, hpu9, _, hmu9, hcou9, hru9⟩ := mk_step_ret (by
        have hf : u8.code u8.pc = some (encode (.JALR .x0 .x1 0#12)) := by
          rw [hcu8, hpu8]; exact fetch_map 72 (.JALR .x0 .x1 0#12) rfl (by decide)
        have hx1_8 : u8.getReg .x1 = HALT_ADDR := by simp [hru8, hru7, hru6, hru5, hru4, hru3, hru2, hru1, hx1F]
        have hst := step_JALR u8 .x0 .x1 0#12 hf (by rw [hx1_8]; decide)
        rw [hx1_8] at hst
        simpa [show (HALT_ADDR + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64 = HALT_ADDR by decide] using hst)
      rw [hcou8] at hcou9
      have hx10U : u9.getReg .x10 = vs[pos]'(by omega) := by rw [hru9, hru8]; simp [hru7]
      have hx11U : u9.getReg .x11 = 0#64 := by rw [hru9, hru8]; rfl
      have hmem0U : readDword u9.mem OUT_BASE = 0#64 := by
        rw [hmu9, hmu8, hmu7, hmu6]
        have h0 := readDword_outBase_after_write_outBase_ne u5.mem 0 8 (vs[pos]'(by omega)) (by decide) (by decide) (by decide) (by decide) (by decide)
        simp only [BitVec.add_zero] at h0
        rw [h0, hmu5, readDword_writeDword_same]
      have hmem8U : readDword u9.mem (OUT_BASE + 8#64) = vs[pos]'(by omega) := by
        rw [hmu9, hmu8, hmu7, hmu6, readDword_writeDword_same]
      subst hop0
      have hlu : m.lookup keyW = some (vs[pos]'(by omega)) :=
        (map256_lookup_some_iff_idx m keyW (vs[pos]'(by omega))).mpr ⟨pos, hposLt, hHit, rfl⟩
      refine ⟨(4 + stF) + 9, u9,
        stepN_trans hproF (by rw [stepN_cons 8 sF u1 hu1, stepN_cons 7 u1 u2 hu2, stepN_cons 6 u2 u3 hu3,
                                  stepN_cons 5 u3 u4 hu4, stepN_cons 4 u4 u5 hu5, stepN_cons 3 u5 u6 hu6,
                                  stepN_cons 2 u6 u7 hu7, stepN_cons 1 u7 u8 hu8, stepN_cons 0 u8 u9 hu9]; rfl),
        hpu9,
        ⟨fun _ => ⟨fun v hv => by rw [hlu] at hv; cases hv; exact ⟨hx11U, hx10U, hmem0U, hmem8U⟩,
                   fun hno => by rw [hlu] at hno; cases hno⟩,
         fun hne => absurd rfl hne⟩⟩
    · -- OVERWRITE (opW != 0, idx 64 -> 73..93)
      have hne64 : (sF.getReg .x13 != sF.getReg .x0) = true := by rw [hx13F]; simp [hop0]
      have hopNe0 : opW.toNat ≠ 0 := fun h => hop0 (BitVec.eq_of_toNat_eq h)
      obtain ⟨u1, hu1, hpu1, hcu1, hmu1, hcou1, hru1⟩ := mk_step_pc (by
        have hf : sF.code sF.pc = some (encode (.BNE .x13 .x0 36#13)) := by
          rw [hcF, hpF]; exact fetch_map 64 (.BNE .x13 .x0 36#13) rfl (by decide)
        have hst := step_BNE sF .x13 .x0 36#13 hf rfl (fun _ => by rw [hpF]; decide)
        rw [hne64, hpF] at hst
        simpa [show (CODE_BASE + 256#64) + BitVec.signExtend 64 36#13 = CODE_BASE + 292#64 by decide] using hst)
      rw [hcF] at hcu1
      obtain ⟨u2, hu2, hpu2, hcu2, hmu2, hcou2, hru2⟩ := mk_step_mem (by
        have hf : u1.code u1.pc = some (encode (.SD .x16 .x0 0#12)) := by
          rw [hcu1, hpu1]; exact fetch_map 73 (.SD .x16 .x0 0#12) rfl (by decide)
        have hv : isValidAlignedAddr (u1.getReg .x16 + BitVec.signExtend 64 0#12) 8 = true := by
          rw [hru1, hx16F, add_zero_imm]; exact outBase_valid_dword 0 (by decide) (by decide)
        have hst := step_SD u1 .x16 .x0 0#12 hf hv
        rw [hpu1] at hst; simpa [show (CODE_BASE + 292#64) + 4#64 = CODE_BASE + 296#64 by decide] using hst)
      rw [hcu1] at hcu2; rw [hcou1] at hcou2
      obtain ⟨u3, hu3, hpu3, hcu3, hmu3, hcou3, hru3⟩ := mk_step_mem (by
        have hf : u2.code u2.pc = some (encode (.SD .x16 .x11 8#12)) := by
          rw [hcu2, hpu2]; exact fetch_map 74 (.SD .x16 .x11 8#12) rfl (by decide)
        have hv : isValidAlignedAddr (u2.getReg .x16 + BitVec.signExtend 64 8#12) 8 = true := by
          rw [hru2, hru1, hx16F]; exact outBase_valid_dword 8 (by decide) (by decide)
        have hst := step_SD u2 .x16 .x11 8#12 hf hv
        rw [hpu2] at hst; simpa [show (CODE_BASE + 296#64) + 4#64 = CODE_BASE + 300#64 by decide] using hst)
      rw [hcu2] at hcu3; rw [hcou2] at hcou3
      obtain ⟨u4, hu4, hpu4, hcu4, hmu4, hcou4, hru4⟩ := mk_step_reg (by
        have hf : u3.code u3.pc = some (encode (.ADDI .x9 .x16 16#12)) := by
          rw [hcu3, hpu3]; exact fetch_map 75 (.ADDI .x9 .x16 16#12) rfl (by decide)
        have hx16_3 : u3.getReg .x16 = OUT_BASE := by rw [hru3, hru2, hru1]; exact hx16F
        have hst := step_ADDI u3 .x9 .x16 16#12 hf
        rw [hpu3, hx16_3] at hst
        simpa [show (CODE_BASE + 300#64) + 4#64 = CODE_BASE + 304#64 by decide,
               show OUT_BASE + BitVec.signExtend 64 16#12 = OUT_BASE + BitVec.ofNat 64 16 by decide] using hst) (by decide)
      rw [hcu3] at hcu4; rw [hcou3] at hcou4
      obtain ⟨u5, hu5, hpu5, hcu5, hmu5, hcou5, hru5⟩ := mk_step_reg (by
        have hf : u4.code u4.pc = some (encode (.ADD .x31 .x9 .x5)) := by
          rw [hcu4, hpu4]; exact fetch_map 76 (.ADD .x31 .x9 .x5) rfl (by decide)
        have hst := step_ADD u4 .x31 .x9 .x5 hf
        rw [hpu4, hru4 .x9, hru4 .x5] at hst
        simp only [↓reduceIte, reduceCtorEq, hru3, hru2, hru1, hx5F,
          addr_add_ofNat OUT_BASE 16 (8 * ks.length) (by omega)] at hst
        simpa [show (CODE_BASE + 304#64) + 4#64 = CODE_BASE + 308#64 by decide] using hst) (by decide)
      rw [hcu4] at hcu5; rw [hmu4] at hmu5; rw [hcou4] at hcou5
      obtain ⟨u6, hu6, hpu6, hcu6, hmu6, hcou6, hru6⟩ := mk_step_reg (by
        have hf : u5.code u5.pc = some (encode (.ADDI .x28 .x0 0#12)) := by
          rw [hcu5, hpu5]; exact fetch_map 77 (.ADDI .x28 .x0 0#12) rfl (by decide)
        have hst := step_ADDI u5 .x28 .x0 0#12 hf
        rw [hpu5] at hst
        simpa [show (CODE_BASE + 308#64) + 4#64 = CODE_BASE + 312#64 by decide,
               show u5.getReg .x0 + BitVec.signExtend 64 0#12 = 0#64 by simp] using hst) (by decide)
      rw [hcu5] at hcu6; rw [hmu5] at hmu6; rw [hcou5] at hcou6
      have hmemU6Out0 : readDword u6.mem OUT_BASE = 0#64 := by
        rw [hmu6, hmu3, show u2.getReg .x16 + 8#64 = OUT_BASE + BitVec.ofNat 64 8 by rw [hru2, hru1, hx16F]]
        have h0 := readDword_outBase_after_write_outBase_ne u2.mem 0 8 (u2.getReg .x11) (by decide) (by decide) (by decide) (by decide) (by decide)
        simp only [BitVec.add_zero] at h0
        rw [h0, hmu2, show u1.getReg .x16 = OUT_BASE by rw [hru1, hx16F], readDword_writeDword_same]
      have hmemU6Out8 : readDword u6.mem (OUT_BASE + 8#64) = BitVec.ofNat 64 ks.length := by
        rw [hmu6, hmu3, show u2.getReg .x16 + 8#64 = OUT_BASE + 8#64 by rw [hru2, hru1, hx16F],
            readDword_writeDword_same, hru2, hru1, hx11F]
      have hmemU6K : ∀ i (hi : i < ks.length), readDword u6.mem (IN_BASE + BitVec.ofNat 64 (8 * i)) = ks[i]'hi := by
        intro i hi
        rw [hmu6, hmu3, show u2.getReg .x16 + 8#64 = OUT_BASE + BitVec.ofNat 64 8 by rw [hru2, hru1, hx16F],
            readDword_inBase_after_write_outBase _ i 8 _ (by omega) (by decide),
            hmu2, show u1.getReg .x16 = OUT_BASE + BitVec.ofNat 64 0 by rw [hru1, hx16F]; decide,
            readDword_inBase_after_write_outBase _ i 0 _ (by omega) (by decide), hmu1]
        exact hmemFK i hi
      have hmemU6V : ∀ i (hi : i < ks.length), readDword u6.mem (IN_BASE + BitVec.ofNat 64 (8 * (ks.length + i))) = vs[i]'(by omega) := by
        intro i hi
        rw [hmu6, hmu3, show u2.getReg .x16 + 8#64 = OUT_BASE + BitVec.ofNat 64 8 by rw [hru2, hru1, hx16F],
            readDword_inBase_after_write_outBase _ (ks.length + i) 8 _ (by omega) (by decide),
            hmu2, show u1.getReg .x16 = OUT_BASE + BitVec.ofNat 64 0 by rw [hru1, hx16F]; decide,
            readDword_inBase_after_write_outBase _ (ks.length + i) 0 _ (by omega) (by decide), hmu1]
        exact hmemFV i hi
      -- ow_loop (idx 78..90) over rem = ks.length - j
      have howLoop : ∀ (rem : Nat) (s : MachineState) (j : Nat),
          j + rem = ks.length → 1 ≤ rem →
          s.code = loadWords CODE_BASE map256Words → s.pc = CODE_BASE + 312#64 →
          s.getReg .x1 = HALT_ADDR →
          s.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * ks.length) →
          s.getReg .x7 = BitVec.ofNat 64 pos →
          s.getReg .x9 = OUT_BASE + BitVec.ofNat 64 16 →
          s.getReg .x10 = IN_BASE → s.getReg .x11 = BitVec.ofNat 64 ks.length →
          s.getReg .x15 = valW →
          s.getReg .x28 = BitVec.ofNat 64 j →
          s.getReg .x31 = OUT_BASE + BitVec.ofNat 64 (16 + 8 * ks.length) →
          (∀ i (hi : i < ks.length), readDword s.mem (IN_BASE + BitVec.ofNat 64 (8 * i)) = ks[i]'hi) →
          (∀ i (hi : i < ks.length), readDword s.mem (IN_BASE + BitVec.ofNat 64 (8 * (ks.length + i))) = vs[i]'(by omega)) →
          ∃ st s', stepN st s = some s' ∧ s'.pc = CODE_BASE + 364#64 ∧
            s'.code = loadWords CODE_BASE map256Words ∧
            s'.getReg .x1 = HALT_ADDR ∧ s'.getReg .x11 = BitVec.ofNat 64 ks.length ∧
            s'.cost.le (s.cost + { alu := 7 * rem, mem := 4 * rem, branch := 2 * rem, mulDiv := 0 }) ∧
            (∀ off : Nat, off < 0xB000 → off % 8 = 0 →
              (∀ i, j ≤ i → i < ks.length → off ≠ 16 + 8 * i ∧ off ≠ 16 + 8 * ks.length + 8 * i) →
              readDword s'.mem (OUT_BASE + BitVec.ofNat 64 off) = readDword s.mem (OUT_BASE + BitVec.ofNat 64 off)) ∧
            (∀ i (hi : j ≤ i ∧ i < ks.length),
              readDword s'.mem (OUT_BASE + BitVec.ofNat 64 (16 + 8 * i)) = ks[i]'(by omega)) ∧
            (∀ i (hi : j ≤ i ∧ i < ks.length),
              readDword s'.mem (OUT_BASE + BitVec.ofNat 64 (16 + 8 * ks.length + 8 * i)) =
                if i = pos then valW else vs[i]'(by omega)) := by
        intro rem
        induction rem with
        | zero => intro _ _ _ h; omega
        | succ rem' ih =>
          intro s j hsum _ hcode hpc hx1 hx6 hx7 hx9 hx10 hx11 hx15 hx28 hx31 hmemK hmemV
          have hjLt : j < ks.length := by omega
          obtain ⟨w1, hw1, hpw1, hcw1, hmw1, hcow1, hrw1⟩ := mk_step_reg (by
            have hf : s.code s.pc = some (encode (.SLLI .x30 .x28 3#6)) := by
              rw [hcode, hpc]; exact fetch_map 78 (.SLLI .x30 .x28 3#6) rfl (by decide)
            have hst := step_SLLI s .x30 .x28 3#6 hf
            rw [hpc, hx28, shl3_ofNat j (by omega)] at hst
            simpa [show (CODE_BASE + 312#64) + 4#64 = CODE_BASE + 316#64 by decide] using hst) (by decide)
          rw [hcode] at hcw1
          obtain ⟨w2, hw2, hpw2, hcw2, hmw2, hcow2, hrw2⟩ := mk_step_reg (by
            have hf : w1.code w1.pc = some (encode (.ADD .x12 .x10 .x30)) := by
              rw [hcw1, hpw1]; exact fetch_map 79 (.ADD .x12 .x10 .x30) rfl (by decide)
            have hst := step_ADD w1 .x12 .x10 .x30 hf
            rw [hpw1, hrw1 .x10, hrw1 .x30] at hst; simp only [reduceCtorEq, ↓reduceIte, hx10] at hst
            simpa [show (CODE_BASE + 316#64) + 4#64 = CODE_BASE + 320#64 by decide] using hst) (by decide)
          rw [hcw1] at hcw2; rw [hmw1] at hmw2; rw [hcow1] at hcow2
          obtain ⟨w3, hw3, hpw3, hcw3, hmw3, hcow3, hrw3⟩ := mk_step_reg (by
            have hf : w2.code w2.pc = some (encode (.LD .x29 .x12 0#12)) := by
              rw [hcw2, hpw2]; exact fetch_map 80 (.LD .x29 .x12 0#12) rfl (by decide)
            have hx12_2 : w2.getReg .x12 = IN_BASE + BitVec.ofNat 64 (8 * j) := by rw [hrw2 .x12]; rfl
            have hv : isValidAlignedAddr (w2.getReg .x12 + BitVec.signExtend 64 0#12) 8 = true := by
              rw [hx12_2, add_zero_imm]; exact inBase_valid_dword j (by omega)
            have hst := step_LD w2 .x29 .x12 0#12 hf hv
            rw [hpw2, hx12_2, add_zero_imm, hmw2, hmemK j hjLt] at hst
            simpa [show (CODE_BASE + 320#64) + 4#64 = CODE_BASE + 324#64 by decide] using hst) (by decide)
          rw [hcw2] at hcw3; rw [hmw2] at hmw3; rw [hcow2] at hcow3
          obtain ⟨w4, hw4, hpw4, hcw4, hmw4, hcow4, hrw4⟩ := mk_step_reg (by
            have hf : w3.code w3.pc = some (encode (.ADD .x12 .x9 .x30)) := by
              rw [hcw3, hpw3]; exact fetch_map 81 (.ADD .x12 .x9 .x30) rfl (by decide)
            have hst := step_ADD w3 .x12 .x9 .x30 hf
            rw [hpw3, hrw3 .x9, hrw3 .x30, hrw2 .x9, hrw2 .x30, hrw1 .x9, hrw1 .x30] at hst
            simp only [reduceCtorEq, ↓reduceIte, hx9, addr_add_ofNat OUT_BASE 16 (8 * j) (by omega)] at hst
            simpa [show (CODE_BASE + 324#64) + 4#64 = CODE_BASE + 328#64 by decide] using hst) (by decide)
          rw [hcw3] at hcw4; rw [hmw3] at hmw4; rw [hcow3] at hcow4
          obtain ⟨w5, hw5, hpw5, hcw5, hmw5, hcow5, hrw5⟩ := mk_step_mem (by
            have hf : w4.code w4.pc = some (encode (.SD .x12 .x29 0#12)) := by
              rw [hcw4, hpw4]; exact fetch_map 82 (.SD .x12 .x29 0#12) rfl (by decide)
            have had : w4.getReg .x12 + BitVec.signExtend 64 0#12 = OUT_BASE + BitVec.ofNat 64 (16 + 8 * j) := by
              rw [hrw4 .x12]; simp only [↓reduceIte, add_zero_imm]
            have hv : isValidAlignedAddr (w4.getReg .x12 + BitVec.signExtend 64 0#12) 8 = true := by
              rw [had]; exact outBase_valid_dword (16 + 8 * j) (by omega) (by omega)
            have hst := step_SD w4 .x12 .x29 0#12 hf hv
            rw [hpw4, had] at hst; simpa [show (CODE_BASE + 328#64) + 4#64 = CODE_BASE + 332#64 by decide] using hst)
          rw [hcw4] at hcw5; rw [hcow4] at hcow5
          have hmem5K : ∀ i (hi : i < ks.length), readDword w5.mem (IN_BASE + BitVec.ofNat 64 (8 * i)) = ks[i]'hi := by
            intro i hi; rw [hmw5, readDword_inBase_after_write_outBase _ i (16 + 8 * j) _ (by omega) (by omega), hmw4]; exact hmemK i hi
          have hmem5V : ∀ i (hi : i < ks.length), readDword w5.mem (IN_BASE + BitVec.ofNat 64 (8 * (ks.length + i))) = vs[i]'(by omega) := by
            intro i hi; rw [hmw5, readDword_inBase_after_write_outBase _ (ks.length + i) (16 + 8 * j) _ (by omega) (by omega), hmw4]; exact hmemV i hi
          obtain ⟨w6, hw6, hpw6, hcw6, hmw6, hcow6, hrw6⟩ := mk_step_reg (by
            have hf : w5.code w5.pc = some (encode (.ADD .x12 .x6 .x30)) := by
              rw [hcw5, hpw5]; exact fetch_map 83 (.ADD .x12 .x6 .x30) rfl (by decide)
            have hst := step_ADD w5 .x12 .x6 .x30 hf
            rw [hpw5, hrw5 .x6, hrw5 .x30, hrw4 .x6, hrw4 .x30, hrw3 .x6, hrw3 .x30, hrw2 .x6, hrw2 .x30, hrw1 .x6, hrw1 .x30] at hst
            simp only [reduceCtorEq, ↓reduceIte, hx6, addr_add_ofNat IN_BASE (8 * ks.length) (8 * j) (by omega),
              show 8 * ks.length + 8 * j = 8 * (ks.length + j) by omega] at hst
            simpa [show (CODE_BASE + 332#64) + 4#64 = CODE_BASE + 336#64 by decide] using hst) (by decide)
          rw [hcw5] at hcw6; rw [hcow5] at hcow6
          obtain ⟨w7, hw7, hpw7, hcw7, hmw7, hcow7, hrw7⟩ := mk_step_reg (by
            have hf : w6.code w6.pc = some (encode (.LD .x29 .x12 0#12)) := by
              rw [hcw6, hpw6]; exact fetch_map 84 (.LD .x29 .x12 0#12) rfl (by decide)
            have hx12_6 : w6.getReg .x12 = IN_BASE + BitVec.ofNat 64 (8 * (ks.length + j)) := by rw [hrw6 .x12]; rfl
            have hv : isValidAlignedAddr (w6.getReg .x12 + BitVec.signExtend 64 0#12) 8 = true := by
              rw [hx12_6, add_zero_imm]; exact inBase_valid_dword (ks.length + j) (by omega)
            have hst := step_LD w6 .x29 .x12 0#12 hf hv
            rw [hpw6, hx12_6, add_zero_imm, hmw6, hmem5V j hjLt] at hst
            simpa [show (CODE_BASE + 336#64) + 4#64 = CODE_BASE + 340#64 by decide] using hst) (by decide)
          rw [hcw6] at hcw7; rw [hmw6] at hmw7; rw [hcow6] at hcow7
          have hst7 : stepN 7 s = some w7 := by
            rw [stepN_cons 6 s w1 hw1, stepN_cons 5 w1 w2 hw2, stepN_cons 4 w2 w3 hw3, stepN_cons 3 w3 w4 hw4,
                stepN_cons 2 w4 w5 hw5, stepN_cons 1 w5 w6 hw6, stepN_cons 0 w6 w7 hw7]; rfl
          -- Inst 85..86 -> idx 87 (PC+348): BNE x28, x7, 8; ADDI x29, x15, 0
          have hjoin87 : ∃ stJ sJ, stepN stJ w7 = some sJ ∧ sJ.pc = CODE_BASE + 348#64 ∧
              sJ.code = loadWords CODE_BASE map256Words ∧ sJ.mem = w7.mem ∧
              sJ.getReg .x29 = (if j = pos then valW else vs[j]'(by omega)) ∧
              (∀ r, r ≠ .x29 → sJ.getReg r = w7.getReg r) ∧
              sJ.cost.le (w7.cost + { alu := 1, mem := 0, branch := 1, mulDiv := 0 }) := by
            have hx28_7 : w7.getReg .x28 = BitVec.ofNat 64 j := by
              simp [hrw7, hrw6, hrw5, hrw4, hrw3, hrw2, hrw1, hx28]
            have hx7_7 : w7.getReg .x7 = BitVec.ofNat 64 pos := by
              simp [hrw7, hrw6, hrw5, hrw4, hrw3, hrw2, hrw1, hx7]
            by_cases hjeq : j = pos
            · have hneF : (w7.getReg .x28 != w7.getReg .x7) = false := by rw [hx28_7, hx7_7, hjeq]; simp
              obtain ⟨w8, hw8, hpw8, hcw8, hmw8, hcow8, hrw8⟩ := mk_step_pc (by
                have hf : w7.code w7.pc = some (encode (.BNE .x28 .x7 8#13)) := by
                  rw [hcw7, hpw7]; exact fetch_map 85 (.BNE .x28 .x7 8#13) rfl (by decide)
                have hst := step_BNE w7 .x28 .x7 8#13 hf rfl (fun _ => by rw [hpw7]; decide)
                rw [hneF, hpw7] at hst; simpa [show (CODE_BASE + 340#64) + 4#64 = CODE_BASE + 344#64 by decide] using hst)
              rw [hcw7] at hcw8
              obtain ⟨w9, hw9, hpw9, hcw9, hmw9, hcow9, hrw9⟩ := mk_step_reg (by
                have hf : w8.code w8.pc = some (encode (.ADDI .x29 .x15 0#12)) := by
                  rw [hcw8, hpw8]; exact fetch_map 86 (.ADDI .x29 .x15 0#12) rfl (by decide)
                have hst := step_ADDI w8 .x29 .x15 0#12 hf
                rw [hpw8, add_zero_imm] at hst; simpa [show (CODE_BASE + 344#64) + 4#64 = CODE_BASE + 348#64 by decide] using hst) (by decide)
              rw [hcw8] at hcw9; rw [hmw8] at hmw9; rw [hcow8] at hcow9
              refine ⟨2, w9, by rw [stepN_cons 1 w7 w8 hw8, stepN_cons 0 w8 w9 hw9]; rfl,
                hpw9, hcw9, hmw9,
                by rw [hrw9 .x29]; simp [hrw8, hrw7, hrw6, hrw5, hrw4, hrw3, hrw2, hrw1, hx15, hjeq],
                fun r hr => by rw [hrw9 r, hrw8 r]; simp [hr],
                by rw [hcow9]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega⟩
            · have hneT : (w7.getReg .x28 != w7.getReg .x7) = true := by
                rw [hx28_7, hx7_7]; simp only [bne_iff_ne]
                intro heq; apply hjeq
                have hn := congrArg BitVec.toNat heq
                rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hn
                exact hn
              obtain ⟨w8, hw8, hpw8, hcw8, hmw8, hcow8, hrw8⟩ := mk_step_pc (by
                have hf : w7.code w7.pc = some (encode (.BNE .x28 .x7 8#13)) := by
                  rw [hcw7, hpw7]; exact fetch_map 85 (.BNE .x28 .x7 8#13) rfl (by decide)
                have hst := step_BNE w7 .x28 .x7 8#13 hf rfl (fun _ => by rw [hpw7]; decide)
                rw [hneT, hpw7] at hst
                simpa [show (CODE_BASE + 340#64) + BitVec.signExtend 64 8#13 = CODE_BASE + 348#64 by decide] using hst)
              rw [hcw7] at hcw8
              refine ⟨1, w8, by rw [stepN_cons 0 w7 w8 hw8]; rfl, hpw8, hcw8, hmw8,
                by rw [hrw8 .x29, hrw7 .x29]; simp [hjeq],
                fun r _ => hrw8 r, by rw [hcow8]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega⟩
          obtain ⟨stJ, sJ, hsJ, hpJ, hcJ, hmJ, hx29J, hrJ, hcoJ⟩ := hjoin87
          -- Inst 87..90: ADD x12 x31 x30; SD x29 0(x12); ADDI x28 x28 1; BLTU x28 x11 -48
          obtain ⟨v1, hv1, hpv1, hcv1, hmv1, hcov1, hrv1⟩ := mk_step_reg (by
            have hf : sJ.code sJ.pc = some (encode (.ADD .x12 .x31 .x30)) := by
              rw [hcJ, hpJ]; exact fetch_map 87 (.ADD .x12 .x31 .x30) rfl (by decide)
            have hst := step_ADD sJ .x12 .x31 .x30 hf
            rw [hpJ, hrJ .x31 (by decide), hrJ .x30 (by decide), hrw7 .x31, hrw7 .x30,
                hrw6 .x31, hrw6 .x30, hrw5 .x31, hrw5 .x30, hrw4 .x31, hrw4 .x30,
                hrw3 .x31, hrw3 .x30, hrw2 .x31, hrw2 .x30, hrw1 .x31, hrw1 .x30] at hst
            simp only [reduceCtorEq, ↓reduceIte, hx31, addr_add_ofNat OUT_BASE (16 + 8 * ks.length) (8 * j) (by omega)] at hst
            simpa [show (CODE_BASE + 348#64) + 4#64 = CODE_BASE + 352#64 by decide] using hst) (by decide)
          rw [hcJ] at hcv1
          obtain ⟨v2, hv2, hpv2, hcv2, hmv2, hcov2, hrv2⟩ := mk_step_mem (by
            have hf : v1.code v1.pc = some (encode (.SD .x12 .x29 0#12)) := by
              rw [hcv1, hpv1]; exact fetch_map 88 (.SD .x12 .x29 0#12) rfl (by decide)
            have had : v1.getReg .x12 + BitVec.signExtend 64 0#12 = OUT_BASE + BitVec.ofNat 64 (16 + 8 * ks.length + 8 * j) := by
              rw [hrv1 .x12]; simp only [↓reduceIte, add_zero_imm]
            have hv : isValidAlignedAddr (v1.getReg .x12 + BitVec.signExtend 64 0#12) 8 = true := by
              rw [had]; exact outBase_valid_dword (16 + 8 * ks.length + 8 * j) (by omega) (by omega)
            have hst := step_SD v1 .x12 .x29 0#12 hf hv
            rw [hpv1, had] at hst; simpa [show (CODE_BASE + 352#64) + 4#64 = CODE_BASE + 356#64 by decide] using hst)
          rw [hcv1] at hcv2; rw [hcov1] at hcov2
          have hmemV2K : ∀ i (hi : i < ks.length), readDword v2.mem (IN_BASE + BitVec.ofNat 64 (8 * i)) = ks[i]'hi := by
            intro i hi; rw [hmv2, readDword_inBase_after_write_outBase _ i (16 + 8 * ks.length + 8 * j) _ (by omega) (by omega), hmv1, hmJ, hmw7]; exact hmem5K i hi
          have hmemV2V : ∀ i (hi : i < ks.length), readDword v2.mem (IN_BASE + BitVec.ofNat 64 (8 * (ks.length + i))) = vs[i]'(by omega) := by
            intro i hi; rw [hmv2, readDword_inBase_after_write_outBase _ (ks.length + i) (16 + 8 * ks.length + 8 * j) _ (by omega) (by omega), hmv1, hmJ, hmw7]; exact hmem5V i hi
          have hmemV2OutPres : ∀ off : Nat, off < 0xB000 → off % 8 = 0 →
              off ≠ 16 + 8 * j → off ≠ 16 + 8 * ks.length + 8 * j →
              readDword v2.mem (OUT_BASE + BitVec.ofNat 64 off) = readDword s.mem (OUT_BASE + BitVec.ofNat 64 off) := by
            intro off hoff ha hne1 hne2
            rw [hmv2, readDword_outBase_after_write_outBase_ne _ off (16 + 8 * ks.length + 8 * j) _ hoff (by omega) ha (by omega) hne2,
                hmv1, hmJ, hmw7, hmw5, readDword_outBase_after_write_outBase_ne _ off (16 + 8 * j) _ hoff (by omega) ha (by omega) hne1,
                hmw4]
          have hmemV2OutK : readDword v2.mem (OUT_BASE + BitVec.ofNat 64 (16 + 8 * j)) = ks[j]'hjLt := by
            have hx29_4 : w4.getReg .x29 = ks[j]'hjLt := by simp [hrw4, hrw3]
            rw [hmv2, readDword_outBase_after_write_outBase_ne _ (16 + 8 * j) (16 + 8 * ks.length + 8 * j) _
                  (by omega) (by omega) (by omega) (by omega) (by omega),
                hmv1, hmJ, hmw7, hmw5, readDword_writeDword_same, hx29_4]
          have hmemV2OutV : readDword v2.mem (OUT_BASE + BitVec.ofNat 64 (16 + 8 * ks.length + 8 * j)) =
              if j = pos then valW else vs[j]'(by omega) := by
            rw [hmv2, readDword_writeDword_same, hrv1 .x29]; simp [hx29J]
          obtain ⟨v3, hv3, hpv3, hcv3, hmv3, hcov3, hrv3⟩ := mk_step_reg (by
            have hf : v2.code v2.pc = some (encode (.ADDI .x28 .x28 1#12)) := by
              rw [hcv2, hpv2]; exact fetch_map 89 (.ADDI .x28 .x28 1#12) rfl (by decide)
            have hx28_2 : v2.getReg .x28 = BitVec.ofNat 64 j := by
              rw [hrv2 .x28, hrv1 .x28]; simp only [reduceCtorEq, ↓reduceIte, hrJ .x28 (by decide)]
              simp [hrw7, hrw6, hrw5, hrw4, hrw3, hrw2, hrw1, hx28]
            have hst := step_ADDI v2 .x28 .x28 1#12 hf
            rw [hpv2, hx28_2, ofNat_add_1_map j (by omega)] at hst
            simpa [show (CODE_BASE + 356#64) + 4#64 = CODE_BASE + 360#64 by decide] using hst) (by decide)
          rw [hcv2] at hcv3; rw [hcov2] at hcov3
          have hregV3 : ∀ r, r ≠ .x12 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → v3.getReg r = s.getReg r := by
            intro r a b c d
            rw [hrv3 r, hrv2 r, hrv1 r]; simp only [a, b, ↓reduceIte]
            rw [hrJ r c, hrw7 r, hrw6 r, hrw5 r, hrw4 r, hrw3 r, hrw2 r, hrw1 r]; simp [a, c, d]
          have hult90 : BitVec.ult (v3.getReg .x28) (v3.getReg .x11) = decide (j + 1 < ks.length) := by
            rw [hrv3 .x28, hregV3 .x11 (by decide) (by decide) (by decide) (by decide), hx11]
            simp only [↓reduceIte]; exact ult_ofNat (j + 1) ks.length (by omega) (by omega)
          cases rem' with
          | zero =>
            have hEnd : ¬ (j + 1 < ks.length) := by omega
            obtain ⟨v4, hv4, hpv4, hcv4, hmv4, hcov4, hrv4⟩ := mk_step_pc (by
              have hf : v3.code v3.pc = some (encode (.BLTU .x28 .x11 (BitVec.ofNat 13 (8192 - 48)))) := by
                rw [hcv3, hpv3]; exact fetch_map 90 (.BLTU .x28 .x11 (BitVec.ofNat 13 (8192 - 48))) rfl (by decide)
              have hst := step_BLTU v3 .x28 .x11 (BitVec.ofNat 13 (8192 - 48)) hf rfl (fun _ => by rw [hpv3]; decide)
              rw [hult90, hpv3] at hst; simp [hEnd] at hst
              simpa [show (CODE_BASE + 360#64) + 4#64 = CODE_BASE + 364#64 by decide] using hst)
            rw [hcv3] at hcv4; rw [hcov3] at hcov4
            refine ⟨7 + stJ + 4, v4,
              stepN_trans (stepN_trans hst7 hsJ) (by rw [stepN_cons 3 sJ v1 hv1, stepN_cons 2 v1 v2 hv2, stepN_cons 1 v2 v3 hv3, stepN_cons 0 v3 v4 hv4]; rfl),
              hpv4, hcv4,
              by rw [hrv4 .x1, hregV3 .x1 (by decide) (by decide) (by decide) (by decide)]; exact hx1,
              by rw [hrv4 .x11, hregV3 .x11 (by decide) (by decide) (by decide) (by decide)]; exact hx11, ?_, ?_, ?_, ?_⟩
            · rw [hcov4]
              have h1 := hcoJ.1; have h2 := hcoJ.2.1; have h3 := hcoJ.2.2.1; have h4 := hcoJ.2.2.2
              rw [hcow7] at h1 h2 h3 h4
              refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at h1 h2 h3 h4 ⊢ <;> omega
            · intro off hoff ha hdisj
              rw [hmv4, hmv3]
              have hd := hdisj j (Nat.le_refl _) (by omega)
              exact hmemV2OutPres off hoff ha hd.1 hd.2
            · intro i hi; have hij : i = j := by omega
              subst hij; rw [hmv4, hmv3]; exact hmemV2OutK
            · intro i hi; have hij : i = j := by omega
              subst hij; rw [hmv4, hmv3]; exact hmemV2OutV
          | succ rem'' =>
            have hCont : j + 1 < ks.length := by omega
            obtain ⟨v4, hv4, hpv4, hcv4, hmv4, hcov4, hrv4⟩ := mk_step_pc (by
              have hf : v3.code v3.pc = some (encode (.BLTU .x28 .x11 (BitVec.ofNat 13 (8192 - 48)))) := by
                rw [hcv3, hpv3]; exact fetch_map 90 (.BLTU .x28 .x11 (BitVec.ofNat 13 (8192 - 48))) rfl (by decide)
              have hst := step_BLTU v3 .x28 .x11 (BitVec.ofNat 13 (8192 - 48)) hf rfl (fun _ => by rw [hpv3]; decide)
              rw [hult90, hpv3] at hst; simp [hCont] at hst
              simpa [show (CODE_BASE + 360#64) + BitVec.signExtend 64 (BitVec.ofNat 13 (8192 - 48)) = CODE_BASE + 312#64 by decide] using hst)
            rw [hcv3] at hcv4; rw [hcov3] at hcov4
            obtain ⟨stR, sR, hsR, hpR, hcR, hx1R, hx11R, hcoR, hFrameR, hOutKR, hOutVR⟩ :=
              ih v4 (j + 1) (by omega) (by omega) hcv4 hpv4
                (by rw [hrv4 .x1, hregV3 .x1 (by decide) (by decide) (by decide) (by decide)]; exact hx1)
                (by rw [hrv4 .x6, hregV3 .x6 (by decide) (by decide) (by decide) (by decide)]; exact hx6)
                (by rw [hrv4 .x7, hregV3 .x7 (by decide) (by decide) (by decide) (by decide)]; exact hx7)
                (by rw [hrv4 .x9, hregV3 .x9 (by decide) (by decide) (by decide) (by decide)]; exact hx9)
                (by rw [hrv4 .x10, hregV3 .x10 (by decide) (by decide) (by decide) (by decide)]; exact hx10)
                (by rw [hrv4 .x11, hregV3 .x11 (by decide) (by decide) (by decide) (by decide)]; exact hx11)
                (by rw [hrv4 .x15, hregV3 .x15 (by decide) (by decide) (by decide) (by decide)]; exact hx15)
                (by rw [hrv4 .x28, hrv3 .x28]; rfl)
                (by rw [hrv4 .x31, hregV3 .x31 (by decide) (by decide) (by decide) (by decide)]; exact hx31)
                (by intro i hi; rw [hmv4, hmv3]; exact hmemV2K i hi)
                (by intro i hi; rw [hmv4, hmv3]; exact hmemV2V i hi)
            refine ⟨7 + stJ + 4 + stR, sR,
              stepN_trans (stepN_trans (stepN_trans hst7 hsJ) (by rw [stepN_cons 3 sJ v1 hv1, stepN_cons 2 v1 v2 hv2, stepN_cons 1 v2 v3 hv3, stepN_cons 0 v3 v4 hv4]; rfl)) hsR,
              hpR, hcR, hx1R, hx11R, ?_, ?_, ?_, ?_⟩
            · have h1 := hcoR.1; have h2 := hcoR.2.1; have h3 := hcoR.2.2.1; have h4 := hcoR.2.2.2
              rw [hcov4] at h1 h2 h3 h4
              have h5 := hcoJ.1; have h6 := hcoJ.2.1; have h7 := hcoJ.2.2.1; have h8 := hcoJ.2.2.2
              rw [hcow7] at h5 h6 h7 h8
              refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at h1 h2 h3 h4 h5 h6 h7 h8 ⊢ <;> omega
            · intro off hoff ha hdisj
              rw [hFrameR off hoff ha (fun i hge hlt => hdisj i (by omega) hlt), hmv4, hmv3]
              have hd := hdisj j (Nat.le_refl _) (by omega)
              exact hmemV2OutPres off hoff ha hd.1 hd.2
            · intro i hi
              by_cases hij : i = j
              · subst hij
                rw [hFrameR (16 + 8 * i) (by omega) (by omega) (fun i' hge hlt => by constructor <;> omega), hmv4, hmv3]
                exact hmemV2OutK
              · exact hOutKR i ⟨by omega, hi.2⟩
            · intro i hi
              by_cases hij : i = j
              · subst hij
                rw [hFrameR (16 + 8 * ks.length + 8 * i) (by omega) (by omega) (fun i' hge hlt => by constructor <;> omega), hmv4, hmv3]
                exact hmemV2OutV
              · exact hOutVR i ⟨by omega, hi.2⟩
      obtain ⟨stO, sO, hsO, hpO, hcO, hx1O, hx11O, hcoO, hFrameO, hOutKO, hOutVO⟩ :=
        howLoop ks.length u6 0 (by omega) (by omega) hcu6 hpu6
          (by simp [hru6, hru5, hru4, hru3, hru2, hru1, hx1F])
          (by simp [hru6, hru5, hru4, hru3, hru2, hru1, hx6F])
          (by simp [hru6, hru5, hru4, hru3, hru2, hru1, hx7F])
          (by simp [hru6, hru5, hru4])
          (by simp [hru6, hru5, hru4, hru3, hru2, hru1, hx10F])
          (by simp [hru6, hru5, hru4, hru3, hru2, hru1, hx11F])
          (by simp [hru6, hru5, hru4, hru3, hru2, hru1, hx15F])
          (by rw [hru6 .x28]; rfl)
          (by simp [hru6, hru5]) hmemU6K hmemU6V
      -- Epilogue idx 91..93: ADDI x10 x11 0; ADDI x11 x0 0; ret
      obtain ⟨e1, he1, hpe1, hce1, hme1, hcoe1, hre1⟩ := mk_step_reg (by
        have hf : sO.code sO.pc = some (encode (.ADDI .x10 .x11 0#12)) := by
          rw [hcO, hpO]; exact fetch_map 91 (.ADDI .x10 .x11 0#12) rfl (by decide)
        have hst := step_ADDI sO .x10 .x11 0#12 hf
        rw [hpO, hx11O, add_zero_imm] at hst
        simpa [show (CODE_BASE + 364#64) + 4#64 = CODE_BASE + 368#64 by decide] using hst) (by decide)
      rw [hcO] at hce1
      obtain ⟨e2, he2, hpe2, hce2, hme2, hcoe2, hre2⟩ := mk_step_reg (by
        have hf : e1.code e1.pc = some (encode (.ADDI .x11 .x0 0#12)) := by
          rw [hce1, hpe1]; exact fetch_map 92 (.ADDI .x11 .x0 0#12) rfl (by decide)
        have hst := step_ADDI e1 .x11 .x0 0#12 hf
        rw [hpe1] at hst
        simpa [show (CODE_BASE + 368#64) + 4#64 = CODE_BASE + 372#64 by decide,
               show e1.getReg .x0 + BitVec.signExtend 64 0#12 = 0#64 by simp] using hst) (by decide)
      rw [hce1] at hce2; rw [hcoe1] at hcoe2
      obtain ⟨e3, he3, hpe3, _, hme3, hcoe3, hre3⟩ := mk_step_ret (by
        have hf : e2.code e2.pc = some (encode (.JALR .x0 .x1 0#12)) := by
          rw [hce2, hpe2]; exact fetch_map 93 (.JALR .x0 .x1 0#12) rfl (by decide)
        have hx1_2 : e2.getReg .x1 = HALT_ADDR := by simp [hre2, hre1, hx1O]
        have hst := step_JALR e2 .x0 .x1 0#12 hf (by rw [hx1_2]; decide)
        rw [hx1_2] at hst
        simpa [show (HALT_ADDR + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64 = HALT_ADDR by decide] using hst)
      rw [hcoe2] at hcoe3
      have hx10E : e3.getReg .x10 = BitVec.ofNat 64 ks.length := by rw [hre3, hre2]; simp [hre1]
      have hx11E : e3.getReg .x11 = 0#64 := by rw [hre3, hre2]; rfl
      have hmemE : e3.mem = sO.mem := by rw [hme3, hme2, hme1]
      have hmemE0 : readDword e3.mem OUT_BASE = 0#64 := by
        rw [hmemE]
        have hf0 := hFrameO 0 (by decide) (by decide) (fun i _ _ => by constructor <;> omega)
        simp only [BitVec.add_zero] at hf0; rw [hf0]; exact hmemU6Out0
      have hmemE8 : readDword e3.mem (OUT_BASE + 8#64) = BitVec.ofNat 64 ks.length := by
        rw [hmemE]
        have hf8 := hFrameO 8 (by decide) (by decide) (fun i _ _ => by constructor <;> omega)
        rw [hf8]; exact hmemU6Out8
      have hlu : m.lookup keyW = some (vs[pos]'(by omega)) :=
        (map256_lookup_some_iff_idx m keyW (vs[pos]'(by omega))).mpr ⟨pos, hposLt, hHit, rfl⟩
      obtain ⟨m', hins, hsz', hself'⟩ := m.insert_overwrite_at_cap keyW (vs[pos]'(by omega)) valW hlu
      have hksSz : ks.length = m'.size := by rw [hsz']; simp [ks, BoundedMap.keys, BoundedMap.size]
      have hkv := map256_overwrite_kv m m' keyW valW pos hposLt hHit hins
      refine ⟨(4 + stF) + 6 + stO + 3, e3,
        stepN_trans (stepN_trans (stepN_trans hproF (by rw [stepN_cons 5 sF u1 hu1, stepN_cons 4 u1 u2 hu2, stepN_cons 3 u2 u3 hu3, stepN_cons 2 u3 u4 hu4, stepN_cons 1 u4 u5 hu5, stepN_cons 0 u5 u6 hu6]; rfl)) hsO)
          (by rw [stepN_cons 2 sO e1 he1, stepN_cons 1 e1 e2 he2, stepN_cons 0 e2 e3 he3]; rfl),
        hpe3,
        ⟨fun h0 => absurd h0 hop0,
         fun _ => ⟨fun m'' hm'' => by
                     rw [hins] at hm''; cases hm''
                     refine ⟨hx11E, by rw [← hksSz]; exact hx10E, hmemE0, by rw [← hksSz]; exact hmemE8, ?_, hself', fun k' hne => m.insert_lookup_other hins hne⟩
                     intro j hj
                     have hjK : j < ks.length := by
                       have : m'.keys.length = m'.size := by simp [BoundedMap.keys, BoundedMap.size]
                       omega
                     obtain ⟨hkj, hvj⟩ := hkv j hj
                     constructor
                     · rw [outBase_16_add_8mul j (by omega), hmemE, hOutKO j ⟨Nat.zero_le _, hjK⟩, hkj]
                     · rw [outBase_16_add_8mul (m'.size + j) (by omega), show 16 + 8 * (m'.size + j) = 16 + 8 * ks.length + 8 * j by omega,
                           hmemE, hOutVO j ⟨Nat.zero_le _, hjK⟩, hvj],
                   fun hfull => by rw [hins] at hfull; cases hfull⟩⟩⟩
  · -- NOT FOUND (idx 11: BNE x13, x0, +24 -> insert_fresh idx 17)
    by_cases hop0 : opW = 0#64
    · -- Lookup MISS -> reject (idx 11 -> 12..16)
      have hne11 : (sF.getReg .x13 != sF.getReg .x0) = false := by rw [hx13F, hop0]; rfl
      obtain ⟨u1, hu1, hpu1, hcu1, _, hcou1, hru1⟩ := mk_step_pc (by
        have hf : sF.code sF.pc = some (encode (.BNE .x13 .x0 24#13)) := by
          rw [hcF, hpF]; exact fetch_map 11 (.BNE .x13 .x0 24#13) rfl (by decide)
        have hst := step_BNE sF .x13 .x0 24#13 hf rfl (fun _ => by rw [hpF]; decide)
        rw [hne11, hpF] at hst; simpa [show (CODE_BASE + 44#64) + 4#64 = CODE_BASE + 48#64 by decide] using hst)
      rw [hcF] at hcu1
      obtain ⟨u2, hu2, hpu2, hcu2, _, hcou2, hru2⟩ := mk_step_reg (by
        have hf : u1.code u1.pc = some (encode (.ADDI .x10 .x0 0#12)) := by
          rw [hcu1, hpu1]; exact fetch_map 12 (.ADDI .x10 .x0 0#12) rfl (by decide)
        have hst := step_ADDI u1 .x10 .x0 0#12 hf
        rw [hpu1] at hst; simpa [show (CODE_BASE + 48#64) + 4#64 = CODE_BASE + 52#64 by decide, show u1.getReg .x0 + BitVec.signExtend 64 0#12 = 0#64 by simp] using hst) (by decide)
      rw [hcu1] at hcu2; rw [hcou1] at hcou2
      obtain ⟨u3, hu3, hpu3, hcu3, _, hcou3, hru3⟩ := mk_step_reg (by
        have hf : u2.code u2.pc = some (encode (.ADDI .x11 .x0 1#12)) := by
          rw [hcu2, hpu2]; exact fetch_map 13 (.ADDI .x11 .x0 1#12) rfl (by decide)
        have hst := step_ADDI u2 .x11 .x0 1#12 hf
        rw [hpu2] at hst; simpa [show (CODE_BASE + 52#64) + 4#64 = CODE_BASE + 56#64 by decide, show u2.getReg .x0 + BitVec.signExtend 64 1#12 = 1#64 by simp] using hst) (by decide)
      rw [hcu2] at hcu3; rw [hcou2] at hcou3
      obtain ⟨u4, hu4, hpu4, hcu4, hmu4, hcou4, hru4⟩ := mk_step_mem (by
        have hf : u3.code u3.pc = some (encode (.SD .x16 .x11 0#12)) := by
          rw [hcu3, hpu3]; exact fetch_map 14 (.SD .x16 .x11 0#12) rfl (by decide)
        have hx16_3 : u3.getReg .x16 = OUT_BASE := by simp [hru3, hru2, hru1, hx16F]
        have hx11_3 : u3.getReg .x11 = 1#64 := by rw [hru3]; rfl
        have hv : isValidAlignedAddr (u3.getReg .x16 + BitVec.signExtend 64 0#12) 8 = true := by
          rw [hx16_3, add_zero_imm]; exact outBase_valid_dword 0 (by decide) (by decide)
        have hst := step_SD u3 .x16 .x11 0#12 hf hv
        rw [hpu3, hx16_3, hx11_3, add_zero_imm] at hst; simpa [show (CODE_BASE + 56#64) + 4#64 = CODE_BASE + 60#64 by decide] using hst)
      rw [hcu3] at hcu4; rw [hcou3] at hcou4
      obtain ⟨u5, hu5, hpu5, hcu5, hmu5, hcou5, hru5⟩ := mk_step_mem (by
        have hf : u4.code u4.pc = some (encode (.SD .x16 .x10 8#12)) := by
          rw [hcu4, hpu4]; exact fetch_map 15 (.SD .x16 .x10 8#12) rfl (by decide)
        have hx16_4 : u4.getReg .x16 = OUT_BASE := by simp [hru4, hru3, hru2, hru1, hx16F]
        have hx10_4 : u4.getReg .x10 = 0#64 := by simp [hru4, hru3, hru2]
        have hv : isValidAlignedAddr (u4.getReg .x16 + BitVec.signExtend 64 8#12) 8 = true := by
          rw [hx16_4]; exact outBase_valid_dword 8 (by decide) (by decide)
        have hst := step_SD u4 .x16 .x10 8#12 hf hv
        rw [hpu4, hx16_4, hx10_4] at hst; simpa [show (CODE_BASE + 60#64) + 4#64 = CODE_BASE + 64#64 by decide] using hst)
      rw [hcu4] at hcu5; rw [hcou4] at hcou5
      obtain ⟨u6, hu6, hpu6, _, hmu6, hcou6, hru6⟩ := mk_step_ret (by
        have hf : u5.code u5.pc = some (encode (.JALR .x0 .x1 0#12)) := by
          rw [hcu5, hpu5]; exact fetch_map 16 (.JALR .x0 .x1 0#12) rfl (by decide)
        have hx1_5 : u5.getReg .x1 = HALT_ADDR := by simp [hru5, hru4, hru3, hru2, hru1, hx1F]
        have hst := step_JALR u5 .x0 .x1 0#12 hf (by rw [hx1_5]; decide)
        rw [hx1_5] at hst
        simpa [show (HALT_ADDR + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64 = HALT_ADDR by decide] using hst)
      rw [hcou5] at hcou6
      have hx10U : u6.getReg .x10 = 0#64 := by simp [hru6, hru5, hru4, hru3, hru2]
      have hx11U : u6.getReg .x11 = 1#64 := by simp [hru6, hru5, hru4, hru3]
      have hmem0U : readDword u6.mem OUT_BASE = 1#64 := by
        rw [hmu6, hmu5]
        have h0 := readDword_outBase_after_write_outBase_ne u4.mem 0 8 0#64 (by decide) (by decide) (by decide) (by decide) (by decide)
        simp only [BitVec.add_zero] at h0
        rw [h0, hmu4, readDword_writeDword_same]
      have hmem8U : readDword u6.mem (OUT_BASE + 8#64) = 0#64 := by
        rw [hmu6, hmu5, readDword_writeDword_same]
      subst hop0
      have hlu : m.lookup keyW = none := (map256_lookup_none_iff_not_mem m keyW).mpr hNoMem
      refine ⟨(4 + stF) + 6, u6,
        stepN_trans hproF (by rw [stepN_cons 5 sF u1 hu1, stepN_cons 4 u1 u2 hu2, stepN_cons 3 u2 u3 hu3, stepN_cons 2 u3 u4 hu4, stepN_cons 1 u4 u5 hu5, stepN_cons 0 u5 u6 hu6]; rfl),
        hpu6,
        ⟨fun _ => ⟨fun v hv => (by rw [hlu] at hv; cases hv),
                   fun _ => ⟨hx11U, hx10U, hmem0U, hmem8U⟩⟩,
         fun hne => absurd rfl hne⟩⟩
    · -- INSERT FRESH (opW != 0, idx 11 -> 17)
      have hne11 : (sF.getReg .x13 != sF.getReg .x0) = true := by rw [hx13F]; simp [hop0]
      have hopNe0 : opW.toNat ≠ 0 := fun h => hop0 (BitVec.eq_of_toNat_eq h)
      obtain ⟨u1, hu1, hpu1, hcu1, hmu1, hcou1, hru1⟩ := mk_step_pc (by
        have hf : sF.code sF.pc = some (encode (.BNE .x13 .x0 24#13)) := by
          rw [hcF, hpF]; exact fetch_map 11 (.BNE .x13 .x0 24#13) rfl (by decide)
        have hst := step_BNE sF .x13 .x0 24#13 hf rfl (fun _ => by rw [hpF]; decide)
        rw [hne11, hpF] at hst
        simpa [show (CODE_BASE + 44#64) + BitVec.signExtend 64 24#13 = CODE_BASE + 68#64 by decide] using hst)
      rw [hcF] at hcu1
      obtain ⟨u2, hu2, hpu2, hcu2, hmu2, hcou2, hru2⟩ := mk_step_reg (by
        have hf : u1.code u1.pc = some (encode (.ADDI .x30 .x0 256#12)) := by
          rw [hcu1, hpu1]; exact fetch_map 17 (.ADDI .x30 .x0 256#12) rfl (by decide)
        have hst := step_ADDI u1 .x30 .x0 256#12 hf
        rw [hpu1] at hst
        simpa [show (CODE_BASE + 68#64) + 4#64 = CODE_BASE + 72#64 by decide,
               show u1.getReg .x0 + BitVec.signExtend 64 256#12 = 256#64 by simp] using hst) (by decide)
      rw [hcu1] at hcu2; rw [hmu1] at hmu2; rw [hcou1] at hcou2
      have hult18 : BitVec.ult (u2.getReg .x11) (u2.getReg .x30) = decide (ks.length < 256) := by
        rw [hru2 .x11, hru2 .x30]; simp only [reduceCtorEq, ↓reduceIte, hru1, hx11F]
        exact ult_ofNat ks.length 256 (by omega) (by decide)
      by_cases hFull : ks.length = 256
      · -- FULL CAPACITY REJECT AT 257 (idx 18 -> 59..63)
        have hnl : ¬ (ks.length < 256) := by omega
        obtain ⟨u3, hu3, hpu3, hcu3, _, hcou3, hru3⟩ := mk_step_pc (by
          have hf : u2.code u2.pc = some (encode (.BGEU .x11 .x30 164#13)) := by
            rw [hcu2, hpu2]; exact fetch_map 18 (.BGEU .x11 .x30 164#13) rfl (by decide)
          have hst := step_BGEU u2 .x11 .x30 164#13 hf rfl (fun _ => by rw [hpu2]; decide)
          rw [hult18, hpu2] at hst; simp [hnl] at hst
          simpa [show (CODE_BASE + 72#64) + BitVec.signExtend 64 164#13 = CODE_BASE + 236#64 by decide] using hst)
        rw [hcu2] at hcu3; rw [hcou2] at hcou3
        obtain ⟨u4, hu4, hpu4, hcu4, _, hcou4, hru4⟩ := mk_step_reg (by
          have hf : u3.code u3.pc = some (encode (.ADDI .x10 .x0 256#12)) := by
            rw [hcu3, hpu3]; exact fetch_map 59 (.ADDI .x10 .x0 256#12) rfl (by decide)
          have hst := step_ADDI u3 .x10 .x0 256#12 hf
          rw [hpu3] at hst; simpa [show (CODE_BASE + 236#64) + 4#64 = CODE_BASE + 240#64 by decide, show u3.getReg .x0 + BitVec.signExtend 64 256#12 = 256#64 by simp] using hst) (by decide)
        rw [hcu3] at hcu4; rw [hcou3] at hcou4
        obtain ⟨u5, hu5, hpu5, hcu5, _, hcou5, hru5⟩ := mk_step_reg (by
          have hf : u4.code u4.pc = some (encode (.ADDI .x11 .x0 1#12)) := by
            rw [hcu4, hpu4]; exact fetch_map 60 (.ADDI .x11 .x0 1#12) rfl (by decide)
          have hst := step_ADDI u4 .x11 .x0 1#12 hf
          rw [hpu4] at hst; simpa [show (CODE_BASE + 240#64) + 4#64 = CODE_BASE + 244#64 by decide, show u4.getReg .x0 + BitVec.signExtend 64 1#12 = 1#64 by simp] using hst) (by decide)
        rw [hcu4] at hcu5; rw [hcou4] at hcou5
        obtain ⟨u6, hu6, hpu6, hcu6, hmu6, hcou6, hru6⟩ := mk_step_mem (by
          have hf : u5.code u5.pc = some (encode (.SD .x16 .x11 0#12)) := by
            rw [hcu5, hpu5]; exact fetch_map 61 (.SD .x16 .x11 0#12) rfl (by decide)
          have hx16_5 : u5.getReg .x16 = OUT_BASE := by simp [hru5, hru4, hru3, hru2, hru1, hx16F]
          have hx11_5 : u5.getReg .x11 = 1#64 := by rw [hru5]; rfl
          have hv : isValidAlignedAddr (u5.getReg .x16 + BitVec.signExtend 64 0#12) 8 = true := by
            rw [hx16_5, add_zero_imm]; exact outBase_valid_dword 0 (by decide) (by decide)
          have hst := step_SD u5 .x16 .x11 0#12 hf hv
          rw [hpu5, hx16_5, hx11_5, add_zero_imm] at hst; simpa [show (CODE_BASE + 244#64) + 4#64 = CODE_BASE + 248#64 by decide] using hst)
        rw [hcu5] at hcu6; rw [hcou5] at hcou6
        obtain ⟨u7, hu7, hpu7, hcu7, hmu7, hcou7, hru7⟩ := mk_step_mem (by
          have hf : u6.code u6.pc = some (encode (.SD .x16 .x10 8#12)) := by
            rw [hcu6, hpu6]; exact fetch_map 62 (.SD .x16 .x10 8#12) rfl (by decide)
          have hx16_6 : u6.getReg .x16 = OUT_BASE := by simp [hru6, hru5, hru4, hru3, hru2, hru1, hx16F]
          have hx10_6 : u6.getReg .x10 = 256#64 := by simp [hru6, hru5, hru4]
          have hv : isValidAlignedAddr (u6.getReg .x16 + BitVec.signExtend 64 8#12) 8 = true := by
            rw [hx16_6]; exact outBase_valid_dword 8 (by decide) (by decide)
          have hst := step_SD u6 .x16 .x10 8#12 hf hv
          rw [hpu6, hx16_6, hx10_6] at hst; simpa [show (CODE_BASE + 248#64) + 4#64 = CODE_BASE + 252#64 by decide] using hst)
        rw [hcu6] at hcu7; rw [hcou6] at hcou7
        obtain ⟨u8, hu8, hpu8, _, hmu8, hcou8, hru8⟩ := mk_step_ret (by
          have hf : u7.code u7.pc = some (encode (.JALR .x0 .x1 0#12)) := by
            rw [hcu7, hpu7]; exact fetch_map 63 (.JALR .x0 .x1 0#12) rfl (by decide)
          have hx1_7 : u7.getReg .x1 = HALT_ADDR := by simp [hru7, hru6, hru5, hru4, hru3, hru2, hru1, hx1F]
          have hst := step_JALR u7 .x0 .x1 0#12 hf (by rw [hx1_7]; decide)
          rw [hx1_7] at hst
          simpa [show (HALT_ADDR + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64 = HALT_ADDR by decide] using hst)
        rw [hcou7] at hcou8
        have hx10U : u8.getReg .x10 = 256#64 := by simp [hru8, hru7, hru6, hru5, hru4]
        have hx11U : u8.getReg .x11 = 1#64 := by simp [hru8, hru7, hru6, hru5]
        have hmem0U : readDword u8.mem OUT_BASE = 1#64 := by
          rw [hmu8, hmu7]
          have h0 := readDword_outBase_after_write_outBase_ne u6.mem 0 8 256#64 (by decide) (by decide) (by decide) (by decide) (by decide)
          simp only [BitVec.add_zero] at h0
          rw [h0, hmu6, readDword_writeDword_same]
        have hmem8U : readDword u8.mem (OUT_BASE + 8#64) = 256#64 := by
          rw [hmu8, hmu7, readDword_writeDword_same]
        have hlu : m.lookup keyW = none := (map256_lookup_none_iff_not_mem m keyW).mpr hNoMem
        have hmsz : m.size = 256 := by simpa [ks, BoundedMap.keys, BoundedMap.size] using hFull
        have herr : m.insert keyW valW = .error .full := m.insert_full_rejects keyW valW hmsz hlu
        refine ⟨(4 + stF) + 8, u8,
          stepN_trans hproF (by rw [stepN_cons 7 sF u1 hu1, stepN_cons 6 u1 u2 hu2, stepN_cons 5 u2 u3 hu3,
                                    stepN_cons 4 u3 u4 hu4, stepN_cons 3 u4 u5 hu5, stepN_cons 2 u5 u6 hu6,
                                    stepN_cons 1 u6 u7 hu7, stepN_cons 0 u7 u8 hu8]; rfl),
          hpu8,
          ⟨fun h0 => absurd h0 hop0,
           fun _ => ⟨fun m'' hm'' => (by rw [herr] at hm''; cases hm''),
                     fun _ => ⟨hx11U, hx10U, hmem0U, hmem8U⟩⟩⟩⟩
      · -- INSERT FRESH WITH SPACE (ks.length < 256, idx 18 -> 19..58)
        have hLt256 : ks.length < 256 := by omega
        obtain ⟨u3, hu3, hpu3, hcu3, hmu3, hcou3, hru3⟩ := mk_step_pc (by
          have hf : u2.code u2.pc = some (encode (.BGEU .x11 .x30 164#13)) := by
            rw [hcu2, hpu2]; exact fetch_map 18 (.BGEU .x11 .x30 164#13) rfl (by decide)
          have hst := step_BGEU u2 .x11 .x30 164#13 hf rfl (fun _ => by rw [hpu2]; decide)
          rw [hult18, hpu2] at hst; simp [hLt256] at hst
          simpa [show (CODE_BASE + 72#64) + 4#64 = CODE_BASE + 76#64 by decide] using hst)
        rw [hcu2] at hcu3; rw [hmu2] at hmu3; rw [hcou2] at hcou3
        -- Inst 19..25: setup new_n, out_keys, out_vals, j=0
        obtain ⟨u4, hu4, hpu4, hcu4, hmu4, hcou4, hru4⟩ := mk_step_reg (by
          have hf : u3.code u3.pc = some (encode (.ADDI .x8 .x11 1#12)) := by
            rw [hcu3, hpu3]; exact fetch_map 19 (.ADDI .x8 .x11 1#12) rfl (by decide)
          have hx11_3 : u3.getReg .x11 = BitVec.ofNat 64 ks.length := by simp [hru3, hru2, hru1, hx11F]
          have hst := step_ADDI u3 .x8 .x11 1#12 hf
          rw [hpu3, hx11_3, ofNat_add_1_map ks.length (by omega)] at hst
          simpa [show (CODE_BASE + 76#64) + 4#64 = CODE_BASE + 80#64 by decide] using hst) (by decide)
        rw [hcu3] at hcu4; rw [hmu3] at hmu4; rw [hcou3] at hcou4
        obtain ⟨u5, hu5, hpu5, hcu5, hmu5, hcou5, hru5⟩ := mk_step_mem (by
          have hf : u4.code u4.pc = some (encode (.SD .x16 .x0 0#12)) := by
            rw [hcu4, hpu4]; exact fetch_map 20 (.SD .x16 .x0 0#12) rfl (by decide)
          have hv : isValidAlignedAddr (u4.getReg .x16 + BitVec.signExtend 64 0#12) 8 = true := by
            simp [hru4, hru3, hru2, hru1, hx16F]; exact outBase_valid_dword 0 (by decide) (by decide)
          have hst := step_SD u4 .x16 .x0 0#12 hf hv
          rw [hpu4] at hst; simpa [show (CODE_BASE + 80#64) + 4#64 = CODE_BASE + 84#64 by decide] using hst)
        rw [hcu4] at hcu5; rw [hcou4] at hcou5
        obtain ⟨u6, hu6, hpu6, hcu6, hmu6, hcou6, hru6⟩ := mk_step_mem (by
          have hf : u5.code u5.pc = some (encode (.SD .x16 .x8 8#12)) := by
            rw [hcu5, hpu5]; exact fetch_map 21 (.SD .x16 .x8 8#12) rfl (by decide)
          have hv : isValidAlignedAddr (u5.getReg .x16 + BitVec.signExtend 64 8#12) 8 = true := by
            simp [hru5, hru4, hru3, hru2, hru1, hx16F]; exact outBase_valid_dword 8 (by decide) (by decide)
          have hst := step_SD u5 .x16 .x8 8#12 hf hv
          rw [hpu5] at hst; simpa [show (CODE_BASE + 84#64) + 4#64 = CODE_BASE + 88#64 by decide] using hst)
        rw [hcu5] at hcu6; rw [hcou5] at hcou6
        obtain ⟨u7, hu7, hpu7, hcu7, hmu7, hcou7, hru7⟩ := mk_step_reg (by
          have hf : u6.code u6.pc = some (encode (.ADDI .x9 .x16 16#12)) := by
            rw [hcu6, hpu6]; exact fetch_map 22 (.ADDI .x9 .x16 16#12) rfl (by decide)
          have hx16_6 : u6.getReg .x16 = OUT_BASE := by simp [hru6, hru5, hru4, hru3, hru2, hru1, hx16F]
          have hst := step_ADDI u6 .x9 .x16 16#12 hf
          rw [hpu6, hx16_6] at hst
          simpa [show (CODE_BASE + 88#64) + 4#64 = CODE_BASE + 92#64 by decide,
                 show OUT_BASE + BitVec.signExtend 64 16#12 = OUT_BASE + BitVec.ofNat 64 16 by decide] using hst) (by decide)
        rw [hcu6] at hcu7; rw [hcou6] at hcou7
        obtain ⟨u8, hu8, hpu8, hcu8, hmu8, hcou8, hru8⟩ := mk_step_reg (by
          have hf : u7.code u7.pc = some (encode (.SLLI .x30 .x8 3#6)) := by
            rw [hcu7, hpu7]; exact fetch_map 23 (.SLLI .x30 .x8 3#6) rfl (by decide)
          have hx8_7 : u7.getReg .x8 = BitVec.ofNat 64 (ks.length + 1) := by simp [hru7, hru6, hru5, hru4]
          have hst := step_SLLI u7 .x30 .x8 3#6 hf
          rw [hpu7, hx8_7, shl3_ofNat (ks.length + 1) (by omega)] at hst
          simpa [show (CODE_BASE + 92#64) + 4#64 = CODE_BASE + 96#64 by decide] using hst) (by decide)
        rw [hcu7] at hcu8; rw [hmu7] at hmu8; rw [hcou7] at hcou8
        obtain ⟨u9, hu9, hpu9, hcu9, hmu9, hcou9, hru9⟩ := mk_step_reg (by
          have hf : u8.code u8.pc = some (encode (.ADD .x31 .x9 .x30)) := by
            rw [hcu8, hpu8]; exact fetch_map 24 (.ADD .x31 .x9 .x30) rfl (by decide)
          have hst := step_ADD u8 .x31 .x9 .x30 hf
          rw [hpu8, hru8 .x9, hru8 .x30] at hst
          simp only [reduceCtorEq, ↓reduceIte, hru7, addr_add_ofNat OUT_BASE 16 (8 * (ks.length + 1)) (by omega)] at hst
          simpa [show (CODE_BASE + 96#64) + 4#64 = CODE_BASE + 100#64 by decide] using hst) (by decide)
        rw [hcu8] at hcu9; rw [hmu8] at hmu9; rw [hcou8] at hcou9
        obtain ⟨u10, hu10, hpu10, hcu10, hmu10, hcou10, hru10⟩ := mk_step_reg (by
          have hf : u9.code u9.pc = some (encode (.ADDI .x28 .x0 0#12)) := by
            rw [hcu9, hpu9]; exact fetch_map 25 (.ADDI .x28 .x0 0#12) rfl (by decide)
          have hst := step_ADDI u9 .x28 .x0 0#12 hf
          rw [hpu9] at hst
          simpa [show (CODE_BASE + 100#64) + 4#64 = CODE_BASE + 104#64 by decide,
                 show u9.getReg .x0 + BitVec.signExtend 64 0#12 = 0#64 by simp] using hst) (by decide)
        rw [hcu9] at hcu10; rw [hmu9] at hmu10; rw [hcou9] at hcou10
        have hstU10 : stepN 10 sF = some u10 := by
          rw [stepN_cons 9 sF u1 hu1, stepN_cons 8 u1 u2 hu2, stepN_cons 7 u2 u3 hu3, stepN_cons 6 u3 u4 hu4,
              stepN_cons 5 u4 u5 hu5, stepN_cons 4 u5 u6 hu6, stepN_cons 3 u6 u7 hu7, stepN_cons 2 u7 u8 hu8,
              stepN_cons 1 u8 u9 hu9, stepN_cons 0 u9 u10 hu10]; rfl
        have hmemU10Out0 : readDword u10.mem OUT_BASE = 0#64 := by
          rw [hmu10, hmu6, show u5.getReg .x16 + 8#64 = OUT_BASE + BitVec.ofNat 64 8 by simp [hru5, hru4, hru3, hru2, hru1, hx16F]]
          have h0 := readDword_outBase_after_write_outBase_ne u5.mem 0 8 (u5.getReg .x8) (by decide) (by decide) (by decide) (by decide) (by decide)
          simp only [BitVec.add_zero] at h0
          rw [h0, hmu5, show u4.getReg .x16 = OUT_BASE by simp [hru4, hru3, hru2, hru1, hx16F], readDword_writeDword_same]
        have hmemU10Out8 : readDword u10.mem (OUT_BASE + 8#64) = BitVec.ofNat 64 (ks.length + 1) := by
          rw [hmu10, hmu6, show u5.getReg .x16 + 8#64 = OUT_BASE + 8#64 by simp [hru5, hru4, hru3, hru2, hru1, hx16F],
              readDword_writeDword_same]; simp [hru5, hru4]
        have hmemU10K : ∀ i (hi : i < ks.length), readDword u10.mem (IN_BASE + BitVec.ofNat 64 (8 * i)) = ks[i]'hi := by
          intro i hi
          rw [hmu10, hmu6, show u5.getReg .x16 + 8#64 = OUT_BASE + BitVec.ofNat 64 8 by simp [hru5, hru4, hru3, hru2, hru1, hx16F],
              readDword_inBase_after_write_outBase _ i 8 _ (by omega) (by decide),
              hmu5, show u4.getReg .x16 = OUT_BASE + BitVec.ofNat 64 0 by simp [hru4, hru3, hru2, hru1, hx16F],
              readDword_inBase_after_write_outBase _ i 0 _ (by omega) (by decide), hmu4]
          exact hmemFK i hi
        have hmemU10V : ∀ i (hi : i < ks.length), readDword u10.mem (IN_BASE + BitVec.ofNat 64 (8 * (ks.length + i))) = vs[i]'(by omega) := by
          intro i hi
          rw [hmu10, hmu6, show u5.getReg .x16 + 8#64 = OUT_BASE + BitVec.ofNat 64 8 by simp [hru5, hru4, hru3, hru2, hru1, hx16F],
              readDword_inBase_after_write_outBase _ (ks.length + i) 8 _ (by omega) (by decide),
              hmu5, show u4.getReg .x16 = OUT_BASE + BitVec.ofNat 64 0 by simp [hru4, hru3, hru2, hru1, hx16F],
              readDword_inBase_after_write_outBase _ (ks.length + i) 0 _ (by omega) (by decide), hmu4]
          exact hmemFV i hi
        -- Prefix copy (idx 26..37) -> write_new (idx 38, PC+152)
        have hpref : ∃ stP sP, stepN stP u10 = some sP ∧ sP.pc = CODE_BASE + 152#64 ∧
            sP.code = loadWords CODE_BASE map256Words ∧
            sP.cost = u10.cost + { alu := 6 * pos, mem := 4 * pos, branch := pos + 1, mulDiv := 0 } ∧
            (∀ r, r ≠ .x12 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → sP.getReg r = u10.getReg r) ∧
            (∀ i (hi : i < ks.length), readDword sP.mem (IN_BASE + BitVec.ofNat 64 (8 * i)) = ks[i]'hi) ∧
            (∀ i (hi : i < ks.length), readDword sP.mem (IN_BASE + BitVec.ofNat 64 (8 * (ks.length + i))) = vs[i]'(by omega)) ∧
            readDword sP.mem OUT_BASE = 0#64 ∧
            readDword sP.mem (OUT_BASE + 8#64) = BitVec.ofNat 64 (ks.length + 1) ∧
            (∀ i (hi : i < pos), readDword sP.mem (OUT_BASE + BitVec.ofNat 64 (16 + 8 * i)) = ks[i]'(by omega)) ∧
            (∀ i (hi : i < pos), readDword sP.mem (OUT_BASE + BitVec.ofNat 64 (16 + 8 * (ks.length + 1) + 8 * i)) = vs[i]'(by omega)) := by
          have hult26 : BitVec.ult (u10.getReg .x28) (u10.getReg .x7) = decide (0 < pos) := by
            rw [hru10 .x28, hru10 .x7]; simp only [↓reduceIte, reduceCtorEq, hru9, hru8, hru7, hru6, hru5, hru4, hru3, hru2, hru1, hx7F]
            exact ult_ofNat 0 pos (by decide) (by omega)
          by_cases hpos0 : pos = 0
          · obtain ⟨p1, hp1s, hpp1, hcp1, hmp1, hcop1, hrp1⟩ := mk_step_pc (by
              have hf : u10.code u10.pc = some (encode (.BGEU .x28 .x7 48#13)) := by
                rw [hcu10, hpu10]; exact fetch_map 26 (.BGEU .x28 .x7 48#13) rfl (by decide)
              have hst := step_BGEU u10 .x28 .x7 48#13 hf rfl (fun _ => by rw [hpu10]; decide)
              rw [hult26, hpu10, hpos0] at hst; simp at hst
              simpa [show (CODE_BASE + 104#64) + BitVec.signExtend 64 48#13 = CODE_BASE + 152#64 by decide] using hst)
            rw [hcu10] at hcp1
            refine ⟨1, p1, by rw [stepN_cons 0 u10 p1 hp1s]; rfl, hpp1, hcp1,
              by rw [hcop1, hpos0], fun r _ _ _ _ => hrp1 r,
              by rw [hmp1]; exact hmemU10K, by rw [hmp1]; exact hmemU10V,
              by rw [hmp1]; exact hmemU10Out0, by rw [hmp1]; exact hmemU10Out8,
              fun _ hi => by omega, fun _ hi => by omega⟩
          · have hposGt : 0 < pos := by omega
            obtain ⟨p1, hp1s, hpp1, hcp1, hmp1, hcop1, hrp1⟩ := mk_step_pc (by
              have hf : u10.code u10.pc = some (encode (.BGEU .x28 .x7 48#13)) := by
                rw [hcu10, hpu10]; exact fetch_map 26 (.BGEU .x28 .x7 48#13) rfl (by decide)
              have hst := step_BGEU u10 .x28 .x7 48#13 hf rfl (fun _ => by rw [hpu10]; decide)
              rw [hult26, hpu10] at hst; simp [hposGt] at hst
              simpa [show (CODE_BASE + 104#64) + 4#64 = CODE_BASE + 108#64 by decide] using hst)
            rw [hcu10] at hcp1
            obtain ⟨p2, hp2s, hpp2, hcp2, hcop2, hrp2, hmemP2K, hmemP2V, hFrameP2, hOutKP2, hOutVP2⟩ :=
              copy_loop_run ks vs hEqLen hLenK 27 0#12 0 .x7 pos (Or.inl ⟨rfl, rfl, rfl, rfl⟩) hposLe (16 + 8 * (ks.length + 1)) rfl
                pos p1 0 (by omega) hposGt hcp1 hpp1
                (by rw [hrp1]; simp [hru10, hru9, hru8, hru7, hru6, hru5, hru4, hru3, hru2, hru1, hx1F])
                (by rw [hrp1]; simp [hru10, hru9, hru8, hru7, hru6, hru5, hru4, hru3, hru2, hru1, hx6F])
                (by rw [hrp1]; simp [hru10, hru9, hru8, hru7, hru6, hru5, hru4])
                (by rw [hrp1]; simp [hru10, hru9, hru8, hru7])
                (by rw [hrp1]; simp [hru10, hru9, hru8, hru7, hru6, hru5, hru4, hru3, hru2, hru1, hx10F])
                (by rw [hrp1]; simp [hru10, hru9, hru8, hru7, hru6, hru5, hru4, hru3, hru2, hru1, hx16F])
                (by rw [hrp1, hru10 .x28]; rfl)
                (by rw [hrp1]; simp [hru10, hru9])
                (by rw [hrp1]; simp [hru10, hru9, hru8, hru7, hru6, hru5, hru4, hru3, hru2, hru1, hx7F])
                (by rw [hmp1]; exact hmemU10K) (by rw [hmp1]; exact hmemU10V)
            refine ⟨1 + 11 * pos, p2, stepN_trans (by rw [stepN_cons 0 u10 p1 hp1s]; rfl) hp2s,
              hpp2, hcp2, by rw [hcop2, hcop1]; apply costVec_ext <;> (simp only [cost_add_alu, cost_add_mem, cost_add_branch, cost_add_mulDiv]; try omega),
              fun r a b c d => by rw [hrp2 r a b c d, hrp1 r], hmemP2K, hmemP2V, ?_, ?_, ?_, ?_⟩
            · have hf0 := hFrameP2 0 (by decide) (by decide) (fun i _ _ => by constructor <;> omega)
              simp only [BitVec.add_zero] at hf0; rw [hf0, hmp1]; exact hmemU10Out0
            · have hf8 := hFrameP2 8 (by decide) (by decide) (fun i _ _ => by constructor <;> omega)
              rw [hf8, hmp1]; exact hmemU10Out8
            · intro i hi; simpa using hOutKP2 i ⟨Nat.zero_le _, hi⟩
            · intro i hi; simpa using hOutVP2 i ⟨Nat.zero_le _, hi⟩
        obtain ⟨stP, sP, hsP, hpP, hcP, hcoP, hrP, hmemPK, hmemPV, hmemPOut0, hmemPOut8, hmemPOutK, hmemPOutV⟩ := hpref
        -- Write new (key, val) at idx 38..43 -> idx 44 (PC+176)
        obtain ⟨w1, hw1, hpw1, hcw1, hmw1, hcow1, hrw1⟩ := mk_step_reg (by
          have hf : sP.code sP.pc = some (encode (.SLLI .x30 .x7 3#6)) := by
            rw [hcP, hpP]; exact fetch_map 38 (.SLLI .x30 .x7 3#6) rfl (by decide)
          have hx7P : sP.getReg .x7 = BitVec.ofNat 64 pos := by
            rw [hrP .x7 (by decide) (by decide) (by decide) (by decide)]
            simp [hru10, hru9, hru8, hru7, hru6, hru5, hru4, hru3, hru2, hru1, hx7F]
          have hst := step_SLLI sP .x30 .x7 3#6 hf
          rw [hpP, hx7P, shl3_ofNat pos (by omega)] at hst
          simpa [show (CODE_BASE + 152#64) + 4#64 = CODE_BASE + 156#64 by decide] using hst) (by decide)
        rw [hcP] at hcw1
        obtain ⟨w2, hw2, hpw2, hcw2, hmw2, hcow2, hrw2⟩ := mk_step_reg (by
          have hf : w1.code w1.pc = some (encode (.ADD .x12 .x9 .x30)) := by
            rw [hcw1, hpw1]; exact fetch_map 39 (.ADD .x12 .x9 .x30) rfl (by decide)
          have hx9_1 : w1.getReg .x9 = OUT_BASE + BitVec.ofNat 64 16 := by
            rw [hrw1 .x9]; simp only [reduceCtorEq, ↓reduceIte, hrP .x9 (by decide) (by decide) (by decide) (by decide)]
            simp [hru10, hru9, hru8, hru7]
          have hst := step_ADD w1 .x12 .x9 .x30 hf
          rw [hpw1, hx9_1, hrw1 .x30] at hst
          simp only [↓reduceIte, addr_add_ofNat OUT_BASE 16 (8 * pos) (by omega)] at hst
          simpa [show (CODE_BASE + 156#64) + 4#64 = CODE_BASE + 160#64 by decide] using hst) (by decide)
        rw [hcw1] at hcw2; rw [hmw1] at hmw2; rw [hcow1] at hcow2
        obtain ⟨w3, hw3, hpw3, hcw3, hmw3, hcow3, hrw3⟩ := mk_step_mem (by
          have hf : w2.code w2.pc = some (encode (.SD .x12 .x14 0#12)) := by
            rw [hcw2, hpw2]; exact fetch_map 40 (.SD .x12 .x14 0#12) rfl (by decide)
          have had : w2.getReg .x12 + BitVec.signExtend 64 0#12 = OUT_BASE + BitVec.ofNat 64 (16 + 8 * pos) := by
            rw [hrw2 .x12]; simp only [↓reduceIte, add_zero_imm]
          have hv : isValidAlignedAddr (w2.getReg .x12 + BitVec.signExtend 64 0#12) 8 = true := by
            rw [had]; exact outBase_valid_dword (16 + 8 * pos) (by omega) (by omega)
          have hst := step_SD w2 .x12 .x14 0#12 hf hv
          rw [hpw2, had] at hst; simpa [show (CODE_BASE + 160#64) + 4#64 = CODE_BASE + 164#64 by decide] using hst)
        rw [hcw2] at hcw3; rw [hcow2] at hcow3
        obtain ⟨w4, hw4, hpw4, hcw4, hmw4, hcow4, hrw4⟩ := mk_step_reg (by
          have hf : w3.code w3.pc = some (encode (.ADD .x12 .x31 .x30)) := by
            rw [hcw3, hpw3]; exact fetch_map 41 (.ADD .x12 .x31 .x30) rfl (by decide)
          have hx31_3 : w3.getReg .x31 = OUT_BASE + BitVec.ofNat 64 (16 + 8 * (ks.length + 1)) := by
            rw [hrw3 .x31, hrw2 .x31, hrw1 .x31]; simp only [reduceCtorEq, ↓reduceIte, hrP .x31 (by decide) (by decide) (by decide) (by decide)]
            simp [hru10, hru9]
          have hx30_3 : w3.getReg .x30 = BitVec.ofNat 64 (8 * pos) := by simp [hrw3, hrw2, hrw1]
          have hst := step_ADD w3 .x12 .x31 .x30 hf
          rw [hpw3, hx31_3, hx30_3, addr_add_ofNat OUT_BASE (16 + 8 * (ks.length + 1)) (8 * pos) (by omega)] at hst
          simpa [show (CODE_BASE + 164#64) + 4#64 = CODE_BASE + 168#64 by decide] using hst) (by decide)
        rw [hcw3] at hcw4; rw [hcow3] at hcow4
        obtain ⟨w5, hw5, hpw5, hcw5, hmw5, hcow5, hrw5⟩ := mk_step_mem (by
          have hf : w4.code w4.pc = some (encode (.SD .x12 .x15 0#12)) := by
            rw [hcw4, hpw4]; exact fetch_map 42 (.SD .x12 .x15 0#12) rfl (by decide)
          have had : w4.getReg .x12 + BitVec.signExtend 64 0#12 = OUT_BASE + BitVec.ofNat 64 (16 + 8 * (ks.length + 1) + 8 * pos) := by
            rw [hrw4 .x12]; simp only [↓reduceIte, add_zero_imm]
          have hv : isValidAlignedAddr (w4.getReg .x12 + BitVec.signExtend 64 0#12) 8 = true := by
            rw [had]; exact outBase_valid_dword (16 + 8 * (ks.length + 1) + 8 * pos) (by omega) (by omega)
          have hst := step_SD w4 .x12 .x15 0#12 hf hv
          rw [hpw4, had] at hst; simpa [show (CODE_BASE + 168#64) + 4#64 = CODE_BASE + 172#64 by decide] using hst)
        rw [hcw4] at hcw5; rw [hcow4] at hcow5
        obtain ⟨w6, hw6, hpw6, hcw6, hmw6, hcow6, hrw6⟩ := mk_step_reg (by
          have hf : w5.code w5.pc = some (encode (.ADDI .x28 .x7 0#12)) := by
            rw [hcw5, hpw5]; exact fetch_map 43 (.ADDI .x28 .x7 0#12) rfl (by decide)
          have hx7_5 : w5.getReg .x7 = BitVec.ofNat 64 pos := by
            rw [hrw5 .x7, hrw4 .x7, hrw3 .x7, hrw2 .x7, hrw1 .x7]
            simp only [reduceCtorEq, ↓reduceIte, hrP .x7 (by decide) (by decide) (by decide) (by decide)]
            simp [hru10, hru9, hru8, hru7, hru6, hru5, hru4, hru3, hru2, hru1, hx7F]
          have hst := step_ADDI w5 .x28 .x7 0#12 hf
          rw [hpw5, hx7_5, add_zero_imm] at hst
          simpa [show (CODE_BASE + 172#64) + 4#64 = CODE_BASE + 176#64 by decide] using hst) (by decide)
        rw [hcw5] at hcw6; rw [hcow5] at hcow6
        have hstW6 : stepN 6 sP = some w6 := by
          rw [stepN_cons 5 sP w1 hw1, stepN_cons 4 w1 w2 hw2, stepN_cons 3 w2 w3 hw3,
              stepN_cons 2 w3 w4 hw4, stepN_cons 1 w4 w5 hw5, stepN_cons 0 w5 w6 hw6]; rfl
        have hregW6 : ∀ r, r ≠ .x12 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → w6.getReg r = u10.getReg r := by
          intro r a b c d
          rw [hrw6 r, hrw5 r, hrw4 r, hrw3 r, hrw2 r, hrw1 r]; simp only [a, b, d, ↓reduceIte]
          exact hrP r a b c d
        have hmemW6K : ∀ i (hi : i < ks.length), readDword w6.mem (IN_BASE + BitVec.ofNat 64 (8 * i)) = ks[i]'hi := by
          intro i hi
          rw [hmw6, hmw5, readDword_inBase_after_write_outBase _ i (16 + 8 * (ks.length + 1) + 8 * pos) _ (by omega) (by omega),
              hmw4, hmw3, readDword_inBase_after_write_outBase _ i (16 + 8 * pos) _ (by omega) (by omega), hmw2]
          exact hmemPK i hi
        have hmemW6V : ∀ i (hi : i < ks.length), readDword w6.mem (IN_BASE + BitVec.ofNat 64 (8 * (ks.length + i))) = vs[i]'(by omega) := by
          intro i hi
          rw [hmw6, hmw5, readDword_inBase_after_write_outBase _ (ks.length + i) (16 + 8 * (ks.length + 1) + 8 * pos) _ (by omega) (by omega),
              hmw4, hmw3, readDword_inBase_after_write_outBase _ (ks.length + i) (16 + 8 * pos) _ (by omega) (by omega), hmw2]
          exact hmemPV i hi
        have hmemW6Pres : ∀ off : Nat, off < 0xB000 → off % 8 = 0 →
            off ≠ 16 + 8 * pos → off ≠ 16 + 8 * (ks.length + 1) + 8 * pos →
            readDword w6.mem (OUT_BASE + BitVec.ofNat 64 off) = readDword sP.mem (OUT_BASE + BitVec.ofNat 64 off) := by
          intro off hoff ha hne1 hne2
          rw [hmw6, hmw5, readDword_outBase_after_write_outBase_ne _ off (16 + 8 * (ks.length + 1) + 8 * pos) _ hoff (by omega) ha (by omega) hne2,
              hmw4, hmw3, readDword_outBase_after_write_outBase_ne _ off (16 + 8 * pos) _ hoff (by omega) ha (by omega) hne1, hmw2]
        have hmemW6Out0 : readDword w6.mem OUT_BASE = 0#64 := by
          have hp := hmemW6Pres 0 (by decide) (by decide) (by omega) (by omega)
          simp only [BitVec.add_zero] at hp; rw [hp]; exact hmemPOut0
        have hmemW6Out8 : readDword w6.mem (OUT_BASE + 8#64) = BitVec.ofNat 64 (ks.length + 1) := by
          rw [hmemW6Pres 8 (by decide) (by decide) (by omega) (by omega)]; exact hmemPOut8
        have hmemW6PrefK : ∀ i (hi : i < pos), readDword w6.mem (OUT_BASE + BitVec.ofNat 64 (16 + 8 * i)) = ks[i]'(by omega) := by
          intro i hi
          rw [hmemW6Pres (16 + 8 * i) (by omega) (by omega) (by omega) (by omega)]; exact hmemPOutK i hi
        have hmemW6PrefV : ∀ i (hi : i < pos), readDword w6.mem (OUT_BASE + BitVec.ofNat 64 (16 + 8 * (ks.length + 1) + 8 * i)) = vs[i]'(by omega) := by
          intro i hi
          rw [hmemW6Pres (16 + 8 * (ks.length + 1) + 8 * i) (by omega) (by omega) (by omega) (by omega)]; exact hmemPOutV i hi
        have hmemW6PosK : readDword w6.mem (OUT_BASE + BitVec.ofNat 64 (16 + 8 * pos)) = keyW := by
          have hx14_2 : w2.getReg .x14 = keyW := by
            rw [hrw2 .x14, hrw1 .x14]; simp only [reduceCtorEq, ↓reduceIte, hrP .x14 (by decide) (by decide) (by decide) (by decide)]
            simp [hru10, hru9, hru8, hru7, hru6, hru5, hru4, hru3, hru2, hru1, hx14F]
          rw [hmw6, hmw5, readDword_outBase_after_write_outBase_ne _ (16 + 8 * pos) (16 + 8 * (ks.length + 1) + 8 * pos) _
                (by omega) (by omega) (by omega) (by omega) (by omega),
              hmw4, hmw3, readDword_writeDword_same, hx14_2]
        have hmemW6PosV : readDword w6.mem (OUT_BASE + BitVec.ofNat 64 (16 + 8 * (ks.length + 1) + 8 * pos)) = valW := by
          have hx15_4 : w4.getReg .x15 = valW := by
            rw [hrw4 .x15, hrw3 .x15, hrw2 .x15, hrw1 .x15]; simp only [reduceCtorEq, ↓reduceIte, hrP .x15 (by decide) (by decide) (by decide) (by decide)]
            simp [hru10, hru9, hru8, hru7, hru6, hru5, hru4, hru3, hru2, hru1, hx15F]
          rw [hmw6, hmw5, readDword_writeDword_same, hx15_4]
        -- Suffix copy (idx 44..55) -> insert_done (idx 56, PC+224)
        have hsuff : ∃ stS sS, stepN stS w6 = some sS ∧ sS.pc = CODE_BASE + 224#64 ∧
            sS.code = loadWords CODE_BASE map256Words ∧
            sS.cost = w6.cost + { alu := 6 * (ks.length - pos), mem := 4 * (ks.length - pos), branch := (ks.length - pos) + 1, mulDiv := 0 } ∧
            sS.getReg .x1 = HALT_ADDR ∧ sS.getReg .x8 = BitVec.ofNat 64 (ks.length + 1) ∧
            readDword sS.mem OUT_BASE = 0#64 ∧
            readDword sS.mem (OUT_BASE + 8#64) = BitVec.ofNat 64 (ks.length + 1) ∧
            (∀ j (hj : j < ks.length + 1),
              (∀ (_hlt : j < pos),
                readDword sS.mem (OUT_BASE + BitVec.ofNat 64 (16 + 8 * j)) = ks[j]'(by omega) ∧
                readDword sS.mem (OUT_BASE + BitVec.ofNat 64 (16 + 8 * (ks.length + 1) + 8 * j)) = vs[j]'(by omega)) ∧
              (j = pos →
                readDword sS.mem (OUT_BASE + BitVec.ofNat 64 (16 + 8 * j)) = keyW ∧
                readDword sS.mem (OUT_BASE + BitVec.ofNat 64 (16 + 8 * (ks.length + 1) + 8 * j)) = valW) ∧
              (∀ (_hgt : pos < j),
                readDword sS.mem (OUT_BASE + BitVec.ofNat 64 (16 + 8 * j)) = ks[j - 1]'(by omega) ∧
                readDword sS.mem (OUT_BASE + BitVec.ofNat 64 (16 + 8 * (ks.length + 1) + 8 * j)) = vs[j - 1]'(by omega))) := by
          have hult44 : BitVec.ult (w6.getReg .x28) (w6.getReg .x11) = decide (pos < ks.length) := by
            rw [hrw6 .x28, hregW6 .x11 (by decide) (by decide) (by decide) (by decide)]
            simp only [↓reduceIte, hru10, hru9, hru8, hru7, hru6, hru5, hru4, hru3, hru2, hru1, hx11F]
            exact ult_ofNat pos ks.length (by omega) (by omega)
          by_cases hposEnd : pos = ks.length
          · obtain ⟨q1, hq1s, hpq1, hcq1, hmq1, hcoq1, hrq1⟩ := mk_step_pc (by
              have hf : w6.code w6.pc = some (encode (.BGEU .x28 .x11 48#13)) := by
                rw [hcw6, hpw6]; exact fetch_map 44 (.BGEU .x28 .x11 48#13) rfl (by decide)
              have hst := step_BGEU w6 .x28 .x11 48#13 hf rfl (fun _ => by rw [hpw6]; decide)
              rw [hult44, hpw6, hposEnd] at hst; simp at hst
              simpa [show (CODE_BASE + 176#64) + BitVec.signExtend 64 48#13 = CODE_BASE + 224#64 by decide] using hst)
            rw [hcw6] at hcq1
            refine ⟨1, q1, by rw [stepN_cons 0 w6 q1 hq1s]; rfl, hpq1, hcq1,
              by rw [hcoq1, hposEnd, Nat.sub_self],
              by rw [hrq1, hregW6 .x1 (by decide) (by decide) (by decide) (by decide)]; simp [hru10, hru9, hru8, hru7, hru6, hru5, hru4, hru3, hru2, hru1, hx1F],
              by rw [hrq1, hregW6 .x8 (by decide) (by decide) (by decide) (by decide)]; simp [hru10, hru9, hru8, hru7, hru6, hru5, hru4],
              by rw [hmq1]; exact hmemW6Out0, by rw [hmq1]; exact hmemW6Out8, ?_⟩
            intro j hj
            refine ⟨fun hlt => by rw [hmq1]; exact ⟨hmemW6PrefK j hlt, hmemW6PrefV j hlt⟩,
                    fun heq => by subst heq; rw [hmq1]; exact ⟨hmemW6PosK, hmemW6PosV⟩,
                    fun hgt => by omega⟩
          · have hposLt : pos < ks.length := by omega
            obtain ⟨q1, hq1s, hpq1, hcq1, hmq1, hcoq1, hrq1⟩ := mk_step_pc (by
              have hf : w6.code w6.pc = some (encode (.BGEU .x28 .x11 48#13)) := by
                rw [hcw6, hpw6]; exact fetch_map 44 (.BGEU .x28 .x11 48#13) rfl (by decide)
              have hst := step_BGEU w6 .x28 .x11 48#13 hf rfl (fun _ => by rw [hpw6]; decide)
              rw [hult44, hpw6] at hst; simp [hposLt] at hst
              simpa [show (CODE_BASE + 176#64) + 4#64 = CODE_BASE + 180#64 by decide] using hst)
            rw [hcw6] at hcq1
            obtain ⟨q2, hq2s, hpq2, hcq2, hcoq2, hrq2, _, _, hFrameQ2, hOutKQ2, hOutVQ2⟩ :=
              copy_loop_run ks vs hEqLen hLenK 45 8#12 8 .x11 ks.length (Or.inr ⟨rfl, rfl, rfl, rfl⟩) (Nat.le_refl _) (16 + 8 * (ks.length + 1)) rfl
                (ks.length - pos) q1 pos (by omega) (by omega) hcq1 hpq1
                (by rw [hrq1, hregW6 .x1 (by decide) (by decide) (by decide) (by decide)]; simp [hru10, hru9, hru8, hru7, hru6, hru5, hru4, hru3, hru2, hru1, hx1F])
                (by rw [hrq1, hregW6 .x6 (by decide) (by decide) (by decide) (by decide)]; simp [hru10, hru9, hru8, hru7, hru6, hru5, hru4, hru3, hru2, hru1, hx6F])
                (by rw [hrq1, hregW6 .x8 (by decide) (by decide) (by decide) (by decide)]; simp [hru10, hru9, hru8, hru7, hru6, hru5, hru4])
                (by rw [hrq1, hregW6 .x9 (by decide) (by decide) (by decide) (by decide)]; simp [hru10, hru9, hru8, hru7])
                (by rw [hrq1, hregW6 .x10 (by decide) (by decide) (by decide) (by decide)]; simp [hru10, hru9, hru8, hru7, hru6, hru5, hru4, hru3, hru2, hru1, hx10F])
                (by rw [hrq1, hregW6 .x16 (by decide) (by decide) (by decide) (by decide)]; simp [hru10, hru9, hru8, hru7, hru6, hru5, hru4, hru3, hru2, hru1, hx16F])
                (by rw [hrq1, hrw6 .x28]; rfl)
                (by rw [hrq1, hregW6 .x31 (by decide) (by decide) (by decide) (by decide)]; simp [hru10, hru9])
                (by rw [hrq1, hregW6 .x11 (by decide) (by decide) (by decide) (by decide)]; simp [hru10, hru9, hru8, hru7, hru6, hru5, hru4, hru3, hru2, hru1, hx11F])
                (by rw [hmq1]; exact hmemW6K) (by rw [hmq1]; exact hmemW6V)
            refine ⟨1 + 11 * (ks.length - pos), q2, stepN_trans (by rw [stepN_cons 0 w6 q1 hq1s]; rfl) hq2s,
              hpq2, hcq2, by rw [hcoq2, hcoq1]; apply costVec_ext <;> (simp only [cost_add_alu, cost_add_mem, cost_add_branch, cost_add_mulDiv]; try omega),
              by rw [hrq2 .x1 (by decide) (by decide) (by decide) (by decide), hrq1, hregW6 .x1 (by decide) (by decide) (by decide) (by decide)]; simp [hru10, hru9, hru8, hru7, hru6, hru5, hru4, hru3, hru2, hru1, hx1F],
              by rw [hrq2 .x8 (by decide) (by decide) (by decide) (by decide), hrq1, hregW6 .x8 (by decide) (by decide) (by decide) (by decide)]; simp [hru10, hru9, hru8, hru7, hru6, hru5, hru4],
              ?_, ?_, ?_⟩
            · have hf0 := hFrameQ2 0 (by decide) (by decide) (fun i _ _ => by constructor <;> omega)
              simp only [BitVec.add_zero] at hf0; rw [hf0, hmq1]; exact hmemW6Out0
            · have hf8 := hFrameQ2 8 (by decide) (by decide) (fun i _ _ => by constructor <;> omega)
              rw [hf8, hmq1]; exact hmemW6Out8
            · intro j hj
              refine ⟨?_, ?_, ?_⟩
              · intro hlt
                constructor
                · rw [hFrameQ2 (16 + 8 * j) (by omega) (by omega) (fun i hge _ => by constructor <;> omega), hmq1]
                  exact hmemW6PrefK j hlt
                · rw [hFrameQ2 (16 + 8 * (ks.length + 1) + 8 * j) (by omega) (by omega) (fun i hge _ => by constructor <;> omega), hmq1]
                  exact hmemW6PrefV j hlt
              · intro heq
                subst heq
                constructor
                · rw [hFrameQ2 (16 + 8 * j) (by omega) (by omega) (fun i hge _ => by constructor <;> omega), hmq1]
                  exact hmemW6PosK
                · rw [hFrameQ2 (16 + 8 * (ks.length + 1) + 8 * j) (by omega) (by omega) (fun i hge _ => by constructor <;> omega), hmq1]
                  exact hmemW6PosV
              · intro hgt
                have hkm : 16 + 8 * j = 16 + 8 * (j - 1) + 8 := by omega
                have hvm : 16 + 8 * (ks.length + 1) + 8 * j = 16 + 8 * (ks.length + 1) + 8 * (j - 1) + 8 := by omega
                exact ⟨by rw [hkm]; exact hOutKQ2 (j - 1) ⟨by omega, by omega⟩,
                       by rw [hvm]; exact hOutVQ2 (j - 1) ⟨by omega, by omega⟩⟩
        obtain ⟨stS, sS, hsS, hpS, hcS, hcoS, hx1S, hx8S, hmemSOut0, hmemSOut8, hmemSOutKV⟩ := hsuff
        -- Epilogue idx 56..58: ADDI x10 x8 0; ADDI x11 x0 0; ret
        obtain ⟨e1, he1, hpe1, hce1, hme1, hcoe1, hre1⟩ := mk_step_reg (by
          have hf : sS.code sS.pc = some (encode (.ADDI .x10 .x8 0#12)) := by
            rw [hcS, hpS]; exact fetch_map 56 (.ADDI .x10 .x8 0#12) rfl (by decide)
          have hst := step_ADDI sS .x10 .x8 0#12 hf
          rw [hpS, hx8S, add_zero_imm] at hst
          simpa [show (CODE_BASE + 224#64) + 4#64 = CODE_BASE + 228#64 by decide] using hst) (by decide)
        rw [hcS] at hce1
        obtain ⟨e2, he2, hpe2, hce2, hme2, hcoe2, hre2⟩ := mk_step_reg (by
          have hf : e1.code e1.pc = some (encode (.ADDI .x11 .x0 0#12)) := by
            rw [hce1, hpe1]; exact fetch_map 57 (.ADDI .x11 .x0 0#12) rfl (by decide)
          have hst := step_ADDI e1 .x11 .x0 0#12 hf
          rw [hpe1] at hst
          simpa [show (CODE_BASE + 228#64) + 4#64 = CODE_BASE + 232#64 by decide,
                 show e1.getReg .x0 + BitVec.signExtend 64 0#12 = 0#64 by simp] using hst) (by decide)
        rw [hce1] at hce2; rw [hcoe1] at hcoe2
        obtain ⟨e3, he3, hpe3, _, hme3, hcoe3, hre3⟩ := mk_step_ret (by
          have hf : e2.code e2.pc = some (encode (.JALR .x0 .x1 0#12)) := by
            rw [hce2, hpe2]; exact fetch_map 58 (.JALR .x0 .x1 0#12) rfl (by decide)
          have hx1_2 : e2.getReg .x1 = HALT_ADDR := by simp [hre2, hre1, hx1S]
          have hst := step_JALR e2 .x0 .x1 0#12 hf (by rw [hx1_2]; decide)
          rw [hx1_2] at hst
          simpa [show (HALT_ADDR + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64 = HALT_ADDR by decide] using hst)
        rw [hcoe2] at hcoe3
        have hx10E : e3.getReg .x10 = BitVec.ofNat 64 (ks.length + 1) := by rw [hre3, hre2]; simp [hre1]
        have hx11E : e3.getReg .x11 = 0#64 := by rw [hre3, hre2]; rfl
        have hmemE : e3.mem = sS.mem := by rw [hme3, hme2, hme1]
        have hlu : m.lookup keyW = none := (map256_lookup_none_iff_not_mem m keyW).mpr hNoMem
        have hltSz : m.size < 256 := by simpa [ks, BoundedMap.keys, BoundedMap.size] using hLt256
        obtain ⟨m', hins, hsz'⟩ := map256_insert_fresh_ok m keyW valW hltSz hlu
        have hksSz : ks.length + 1 = m'.size := by rw [hsz']; simp [ks, BoundedMap.keys, BoundedMap.size]
        have hkv := map256_fresh_kv m m' keyW valW pos hposLe hLt256 hBefore hAfter hins
        refine ⟨(4 + stF) + 10 + stP + 6 + stS + 3, e3,
          stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans hproF hstU10) hsP) hstW6) hsS)
            (by rw [stepN_cons 2 sS e1 he1, stepN_cons 1 e1 e2 he2, stepN_cons 0 e2 e3 he3]; rfl),
          hpe3,
          ⟨fun h0 => absurd h0 hop0,
           fun _ => ⟨fun m'' hm'' => by
                       rw [hins] at hm''; cases hm''
                       refine ⟨hx11E, by rw [← hksSz]; exact hx10E, by rw [hmemE]; exact hmemSOut0,
                               by rw [hmemE, ← hksSz]; exact hmemSOut8, ?_,
                               m.insert_lookup_self hins, fun k' hne => m.insert_lookup_other hins hne⟩
                       intro j hj
                       have hjLt : j < ks.length + 1 := by
                         have : m'.keys.length = m'.size := by simp [BoundedMap.keys, BoundedMap.size]
                         omega
                       obtain ⟨hSlt, hSeq, hSgt⟩ := hmemSOutKV j hjLt
                       obtain ⟨hMlt, hMeq, hMgt⟩ := hkv j hj
                       rw [outBase_16_add_8mul j (by omega), outBase_16_add_8mul (m'.size + j) (by omega),
                           show 16 + 8 * (m'.size + j) = 16 + 8 * (ks.length + 1) + 8 * j by omega, hmemE]
                       by_cases hlt : j < pos
                       · obtain ⟨hsk, hsv⟩ := hSlt hlt; obtain ⟨hmk, hmv⟩ := hMlt hlt
                         exact ⟨hsk.trans hmk.symm, hsv.trans hmv.symm⟩
                       · by_cases heq : j = pos
                         · obtain ⟨hsk, hsv⟩ := hSeq heq; obtain ⟨hmk, hmv⟩ := hMeq heq
                           exact ⟨hsk.trans hmk.symm, hsv.trans hmv.symm⟩
                         · have hgt : pos < j := by omega
                           obtain ⟨hsk, hsv⟩ := hSgt hgt; obtain ⟨hmk, hmv⟩ := hMgt hgt
                           exact ⟨hsk.trans hmk.symm, hsv.trans hmv.symm⟩,
                     fun hfull => by rw [hins] at hfull; cases hfull⟩⟩⟩


/-- Concrete full-map capacity-257 boundary witness: a 256-entry `Map256` with keys `0..255`
    accepts overwriting key `100` (keeping size 256) and rejects fresh key `999` (entry 257)
    with `MapErr.full` and RV64IM `(x11 = 1, x10 = 256)`. -/
def fullMap256Entries : List (Word × Word) :=
  (List.range 256).map (fun i => (BitVec.ofNat 64 i, BitVec.ofNat 64 (i * 10)))

private theorem fullMap256_sorted : StrictlySorted wordStrictOrder.lt fullMap256Entries := by
  suffices ∀ (k base : Nat), base + k ≤ 256 →
      StrictlySorted wordStrictOrder.lt ((List.range k).map (fun i => (BitVec.ofNat 64 (base + i), BitVec.ofNat 64 ((base + i) * 10)))) by
    simpa [fullMap256Entries] using this 256 0 (by decide)
  intro k
  induction k with
  | zero => intro _ _; trivial
  | succ k' ih =>
    intro base hle
    cases k' with
    | zero => trivial
    | succ k'' =>
      have hr : List.range (k'' + 2) = 0 :: (List.range (k'' + 1)).map (· + 1) := by
        rw [List.range_succ_eq_map]
      rw [hr, List.map_cons, List.map_map]
      have hr2 : List.range (k'' + 1) = 0 :: (List.range k'').map (· + 1) := by
        rw [List.range_succ_eq_map]
      have htail := ih (base + 1) (by omega)
      have hmapEq : (List.range (k'' + 1)).map ((fun i => (BitVec.ofNat 64 (base + i), BitVec.ofNat 64 ((base + i) * 10))) ∘ (· + 1)) =
          (List.range (k'' + 1)).map (fun i => (BitVec.ofNat 64 (base + 1 + i), BitVec.ofNat 64 ((base + 1 + i) * 10))) := by
        apply List.map_congr_left
        intro i _; simp only [Function.comp_def]
        congr 2 <;> omega
      rw [hmapEq]
      rw [hr2, List.map_cons] at htail ⊢
      refine ⟨?_, htail⟩
      simp only [wordStrictOrder, BitVec.toNat_ofNat, Nat.add_zero, decide_eq_true_eq]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega

def fullMap256 : Map256 where
  entries := fullMap256Entries
  sorted := fullMap256_sorted
  capOk := by simp [fullMap256Entries]

theorem map256_rv64_full_capacity_257_rejected
    (entropyTape : Nat → Word) (seedOpstTape : Nat → SeedOpst) :
    fullMap256.size = 256 ∧
    fullMap256.insert 999#64 42#64 = .error .full ∧
    (∃ st s', stepN st (initPureStateAtFrame standardFrame map256Words
      { arrays := [fullMap256.keys, fullMap256.values], scalars := [1#64, 999#64, 42#64] }
      entropyTape seedOpstTape) = some s' ∧
      s'.pc = HALT_ADDR ∧ s'.getReg .x11 = 1#64 ∧ s'.getReg .x10 = 256#64 ∧
      readDword s'.mem OUT_BASE = 1#64 ∧ readDword s'.mem (OUT_BASE + 8#64) = 256#64) := by
  have hsz : fullMap256.size = 256 := by simp [fullMap256, BoundedMap.size, fullMap256Entries]
  have hnone : fullMap256.lookup 999#64 = none := by
    rw [map256_lookup_none_iff_not_mem]
    rintro ⟨i, hi, hk⟩
    simp only [fullMap256, BoundedMap.keys, fullMap256Entries, List.map_map, List.length_map, List.length_range] at hi hk
    simp only [List.getElem_map, List.getElem_range, Function.comp_def] at hk
    have htn := congrArg BitVec.toNat hk
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega)] at htn
    have h999 : (999#64 : Word).toNat = 999 := rfl
    omega
  have herr : fullMap256.insert 999#64 42#64 = .error .full :=
    fullMap256.insert_full_rejects 999#64 42#64 hsz hnone
  obtain ⟨st, s', hs', hp', _, hins⟩ :=
    map256_rv64_correct fullMap256 1#64 999#64 42#64 (by decide) entropyTape seedOpstTape
  obtain ⟨hx11, hx10, hm0, hm8⟩ := (hins (by decide)).2 herr
  exact ⟨hsz, herr, st, s', hs', hp', hx11, hx10, hm0, hm8⟩

end SharedRv64
end CorpusData
