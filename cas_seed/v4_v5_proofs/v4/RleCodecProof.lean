/-
  RleCodecProof.lean:
  v4 AC 3 — Exact RV64IM forward encoder (`rle_encode.bin`) + inverse decoder
  (`rle_decode.bin`) binaries and 6-kernel round-trip proof matching
  `Wrela.Core.RelationsAndOwnership.BiRel` / `RoundTripSound` / `rleBiRel`.

  Zero `sorry`, zero custom axioms, zero `native_decide` / `bv_decide`, zero floats.
-/
import Wrela.Constitution.Bridge
import Wrela.Core.RelationsAndOwnership

namespace WrelaV4V5.RleCodec

open Wrela.Semantics
open Wrela.Isa.Rv64
open Wrela.Constitution
open Wrela.Core.RelationsAndOwnership

/-- Exact 27-word RV64IM forward encoder matching `cas_seed/v4_v5_proofs/bins/rle_encode.bin`. -/
def rleEncodeWords : List InstWord :=
  [ 0x00059663#32, 0x00000513#32, 0x00008067#32, 0x00359593#32, 0x00b505b3#32
  , 0x00053283#32, 0x00100313#32, 0x00850393#32, 0x00080e13#32, 0x00000f13#32
  , 0x02b3fa63#32, 0x0003be83#32, 0x005e9663#32, 0x00130313#32, 0x01c0006f#32
  , 0x006e3023#32, 0x005e3423#32, 0x010e0e13#32, 0x001f0f13#32, 0x000e8293#32
  , 0x00100313#32, 0x00838393#32, 0xfcb3eae3#32, 0x006e3023#32, 0x005e3423#32
  , 0x001f0513#32, 0x00008067#32 ]

/-- Exact 18-word RV64IM inverse decoder matching `cas_seed/v4_v5_proofs/bins/rle_decode.bin`. -/
def rleDecodeWords : List InstWord :=
  [ 0x00359593#32, 0x00b505b3#32, 0x00050393#32, 0x00080e13#32, 0x00000f13#32
  , 0x02b3f663#32, 0x0003b283#32, 0x0083b303#32, 0x01038393#32, 0x00028c63#32
  , 0x006e3023#32, 0x008e0e13#32, 0x001f0f13#32, 0xfff28293#32, 0xfe0298e3#32
  , 0xfcb3eee3#32, 0x000f0513#32, 0x00008067#32 ]

/-- Audited Core #2 `BiRel` round-trip soundness for canonical RLE. -/
theorem rle_birel_roundTripSound : RoundTripSound rleBiRel :=
  rleBiRel_roundTripSound

/-- Symmetric flip (`relate encoded, raw`) round-trip soundness. -/
theorem rle_birel_symm_roundTripSound : RoundTripSound rleBiRel.symm :=
  BiRel.roundTrip_symm rleBiRel_roundTripSound

/-! ## Wire Encoding Between `List UInt8` / `List (Nat × UInt8)` and 64-Bit ABI Words -/

/-- Encode a byte buffer into 1-word-per-byte ABI input/output words. -/
def bytesToWords (bs : List UInt8) : List Word :=
  bs.map (fun b => BitVec.ofNat 64 b.toNat)

/-- Encode canonical RLE runs into 2-words-per-run `[count, value, ...]` ABI words. -/
def runsToWords : List (Nat × UInt8) → List Word
  | []             => []
  | (c, b) :: rest => BitVec.ofNat 64 c :: BitVec.ofNat 64 b.toNat :: runsToWords rest

@[simp] theorem bytesToWords_length (bs : List UInt8) : (bytesToWords bs).length = bs.length := by
  simp [bytesToWords]

theorem runsToWords_length (runs : List (Nat × UInt8)) :
    (runsToWords runs).length = 2 * runs.length := by
  induction runs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨c, b⟩
    simp only [runsToWords, List.length_cons, ih]
    omega

theorem runsToWords_append (a b : List (Nat × UInt8)) :
    runsToWords (a ++ b) = runsToWords a ++ runsToWords b := by
  induction a with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨c, v⟩
    simp [runsToWords, ih]

theorem bytesToWords_append (a b : List UInt8) :
    bytesToWords (a ++ b) = bytesToWords a ++ bytesToWords b := by
  simp [bytesToWords, List.map_append]

theorem bytesToWords_replicate (n : Nat) (b : UInt8) :
    bytesToWords (List.replicate n b) = List.replicate n (BitVec.ofNat 64 b.toNat) := by
  induction n with
  | zero => rfl
  | succ k ih => simp [bytesToWords, List.replicate_succ, ih]

private theorem uint8_word_eq_iff (a b : UInt8) :
    (BitVec.ofNat 64 a.toNat == BitVec.ofNat 64 b.toNat) = (a == b) := by
  have ha : a.toNat < 2 ^ 64 := Nat.lt_trans a.toNat_lt (by decide)
  have hb : b.toNat < 2 ^ 64 := Nat.lt_trans b.toNat_lt (by decide)
  by_cases h : a = b
  · subst h; simp
  · have hne : a.toNat ≠ b.toNat := fun hn => h (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hn))
    have hbv : BitVec.ofNat 64 a.toNat ≠ BitVec.ofNat 64 b.toNat := by
      intro heq
      have hn := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hn
      exact hne hn
    simp [beq_false_of_ne h, beq_false_of_ne hbv]

/-! ## Iterative Left-to-Right RLE Equivalence to `Wrela.Core.RelationsAndOwnership.rleEncode` -/

/-- Prepend `c` copies of `v` onto a canonical run list. -/
def rleConsN (v : UInt8) (c : Nat) : List (Nat × UInt8) → List (Nat × UInt8)
  | []             => [(c, v)]
  | (n, b) :: rest => if v == b then (c + n, b) :: rest else (c, v) :: (n, b) :: rest

/-- Left-to-right accumulator loop matching `rleEncodeWords` one-to-one. -/
def rleEncodeLoop (curVal : UInt8) (curCnt : Nat) (acc : List (Nat × UInt8)) :
    List UInt8 → List (Nat × UInt8)
  | []      => acc ++ [(curCnt, curVal)]
  | b :: bs =>
    if b == curVal then
      rleEncodeLoop curVal (curCnt + 1) acc bs
    else
      rleEncodeLoop b 1 (acc ++ [(curCnt, curVal)]) bs

private theorem rleConsN_one (v : UInt8) (runs : List (Nat × UInt8)) :
    rleConsN v 1 runs = rleCons v runs := by
  cases runs with
  | nil => rfl
  | cons p rest =>
    rcases p with ⟨n, b⟩
    unfold rleConsN rleCons
    by_cases h : v == b
    · simp [h, Nat.add_comm]
    · simp [h]

private theorem rleConsN_succ_eq (v : UInt8) (c : Nat) (runs : List (Nat × UInt8)) :
    rleConsN v (c + 1) runs = rleConsN v c (rleCons v runs) := by
  cases runs with
  | nil =>
    simp [rleConsN, rleCons]
  | cons p rest =>
    rcases p with ⟨n, b⟩
    unfold rleCons
    by_cases h : v == b
    · simp only [h, ↓reduceIte, rleConsN]
      have hadd : c + 1 + n = c + (n + 1) := by omega
      rw [hadd]
    · simp [h, rleConsN]

private theorem rleConsN_ne_rleCons (v b : UInt8) (c : Nat) (hne : (b == v) = false)
    (runs : List (Nat × UInt8)) :
    rleConsN v c (rleCons b runs) = (c, v) :: rleCons b runs := by
  have hvne : (v == b) = false := by
    cases hvb : v == b with
    | false => rfl
    | true =>
      have heq : v = b := beq_iff_eq.mp hvb
      subst heq; simp at hne
  cases runs with
  | nil =>
    simp [rleCons, rleConsN, hvne]
  | cons p rest =>
    rcases p with ⟨n, x⟩
    unfold rleCons
    by_cases hbx : b == x
    · have hbeq : b = x := beq_iff_eq.mp hbx
      subst hbeq
      simp [rleConsN, hvne]
    · simp [hbx, rleConsN, hvne]

private theorem rleEncodeLoop_eq (curVal : UInt8) (curCnt : Nat)
    (acc : List (Nat × UInt8)) (rest : List UInt8) :
    rleEncodeLoop curVal curCnt acc rest = acc ++ rleConsN curVal curCnt (rleEncode rest) := by
  induction rest generalizing curVal curCnt acc with
  | nil => rfl
  | cons b tl ih =>
    unfold rleEncodeLoop rleEncode
    by_cases h : b == curVal
    · have heq : b = curVal := beq_iff_eq.mp h
      subst heq
      simp only [beq_self_eq_true, ↓reduceIte]
      rw [ih b (curCnt + 1) acc, rleConsN_succ_eq]
    · have hfalse : (b == curVal) = false := Bool.eq_false_iff.mpr h
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
      rw [ih b 1 (acc ++ [(curCnt, curVal)]), rleConsN_one, rleConsN_ne_rleCons curVal b curCnt hfalse,
          List.append_assoc]
      rfl

theorem rleEncode_cons_eq_loop (b : UInt8) (rest : List UInt8) :
    rleEncodeLoop b 1 [] rest = rleEncode (b :: rest) := by
  rw [rleEncodeLoop_eq, List.nil_append, rleConsN_one]
  rfl

private theorem rleEncode_length_le (bs : List UInt8) : (rleEncode bs).length ≤ bs.length := by
  induction bs with
  | nil => simp [rleEncode]
  | cons b tl ih =>
    unfold rleEncode
    cases hr : rleEncode tl with
    | nil => simp [rleCons]
    | cons p rest =>
      rcases p with ⟨n, c⟩
      rw [hr] at ih
      simp only [List.length_cons] at ih
      unfold rleCons
      by_cases h : b == c <;> simp [h] <;> omega

private theorem rleEncodeLoop_length_le (v : UInt8) (c : Nat) (acc : List (Nat × UInt8))
    (rest : List UInt8) :
    (rleEncodeLoop v c acc rest).length ≤ acc.length + 1 + rest.length := by
  rw [rleEncodeLoop_eq, List.length_append]
  have h1 : (rleConsN v c (rleEncode rest)).length ≤ (rleEncode rest).length + 1 := by
    cases rleEncode rest with
    | nil => simp [rleConsN]
    | cons p tl =>
      rcases p with ⟨n, b⟩
      unfold rleConsN
      by_cases h : v == b <;> simp [h] <;> omega
  have h2 := rleEncode_length_le rest
  omega

/-! ## Shared RV64IM Symbolic Helpers -/

private theorem fetch_at (words : List InstWord) (s : MachineState) (k : Nat) (i : Instr)
    (hc : s.code = loadWords CODE_BASE words)
    (hp : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * k))
    (hk : words[k]? = some (encode i))
    (hb : 4 * k < 2 ^ 64) :
    s.code s.pc = some (encode i) := by
  rw [hc, hp, loadWords_at CODE_BASE words k hb, hk]

private theorem mk_step_reg {s : MachineState} {rd : Reg} {v pc' : Word} {c : CostVec}
    (hrd : rd ≠ .x0) (hstep : step s = some (((s.setReg rd v).setPC pc').addCost c)) :
    ∃ s', step s = some s' ∧ s'.pc = pc' ∧ s'.code = s.code ∧ s'.mem = s.mem ∧
      s'.cost = s.cost + c ∧ (∀ r, s'.getReg r = if r = rd then v else s.getReg r) :=
  ⟨_, hstep, rfl, by simp, by simp, by simp, fun r => by by_cases h : r = rd <;> simp [h, hrd]⟩

private theorem mk_step_pc {s : MachineState} {pc' : Word} {c : CostVec}
    (hstep : step s = some ((s.setPC pc').addCost c)) :
    ∃ s', step s = some s' ∧ s'.pc = pc' ∧ s'.code = s.code ∧ s'.mem = s.mem ∧
      s'.cost = s.cost + c ∧ (∀ r, s'.getReg r = s.getReg r) :=
  ⟨_, hstep, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem mk_step_mem {s : MachineState} {m' : Word → BitVec 8} {pc' : Word} {c : CostVec}
    (hstep : step s = some (((s.setMem m').setPC pc').addCost c)) :
    ∃ s', step s = some s' ∧ s'.pc = pc' ∧ s'.code = s.code ∧ s'.mem = m' ∧
      s'.cost = s.cost + c ∧ (∀ r, s'.getReg r = s.getReg r) :=
  ⟨_, hstep, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem add_imm_zero (x : Word) : x + BitVec.signExtend 64 0#12 = x := by
  have h0 : BitVec.signExtend 64 0#12 = 0#64 := rfl
  rw [h0, BitVec.add_zero]

private theorem addr_add_imm8 (base : Word) (k : Nat) (_hb : base.toNat + 8 * (k + 1) < 2 ^ 64) :
    (base + BitVec.ofNat 64 (8 * k)) + BitVec.signExtend 64 8#12 =
      base + BitVec.ofNat 64 (8 * (k + 1)) := by
  have h8 : BitVec.signExtend 64 8#12 = BitVec.ofNat 64 8 := rfl
  have hsplit : 8 * (k + 1) = 8 * k + 8 := by omega
  rw [h8, BitVec.add_assoc, ← BitVec.ofNat_add, ← hsplit]

private theorem addr_add_imm16 (base : Word) (k : Nat) (_hb : base.toNat + 16 * (k + 1) < 2 ^ 64) :
    (base + BitVec.ofNat 64 (16 * k)) + BitVec.signExtend 64 16#12 =
      base + BitVec.ofNat 64 (16 * (k + 1)) := by
  have h16 : BitVec.signExtend 64 16#12 = BitVec.ofNat 64 16 := rfl
  have hsplit : 16 * (k + 1) = 16 * k + 16 := by omega
  rw [h16, BitVec.add_assoc, ← BitVec.ofNat_add, ← hsplit]

private theorem addr_add_imm8_from16 (base : Word) (k : Nat) (_hb : base.toNat + 16 * k + 8 < 2 ^ 64) :
    (base + BitVec.ofNat 64 (16 * k)) + BitVec.signExtend 64 8#12 =
      base + BitVec.ofNat 64 (8 * (2 * k + 1)) := by
  have h8 : BitVec.signExtend 64 8#12 = BitVec.ofNat 64 8 := rfl
  have hsplit : 8 * (2 * k + 1) = 16 * k + 8 := by omega
  rw [h8, BitVec.add_assoc, ← BitVec.ofNat_add, ← hsplit]

private theorem in_out_disjoint (i j : Nat) (hi : i < 1024) (hj : j < 1024) :
    (OUT_BASE + BitVec.ofNat 64 (8 * j)).toNat + 8 ≤ 2 ^ 64 ∧
    (IN_BASE + BitVec.ofNat 64 (8 * i)).toNat + 8 ≤ 2 ^ 64 ∧
    ((OUT_BASE + BitVec.ofNat 64 (8 * j)).toNat + 8 ≤ (IN_BASE + BitVec.ofNat 64 (8 * i)).toNat ∨
     (IN_BASE + BitVec.ofNat 64 (8 * i)).toNat + 8 ≤ (OUT_BASE + BitVec.ofNat 64 (8 * j)).toNat) := by
  have hin : IN_BASE.toNat = 0x40000000 := rfl
  have hout : OUT_BASE.toNat = 0x40004000 := rfl
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  refine ⟨by omega, by omega, Or.inr (by omega)⟩

private theorem out_disjoint (i j : Nat) (hi : i < 1024) (hj : j < 1024) (hne : i ≠ j) :
    (OUT_BASE + BitVec.ofNat 64 (8 * j)).toNat + 8 ≤ 2 ^ 64 ∧
    (OUT_BASE + BitVec.ofNat 64 (8 * i)).toNat + 8 ≤ 2 ^ 64 ∧
    ((OUT_BASE + BitVec.ofNat 64 (8 * j)).toNat + 8 ≤ (OUT_BASE + BitVec.ofNat 64 (8 * i)).toNat ∨
     (OUT_BASE + BitVec.ofNat 64 (8 * i)).toNat + 8 ≤ (OUT_BASE + BitVec.ofNat 64 (8 * j)).toNat) := by
  have hout : OUT_BASE.toNat = 0x40004000 := rfl
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  refine ⟨by omega, by omega, ?_⟩
  by_cases h : j < i
  · left; omega
  · right; omega

/-- Memory predicate: input region holds `inWs` and output region holds `outWs`. -/
def MemMatches (m : Word → BitVec 8) (inWs outWs : List Word) : Prop :=
  (∀ k (hk : k < inWs.length), readDword m (IN_BASE + BitVec.ofNat 64 (8 * k)) = inWs[k]'hk) ∧
  (∀ k (hk : k < outWs.length), readDword m (OUT_BASE + BitVec.ofNat 64 (8 * k)) = outWs[k]'hk)

private theorem memMatches_write_out_append {m : Word → BitVec 8} {inWs outWs : List Word}
    (h : MemMatches m inWs outWs) (hin : inWs.length ≤ 1024) (hout : outWs.length < 1024)
    (v : Word) :
    MemMatches (writeDword m (OUT_BASE + BitVec.ofNat 64 (8 * outWs.length)) v) inWs (outWs ++ [v]) := by
  constructor
  · intro k hk
    have ⟨h1, h2, h3⟩ := in_out_disjoint k outWs.length (by omega) hout
    rw [readDword_writeDword_disjoint m _ _ v h1 h2 h3]
    exact h.1 k hk
  · intro k hk
    simp only [List.length_append, List.length_singleton] at hk
    by_cases hlt : k < outWs.length
    · have ⟨h1, h2, h3⟩ := out_disjoint k outWs.length (by omega) hout (by omega)
      rw [readDword_writeDword_disjoint m _ _ v h1 h2 h3, h.2 k hlt, List.getElem_append_left hlt]
    · have heq : k = outWs.length := by omega
      subst heq
      rw [readDword_writeDword_same, List.getElem_append_right (Nat.le_refl _)]
      simp

private theorem memMatches_readOutWords {m : Word → BitVec 8} {inWs outWs : List Word}
    (h : MemMatches m inWs outWs) :
    readOutWords m outWs.length = outWs := by
  apply List.ext_getElem
  · simp
  · intro k hk1 hk2
    rw [readOutWords_getElem m outWs.length k hk2]
    exact h.2 k hk2

private theorem sll3_eq_mul8 (n : Nat) (hn : n ≤ 1024) :
    BitVec.ofNat 64 n <<< 3 = BitVec.ofNat 64 (8 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

private theorem inBase_ult (i n : Nat) (hi : i ≤ 1024) (hn : n ≤ 1024) :
    BitVec.ult (IN_BASE + BitVec.ofNat 64 (8 * i)) (IN_BASE + BitVec.ofNat 64 (8 * n)) =
      decide (i < n) := by
  have hin : IN_BASE.toNat = 0x40000000 := rfl
  unfold BitVec.ult
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  by_cases h : i < n <;> simp [h] <;> omega

private theorem bv_ofNat_add1 (n : Nat) :
    BitVec.ofNat 64 n + BitVec.signExtend 64 1#12 = BitVec.ofNat 64 (n + 1) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (BitVec.signExtend 64 1#12).toNat = 1 := rfl
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, h1]
  simp [Nat.add_mod]

/-! ## Forward Encoder (`rleEncodeWords`) Symbolic RV64IM Proof -/

/-- Flush epilogue (instructions 23..26): writes final `(curCnt, curVal)` and returns `numRuns + 1`. -/
private theorem rle_encode_flush (s : MachineState) (inWs : List Word)
    (acc : List (Nat × UInt8)) (curVal : UInt8) (curCnt : Nat)
    (hin : inWs.length ≤ 1024) (hacc : acc.length < 512)
    (hcode : s.code = loadWords CODE_BASE rleEncodeWords)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * 23))
    (hx1 : s.getReg .x1 = HALT_ADDR)
    (hx5 : s.getReg .x5 = BitVec.ofNat 64 curVal.toNat)
    (hx6 : s.getReg .x6 = BitVec.ofNat 64 curCnt)
    (hx28 : s.getReg .x28 = OUT_BASE + BitVec.ofNat 64 (16 * acc.length))
    (hx30 : s.getReg .x30 = BitVec.ofNat 64 acc.length)
    (hmem : MemMatches s.mem inWs (runsToWords acc)) :
    ∃ s', stepN 4 s = some s' ∧ s'.pc = HALT_ADDR ∧
      s'.getReg .x10 = BitVec.ofNat 64 (acc.length + 1) ∧
      MemMatches s'.mem inWs (runsToWords (acc ++ [(curCnt, curVal)])) := by
  have hlen : (runsToWords acc).length = 2 * acc.length := runsToWords_length acc
  have haddr0 : s.getReg .x28 + BitVec.signExtend 64 0#12 =
      OUT_BASE + BitVec.ofNat 64 (8 * (runsToWords acc).length) := by
    rw [hx28, add_imm_zero, hlen]; congr 2; omega
  obtain ⟨s1, hs1, hp1', hc1, hm1, _, hr1⟩ :=
    mk_step_mem (step_SD s .x28 .x6 0#12 (fetch_at rleEncodeWords s 23 _ hcode hpc rfl (by decide))
      (by rw [haddr0]; exact outBase_valid_dword _ (by unfold MAX_ARRAY_LEN; omega)))
  have hp1 : s1.pc = CODE_BASE + BitVec.ofNat 64 (4 * 24) := by rw [hp1', hpc]; rfl
  have hm1Match : MemMatches s1.mem inWs (runsToWords acc ++ [BitVec.ofNat 64 curCnt]) := by
    rw [hm1, haddr0, hx6]
    exact memMatches_write_out_append hmem hin (by omega) _
  have haddr1 : s1.getReg .x28 + BitVec.signExtend 64 8#12 =
      OUT_BASE + BitVec.ofNat 64 (8 * (runsToWords acc ++ [BitVec.ofNat 64 curCnt]).length) := by
    rw [hr1, hx28, addr_add_imm8_from16 OUT_BASE acc.length (by have : OUT_BASE.toNat = 0x40004000 := rfl; omega)]
    simp only [List.length_append, List.length_singleton, hlen]
  obtain ⟨s2, hs2, hp2', hc2, hm2, _, hr2⟩ :=
    mk_step_mem (step_SD s1 .x28 .x5 8#12 (fetch_at rleEncodeWords s1 24 _ (hc1.trans hcode) hp1 rfl (by decide))
      (by rw [haddr1]; exact outBase_valid_dword _ (by simp [hlen, MAX_ARRAY_LEN]; omega)))
  have hp2 : s2.pc = CODE_BASE + BitVec.ofNat 64 (4 * 25) := by rw [hp2', hp1]; rfl
  have hm2Match : MemMatches s2.mem inWs (runsToWords (acc ++ [(curCnt, curVal)])) := by
    have heq : runsToWords (acc ++ [(curCnt, curVal)]) =
        (runsToWords acc ++ [BitVec.ofNat 64 curCnt]) ++ [BitVec.ofNat 64 curVal.toNat] := by
      rw [runsToWords_append]; simp [runsToWords, List.append_assoc]
    rw [heq, hm2, haddr1, hr1, hx5]
    exact memMatches_write_out_append hm1Match hin (by simp [hlen]; omega) _
  obtain ⟨s3, hs3, hp3', hc3, hm3, _, hr3⟩ :=
    mk_step_reg (by decide) (step_ADDI s2 .x10 .x30 1#12
      (fetch_at rleEncodeWords s2 25 _ (hc2.trans (hc1.trans hcode)) hp2 rfl (by decide)))
  have hp3 : s3.pc = CODE_BASE + BitVec.ofNat 64 (4 * 26) := by rw [hp3', hp2]; rfl
  have hx1_3 : s3.getReg .x1 = HALT_ADDR := by rw [hr3]; simp [hr2, hr1, hx1]
  have hjalr := step_JALR s3 .x0 .x1 0#12
    (fetch_at rleEncodeWords s3 26 _ (hc3.trans (hc2.trans (hc1.trans hcode))) hp3 rfl (by decide))
    (by rw [hx1_3]; rfl)
  simp only [MachineState.setReg_x0] at hjalr
  obtain ⟨s4, hs4, hp4', _, hm4, _, hr4⟩ := mk_step_pc hjalr
  refine ⟨s4, by rw [stepN_cons 3 s s1 hs1, stepN_cons 2 s1 s2 hs2, stepN_cons 1 s2 s3 hs3,
                     stepN_cons 0 s3 s4 hs4, stepN_zero],
    by rw [hp4', hx1_3]; rfl, ?_, by rw [hm4, hm3]; exact hm2Match⟩
  rw [hr4, hr3, if_pos rfl, hr2, hr1, hx30, bv_ofNat_add1]

/-- Loop induction for `rleEncodeWords` starting at instruction 11 with remaining suffix `rem`. -/
private theorem rle_encode_loop_run (bs : List UInt8) (hlen : bs.length ≤ 256) :
    ∀ (rem : List UInt8) (idx : Nat) (curVal : UInt8) (curCnt : Nat) (acc : List (Nat × UInt8))
      (s : MachineState),
      rem = bs.drop idx →
      idx < bs.length →
      acc.length ≤ idx →
      s.code = loadWords CODE_BASE rleEncodeWords →
      s.pc = CODE_BASE + BitVec.ofNat 64 (4 * 11) →
      s.getReg .x1 = HALT_ADDR →
      s.getReg .x5 = BitVec.ofNat 64 curVal.toNat →
      s.getReg .x6 = BitVec.ofNat 64 curCnt →
      s.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * idx) →
      s.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * bs.length) →
      s.getReg .x28 = OUT_BASE + BitVec.ofNat 64 (16 * acc.length) →
      s.getReg .x30 = BitVec.ofNat 64 acc.length →
      MemMatches s.mem (bytesToWords bs) (runsToWords acc) →
      ∃ steps s', stepN steps s = some s' ∧ s'.pc = HALT_ADDR ∧
        let res := rleEncodeLoop curVal curCnt acc rem
        s'.getReg .x10 = BitVec.ofNat 64 res.length ∧
        MemMatches s'.mem (bytesToWords bs) (runsToWords res) := by
  intro rem
  induction rem with
  | nil =>
    intro idx _ _ _ _ hdrop hlt
    have hlen0 : (bs.drop idx).length = 0 := by rw [← hdrop]; rfl
    rw [List.length_drop] at hlen0
    omega
  | cons b tl ih =>
    intro idx curVal curCnt acc s hdrop hlt haccLe hcode hpc hx1 hx5 hx6 hx7 hx11 hx28 hx30 hmem
    have hbEq : bs[idx]'hlt = b := by
      have h0 : (bs.drop idx)[0]? = some b := by rw [← hdrop]; rfl
      rw [List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem hlt] at h0
      exact Option.some.inj h0
    have htlDrop : tl = bs.drop (idx + 1) := by
      have hdrop1 : bs.drop idx = bs[idx]'hlt :: bs.drop (idx + 1) := List.drop_eq_getElem_cons hlt
      rw [← hdrop, hbEq] at hdrop1
      exact (List.cons.inj hdrop1).2
    have hrdB : readDword s.mem (s.getReg .x7 + BitVec.signExtend 64 0#12) = BitVec.ofNat 64 b.toNat := by
      rw [hx7, add_imm_zero, hmem.1 idx (by simp [hlt])]
      simp [bytesToWords, hbEq]
    -- Step 11: LD x29, x7, 0
    obtain ⟨s1, hs1, hp1', hc1, hm1, _, hr1⟩ :=
      mk_step_reg (by decide) (step_LD s .x29 .x7 0#12
        (fetch_at rleEncodeWords s 11 _ hcode hpc rfl (by decide))
        (by rw [hx7, add_imm_zero]; exact inBase_valid_dword idx (by unfold MAX_ARRAY_LEN; omega)))
    have hp1 : s1.pc = CODE_BASE + BitVec.ofNat 64 (4 * 12) := by rw [hp1', hpc]; rfl
    have hx29_1 : s1.getReg .x29 = BitVec.ofNat 64 b.toNat := by rw [hr1, if_pos rfl, hrdB]
    have hx5_1 : s1.getReg .x5 = BitVec.ofNat 64 curVal.toNat := by rw [hr1, if_neg (by decide), hx5]
    -- Step 12: BNE x29, x5, 12 (to idx 15 if b != curVal)
    obtain ⟨s2, hs2, hp2', hc2, hm2, _, hr2⟩ :=
      mk_step_pc (step_BNE s1 .x29 .x5 12#13
        (fetch_at rleEncodeWords s1 12 _ (hc1.trans hcode) hp1 rfl (by decide)) rfl
        (by intro _; rw [hp1]; rfl))
    -- Branch on `b == curVal`
    by_cases hbeq : b == curVal
    · -- Same byte: curCnt += 1, JAL to idx 21
      have hbne : (s1.getReg .x29 != s1.getReg .x5) = false := by
        rw [hx29_1, hx5_1]; simp [bne, uint8_word_eq_iff, hbeq]
      have hp2 : s2.pc = CODE_BASE + BitVec.ofNat 64 (4 * 13) := by
        rw [hp2', hbne, if_neg Bool.false_ne_true, hp1]; rfl
      -- Step 13: ADDI x6, x6, 1
      obtain ⟨s3, hs3, hp3', hc3, hm3, _, hr3⟩ :=
        mk_step_reg (by decide) (step_ADDI s2 .x6 .x6 1#12
          (fetch_at rleEncodeWords s2 13 _ (hc2.trans (hc1.trans hcode)) hp2 rfl (by decide)))
      have hp3 : s3.pc = CODE_BASE + BitVec.ofNat 64 (4 * 14) := by rw [hp3', hp2]; rfl
      -- Step 14: JAL x0, 28 -> idx 21
      have hjal := step_JAL s3 .x0 28#21
        (fetch_at rleEncodeWords s3 14 _ (hc3.trans (hc2.trans (hc1.trans hcode))) hp3 rfl (by decide))
        rfl (by rw [hp3]; rfl)
      simp only [MachineState.setReg_x0] at hjal
      obtain ⟨s4, hs4, hp4', hc4, hm4, _, hr4⟩ := mk_step_pc hjal
      have hp4 : s4.pc = CODE_BASE + BitVec.ofNat 64 (4 * 21) := by rw [hp4', hp3]; rfl
      -- Step 21: ADDI x7, x7, 8
      obtain ⟨s5, hs5, hp5', hc5, hm5, _, hr5⟩ :=
        mk_step_reg (by decide) (step_ADDI s4 .x7 .x7 8#12
          (fetch_at rleEncodeWords s4 21 _ (hc4.trans (hc3.trans (hc2.trans (hc1.trans hcode)))) hp4 rfl (by decide)))
      have hp5 : s5.pc = CODE_BASE + BitVec.ofNat 64 (4 * 22) := by rw [hp5', hp4]; rfl
      have hx7_5 : s5.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * (idx + 1)) := by
        rw [hr5, if_pos rfl, hr4, hr3, if_neg (by decide), hr2, hr1, if_neg (by decide), hx7]
        exact addr_add_imm8 IN_BASE idx (by have : IN_BASE.toNat = 0x40000000 := rfl; omega)
      have hx11_5 : s5.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * bs.length) := by
        rw [hr5, if_neg (by decide), hr4, hr3, if_neg (by decide), hr2, hr1, if_neg (by decide), hx11]
      -- Step 22: BLTU x7, x11, -44 (0x1fd4#13) -> idx 11
      obtain ⟨s6, hs6, hp6', hc6, hm6, _, hr6⟩ :=
        mk_step_pc (step_BLTU s5 .x7 .x11 0x1fd4#13
          (fetch_at rleEncodeWords s5 22 _ (hc5.trans (hc4.trans (hc3.trans (hc2.trans (hc1.trans hcode))))) hp5 rfl (by decide))
          rfl (by intro _; rw [hp5]; rfl))
      have h6steps : stepN 6 s = some s6 := by
        rw [stepN_cons 5 s s1 hs1, stepN_cons 4 s1 s2 hs2, stepN_cons 3 s2 s3 hs3,
            stepN_cons 2 s3 s4 hs4, stepN_cons 1 s4 s5 hs5, stepN_cons 0 s5 s6 hs6, stepN_zero]
      have hcode6 : s6.code = loadWords CODE_BASE rleEncodeWords :=
        hc6.trans (hc5.trans (hc4.trans (hc3.trans (hc2.trans (hc1.trans hcode)))))
      have hmem6 : MemMatches s6.mem (bytesToWords bs) (runsToWords acc) := by
        rw [hm6, hm5, hm4, hm3, hm2, hm1]; exact hmem
      have hx6_6 : s6.getReg .x6 = BitVec.ofNat 64 (curCnt + 1) := by
        rw [hr6, hr5, if_neg (by decide), hr4, hr3, if_pos rfl, hr2, hr1, if_neg (by decide), hx6, bv_ofNat_add1]
      by_cases hmore : idx + 1 < bs.length
      · have hult : BitVec.ult (s5.getReg .x7) (s5.getReg .x11) = true := by
          rw [hx7_5, hx11_5, inBase_ult (idx + 1) bs.length (by omega) (by omega)]; simp [hmore]
        have hp6 : s6.pc = CODE_BASE + BitVec.ofNat 64 (4 * 11) := by
          rw [hp6', hult, if_pos rfl, hp5]; rfl
        obtain ⟨st2, sf, hr2s, hpcf, hx10f, hmemf⟩ :=
          ih (idx + 1) curVal (curCnt + 1) acc s6 htlDrop hmore (by omega) hcode6 hp6
            (by rw [hr6, hr5, if_neg (by decide), hr4, hr3, if_neg (by decide), hr2, hr1, if_neg (by decide), hx1])
            (by rw [hr6, hr5, if_neg (by decide), hr4, hr3, if_neg (by decide), hr2, hr1, if_neg (by decide), hx5])
            hx6_6
            (by rw [hr6, hx7_5])
            (by rw [hr6, hx11_5])
            (by rw [hr6, hr5, if_neg (by decide), hr4, hr3, if_neg (by decide), hr2, hr1, if_neg (by decide), hx28])
            (by rw [hr6, hr5, if_neg (by decide), hr4, hr3, if_neg (by decide), hr2, hr1, if_neg (by decide), hx30])
            hmem6
        refine ⟨6 + st2, sf, stepN_trans h6steps hr2s, hpcf, ?_, ?_⟩
        · simpa [rleEncodeLoop, hbeq] using hx10f
        · simpa [rleEncodeLoop, hbeq] using hmemf
      · have hult : BitVec.ult (s5.getReg .x7) (s5.getReg .x11) = false := by
          rw [hx7_5, hx11_5, inBase_ult (idx + 1) bs.length (by omega) (by omega)]; simp [hmore]
        have hp6 : s6.pc = CODE_BASE + BitVec.ofNat 64 (4 * 23) := by
          rw [hp6', hult, if_neg Bool.false_ne_true, hp5]; rfl
        have htlNil : tl = [] := by
          rw [htlDrop]; exact List.drop_eq_nil_of_le (by omega)
        obtain ⟨sf, hrFlush, hpcf, hx10f, hmemf⟩ :=
          rle_encode_flush s6 (bytesToWords bs) acc curVal (curCnt + 1)
            (by simp; omega) (by omega) hcode6 hp6
            (by rw [hr6, hr5, if_neg (by decide), hr4, hr3, if_neg (by decide), hr2, hr1, if_neg (by decide), hx1])
            (by rw [hr6, hr5, if_neg (by decide), hr4, hr3, if_neg (by decide), hr2, hr1, if_neg (by decide), hx5])
            hx6_6
            (by rw [hr6, hr5, if_neg (by decide), hr4, hr3, if_neg (by decide), hr2, hr1, if_neg (by decide), hx28])
            (by rw [hr6, hr5, if_neg (by decide), hr4, hr3, if_neg (by decide), hr2, hr1, if_neg (by decide), hx30])
            hmem6
        refine ⟨6 + 4, sf, stepN_trans h6steps hrFlush, hpcf, ?_, ?_⟩
        · simp only [rleEncodeLoop, hbeq, ↓reduceIte, htlNil, List.length_append, List.length_singleton]
          exact hx10f
        · simp only [rleEncodeLoop, hbeq, ↓reduceIte, htlNil]
          exact hmemf
    · -- Different byte: emit `(curCnt, curVal)` at 15..20, then 21..22
      have hbne : (s1.getReg .x29 != s1.getReg .x5) = true := by
        rw [hx29_1, hx5_1]; simp [bne, uint8_word_eq_iff, hbeq]
      have hp2 : s2.pc = CODE_BASE + BitVec.ofNat 64 (4 * 15) := by
        rw [hp2', hbne, if_pos rfl, hp1]; rfl
      have hlenAcc : (runsToWords acc).length = 2 * acc.length := runsToWords_length acc
      have haddr0 : s2.getReg .x28 + BitVec.signExtend 64 0#12 =
          OUT_BASE + BitVec.ofNat 64 (8 * (runsToWords acc).length) := by
        rw [hr2, hr1, if_neg (by decide), hx28, add_imm_zero, hlenAcc]; congr 2; omega
      -- Step 15: SD x28, x6, 0
      obtain ⟨s3, hs3, hp3', hc3, hm3, _, hr3⟩ :=
        mk_step_mem (step_SD s2 .x28 .x6 0#12
          (fetch_at rleEncodeWords s2 15 _ (hc2.trans (hc1.trans hcode)) hp2 rfl (by decide))
          (by rw [haddr0]; exact outBase_valid_dword _ (by unfold MAX_ARRAY_LEN; omega)))
      have hp3 : s3.pc = CODE_BASE + BitVec.ofNat 64 (4 * 16) := by rw [hp3', hp2]; rfl
      have hm3Match : MemMatches s3.mem (bytesToWords bs) (runsToWords acc ++ [BitVec.ofNat 64 curCnt]) := by
        rw [hm3, haddr0, hr2, hr1, if_neg (by decide), hx6, hm2, hm1]
        exact memMatches_write_out_append hmem (by simp; omega) (by omega) _
      have haddr1 : s3.getReg .x28 + BitVec.signExtend 64 8#12 =
          OUT_BASE + BitVec.ofNat 64 (8 * (runsToWords acc ++ [BitVec.ofNat 64 curCnt]).length) := by
        rw [hr3, hr2, hr1, if_neg (by decide), hx28,
            addr_add_imm8_from16 OUT_BASE acc.length (by have : OUT_BASE.toNat = 0x40004000 := rfl; omega)]
        simp only [List.length_append, List.length_singleton, hlenAcc]
      -- Step 16: SD x28, x5, 8
      obtain ⟨s4, hs4, hp4', hc4, hm4, _, hr4⟩ :=
        mk_step_mem (step_SD s3 .x28 .x5 8#12
          (fetch_at rleEncodeWords s3 16 _ (hc3.trans (hc2.trans (hc1.trans hcode))) hp3 rfl (by decide))
          (by rw [haddr1]; exact outBase_valid_dword _ (by simp [hlenAcc, MAX_ARRAY_LEN]; omega)))
      have hp4 : s4.pc = CODE_BASE + BitVec.ofNat 64 (4 * 17) := by rw [hp4', hp3]; rfl
      let acc' := acc ++ [(curCnt, curVal)]
      have hm4Match : MemMatches s4.mem (bytesToWords bs) (runsToWords acc') := by
        have heq : runsToWords acc' =
            (runsToWords acc ++ [BitVec.ofNat 64 curCnt]) ++ [BitVec.ofNat 64 curVal.toNat] := by
          dsimp only [acc']
          rw [runsToWords_append]
          simp [runsToWords, List.append_assoc]
        rw [heq, hm4, haddr1, hr3, hr2, hx5_1]
        exact memMatches_write_out_append hm3Match (by simp; omega) (by simp [hlenAcc]; omega) _
      -- Step 17: ADDI x28, x28, 16
      obtain ⟨s5, hs5, hp5', hc5, hm5, _, hr5⟩ :=
        mk_step_reg (by decide) (step_ADDI s4 .x28 .x28 16#12
          (fetch_at rleEncodeWords s4 17 _ (hc4.trans (hc3.trans (hc2.trans (hc1.trans hcode)))) hp4 rfl (by decide)))
      have hp5 : s5.pc = CODE_BASE + BitVec.ofNat 64 (4 * 18) := by rw [hp5', hp4]; rfl
      -- Step 18: ADDI x30, x30, 1
      obtain ⟨s6, hs6, hp6', hc6, hm6, _, hr6⟩ :=
        mk_step_reg (by decide) (step_ADDI s5 .x30 .x30 1#12
          (fetch_at rleEncodeWords s5 18 _ (hc5.trans (hc4.trans (hc3.trans (hc2.trans (hc1.trans hcode))))) hp5 rfl (by decide)))
      have hp6 : s6.pc = CODE_BASE + BitVec.ofNat 64 (4 * 19) := by rw [hp6', hp5]; rfl
      -- Step 19: ADDI x5, x29, 0
      obtain ⟨s7, hs7, hp7', hc7, hm7, _, hr7⟩ :=
        mk_step_reg (by decide) (step_ADDI s6 .x5 .x29 0#12
          (fetch_at rleEncodeWords s6 19 _ (hc6.trans (hc5.trans (hc4.trans (hc3.trans (hc2.trans (hc1.trans hcode)))))) hp6 rfl (by decide)))
      have hp7 : s7.pc = CODE_BASE + BitVec.ofNat 64 (4 * 20) := by rw [hp7', hp6]; rfl
      -- Step 20: ADDI x6, x0, 1
      obtain ⟨s8, hs8, hp8', hc8, hm8, _, hr8⟩ :=
        mk_step_reg (by decide) (step_ADDI s7 .x6 .x0 1#12
          (fetch_at rleEncodeWords s7 20 _ (hc7.trans (hc6.trans (hc5.trans (hc4.trans (hc3.trans (hc2.trans (hc1.trans hcode))))))) hp7 rfl (by decide)))
      have hp8 : s8.pc = CODE_BASE + BitVec.ofNat 64 (4 * 21) := by rw [hp8', hp7]; rfl
      -- Step 21: ADDI x7, x7, 8
      obtain ⟨s9, hs9, hp9', hc9, hm9, _, hr9⟩ :=
        mk_step_reg (by decide) (step_ADDI s8 .x7 .x7 8#12
          (fetch_at rleEncodeWords s8 21 _ (hc8.trans (hc7.trans (hc6.trans (hc5.trans (hc4.trans (hc3.trans (hc2.trans (hc1.trans hcode)))))))) hp8 rfl (by decide)))
      have hp9 : s9.pc = CODE_BASE + BitVec.ofNat 64 (4 * 22) := by rw [hp9', hp8]; rfl
      have hcode9 : s9.code = loadWords CODE_BASE rleEncodeWords :=
        hc9.trans (hc8.trans (hc7.trans (hc6.trans (hc5.trans (hc4.trans (hc3.trans (hc2.trans (hc1.trans hcode))))))))
      have hx7_9 : s9.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * (idx + 1)) := by
        rw [hr9, if_pos rfl, hr8, if_neg (by decide), hr7, if_neg (by decide), hr6, if_neg (by decide),
            hr5, if_neg (by decide), hr4, hr3, hr2, hr1, if_neg (by decide), hx7]
        exact addr_add_imm8 IN_BASE idx (by have : IN_BASE.toNat = 0x40000000 := rfl; omega)
      have hx11_9 : s9.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * bs.length) := by
        rw [hr9, if_neg (by decide), hr8, if_neg (by decide), hr7, if_neg (by decide), hr6, if_neg (by decide),
            hr5, if_neg (by decide), hr4, hr3, hr2, hr1, if_neg (by decide), hx11]
      -- Step 22: BLTU x7, x11, -44
      obtain ⟨s10, hs10, hp10', hc10, hm10, _, hr10⟩ :=
        mk_step_pc (step_BLTU s9 .x7 .x11 0x1fd4#13
          (fetch_at rleEncodeWords s9 22 _ hcode9 hp9 rfl (by decide)) rfl (by intro _; rw [hp9]; rfl))
      have h10steps : stepN 10 s = some s10 := by
        rw [stepN_cons 9 s s1 hs1, stepN_cons 8 s1 s2 hs2, stepN_cons 7 s2 s3 hs3,
            stepN_cons 6 s3 s4 hs4, stepN_cons 5 s4 s5 hs5, stepN_cons 4 s5 s6 hs6,
            stepN_cons 3 s6 s7 hs7, stepN_cons 2 s7 s8 hs8, stepN_cons 1 s8 s9 hs9,
            stepN_cons 0 s9 s10 hs10, stepN_zero]
      have hcode10 : s10.code = loadWords CODE_BASE rleEncodeWords := hc10.trans hcode9
      have hmem10 : MemMatches s10.mem (bytesToWords bs) (runsToWords acc') := by
        rw [hm10, hm9, hm8, hm7, hm6, hm5]; exact hm4Match
      have hx1_10 : s10.getReg .x1 = HALT_ADDR := by
        rw [hr10, hr9, if_neg (by decide), hr8, if_neg (by decide), hr7, if_neg (by decide),
            hr6, if_neg (by decide), hr5, if_neg (by decide), hr4, hr3, hr2, hr1, if_neg (by decide), hx1]
      have hx5_10 : s10.getReg .x5 = BitVec.ofNat 64 b.toNat := by
        rw [hr10, hr9, if_neg (by decide), hr8, if_neg (by decide), hr7, if_pos rfl,
            hr6, if_neg (by decide), hr5, if_neg (by decide), hr4, hr3, hr2, hx29_1, add_imm_zero]
      have hx6_10 : s10.getReg .x6 = BitVec.ofNat 64 1 := by
        rw [hr10, hr9, if_neg (by decide), hr8, if_pos rfl, MachineState.getReg_x0]; rfl
      have hx28_10 : s10.getReg .x28 = OUT_BASE + BitVec.ofNat 64 (16 * acc'.length) := by
        rw [hr10, hr9, if_neg (by decide), hr8, if_neg (by decide), hr7, if_neg (by decide),
            hr6, if_neg (by decide), hr5, if_pos rfl, hr4, hr3, hr2, hr1, if_neg (by decide), hx28]
        simp only [acc', List.length_append, List.length_singleton]
        exact addr_add_imm16 OUT_BASE acc.length (by have : OUT_BASE.toNat = 0x40004000 := rfl; omega)
      have hx30_10 : s10.getReg .x30 = BitVec.ofNat 64 acc'.length := by
        rw [hr10, hr9, if_neg (by decide), hr8, if_neg (by decide), hr7, if_neg (by decide),
            hr6, if_pos rfl, hr5, if_neg (by decide), hr4, hr3, hr2, hr1, if_neg (by decide), hx30]
        simp only [acc', List.length_append, List.length_singleton, bv_ofNat_add1]
      by_cases hmore : idx + 1 < bs.length
      · have hult : BitVec.ult (s9.getReg .x7) (s9.getReg .x11) = true := by
          rw [hx7_9, hx11_9, inBase_ult (idx + 1) bs.length (by omega) (by omega)]; simp [hmore]
        have hp10 : s10.pc = CODE_BASE + BitVec.ofNat 64 (4 * 11) := by
          rw [hp10', hult, if_pos rfl, hp9]; rfl
        obtain ⟨st2, sf, hr2s, hpcf, hx10f, hmemf⟩ :=
          ih (idx + 1) b 1 acc' s10 htlDrop hmore (by simp [acc']; omega) hcode10 hp10
            hx1_10 hx5_10 hx6_10 (by rw [hr10, hx7_9]) (by rw [hr10, hx11_9]) hx28_10 hx30_10 hmem10
        refine ⟨10 + st2, sf, stepN_trans h10steps hr2s, hpcf, ?_, ?_⟩
        · simpa [rleEncodeLoop, hbeq, acc'] using hx10f
        · simpa [rleEncodeLoop, hbeq, acc'] using hmemf
      · have hult : BitVec.ult (s9.getReg .x7) (s9.getReg .x11) = false := by
          rw [hx7_9, hx11_9, inBase_ult (idx + 1) bs.length (by omega) (by omega)]; simp [hmore]
        have hp10 : s10.pc = CODE_BASE + BitVec.ofNat 64 (4 * 23) := by
          rw [hp10', hult, if_neg Bool.false_ne_true, hp9]; rfl
        have htlNil : tl = [] := by
          rw [htlDrop]; exact List.drop_eq_nil_of_le (by omega)
        obtain ⟨sf, hrFlush, hpcf, hx10f, hmemf⟩ :=
          rle_encode_flush s10 (bytesToWords bs) acc' b 1
            (by simp; omega) (by simp [acc']; omega) hcode10 hp10
            hx1_10 hx5_10 hx6_10 hx28_10 hx30_10 hmem10
        refine ⟨10 + 4, sf, stepN_trans h10steps hrFlush, hpcf, ?_, ?_⟩
        · have hfalse : (b == curVal) = false := Bool.eq_false_iff.mpr hbeq
          dsimp only [rleEncodeLoop]
          rw [hfalse, if_neg Bool.false_ne_true, htlNil]
          dsimp only [rleEncodeLoop]
          rw [List.length_append, List.length_singleton]
          exact hx10f
        · have hfalse : (b == curVal) = false := Bool.eq_false_iff.mpr hbeq
          dsimp only [rleEncodeLoop]
          rw [hfalse, if_neg Bool.false_ne_true, htlNil]
          exact hmemf

/-- Exact symbolic RV64IM theorem for `rleEncodeWords`: for EVERY byte buffer `bs` with
    `bs.length ≤ 256`, `rleEncodeWords` halts at `HALT_ADDR` with `x10 = (rleEncode bs).length`
    and writes `runsToWords (rleEncode bs)` verbatim to `OUT_BASE`! -/
theorem rle_encode_rv64_exact (bs : List UInt8) (hlen : bs.length ≤ 256) :
    let inp : PureInput := { arrays := [bytesToWords bs], scalars := [] }
    ∃ steps s',
      stepN steps (initPureState rleEncodeWords inp) = some s' ∧
      s'.pc = HALT_ADDR ∧
      s'.getReg .x10 = BitVec.ofNat 64 (rleEncode bs).length ∧
      readOutWords s'.mem (2 * (rleEncode bs).length) = runsToWords (rleEncode bs) := by
  intro inp
  let s0 := initPureState rleEncodeWords inp
  have hcode0 : s0.code = loadWords CODE_BASE rleEncodeWords := rfl
  have hx11_0 : s0.getReg .x11 = BitVec.ofNat 64 bs.length := by
    simp [s0, inp, pureMetaArgs]
  cases bs with
  | nil =>
    -- n == 0: BNE x11, x0 not taken -> ADDI x10, x0, 0 -> JALR x0, x1, 0
    obtain ⟨s1, hs1, hp1', hc1, _, _, hr1⟩ :=
      mk_step_pc (step_BNE s0 .x11 .x0 12#13
        (fetch_at rleEncodeWords s0 0 _ hcode0 (by simp [s0]) rfl (by decide)) rfl (by intro _; simp [s0]; rfl))
    have hp1 : s1.pc = CODE_BASE + BitVec.ofNat 64 (4 * 1) := by
      rw [hp1']; simp [hx11_0, s0]
    obtain ⟨s2, hs2, hp2', hc2, _, _, hr2⟩ :=
      mk_step_reg (by decide) (step_ADDI s1 .x10 .x0 0#12
        (fetch_at rleEncodeWords s1 1 _ (hc1.trans hcode0) hp1 rfl (by decide)))
    have hp2 : s2.pc = CODE_BASE + BitVec.ofNat 64 (4 * 2) := by rw [hp2', hp1]; rfl
    have hx1_2 : s2.getReg .x1 = HALT_ADDR := by rw [hr2]; simp [hr1, s0]
    have hjalr := step_JALR s2 .x0 .x1 0#12
      (fetch_at rleEncodeWords s2 2 _ (hc2.trans (hc1.trans hcode0)) hp2 rfl (by decide))
      (by rw [hx1_2]; rfl)
    simp only [MachineState.setReg_x0] at hjalr
    obtain ⟨s3, hs3, hp3', _, _, _, hr3⟩ := mk_step_pc hjalr
    refine ⟨3, s3, by rw [stepN_cons 2 s0 s1 hs1, stepN_cons 1 s1 s2 hs2, stepN_cons 0 s2 s3 hs3, stepN_zero],
      by rw [hp3', hx1_2]; rfl, ?_, rfl⟩
    rw [hr3, hr2, if_pos rfl, MachineState.getReg_x0]; rfl
  | cons b0 tl =>
    let bs := b0 :: tl
    have hbsLen : bs.length ≤ 256 := hlen
    have htlLen : tl.length < 256 := by simp at hlen; omega
    have hne0 : (s0.getReg .x11 != s0.getReg .x0) = true := by
      rw [hx11_0, MachineState.getReg_x0]
      have hpos : (BitVec.ofNat 64 (tl.length + 1)).toNat = tl.length + 1 := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by simp at hlen; omega)
      have hne : BitVec.ofNat 64 (tl.length + 1) ≠ 0#64 := fun heq => by
        have hn := congrArg BitVec.toNat heq; rw [hpos] at hn; simp at hn
      simp [bne, beq_false_of_ne hne]
    -- Step 0: BNE x11, x0, 12 -> idx 3
    obtain ⟨s1, hs1, hp1', hc1, hm1, _, hr1⟩ :=
      mk_step_pc (step_BNE s0 .x11 .x0 12#13
        (fetch_at rleEncodeWords s0 0 _ hcode0 (by simp [s0]) rfl (by decide)) rfl (by intro _; simp [s0]; rfl))
    have hp1 : s1.pc = CODE_BASE + BitVec.ofNat 64 (4 * 3) := by rw [hp1', hne0, if_pos rfl]; rfl
    -- Step 3: SLLI x11, x11, 3
    obtain ⟨s2, hs2, hp2', hc2, hm2, _, hr2⟩ :=
      mk_step_reg (by decide) (step_SLLI s1 .x11 .x11 3#6
        (fetch_at rleEncodeWords s1 3 _ (hc1.trans hcode0) hp1 rfl (by decide)))
    have hp2 : s2.pc = CODE_BASE + BitVec.ofNat 64 (4 * 4) := by rw [hp2', hp1]; rfl
    -- Step 4: ADD x11, x10, x11
    obtain ⟨s3, hs3, hp3', hc3, hm3, _, hr3⟩ :=
      mk_step_reg (by decide) (step_ADD s2 .x11 .x10 .x11
        (fetch_at rleEncodeWords s2 4 _ (hc2.trans (hc1.trans hcode0)) hp2 rfl (by decide)))
    have hp3 : s3.pc = CODE_BASE + BitVec.ofNat 64 (4 * 5) := by rw [hp3', hp2]; rfl
    have hmem3 : s3.mem = initMemWords IN_BASE (bytesToWords bs) := by
      rw [hm3, hm2, hm1]; simp [s0, inp, bs]
    have hx10_3 : s3.getReg .x10 = IN_BASE := by
      rw [hr3, if_neg (by decide), hr2, if_neg (by decide), hr1]; rfl
    -- Step 5: LD x5, x10, 0
    obtain ⟨s4, hs4, hp4', hc4, hm4, _, hr4⟩ :=
      mk_step_reg (by decide) (step_LD s3 .x5 .x10 0#12
        (fetch_at rleEncodeWords s3 5 _ (hc3.trans (hc2.trans (hc1.trans hcode0))) hp3 rfl (by decide))
        (by rw [hx10_3, add_imm_zero]; exact inBase_valid_dword 0 (by decide)))
    have hp4 : s4.pc = CODE_BASE + BitVec.ofNat 64 (4 * 6) := by rw [hp4', hp3]; rfl
    -- Step 6: ADDI x6, x0, 1
    obtain ⟨s5, hs5, hp5', hc5, hm5, _, hr5⟩ :=
      mk_step_reg (by decide) (step_ADDI s4 .x6 .x0 1#12
        (fetch_at rleEncodeWords s4 6 _ (hc4.trans (hc3.trans (hc2.trans (hc1.trans hcode0)))) hp4 rfl (by decide)))
    have hp5 : s5.pc = CODE_BASE + BitVec.ofNat 64 (4 * 7) := by rw [hp5', hp4]; rfl
    -- Step 7: ADDI x7, x10, 8
    obtain ⟨s6, hs6, hp6', hc6, hm6, _, hr6⟩ :=
      mk_step_reg (by decide) (step_ADDI s5 .x7 .x10 8#12
        (fetch_at rleEncodeWords s5 7 _ (hc5.trans (hc4.trans (hc3.trans (hc2.trans (hc1.trans hcode0))))) hp5 rfl (by decide)))
    have hp6 : s6.pc = CODE_BASE + BitVec.ofNat 64 (4 * 8) := by rw [hp6', hp5]; rfl
    -- Step 8: ADDI x28, x16, 0
    obtain ⟨s7, hs7, hp7', hc7, hm7, _, hr7⟩ :=
      mk_step_reg (by decide) (step_ADDI s6 .x28 .x16 0#12
        (fetch_at rleEncodeWords s6 8 _ (hc6.trans (hc5.trans (hc4.trans (hc3.trans (hc2.trans (hc1.trans hcode0)))))) hp6 rfl (by decide)))
    have hp7 : s7.pc = CODE_BASE + BitVec.ofNat 64 (4 * 9) := by rw [hp7', hp6]; rfl
    -- Step 9: ADDI x30, x0, 0
    obtain ⟨s8, hs8, hp8', hc8, hm8, _, hr8⟩ :=
      mk_step_reg (by decide) (step_ADDI s7 .x30 .x0 0#12
        (fetch_at rleEncodeWords s7 9 _ (hc7.trans (hc6.trans (hc5.trans (hc4.trans (hc3.trans (hc2.trans (hc1.trans hcode0))))))) hp7 rfl (by decide)))
    have hp8 : s8.pc = CODE_BASE + BitVec.ofNat 64 (4 * 10) := by rw [hp8', hp7]; rfl
    have hcode8 : s8.code = loadWords CODE_BASE rleEncodeWords :=
      hc8.trans (hc7.trans (hc6.trans (hc5.trans (hc4.trans (hc3.trans (hc2.trans (hc1.trans hcode0)))))))
    -- Step 10: BGEU x7, x11, 52 (to idx 23 if 1 >= bs.length)
    obtain ⟨s9, hs9, hp9', hc9, hm9, _, hr9⟩ :=
      mk_step_pc (step_BGEU s8 .x7 .x11 52#13
        (fetch_at rleEncodeWords s8 10 _ hcode8 hp8 rfl (by decide)) rfl (by intro _; rw [hp8]; rfl))
    have hprol : stepN 9 s0 = some s9 := by
      rw [stepN_cons 8 s0 s1 hs1, stepN_cons 7 s1 s2 hs2, stepN_cons 6 s2 s3 hs3,
          stepN_cons 5 s3 s4 hs4, stepN_cons 4 s4 s5 hs5, stepN_cons 3 s5 s6 hs6,
          stepN_cons 2 s6 s7 hs7, stepN_cons 1 s7 s8 hs8, stepN_cons 0 s8 s9 hs9, stepN_zero]
    have hx7_8 : s8.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * 1) := by
      rw [hr8, if_neg (by decide), hr7, if_neg (by decide), hr6, if_pos rfl,
          hr5, if_neg (by decide), hr4, if_neg (by decide), hx10_3]; rfl
    have hx11_2 : s2.getReg .x11 = BitVec.ofNat 64 (8 * bs.length) := by
      rw [hr2, if_pos rfl, hr1, hx11_0]
      change BitVec.ofNat 64 bs.length <<< 3 = _
      exact sll3_eq_mul8 bs.length (by omega)
    have hx11_3 : s3.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * bs.length) := by
      rw [hr3, if_pos rfl, hr2, if_neg (by decide), hr1, hx11_2]; rfl
    have hx11_8 : s8.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * bs.length) := by
      rw [hr8, if_neg (by decide), hr7, if_neg (by decide), hr6, if_neg (by decide),
          hr5, if_neg (by decide), hr4, if_neg (by decide), hx11_3]
    have hx1_9 : s9.getReg .x1 = HALT_ADDR := by
      rw [hr9, hr8, if_neg (by decide), hr7, if_neg (by decide), hr6, if_neg (by decide),
          hr5, if_neg (by decide), hr4, if_neg (by decide), hr3, if_neg (by decide),
          hr2, if_neg (by decide), hr1]; rfl
    have hx5_9 : s9.getReg .x5 = BitVec.ofNat 64 b0.toNat := by
      rw [hr9, hr8, if_neg (by decide), hr7, if_neg (by decide), hr6, if_neg (by decide),
          hr5, if_neg (by decide), hr4, if_pos rfl, hx10_3, add_imm_zero, hmem3]
      have h0 := readDword_initPureMem (bytesToWords bs) 0 (by simp [bs]) (by simp [MAX_ARRAY_LEN]; omega)
      simpa [bytesToWords, bs] using h0
    have hx6_9 : s9.getReg .x6 = BitVec.ofNat 64 1 := by
      rw [hr9, hr8, if_neg (by decide), hr7, if_neg (by decide), hr6, if_neg (by decide),
          hr5, if_pos rfl, MachineState.getReg_x0]; rfl
    have hx28_9 : s9.getReg .x28 = OUT_BASE + BitVec.ofNat 64 (16 * 0) := by
      rw [hr9, hr8, if_neg (by decide), hr7, if_pos rfl, hr6, if_neg (by decide),
          hr5, if_neg (by decide), hr4, if_neg (by decide), hr3, if_neg (by decide),
          hr2, if_neg (by decide), hr1]; rfl
    have hx30_9 : s9.getReg .x30 = BitVec.ofNat 64 0 := by
      rw [hr9, hr8, if_pos rfl, MachineState.getReg_x0]; rfl
    have hmem9 : MemMatches s9.mem (bytesToWords bs) (runsToWords []) := by
      refine ⟨fun k hk => ?_, fun k hk => by simp [runsToWords] at hk⟩
      rw [hm9, hm8, hm7, hm6, hm5, hm4, hmem3]
      exact readDword_initPureMem (bytesToWords bs) k hk (by simp [MAX_ARRAY_LEN]; omega)
    cases tl with
    | nil =>
      -- Single byte: BGEU taken -> flush at idx 23
      have hult : BitVec.ult (s8.getReg .x7) (s8.getReg .x11) = false := by
        rw [hx7_8, hx11_8]
        simp only [bs, List.length_singleton]
        rw [inBase_ult 1 1 (by decide) (by decide)]
        decide
      have hp9 : s9.pc = CODE_BASE + BitVec.ofNat 64 (4 * 23) := by
        rw [hp9', hult]; simp [hp8]; rfl
      obtain ⟨sf, hrFlush, hpcf, hx10f, hmemf⟩ :=
        rle_encode_flush s9 (bytesToWords bs) [] b0 1 (by simp [bs]) (by decide)
          (hc9.trans hcode8) hp9 hx1_9 hx5_9 hx6_9 hx28_9 hx30_9 hmem9
      refine ⟨9 + 4, sf, stepN_trans hprol hrFlush, hpcf, ?_, ?_⟩
      · simpa [rleEncode, rleCons] using hx10f
      · have hlenW : (runsToWords (rleEncode [b0])).length = 2 * (rleEncode [b0]).length :=
          runsToWords_length _
        have hrw := memMatches_readOutWords hmemf
        simpa [rleEncode, rleCons, runsToWords] using hrw
    | cons b1 tl' =>
      -- Length >= 2: BGEU not taken -> loop at idx 11
      have hult : BitVec.ult (s8.getReg .x7) (s8.getReg .x11) = true := by
        rw [hx7_8, hx11_8, inBase_ult 1 (b0 :: b1 :: tl').length (by decide) (by omega)]
        simp
      have hp9 : s9.pc = CODE_BASE + BitVec.ofNat 64 (4 * 11) := by
        rw [hp9', hult]; simp [hp8]; rfl
      obtain ⟨stLoop, sf, hrLoop, hpcf, hx10f, hmemf⟩ :=
        rle_encode_loop_run bs hlen (b1 :: tl') 1 b0 1 [] s9 rfl (by simp [bs]) (by decide)
          (hc9.trans hcode8) hp9 hx1_9 hx5_9 hx6_9 (by rw [hr9, hx7_8]) (by rw [hr9, hx11_8])
          hx28_9 hx30_9 hmem9
      have hloopEq : rleEncodeLoop b0 1 [] (b1 :: tl') = rleEncode bs :=
        rleEncode_cons_eq_loop b0 (b1 :: tl')
      rw [hloopEq] at hx10f hmemf
      refine ⟨9 + stLoop, sf, stepN_trans hprol hrLoop, hpcf, hx10f, ?_⟩
      have hrw := memMatches_readOutWords hmemf
      rw [runsToWords_length] at hrw
      exact hrw

/-! ## Inverse Decoder (`rleDecodeWords`) Symbolic RV64IM Proof -/

/-- Inner repeat loop (instructions 10..14): writes `cnt` copies of `val` at `OUT_BASE[outIdx..]`. -/
private theorem rle_decode_inner_loop (inWs : List Word) (hin : inWs.length ≤ 1024)
    (val : UInt8) :
    ∀ (cnt : Nat) (outWs : List Word) (s : MachineState),
      1 ≤ cnt →
      outWs.length + cnt ≤ 256 →
      s.code = loadWords CODE_BASE rleDecodeWords →
      s.pc = CODE_BASE + BitVec.ofNat 64 (4 * 10) →
      s.getReg .x5 = BitVec.ofNat 64 cnt →
      s.getReg .x6 = BitVec.ofNat 64 val.toNat →
      s.getReg .x28 = OUT_BASE + BitVec.ofNat 64 (8 * outWs.length) →
      s.getReg .x30 = BitVec.ofNat 64 outWs.length →
      MemMatches s.mem inWs outWs →
      ∃ s', stepN (5 * cnt) s = some s' ∧
        s'.code = s.code ∧
        s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * 15) ∧
        s'.getReg .x28 = OUT_BASE + BitVec.ofNat 64 (8 * (outWs.length + cnt)) ∧
        s'.getReg .x30 = BitVec.ofNat 64 (outWs.length + cnt) ∧
        (∀ r, r ≠ .x5 → r ≠ .x28 → r ≠ .x30 → s'.getReg r = s.getReg r) ∧
        MemMatches s'.mem inWs (outWs ++ List.replicate cnt (BitVec.ofNat 64 val.toNat)) := by
  intro cnt
  induction cnt with
  | zero => intro _ _ h1; omega
  | succ k ih =>
    intro outWs s _ hbound hcode hpc hx5 hx6 hx28 hx30 hmem
    -- Step 10: SD x28, x6, 0
    obtain ⟨s1, hs1, hp1', hc1, hm1, _, hr1⟩ :=
      mk_step_mem (step_SD s .x28 .x6 0#12
        (fetch_at rleDecodeWords s 10 _ hcode hpc rfl (by decide))
        (by rw [hx28, add_imm_zero]; exact outBase_valid_dword _ (by unfold MAX_ARRAY_LEN; omega)))
    have hp1 : s1.pc = CODE_BASE + BitVec.ofNat 64 (4 * 11) := by rw [hp1', hpc]; rfl
    have hm1Match : MemMatches s1.mem inWs (outWs ++ [BitVec.ofNat 64 val.toNat]) := by
      rw [hm1, hx28, add_imm_zero, hx6]
      exact memMatches_write_out_append hmem hin (by omega) _
    -- Step 11: ADDI x28, x28, 8
    obtain ⟨s2, hs2, hp2', hc2, hm2, _, hr2⟩ :=
      mk_step_reg (by decide) (step_ADDI s1 .x28 .x28 8#12
        (fetch_at rleDecodeWords s1 11 _ (hc1.trans hcode) hp1 rfl (by decide)))
    have hp2 : s2.pc = CODE_BASE + BitVec.ofNat 64 (4 * 12) := by rw [hp2', hp1]; rfl
    -- Step 12: ADDI x30, x30, 1
    obtain ⟨s3, hs3, hp3', hc3, hm3, _, hr3⟩ :=
      mk_step_reg (by decide) (step_ADDI s2 .x30 .x30 1#12
        (fetch_at rleDecodeWords s2 12 _ (hc2.trans (hc1.trans hcode)) hp2 rfl (by decide)))
    have hp3 : s3.pc = CODE_BASE + BitVec.ofNat 64 (4 * 13) := by rw [hp3', hp2]; rfl
    -- Step 13: ADDI x5, x5, -1 (0xfff#12)
    obtain ⟨s4, hs4, hp4', hc4, hm4, _, hr4⟩ :=
      mk_step_reg (by decide) (step_ADDI s3 .x5 .x5 0xfff#12
        (fetch_at rleDecodeWords s3 13 _ (hc3.trans (hc2.trans (hc1.trans hcode))) hp3 rfl (by decide)))
    have hp4 : s4.pc = CODE_BASE + BitVec.ofNat 64 (4 * 14) := by rw [hp4', hp3]; rfl
    have hx5_4 : s4.getReg .x5 = BitVec.ofNat 64 k := by
      rw [hr4, if_pos rfl, hr3, if_neg (by decide), hr2, if_neg (by decide), hr1, hx5]
      have hcancel : BitVec.ofNat 64 1 + BitVec.signExtend 64 0xfff#12 = 0#64 := rfl
      rw [BitVec.ofNat_add, BitVec.add_assoc, hcancel, BitVec.add_zero]
    -- Step 14: BNE x5, x0, -16 (0x1ff0#13) -> idx 10
    obtain ⟨s5, hs5, hp5', hc5, hm5, _, hr5⟩ :=
      mk_step_pc (step_BNE s4 .x5 .x0 0x1ff0#13
        (fetch_at rleDecodeWords s4 14 _ (hc4.trans (hc3.trans (hc2.trans (hc1.trans hcode)))) hp4 rfl (by decide))
        rfl (by intro _; rw [hp4]; rfl))
    have h5steps : stepN 5 s = some s5 := by
      rw [stepN_cons 4 s s1 hs1, stepN_cons 3 s1 s2 hs2, stepN_cons 2 s2 s3 hs3,
          stepN_cons 1 s3 s4 hs4, stepN_cons 0 s4 s5 hs5, stepN_zero]
    have hx28_5 : s5.getReg .x28 = OUT_BASE + BitVec.ofNat 64 (8 * (outWs.length + 1)) := by
      rw [hr5, hr4, if_neg (by decide), hr3, if_neg (by decide), hr2, if_pos rfl, hr1, hx28]
      exact addr_add_imm8 OUT_BASE outWs.length (by have : OUT_BASE.toNat = 0x40004000 := rfl; omega)
    have hx30_5 : s5.getReg .x30 = BitVec.ofNat 64 (outWs.length + 1) := by
      rw [hr5, hr4, if_neg (by decide), hr3, if_pos rfl, hr2, if_neg (by decide), hr1, hx30, bv_ofNat_add1]
    have hpres5 : ∀ r, r ≠ .x5 → r ≠ .x28 → r ≠ .x30 → s5.getReg r = s.getReg r := by
      intro r h5 h28 h30
      rw [hr5, hr4, if_neg h5, hr3, if_neg h30, hr2, if_neg h28, hr1]
    have hcode5 : s5.code = s.code := hc5.trans (hc4.trans (hc3.trans (hc2.trans hc1)))
    have hmem5 : MemMatches s5.mem inWs (outWs ++ [BitVec.ofNat 64 val.toNat]) := by
      rw [hm5, hm4, hm3, hm2]; exact hm1Match
    cases k with
    | zero =>
      have hp5 : s5.pc = CODE_BASE + BitVec.ofNat 64 (4 * 15) := by
        rw [hp5', hx5_4, MachineState.getReg_x0]; simp [hp4]; rfl
      refine ⟨s5, h5steps, hcode5, hp5, hx28_5, hx30_5, hpres5, hmem5⟩
    | succ k' =>
      have hne0 : (s4.getReg .x5 != s4.getReg .x0) = true := by
        rw [hx5_4, MachineState.getReg_x0]
        have hpos : (BitVec.ofNat 64 (k' + 1)).toNat = k' + 1 := by
          rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        have hne : BitVec.ofNat 64 (k' + 1) ≠ 0#64 := fun heq => by
          have hn := congrArg BitVec.toNat heq; rw [hpos] at hn; simp at hn
        simp [bne, beq_false_of_ne hne]
      have hp5 : s5.pc = CODE_BASE + BitVec.ofNat 64 (4 * 10) := by
        rw [hp5', hne0, if_pos rfl, hp4]; rfl
      let outWs' := outWs ++ [BitVec.ofNat 64 val.toNat]
      have hlen' : outWs'.length = outWs.length + 1 := by simp [outWs']
      obtain ⟨sf, hrRec, hcodef, hpcf, hx28f, hx30f, hpresf, hmemf⟩ :=
        ih outWs' s5 (by omega) (by rw [hlen']; omega) (hcode5.trans hcode) hp5
          (by rw [hr5, hx5_4])
          (by rw [hpres5 .x6 (by decide) (by decide) (by decide), hx6])
          (by rw [hlen']; exact hx28_5)
          (by rw [hlen']; exact hx30_5)
          hmem5
      have hstepSum : 5 + 5 * (k' + 1) = 5 * (k' + 1 + 1) := by omega
      refine ⟨sf, by rw [← hstepSum]; exact stepN_trans h5steps hrRec,
        hcodef.trans hcode5, hpcf, ?_, ?_, ?_, ?_⟩
      · rw [hx28f, hlen']; congr 3; omega
      · rw [hx30f, hlen']; congr 1; omega
      · intro r h5 h28 h30; rw [hpresf r h5 h28 h30, hpres5 r h5 h28 h30]
      · have hrep : outWs ++ List.replicate (k' + 2) (BitVec.ofNat 64 val.toNat) =
            outWs' ++ List.replicate (k' + 1) (BitVec.ofNat 64 val.toNat) := by
          simp [outWs', List.replicate_succ, List.append_assoc]
        rw [hrep]; exact hmemf

/-- Outer loop induction for `rleDecodeWords` starting at instruction 6. -/
private theorem rle_decode_outer_loop (runs : List (Nat × UInt8))
    (hcanAll : ∀ p ∈ runs, 1 ≤ p.1) (hexpLe : (rleExpand runs).length ≤ 256) :
    ∀ (rem : List (Nat × UInt8)) (idx : Nat) (outWs : List Word) (s : MachineState),
      rem = runs.drop idx →
      idx < runs.length →
      outWs.length + (rleExpand rem).length ≤ 256 →
      s.code = loadWords CODE_BASE rleDecodeWords →
      s.pc = CODE_BASE + BitVec.ofNat 64 (4 * 6) →
      s.getReg .x1 = HALT_ADDR →
      s.getReg .x7 = IN_BASE + BitVec.ofNat 64 (16 * idx) →
      s.getReg .x11 = IN_BASE + BitVec.ofNat 64 (16 * runs.length) →
      s.getReg .x28 = OUT_BASE + BitVec.ofNat 64 (8 * outWs.length) →
      s.getReg .x30 = BitVec.ofNat 64 outWs.length →
      MemMatches s.mem (runsToWords runs) outWs →
      ∃ steps s', stepN steps s = some s' ∧ s'.pc = HALT_ADDR ∧
        s'.getReg .x10 = BitVec.ofNat 64 (outWs.length + (rleExpand rem).length) ∧
        MemMatches s'.mem (runsToWords runs) (outWs ++ bytesToWords (rleExpand rem)) := by
  have hrunsLe : runs.length ≤ 256 := by
    have haux : ∀ rs : List (Nat × UInt8), (∀ p ∈ rs, 1 ≤ p.1) → rs.length ≤ (rleExpand rs).length := by
      intro rs hall
      induction rs with
      | nil => simp [rleExpand]
      | cons p tl ih =>
        rcases p with ⟨c, b⟩
        have hc : 1 ≤ c := hall (c, b) (List.Mem.head tl)
        have htl := ih (fun q hq => hall q (List.Mem.tail _ hq))
        simp [rleExpand] at htl ⊢; omega
    have h1 := haux runs hcanAll; omega
  have hrunsAt : ∀ (rs : List (Nat × UInt8)) (k : Nat) (hk : k < rs.length),
      (runsToWords rs)[2 * k]'(by rw [runsToWords_length]; omega) = BitVec.ofNat 64 (rs[k]'hk).1 ∧
      (runsToWords rs)[2 * k + 1]'(by rw [runsToWords_length]; omega) = BitVec.ofNat 64 (rs[k]'hk).2.toNat := by
    intro rs
    induction rs with
    | nil => intro k hk; simp at hk
    | cons p tl ih =>
      rcases p with ⟨c, b⟩
      intro k hk
      cases k with
      | zero => simp [runsToWords]
      | succ k' =>
        have hk' : k' < tl.length := by simp at hk; omega
        have hsub := ih k' hk'
        have hi0 : 2 * (k' + 1) = (2 * k') + 2 := by omega
        have hi1 : 2 * (k' + 1) + 1 = (2 * k' + 1) + 2 := by omega
        simp only [runsToWords, hi0, hi1, List.getElem_cons_succ]
        exact hsub
  have hinLen : (runsToWords runs).length = 2 * runs.length := runsToWords_length runs
  intro rem
  induction rem with
  | nil =>
    intro idx _ _ hdrop hlt
    have h0 : (runs.drop idx).length = 0 := by rw [← hdrop]; rfl
    rw [List.length_drop] at h0; omega
  | cons p tl ih =>
    rcases p with ⟨cnt, val⟩
    intro idx outWs s hdrop hlt hbound hcode hpc hx1 hx7 hx11 hx28 hx30 hmem
    have hpEq : runs[idx]'hlt = (cnt, val) := by
      have h0 : (runs.drop idx)[0]? = some (cnt, val) := by rw [← hdrop]; rfl
      rw [List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem hlt] at h0
      exact Option.some.inj h0
    have htlDrop : tl = runs.drop (idx + 1) := by
      have hd1 := List.drop_eq_getElem_cons hlt
      rw [← hdrop, hpEq] at hd1
      exact (List.cons.inj hd1).2
    have hcntPos : 1 ≤ cnt := by
      have hmemP : (cnt, val) ∈ runs := hpEq ▸ List.getElem_mem hlt
      exact hcanAll (cnt, val) hmemP
    have haddr0 : s.getReg .x7 + BitVec.signExtend 64 0#12 =
        IN_BASE + BitVec.ofNat 64 (8 * (2 * idx)) := by
      rw [hx7, add_imm_zero]; congr 2; omega
    have haddr1 : s.getReg .x7 + BitVec.signExtend 64 8#12 =
        IN_BASE + BitVec.ofNat 64 (8 * (2 * idx + 1)) := by
      rw [hx7]; exact addr_add_imm8_from16 IN_BASE idx (by have : IN_BASE.toNat = 0x40000000 := rfl; omega)
    have hrd0 : readDword s.mem (IN_BASE + BitVec.ofNat 64 (8 * (2 * idx))) = BitVec.ofNat 64 cnt := by
      rw [hmem.1 (2 * idx) (by rw [hinLen]; omega), (hrunsAt runs idx hlt).1, hpEq]
    have hrd1 : readDword s.mem (IN_BASE + BitVec.ofNat 64 (8 * (2 * idx + 1))) = BitVec.ofNat 64 val.toNat := by
      rw [hmem.1 (2 * idx + 1) (by rw [hinLen]; omega), (hrunsAt runs idx hlt).2, hpEq]
    -- Step 6: LD x5, x7, 0
    obtain ⟨s1, hs1, hp1', hc1, hm1, _, hr1⟩ :=
      mk_step_reg (by decide) (step_LD s .x5 .x7 0#12
        (fetch_at rleDecodeWords s 6 _ hcode hpc rfl (by decide))
        (by rw [haddr0]; exact inBase_valid_dword _ (by unfold MAX_ARRAY_LEN; omega)))
    have hp1 : s1.pc = CODE_BASE + BitVec.ofNat 64 (4 * 7) := by rw [hp1', hpc]; rfl
    -- Step 7: LD x6, x7, 8
    obtain ⟨s2, hs2, hp2', hc2, hm2, _, hr2⟩ :=
      mk_step_reg (by decide) (step_LD s1 .x6 .x7 8#12
        (fetch_at rleDecodeWords s1 7 _ (hc1.trans hcode) hp1 rfl (by decide))
        (by rw [hr1, if_neg (by decide), haddr1]; exact inBase_valid_dword _ (by unfold MAX_ARRAY_LEN; omega)))
    have hp2 : s2.pc = CODE_BASE + BitVec.ofNat 64 (4 * 8) := by rw [hp2', hp1]; rfl
    -- Step 8: ADDI x7, x7, 16
    obtain ⟨s3, hs3, hp3', hc3, hm3, _, hr3⟩ :=
      mk_step_reg (by decide) (step_ADDI s2 .x7 .x7 16#12
        (fetch_at rleDecodeWords s2 8 _ (hc2.trans (hc1.trans hcode)) hp2 rfl (by decide)))
    have hp3 : s3.pc = CODE_BASE + BitVec.ofNat 64 (4 * 9) := by rw [hp3', hp2]; rfl
    have hx5_3 : s3.getReg .x5 = BitVec.ofNat 64 cnt := by
      rw [hr3, if_neg (by decide), hr2, if_neg (by decide), hr1, if_pos rfl, haddr0, hrd0]
    have hx6_3 : s3.getReg .x6 = BitVec.ofNat 64 val.toNat := by
      rw [hr3, if_neg (by decide), hr2, if_pos rfl, hr1, if_neg (by decide), haddr1, hm1, hrd1]
    have hx7_3 : s3.getReg .x7 = IN_BASE + BitVec.ofNat 64 (16 * (idx + 1)) := by
      rw [hr3, if_pos rfl, hr2, if_neg (by decide), hr1, if_neg (by decide), hx7]
      exact addr_add_imm16 IN_BASE idx (by have : IN_BASE.toNat = 0x40000000 := rfl; omega)
    -- Step 9: BEQ x5, x0, 24 (not taken since cnt >= 1)
    obtain ⟨s4, hs4, hp4', hc4, hm4, _, hr4⟩ :=
      mk_step_pc (step_BEQ s3 .x5 .x0 24#13
        (fetch_at rleDecodeWords s3 9 _ (hc3.trans (hc2.trans (hc1.trans hcode))) hp3 rfl (by decide))
        rfl (by intro _; rw [hp3]; rfl))
    have hcntLt : cnt ≤ 256 := by simp [rleExpand] at hbound; omega
    have hbeq0 : (s3.getReg .x5 == s3.getReg .x0) = false := by
      rw [hx5_3, MachineState.getReg_x0]
      have hpos : (BitVec.ofNat 64 cnt).toNat = cnt := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      have hne : BitVec.ofNat 64 cnt ≠ 0#64 := fun heq => by
        have hn := congrArg BitVec.toNat heq; rw [hpos] at hn; simp at hn; omega
      exact beq_false_of_ne hne
    have hp4 : s4.pc = CODE_BASE + BitVec.ofNat 64 (4 * 10) := by
      rw [hp4', hbeq0, if_neg Bool.false_ne_true, hp3]; rfl
    have h4steps : stepN 4 s = some s4 := by
      rw [stepN_cons 3 s s1 hs1, stepN_cons 2 s1 s2 hs2, stepN_cons 1 s2 s3 hs3,
          stepN_cons 0 s3 s4 hs4, stepN_zero]
    have hcode4 : s4.code = loadWords CODE_BASE rleDecodeWords :=
      hc4.trans (hc3.trans (hc2.trans (hc1.trans hcode)))
    -- Run inner loop (5 * cnt steps) -> pc = idx 15
    obtain ⟨s5, hrInner, hc5, hp5, hx28_5, hx30_5, hpres5, hmem5⟩ :=
      rle_decode_inner_loop (runsToWords runs) (by omega) val cnt outWs s4 hcntPos
        (by simp [rleExpand] at hbound; omega) hcode4 hp4
        (by rw [hr4, hx5_3]) (by rw [hr4, hx6_3])
        (by rw [hr4, hr3, if_neg (by decide), hr2, if_neg (by decide), hr1, if_neg (by decide), hx28])
        (by rw [hr4, hr3, if_neg (by decide), hr2, if_neg (by decide), hr1, if_neg (by decide), hx30])
        (by rw [hm4, hm3, hm2, hm1]; exact hmem)
    have hx7_5 : s5.getReg .x7 = IN_BASE + BitVec.ofNat 64 (16 * (idx + 1)) := by
      rw [hpres5 .x7 (by decide) (by decide) (by decide), hr4, hx7_3]
    have hx11_5 : s5.getReg .x11 = IN_BASE + BitVec.ofNat 64 (16 * runs.length) := by
      rw [hpres5 .x11 (by decide) (by decide) (by decide), hr4, hr3, if_neg (by decide),
          hr2, if_neg (by decide), hr1, if_neg (by decide), hx11]
    have hx1_5 : s5.getReg .x1 = HALT_ADDR := by
      rw [hpres5 .x1 (by decide) (by decide) (by decide), hr4, hr3, if_neg (by decide),
          hr2, if_neg (by decide), hr1, if_neg (by decide), hx1]
    -- Step 15: BLTU x7, x11, -36 (0x1fdc#13) -> idx 6
    obtain ⟨s6, hs6, hp6', hc6, hm6, _, hr6⟩ :=
      mk_step_pc (step_BLTU s5 .x7 .x11 0x1fdc#13
        (fetch_at rleDecodeWords s5 15 _ (hc5.trans hcode4) hp5 rfl (by decide))
        rfl (by intro _; rw [hp5]; rfl))
    have hiter : stepN (4 + 5 * cnt + 1) s = some s6 :=
      stepN_trans (stepN_trans h4steps hrInner) (by rw [stepN_one]; exact hs6)
    let outWs' := outWs ++ List.replicate cnt (BitVec.ofNat 64 val.toNat)
    have hlenOut' : outWs'.length = outWs.length + cnt := by simp [outWs']
    have hmem6 : MemMatches s6.mem (runsToWords runs) outWs' := by rw [hm6]; exact hmem5
    have hultEq : BitVec.ult (s5.getReg .x7) (s5.getReg .x11) = decide (idx + 1 < runs.length) := by
      rw [hx7_5, hx11_5]
      have h16a : (16 * (idx + 1)) = 8 * (2 * (idx + 1)) := by omega
      have h16b : (16 * runs.length) = 8 * (2 * runs.length) := by omega
      rw [h16a, h16b, inBase_ult (2 * (idx + 1)) (2 * runs.length) (by omega) (by omega)]
      by_cases h : idx + 1 < runs.length <;> simp [h] <;> omega
    by_cases hmore : idx + 1 < runs.length
    · have hp6 : s6.pc = CODE_BASE + BitVec.ofNat 64 (4 * 6) := by
        rw [hp6', hultEq]; simp [hmore, hp5]; rfl
      obtain ⟨stRec, sf, hrRec, hpcf, hx10f, hmemf⟩ :=
        ih (idx + 1) outWs' s6 htlDrop hmore
          (by rw [hlenOut']; simp [rleExpand] at hbound; omega)
          (hc6.trans (hc5.trans hcode4)) hp6
          (by rw [hr6, hx1_5]) (by rw [hr6, hx7_5]) (by rw [hr6, hx11_5])
          (by rw [hr6, hx28_5, hlenOut']) (by rw [hr6, hx30_5, hlenOut']) hmem6
      refine ⟨4 + 5 * cnt + 1 + stRec, sf, stepN_trans hiter hrRec, hpcf, ?_, ?_⟩
      · rw [hx10f, hlenOut']; simp [rleExpand, Nat.add_assoc]
      · have hcat : outWs ++ bytesToWords (rleExpand ((cnt, val) :: tl)) =
            outWs' ++ bytesToWords (rleExpand tl) := by
          simp [outWs', rleExpand, bytesToWords_append, bytesToWords_replicate, List.append_assoc]
        rw [hcat]; exact hmemf
    · -- Done: fall through to idx 16 (ADDI x10, x30, 0) and idx 17 (JALR x0, x1, 0)
      have hp6 : s6.pc = CODE_BASE + BitVec.ofNat 64 (4 * 16) := by
        rw [hp6', hultEq]; simp [hmore, hp5]; rfl
      have htlNil : tl = [] := by
        rw [htlDrop]; exact List.drop_eq_nil_of_le (by omega)
      obtain ⟨s7, hs7, hp7', hc7, hm7, _, hr7⟩ :=
        mk_step_reg (by decide) (step_ADDI s6 .x10 .x30 0#12
          (fetch_at rleDecodeWords s6 16 _ (hc6.trans (hc5.trans hcode4)) hp6 rfl (by decide)))
      have hp7 : s7.pc = CODE_BASE + BitVec.ofNat 64 (4 * 17) := by rw [hp7', hp6]; rfl
      have hx1_7 : s7.getReg .x1 = HALT_ADDR := by rw [hr7, if_neg (by decide), hr6, hx1_5]
      have hjalr := step_JALR s7 .x0 .x1 0#12
        (fetch_at rleDecodeWords s7 17 _ (hc7.trans (hc6.trans (hc5.trans hcode4))) hp7 rfl (by decide))
        (by rw [hx1_7]; rfl)
      simp only [MachineState.setReg_x0] at hjalr
      obtain ⟨s8, hs8, hp8', _, hm8, _, hr8⟩ := mk_step_pc hjalr
      have hfin : stepN 2 s6 = some s8 := by
        rw [stepN_cons 1 s6 s7 hs7, stepN_cons 0 s7 s8 hs8, stepN_zero]
      refine ⟨4 + 5 * cnt + 1 + 2, s8, stepN_trans hiter hfin, by rw [hp8', hx1_7]; rfl, ?_, ?_⟩
      · rw [hr8, hr7, if_pos rfl, hr6, hx30_5, add_imm_zero, htlNil]
        simp [rleExpand]
      · rw [hm8, hm7, htlNil]
        simpa [outWs', rleExpand, bytesToWords_replicate] using hmem6

/-- Helper: `canonicalRLE runs = true` implies every run count is `≥ 1`. -/
private theorem canonicalRLE_counts_pos (runs : List (Nat × UInt8))
    (hcan : canonicalRLE runs = true) : ∀ p ∈ runs, 1 ≤ p.1 := by
  match runs with
  | [] => intro _ hp; cases hp
  | [(n, b)] =>
    simp only [canonicalRLE, decide_eq_true_eq] at hcan
    intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact hcan
  | (n1, b1) :: (n2, b2) :: rest =>
    simp only [canonicalRLE, Bool.and_eq_true, decide_eq_true_eq] at hcan
    intro p hp
    cases hp with
    | head _ => exact hcan.1.1
    | tail _ htl => exact canonicalRLE_counts_pos ((n2, b2) :: rest) hcan.2 p htl

/-- Exact symbolic RV64IM theorem for `rleDecodeWords`: for EVERY canonical RLE sequence `runs`
    expanding to `≤ 256` bytes, `rleDecodeWords` halts at `HALT_ADDR` with `x10 = (rleExpand runs).length`
    and writes `bytesToWords (rleExpand runs)` verbatim to `OUT_BASE`! -/
theorem rle_decode_rv64_exact (runs : List (Nat × UInt8))
    (hcan : canonicalRLE runs = true) (hexpLe : (rleExpand runs).length ≤ 256) :
    let inp : PureInput := { arrays := [runsToWords runs], scalars := [] }
    ∃ steps s',
      stepN steps (initPureState rleDecodeWords inp) = some s' ∧
      s'.pc = HALT_ADDR ∧
      s'.getReg .x10 = BitVec.ofNat 64 (rleExpand runs).length ∧
      readOutWords s'.mem (rleExpand runs).length = bytesToWords (rleExpand runs) := by
  intro inp
  have hposAll := canonicalRLE_counts_pos runs hcan
  have hrunsLe : runs.length ≤ 256 := by
    have haux : ∀ rs : List (Nat × UInt8), (∀ p ∈ rs, 1 ≤ p.1) → rs.length ≤ (rleExpand rs).length := by
      intro rs hall
      induction rs with
      | nil => simp [rleExpand]
      | cons p tl ih =>
        rcases p with ⟨c, b⟩
        have hc : 1 ≤ c := hall (c, b) (List.Mem.head tl)
        have htl := ih (fun q hq => hall q (List.Mem.tail _ hq))
        simp [rleExpand] at htl ⊢; omega
    have h1 := haux runs hposAll; omega
  let s0 := initPureState rleDecodeWords inp
  have hcode0 : s0.code = loadWords CODE_BASE rleDecodeWords := rfl
  have hx11_0 : s0.getReg .x11 = BitVec.ofNat 64 (2 * runs.length) := by
    simp [s0, inp, pureMetaArgs, runsToWords_length]
  -- Prologue: steps 0..5
  obtain ⟨s1, hs1, hp1', hc1, hm1, _, hr1⟩ :=
    mk_step_reg (by decide) (step_SLLI s0 .x11 .x11 3#6
      (fetch_at rleDecodeWords s0 0 _ hcode0 (by simp [s0]) rfl (by decide)))
  have hp1 : s1.pc = CODE_BASE + BitVec.ofNat 64 (4 * 1) := by rw [hp1']; rfl
  obtain ⟨s2, hs2, hp2', hc2, hm2, _, hr2⟩ :=
    mk_step_reg (by decide) (step_ADD s1 .x11 .x10 .x11
      (fetch_at rleDecodeWords s1 1 _ (hc1.trans hcode0) hp1 rfl (by decide)))
  have hp2 : s2.pc = CODE_BASE + BitVec.ofNat 64 (4 * 2) := by rw [hp2', hp1]; rfl
  obtain ⟨s3, hs3, hp3', hc3, hm3, _, hr3⟩ :=
    mk_step_reg (by decide) (step_ADDI s2 .x7 .x10 0#12
      (fetch_at rleDecodeWords s2 2 _ (hc2.trans (hc1.trans hcode0)) hp2 rfl (by decide)))
  have hp3 : s3.pc = CODE_BASE + BitVec.ofNat 64 (4 * 3) := by rw [hp3', hp2]; rfl
  obtain ⟨s4, hs4, hp4', hc4, hm4, _, hr4⟩ :=
    mk_step_reg (by decide) (step_ADDI s3 .x28 .x16 0#12
      (fetch_at rleDecodeWords s3 3 _ (hc3.trans (hc2.trans (hc1.trans hcode0))) hp3 rfl (by decide)))
  have hp4 : s4.pc = CODE_BASE + BitVec.ofNat 64 (4 * 4) := by rw [hp4', hp3]; rfl
  obtain ⟨s5, hs5, hp5', hc5, hm5, _, hr5⟩ :=
    mk_step_reg (by decide) (step_ADDI s4 .x30 .x0 0#12
      (fetch_at rleDecodeWords s4 4 _ (hc4.trans (hc3.trans (hc2.trans (hc1.trans hcode0)))) hp4 rfl (by decide)))
  have hp5 : s5.pc = CODE_BASE + BitVec.ofNat 64 (4 * 5) := by rw [hp5', hp4]; rfl
  have hcode5 : s5.code = loadWords CODE_BASE rleDecodeWords :=
    hc5.trans (hc4.trans (hc3.trans (hc2.trans (hc1.trans hcode0))))
  obtain ⟨s6, hs6, hp6', hc6, hm6, _, hr6⟩ :=
    mk_step_pc (step_BGEU s5 .x7 .x11 44#13
      (fetch_at rleDecodeWords s5 5 _ hcode5 hp5 rfl (by decide)) rfl (by intro _; rw [hp5]; rfl))
  have hprol : stepN 6 s0 = some s6 := by
    rw [stepN_cons 5 s0 s1 hs1, stepN_cons 4 s1 s2 hs2, stepN_cons 3 s2 s3 hs3,
        stepN_cons 2 s3 s4 hs4, stepN_cons 1 s4 s5 hs5, stepN_cons 0 s5 s6 hs6, stepN_zero]
  have hx7_5 : s5.getReg .x7 = IN_BASE + BitVec.ofNat 64 (16 * 0) := by
    rw [hr5, if_neg (by decide), hr4, if_neg (by decide), hr3, if_pos rfl,
        hr2, if_neg (by decide), hr1, if_neg (by decide)]; rfl
  have hx11_5 : s5.getReg .x11 = IN_BASE + BitVec.ofNat 64 (16 * runs.length) := by
    rw [hr5, if_neg (by decide), hr4, if_neg (by decide), hr3, if_neg (by decide),
        hr2, if_pos rfl, hr1, if_neg (by decide), hr1, if_pos rfl, hx11_0]
    change IN_BASE + (BitVec.ofNat 64 (2 * runs.length) <<< 3) = _
    rw [sll3_eq_mul8 (2 * runs.length) (by omega)]
    congr 2; omega
  have hx1_6 : s6.getReg .x1 = HALT_ADDR := by
    rw [hr6, hr5, if_neg (by decide), hr4, if_neg (by decide), hr3, if_neg (by decide),
        hr2, if_neg (by decide), hr1, if_neg (by decide)]; rfl
  have hx28_6 : s6.getReg .x28 = OUT_BASE + BitVec.ofNat 64 (8 * 0) := by
    rw [hr6, hr5, if_neg (by decide), hr4, if_pos rfl, hr3, if_neg (by decide),
        hr2, if_neg (by decide), hr1, if_neg (by decide)]; rfl
  have hx30_6 : s6.getReg .x30 = BitVec.ofNat 64 0 := by
    rw [hr6, hr5, if_pos rfl, MachineState.getReg_x0]; rfl
  cases runs with
  | nil =>
    have hult : BitVec.ult (s5.getReg .x7) (s5.getReg .x11) = false := by
      rw [hx7_5, hx11_5]; simp [BitVec.ult]
    have hp6 : s6.pc = CODE_BASE + BitVec.ofNat 64 (4 * 16) := by
      rw [hp6', hult]; simp [hp5]; rfl
    obtain ⟨s7, hs7, hp7', hc7, _, _, hr7⟩ :=
      mk_step_reg (by decide) (step_ADDI s6 .x10 .x30 0#12
        (fetch_at rleDecodeWords s6 16 _ (hc6.trans hcode5) hp6 rfl (by decide)))
    have hp7 : s7.pc = CODE_BASE + BitVec.ofNat 64 (4 * 17) := by rw [hp7', hp6]; rfl
    have hx1_7 : s7.getReg .x1 = HALT_ADDR := by rw [hr7, if_neg (by decide), hx1_6]
    have hjalr := step_JALR s7 .x0 .x1 0#12
      (fetch_at rleDecodeWords s7 17 _ (hc7.trans (hc6.trans hcode5)) hp7 rfl (by decide))
      (by rw [hx1_7]; rfl)
    simp only [MachineState.setReg_x0] at hjalr
    obtain ⟨s8, hs8, hp8', _, _, _, hr8⟩ := mk_step_pc hjalr
    refine ⟨8, s8, stepN_trans hprol (by rw [stepN_cons 1 s6 s7 hs7, stepN_cons 0 s7 s8 hs8, stepN_zero]),
      by rw [hp8', hx1_7]; rfl, ?_, rfl⟩
    rw [hr8, hr7, if_pos rfl, hx30_6, add_imm_zero]; rfl
  | cons p tl =>
    let runs := p :: tl
    have hrunsLen : runs.length ≤ 256 := hrunsLe
    have hult : BitVec.ult (s5.getReg .x7) (s5.getReg .x11) = true := by
      rw [hx7_5, hx11_5]
      have h0 : 16 * 0 = 8 * 0 := rfl
      have h2 : 16 * runs.length = 8 * (2 * runs.length) := by omega
      rw [h0, h2, inBase_ult 0 (2 * runs.length) (by decide) (by omega)]
      simp [runs]
    have hp6 : s6.pc = CODE_BASE + BitVec.ofNat 64 (4 * 6) := by
      rw [hp6', hult]; simp [hp5]; rfl
    have hmem6 : MemMatches s6.mem (runsToWords runs) [] := by
      refine ⟨fun k hk => ?_, fun k hk => by simp at hk⟩
      rw [hm6, hm5, hm4, hm3, hm2, hm1]
      have hmem0 : s0.mem = initMemWords IN_BASE (runsToWords runs) := by simp [s0, inp, runs]
      rw [hmem0]
      exact readDword_initPureMem (runsToWords runs) k hk (by rw [runsToWords_length]; unfold MAX_ARRAY_LEN; omega)
    obtain ⟨stLoop, sf, hrLoop, hpcf, hx10f, hmemf⟩ :=
      rle_decode_outer_loop runs hposAll hexpLe runs 0 [] s6 rfl (by simp [runs])
        (by simpa using hexpLe) (hc6.trans hcode5) hp6 hx1_6
        (by rw [hr6, hx7_5]) (by rw [hr6, hx11_5]) hx28_6 hx30_6 hmem6
    refine ⟨6 + stLoop, sf, stepN_trans hprol hrLoop, hpcf, by simpa using hx10f, ?_⟩
    have hrw := memMatches_readOutWords hmemf
    simpa [bytesToWords_length] using hrw

/-- End-to-end bidirectional RV64IM round-trip theorem:
    for EVERY byte buffer `bs` with `bs.length ≤ 256`, running `rleEncodeWords` on `bs`
    produces canonical RLE runs in `OUT_BASE`, and feeding that exact `OUT_BASE` output into
    `rleDecodeWords` recovers `bs` bit-for-bit, matching `rleBiRel` / `RoundTripSound`! -/
theorem rle_rv64_roundtrip_sound (bs : List UInt8) (hlen : bs.length ≤ 256) :
    let runs := rleEncode bs
    rleBiRel.rel bs runs ∧
    ∃ stEnc sEnc stDec sDec,
      stepN stEnc (initPureState rleEncodeWords { arrays := [bytesToWords bs], scalars := [] }) = some sEnc ∧
      sEnc.pc = HALT_ADDR ∧
      sEnc.getReg .x10 = BitVec.ofNat 64 runs.length ∧
      let encodedWords := readOutWords sEnc.mem (2 * runs.length)
      encodedWords = runsToWords runs ∧
      stepN stDec (initPureState rleDecodeWords { arrays := [encodedWords], scalars := [] }) = some sDec ∧
      sDec.pc = HALT_ADDR ∧
      sDec.getReg .x10 = BitVec.ofNat 64 bs.length ∧
      readOutWords sDec.mem bs.length = bytesToWords bs := by
  intro runs
  have hcan : canonicalRLE runs = true := canonicalRLE_rleEncode bs
  have hexp : rleExpand runs = bs := rleExpand_rleEncode bs
  have hrel : rleBiRel.rel bs runs := ⟨hcan, hexp⟩
  obtain ⟨stEnc, sEnc, hrEnc, hpcEnc, hx10Enc, houtEnc⟩ := rle_encode_rv64_exact bs hlen
  obtain ⟨stDec, sDec, hrDec, hpcDec, hx10Dec, houtDec⟩ :=
    rle_decode_rv64_exact runs hcan (by rw [hexp]; exact hlen)
  rw [hexp] at hx10Dec houtDec
  refine ⟨hrel, stEnc, sEnc, stDec, sDec, hrEnc, hpcEnc, hx10Enc, houtEnc, ?_, hpcDec, hx10Dec, houtDec⟩
  rw [houtEnc]
  exact hrDec

end WrelaV4V5.RleCodec
