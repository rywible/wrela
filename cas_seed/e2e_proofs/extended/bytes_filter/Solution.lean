/-
  Exact 6-kernel `Solution.lean` for `specs/v3/bytes_filter.wrela` matching
  `crates/wrela-spec/src/lean_emit.rs` (`emit_ext_challenge_lean`) character-for-character.

  ZERO `sorry`, ZERO `admit`, ZERO custom axioms, ZERO `native_decide`/`bv_decide`, ZERO floats.
-/
import WrelaCore.Constitution.ExtendedSpec

open WrelaCore.Isa.Rv64
open WrelaCore.Semantics
open WrelaCore.Constitution
open WrelaCore.Constitution.ExtendedSpec
open WrelaCore.Core.DataAndStreams

def candidateWords : List (BitVec 32) :=
  [ 0x00053283#32, 0x00850313#32, 0x005303b3#32, 0x00880e13#32
  , 0x00737e63#32, 0x00034e83#32, 0x00cee663#32, 0x01de0023#32
  , 0x001e0e13#32, 0x00130313#32, 0xfe7366e3#32, 0x00880f13#32
  , 0x41ee0533#32, 0x00a83023#32, 0x00008067#32 ]

def candidateCostBound : WrelaCore.Constitution.CostBound :=
  { alu    := { linNum := 2, linDen := 1, logMul := 0, quadMul := 0, constVal := 5 }
    mem    := { linNum := 2, linDen := 1, logMul := 0, quadMul := 0, constVal := 2 }
    branch := { linNum := 2, linDen := 1, logMul := 0, quadMul := 0, constVal := 2 }
    mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } }

theorem candidate_words_exact :
    candidateWords = [0x00053283#32, 0x00850313#32, 0x005303b3#32, 0x00880e13#32, 0x00737e63#32, 0x00034e83#32, 0x00cee663#32, 0x01de0023#32, 0x001e0e13#32, 0x00130313#32, 0xfe7366e3#32, 0x00880f13#32, 0x41ee0533#32, 0x00a83023#32, 0x00008067#32] :=
  rfl

theorem candidate_cost_exact :
    candidateCostBound = { alu := { linNum := 2, linDen := 1, logMul := 0, quadMul := 0, constVal := 5 }, mem := { linNum := 2, linDen := 1, logMul := 0, quadMul := 0, constVal := 2 }, branch := { linNum := 2, linDen := 1, logMul := 0, quadMul := 0, constVal := 2 }, mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } } :=
  rfl

section BytesFilterProof

private abbrev targetPure : ExtPureSpec :=
  { name := "bytes_filter"
    params := [], structs := [], enums := [], defs := [], vocabs := []
    inputs := [⟨"data", (.bytes 1 1024)⟩, ⟨"threshold", .u8⟩]
    outputs := [⟨"out", (.bytes 0 1024)⟩]
    entropies := [], requires := []
    ensures :=
      [ (.binOp .eq (.len (.var "out"))
          (.countRange "i" (.u64Lit 0#64) (.len (.var "data"))
            (.binOp .ge (.index (.var "data") (.var "i")) (.var "threshold"))))
      , (.forallRange "k" (.u64Lit 0#64) (.len (.var "out"))
          (.binOp .ge (.index (.var "out") (.var "k")) (.var "threshold")))
      , (.forallRange "k" (.u64Lit 0#64) (.len (.var "out"))
          (.existsRange "i" (.u64Lit 0#64) (.len (.var "data"))
            (.binOp .and
              (.binOp .and
                (.binOp .ge (.index (.var "data") (.var "i")) (.var "threshold"))
                (.binOp .eq (.index (.var "out") (.var "k")) (.index (.var "data") (.var "i"))))
              (.binOp .eq
                (.countRange "j" (.u64Lit 0#64) (.var "i")
                  (.binOp .ge (.index (.var "data") (.var "j")) (.var "threshold")))
                (.var "k"))))) ]
    tie := .any, hypers := [] }

private abbrev targetSpec : ExtSpec := .pure targetPure

private abbrev targetDeploy : DeployBudgetExtSpec :=
  { stepBudget := { linNum := 16, linDen := 1, logMul := 0, quadMul := 0, constVal := 32 }
    maxEffects := 0, streamWithinSteps := none, encodeStepBudget := none, decodeStepBudget := none
    expectedStepsNum := none, expectedStepsDen := none, expectedStepBudget := none }

/-! ## Flat Single-Constructor Opaque Step Combinators -/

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
    (hrd : rd ≠ .x0) (hstep : step s = some (((s.setReg rd v).setPC pc').addCost c)) :
    StepReg s rd v pc' c :=
  ⟨_, hstep, rfl, by simp, by simp, by simp, fun r => by by_cases h : r = rd <;> simp [h, hrd]⟩

private theorem mk_step_pc {s : MachineState} {pc' : Word} {c : CostVec}
    (hstep : step s = some ((s.setPC pc').addCost c)) : StepPC s pc' c :=
  ⟨_, hstep, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem mk_step_mem {s : MachineState} {m' : Word → BitVec 8} {pc' : Word} {c : CostVec}
    (hstep : step s = some (((s.setMem m').setPC pc').addCost c)) : StepMem s m' pc' c :=
  ⟨_, hstep, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_LBU (s : MachineState) (rd rs1 : Reg) (imm : BitVec 12)
    (h : s.code s.pc = some (encode (.LBU rd rs1 imm)))
    (haddr : isValidAlignedAddr (s.getReg rs1 + BitVec.signExtend 64 imm) 1 = true) :
    step s = some (((s.setReg rd (BitVec.zeroExtend 64 (readByte s.mem (s.getReg rs1 + BitVec.signExtend 64 imm)))).setPC (s.pc + 4#64)).addCost { mem := 1 }) := by
  rw [step_encode s (.LBU rd rs1 imm) h trivial]; simp [execInstr, instrCost, haddr]

private theorem step_SB (s : MachineState) (rs1 rs2 : Reg) (imm : BitVec 12)
    (h : s.code s.pc = some (encode (.SB rs1 rs2 imm)))
    (haddr : isValidAlignedAddr (s.getReg rs1 + BitVec.signExtend 64 imm) 1 = true) :
    step s = some (((s.setMem (writeByte s.mem (s.getReg rs1 + BitVec.signExtend 64 imm) (BitVec.setWidth 8 (s.getReg rs2)))).setPC (s.pc + 4#64)).addCost { mem := 1 }) := by
  rw [step_encode s (.SB rs1 rs2 imm) h trivial]; simp [execInstr, instrCost, haddr]

private theorem fetch_at (k : Nat) (i : Instr)
    (hk : candidateWords[k]? = some (encode i)) (hb : 4 * k < 2 ^ 64) :
    loadWords CODE_BASE candidateWords (CODE_BASE + BitVec.ofNat 64 (4 * k)) = some (encode i) := by
  rw [loadWords_at CODE_BASE candidateWords k hb, hk]

private theorem add_zero_imm (x : Word) : x + BitVec.signExtend 64 0#12 = x := by
  apply BitVec.eq_of_toNat_eq
  have h0 : (BitVec.signExtend 64 0#12).toNat = 0 := rfl
  rw [BitVec.toNat_add, h0, Nat.add_zero, Nat.mod_eq_of_lt x.isLt]

private theorem inBase_add_toNat (off : Nat) (hoff : off < 0x10000) :
    (IN_BASE + BitVec.ofNat 64 off).toNat = IN_BASE.toNat + off := by
  have hb : IN_BASE.toNat = 0x40000000 := rfl
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem outBase_add_toNat (off : Nat) (hoff : off < 0xC000) :
    (OUT_BASE + BitVec.ofNat 64 off).toNat = OUT_BASE.toNat + off := by
  have hb : OUT_BASE.toNat = 0x40004000 := rfl
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem inBase_valid_byte (off : Nat) (hoff : off < 0x10000) :
    isValidAlignedAddr (IN_BASE + BitVec.ofNat 64 off) 1 = true := by
  rw [isValidAlignedAddr_eq_true, inBase_add_toNat off hoff]
  have h1 : RAM_BASE.toNat = 0x40000000 := rfl
  have h2 : RAM_END.toNat = 0x40010000 := rfl
  have h3 : IN_BASE.toNat = 0x40000000 := rfl
  omega

private theorem outBase_valid_byte (off : Nat) (hoff : off < 0xC000) :
    isValidAlignedAddr (OUT_BASE + BitVec.ofNat 64 off) 1 = true := by
  rw [isValidAlignedAddr_eq_true, outBase_add_toNat off hoff]
  have h1 : RAM_BASE.toNat = 0x40000000 := rfl
  have h2 : RAM_END.toNat = 0x40010000 := rfl
  have h3 : OUT_BASE.toNat = 0x40004000 := rfl
  omega

private theorem addr_add_1 (base : Word) (k : Nat) (hb : base.toNat + (k + 1) < 2 ^ 64) :
    (base + BitVec.ofNat 64 k) + BitVec.signExtend 64 1#12 = base + BitVec.ofNat 64 (k + 1) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (BitVec.signExtend 64 1#12).toNat = 1 := rfl
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, h1,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem byte_ptr_ult_iff (base : Word) (k n : Nat) (hb : base.toNat + max k n < 2 ^ 64) :
    BitVec.ult (base + BitVec.ofNat 64 k) (base + BitVec.ofNat 64 n) = decide (k < n) := by
  unfold BitVec.ult
  have h1 : (base + BitVec.ofNat 64 k).toNat = base.toNat + k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have h2 : (base + BitVec.ofNat 64 n).toNat = base.toNat + n := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [h1, h2]; by_cases h : k < n <;> simp [h] <;> omega

private theorem writeDword_byte_ne (m : Word → BitVec 8) (a b : Word) (v : Word)
    (hdisj : ∀ k : Nat, k < 8 → b ≠ a + BitVec.ofNat 64 k) :
    writeDword m a v b = m b := by
  have h0 : b ≠ a := by simpa using hdisj 0 (by decide)
  unfold writeDword
  rw [writeByte_ne _ _ _ _ (hdisj 7 (by decide)), writeByte_ne _ _ _ _ (hdisj 6 (by decide)),
      writeByte_ne _ _ _ _ (hdisj 5 (by decide)), writeByte_ne _ _ _ _ (hdisj 4 (by decide)),
      writeByte_ne _ _ _ _ (hdisj 3 (by decide)), writeByte_ne _ _ _ _ (hdisj 2 (by decide)),
      writeByte_ne _ _ _ _ (hdisj 1 (by decide)), writeByte_ne _ _ _ _ h0]

/-! ## Packed Byte-Buffer (`packBytesToU64`) & Reference Filter Lemmas -/

private def filterBytes (bs : Bytes) (thresh : UInt8) : Bytes :=
  bs.filter (fun b => decide (thresh.toNat ≤ b.toNat))

private theorem filterBytes_length_le (bs : Bytes) (thresh : UInt8) :
    (filterBytes bs thresh).length ≤ bs.length := List.length_filter_le _ bs

private theorem filterBytes_take_succ (bs : Bytes) (thresh : UInt8) (k : Nat) (hk : k < bs.length) :
    filterBytes (bs.take (k + 1)) thresh =
      if thresh.toNat ≤ (bs[k]'hk).toNat then
        filterBytes (bs.take k) thresh ++ [bs[k]'hk]
      else
        filterBytes (bs.take k) thresh := by
  unfold filterBytes
  rw [List.take_succ_eq_append_getElem hk, List.filter_append]
  by_cases h : thresh.toNat ≤ (bs[k]'hk).toNat <;> simp [h]

private theorem packChunksLE_length (bs : Bytes) :
    (packChunksLE bs).length = (bs.length + 7) / 8 := by
  match bs with
  | [] => rfl
  | [_] => simp [packChunksLE]
  | [_, _] => simp [packChunksLE]
  | [_, _, _] => simp [packChunksLE]
  | [_, _, _, _] => simp [packChunksLE]
  | [_, _, _, _, _] => simp [packChunksLE]
  | [_, _, _, _, _, _] => simp [packChunksLE]
  | [_, _, _, _, _, _, _] => simp [packChunksLE]
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest =>
    unfold packChunksLE; simp only [List.length_cons, packChunksLE_length rest]; omega

private theorem packWordLE_extract_byte (bs : Bytes) (r : Nat) (hr : r < 8) :
    (packWordLE bs).extractLsb' (8 * r) 8 = (bs.getD r 0).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  unfold packWordLE pack8Nat byteNatAt
  rw [BitVec.toNat_ofNat]
  have h0 := (bs.getD 0 0).toNat_lt; have h1 := (bs.getD 1 0).toNat_lt
  have h2 := (bs.getD 2 0).toNat_lt; have h3 := (bs.getD 3 0).toNat_lt
  have h4 := (bs.getD 4 0).toNat_lt; have h5 := (bs.getD 5 0).toNat_lt
  have h6 := (bs.getD 6 0).toNat_lt; have h7 := (bs.getD 7 0).toNat_lt
  have hlt64 :
      (bs.getD 0 0).toNat + 256 * ((bs.getD 1 0).toNat + 256 * ((bs.getD 2 0).toNat + 256 *
      ((bs.getD 3 0).toNat + 256 * ((bs.getD 4 0).toNat + 256 * ((bs.getD 5 0).toNat + 256 *
      ((bs.getD 6 0).toNat + 256 * (bs.getD 7 0).toNat)))))) < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hlt64]
  match r with
  | 0 => simp only [UInt8.toNat_toBitVec]; omega
  | 1 => simp only [UInt8.toNat_toBitVec]; omega
  | 2 => simp only [UInt8.toNat_toBitVec]; omega
  | 3 => simp only [UInt8.toNat_toBitVec]; omega
  | 4 => simp only [UInt8.toNat_toBitVec]; omega
  | 5 => simp only [UInt8.toNat_toBitVec]; omega
  | 6 => simp only [UInt8.toNat_toBitVec]; omega
  | 7 => simp only [UInt8.toNat_toBitVec]; omega
  | k + 8 => omega

private theorem packChunksLE_getElem?_extract (bs : Bytes) (i : Nat) (hi : i < bs.length) :
    ∃ w, (packChunksLE bs)[i / 8]? = some w ∧
      w.extractLsb' (8 * (i % 8)) 8 = (bs[i]'hi).toBitVec := by
  match bs with
  | [] => simp at hi
  | [b0] =>
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0; exact ⟨packWordLE [b0], rfl, by simpa using packWordLE_extract_byte [b0] 0 (by decide)⟩
  | [b0, b1] =>
    refine ⟨packWordLE [b0, b1], ?_, ?_⟩
    · have hdiv : i / 8 = 0 := by simp at hi; omega
      rw [hdiv]; rfl
    · rw [show i % 8 = i by simp at hi; omega, packWordLE_extract_byte _ i (by simp at hi; omega),
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  | [b0, b1, b2] =>
    refine ⟨packWordLE [b0, b1, b2], ?_, ?_⟩
    · have hdiv : i / 8 = 0 := by simp at hi; omega
      rw [hdiv]; rfl
    · rw [show i % 8 = i by simp at hi; omega, packWordLE_extract_byte _ i (by simp at hi; omega),
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  | [b0, b1, b2, b3] =>
    refine ⟨packWordLE [b0, b1, b2, b3], ?_, ?_⟩
    · have hdiv : i / 8 = 0 := by simp at hi; omega
      rw [hdiv]; rfl
    · rw [show i % 8 = i by simp at hi; omega, packWordLE_extract_byte _ i (by simp at hi; omega),
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  | [b0, b1, b2, b3, b4] =>
    refine ⟨packWordLE [b0, b1, b2, b3, b4], ?_, ?_⟩
    · have hdiv : i / 8 = 0 := by simp at hi; omega
      rw [hdiv]; rfl
    · rw [show i % 8 = i by simp at hi; omega, packWordLE_extract_byte _ i (by simp at hi; omega),
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  | [b0, b1, b2, b3, b4, b5] =>
    refine ⟨packWordLE [b0, b1, b2, b3, b4, b5], ?_, ?_⟩
    · have hdiv : i / 8 = 0 := by simp at hi; omega
      rw [hdiv]; rfl
    · rw [show i % 8 = i by simp at hi; omega, packWordLE_extract_byte _ i (by simp at hi; omega),
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  | [b0, b1, b2, b3, b4, b5, b6] =>
    refine ⟨packWordLE [b0, b1, b2, b3, b4, b5, b6], ?_, ?_⟩
    · have hdiv : i / 8 = 0 := by simp at hi; omega
      rw [hdiv]; rfl
    · rw [show i % 8 = i by simp at hi; omega, packWordLE_extract_byte _ i (by simp at hi; omega),
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
    by_cases hlt8 : i < 8
    · refine ⟨packWordLE [b0, b1, b2, b3, b4, b5, b6, b7], ?_, ?_⟩
      · have hdiv : i / 8 = 0 := by omega
        rw [hdiv]; rfl
      · rw [show i % 8 = i by omega, packWordLE_extract_byte _ i hlt8]
        match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl | k + 8 => omega
    · have hirest : i - 8 < rest.length := by simp at hi; omega
      obtain ⟨w, hw, hext⟩ := packChunksLE_getElem?_extract rest (i - 8) hirest
      refine ⟨w, ?_, ?_⟩
      · rw [show i / 8 = (i - 8) / 8 + 1 by omega]; unfold packChunksLE; simpa using hw
      · rw [show i % 8 = (i - 8) % 8 by omega, hext]
        match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => omega | k + 8 => rfl

private theorem packChunksLE_getElem_eq_packWordLE_drop (bs : Bytes) (c : Nat)
    (hc : c < (packChunksLE bs).length) :
    (packChunksLE bs)[c]'hc = packWordLE (bs.drop (8 * c)) := by
  match bs with
  | [] => simp [packChunksLE] at hc
  | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] =>
    have hc0 : c = 0 := by simp [packChunksLE] at hc; omega
    subst hc0; rfl
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
    cases c with
    | zero => rfl
    | succ c' =>
      have hc' : c' < (packChunksLE rest).length := by simp [packChunksLE] at hc; omega
      have ih := packChunksLE_getElem_eq_packWordLE_drop rest c' hc'
      have hdrop : (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest).drop (8 * (c' + 1)) = rest.drop (8 * c') := by
        rw [show 8 * (c' + 1) = 8 + 8 * c' by omega, ← List.drop_drop]; rfl
      rw [hdrop, ← ih]; rfl

private theorem byteNatAt_drop (bs : Bytes) (off r : Nat) :
    byteNatAt (bs.drop off) r = if h : off + r < bs.length then (bs[off + r]'h).toNat else 0 := by
  unfold byteNatAt; rw [List.getD_eq_getElem?_getD, List.getElem?_drop]
  by_cases h : off + r < bs.length <;> simp [h]

private theorem readByte_initMemWords_packBytesToU64 (bs : Bytes) (hlen : bs.length ≤ 1024)
    (i : Nat) (hi : i < bs.length) :
    readByte (initMemWords IN_BASE (packBytesToU64 bs)) (IN_BASE + BitVec.ofNat 64 (8 + i)) =
      (bs[i]'hi).toBitVec := by
  unfold readByte initMemWords; dsimp only
  have hsub : (IN_BASE + BitVec.ofNat 64 (8 + i) - IN_BASE).toNat = 8 + i := by
    have hb : IN_BASE.toNat = 0x40000000 := rfl
    rw [BitVec.toNat_sub, inBase_add_toNat (8 + i) (by omega)]; omega
  rw [hsub, show (8 + i) / 8 = i / 8 + 1 by omega, show (8 + i) % 8 = i % 8 by omega]
  unfold packBytesToU64; simp only [List.getElem?_cons_succ]
  obtain ⟨w, hw, hext⟩ := packChunksLE_getElem?_extract bs i hi
  rw [hw]; exact hext

private theorem initMemWords_packBytesToU64_outBase_zero (bs : Bytes) (hlen : bs.length ≤ 1024)
    (off : Nat) (hoff : off < 0xC000) :
    initMemWords IN_BASE (packBytesToU64 bs) (OUT_BASE + BitVec.ofNat 64 off) = 0#8 := by
  unfold initMemWords; dsimp only
  have hsub : (OUT_BASE + BitVec.ofNat 64 off - IN_BASE).toNat = 0x4000 + off := by
    have h1 : IN_BASE.toNat = 0x40000000 := rfl
    have h2 : OUT_BASE.toNat = 0x40004000 := rfl
    rw [BitVec.toNat_sub, outBase_add_toNat off hoff]; omega
  rw [hsub]
  have hlenW : (packBytesToU64 bs).length = 1 + (bs.length + 7) / 8 := by
    unfold packBytesToU64; simp [packChunksLE_length]; omega
  rw [List.getElem?_eq_none (by omega)]

private theorem readDword_outBase_chunk_eq_packWordLE (m : Word → BitVec 8) (out : Bytes)
    (hlen : out.length ≤ 1024)
    (hbytes : ∀ j (hj : j < out.length), m (OUT_BASE + BitVec.ofNat 64 (8 + j)) = (out[j]'hj).toBitVec)
    (hpad : ∀ j, out.length ≤ j → j < 1032 → m (OUT_BASE + BitVec.ofNat 64 (8 + j)) = 0#8)
    (c : Nat) (hc : c < (packChunksLE out).length) :
    readDword m (OUT_BASE + BitVec.ofNat 64 (8 * (c + 1))) = (packChunksLE out)[c]'hc := by
  rw [packChunksLE_getElem_eq_packWordLE_drop out c hc]
  have hclen : (packChunksLE out).length = (out.length + 7) / 8 := packChunksLE_length out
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
    simpa using hslot 0 (by decide)
  unfold readDword packWordLE pack8Nat
  rw [s0, hslot 1 (by decide), hslot 2 (by decide), hslot 3 (by decide),
      hslot 4 (by decide), hslot 5 (by decide), hslot 6 (by decide), hslot 7 (by decide)]
  congr 1; omega

private theorem outBase_chunks_eq_packChunksLE (m : Word → BitVec 8) (out : Bytes)
    (hlen : out.length ≤ 1024)
    (hbytes : ∀ j (hj : j < out.length), m (OUT_BASE + BitVec.ofNat 64 (8 + j)) = (out[j]'hj).toBitVec)
    (hpad : ∀ j, out.length ≤ j → j < 1032 → m (OUT_BASE + BitVec.ofNat 64 (8 + j)) = 0#8) :
    (List.range ((out.length + 7) / 8)).map
      (fun k => readDword m (OUT_BASE + BitVec.ofNat 64 (8 * (0 + 1 + k)))) =
      packChunksLE out := by
  apply List.ext_getElem
  · simp [packChunksLE_length]
  · intro c h1 h2
    simp only [List.getElem_map, List.getElem_range]
    rw [show 0 + 1 + c = c + 1 by omega]
    exact readDword_outBase_chunk_eq_packWordLE m out hlen hbytes hpad c h2

private theorem in_out_byte_ne (i j : Nat) (hi : i < 1024) (hj : j < 1032) :
    IN_BASE + BitVec.ofNat 64 (8 + i) ≠ OUT_BASE + BitVec.ofNat 64 (8 + j) := by
  intro heq; have hnat := congrArg BitVec.toNat heq
  rw [inBase_add_toNat (8 + i) (by omega), outBase_add_toNat (8 + j) (by omega)] at hnat
  have h1 : IN_BASE.toNat = 0x40000000 := rfl; have h2 : OUT_BASE.toNat = 0x40004000 := rfl
  omega

private theorem out_byte_ne_of_ne (j1 j2 : Nat) (h1 : j1 < 1032) (h2 : j2 < 1032) (hne : j1 ≠ j2) :
    OUT_BASE + BitVec.ofNat 64 (8 + j1) ≠ OUT_BASE + BitVec.ofNat 64 (8 + j2) := by
  intro heq; have hnat := congrArg BitVec.toNat heq
  rw [outBase_add_toNat (8 + j1) (by omega), outBase_add_toNat (8 + j2) (by omega)] at hnat
  omega

private theorem out_byte_ge8_ne_hdr (j k : Nat) (hj : j < 1032) (hk : k < 8) :
    OUT_BASE + BitVec.ofNat 64 (8 + j) ≠ OUT_BASE + BitVec.ofNat 64 k := by
  intro heq; have hnat := congrArg BitVec.toNat heq
  rw [outBase_add_toNat (8 + j) (by omega), outBase_add_toNat k (by omega)] at hnat
  omega

private theorem zext_byte_ult_iff (b : UInt8) (t : Nat) (ht : t < 256) :
    BitVec.ult (BitVec.zeroExtend 64 b.toBitVec) (BitVec.ofNat 64 t) = decide (b.toNat < t) := by
  unfold BitVec.ult
  have hb : (BitVec.zeroExtend 64 b.toBitVec).toNat = b.toNat := by
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, UInt8.toNat_toBitVec]
    have := b.toNat_lt; omega
  have ht' : (BitVec.ofNat 64 t).toNat = t := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  rw [hb, ht']

/-! ## RV64IM Symbolic Execution under Exact `initExtPureState` / `decodeExtPureOut` -/

private theorem bytesFilter_rv64_exec (data : Bytes) (hmin : 1 ≤ data.length) (hmax : data.length ≤ 1024)
    (tNat : Nat) (ht : tNat < 256) :
    let thresh : UInt8 := UInt8.ofNat tNat
    let expected := filterBytes data thresh
    ∃ steps s',
      stepN steps (initExtPureState targetPure candidateWords [.bytes data, .u8 tNat] none) = some s' ∧
      s'.pc = HALT_ADDR ∧
      s'.cost.le (candidateCostBound.eval data.length) ∧
      decodeExtPureOut targetPure s' = some [.bytes expected] := by
  intro thresh expected
  have hthNat : thresh.toNat = tNat := by
    dsimp only [thresh]; rw [UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt ht
  have hcode0  := fetch_at 0  (.LD   .x5  .x10 0#12)  (by decide) (by decide)
  have hcode1  := fetch_at 1  (.ADDI .x6  .x10 8#12)  (by decide) (by decide)
  have hcode2  := fetch_at 2  (.ADD  .x7  .x6  .x5)   (by decide) (by decide)
  have hcode3  := fetch_at 3  (.ADDI .x28 .x16 8#12)  (by decide) (by decide)
  have hcode4  := fetch_at 4  (.BGEU .x6  .x7  28#13) (by decide) (by decide)
  have hcode5  := fetch_at 5  (.LBU  .x29 .x6  0#12)  (by decide) (by decide)
  have hcode6  := fetch_at 6  (.BLTU .x29 .x12 12#13) (by decide) (by decide)
  have hcode7  := fetch_at 7  (.SB   .x28 .x29 0#12)  (by decide) (by decide)
  have hcode8  := fetch_at 8  (.ADDI .x28 .x28 1#12)  (by decide) (by decide)
  have hcode9  := fetch_at 9  (.ADDI .x6  .x6  1#12)  (by decide) (by decide)
  have hcode10 := fetch_at 10 (.BLTU .x6  .x7  (BitVec.ofNat 13 (8192 - 20))) (by decide) (by decide)
  have hcode11 := fetch_at 11 (.ADDI .x30 .x16 8#12)  (by decide) (by decide)
  have hcode12 := fetch_at 12 (.SUB  .x10 .x28 .x30)  (by decide) (by decide)
  have hcode13 := fetch_at 13 (.SD   .x16 .x10 0#12)  (by decide) (by decide)
  have hcode14 := fetch_at 14 (.JALR .x0  .x1  0#12)  (by decide) (by decide)
  -- Epilogue at idx 11 (PC = CODE_BASE + 44)
  have hepi : ∀ (s : MachineState),
      s.code = loadWords CODE_BASE candidateWords →
      s.pc = CODE_BASE + 44#64 →
      s.getReg .x1 = HALT_ADDR →
      s.getReg .x16 = OUT_BASE →
      s.getReg .x28 = OUT_BASE + BitVec.ofNat 64 (8 + expected.length) →
      (∀ j (hj : j < expected.length), s.mem (OUT_BASE + BitVec.ofNat 64 (8 + j)) = (expected[j]'hj).toBitVec) →
      (∀ j, expected.length ≤ j → j < 1032 → s.mem (OUT_BASE + BitVec.ofNat 64 (8 + j)) = 0#8) →
      ∃ s', stepN 4 s = some s' ∧ s'.pc = HALT_ADDR ∧
        s'.cost = s.cost + { alu := 2, mem := 1, branch := 1, mulDiv := 0 } ∧
        decodeExtPureOut targetPure s' = some [.bytes expected] := by
    intro s hsc hpc hx1 hx16 hx28 hbytes hpad
    have hexpLe : expected.length ≤ 1024 := Nat.le_trans (filterBytes_length_le data thresh) hmax
    obtain ⟨s1, hs1, hp1', hc1', hm1', hco1, hr1⟩ :=
      mk_step_reg (by decide) (step_ADDI s .x30 .x16 8#12 (by rw [hsc, hpc]; exact hcode11))
    have hp1 : s1.pc = CODE_BASE + 48#64 := by rw [hp1', hpc]; rfl
    have hc1 : s1.code = loadWords CODE_BASE candidateWords := by rw [hc1', hsc]
    obtain ⟨s2, hs2, hp2', hc2', hm2', hco2, hr2⟩ :=
      mk_step_reg (by decide) (step_SUB s1 .x10 .x28 .x30 (by rw [hc1, hp1]; exact hcode12))
    have hp2 : s2.pc = CODE_BASE + 52#64 := by rw [hp2', hp1]; rfl
    have hc2 : s2.code = loadWords CODE_BASE candidateWords := by rw [hc2', hc1]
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
    have hc3 : s3.code = loadWords CODE_BASE candidateWords := by rw [hc3', hc2]
    have hx1_3 : s3.getReg .x1 = HALT_ADDR := by simp [hr3, hr2, hr1, hx1]
    have hs4r := step_JALR s3 .x0 .x1 0#12 (by rw [hc3, hp3]; exact hcode14) (by rw [hx1_3]; rfl)
    simp only [MachineState.setReg_x0] at hs4r
    obtain ⟨s4, hs4, hp4', _, hm4', hco4, _⟩ := mk_step_pc hs4r
    have hmEq : s4.mem = writeDword s.mem OUT_BASE (BitVec.ofNat 64 expected.length) := by
      rw [hm4', hm3', hm2', hm1', hx16_2, add_zero_imm, hx10_2]
    refine ⟨s4,
      by rw [stepN_cons 3 s s1 hs1, stepN_cons 2 s1 s2 hs2, stepN_cons 1 s2 s3 hs3, stepN_cons 0 s3 s4 hs4, stepN_zero],
      by rw [hp4', hx1_3]; rfl,
      by rw [hco4, hco3, hco2, hco1, CostVec.add_assoc, CostVec.add_assoc, CostVec.add_assoc]; rfl, ?_⟩
    -- Prove `decodeExtPureOut targetPure s4 = some [.bytes expected]`
    have hlenW : readDword s4.mem (OUT_BASE + BitVec.ofNat 64 (8 * 0)) = BitVec.ofNat 64 expected.length := by
      rw [hmEq]; simp [readDword_writeDword_same]
    have hlenNat : (BitVec.ofNat 64 expected.length).toNat = expected.length := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    have hbytes4 : ∀ j (hj : j < expected.length),
        s4.mem (OUT_BASE + BitVec.ofNat 64 (8 + j)) = (expected[j]'hj).toBitVec := by
      intro j hj; rw [hmEq, writeDword_byte_ne s.mem OUT_BASE _ _ (fun k hk => out_byte_ge8_ne_hdr j k (by omega) hk)]
      exact hbytes j hj
    have hpad4 : ∀ j, expected.length ≤ j → j < 1032 →
        s4.mem (OUT_BASE + BitVec.ofNat 64 (8 + j)) = 0#8 := by
      intro j hge hlt; rw [hmEq, writeDword_byte_ne s.mem OUT_BASE _ _ (fun k hk => out_byte_ge8_ne_hdr j k hlt hk)]
      exact hpad j hge hlt
    have hchunks := outBase_chunks_eq_packChunksLE s4.mem expected hexpLe hbytes4 hpad4
    have hrt : unpackU64ToBytes (BitVec.ofNat 64 expected.length :: packChunksLE expected) = expected := by
      simpa [packBytesToU64] using unpackU64ToBytes_packBytesToU64 expected (by omega)
    have hchunksBound : 0 + 1 + (expected.length + 7) / 8 ≤ EXT_OUT_MAX_WORDS := by
      unfold EXT_OUT_MAX_WORDS; omega
    unfold decodeExtPureOut targetPure
    dsimp only [isExtSingleScalarType, EXT_TYPE_FUEL, decodeExtValFromMemAux]
    rw [hlenW, hlenNat]
    simp only [Bool.false_eq_true, ↓reduceIte, hchunks, hrt, beq_self_eq_true,
               Nat.zero_le, hexpLe, hchunksBound, decide_true, Bool.and_self]
    rfl
  -- Loop induction over remaining input bytes `rem = data.length - k`
  have hloop : ∀ (rem : Nat) (s : MachineState) (k : Nat),
      k + rem = data.length → 1 ≤ rem →
      s.code = loadWords CODE_BASE candidateWords →
      s.pc = CODE_BASE + 20#64 →
      s.getReg .x1 = HALT_ADDR →
      s.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 + k) →
      s.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 + data.length) →
      s.getReg .x12 = BitVec.ofNat 64 tNat →
      s.getReg .x16 = OUT_BASE →
      s.getReg .x28 = OUT_BASE + BitVec.ofNat 64 (8 + (filterBytes (data.take k) thresh).length) →
      (∀ i (hi : i < data.length), s.mem (IN_BASE + BitVec.ofNat 64 (8 + i)) = (data[i]'hi).toBitVec) →
      (∀ j (hj : j < (filterBytes (data.take k) thresh).length),
        s.mem (OUT_BASE + BitVec.ofNat 64 (8 + j)) = ((filterBytes (data.take k) thresh)[j]'hj).toBitVec) →
      (∀ j, (filterBytes (data.take k) thresh).length ≤ j → j < 1032 →
        s.mem (OUT_BASE + BitVec.ofNat 64 (8 + j)) = 0#8) →
      ∃ steps s', stepN steps s = some s' ∧
        s'.pc = CODE_BASE + 44#64 ∧
        s'.code = loadWords CODE_BASE candidateWords ∧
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
      have hlbuAddr : isValidAlignedAddr (s.getReg .x6 + BitVec.signExtend 64 0#12) 1 = true := by
        rw [hx6, add_zero_imm]; exact inBase_valid_byte (8 + k) (by omega)
      obtain ⟨s1, hs1, hp1', hc1', hm1', hco1, hr1⟩ :=
        mk_step_reg (by decide) (step_LBU s .x29 .x6 0#12 (by rw [hsc, hpc]; exact hcode5) hlbuAddr)
      have hp1 : s1.pc = CODE_BASE + 24#64 := by rw [hp1', hpc]; rfl
      have hc1 : s1.code = loadWords CODE_BASE candidateWords := by rw [hc1', hsc]
      have hx29 : s1.getReg .x29 = BitVec.zeroExtend 64 (data[k]'hkLt).toBitVec := by
        rw [hr1]; simp only [↓reduceIte, hx6, add_zero_imm, readByte]
        exact congrArg (BitVec.zeroExtend 64) (hin k hkLt)
      have hx12_1 : s1.getReg .x12 = BitVec.ofNat 64 tNat := by simp [hr1, hx12]
      have hs2raw := step_BLTU s1 .x29 .x12 12#13 (by rw [hc1, hp1]; exact hcode6) (by decide)
        (fun _ => by rw [hp1]; rfl)
      have hult : BitVec.ult (s1.getReg .x29) (s1.getReg .x12) = decide ((data[k]'hkLt).toNat < tNat) := by
        rw [hx29, hx12_1]; exact zext_byte_ult_iff (data[k]'hkLt) tNat ht
      have hnextOut : filterBytes (data.take (k + 1)) thresh =
          if tNat ≤ (data[k]'hkLt).toNat then curOut ++ [data[k]'hkLt] else curOut := by
        rw [← hthNat]; exact filterBytes_take_succ data thresh k hkLt
      have hjoin : ∃ stM sM,
          stepN stM s = some sM ∧ sM.pc = CODE_BASE + 36#64 ∧
          sM.code = loadWords CODE_BASE candidateWords ∧
          sM.getReg .x1 = HALT_ADDR ∧ sM.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 + k) ∧
          sM.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 + data.length) ∧
          sM.getReg .x12 = BitVec.ofNat 64 tNat ∧ sM.getReg .x16 = OUT_BASE ∧
          sM.getReg .x28 = OUT_BASE + BitVec.ofNat 64 (8 + (filterBytes (data.take (k + 1)) thresh).length) ∧
          sM.cost.le (s.cost + { alu := 1, mem := 2, branch := 1, mulDiv := 0 }) ∧
          (∀ i (hi : i < data.length), sM.mem (IN_BASE + BitVec.ofNat 64 (8 + i)) = (data[i]'hi).toBitVec) ∧
          (∀ j (hj : j < (filterBytes (data.take (k + 1)) thresh).length),
            sM.mem (OUT_BASE + BitVec.ofNat 64 (8 + j)) = ((filterBytes (data.take (k + 1)) thresh)[j]'hj).toBitVec) ∧
          (∀ j, (filterBytes (data.take (k + 1)) thresh).length ≤ j → j < 1032 →
            sM.mem (OUT_BASE + BitVec.ofNat 64 (8 + j)) = 0#8) := by
        by_cases hltB : (data[k]'hkLt).toNat < tNat
        · have hnotge : ¬ (tNat ≤ (data[k]'hkLt).toNat) := by omega
          rw [hnextOut]; simp only [hnotge, ↓reduceIte]
          rw [hult, decide_eq_true hltB] at hs2raw; simp only [↓reduceIte] at hs2raw
          obtain ⟨s2, hs2, hp2', hc2', hm2', hco2, hr2⟩ := mk_step_pc hs2raw
          refine ⟨2, s2, by rw [stepN_cons 1 s s1 hs1, stepN_cons 0 s1 s2 hs2, stepN_zero],
            by rw [hp2', hp1]; rfl, by rw [hc2', hc1],
            by simp [hr2, hr1, hx1], by simp [hr2, hr1, hx6], by simp [hr2, hr1, hx7],
            by simp [hr2, hr1, hx12], by simp [hr2, hr1, hx16], by simp [hr2, hr1, hx28, curOut],
            by rw [hco2, hco1]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
            by rw [hm2', hm1']; exact hin, by rw [hm2', hm1']; exact hout, by rw [hm2', hm1']; exact hpad⟩
        · have hge : tNat ≤ (data[k]'hkLt).toNat := by omega
          rw [hnextOut]; simp only [hge, ↓reduceIte]
          rw [hult, decide_eq_false hltB] at hs2raw; simp only [Bool.false_eq_true, ↓reduceIte] at hs2raw
          obtain ⟨s2, hs2, hp2', hc2', hm2', hco2, hr2⟩ := mk_step_pc hs2raw
          have hp2 : s2.pc = CODE_BASE + 28#64 := by rw [hp2', hp1]; rfl
          have hc2 : s2.code = loadWords CODE_BASE candidateWords := by rw [hc2', hc1]
          have hx28_2 : s2.getReg .x28 = OUT_BASE + BitVec.ofNat 64 (8 + curOut.length) := by simp [hr2, hr1, hx28, curOut]
          have hx29_2 : s2.getReg .x29 = BitVec.zeroExtend 64 (data[k]'hkLt).toBitVec := by rw [hr2, hx29]
          have hsbAddr : isValidAlignedAddr (s2.getReg .x28 + BitVec.signExtend 64 0#12) 1 = true := by
            rw [hx28_2, add_zero_imm]; exact outBase_valid_byte (8 + curOut.length) (by omega)
          obtain ⟨s3, hs3, hp3', hc3', hm3', hco3, hr3⟩ :=
            mk_step_mem (step_SB s2 .x28 .x29 0#12 (by rw [hc2, hp2]; exact hcode7) hsbAddr)
          have hp3 : s3.pc = CODE_BASE + 32#64 := by rw [hp3', hp2]; rfl
          have hc3 : s3.code = loadWords CODE_BASE candidateWords := by rw [hc3', hc2]
          obtain ⟨s4, hs4, hp4', hc4', hm4', hco4, hr4⟩ :=
            mk_step_reg (by decide) (step_ADDI s3 .x28 .x28 1#12 (by rw [hc3, hp3]; exact hcode8))
          have hbyteVal : BitVec.setWidth 8 (s2.getReg .x29) = (data[k]'hkLt).toBitVec := by
            rw [hx29_2]; apply BitVec.eq_of_toNat_eq
            have hlt := (data[k]'hkLt).toNat_lt
            simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, UInt8.toNat_toBitVec]; omega
          have hm4Eq : s4.mem = writeByte s.mem (OUT_BASE + BitVec.ofNat 64 (8 + curOut.length)) (data[k]'hkLt).toBitVec := by
            rw [hm4', hm3', hm2', hm1', hx28_2, add_zero_imm, hbyteVal]
          have hx28_4 : s4.getReg .x28 = OUT_BASE + BitVec.ofNat 64 (8 + (curOut ++ [data[k]'hkLt]).length) := by
            rw [hr4]; simp only [↓reduceIte, hr3, hx28_2]
            rw [show 8 + (curOut ++ [data[k]'hkLt]).length = (8 + curOut.length) + 1 by simp; omega]
            exact addr_add_1 OUT_BASE (8 + curOut.length) (by have : OUT_BASE.toNat = 0x40004000 := rfl; omega)
          refine ⟨4, s4,
            by rw [stepN_cons 3 s s1 hs1, stepN_cons 2 s1 s2 hs2, stepN_cons 1 s2 s3 hs3, stepN_cons 0 s3 s4 hs4, stepN_zero],
            by rw [hp4', hp3]; rfl, by rw [hc4', hc3],
            by simp [hr4, hr3, hr2, hr1, hx1], by simp [hr4, hr3, hr2, hr1, hx6],
            by simp [hr4, hr3, hr2, hr1, hx7], by simp [hr4, hr3, hr2, hr1, hx12],
            by simp [hr4, hr3, hr2, hr1, hx16], hx28_4,
            by rw [hco4, hco3, hco2, hco1]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
            ?_, ?_, ?_⟩
          · intro i hi; rw [hm4Eq, writeByte_ne _ _ _ _ (in_out_byte_ne i curOut.length (by omega) (by omega))]; exact hin i hi
          · intro j hj; rw [hm4Eq]
            by_cases hjlt : j < curOut.length
            · rw [writeByte_ne _ _ _ _ (out_byte_ne_of_ne j curOut.length (by omega) (by omega) (by omega)),
                  hout j hjlt, List.getElem_append_left hjlt]
            · have hjeq : j = curOut.length := by simp at hj; omega
              subst hjeq; rw [writeByte_same]; simp
          · intro j hgeJ hltJ; rw [hm4Eq]
            rw [writeByte_ne _ _ _ _ (out_byte_ne_of_ne j curOut.length hltJ (by omega) (by simp at hgeJ; omega))]
            exact hpad j (by dsimp only [curOut] at hgeJ; simp at hgeJ; omega) hltJ
      obtain ⟨stM, sM, hrM, hpM, hcM, hx1M, hx6M, hx7M, hx12M, hx16M, hx28M, hcoM, hinM, houtM, hpadM⟩ := hjoin
      obtain ⟨sInc, hsInc, hpInc', hcInc', hmInc', hcoInc, hrInc⟩ :=
        mk_step_reg (by decide) (step_ADDI sM .x6 .x6 1#12 (by rw [hcM, hpM]; exact hcode9))
      have hpInc : sInc.pc = CODE_BASE + 40#64 := by rw [hpInc', hpM]; rfl
      have hcInc : sInc.code = loadWords CODE_BASE candidateWords := by rw [hcInc', hcM]
      have hx6Inc : sInc.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 + (k + 1)) := by
        rw [hrInc]; simp only [↓reduceIte, hx6M]
        rw [show 8 + (k + 1) = (8 + k) + 1 by omega]
        exact addr_add_1 IN_BASE (8 + k) (by have : IN_BASE.toNat = 0x40000000 := rfl; omega)
      have hx7Inc : sInc.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 + data.length) := by simp [hrInc, hx7M]
      obtain ⟨sBr, hsBr, hpBr', hcBr', hmBr', hcoBr, hrBr⟩ := mk_step_pc
        (step_BLTU sInc .x6 .x7 (BitVec.ofNat 13 (8192 - 20)) (by rw [hcInc, hpInc]; exact hcode10)
          (by decide) (fun _ => by rw [hpInc]; rfl))
      have hbrUlt : BitVec.ult (sInc.getReg .x6) (sInc.getReg .x7) = decide (k + 1 < data.length) := by
        rw [hx6Inc, hx7Inc]
        have h := byte_ptr_ult_iff IN_BASE (8 + (k + 1)) (8 + data.length) (by have : IN_BASE.toNat = 0x40000000 := rfl; omega)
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
            (by simp [hrBr, hrInc, hx1M]) (by rw [hrBr, hx6Inc]) (by rw [hrBr, hx7Inc])
            (by simp [hrBr, hrInc, hx12M]) (by simp [hrBr, hrInc, hx16M]) (by simp [hrBr, hrInc, hx28M])
            (by rw [hmBr', hmInc']; exact hinM) (by rw [hmBr', hmInc']; exact houtM)
            (by rw [hmBr', hmInc']; exact hpadM)
        refine ⟨(stM + 2) + stRest, sEnd, stepN_trans hrunIter hrRest,
          hpEnd, hcEnd, hx1End, hx16End, hx28End, ?_, houtEnd, hpadEnd⟩
        obtain ⟨ha1, hm1, hb1, hd1⟩ := hcostIter; obtain ⟨ha2, hm2, hb2, hd2⟩ := hcoEnd
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
          simp only [CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv,
                     Nat.mul_add, Nat.mul_one] at ha1 hm1 hb1 hd1 ha2 hm2 hb2 hd2 ⊢ <;> omega
  -- Prologue (idx 0..4) directly on `initExtPureState`
  let s0 := initExtPureState targetPure candidateWords [.bytes data, .u8 tNat] none
  have hs0Enc : extPureEncodeInputs targetPure [.bytes data, .u8 tNat] =
      (packBytesToU64 data, [BitVec.ofNat 64 data.length, BitVec.ofNat 64 tNat]) := by
    change (packBytesToU64 data ++ [], [BitVec.ofNat 64 data.length, BitVec.ofNat 64 tNat]) = _
    simp
  have hs0Mem : s0.mem = initMemWords IN_BASE (packBytesToU64 data) := by
    change initMemWords IN_BASE (extPureEncodeInputs targetPure [.bytes data, .u8 tNat]).1 = _
    rw [hs0Enc]
  have hs0Code : s0.code = loadWords CODE_BASE candidateWords := rfl
  have hs0Pc : s0.pc = CODE_BASE := rfl
  have hs0Cost : s0.cost = CostVec.zero := rfl
  have hs0x1 : s0.getReg .x1 = HALT_ADDR := rfl
  have hs0x10 : s0.getReg .x10 = IN_BASE := rfl
  have hs0x12 : s0.getReg .x12 = BitVec.ofNat 64 tNat := by
    change (extPureEncodeInputs targetPure [.bytes data, .u8 tNat]).2.getD 1 0#64 = _
    rw [hs0Enc]; rfl
  have hs0x16 : s0.getReg .x16 = OUT_BASE := rfl
  have hpackLen : (packBytesToU64 data).length ≤ MAX_ARRAY_LEN := by
    unfold packBytesToU64 MAX_ARRAY_LEN; simp [packChunksLE_length]; omega
  obtain ⟨p1, hp0, hp1', hc1', hm1', hco1, hr1⟩ := mk_step_reg (by decide)
    (step_LD s0 .x5 .x10 0#12 (by rw [hs0Code, hs0Pc]; exact hcode0)
      (by rw [hs0x10, add_zero_imm]; exact inBase_valid_dword 0 (by unfold MAX_ARRAY_LEN; decide)))
  have hp1 : p1.pc = CODE_BASE + 4#64 := by rw [hp1', hs0Pc]
  have hc1 : p1.code = loadWords CODE_BASE candidateWords := by rw [hc1', hs0Code]
  have hx5_1 : p1.getReg .x5 = BitVec.ofNat 64 data.length := by
    rw [hr1]; simp only [↓reduceIte, hs0x10, add_zero_imm, hs0Mem]
    have hr := readDword_initPureMem (packBytesToU64 data) 0 (by unfold packBytesToU64; simp) hpackLen
    simpa [packBytesToU64] using hr
  obtain ⟨p2, hp1s, hp2', hc2', hm2', hco2, hr2⟩ :=
    mk_step_reg (by decide) (step_ADDI p1 .x6 .x10 8#12 (by rw [hc1, hp1]; exact hcode1))
  have hp2 : p2.pc = CODE_BASE + 8#64 := by rw [hp2', hp1]; rfl
  have hc2 : p2.code = loadWords CODE_BASE candidateWords := by rw [hc2', hc1]
  have hx6_2 : p2.getReg .x6 = IN_BASE + BitVec.ofNat 64 8 := by
    rw [hr2]; simp only [↓reduceIte, hr1, hs0x10]; rfl
  obtain ⟨p3, hp2s, hp3', hc3', hm3', hco3, hr3⟩ :=
    mk_step_reg (by decide) (step_ADD p2 .x7 .x6 .x5 (by rw [hc2, hp2]; exact hcode2))
  have hp3 : p3.pc = CODE_BASE + 12#64 := by rw [hp3', hp2]; rfl
  have hc3 : p3.code = loadWords CODE_BASE candidateWords := by rw [hc3', hc2]
  have hx7_3 : p3.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 + data.length) := by
    rw [hr3]; simp only [↓reduceIte, hx6_2]; rw [hr2]; simp only [reduceCtorEq, ↓reduceIte, hx5_1]
    apply BitVec.eq_of_toNat_eq; have hb : IN_BASE.toNat = 0x40000000 := rfl
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
    omega
  obtain ⟨p4, hp3s, hp4', hc4', hm4', hco4, hr4⟩ :=
    mk_step_reg (by decide) (step_ADDI p3 .x28 .x16 8#12 (by rw [hc3, hp3]; exact hcode3))
  have hp4 : p4.pc = CODE_BASE + 16#64 := by rw [hp4', hp3]; rfl
  have hc4 : p4.code = loadWords CODE_BASE candidateWords := by rw [hc4', hc3]
  have hx28_4 : p4.getReg .x28 = OUT_BASE + BitVec.ofNat 64 8 := by
    rw [hr4]; simp only [↓reduceIte, hr3, hr2, hr1, hs0x16]; rfl
  obtain ⟨p5, hp4s, hp5', hc5', hm5', hco5, hr5⟩ := mk_step_pc
    (step_BGEU p4 .x6 .x7 28#13 (by rw [hc4, hp4]; exact hcode4) (by decide) (fun _ => by rw [hp4]; rfl))
  have hproRun : stepN 5 s0 = some p5 := by
    rw [stepN_cons 4 s0 p1 hp0, stepN_cons 3 p1 p2 hp1s, stepN_cons 2 p2 p3 hp2s,
        stepN_cons 1 p3 p4 hp3s, stepN_cons 0 p4 p5 hp4s, stepN_zero]
  have hproMem : p5.mem = initMemWords IN_BASE (packBytesToU64 data) := by
    rw [hm5', hm4', hm3', hm2', hm1', hs0Mem]
  have hproCost : p5.cost = { alu := 3, mem := 1, branch := 1, mulDiv := 0 } := by
    rw [hco5, hco4, hco3, hco2, hco1, hs0Cost]; rfl
  have hproUlt : BitVec.ult (p4.getReg .x6) (p4.getReg .x7) = true := by
    have h6 : p4.getReg .x6 = IN_BASE + BitVec.ofNat 64 8 := by simp [hr4, hr3, hx6_2]
    have h7 : p4.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 + data.length) := by simp [hr4, hx7_3]
    rw [h6, h7, byte_ptr_ult_iff IN_BASE 8 (8 + data.length) (by have : IN_BASE.toNat = 0x40000000 := rfl; omega)]
    exact decide_eq_true (by omega)
  have hpc5 : p5.pc = CODE_BASE + 20#64 := by rw [hp5', hproUlt]; simp [hp4]; rfl
  obtain ⟨stL, sMid, hrL, hpMid, hcMid, hx1Mid, hx16Mid, hx28Mid, hcoMid, houtMid, hpadMid⟩ :=
    hloop data.length p5 0 (by omega) hmin
      (by rw [hc5', hc4]) hpc5
      (by simp [hr5, hr4, hr3, hr2, hr1, hs0x1])
      (by simp [hr5, hr4, hr3, hx6_2])
      (by simp [hr5, hr4, hx7_3])
      (by simp [hr5, hr4, hr3, hr2, hr1, hs0x12])
      (by simp [hr5, hr4, hr3, hr2, hr1, hs0x16])
      (by simp [hr5, hx28_4, filterBytes])
      (fun i hi => by rw [hproMem]; exact readByte_initMemWords_packBytesToU64 data hmax i hi)
      (fun j hj => by simp [filterBytes] at hj)
      (fun j _ hlt => by rw [hproMem]; exact initMemWords_packBytesToU64_outBase_zero data hmax (8 + j) (by omega))
  obtain ⟨sFin, hrEpi, hpFin, hcoFin, hdecFin⟩ :=
    hepi sMid hcMid hpMid hx1Mid hx16Mid hx28Mid houtMid hpadMid
  refine ⟨(5 + stL) + 4, sFin, stepN_trans (stepN_trans hproRun hrL) hrEpi, hpFin, ?_, hdecFin⟩
  rw [hcoFin]
  obtain ⟨ha, hm, hb, hd⟩ := hcoMid
  rw [hproCost] at ha hm hb hd
  have h10 : (1 == 0) = false := rfl
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [candidateCostBound, CostBound.eval, AxisBound.eval, ceilDiv, h10,
               Bool.false_eq_true, ↓reduceIte,
               CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv] at ha hm hb hd ⊢ <;>
    omega

/-! ## Connecting `evalExtExpr` / `evalExtPred` on `targetPure.ensures` to `filterBytes` -/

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
    · have hcons : filterBytes (b :: rest) thresh = b :: filterBytes rest thresh := by simp [filterBytes, hb]
      cases k with
      | zero => exact ⟨0, by simp, hb, by simp [hcons], by simp [filterBytes]⟩
      | succ k' =>
        have hk' : k' < (filterBytes rest thresh).length := by rw [hcons] at hk; simp at hk; omega
        obtain ⟨i, hi, hge, heq, hpref⟩ := ih k' hk'
        refine ⟨i + 1, by simp; omega, hge, by simp [hcons, heq], ?_⟩
        simp [filterBytes, hb] at hpref ⊢; exact hpref
    · have hskip : filterBytes (b :: rest) thresh = filterBytes rest thresh := by simp [filterBytes, hb]
      have hk' : k < (filterBytes rest thresh).length := by rw [← hskip]; exact hk
      obtain ⟨i, hi, hge, heq, hpref⟩ := ih k hk'
      refine ⟨i + 1, by simp; omega, hge, by simp [hskip, heq], ?_⟩
      simp [filterBytes, hb] at hpref ⊢; exact hpref

private def countBoolRange (g : Nat → Bool) : Nat → Nat → Nat
  | 0, _ => 0
  | m + 1, cur => (if g cur then 1 else 0) + countBoolRange g m (cur + 1)

private theorem countRange_ho_elim
    (F : (Nat → ExtVal) → Nat → Nat → Nat → ExtVal)
    (h0 : ∀ f cur acc, F f 0 cur acc = .u64 (BitVec.ofNat 64 acc))
    (hs : ∀ f k cur acc, F f (k + 1) cur acc =
      match f cur with
      | .bool true  => F f k (cur + 1) (acc + 1)
      | .bool false => F f k (cur + 1) acc
      | _           => .err)
    (f : Nat → ExtVal) (g : Nat → Bool) :
    ∀ (m cur acc : Nat),
      (∀ d, d < m → f (cur + d) = .bool (g (cur + d))) →
      F f m cur acc = .u64 (BitVec.ofNat 64 (acc + countBoolRange g m cur)) := by
  intro m
  induction m with
  | zero => intro cur acc _; simp [h0, countBoolRange]
  | succ k ih =>
    intro cur acc hf
    rw [hs]
    have hcur : f cur = .bool (g cur) := by simpa using hf 0 (by omega)
    rw [hcur]
    have hrest : ∀ d, d < k → f ((cur + 1) + d) = .bool (g ((cur + 1) + d)) := by
      intro d hd; have := hf (d + 1) (by omega); rwa [show cur + (d + 1) = (cur + 1) + d by omega] at this
    cases hg : g cur with
    | true =>
      rw [ih (cur + 1) (acc + 1) hrest]; simp [countBoolRange, hg, Nat.add_assoc]
    | false =>
      rw [ih (cur + 1) acc hrest]; simp [countBoolRange, hg]

private theorem forallRange_ho_elim
    (F : (Nat → ExtVal) → Nat → Nat → ExtVal)
    (h0 : ∀ f cur, F f 0 cur = .bool true)
    (hs : ∀ f k cur, F f (k + 1) cur =
      match f cur with
      | .bool true  => F f k (cur + 1)
      | .bool false => .bool false
      | _           => .err)
    (f : Nat → ExtVal) :
    ∀ (m cur : Nat),
      (∀ d, d < m → f (cur + d) = .bool true) →
      F f m cur = .bool true := by
  intro m
  induction m with
  | zero => intro cur _; exact h0 f cur
  | succ k ih =>
    intro cur hf
    rw [hs]
    have hcur : f cur = .bool true := by simpa using hf 0 (by omega)
    rw [hcur]
    exact ih (cur + 1) (fun d hd => by have := hf (d + 1) (by omega); rwa [show cur + (d + 1) = (cur + 1) + d by omega] at this)

private theorem existsRange_ho_elim
    (F : (Nat → ExtVal) → Nat → Nat → ExtVal)
    (_h0 : ∀ f cur, F f 0 cur = .bool false)
    (hs : ∀ f k cur, F f (k + 1) cur =
      match f cur with
      | .bool true  => .bool true
      | .bool false => F f k (cur + 1)
      | _           => .err)
    (f : Nat → ExtVal) :
    ∀ (m cur : Nat),
      (∀ d, d < m → ∃ b : Bool, f (cur + d) = .bool b) →
      (∃ d, d < m ∧ f (cur + d) = .bool true) →
      F f m cur = .bool true := by
  intro m
  induction m with
  | zero => intro _ _ ⟨_, h, _⟩; omega
  | succ k ih =>
    intro cur hbool ⟨dw, hdw, htrue⟩
    rw [hs]
    obtain ⟨b0, hb0⟩ := hbool 0 (by omega)
    simp only [Nat.add_zero] at hb0
    rw [hb0]
    cases b0 with
    | true => rfl
    | false =>
      cases dw with
      | zero => simp only [Nat.add_zero] at htrue; rw [hb0] at htrue; cases htrue
      | succ dw' =>
        apply ih (cur + 1)
        · intro d hd; have := hbool (d + 1) (by omega); rwa [show cur + (d + 1) = (cur + 1) + d by omega] at this
        · refine ⟨dw', by omega, ?_⟩; rwa [show (cur + 1) + dw' = cur + (dw' + 1) by omega]

private theorem countBoolRange_shift (g : Nat → Bool) (m cur : Nat) :
    countBoolRange g (m + 1) cur = countBoolRange g m cur + (if g (cur + m) then 1 else 0) := by
  induction m generalizing cur with
  | zero => simp [countBoolRange]
  | succ k ih =>
    conv => lhs; unfold countBoolRange
    conv => rhs; arg 1; unfold countBoolRange
    rw [ih (cur + 1), show (cur + 1) + k = cur + (k + 1) by omega, Nat.add_assoc]

private theorem countBoolRange_eq_filterBytes_take (data : Bytes) (thresh : UInt8) :
    ∀ m, m ≤ data.length →
      countBoolRange (fun j => decide (thresh.toNat ≤ (data.getD j 0).toNat)) m 0 =
        (filterBytes (data.take m) thresh).length := by
  intro m
  induction m with
  | zero => intro _; simp [countBoolRange, filterBytes]
  | succ k ih =>
    intro hk
    have hkLt : k < data.length := by omega
    rw [countBoolRange_shift, ih (by omega), filterBytes_take_succ data thresh k hkLt]
    simp only [Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkLt, Option.getD_some]
    by_cases h : thresh.toNat ≤ (data[k]'hkLt).toNat <;> simp [h]

private theorem eval_data_ge_thresh (env : ExtEnv) (data : Bytes) (tNat : Nat) (ht : tNat < 256)
    (hdata : env.lookup "data" = some (.bytes data))
    (hth : env.lookup "threshold" = some (.u8 tNat))
    (vname : String) (hv1 : vname ≠ "data") (hv2 : vname ≠ "threshold")
    (fuel : Nat) (j : Nat) (hj : j < data.length) (hlt64 : j < 2 ^ 64) :
    evalExtExpr (fuel + 3) (env.bind vname (.u64 (BitVec.ofNat 64 j)))
      (.binOp .ge (.index (.var "data") (.var vname)) (.var "threshold")) =
      .bool (decide (tNat ≤ (data.getD j 0).toNat)) := by
  have hb1 : (vname == "data") = false := beq_false_of_ne hv1
  have hb2 : (vname == "threshold") = false := beq_false_of_ne hv2
  have hjNat : (BitVec.ofNat 64 j).toNat = j := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hlt64
  have hget : data[j]? = some (data[j]'hj) := List.getElem?_eq_getElem hj
  have hgetD : data.getD j 0 = data[j]'hj := by rw [List.getD_eq_getElem?_getD, hget]; rfl
  have hlt256 : (data[j]'hj).toNat < 256 := (data[j]'hj).toNat_lt
  have hluV : (env.bind vname (.u64 (BitVec.ofNat 64 j))).lookup vname = some (.u64 (BitVec.ofNat 64 j)) := by
    simp [ExtEnv.lookup, ExtEnv.bind, lookupStr]
  have hluD : (env.bind vname (.u64 (BitVec.ofNat 64 j))).lookup "data" = some (.bytes data) := by
    simpa [ExtEnv.lookup, ExtEnv.bind, lookupStr, hb1] using hdata
  have hluT : (env.bind vname (.u64 (BitVec.ofNat 64 j))).lookup "threshold" = some (.u8 tNat) := by
    simpa [ExtEnv.lookup, ExtEnv.bind, lookupStr, hb2] using hth
  simp only [evalExtExpr, hluV, hluD, hluT, Option.getD_some, extValToNat?, hjNat, hget,
             extValOrd, hlt256, ht, decide_true, Bool.and_self, ↓reduceIte, hgetD]
  congr 1; apply decide_eq_decide.mpr; exact Int.ofNat_le

private theorem eval_count_prefix (env : ExtEnv) (data : Bytes) (hlen : data.length ≤ 1024)
    (tNat : Nat) (ht : tNat < 256)
    (hdata : env.lookup "data" = some (.bytes data))
    (hth : env.lookup "threshold" = some (.u8 tNat))
    (vname : String) (hv1 : vname ≠ "data") (hv2 : vname ≠ "threshold")
    (hiExpr : ExtExpr) (hiNat : Nat) (hhiLe : hiNat ≤ data.length) (fuel : Nat)
    (hhiEval : evalExtExpr (fuel + 3) env hiExpr = .u64 (BitVec.ofNat 64 hiNat)) :
    evalExtExpr (fuel + 4) env
      (.countRange vname (.u64Lit 0#64) hiExpr
        (.binOp .ge (.index (.var "data") (.var vname)) (.var "threshold"))) =
      .u64 (BitVec.ofNat 64 (filterBytes (data.take hiNat) (UInt8.ofNat tNat)).length) := by
  have hhiToNat : (BitVec.ofNat 64 hiNat).toNat = hiNat := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hthNat : (UInt8.ofNat tNat).toNat = tNat := by
    rw [UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt ht
  unfold evalExtExpr
  simp only [hhiEval, extValToNat?, hhiToNat]
  apply Eq.trans (countRange_ho_elim _ (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) _
        (fun j => decide (tNat ≤ (data.getD j 0).toNat)) (hiNat - 0) 0 0
        (fun d hd => by
          simp only [Nat.zero_add]
          exact eval_data_ge_thresh env data tNat ht hdata hth vname hv1 hv2 fuel d (by omega) (by omega)))
  simp only [Nat.zero_add, Nat.sub_zero]
  have hc := countBoolRange_eq_filterBytes_take data (UInt8.ofNat tNat) hiNat hhiLe
  rw [hthNat] at hc
  rw [hc]

private theorem bytesFilter_ensures_hold (data : Bytes) (hmax : data.length ≤ 1024)
    (tNat : Nat) (ht : tNat < 256) :
    let thresh := UInt8.ofNat tNat
    let expected := filterBytes data thresh
    extPureEnsuresHolds targetPure [.bytes data, .u8 tNat] [.bytes expected] none := by
  intro thresh expected
  have hthNat : thresh.toNat = tNat := by
    dsimp only [thresh]; rw [UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt ht
  have hexpLe : expected.length ≤ 1024 := Nat.le_trans (filterBytes_length_le data thresh) hmax
  refine ⟨⟨rfl, fun i hi _ => ?_⟩, ?_⟩
  · have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    unfold ExtVal.hasType EXT_TYPE_FUEL ExtVal.hasTypeBool
    simp [hexpLe]
  · intro ens hens
    let env := extPureEnv targetPure [.bytes data, .u8 tNat] [.bytes expected] none
    have hloc : env.locals = [] := rfl
    have hvars : env.vars = [("out", .bytes expected), ("data", .bytes data), ("threshold", .u8 tNat)] := rfl
    have houtL : env.lookup "out" = some (.bytes expected) := by simp [ExtEnv.lookup, hloc, hvars, lookupStr]
    have hdataL : env.lookup "data" = some (.bytes data) := by simp [ExtEnv.lookup, hloc, hvars, lookupStr]
    have hthL : env.lookup "threshold" = some (.u8 tNat) := by simp [ExtEnv.lookup, hloc, hvars, lookupStr]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hens
    rcases hens with rfl | rfl | rfl
    · -- Ensure 1: len(out) == count(i in 0..len(data): data[i] >= threshold)
      change evalExtExpr 256 env _ = .bool true
      have hlenData : evalExtExpr 254 env (.len (.var "data")) = .u64 (BitVec.ofNat 64 data.length) := by
        simp [evalExtExpr, hdataL]
      have hcnt := eval_count_prefix env data hmax tNat ht hdataL hthL "i" (by decide) (by decide)
        (.len (.var "data")) data.length (Nat.le_refl _) 251 hlenData
      have htakeAll : data.take data.length = data := List.take_length
      rw [htakeAll] at hcnt
      have hlenOut : evalExtExpr 255 env (.len (.var "out")) = .u64 (BitVec.ofNat 64 expected.length) := by
        simp [evalExtExpr, houtL]
      change (match extValEqAux 32 (evalExtExpr 255 env (.len (.var "out"))) (evalExtExpr 255 env _) with
        | some b => ExtVal.bool b | none => ExtVal.err) = ExtVal.bool true
      rw [hlenOut, hcnt]
      simp [extValEqAux, expected, thresh]
    · -- Ensure 2: forall k in 0..len(out): out[k] >= threshold
      change evalExtExpr 256 env _ = .bool true
      have hlenOut : evalExtExpr 255 env (.len (.var "out")) = .u64 (BitVec.ofNat 64 expected.length) := by
        simp [evalExtExpr, houtL]
      have hlenToNat : (BitVec.ofNat 64 expected.length).toNat = expected.length := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      unfold evalExtExpr
      simp only [hlenOut, extValToNat?, hlenToNat]
      apply forallRange_ho_elim _ (fun _ _ => rfl) (fun _ _ _ => rfl) _ expected.length 0
      intro k hk
      simp only [Nat.zero_add]
      have hkNat : (BitVec.ofNat 64 k).toNat = k := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      have hget : expected[k]? = some (expected[k]'hk) := List.getElem?_eq_getElem hk
      have hlt256 : (expected[k]'hk).toNat < 256 := (expected[k]'hk).toNat_lt
      obtain ⟨_, _, hge, heq, _⟩ := filterBytes_index_witness data thresh k hk
      rw [← heq, hthNat] at hge
      have hluK : (env.bind "k" (.u64 (BitVec.ofNat 64 k))).lookup "k" = some (.u64 (BitVec.ofNat 64 k)) := by
        simp [ExtEnv.lookup, ExtEnv.bind, lookupStr]
      have hluO : (env.bind "k" (.u64 (BitVec.ofNat 64 k))).lookup "out" = some (.bytes expected) := by
        simpa [ExtEnv.lookup, ExtEnv.bind, lookupStr] using houtL
      have hluT : (env.bind "k" (.u64 (BitVec.ofNat 64 k))).lookup "threshold" = some (.u8 tNat) := by
        simpa [ExtEnv.lookup, ExtEnv.bind, lookupStr] using hthL
      simp only [evalExtExpr, hluK, hluO, hluT, Option.getD_some, extValToNat?, hkNat, hget,
                 extValOrd, hlt256, ht, decide_true, Bool.and_self, ↓reduceIte]
      simp; exact hge
    · -- Ensure 3: forall k in 0..len(out): exists i in 0..len(data): ...
      change evalExtExpr 256 env _ = .bool true
      have hlenOut : evalExtExpr 255 env (.len (.var "out")) = .u64 (BitVec.ofNat 64 expected.length) := by
        simp [evalExtExpr, houtL]
      have hlenToNat : (BitVec.ofNat 64 expected.length).toNat = expected.length := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      unfold evalExtExpr
      simp only [hlenOut, extValToNat?, hlenToNat]
      apply forallRange_ho_elim _ (fun _ _ => rfl) (fun _ _ _ => rfl) _ expected.length 0
      intro k hk
      simp only [Nat.zero_add]
      let envK := env.bind "k" (.u64 (BitVec.ofNat 64 k))
      have hdataK : envK.lookup "data" = some (.bytes data) := by
        simpa [envK, ExtEnv.lookup, ExtEnv.bind, lookupStr] using hdataL
      have houtK : envK.lookup "out" = some (.bytes expected) := by
        simpa [envK, ExtEnv.lookup, ExtEnv.bind, lookupStr] using houtL
      have hthK : envK.lookup "threshold" = some (.u8 tNat) := by
        simpa [envK, ExtEnv.lookup, ExtEnv.bind, lookupStr] using hthL
      have hlenDataK : evalExtExpr 254 envK (.len (.var "data")) = .u64 (BitVec.ofNat 64 data.length) := by
        simp [evalExtExpr, hdataK]
      have hloK : evalExtExpr 254 envK (.u64Lit 0#64) = .u64 0#64 := rfl
      have hlenDataNat : (BitVec.ofNat 64 data.length).toNat = data.length := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      have hinner : ∀ (i : Nat) (hi : i < data.length),
          evalExtExpr 254 (envK.bind "i" (.u64 (BitVec.ofNat 64 i)))
            (.binOp .and
              (.binOp .and
                (.binOp .ge (.index (.var "data") (.var "i")) (.var "threshold"))
                (.binOp .eq (.index (.var "out") (.var "k")) (.index (.var "data") (.var "i"))))
              (.binOp .eq
                (.countRange "j" (.u64Lit 0#64) (.var "i")
                  (.binOp .ge (.index (.var "data") (.var "j")) (.var "threshold")))
                (.var "k"))) =
            .bool (decide (tNat ≤ (data[i]'hi).toNat) &&
                   ((expected[k]'hk).toNat == (data[i]'hi).toNat) &&
                   ((BitVec.ofNat 64 (filterBytes (data.take i) thresh).length) == (BitVec.ofNat 64 k))) := by
        intro i hi
        let envKI := envK.bind "i" (.u64 (BitVec.ofNat 64 i))
        have hiKI : envKI.lookup "i" = some (.u64 (BitVec.ofNat 64 i)) := by
          simp [envKI, ExtEnv.lookup, ExtEnv.bind, lookupStr]
        have hkKI : envKI.lookup "k" = some (.u64 (BitVec.ofNat 64 k)) := by
          simp [envKI, envK, ExtEnv.lookup, ExtEnv.bind, lookupStr]
        have hdataKI : envKI.lookup "data" = some (.bytes data) := by
          simpa [envKI, ExtEnv.lookup, ExtEnv.bind, lookupStr] using hdataK
        have houtKI : envKI.lookup "out" = some (.bytes expected) := by
          simpa [envKI, ExtEnv.lookup, ExtEnv.bind, lookupStr] using houtK
        have hthKI : envKI.lookup "threshold" = some (.u8 tNat) := by
          simpa [envKI, ExtEnv.lookup, ExtEnv.bind, lookupStr] using hthK
        have hiVar : evalExtExpr 251 envKI (.var "i") = .u64 (BitVec.ofNat 64 i) := by
          simp [evalExtExpr, hiKI]
        have hcntJ := eval_count_prefix envKI data hmax tNat ht hdataKI hthKI "j" (by decide) (by decide)
          (.var "i") i (by omega) 248 hiVar
        have hiNat : (BitVec.ofNat 64 i).toNat = i := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        have hkNat : (BitVec.ofNat 64 k).toNat = k := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        have hgi : data[i]? = some (data[i]'hi) := List.getElem?_eq_getElem hi
        have hgk : expected[k]? = some (expected[k]'hk) := List.getElem?_eq_getElem hk
        have hltI : (data[i]'hi).toNat < 256 := (data[i]'hi).toNat_lt
        have hltK : (expected[k]'hk).toNat < 256 := (expected[k]'hk).toNat_lt
        have he1 : evalExtExpr 252 envKI (.binOp .ge (.index (.var "data") (.var "i")) (.var "threshold")) =
            .bool (decide (tNat ≤ (data[i]'hi).toNat)) := by
          simp only [evalExtExpr, hiKI, hdataKI, hthKI, Option.getD_some, extValToNat?, hiNat, hgi,
                     extValOrd, hltI, ht, decide_true, Bool.and_self, ↓reduceIte]
          congr 1; apply decide_eq_decide.mpr; exact Int.ofNat_le
        have he2 : evalExtExpr 252 envKI (.binOp .eq (.index (.var "out") (.var "k")) (.index (.var "data") (.var "i"))) =
            .bool ((expected[k]'hk).toNat == (data[i]'hi).toNat) := by
          simp only [evalExtExpr, hiKI, hkKI, houtKI, hdataKI, Option.getD_some, extValToNat?,
                     hiNat, hkNat, hgi, hgk, extValEqAux, hltI, hltK, decide_true, Bool.and_self, ↓reduceIte]
        have he3 : evalExtExpr 253 envKI (.binOp .eq
            (.countRange "j" (.u64Lit 0#64) (.var "i")
              (.binOp .ge (.index (.var "data") (.var "j")) (.var "threshold")))
            (.var "k")) =
            .bool ((BitVec.ofNat 64 (filterBytes (data.take i) thresh).length) == (BitVec.ofNat 64 k)) := by
          have hkVar : evalExtExpr 252 envKI (.var "k") = .u64 (BitVec.ofNat 64 k) := by
            simp [evalExtExpr, hkKI]
          change (match extValEqAux 32 (evalExtExpr 252 envKI _) (evalExtExpr 252 envKI (.var "k")) with
            | some b => ExtVal.bool b | none => ExtVal.err) = _
          rw [hcntJ, hkVar]
          simp only [extValEqAux]
          rfl
        change (match (match evalExtExpr 252 envKI _ with
          | ExtVal.bool false => ExtVal.bool false
          | ExtVal.bool true => match evalExtExpr 252 envKI _ with | ExtVal.bool b => ExtVal.bool b | _ => ExtVal.err
          | _ => ExtVal.err) with
          | ExtVal.bool false => ExtVal.bool false
          | ExtVal.bool true => match evalExtExpr 253 envKI _ with | ExtVal.bool b => ExtVal.bool b | _ => ExtVal.err
          | _ => ExtVal.err) = _
        rw [he1, he2, he3]
        cases decide (tNat ≤ (data[i]'hi).toNat) <;> cases ((expected[k]'hk).toNat == (data[i]'hi).toNat) <;> rfl
      change evalExtExpr 255 envK _ = ExtVal.bool true
      unfold evalExtExpr
      rw [hloK, hlenDataK]
      simp only [extValToNat?, BitVec.toNat_ofNat, Nat.zero_mod, hlenDataNat, Nat.sub_zero]
      apply existsRange_ho_elim _ (fun _ _ => rfl) (fun _ _ _ => rfl) _ data.length 0
      · intro i hi; simp only [Nat.zero_add]; exact ⟨_, hinner i hi⟩
      · obtain ⟨iw, hiw, hge, heq, hpref⟩ := filterBytes_index_witness data thresh k hk
        refine ⟨iw, hiw, ?_⟩
        simp only [Nat.zero_add]
        rw [hinner iw hiw]
        rw [hthNat] at hge
        rw [heq, hpref]
        simp [hge]

private theorem isSeedWord_encode (i : Instr) (hv : i.validEncoding) :
    isSeedWord (encode i) = false := by
  unfold isSeedWord; rw [decode_encode i hv]

private theorem candidateWords_noSeed : ∀ w ∈ candidateWords, isSeedWord w = false := by
  intro w hw
  simp only [candidateWords, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show (0x00053283#32 : BitVec 32) = encode (.LD .x5 .x10 0#12) by decide]
    exact isSeedWord_encode _ trivial
  · rw [show (0x00850313#32 : BitVec 32) = encode (.ADDI .x6 .x10 8#12) by decide]
    exact isSeedWord_encode _ trivial
  · rw [show (0x005303b3#32 : BitVec 32) = encode (.ADD .x7 .x6 .x5) by decide]
    exact isSeedWord_encode _ trivial
  · rw [show (0x00880e13#32 : BitVec 32) = encode (.ADDI .x28 .x16 8#12) by decide]
    exact isSeedWord_encode _ trivial
  · rw [show (0x00737e63#32 : BitVec 32) = encode (.BGEU .x6 .x7 28#13) by decide]
    exact isSeedWord_encode _ (by unfold Instr.validEncoding; decide)
  · rw [show (0x00034e83#32 : BitVec 32) = encode (.LBU .x29 .x6 0#12) by decide]
    exact isSeedWord_encode _ trivial
  · rw [show (0x00cee663#32 : BitVec 32) = encode (.BLTU .x29 .x12 12#13) by decide]
    exact isSeedWord_encode _ (by unfold Instr.validEncoding; decide)
  · rw [show (0x01de0023#32 : BitVec 32) = encode (.SB .x28 .x29 0#12) by decide]
    exact isSeedWord_encode _ trivial
  · rw [show (0x001e0e13#32 : BitVec 32) = encode (.ADDI .x28 .x28 1#12) by decide]
    exact isSeedWord_encode _ trivial
  · rw [show (0x00130313#32 : BitVec 32) = encode (.ADDI .x6 .x6 1#12) by decide]
    exact isSeedWord_encode _ trivial
  · rw [show (0xfe7366e3#32 : BitVec 32) = encode (.BLTU .x6 .x7 (BitVec.ofNat 13 (8192 - 20))) by decide]
    exact isSeedWord_encode _ (by unfold Instr.validEncoding; decide)
  · rw [show (0x00880f13#32 : BitVec 32) = encode (.ADDI .x30 .x16 8#12) by decide]
    exact isSeedWord_encode _ trivial
  · rw [show (0x41ee0533#32 : BitVec 32) = encode (.SUB .x10 .x28 .x30) by decide]
    exact isSeedWord_encode _ trivial
  · rw [show (0x00a83023#32 : BitVec 32) = encode (.SD .x16 .x10 0#12) by decide]
    exact isSeedWord_encode _ trivial
  · rw [show (0x00008067#32 : BitVec 32) = encode (.JALR .x0 .x1 0#12) by decide]
    exact isSeedWord_encode _ trivial

end BytesFilterProof

private theorem bytesFilter_total_correct_aux :
    WrelaCore.Constitution.ExtendedSpec.TotalCorrectExtSpec targetSpec candidateWords candidateCostBound := by
  refine totalCorrectExtSpec_pure_of_noSeed (by decide) (by decide) rfl candidateWords_noSeed
    (extPureHyperObligation_of_noSeed candidateWords_noSeed trivial (fun _ h => nomatch h)) ?_
  intro inp hdom
  obtain ⟨_, _, ⟨hlen, hty⟩, _⟩ := hdom
  match inp with
  | [v0, v1] =>
    have hv0 : ExtVal.hasType [] [] v0 (.bytes 1 1024) := hty 0 (by decide) (by simp)
    have hv1 : ExtVal.hasType [] [] v1 .u8 := hty 1 (by decide) (by simp)
    cases v0 with
    | bytes data =>
      cases v1 with
      | u8 tNat =>
        unfold ExtVal.hasType EXT_TYPE_FUEL ExtVal.hasTypeBool at hv0 hv1
        simp only [decide_eq_true_eq] at hv0 hv1
        have henc : extPureEncodeInputs targetPure [.bytes data, .u8 tNat] =
            (packBytesToU64 data, [BitVec.ofNat 64 data.length, BitVec.ofNat 64 tNat]) := by
          change (packBytesToU64 data ++ [], [BitVec.ofNat 64 data.length, BitVec.ofNat 64 tNat]) = _
          simp
        have hmemLen : (extPureEncodeInputs targetPure [.bytes data, .u8 tNat]).1.length ≤ EXT_IN_MAX_WORDS := by
          rw [henc]; unfold packBytesToU64 EXT_IN_MAX_WORDS; simp [packChunksLE_length]; omega
        have hmetaLen : (extPureEncodeInputs targetPure [.bytes data, .u8 tNat]).2.length ≤ 5 := by
          rw [henc]; simp
        refine ⟨hmemLen, hmetaLen, ?_⟩
        obtain ⟨steps, s', hrun, hpc, hcost, hdec⟩ :=
          bytesFilter_rv64_exec data hv0.1 hv0.2 tNat hv1
        have hsz : extPureInputSize targetPure [.bytes data, .u8 tNat] = data.length := rfl
        refine ⟨steps, s', [.bytes (filterBytes data (UInt8.ofNat tNat))], hrun, hpc, ?_, hdec, ?_⟩
        · rw [hsz]; exact hcost
        · exact bytesFilter_ensures_hold data hv0.2 tNat hv1
      | _ => unfold ExtVal.hasType EXT_TYPE_FUEL ExtVal.hasTypeBool at hv1; simp at hv1
    | _ => unfold ExtVal.hasType EXT_TYPE_FUEL ExtVal.hasTypeBool at hv0; simp at hv0
  | [] | [_] | _ :: _ :: _ :: _ => simp at hlen

private theorem bytesFilter_budget_ok_aux :
    WrelaCore.Constitution.ExtendedSpec.WithinBudgetExtSpec targetSpec targetDeploy candidateCostBound := by
  refine ⟨by decide, by decide, by decide, ?_, trivial, trivial, trivial, trivial, trivial, trivial⟩
  intro n hlo hhi
  have h10 : (1 == 0) = false := rfl
  simp only [candidateCostBound, CostBound.totalSteps, CostBound.eval, CostVec.total,
             AxisBound.eval, BudgetExpr.eval, ceilDiv, h10, Bool.false_eq_true, ↓reduceIte]
  omega

private theorem bytesFilter_non_vacuous_aux :
    WrelaCore.Constitution.ExtendedSpec.NonVacuousExt targetSpec := by
  have hdomSample : extPureDomain targetPure [.bytes [10], .u8 5] := by
    constructor
    · decide
    constructor
    · intro _ h; nomatch h
    constructor
    · refine ⟨rfl, fun i hi _ => ?_⟩
      have hi2 : i = 0 ∨ i = 1 := by simp at hi; omega
      rcases hi2 with rfl | rfl <;> rfl
    · intro _ h; nomatch h
  refine ⟨by decide, by decide, (fun _ _ _ h => nomatch h), ?_, ?_⟩
  · exact ⟨[.bytes [10], .u8 5], none, [.bytes [10]], rfl, hdomSample,
      bytesFilter_ensures_hold [10] (by decide) 5 (by decide)⟩
  · refine ⟨[.bytes [10], .u8 5], none, [.bytes []], rfl, hdomSample, ⟨rfl, fun i hi _ => ?_⟩, ?_⟩
    · have hi0 : i = 0 := by simp at hi; omega
      subst hi0; rfl
    · intro ⟨_, hens⟩
      have h1 := hens _ (List.Mem.head _)
      let envB := extPureEnv targetPure [.bytes [10], .u8 5] [.bytes []] none
      have hlenOut : evalExtExpr 255 envB (.len (.var "out")) = .u64 0#64 := rfl
      have hlenData : evalExtExpr 254 envB (.len (.var "data")) = .u64 1#64 := rfl
      have hcnt := eval_count_prefix envB [10] (by decide) 5 (by decide) rfl rfl
        "i" (by decide) (by decide) (.len (.var "data")) 1 (by decide) 251 hlenData
      change (match extValEqAux 32 (evalExtExpr 255 envB (.len (.var "out"))) (evalExtExpr 255 envB _) with
        | some b => ExtVal.bool b | none => ExtVal.err) = ExtVal.bool true at h1
      rw [hlenOut, hcnt] at h1
      have hlen1 : (filterBytes ([10].take 1) (UInt8.ofNat 5)).length = 1 := rfl
      rw [hlen1] at h1
      have hne : (match extValEqAux 32 (.u64 0#64) (.u64 (BitVec.ofNat 64 1)) with
        | some b => ExtVal.bool b | none => ExtVal.err) = ExtVal.bool false := by
        simp [extValEqAux]
      rw [hne] at h1
      cases h1

theorem candidate_total_correct :
WrelaCore.Constitution.ExtendedSpec.TotalCorrectExtSpec (WrelaCore.Constitution.ExtendedSpec.ExtSpec.pure { name := "bytes_filter", params := [], structs := [], enums := [], defs := [], vocabs := [], inputs := [⟨"data", (WrelaCore.Constitution.ExtendedSpec.ExtType.bytes 1 1024)⟩, ⟨"threshold", WrelaCore.Constitution.ExtendedSpec.ExtType.u8⟩], outputs := [⟨"out", (WrelaCore.Constitution.ExtendedSpec.ExtType.bytes 0 1024)⟩], entropies := [], requires := [], ensures := [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.len (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "out")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.countRange "i" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.len (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "data")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.ge (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "data") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "threshold")))), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.forallRange "k" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.len (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "out")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.ge (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "out") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "k")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "threshold"))), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.forallRange "k" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.len (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "out")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.existsRange "i" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.len (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "data")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.ge (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "data") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "threshold")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "out") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "k")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "data") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.countRange "j" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.ge (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "data") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "j")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "threshold"))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "k")))))], tie := WrelaCore.Semantics.TiePolicy.any, hypers := [] }) candidateWords candidateCostBound :=
  bytesFilter_total_correct_aux

theorem candidate_budget_ok :
WrelaCore.Constitution.ExtendedSpec.WithinBudgetExtSpec (WrelaCore.Constitution.ExtendedSpec.ExtSpec.pure { name := "bytes_filter", params := [], structs := [], enums := [], defs := [], vocabs := [], inputs := [⟨"data", (WrelaCore.Constitution.ExtendedSpec.ExtType.bytes 1 1024)⟩, ⟨"threshold", WrelaCore.Constitution.ExtendedSpec.ExtType.u8⟩], outputs := [⟨"out", (WrelaCore.Constitution.ExtendedSpec.ExtType.bytes 0 1024)⟩], entropies := [], requires := [], ensures := [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.len (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "out")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.countRange "i" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.len (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "data")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.ge (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "data") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "threshold")))), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.forallRange "k" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.len (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "out")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.ge (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "out") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "k")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "threshold"))), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.forallRange "k" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.len (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "out")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.existsRange "i" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.len (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "data")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.ge (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "data") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "threshold")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "out") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "k")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "data") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.countRange "j" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.ge (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "data") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "j")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "threshold"))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "k")))))], tie := WrelaCore.Semantics.TiePolicy.any, hypers := [] }) ({ stepBudget := { linNum := 16, linDen := 1, logMul := 0, quadMul := 0, constVal := 32 }, maxEffects := 0, streamWithinSteps := none, encodeStepBudget := none, decodeStepBudget := none, expectedStepsNum := none, expectedStepsDen := none, expectedStepBudget := none }) candidateCostBound :=
  bytesFilter_budget_ok_aux

theorem spec_non_vacuous :
WrelaCore.Constitution.ExtendedSpec.NonVacuousExt (WrelaCore.Constitution.ExtendedSpec.ExtSpec.pure { name := "bytes_filter", params := [], structs := [], enums := [], defs := [], vocabs := [], inputs := [⟨"data", (WrelaCore.Constitution.ExtendedSpec.ExtType.bytes 1 1024)⟩, ⟨"threshold", WrelaCore.Constitution.ExtendedSpec.ExtType.u8⟩], outputs := [⟨"out", (WrelaCore.Constitution.ExtendedSpec.ExtType.bytes 0 1024)⟩], entropies := [], requires := [], ensures := [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.len (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "out")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.countRange "i" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.len (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "data")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.ge (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "data") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "threshold")))), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.forallRange "k" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.len (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "out")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.ge (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "out") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "k")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "threshold"))), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.forallRange "k" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.len (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "out")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.existsRange "i" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.len (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "data")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.ge (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "data") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "threshold")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "out") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "k")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "data") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.countRange "j" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.ge (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "data") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "j")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "threshold"))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "k")))))], tie := WrelaCore.Semantics.TiePolicy.any, hypers := [] }) :=
  bytesFilter_non_vacuous_aux

